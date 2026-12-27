import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s29808 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309875) (lf 7231952429390097743908) (lf 57349)) (node (lf 6509830161) (lf 8855139796094808195088) (lf 6509830161) (lf 6509830161)) (node (lf 138551150198940) (lf 8265123224305089069100) (lf 138551150198940) (lf 138551150198940)) (node (lf 1876163) (lf 122606553235492) (lf 1876163) (lf 1876163))) (node (node (lf 11342585993) (lf 3342691) (lf 936839988938145830) (lf 11342585993)) (node (lf 57728185999369) (lf 1116971880478670864) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535523139655) (lf 9298276001523035996206) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943823) (lf 111063493050442) (lf 16040943823) (lf 16040943823))) (node (node (lf 12013723795) (lf 954870333855924252) (lf 12348883000) (lf 12013723795)) (node (lf 4362461229) (lf 819740898383806492) (lf 4362461229) (lf 4362461229)) (node (lf 46734814781461) (lf 14227767360) (lf 46734814781461) (lf 46734814781461)) (node (lf 8255266907) (lf 7969876220142187741192) (lf 8255266907) (lf 8255266907))) (node (node (lf 3959644179) (lf 927848738104918074) (lf 120959835799626) (lf 3959644179)) (node (lf 9076653869361651925158) (lf 981877083783823400) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029609626) (lf 9298276022413756923988) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17248952545) (lf 118754504278028) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1204363) (lf 3375425) (lf 7748515306650433257508) (lf 1204363)) (node (lf 1351717) (lf 94567664025616) (lf 1351717) (lf 1351717)) (node (lf 680003) (lf 1008901980485484590) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 1004421475568648234) (lf 7315693637) (lf 7315693637))) (node (node (lf 80999653353768227677749252) (lf 3375481) (lf 936842187961401386) (lf 80999653353768227677749252)) (node (lf 129204361732267) (lf 8265096187314162008080) (lf 129204361732267) (lf 129204361732267)) (node (lf 8781650092566125265038) (lf 131948912050228) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175186128) (lf 14496235583) (lf 16175186128) (lf 16175186128))) (node (node (lf 14295408787) (lf 1116999921246863400) (lf 7969930291925018607676) (lf 14295408787)) (node (lf 7583834153) (lf 119857237147676) (lf 7583834153) (lf 7583834153)) (node (lf 121510330671253) (lf 1135023662652096576) (lf 121510330671253) (lf 121510330671253)) (node (lf 14020102025499227422780) (lf 972858889278226444) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 51129237020685) (lf 138551552344128) (lf 14093713490) (lf 51129237020685)) (node (lf 136901614297257) (lf 9150539916047970631720) (lf 136901614297257) (lf 136901614297257)) (node (lf 139103053766869) (lf 1004403881100640264) (lf 139103053766869) (lf 139103053766869)) (node (lf 3326217) (lf 93468420816916) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000343173) (lf 3162443) (lf 972867686445547556) (lf 10000343173)) (node (lf 88859811120682653817520134) (lf 9664102416) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 47834057990151) (lf 954858784151830574) (lf 47834057990151) (lf 47834057990151)) (node (lf 66528037642343) (lf 11946156082) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13892722831) (lf 3408255) (lf 111062620389426) (lf 13892722831)) (node (lf 59927477723179) (lf 9298275985030361579536) (lf 59927477723179) (lf 59927477723179)) (node (lf 15101206673) (lf 927841584031465526) (lf 15101206673) (lf 15101206673)) (node (lf 7986667575) (lf 738665108095467528) (lf 7986667575) (lf 7986667575))) (node (node (lf 1761431) (lf 954870335063883822) (lf 12617351228) (lf 1761431)) (node (lf 1089971177395601554) (lf 6715389554328785485864) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8191327264458147414166) (lf 123159127523406) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2105595) (lf 828755793682972684) (lf 2105595) (lf 2105595))) (node (node (lf 990879889489084564) (lf 1008919579315667022) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 138001260109979) (lf 94562295382060) (lf 138001260109979) (lf 138001260109979)) (node (lf 778331) (lf 105014769303564) (lf 778331) (lf 778331)) (node (lf 3440925) (lf 108861583835156) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208351879) (lf 3490135) (lf 828753597881057318) (lf 11208351879)) (node (lf 57727112241189) (lf 9150404794865009737744) (lf 57727112241189) (lf 57727112241189)) (node (lf 12175328519691862294538) (lf 7896161322331974303790) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846250155) (lf 107764958199876) (lf 16846250155) (lf 16846250155))) (node (node (lf 114908697059465) (lf 954870333050617872) (lf 103366441533496) (lf 114908697059465)) (node (lf 103365704237220) (lf 783712100559470620) (lf 103365704237220) (lf 103365704237220)) (node (lf 120410819158163) (lf 12482773050) (lf 120410819158163) (lf 120410819158163)) (node (lf 66527500640313) (lf 7231871349203642138632) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14563844233) (lf 123158389325876) (lf 111063962566726) (lf 14563844233)) (node (lf 11363464594523139899412) (lf 11274715176) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 15101272277) (lf 131956025983066) (lf 15101272277) (lf 15101272277)) (node (lf 2105473) (lf 990895278289027084) (lf 2105473) (lf 2105473))) (node (node (lf 1564833) (lf 1135026965952036954) (lf 1564833) (lf 1564833)) (node (lf 35738221977645) (lf 113261241024556) (lf 35738221977645) (lf 35738221977645)) (node (lf 141302345441489) (lf 1004403881905946644) (lf 141302345441489) (lf 141302345441489)) (node (lf 3309863) (lf 6936723459416915230756) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 286727) (lf 3522869) (lf 8117396144929766834212) (lf 286727)) (node (lf 15100813469) (lf 6420223621556246741008) (lf 15100813469) (lf 15100813469)) (node (lf 516155) (lf 8855446056262632734764) (lf 516155) (lf 516155)) (node (lf 1892547) (lf 846767993639108646) (lf 1892547) (lf 1892547))) (node (node (lf 2885787659) (lf 3309929) (lf 972868786225610790) (lf 2885787659)) (node (lf 101716168319113) (lf 117657408552976) (lf 101716168319113) (lf 101716168319113)) (node (lf 43435743043599) (lf 1008906378532012084) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040714415) (lf 14966931530) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161436819) (lf 1116999920441557020) (lf 107764756545596) (lf 14161436819)) (node (lf 3154452497) (lf 8855274910680699322396) (lf 3154452497) (lf 3154452497)) (node (lf 51132995510293) (lf 16107044928) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980599019) (lf 936823496263729160) (lf 16980599019) (lf 16980599019))) (node (node (lf 12550643867) (lf 1116999922454822970) (lf 115462680232016) (lf 12550643867)) (node (lf 1515577) (lf 1134999473396121640) (lf 1515577) (lf 1515577)) (node (lf 68725987057755) (lf 9150666042126304673878) (lf 68725987057755) (lf 68725987057755)) (node (lf 3195139) (lf 851980) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7158066364012550996100) (lf 3522881) (lf 107763145932836) (lf 7158066364012550996100)) (node (lf 88255274414894044026257412) (lf 6862972500923845558288) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1728707) (lf 7822239238048180518958) (lf 1728707) (lf 1728707)) (node (lf 15369535652) (lf 14966669354) (lf 15369535652) (lf 15369535652))) (node (node (lf 9887652997285959254020) (lf 3506553) (lf 972870985248866346) (lf 9887652997285959254020)) (node (lf 129205167055019) (lf 8043744265628499492880) (lf 129205167055019) (lf 129205167055019)) (node (lf 53331750412305) (lf 14630469684) (lf 53331750412305) (lf 53331750412305)) (node (lf 1990771) (lf 122610311331932) (lf 1990771) (lf 1990771))) (node (node (lf 14295408773) (lf 13087637548) (lf 114361826410556) (lf 14295408773)) (node (lf 11216124825265393434640) (lf 138548935098396) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 990909030104334484) (lf 1117010363385823296) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 141304224522429) (lf 765702099425329164) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 85837127663781805736280084) (lf 14362632278) (lf 14496366680) (lf 85837127663781805736280084)) (node (lf 1531963) (lf 9150548923247225389096) (lf 1531963) (lf 1531963)) (node (lf 139103053766813) (lf 909832137216704520) (lf 139103053766813) (lf 139103053766813)) (node (lf 3260685) (lf 828743702276407316) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13221666949) (lf 3342667) (lf 120957285662756) (lf 13221666949)) (node (lf 100616656707719) (lf 981863889644191760) (lf 100616656707719) (lf 100616656707719)) (node (lf 12027736550504384708614) (lf 1116988373153087534) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13282160193960349040680) (lf 105015709335608) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 13892706439) (lf 3539327) (lf 7969939293626715226162) (lf 13892706439)) (node (lf 7315234853) (lf 756690503600504860) (lf 7315234853) (lf 7315234853)) (node (lf 50033618231379) (lf 1080963973643763766) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130743) (lf 74773770108936) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429642887) (lf 1008913530592428078) (lf 114362363281476) (lf 14429642887)) (node (lf 31339638579237) (lf 7822194198753371848744) (lf 31339638579237) (lf 31339638579237)) (node (lf 1777753) (lf 117661971955796) (lf 1777753) (lf 1777753)) (node (lf 2105535) (lf 11945787404) (lf 2105535) (lf 2105535))) (node (node (lf 990895282853224596) (lf 1008922877850550356) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 9224227824150619963546) (lf 1080958476085526572) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827035) (lf 122608700391436) (lf 1827035) (lf 1827035)) (node (lf 3408159) (lf 936830093601931284) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13356032135) (lf 3490139) (lf 7305757421183091310630) (lf 13356032135)) (node (lf 31338833174537) (lf 7600896307069098344464) (lf 31338833174537) (lf 31338833174537)) (node (lf 8634058124478159274122) (lf 9298113871936450363438) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429734148749317144620) (lf 14966882372) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 114359947894926) (lf 1008913528579162128) (lf 107764488110136) (lf 114359947894926)) (node (lf 3154436111) (lf 8264925057125391384604) (lf 3154436111) (lf 3154436111)) (node (lf 133605092909203) (lf 981886979388473402) (lf 133605092909203) (lf 133605092909203)) (node (lf 113643749955258445145505848) (lf 91268592222216) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14564139169) (lf 13087719478) (lf 972886378143219782) (lf 14564139169)) (node (lf 93694038668630720082395158) (lf 1134999473396023336) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1794139) (lf 136354475212896) (lf 1794139) (lf 1794139)) (node (lf 8658067521) (lf 972885277557686284) (lf 8658067521) (lf 8658067521))) (node (node (lf 1564827) (lf 1117024662070427760) (lf 1564827) (lf 1564827)) (node (lf 68723839311917) (lf 123156845821996) (lf 68723839311917) (lf 68723839311917)) (node (lf 9445746397716005191840) (lf 14966489108) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3244331) (lf 7969741127546529169444) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1138821) (lf 3506487) (lf 7231970443788607258660) (lf 1138821)) (node (lf 303139) (lf 92368640737296) (lf 303139) (lf 303139)) (node (lf 1564855) (lf 9298276000423524368428) (lf 1564855) (lf 1564855)) (node (lf 1925283) (lf 11140849702) (lf 1925283) (lf 1925283))) (node (node (lf 13624270987) (lf 3244397) (lf 11140923430) (lf 13624270987)) (node (lf 828755251310133384) (lf 136349106503696) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 114912858300615) (lf 1080966172666970164) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584211049) (lf 114362027966544) (lf 7584211049) (lf 7584211049))) (node (node (lf 46732801122323) (lf 878301994170105896) (lf 7969885255928744820796) (lf 46732801122323)) (node (lf 7583686673) (lf 954848888547180572) (lf 7583686673) (lf 7583686673)) (node (lf 119311307530437) (lf 963883575726948416) (lf 119311307530437) (lf 119311307530437)) (node (lf 16846315707) (lf 115457848393736) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550627467) (lf 1597504) (lf 990906274210873424) (lf 12550627467)) (node (lf 35737953558569) (lf 123156577386536) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725718605853) (lf 105012487356424) (lf 68725718605853) (lf 68725718605853)) (node (lf 3285391) (lf 6936714443421567451156) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483101701) (lf 3227973) (lf 909817291662245924) (lf 2483101701)) (node (lf 774711505958748292) (lf 7895990169053459496976) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1459221259480481796) (lf 9297978763947629002798) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7986798663) (lf 1004410480989077554) (lf 7986798663) (lf 7986798663))) (node (node (lf 5301739535) (lf 3375485) (lf 7453313365971596410930) (lf 5301739535)) (node (lf 8633913990596238000266) (lf 9298122862643030704144) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1513262256791076880) (lf 16912449588) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16577880243) (lf 14967079004) (lf 16577880243) (lf 16577880243))) (node (node (lf 3691175955) (lf 1116987276527599660) (lf 972880880585080892) (lf 3691175955)) (node (lf 92487031301390908245950482) (lf 9150539909450900865052) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 65426915254355) (lf 1080987063388209216) (lf 65426915254355) (lf 65426915254355)) (node (lf 1153060609606779068) (lf 972867685371379724) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 103914386186389) (lf 15033983072) (lf 14764834908) (lf 103914386186389)) (node (lf 94905178124558541550665754) (lf 9298167911833444024360) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980386013) (lf 105012488142856) (lf 16980386013) (lf 16980386013)) (node (lf 3391763) (lf 7748479269057321205780) (lf 3391763) (lf 3391763)))) (node (node (node (lf 2617319431) (lf 3178833) (lf 6789167522324991524902) (lf 2617319431)) (node (lf 8486322024707362447522) (lf 819734301314039824) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1035941177349128326) (lf 117659421818926) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449976939) (lf 14966816828) (lf 7449976939) (lf 7449976939))) (node (node (lf 1140973581) (lf 878294295977984016) (lf 118759201898546) (lf 1140973581)) (node (lf 33538124849165) (lf 8043537106642709839900) (lf 33538124849165) (lf 33538124849165)) (node (lf 50033483997203) (lf 123157516910646) (lf 50033483997203) (lf 50033483997203)) (node (lf 16577781943) (lf 6789140484234552836104) (lf 16577781943) (lf 16577781943))) (node (node (lf 14563860629) (lf 107214597963828) (lf 118760409858116) (lf 14563860629)) (node (lf 29140480991253) (lf 783718698434543656) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526963769429) (lf 136353669906516) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056383) (lf 972878680487821324) (lf 2056383) (lf 2056383))) (node (node (lf 221207) (lf 981902379597906006) (lf 221207) (lf 221207)) (node (lf 35738222026797) (lf 837764092986343468) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332555800657) (lf 122609505796108) (lf 53332555800657) (lf 53332555800657)) (node (lf 3178789) (lf 972858890352525332) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1188972292462395396) (lf 3408225) (lf 846767996390572070) (lf 1188972292462395396)) (node (lf 2751766537) (lf 9150422809263519252496) (lf 2751766537) (lf 2751766537)) (node (lf 14832771269) (lf 9150548926545760272430) (lf 14832771269) (lf 14832771269)) (node (lf 1957999) (lf 108864469794886) (lf 1957999) (lf 1957999))) (node (node (lf 3422724115) (lf 878294296783290396) (lf 114361557975096) (lf 3422724115)) (node (lf 131403384971431) (lf 837755296490618908) (lf 131403384971431) (lf 131403384971431)) (node (lf 8929206032956583854226) (lf 116560715481146) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136905708208312) (lf 6936804508817045258248) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 972878685320429716) (lf 981891933365026870) (lf 13288439878) (lf 972878685320429716)) (node (lf 93696104730988573316399126) (lf 8264961092519480180776) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 104576584825608357357961242) (lf 138555109113976) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8657969249) (lf 990906273405468684) (lf 8657969249) (lf 8657969249))) (node (node (lf 1826967) (lf 6420169578360718196752) (lf 1826967) (lf 1826967)) (node (lf 68723570810909) (lf 7896161321232462676012) (lf 68723570810909) (lf 68723570810909)) (node (lf 876645) (lf 1004403882979688484) (lf 876645) (lf 876645)) (node (lf 3457327) (lf 91270471270436) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1138823) (lf 3440955) (lf 8117414159328276348964) (lf 1138823)) (node (lf 1351843) (lf 9150341744470226436112) (lf 1351843) (lf 1351843)) (node (lf 1597507) (lf 11677368366) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 860288695306485802) (lf 1876069) (lf 1876069))) (node (node (lf 909820593553129611) (lf 3457393) (lf 846770195682263082) (lf 909820593553129611)) (node (lf 90068884478223274941366282) (lf 8265069165716397735952) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 113813078204559) (lf 116553870213172) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584161873) (lf 14966980688) (lf 7584161873) (lf 7584161873))) (node (node (lf 10182981046450943836164) (lf 954870334661230632) (lf 7969903270327254335548) (lf 10182981046450943836164)) (node (lf 4362444817) (lf 1116978477548437532) (lf 4362444817) (lf 4362444817)) (node (lf 117112149942421) (lf 963886874261880896) (lf 117112149942421) (lf 117112149942421)) (node (lf 2072701) (lf 74774039298056) (lf 2072701) (lf 2072701))) (node (node (lf 1286173) (lf 123151745310784) (lf 13959495760) (lf 1286173)) (node (lf 66524816023605) (lf 7896161319033439420456) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725718556701) (lf 860280996443275272) (lf 68725718556701) (lf 68725718556701)) (node (lf 3178761) (lf 90169885884436) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630618117) (lf 3162439) (lf 114360215797796) (lf 4630618117)) (node (lf 1026915284114751620) (lf 9297942718657935556624) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14295801989) (lf 8264979110216524578862) (lf 14295801989) (lf 14295801989)) (node (lf 16577781959) (lf 990896933328093234) (lf 16577781959) (lf 16577781959))) (node (node (lf 5301985295) (lf 3506557) (lf 103366038880306) (lf 5301985295)) (node (lf 3020251149) (lf 8855446040869469945872) (lf 3020251149) (lf 3020251149)) (node (lf 14027448465) (lf 1080987063388209204) (lf 14027448465) (lf 14027448465)) (node (lf 1126035163082014898) (lf 1826920) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 5838921751) (lf 878301994572759086) (lf 990895279363031100) (lf 5838921751)) (node (lf 133602945163411) (lf 9298167905236374257692) (lf 133602945163411) (lf 133602945163411)) (node (lf 103367511432038939215052822) (lf 1135039055815114816) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1007727) (lf 828753594659684364) (lf 1007727) (lf 1007727))) (node (node (lf 121506840682645) (lf 16913031292) (lf 121506840682645) (lf 121506840682645)) (node (lf 103916399583387) (lf 7822203208151649861676) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832803997) (lf 14966390792) (lf 14832803997) (lf 14832803997)) (node (lf 3293461) (lf 103364025614356) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9597689991) (lf 3424597) (lf 6936804525309719674918) (lf 9597689991)) (node (lf 1384489) (lf 7896026197850478526480) (lf 1384489) (lf 1384489)) (node (lf 58829174300683) (lf 136351119769646) (lf 58829174300683) (lf 58829174300683)) (node (lf 7181262891) (lf 1004413780731969604) (lf 7181262891) (lf 7181262891))) (node (node (lf 5435957261) (lf 878301992559493136) (lf 7231970454783723536440) (lf 5435957261)) (node (lf 103915460059301) (lf 94568469331996) (lf 103915460059301) (lf 103915460059301)) (node (lf 120410953392339) (lf 8855401025763917086774) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528440295513) (lf 90169080578056) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10805747849) (lf 113262784528436) (lf 107759388131396) (lf 10805747849)) (node (lf 33538661720085) (lf 8264925063722461151272) (lf 33538661720085) (lf 33538661720085)) (node (lf 14564384981) (lf 131955757547606) (lf 14564384981) (lf 14564384981)) (node (lf 1958111) (lf 891816085010481164) (lf 1958111) (lf 1958111))) (node (node (lf 86441664369572614215221262) (lf 1117010368419266646) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 68723570860085) (lf 954857684640202796) (lf 68723570860085) (lf 68723570860085)) (node (lf 106390194929471084095471648) (lf 14966161420) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3309861) (lf 81371109064724) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11342520455) (lf 3514795) (lf 107763280150566) (lf 11342520455)) (node (lf 57727112224777) (lf 963849490866372624) (lf 57727112224777) (lf 57727112224777)) (node (lf 14765654218) (lf 9150593962542034059310) (lf 14765654218) (lf 14765654218)) (node (lf 16175194347) (lf 13288333382) (lf 16175194347) (lf 16175194347))) (node (node (lf 10134659219) (lf 878301993364799516) (lf 990893080071340088) (lf 10134659219)) (node (lf 1071961176664260750) (lf 981870486713958428) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48933972369477) (lf 138550948364346) (lf 48933972369477) (lf 48933972369477)) (node (lf 8389615731) (lf 828737105206640648) (lf 8389615731) (lf 8389615731))) (node (node (lf 1269787) (lf 102258876825635) (lf 972888577166475338) (lf 1269787)) (node (lf 135802102669479) (lf 8264979106917989695528) (lf 135802102669479) (lf 135802102669479)) (node (lf 120410684874907) (lf 9150566961834990714964) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249050865) (lf 990907372917112844) (lf 17249050865) (lf 17249050865))) (node (node (lf 2214830097) (lf 702640711002193936) (lf 2214830097) (lf 2214830097)) (node (lf 139100906021021) (lf 9150539918246993887276) (lf 139100906021021) (lf 139100906021021)) (node (lf 106994141370981130044981282) (lf 909832139095752740) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309873) (lf 7305712384087305895972) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 90117) (lf 3375413) (lf 7305739405685070168100) (lf 90117)) (node (lf 6510092321) (lf 9150287701274697891856) (lf 6510092321) (lf 6510092321)) (node (lf 1135011022429847708) (lf 8855419034664868462636) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1876131) (lf 12819136548) (lf 1876131) (lf 1876131))) (node (node (lf 756683911430455428) (lf 3178857) (lf 114360350015526) (lf 756683911430455428)) (node (lf 101716168335525) (lf 1134986279256588304) (lf 101716168335525) (lf 101716168335525)) (node (lf 61028331806795) (lf 100059853537332) (lf 61028331806795) (lf 61028331806795)) (node (lf 16040943791) (lf 111063493083210) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161207443) (lf 963877533110681628) (lf 12348915768) (lf 14161207443)) (node (lf 3154485265) (lf 100066027552796) (lf 3154485265) (lf 3154485265)) (node (lf 51133264076869) (lf 14362001472) (lf 51133264076869) (lf 51133264076869)) (node (lf 8255266875) (lf 107761266884616) (lf 8255266875) (lf 8255266875))) (node (node (lf 6107389979) (lf 963877535123947578) (lf 13556842570) (lf 6107389979)) (node (lf 9076653869361651925142) (lf 1008898681950699560) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956382669815962) (lf 8855419057754612645974) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1157563659344281824) (lf 120953259130892) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 1597579) (lf 3408193) (lf 7969876235535350530084) (lf 1597579)) (node (lf 88255274414894044227608610) (lf 8855211853688846254096) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1614019) (lf 1080959575597154350) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 1004423674591936554) (lf 7315693605) (lf 7315693605))) (node (node (lf 9887580933094851559428) (lf 3408249) (lf 936842188229836842) (lf 9887580933094851559428)) (node (lf 102815948431499) (lf 8855391997673941401616) (lf 102815948431499) (lf 102815948431499)) (node (lf 8781650092016033906830) (lf 138546787123252) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140753663541456) (lf 14496292952) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 117108525670547) (lf 107213926858796) (lf 8117504244514963456060) (lf 117108525670547)) (node (lf 7583637521) (lf 123155772080156) (lf 7583637521) (lf 7583637521)) (node (lf 990910679573217476) (lf 981902372551442496) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 114852675792889672121417788) (lf 81371108376588) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51131384569877) (lf 13826023502) (lf 990910672257384536) (lf 51131384569877)) (node (lf 16711622839) (lf 9298113868637915480104) (lf 16711622839) (lf 16711622839)) (node (lf 121510733455517) (lf 882810539452432392) (lf 121510733455517) (lf 121510733455517)) (node (lf 3178765) (lf 801722104512135188) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074084997) (lf 3195211) (lf 972867686713983012) (lf 11074084997)) (node (lf 100617059377319) (lf 927820693310439440) (lf 100617059377319) (lf 100617059377319)) (node (lf 12027736550504854511682) (lf 963865983540789294) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 66528037642281) (lf 14966734898) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11745222795) (lf 3441023) (lf 936846586007912498) (lf 11745222795)) (node (lf 59926403964941) (lf 6346436651858344083484) (lf 59926403964941) (lf 59926403964941)) (node (lf 16174948497) (lf 954863182198341686) (lf 16174948497) (lf 16174948497)) (node (lf 16712130803) (lf 747672307484426248) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282159251) (lf 963877534318641198) (lf 7969885260326791331908) (lf 12282159251)) (node (lf 1089973376418857106) (lf 6862963506918730334248) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9076798002144061571222) (lf 131955220676686) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2105591) (lf 846770192460890124) (lf 2105591) (lf 2105591))) (node (node (lf 8117414157133615939732) (lf 1135020368882270286) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 7010609527555859234970) (lf 11543150636) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778327) (lf 105015306240012) (lf 778327) (lf 778327)) (node (lf 3490077) (lf 111060607123476) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355835527) (lf 3277145) (lf 828753598149492774) (lf 13355835527)) (node (lf 3825541159) (lf 9297978747454954586128) (lf 3825541159) (lf 3825541159)) (node (lf 14698537163) (lf 8043735274921919152174) (lf 14698537163) (lf 14698537163)) (node (lf 15772246187) (lf 122608700719172) (lf 15772246187) (lf 15772246187))) (node (node (lf 114909770817673) (lf 963877532305375248) (lf 7305793459875714990136) (lf 114909770817673)) (node (lf 12617883812) (lf 6862972507520915324956) (lf 12617883812) (lf 12617883812)) (node (lf 133604958691475) (lf 927843783054721082) (lf 133604958691475) (lf 133604958691475)) (node (lf 13872528070710259417176) (lf 7674593206973476683784) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 14564139157) (lf 138551552344116) (lf 8117504250012521594950) (lf 14564139157)) (node (lf 1499191) (lf 954855485616848936) (lf 1499191) (lf 1499191)) (node (lf 16711885013) (lf 136354072559706) (lf 16711885013) (lf 16711885013)) (node (lf 8658067577) (lf 103361072824332) (lf 8658067577) (lf 8658067577))) (node (node (lf 1826977) (lf 1080987068958376032) (lf 1826977) (lf 1826977)) (node (lf 35738221977629) (lf 116559775957036) (lf 35738221977629) (lf 35738221977629)) (node (lf 123709622460577) (lf 1004410478975811604) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326247) (lf 7231871364596804927524) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 155659) (lf 3359031) (lf 828752498369429540) (lf 155659)) (node (lf 1319057) (lf 756683905725431824) (lf 1319057) (lf 1319057)) (node (lf 516151) (lf 9150593961442522431532) (lf 516151) (lf 516151)) (node (lf 1892515) (lf 846767995786592294) (lf 1892515) (lf 1892515))) (node (node (lf 5033271307) (lf 3342697) (lf 118758396592166) (lf 5033271307)) (node (lf 828755251310133384) (lf 119856431841296) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 100949364644900102929465358) (lf 102258876825652) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8855513644349823500462) (lf 1004418179583852624) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7748434236364146507923) (lf 1135014318951071772) (lf 7453376421863937851452) (lf 7748434236364146507923)) (node (lf 7583686697) (lf 9297996768450533867548) (lf 7583686697) (lf 7583686697)) (node (lf 12544200349672429731908) (lf 16643981376) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16980599003) (lf 936823496532164616) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698127515) (lf 1135014320964337722) (lf 972891875701358672) (lf 14698127515)) (node (lf 35737953558581) (lf 113260972589096) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332555816989) (lf 8855446081551400173658) (lf 53332555816989) (lf 53332555816989)) (node (lf 3219847) (lf 884748) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1089541) (lf 3547567) (lf 7969885242734605287460) (lf 1089541)) (node (lf 95119098552453) (lf 783705504295010320) (lf 95119098552453) (lf 95119098552453)) (node (lf 1613893) (lf 7896026214343152943150) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 860288695843356722) (lf 1892455) (lf 1892455))) (node (node (lf 9887652997286160605188) (lf 3539321) (lf 118758665027626) (lf 9887652997286160605188)) (node (lf 6862972516324592599178) (lf 8265105194513416765456) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 62127843434513) (lf 15033172020) (lf 62127843434513) (lf 62127843434513)) (node (lf 7718199347) (lf 14764703807) (lf 7718199347) (lf 7718199347))) (node (node (lf 117108525670533) (lf 981891932693938220) (lf 945859283089244220) (lf 117108525670533)) (node (lf 11216124835160998084624) (lf 8043735265026314502172) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 990910679573102740) (lf 1135024762163740736) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 140754468946140) (lf 828752495148040204) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 85837127663781805736280076) (lf 14362894422) (lf 14496399448) (lf 85837127663781805736280076)) (node (lf 67623924949019) (lf 8265123222106065813544) (lf 67623924949019) (lf 67623924949019)) (node (lf 15101305045) (lf 936853734980976648) (lf 15101305045) (lf 15101305045)) (node (lf 3293453) (lf 101165002326036) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221798021) (lf 3359055) (lf 90167202086948) (lf 13221798021)) (node (lf 100617059360903) (lf 1008885487811067920) (lf 100617059360903) (lf 100617059360903)) (node (lf 127008023109831) (lf 1135002771931004974) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282196222757368004648) (lf 105015709368376) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 13892968591) (lf 1597475) (lf 115460666966066) (lf 13892968591)) (node (lf 4094009357) (lf 92369446043676) (lf 4094009357) (lf 4094009357)) (node (lf 63227757764691) (lf 1116992771199598646) (lf 63227757764691) (lf 63227757764691)) (node (lf 16577880279) (lf 6051198663690790535176) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429905047) (lf 1080971124630487086) (lf 115461874925636) (lf 14429905047)) (node (lf 31339638579221) (lf 8264916056523206393896) (lf 31339638579221) (lf 31339638579221)) (node (lf 53332287348821) (lf 119860995244116) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056439) (lf 846777889042399244) (lf 2056439) (lf 2056439))) (node (node (lf 270363) (lf 1080980466318344227) (lf 270363) (lf 270363)) (node (lf 9224227823600260169882) (lf 1135001672419278892) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827031) (lf 108864469516300) (lf 1827031) (lf 1827031)) (node (lf 3440927) (lf 114359142055956) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7305658333200028598407) (lf 3539291) (lf 7674692302657953431590) (lf 7305658333200028598407)) (node (lf 57728185999399) (lf 7896044212248988041232) (lf 57728185999399) (lf 57728185999399)) (node (lf 14027415749) (lf 8043744282121173909550) (lf 14027415749) (lf 14027415749)) (node (lf 13429788193594314407980) (lf 909835989198389318) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 936836693155233928) (lf 1080971122617221136) (lf 7748569360841078079544) (lf 936836693155233928)) (node (lf 7449468967) (lf 8855220867485170778140) (lf 7449468967) (lf 7449468967)) (node (lf 8929206034056162730178) (lf 1008908577555349562) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 140754200477912) (lf 7969759126551875895304) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 14564139145) (lf 927848737836482614) (lf 972886378411655238) (lf 14564139145)) (node (lf 93696104730989123407855654) (lf 819747495453573160) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51133398278219) (lf 138553498501216) (lf 51133398278219) (lf 51133398278219)) (node (lf 8658034801) (lf 972886377069330444) (lf 8658034801) (lf 8658034801))) (node (node (lf 1826971) (lf 1135039060579942512) (lf 1826971) (lf 1826971)) (node (lf 68723839311901) (lf 131952938975276) (lf 68723839311901) (lf 68723839311901)) (node (lf 9445746397716005126304) (lf 860280998322323492) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3309867) (lf 8117315080136474017828) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204357) (lf 3522871) (lf 7305757420083579682852) (lf 1204357)) (node (lf 319523) (lf 7822176171160722800656) (lf 319523) (lf 319523)) (node (lf 1564847) (lf 819750793317351470) (lf 1564847) (lf 1564847)) (node (lf 1990851) (lf 14966636582) (lf 1990851) (lf 1990851))) (node (node (lf 11476885643) (lf 3309933) (lf 11140956198) (lf 11476885643)) (node (lf 101166412513416) (lf 138548129792016) (lf 101166412513416) (lf 101166412513416)) (node (lf 131405666967755) (lf 1135009369000722484) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129722695761) (lf 122609506025552) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 29139004465157) (lf 107213658521640) (lf 8117459208518689669180) (lf 29139004465157)) (node (lf 4362444841) (lf 981870486714056732) (lf 4362444841) (lf 4362444841)) (node (lf 119311307530389) (lf 981897974504865856) (lf 119311307530389) (lf 119311307530389)) (node (lf 16846250203) (lf 972852293551194120) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698111115) (lf 113262784528448) (lf 990906274479308880) (lf 14698111115)) (node (lf 66524816023607) (lf 131952670539816) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725987057749) (lf 1004384089891045384) (lf 68725987057749) (lf 68725987057749)) (node (lf 3293443) (lf 7969732111551181389844) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630585349) (lf 3260741) (lf 7969930278730879074340) (lf 4630585349)) (node (lf 1026915284316102818) (lf 8264925050528321617936) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 11953940565910645915652) (lf 837765192497971246) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6912794663) (lf 891817741525762098) (lf 6912794663) (lf 6912794663))) (node (node (lf 3154239499) (lf 3391869) (lf 7674674294856513683506) (lf 3154239499)) (node (lf 8633913991695749628042) (lf 8265123208911926280208) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1513271052884099088) (lf 1080980466318344244) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16846315731) (lf 12818677864) (lf 16846315731) (lf 16846315731))) (node (node (lf 5838659603) (lf 1116999921515298860) (lf 972880880853516348) (lf 5838659603)) (node (lf 92487031319405306755432466) (lf 9298113862040845713436) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 48934106587159) (lf 1117015860944044096) (lf 48934106587159) (lf 48934106587159)) (node (lf 139104999932092) (lf 90166933094412) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 121506572230805) (lf 16107724912) (lf 884840) (lf 121506572230805)) (node (lf 94905178124558541550600218) (lf 9150666016837537234984) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101304989) (lf 122604674187272) (lf 15101304989) (lf 15101304989)) (node (lf 3178773) (lf 7969840197942238478356) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4764803079) (lf 3211601) (lf 765703203097755686) (lf 4764803079)) (node (lf 8486285992611741450374) (lf 100065222246416) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1035945575395639430) (lf 119858445107246) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8255283307) (lf 891820491177246788) (lf 8255283307) (lf 8255283307))) (node (node (lf 1140957193) (lf 878297594512916496) (lf 120958225186866) (lf 1140957193)) (node (lf 59927477723173) (lf 8264898035527627112476) (lf 59927477723173) (lf 59927477723173)) (node (lf 63228026216531) (lf 131953610063926) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577650871) (lf 7674584199774221926408) (lf 16577650871) (lf 16577650871))) (node (node (lf 12416376969) (lf 107214866432052) (lf 990899677141106756) (lf 12416376969)) (node (lf 33538930286629) (lf 95668786282536) (lf 33538930286629) (lf 33538930286629)) (node (lf 1549291054346977364) (lf 138552693194836) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 2023663) (lf 101162049536012) (lf 2023663) (lf 2023663))) (node (node (lf 778267) (lf 1008923977362178134) (lf 778267) (lf 778267)) (node (lf 35738222026781) (lf 102266124582956) (lf 35738222026781) (lf 35738222026781)) (node (lf 106390194929471084095537232) (lf 122610042732556) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3195173) (lf 118757188632596) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1188972292932182022) (lf 3440993) (lf 846767996659007526) (lf 1188972292932182022)) (node (lf 7046766629) (lf 9297996761853464100880) (lf 7046766629) (lf 7046766629)) (node (lf 120960239354052) (lf 9298122879135705120814) (lf 120960239354052) (lf 120960239354052)) (node (lf 7584211023) (lf 108864469827654) (lf 7584211023) (lf 7584211023))) (node (node (lf 5570207763) (lf 878296495806578716) (lf 115461069619256) (lf 5570207763)) (node (lf 131403384971407) (lf 85766202359836) (lf 131403384971407) (lf 131403384971407)) (node (lf 8929206034056095482002) (lf 123157785346106) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153058410315055288) (lf 7231952413996934955016) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 972878684649324680) (lf 1008913531129298998) (lf 936859780415881290) (lf 972878684649324680)) (node (lf 101717107957927) (lf 9150404808059149271080) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357895706) (lf 8043744299713359953998) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8657969217) (lf 114356189265932) (lf 8657969217) (lf 8657969217))) (node (node (lf 1564815) (lf 702640710196887568) (lf 1564815) (lf 1564815)) (node (lf 68723570745373) (lf 8043735273822407524396) (lf 68723570745373) (lf 68723570745373)) (node (lf 876647) (lf 882810541331480612) (lf 876647) (lf 876647)) (node (lf 3178801) (lf 6936741473815424745508) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1204359) (lf 3506491) (lf 846766896878944292) (lf 1204359)) (node (lf 1368227) (lf 6420241635954756255760) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 927837185984856110) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 882810541734133802) (lf 7315726437) (lf 7315726437))) (node (node (lf 15944059559947) (lf 3482023) (lf 108863060230186) (lf 15944059559947)) (node (lf 90068884532266470469812234) (lf 9150512881256066826256) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8781650092566125297862) (lf 117653516058676) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 111225898279995991999184976) (lf 14093533247) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 10182981059645083369476) (lf 963877533915988008) (lf 8117477222917199183932) (lf 10182981059645083369476)) (node (lf 7583834157) (lf 1134992876326354972) (lf 7583834157) (lf 7583834157)) (node (lf 121510599237829) (lf 1008922871206674496) (lf 121510599237829) (lf 121510599237829)) (node (lf 68726792364093) (lf 9127657480) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 33537051025421) (lf 123158389325888) (lf 13959528528) (lf 33537051025421)) (node (lf 66524279119913) (lf 8043735271623384268840) (lf 66524279119913) (lf 66524279119913)) (node (lf 15101305051) (lf 1004396184519131144) (lf 15101305051) (lf 15101305051)) (node (lf 3211529) (lf 6789149498030877360148) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483200005) (lf 3211591) (lf 7969939285930133831716) (lf 2483200005)) (node (lf 1368103) (lf 819734300642934800) (lf 1368103) (lf 1368103)) (node (lf 15369543813) (lf 9150422825756193669166) (lf 15369543813) (lf 15369543813)) (node (lf 16577781927) (lf 105015306715186) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731956875) (lf 3539325) (lf 107764085456946) (lf 9731956875)) (node (lf 7315234859) (lf 9150593946049359642640) (lf 7315234859) (lf 7315234859)) (node (lf 132506252353743) (lf 1135039055815114804) (lf 132506252353743) (lf 132506252353743)) (node (lf 2023543) (lf 884831) (lf 2023543) (lf 2023543))) (node (node (lf 1237139) (lf 878304193596047406) (lf 120958896275516) (lf 1237139)) (node (lf 133603213598867) (lf 9298239962830412316700) (lf 133603213598867) (lf 133603213598867)) (node (lf 119311441748167) (lf 1135043453861691456) (lf 119311441748167) (lf 119311441748167)) (node (lf 1007679) (lf 972868784883023884) (lf 1007679) (lf 1007679))) (node (node (lf 121508719763613) (lf 954876383787122766) (lf 121508719763613) (lf 121508719763613)) (node (lf 138001394393259) (lf 8855220876281263800364) (lf 138001394393259) (lf 138001394393259)) (node (lf 16980353181) (lf 105013292728332) (lf 16980353181) (lf 16980353181)) (node (lf 3326229) (lf 882786897804951572) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10134560903) (lf 3490133) (lf 7231952430489609371686) (lf 10134560903)) (node (lf 2751782949) (lf 8043600150440423374864) (lf 2751782949) (lf 2751782949)) (node (lf 12175328519692063694914) (lf 138550143057966) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040943819) (lf 1004417079266902084) (lf 16040943819) (lf 16040943819))) (node (node (lf 5435957257) (lf 878304191582781456) (lf 7674692312553558081592) (lf 5435957257)) (node (lf 103365704237220) (lf 8043555121041219354652) (lf 103365704237220) (lf 103365704237220)) (node (lf 133605092925651) (lf 8855446061760190873654) (lf 133605092925651) (lf 133605092925651)) (node (lf 66528440295481) (lf 6272640657369000624136) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12416458901) (lf 116561319460916) (lf 13154189380) (lf 12416458901)) (node (lf 93089501971846011145191444) (lf 8855220874082240544808) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15101272279) (lf 136353804124246) (lf 15101272279) (lf 15101272279)) (node (lf 1958079) (lf 936852081955274764) (lf 1958079) (lf 1958079))) (node (node (lf 1319067) (lf 1135024766928781398) (lf 1319067) (lf 1319067)) (node (lf 33539064438813) (lf 1080958476085624876) (lf 33539064438813) (lf 33539064438813)) (node (lf 106390194929471083827036192) (lf 778252) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3326245) (lf 9932963860) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9731907717) (lf 3539297) (lf 909818391173873702) (lf 9731907717)) (node (lf 3825541129) (lf 981863889644290064) (lf 3825541129) (lf 3825541129)) (node (lf 14765605060) (lf 9298167915131978907694) (lf 14765605060) (lf 14765605060)) (node (lf 16175194343) (lf 14966898758) (lf 16175194343) (lf 16175194343))) (node (node (lf 10403094675) (lf 878304192388087836) (lf 990893080339775544) (lf 10403094675)) (node (lf 1071961176664227982) (lf 1008892084880834588) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48933972369429) (lf 9298113878533520130106) (lf 48933972369429) (lf 48933972369429)) (node (lf 8389615723) (lf 101164197019656) (lf 8389615723) (lf 8389615723))) (node (node (lf 1946378259) (lf 102259078201402) (lf 972888577434910794) (lf 1946378259)) (node (lf 100617327796375) (lf 8855274917277769089064) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675210) (lf 9298140914424935563348) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249050849) (lf 14093533196) (lf 17249050849) (lf 17249050849))) (node (node (lf 4362346525) (lf 85771570872336) (lf 4362346525) (lf 4362346525)) (node (lf 139100905906333) (lf 9298113870836938735660) (lf 139100905906333) (lf 139100905906333)) (node (lf 1892581) (lf 1004413778584485924) (lf 1892581) (lf 1892581)) (node (lf 3326257) (lf 7748434241857140441124) (lf 3326257) (lf 3326257)))))) (node (node (node (node (node (lf 548869) (lf 3391797) (lf 7453313358275015016484) (lf 548869)) (node (lf 1319069) (lf 9297861653864642740240) (lf 1319069) (lf 1319069)) (node (lf 138551150084252) (lf 9150566939844758159404) (lf 138551150084252) (lf 138551150084252)) (node (lf 1925351) (lf 11006631972) (lf 1925351) (lf 1925351))) (node (node (lf 1138699) (lf 3211625) (lf 115459861659686) (lf 1138699)) (node (lf 92919941079177) (lf 113259361976336) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535523139599) (lf 12214255668) (lf 44535523139599) (lf 44535523139599)) (node (lf 16040911055) (lf 122609103372362) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013756563) (lf 981891931620196380) (lf 7305793462074738245692) (lf 12013756563)) (node (lf 7583686701) (lf 837755296893321244) (lf 7583686701) (lf 7583686701)) (node (lf 51133264076821) (lf 14630469696) (lf 51133264076821) (lf 51133264076821)) (node (lf 8255135803) (lf 7969885227341442498568) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537361555) (lf 1008913531397734458) (lf 13556875338) (lf 10537361555)) (node (lf 9076653869361651826838) (lf 1080956277062369320) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 8855446079352376918102) (lf 1810525) (lf 1810525)) (node (lf 3162371) (lf 120953527566348) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335443) (lf 3440961) (lf 882795693897973796) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 783705503489703952) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630403) (lf 1135002771930906670) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 105014769844266) (lf 6778560549) (lf 6778560549))) (node (node (lf 9887652990688889487364) (lf 3424633) (lf 114360618450986) (lf 9887652990688889487364)) (node (lf 129205167038635) (lf 9150539902853831098384) (lf 129205167038635) (lf 129205167038635)) (node (lf 1712209) (lf 14227767348) (lf 1712209) (lf 1712209)) (node (lf 140753663541456) (lf 14967046232) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 10537312389) (lf 878304193461829676) (lf 936852083566051388) (lf 10537312389)) (node (lf 7583834129) (lf 131951865233436) (lf 7583834129) (lf 7583834129)) (node (lf 990910679573217428) (lf 1008923970718318656) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 14020102025498287898684) (lf 9932275724) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 51131384569869) (lf 14228414548) (lf 120960775323736) (lf 51131384569869)) (node (lf 16711622825) (lf 8265105207707556298792) (lf 16711622825) (lf 16711622825)) (node (lf 16980353243) (lf 1004410478170505224) (lf 16980353243) (lf 16980353243)) (node (lf 3195149) (lf 97866467393556) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221568645) (lf 3244363) (lf 118758262374436) (lf 13221568645)) (node (lf 96218610196615) (lf 954842291477315600) (lf 96218610196615) (lf 96218610196615)) (node (lf 12027664488512300269574) (lf 1008901980485582894) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13282196226605860044900) (lf 972882535221231672) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 13892706443) (lf 3473791) (lf 936846586276347954) (lf 13892706443)) (node (lf 4094009381) (lf 6715371533333206204444) (lf 4094009381) (lf 4094009381)) (node (lf 1080987069898670224) (lf 963870381587300406) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16712130791) (lf 828737101985054728) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429642899) (lf 1008901980485435427) (lf 108864805060676) (lf 14429642899)) (node (lf 8929061901273685835922) (lf 774711499179786280) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798002144061472918) (lf 136353267253326) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2105583) (lf 972870983906312204) (lf 2105583) (lf 2105583))) (node (node (lf 990895282853224602) (lf 963886881576763476) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 9224227824150620029098) (lf 954857684640104492) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778319) (lf 105015708942348) (lf 778319) (lf 778319)) (node (lf 3522845) (lf 8117504222524730900500) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208417415) (lf 3359067) (lf 101166210285606) (lf 11208417415)) (node (lf 2751782921) (lf 837748699823554576) (lf 2751782921) (lf 2751782921)) (node (lf 15772278987) (lf 8855392014166615818286) (lf 15772278987) (lf 15772278987)) (node (lf 1126030764498567338) (lf 13154902084) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 87970662170760) (lf 981891930814890000) (lf 7674728341350577111096) (lf 87970662170760)) (node (lf 1433647) (lf 783712101364776988) (lf 1433647) (lf 1433647)) (node (lf 133605361377491) (lf 954865381221597242) (lf 133605361377491) (lf 133605361377491)) (node (lf 13872528070710259417144) (lf 747672311913824264) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12416458889) (lf 100059853537315) (lf 114362497499206) (lf 12416458889)) (node (lf 31339772698647) (lf 1008898681950601256) (lf 31339772698647) (lf 31339772698647)) (node (lf 16711950553) (lf 138553095848026) (lf 16711950553) (lf 16711950553)) (node (lf 8658067569) (lf 103361341259788) (lf 8658067569) (lf 8658067569))) (node (node (lf 1269911) (lf 1117015865977405536) (lf 1269911) (lf 1269911)) (node (lf 68723839311925) (lf 117659287601196) (lf 68723839311925) (lf 68723839311925)) (node (lf 9445746397716005191888) (lf 105013293449236) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3162411) (lf 7453232293481722200100) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408183) (lf 828752498637864996) (lf 77978150488493595035746308)) (node (lf 1843361) (lf 6862945479326081286160) (lf 1843361) (lf 1843361)) (node (lf 516143) (lf 9298167914032467279916) (lf 516143) (lf 516143)) (node (lf 1990891) (lf 1004410480183771174) (lf 1990891) (lf 1990891))) (node (node (lf 5033517067) (lf 3178861) (lf 990883184466690086) (lf 5033517067)) (node (lf 101166412513444) (lf 123154966773776) (lf 101166412513444) (lf 101166412513444)) (node (lf 100949364644900102929432590) (lf 12482723892) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1974385) (lf 1004421478118785104) (lf 1974385) (lf 1974385))) (node (node (lf 1220629) (lf 878297596123529256) (lf 7674737350748855124028) (lf 1220629)) (node (lf 4362461201) (lf 10469507100) (lf 4362461201) (lf 4362461201)) (node (lf 12544200349672429731860) (lf 16912449600) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16980598971) (lf 114358336749576) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550627475) (lf 524323) (lf 972891875969794128) (lf 12550627475)) (node (lf 31339772813353) (lf 116559507521576) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725718605909) (lf 9298167939321234718810) (lf 68725718605909) (lf 68725718605909)) (node (lf 3227907) (lf 6125057704176870785044) (lf 3227907) (lf 3227907)))) (node (node (node (lf 872488965) (lf 3178821) (lf 108862657576996) (lf 872488965)) (node (lf 125905692598437) (lf 95667175669776) (lf 125905692598437) (lf 125905692598437)) (node (lf 1459221260487139394) (lf 8264961095818015064110) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7047274567) (lf 846774592856358962) (lf 7047274567) (lf 7047274567))) (node (node (lf 1171471) (lf 3187075) (lf 6936804531906789441586) (lf 1171471)) (node (lf 8633913991695816810658) (lf 8855401004873196158992) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 62128917192721) (lf 16107044916) (lf 62128917192721) (lf 62128917192721)) (node (lf 13651140118578511626290) (lf 14765514844) (lf 13651140118578511626290) (lf 13651140118578511626290))) (node (node (lf 954848892909928580) (lf 1008900885470511148) (lf 115461338054716) (lf 954848892909928580)) (node (lf 1466419) (lf 8265096193911231774748) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 1008926169741606976) (lf 1761367) (lf 1761367)) (node (lf 140754468946108) (lf 846766893925957644) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 85837127663780156267462668) (lf 14631329882) (lf 120953527664732) (lf 85837127663780156267462668)) (node (lf 94902964506261946789871642) (lf 8855419032465845207080) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 139103322218709) (lf 1004418174752014344) (lf 139103322218709) (lf 139103322218709)) (node (lf 3326221) (lf 7231970434992514236436) (lf 3326221) (lf 3326221)))) (node (node (node (lf 882795696851320965) (lf 3457359) (lf 11006705700) (lf 882795696851320965)) (node (lf 127005875364007) (lf 1080943082922737680) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035945575865442498) (lf 113261375242286) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13282196226605860044840) (lf 12819300408) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 7600842263877932630150) (lf 123158389325859) (lf 8117540267814424346674) (lf 7600842263877932630150)) (node (lf 7315365933) (lf 7822176177757792567324) (lf 7315365933) (lf 7315365933)) (node (lf 47834460741651) (lf 1135007169977516086) (lf 47834460741651) (lf 47834460741651)) (node (lf 16577880247) (lf 81372987424776) (lf 16577880247) (lf 16577880247))) (node (node (lf 10134659209) (lf 1116999921649516590) (lf 972885278631592004) (lf 10134659209)) (node (lf 33538661834789) (lf 8855211866882985787432) (lf 33538661834789) (lf 33538661834789)) (node (lf 66526426882133) (lf 123159530176596) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056431) (lf 882806686598234124) (lf 2056431) (lf 2056431))) (node (node (lf 270359) (lf 1080980471888609364) (lf 270359) (lf 270359)) (node (lf 1548349) (lf 819749694476828716) (lf 1548349) (lf 1548349)) (node (lf 1827023) (lf 122608834625548) (lf 1827023) (lf 1827023)) (node (lf 3490079) (lf 115458653700116) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1122313) (lf 3318163) (lf 7969840207837843128358) (lf 1122313)) (node (lf 57727112241161) (lf 8264979093723850162192) (lf 57727112241161) (lf 57727112241161)) (node (lf 14832771275) (lf 8265105211006091182126) (lf 14832771275) (lf 14832771275)) (node (lf 13429788191944845590572) (lf 1004417079401119814) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 114359947894920) (lf 1116999919636250640) (lf 936849884542795832) (lf 114359947894920)) (node (lf 91277957943849737030778894) (lf 9150368772665060474908) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8043744303020015894674) (lf 1080966172667019322) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140754200477880) (lf 765686710423339016) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 828750302433935496) (lf 954870335600754742) (lf 118760544075846) (lf 828750302433935496)) (node (lf 93696104730989123407855638) (lf 100066832859176) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 67626072694859) (lf 136355548954736) (lf 67626072694859) (lf 67626072694859)) (node (lf 8658034785) (lf 13288128524) (lf 8658034785) (lf 8658034785))) (node (node (lf 1237135) (lf 1135043458626453624) (lf 1237135) (lf 1237135)) (node (lf 33538661785629) (lf 136350985551916) (lf 33538661785629) (lf 33538661785629)) (node (lf 9445746397715736690848) (lf 860285396368900132) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3326251) (lf 747687705076613156) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 7674692301558441803812) (lf 1335429)) (node (lf 352291) (lf 8043537100045640073232) (lf 352291) (lf 352291)) (node (lf 4362575929) (lf 837765192095268910) (lf 4362575929) (lf 4362575929)) (node (lf 1990819) (lf 860285396771553322) (lf 1990819) (lf 1990819))) (node (node (lf 13624369291) (lf 3342701) (lf 97867943788586) (lf 13624369291)) (node (lf 101166412497032) (lf 7822347307946563190800) (lf 101166412497032) (lf 101166412497032)) (node (lf 131405666967751) (lf 524340) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584194665) (lf 13959299135) (lf 7584194665) (lf 7584194665))) (node (node (lf 46732801187861) (lf 11275624488) (lf 108864268189756) (lf 46732801187861)) (node (lf 3020234769) (lf 1008892084880932892) (lf 3020234769) (lf 3020234769)) (node (lf 121510330785989) (lf 1008919572671742016) (lf 121510330785989) (lf 121510330785989)) (node (lf 16846119099) (lf 118756383326216) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698373275) (lf 117660831105088) (lf 120960238452816) (lf 14698373275)) (node (lf 66524279136297) (lf 136350717116456) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332555767837) (lf 860277697908342792) (lf 53332555767837) (lf 53332555767837)) (node (lf 3318163) (lf 738671709728833556) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409392645) (lf 3293509) (lf 936838889426518052) (lf 1409392645)) (node (lf 8412490009117514285188) (lf 8855220860888101011472) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11953940565910645915652) (lf 7822257252446690033710) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911047) (lf 909832140035276850) (lf 16040911047) (lf 16040911047))) (node (node (lf 5301723147) (lf 3416479) (lf 101167015591986) (lf 5301723147)) (node (lf 1417261) (lf 8855419019271705673744) (lf 1417261) (lf 1417261)) (node (lf 15101206735) (lf 1135023662652096564) (lf 15101206735) (lf 15101206735)) (node (lf 16846315699) (lf 1564776) (lf 16846315699) (lf 16846315699))) (node (node (lf 3691175943) (lf 1135014320024813612) (lf 118759872987196) (lf 3691175943)) (node (lf 102816619585683) (lf 8265123215508996046876) (lf 102816619585683) (lf 102816619585683)) (node (lf 48934106488855) (lf 1135030259721961536) (lf 48934106488855) (lf 48934106488855)) (node (lf 140754468700348) (lf 90167201529868) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 121508719730843) (lf 16644333688) (lf 121508719730843) (lf 121508719730843)) (node (lf 103916399648939) (lf 783720897457799212) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103322218653) (lf 12818907144) (lf 139103322218653) (lf 139103322218653)) (node (lf 3227925) (lf 846758100785922068) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4764917767) (lf 3244369) (lf 93469628776486) (lf 4764917767)) (node (lf 8486322021408760414342) (lf 7600878292670588829712) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8486466157489704943750) (lf 123156980039726) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742795) (lf 1004411581708681284) (lf 7315742795) (lf 7315742795))) (node (node (lf 44531361882121) (lf 107212047810576) (lf 11946229810) (lf 44531361882121)) (node (lf 59926403915789) (lf 8855193845887406506012) (lf 59926403915789) (lf 59926403915789)) (node (lf 50033618214931) (lf 136351656640566) (lf 50033618214931) (lf 50033618214931)) (node (lf 9150697582724241866934) (lf 7969732104954111623176) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14563860617) (lf 13086752820) (lf 990899677409542212) (lf 14563860617)) (node (lf 33538930286613) (lf 7822203205952626606120) (lf 33538930286613) (lf 33538930286613)) (node (lf 1549304248486510676) (lf 119861129461846) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 2023647) (lf 101162317971468) (lf 2023647) (lf 2023647))) (node (node (lf 188431) (lf 1080981565829988387) (lf 188431) (lf 188431)) (node (lf 68723839311931) (lf 9297996777246626889772) (lf 68723839311931) (lf 68723839311931)) (node (lf 106389051217826615441096736) (lf 12818645004) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3227941) (lf 990873289130475540) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1188972292932182020) (lf 3473761) (lf 103365233573926) (lf 1188972292932182020)) (node (lf 31338833158153) (lf 9664200720) (lf 31338833158153) (lf 31338833158153)) (node (lf 120960239354052) (lf 8265123225404600696878) (lf 120960239354052) (lf 120960239354052)) (node (lf 7584210991) (lf 122608834936902) (lf 7584210991) (lf 7584210991))) (node (node (lf 5570453523) (lf 878297595318222876) (lf 972878681561825336) (lf 5570453523)) (node (lf 855780147877691534) (lf 10469408796) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1744981) (lf 131953878499386) (lf 1744981) (lf 1744981)) (node (lf 140754200232120) (lf 7674674271766769500168) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 972878685320429704) (lf 1116999922186387510) (lf 114362765934666) (lf 972878685320429704)) (node (lf 101717107957911) (lf 837761893963087912) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439179) (lf 8855401042256591503444) (lf 121510733439179) (lf 121510733439179)) (node (lf 8657838145) (lf 114356457701388) (lf 8657838145) (lf 8657838145))) (node (node (lf 1826959) (lf 6715317483540607893520) (lf 1826959) (lf 1826959)) (node (lf 103916399599773) (lf 8265096202707324796972) (lf 103916399599773) (lf 103916399599773)) (node (lf 942187) (lf 891817740586237988) (lf 942187) (lf 942187)) (node (lf 3211569) (lf 7674611236765148987428) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1335431) (lf 3522875) (lf 846766897147379748) (lf 1335431)) (node (lf 1400995) (lf 774698304234946576) (lf 1400995) (lf 1400995)) (node (lf 581699) (lf 954858784151732270) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 1004410480452206634) (lf 7047258181) (lf 7047258181))) (node (node (lf 15944059559941) (lf 3424627) (lf 7969930282029413957674) (lf 15944059559941)) (node (lf 102816082665643) (lf 9298086833846011674640) (lf 102816082665643) (lf 102816082665643)) (node (lf 8191291231262545068174) (lf 119852807749684) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140753663541456) (lf 14966997074) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 83418980840616371454885892) (lf 1008913530189774888) (lf 909830485801779260) (lf 83418980840616371454885892)) (node (lf 7583670289) (lf 116558702215196) (lf 7583670289) (lf 7583670289)) (node (lf 121510599237781) (lf 1080980466318344256) (lf 121510599237781) (lf 121510599237781)) (node (lf 14020102025499227553884) (lf 738671705165299724) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 33537319477261) (lf 131954482479168) (lf 118761349382226) (lf 33537319477261)) (node (lf 66524816023593) (lf 8265096200508301541416) (lf 66524816023593) (lf 66524816023593)) (node (lf 139103322218715) (lf 860285394489851912) (lf 139103322218715) (lf 139103322218715)) (node (lf 3227913) (lf 7969741118750436147220) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630683653) (lf 3227975) (lf 115459727441956) (lf 4630683653)) (node (lf 88859811120685952419553314) (lf 837748699420852240) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1026937276495052932) (lf 9297996778346138517550) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15503777959) (lf 11945893938) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731956871) (lf 3359103) (lf 108863597101106) (lf 9731956871)) (node (lf 24741897609229) (lf 9298167898639304491024) (lf 24741897609229) (lf 24741897609229)) (node (lf 132505178595473) (lf 837769590544482358) (lf 132505178595473) (lf 132505178595473)) (node (lf 8121147479) (lf 1826924) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237127) (lf 107214061174830) (lf 103361341620284) (lf 1237127)) (node (lf 837769598262853778) (lf 6420241649148895789096) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 135804250415315) (lf 116562057658446) (lf 135804250415315) (lf 135804250415315)) (node (lf 909375) (lf 91266444738572) (lf 909375) (lf 909375))) (node (node (lf 121508719730837) (lf 963883583041880142) (lf 121508719730837) (lf 121508719730837)) (node (lf 138001394393243) (lf 819749693805723692) (lf 138001394393243) (lf 138001394393243)) (node (lf 9298167940976811344028) (lf 122605478772748) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3375389) (lf 882786898073387028) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208302727) (lf 3408215) (lf 7674674288259443916838) (lf 11208302727)) (node (lf 31338833174565) (lf 8264961079325340647440) (lf 31338833174565) (lf 31338833174565)) (node (lf 12175256455500754599946) (lf 8265069182209072152622) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040943787) (lf 1004418178778546244) (lf 16040943787) (lf 16040943787))) (node (node (lf 5436088337) (lf 107212047908880) (lf 846777891995222072) (lf 5436088337)) (node (lf 11611226276) (lf 8264916049926136627228) (lf 11611226276) (lf 11611226276)) (node (lf 118211795902611) (lf 9150593966940080570422) (lf 118211795902611) (lf 118211795902611)) (node (lf 70926621024345) (lf 6567788562548890320904) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 14563942549) (lf 117660831105076) (lf 13154222148) (lf 14563942549)) (node (lf 11363464596172608782372) (lf 9150368779262130241576) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 16711885015) (lf 138552827412566) (lf 16711885015) (lf 16711885015)) (node (lf 1827007) (lf 945859281344233484) (lf 1827007) (lf 1827007))) (node (node (lf 1319063) (lf 1008926176385433690) (lf 1319063) (lf 1319063)) (node (lf 68723570860077) (lf 1116987273641459756) (lf 68723570860077) (lf 68723570860077)) (node (lf 123709890961617) (lf 1826828) (lf 123709890961617) (lf 123709890961617)) (node (lf 3162407) (lf 9932996628) (lf 3162407) (lf 3162407)))) (node (node (node (lf 92918464454789) (lf 3162467) (lf 7969930279830390702118) (lf 92918464454789)) (node (lf 7046897705) (lf 1008885487811166224) (lf 7046897705) (lf 7046897705)) (node (lf 14765654212) (lf 9150666020136072118318) (lf 14765654212) (lf 14765654212)) (node (lf 16175194319) (lf 1004417079669555274) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013707411) (lf 13087506460) (lf 120958627840056) (lf 12013707411)) (node (lf 8781505959233624260750) (lf 1080949679992504348) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132995625029) (lf 8855446063959214129210) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389615707) (lf 7969840191345168711688) (lf 8389615707) (lf 8389615707))) (node (node (lf 3959660571) (lf 107214866481210) (lf 118760812511306) (lf 3959660571)) (node (lf 135801968418983) (lf 11274813480) (lf 135801968418983) (lf 135801968418983)) (node (lf 8191345281055680184474) (lf 9150593983432754987092) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249018097) (lf 990910671452045324) (lf 17249018097) (lf 17249018097))) (node (node (lf 6509830173) (lf 7895909104260166680592) (lf 6509830173) (lf 6509830173)) (node (lf 103916332482716) (lf 8265105209906579554348) (lf 103916332482716) (lf 103916332482716)) (node (lf 1925349) (lf 105014367158308) (lf 1925349) (lf 1925349)) (node (lf 3162419) (lf 97867541135396) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 90119) (lf 3424565) (lf 7969822192339821985828) (lf 90119)) (node (lf 10805813393) (lf 6346436645261274316816) (lf 10805813393) (lf 10805813393)) (node (lf 532543) (lf 9298140892434703007788) (lf 532543) (lf 532543)) (node (lf 1990887) (lf 14966620196) (lf 1990887) (lf 1990887))) (node (node (lf 1006739467) (lf 3228009) (lf 972868785957175334) (lf 1006739467)) (node (lf 101716168335497) (lf 116557896908816) (lf 101716168335497) (lf 101716168335497)) (node (lf 61028197556295) (lf 954863182198259764) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040911023) (lf 13556768842) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161240211) (lf 1008913529384468508) (lf 7748515319844572790844) (lf 14161240211)) (node (lf 4362461225) (lf 102265050841116) (lf 4362461225) (lf 4362461225)) (node (lf 48933972254741) (lf 15033172032) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980599027) (lf 7969903241739952013320) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537361547) (lf 1080971125435793466) (lf 8117513262709334491216) (lf 10537361547)) (node (lf 9076653868811560468630) (lf 1116985074618204200) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555817045) (lf 9150593984532266614870) (lf 53332555817045) (lf 53332555817045)) (node (lf 3187075) (lf 14764703756) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597587) (lf 3506497) (lf 882795694166409252) (lf 1597587)) (node (lf 88255274414891845003001860) (lf 6715398548333900709904) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1663171) (lf 819750793988456494) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 122606955888682) (lf 15369543845) (lf 15369543845))) (node (node (lf 9887652997286160605194) (lf 3449251) (lf 115460130095146) (lf 9887652997286160605194)) (node (lf 102816082649227) (lf 9298113855443775946768) (lf 102816082649227) (lf 102816082649227)) (node (lf 62128917192783) (lf 14362001460) (lf 62128917192783) (lf 62128917192783)) (node (lf 17181843664) (lf 120959097733212) (lf 17181843664) (lf 17181843664))) (node (node (lf 14295474325) (lf 11544059948) (lf 936852083834486844) (lf 14295474325)) (node (lf 11216124835161132335144) (lf 136349911810076) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 972894631594852500) (lf 1080981565829988416) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 139105067049149) (lf 747687700647411724) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 85835946946058649289785356) (lf 14228676692) (lf 118754504409176) (lf 85835946946058649289785356)) (node (lf 136351858475176) (lf 8855401018067335692328) (lf 136351858475176) (lf 136351858475176)) (node (lf 14832853149) (lf 891817738707189768) (lf 14832853149) (lf 14832853149)) (node (lf 3244301) (lf 7453313349478921994260) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074183301) (lf 3293515) (lf 990882084955062308) (lf 11074183301)) (node (lf 127005338443943) (lf 963849490866274320) (lf 127005338443943) (lf 127005338443943)) (node (lf 12027736546106338197510) (lf 1080959575597252654) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 108807751488355205487820840) (lf 1004421476508172344) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 11745222791) (lf 3506559) (lf 114361155321906) (lf 11745222791)) (node (lf 3020201997) (lf 6862945485923151052828) (lf 3020201997) (lf 3020201997)) (node (lf 1728595) (lf 1008906378532094006) (lf 1728595) (lf 1728595)) (node (lf 16712130775) (lf 972852292208394248) (lf 16712130775) (lf 16712130775))) (node (node (lf 12282159239) (lf 1008901980485607470) (lf 909834884116725828) (lf 12282159239)) (node (lf 33538930286643) (lf 94569274638376) (lf 33538930286643) (lf 33538930286643)) (node (lf 9076798001593970114710) (lf 138552290541646) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105567) (lf 93465736462348) (lf 2105567) (lf 2105567))) (node (node (lf 990895282651873428) (lf 981901280086278228) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 9224227824150620029082) (lf 1008900880973856812) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843423) (lf 107764957872140) (lf 1843423) (lf 1843423)) (node (lf 3359007) (lf 936830093333495828) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355901063) (lf 3391835) (lf 7231970444888118886438) (lf 13355901063)) (node (lf 7046766631) (lf 102264245534736) (lf 7046766631) (lf 7046766631)) (node (lf 14698504331) (lf 9150539919346505515054) (lf 14698504331) (lf 14698504331)) (node (lf 110016824881924623630630956) (lf 13154115652) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 114358941237384) (lf 1008895936393117712) (lf 882806689282687032) (lf 114358941237384)) (node (lf 3154468903) (lf 95667980976156) (lf 3154468903) (lf 3154468903)) (node (lf 120410953375891) (lf 963872580610555962) (lf 120410953375891) (lf 120410953375891)) (node (lf 13872528070710259286072) (lf 747672312182259720) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 14563942537) (lf 100060054945846) (lf 115462009143366) (lf 14563942537)) (node (lf 65424767508519) (lf 1080956277062271016) (lf 65424767508519) (lf 65424767508519)) (node (lf 1117015867454570708) (lf 131956428636256) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 8658067553) (lf 12616957964) (lf 8658067553) (lf 8658067553))) (node (node (lf 1269903) (lf 1135030264486920288) (lf 1269903) (lf 1269903)) (node (lf 35738221912093) (lf 119858310889516) (lf 35738221912093) (lf 35738221912093)) (node (lf 8302034753247350751392) (lf 122605479493652) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3195179) (lf 7674593222366639472676) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1106053) (lf 3424567) (lf 101166076067876) (lf 1106053)) (node (lf 15100813457) (lf 756683906530738192) (lf 15100813457) (lf 15100813457)) (node (lf 1564859) (lf 9298239971626505338924) (lf 1564859) (lf 1564859)) (node (lf 1925315) (lf 12819152934) (lf 1925315) (lf 1925315))) (node (node (lf 11476787339) (lf 3195245) (lf 91266713714726) (lf 11476787339)) (node (lf 92919873962120) (lf 131951059927056) (lf 92919873962120) (lf 92919873962120)) (node (lf 100949364644899552838074382) (lf 954865381221548084) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129856946281) (lf 114362027933776) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 29139004465171) (lf 107213658423336) (lf 7748524327043827548220) (lf 29139004465171)) (node (lf 7583834159) (lf 927827290380304412) (lf 7583834159) (lf 7583834159)) (node (lf 121510599237843) (lf 954876376337989696) (lf 121510599237843) (lf 121510599237843)) (node (lf 16846315739) (lf 7969939270536971042824) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698111123) (lf 548928) (lf 118761215164496) (lf 14698111123)) (node (lf 66524279136309) (lf 117659019165736) (lf 66524279136309) (lf 66524279136309)) (node (lf 51133398294557) (lf 9150666047623862812768) (lf 51133398294557) (lf 51133398294557)) (node (lf 3252619) (lf 6789140490831622602772) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409359877) (lf 3195205) (lf 7969903257133114802212) (lf 1409359877)) (node (lf 125905424130181) (lf 7822203192758487072784) (lf 125905424130181) (lf 125905424130181)) (node (lf 1459212463387459588) (lf 9150404811357684154414) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7047274535) (lf 882810542271004722) (lf 7047274535) (lf 7047274535))) (node (node (lf 3154255887) (lf 3219847) (lf 7305739413381651562546) (lf 3154255887)) (node (lf 8633859947400709554314) (lf 9150548910053085855760) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1513271053890756686) (lf 16643981364) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16577880275) (lf 14764728412) (lf 16577880275) (lf 16577880275))) (node (node (lf 1237015) (lf 1008913530458210348) (lf 8117540273311982485564) (lf 1237015)) (node (lf 32439284441139) (lf 8855392004271011168284) (lf 32439284441139) (lf 32439284441139)) (node (lf 48934106587207) (lf 1117012562409111616) (lf 48934106587207) (lf 48934106587207)) (node (lf 1153060609606779068) (lf 936838887815544844) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 85837127663781805736230924) (lf 15033720928) (lf 14764802140) (lf 85837127663781805736230924)) (node (lf 94905178124558541550665770) (lf 9150593959243499175976) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123709890928797) (lf 105012488110088) (lf 123709890928797) (lf 123709890928797)) (node (lf 3375377) (lf 7674692292762348781588) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1105927) (lf 3490127) (lf 11006738468) (lf 1105927)) (node (lf 6715398561535624495238) (lf 1134986279256490000) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 963883583311200390) (lf 116559910174766) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1925227) (lf 14966784056) (lf 1925227) (lf 1925227))) (node (node (lf 1187857) (lf 878287698908119056) (lf 972875383026942002) (lf 1187857)) (node (lf 7315234829) (lf 7895963154052764991516) (lf 7315234829) (lf 7315234829)) (node (lf 63228026200147) (lf 116560447045686) (lf 63228026200147) (lf 63228026200147)) (node (lf 16577781975) (lf 6125057697579801018376) (lf 16577781975) (lf 16577781975))) (node (node (lf 12416376981) (lf 1135014320159031342) (lf 972885278900027460) (lf 12416376981)) (node (lf 33538661834773) (lf 9150359772062875484200) (lf 33538661834773) (lf 33538661834773)) (node (lf 66526963769431) (lf 131955623329876) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056415) (lf 936849882931986444) (lf 2056415) (lf 2056415))) (node (node (lf 270351) (lf 1135023667417153620) (lf 270351) (lf 270351)) (node (lf 35738222026805) (lf 9150404810258172526636) (lf 35738222026805) (lf 35738222026805)) (node (lf 1843297) (lf 111063492804620) (lf 1843297) (lf 1843297)) (node (lf 3522847) (lf 8117540251321749930004) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9740061023700435124228) (lf 3375457) (lf 8117414160427787976742) (lf 9740061023700435124228)) (node (lf 3825541157) (lf 8855274904083629555728) (lf 3825541157) (lf 3825541157)) (node (lf 14832722117) (lf 8855401021365870575662) (lf 14832722117) (lf 14832722117)) (node (lf 13429788193594314358828) (lf 1004418178912763974) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1204243) (lf 1135014318145765392) (lf 936849884811231288) (lf 1204243)) (node (lf 96218744414351) (lf 9297942725255005323292) (lf 96218744414351) (lf 96218744414351)) (node (lf 8929188018558074372242) (lf 1116994970222854202) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1153058410315055288) (lf 97865662087176) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 972865490509791368) (lf 963877534855512118) (lf 120959567364166) (lf 972865490509791368)) (node (lf 93696104730989123407757334) (lf 7822239234749645635624) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104575551798932480008470554) (lf 138554572243056) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8658034753) (lf 972888576092618764) (lf 8658034753) (lf 8658034753))) (node (node (lf 1564823) (lf 6198808649475800924176) (lf 1564823) (lf 1564823)) (node (lf 68723570810925) (lf 138550008840236) (lf 68723570810925) (lf 68723570810925)) (node (lf 843877) (lf 860288694903832612) (lf 843877) (lf 843877)) (node (lf 3359023) (lf 747687705345048612) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 7969840206738331500580) (lf 1597573)) (node (lf 417827) (lf 8855193839290336739344) (lf 417827) (lf 417827)) (node (lf 96718788228421268288241696) (lf 95661807009838) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8929278100447367282850) (lf 1004400584847409194) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624500363) (lf 3285391) (lf 8117396148228301717546) (lf 13624500363)) (node (lf 1400875) (lf 7896134284241535614992) (lf 1400875) (lf 1400875)) (node (lf 114912858267791) (lf 113254932676660) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584194641) (lf 13959422032) (lf 7584194641) (lf 7584194641))) (node (node (lf 10182836931262867980292) (lf 13087604776) (lf 7748542341442337062972) (lf 10182836931262867980292)) (node (lf 7583670313) (lf 1080949679992602652) (lf 7583670313) (lf 7583670313)) (node (lf 121510330785941) (lf 1117005965339246656) (lf 121510330785941) (lf 121510330785941)) (node (lf 9298289549712696230074) (lf 120955406614536) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 8043618171440365453450) (lf 119859854393408) (lf 114356457898064) (lf 8043618171440365453450)) (node (lf 35737953542185) (lf 138549740404776) (lf 35737953542185) (lf 35737953542185)) (node (lf 68725987057693) (lf 1004392885984198664) (lf 68725987057693) (lf 68725987057693)) (node (lf 3350935) (lf 738671709997269012) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3342661) (lf 936838889694953508) (lf 2483134469)) (node (lf 1026913085091496068) (lf 9150368766067990708240) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15369674949) (lf 7896044228741662457902) (lf 15369674949) (lf 15369674949)) (node (lf 16040911015) (lf 936853737799548978) (lf 16040911015) (lf 16040911015))) (node (node (lf 5301723143) (lf 3441021) (lf 846774593460338738) (lf 5301723143)) (node (lf 3020251173) (lf 9150566924451595370512) (lf 3020251173) (lf 3020251173)) (node (lf 16174948559) (lf 1008926169741606964) (lf 16174948559) (lf 16174948559)) (node (lf 16309182643) (lf 852063) (lf 16309182643) (lf 16309182643))) (node (node (lf 5838659591) (lf 107214061076526) (lf 990895279094595644) (lf 5838659591)) (node (lf 133603213631667) (lf 9298140883638609985564) (lf 133603213631667) (lf 133603213631667)) (node (lf 103367511432038939215151126) (lf 1117024657037197376) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1007735) (lf 11006148620) (lf 1007735) (lf 1007735))) (node (node (lf 103914654638229) (lf 16644595832) (lf 103914654638229) (lf 103914654638229)) (node (lf 103916399648923) (lf 95669054717996) (lf 103916399648923) (lf 103916399648923)) (node (lf 16980353237) (lf 9127583752) (lf 16980353237) (lf 16980353237)) (node (lf 3277077) (lf 846758101054357524) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4765048839) (lf 3162451) (lf 97867675353126) (lf 4765048839)) (node (lf 8486322024707295297670) (lf 7822239221555506102288) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 131953073193006) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 909834889686761540) (lf 7315742763) (lf 7315742763))) (node (node (lf 2214731789) (lf 819744752043212816) (lf 11946262578) (lf 2214731789)) (node (lf 59927477723149) (lf 774704901304713244) (lf 59927477723149) (lf 59927477723149)) (node (lf 102158438020455122562727954) (lf 138550679928886) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2039929) (lf 738665112659066888) (lf 2039929) (lf 2039929))) (node (node (lf 14564139159) (lf 1597492) (lf 120959433146436) (lf 14564139159)) (node (lf 31339638464533) (lf 7895990182247599030312) (lf 31339638464533) (lf 31339638464533)) (node (lf 136903762043093) (lf 123159664394326) (lf 136903762043093) (lf 136903762043093)) (node (lf 2023615) (lf 12348489740) (lf 2023615) (lf 2023615))) (node (node (lf 778263) (lf 1080981571400237142) (lf 778263) (lf 778263)) (node (lf 33539064504349) (lf 11543248940) (lf 33539064504349) (lf 33539064504349)) (node (lf 106390194929471084095537184) (lf 12818677772) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3260709) (lf 120956211920916) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9731907719) (lf 3490145) (lf 882796793409601574) (lf 9731907719)) (node (lf 57728185999397) (lf 954842291477413904) (lf 57728185999397) (lf 57728185999397)) (node (lf 13960298692) (lf 8855446057362144362542) (lf 13960298692) (lf 13960298692)) (node (lf 7449731119) (lf 13289119814) (lf 7449731119) (lf 7449731119))) (node (node (lf 82814444134824463330082835) (lf 107212853116956) (lf 118759604551736) (lf 82814444134824463330082835)) (node (lf 1071961176664260774) (lf 954848888547082268) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 51133264076883) (lf 136351925076026) (lf 51133264076883) (lf 51133264076883)) (node (lf 2056315) (lf 7969822176946659196936) (lf 2056315) (lf 2056315))) (node (node (lf 972878685320413320) (lf 1135014320695902262) (lf 115462277578826) (lf 972878685320413320)) (node (lf 135802102669491) (lf 102265856147496) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733439131) (lf 8265123246295321624660) (lf 121510733439131) (lf 121510733439131)) (node (lf 17249050873) (lf 13959299084) (lf 17249050873) (lf 17249050873))) (node (node (lf 8191210140627507527822) (lf 6862891436130552741904) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 139100906021037) (lf 8855392013067104190508) (lf 139100906021037) (lf 139100906021037)) (node (lf 876579) (lf 1004411579561197604) (lf 876579) (lf 876579)) (node (lf 3244337) (lf 765702103854563364) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 103365099356196) (lf 1597575)) (node (lf 1466531) (lf 774698305040252944) (lf 1466531) (lf 1466531)) (node (lf 614467) (lf 963865983540690990) (lf 614467) (lf 614467)) (node (lf 7047258149) (lf 891817740988891178) (lf 7047258149) (lf 7047258149))) (node (node (lf 24740957921293) (lf 3252619) (lf 8117504234619358806058) (lf 24740957921293)) (node (lf 96218878664843) (lf 7896161305839299887120) (lf 96218878664843) (lf 96218878664843)) (node (lf 8781650092566125297806) (lf 123151745286196) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17181843694) (lf 122610042896472) (lf 17181843694) (lf 17181843694))) (node (node (lf 10537312403) (lf 1080971124227833896) (lf 111063291478076) (lf 10537312403)) (node (lf 4362412049) (lf 117658213859356) (lf 4362412049) (lf 4362412049)) (node (lf 119311307415701) (lf 1117009263874179136) (lf 119311307415701) (lf 119311307415701)) (node (lf 14020102025499227553852) (lf 936830091722391564) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 33537050976269) (lf 136352529055808) (lf 120960372670546) (lf 33537050976269)) (node (lf 12416639145) (lf 8855392010868080934952) (lf 12416639145) (lf 12416639145)) (node (lf 14832853205) (lf 860288693024784392) (lf 14832853205) (lf 14832853205)) (node (lf 3293449) (lf 91269397528596) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630814725) (lf 3293511) (lf 8117540260117842952228) (lf 4630814725)) (node (lf 88859811084653856798556166) (lf 79169132593168) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 11677466670) (lf 1630279) (lf 1630279)) (node (lf 1108016365720617126) (lf 12819251250) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 11745239183) (lf 3383707) (lf 7969903264829696196658) (lf 11745239183)) (node (lf 59926403964965) (lf 9150666003643397701648) (lf 59926403964965) (lf 59926403964965)) (node (lf 16175079633) (lf 12214337590) (lf 16175079633) (lf 16175079633)) (node (lf 8121147447) (lf 666607512983797768) (lf 8121147447) (lf 8121147447))) (node (node (lf 1499287) (lf 13087653934) (lf 12617318460) (lf 1499287)) (node (lf 1089973376620322978) (lf 774711498374479912) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9076798002144061571270) (lf 117661569302606) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 115457138689183988937637950) (lf 11140382732) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 846764701413228692) (lf 981897981551394894) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 102816351084699) (lf 837764092583641132) (lf 102816351084699) (lf 102816351084699)) (node (lf 794719) (lf 105014366601228) (lf 794719) (lf 794719)) (node (lf 3391773) (lf 107762072190996) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355786375) (lf 3424599) (lf 8117396146029278461990) (lf 13355786375)) (node (lf 22542605918217) (lf 8855256889685120040976) (lf 22542605918217) (lf 22542605918217)) (node (lf 12175328513094792527882) (lf 9150512897748741242926) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846250187) (lf 107764958167108) (lf 16846250187) (lf 16846250187))) (node (node (lf 82209907356971112272592904) (lf 13087408144) (lf 846777892263657528) (lf 82209907356971112272592904)) (node (lf 12617883818) (lf 9297933718055750565916) (lf 12617883818) (lf 12617883818)) (node (lf 133605361361107) (lf 9150666024534118629430) (lf 133605361361107) (lf 133605361361107)) (node (lf 70926621024313) (lf 6789149491433807593480) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 12416360585) (lf 119859854393396) (lf 7969903275824812474438) (lf 12416360585)) (node (lf 11363464596172608782356) (lf 92363272126504) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 136904298930389) (lf 123159932829786) (lf 136904298930389) (lf 136904298930389)) (node (lf 9445859000902036996286) (lf 972880879511109644) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1319055) (lf 1117012567442522202) (lf 1319055) (lf 1319055)) (node (lf 68723570860061) (lf 1135001672419377196) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709890961569) (lf 1004396185324437524) (lf 123709890961569) (lf 123709890961569)) (node (lf 3211559) (lf 6789149506826970382372) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11342520453) (lf 3309923) (lf 8117504232420335550502) (lf 11342520453)) (node (lf 7046766601) (lf 1080943082922835984) (lf 7046766601) (lf 7046766601)) (node (lf 1695823) (lf 9298239972726016966702) (lf 1695823) (lf 1695823)) (node (lf 16175194287) (lf 1004418179181199434) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161191059) (lf 927848736091652124) (lf 101162318364728) (lf 14161191059)) (node (lf 3154485289) (lf 1134992876326256668) (lf 3154485289) (lf 3154485289)) (node (lf 51132995624981) (lf 13825065024) (lf 51132995624981) (lf 51132995624981)) (node (lf 8389615675) (lf 103363220307976) (lf 8389615675) (lf 8389615675))) (node (node (lf 6107144219) (lf 13087752250) (lf 990902975675990090) (lf 6107144219)) (node (lf 7010591510958326464662) (lf 954855485616947240) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675162) (lf 9298167936022699835476) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249018081) (lf 118754235842572) (lf 17249018081) (lf 17249018081))) (node (node (lf 4362346513) (lf 8264843985735028801552) (lf 4362346513) (lf 4362346513)) (node (lf 138551150198956) (lf 9150548925446248644652) (lf 138551150198956) (lf 138551150198956)) (node (lf 1990885) (lf 105014367191076) (lf 1990885) (lf 1990885)) (node (lf 3227955) (lf 6936804524210208047140) (lf 3227955) (lf 3227955)))))))
set_option maxRecDepth 524288 in
private def p29808 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x474a2c1c5c90b0515fe2e4857e8afb17242be45818b9216022f3c5c70bcd17962e385e48bd7171c2f552d5884a4b52968c3a325a14a4e2149292a4ef087493b5259843249628fdc5cb23f5072610f81c8a40b104490252e781d6018412942f9849e095431b82f8a5cb03fc09647c98f920762971c1b103ed4b8601e843290c321e4430480f914e203a96fc67f0d3d4b7614e83c2a5b706240df52d9849e094400785fb046d4b5e03092d304a54b56034863d08a94b4e06380c3005110ce20d8432a5a31044364813f07054b3e2df87750bad46e60c891b8a59b0c5418b8a7e89df10a427752cb882602fc8f942358432010c94a85fb04694b260fd83d302fa06a2963c193017607da962c76d0b864afc264886510ce22fc45a886f10ba493c0e68536a5871db42a88595255e4b060fe887b03521f1641587c4a57f060c38284c90ae14af6105816ca5771c341e245db8b7e176a95cc5510a9a2e9221ec04508793e762e585c70acd3cee7ce906d033e3cea95bc67b0cf2185a95ac411027e0dfa959c5bf0eda493c37192b190e6229645388a4a55f16fc0fe85950bad4ab67df915109f6452a955cfd722ae14048cf52a98e861d2c3955257883600f408d9257086513be35b84eea54f10a42118526a54b1de439650859f3e42142809078a54737a474e85011cd144267dc912d0a024422277c10909dd4a8621386630c2d0f1e20783c6a53f076c0f2816c8fdb207c3f6529d83c607c40b6529b81fe13c294cd2912529408681084fd09ee408a810d03b0a06408294bc7450e614a5602e8254a52717242e584eaa52318ec31b875ea51f0a741e24331842e0cc2946c20502d94a2e1888c48a5131c341e35287885213ba942c62d00a6192c038928391121e7e436879ea503082c0ba527f827e0e1293ec20707f216ec93c43c9881e0f2293dc40f0e1a0f2293cc189038949de3318097056149d63b1872085f7104c17d52738c3a192a938ca09141e0c3c50b51478cae19648a3526f85ee49b634386830c2d15562978554885f106c217526b842a022414d52698c3a10ca933cc591a160c34548526581b2036c76252638282150a930c0390869497e0ed81e502dd497610a808d053510d63108434906b21b441a525b83b607940ba52598c4e012c11b47d78fae046a3dcc86d0f71495e41b87bb903e1eea92acf1709fe3c42929c6050c0e1c5a8eac63d23a9494608a81a8a49f15442eb524d817e03a2925c769082d49262df8771095a1762923c41b0c4210c2922c7070eee1d7a921c4250b9a172c22a47fd811a0a62076c8ad0ff9039e07681df01cd490610c8047046d05de1858321145505ce0b981dd02ed48fe08484f286db102c1b6523d8f3620ba91dc033086148e601491d906720e0a3f7c8bf0fdd48de43887bf916a1efa91ac14102e91c1e38487070c2d08d610c823484a7086c12951d58436475224fc5cd0196127a919c70f09be15fa918c82710ef21e443b522f8e0a060c1d8522d8b8e16bc2f441c98d6e04241a041c7838e076c0e452178bf2485c336522b8c3e089a914c63300ae1122913d1bd244b01bc911c7d30f3722bc3cd52218cfe1a8a3c5c05300e11bd641780530f161e6c03846f18dea1d0c378521fa41a1f5290ec04f00e13bde13f8ef6912309e48de478f8f1e2244334521b84e60adc8de52198c0217ec2285217911a22b443e521584e6401a909c211006e0b5411452118d261ede32a86688f2320cc3c887b70231483e418920d913e2242905c62d24131a54324520784e646f2902c6d302960e0a420c841115a20b2901c8310f1e2244900c6950cd147fe42088ad0fa1089601c8215057a1894112415982b205340fb51fd8d6a1c541a151fb8da6052c2a151f983fa07642eb87c7117e21ba08ec11d0faf1f5c8fbc8970f6d47d633e86a2a3e719fc17d466f8e1615fa2f6c5c70bd919ae33785f10cd547c60ad86a7829e07da350c6a10e8a1a9a8f7c6550cd947b62f98648a3cb03ec07c81f6893f1a2424f484388260be239ac5cd0d12128a399c7330e821cd2002c005000647923f1c5cd093d1e5e3cb87e2907f21b441f4839915a21023c3c78710711f9645687e4907720ec42151eb828207da8f4c005000218b422348858f16221241dc78b1075479e3138238a3cb195422f51e38f2a1faa423c841115a22323efc8af0fbd0bd620982f48f2b1e5442351e18fbe22bc3f351df8a3e47723eec8ad0fb94776211843c8fff1ffc3f4c89f0fd108e610c82388a2703fc289812ca3b705140a48028a3b3051c0a18028a3af04f409d8028a3ab01a412a51d38b9212dc231849ea3a303f41a051cf8e921d1414f82f896e7473c1cc838b072e2dca8e7d1cf19960e345c351cf871e0e6c5b54f4785920b1c15b8f46a39b410c1678f30a397413c1678f36a3931a6434b90fea38f07740f281c4a38b081409f8174a387077c0f381c4a38313f487951bd842208921a3c3472382407c1a490b8a3731d243a082a307910d1e8de834706a63ff24a5c7490e8206241e348eba372252c18688eaa38346f487051bf81fa00a43098342a37b403c1a690b4a3771a5c34c913ca3730c3c19288d2a36f1d243a38f1d80c201940fb4ecb861e0c9451b4ec185060b8a75fcec11d7e00b40188f1c9d7f3b0476580371d7d3b06017803500763b028dac203082d) (ReplayFast.packedGroup 6 0x207c0bf86fd03b214cc2b85383827e05c29c0c231046600442fe82aea6ef0a8c9bb4ee39e123b4c1308ee2a6ff219c438537d83564dee3e18826a67b4cf421953798e9a4c7a9bbc33500514dd614e927aa69f05f49a75373830a061c014534f87be4d3a9b8c07700514dbe0c4927aa6db19b49b5c7ad11294da63bc869ea6cf1b2c3af53658cee122a358c6b10ebd4d8e0238238a6c3192c9afc8850fa54d76974847aa6a7209c43b85da8f9706249a947958f2a1f2a9adc29d263e079c93d535982fa0f4c0d5533187be4cc29abc5970ece17629aac29d0e821d141e481e7263d4d4e14e931f26a31d341e4534f8dfe0eca8f5c5cb23d54d363c09298a697225c4115349824a047c01451d3a3a6118c06480c50afa138401453478ab648d29a2d2d3108504ae09581c0a687221444752f38ef616c4979534189861a82341c2f505f61a0c158533f8c4a00fc2168227267b1f6c41b533b8102082c995933983da05b2910c4bf24414cde10685e8a3b347641c2533581721232999c7150b0505ee0bd81a8917722ec2a353318dfe165c3b3932f90e2225c390532d817e4cae040932984160392993c13f07054c9625f86a0a6471c440c6833b07954c8605f931f853a210a45dc1c907951f163e288baa63b060c38283b28ae7060c2b9531b866a0dfa98cc2b305b94c5e0ef81ed02dd4c5610580e8a627017412945eb841a17aa988c5b10bd54a661049298a61f062c2c0530d8dfa15ca985c62305aa484c984d21f0cd94c1e102812703814bf697e848aa60b065438a8580a6071ce41d95301817e210a97fc043046d4bf622b847aa5f702fc97652f9827e0e9a97bd2310bb14bd63c2882ca5e7083c26085eaa5e349bc04152ef82fe1bf42648570a5db19fc42152dd8d12210a96bc5610bd14b361338ed6a58f1bf42b852c581621e4a95fc1ed02e94ace44b8870a53316cc2f547ed8fda1f32947c12102e149fe3e7886ea4df016402d81f6a4d3076443f524f808608c2925c7670b2e175a91dc67f05ed48e640e887aa457042435b8342a437003c00d812ca3f3104491c51bf8b7e47e217cc21b05f146d635e92c49193154495948c7882249fa462c41324dd230e10d92989183086c96b48bf8eda493a45ec21f237d22d620792dc91670c4c96648af8b924b1a456c5c1257d229e0199268913f104c9474177864605da44dc407249510d620d843490f3106c91d47fd8cb21ff2436c211245521a630f921a8537085414d4299842a0a622ecc5bf0bb1110e20e844288931074224436f88160dba120c213048108f6109823c847f084c11f445f883e117a1b8c40b06e10dae205836a86d3102c1b443af88120eba176c40d05d9089e1088226844708441114229842208a2199c217066520ae20391b4882f101c20b4431883610c2216c41b0859111620e8444888f1074223456f8b8215ba2b9c5c10ae5122e2e2848a8f8f20ac3e34829905620a240ec82b1039204e4158812901320ac40441d990f2076242dc87910b51f0e43c87c2909f21e4427481f90f221a23fdc81f0ff51f6e40f87da8f5b207c3d647a1903e1e82006c86d00191eae43687aa9133226c44c484d913621323f8c89b0fe11ab645386ac90b3229c42c4807914e201a42fc8a710bd03de45a80f6912f22d44594867916a219a40bc8b5102d201645a88048f9f22fc3e74793917e1e4a432c8bf10c9212e45f884a902b22fc40a480b917e202a431c89710c5215644f8854908b227c42247f7913e1fda3d3c89f0f4d214e45788528feb22bc3fa45f9915a17e23c2c8ad0f09215e45688568e7f231439f489d91921cfa440c8c10e7d21fe463873e90fb230c39f47cf917a1cfa356c89d0d5917e643e85f88f9b22042fc47cb90fe17e20ecc7cd03b11f1e3e781d88f631f2c0ec47938f8e076207bc7b101ed00363c9800c8f1b1e3400647898f1200323c2c78500194bae0fe85bf0bb221c445a88b30dfe1c82974c469092211f21d6c40907590ec620483b0876710241d945718b8215c229bc5c30a6d14e62e18538891f1714247448d8b8a123222ec41f08b9118620f846088b7107c22d44d78842135a2ebc5bf0bad174e2df85d28bab16fc2ea52cf84064b3a11ac28504694aee20792ba887b108c21e466f8b9219ba94bc74d252d4a5610d9294a4c7172c93152a1843a4a82944c40f25114a6e214929aa4930804924525d8cb2497291fc6b7247d484e3119212a45b0824916521980be48628fec21f23f948be204922ea453107491452338b9248ca8f9c41323e50bde20982f685fb104c17e4237843208da118c219046108ce10c82328947173425142ab843a0aaa157c21d055d0ab610e82ac8af717242bd4469884e11a28e8c21f23a112762e6849c8937173424d44a18b9a12821c0c41107010e162088384870f10441c344eb885213aa1e5c40f07950f1620783c48787103c1e1425584360952128c21b04a1095e10d825685630874158433d843e0cf21a0c21f068113ce21484f289db10a4276424f8436093a229c42508a5151e2e585468a8b172c2a245438b96150a1bfc41106fd0e0e2088382a39f030c8e74345843e0d1219fc21f067d0d0e10f8342856708741594455884a1152228c42508a11136212844c889f109422744f1885213c229fc5cb0a7d15062e585408bd3171c2f451d38cfa)) (q (ReplayFast.packedGroup 6 0x7cc3a481e12932039434f921ca4e3383c10d841308224b6290ec41304fe49c26f9c42b1c1e1044209921d288e0174a48825904ae37cc6fe862b293e10c290ec42b1c1e5284a49921d1b5e5224218882f110a529432486951b614876a508e0f0436104420994a32942529c215949310f220bc44288370f4252b47078411082652bc324862b243a095aa57ce0f28ee1a5473954ada942529c215949310f220bc44288370f42104c029862d00de1924a55c311064a30faa53ce0f0856524c43c88370f4251dc7388053294e01bc0698dd4a9530c4433454a79c1e529610d84110826528e12c92d8a94310ac70794771be637f46fa8d950c5a09fc43c949f905e221432486951bfd527670782b528e60adc712549b81e6046a70dc2b5056e51cc70d4e579c36521472b549981a636faa4bd4572379386615a82b728e638623f6c6590fda4972537c40f08222934537832f14bd39de0168e7685371f9414d5473881e104420982ad855a51cc1555493a926397c3108eb2a92b1e7c3c554938c3618747305491850a511a6f9d4910c3e18746f954919cbe18946fe548f967a0c345a25487910a191aa3dc40f082203f41a25479864a0c446204ded807e37b41135451a8a2325273bc0d300dd028606987850f460282732c287288d37b63e9888524e50946a3b840f0822104c73b8e65291a37b471d803f04a21814a3d824f04b2521c8de82b5057e51e2a43c2590c5a5202a3dc2510c0a00fc2078413003201741598d9d1c2a09e4a4382bf2379094601f840f0822104c128825704b2006402e8d9d290e46f415a82bf28f55236207841108260cfc19e86070036095aa45c08901495226a3b8411082618ac316825700ba369aa43c7d9106a21e237ac0310de908961128dd6a90b103c20994838cc6025c15954818fa62214904547f85064902a3ec2570c0e0d12436c61f26c221b2911d223237951ee1558e14a8f30ab470a54778822104ca3ac63d00d2095aa39c6050032095aa36c08b28d94cf699e8228888718b4221547180be114a046c08d0cb21182a37c08b015151b63ec87ab015151ae08486b7068951a6a2d80a4a8cf012ca32c62723b9518e02591dc984732841868c22a8c3186c9004c9387a6324aa2fc0890151517606980a4a8b71e9c3ea545990da515e3ec8aff906a10c2578caf315e20f5457f54558c5a014c22452738c5a49caa29c7490eae1bcaa28cc19061e32b2a27c5ff002608daa26c04923b9512e5b18391193151263a487570dd9511e20884132863017412744bb897650c2a22c3e51135510e20486ff0f9d51060ef81e7037d50fea1f8c9507aa3232a1fc3d907ca3382a1ec3d502721b04197838b06da226ca1dc80b104150e6a1c943b1a8212ac546543b895a129c5425439951e350c2548d6689d3181c22884e8a86f087410d82f689d313a42a346b58efa1a7a358c6b50d6150d635f832f071e0daa9d2c02925a64e92a19c84305f60a841238616a8631e042f6536581724d92a17c14102dd50b63a1942b8ea61a7aa14c5890dfa1d9c0fe935707e24cbaa13c20101624f6c2ed542580a200cc038923d085d508e0ca87150afd50863bb86eea79f1d9c9e7541f8efe1bbaa0ec0bb017a00a2a0dc187030a4dc603d9370a62308343bd9310a83305f4a0bc6ff076150561fb927a8e6316c43bd83f70e61504e3b385890bb1504610485e8a81f1dfc2d585e8a36f1d148db82faa81b1b0409c836ea817203c40c5409902e22025d1c5971745501ea03827f04e2402aa03cef904e63b426bfc5910b1e35faa02c2cf05923caaa01cf55058e4032790d1b30dc2440a464c1fd0b2a232256fc1a3034a3c8256dcadb180e162c56f4adb8b12165c56d51cda39a0b241638f80a803052c2a353ffa3960b241629140a7fb1af43734103820e040c0fb53fb881e06240fb53f983120f229fbc56123b904ae3a086a2824716e4095812300514fd634480cb09414ef609c93bca7e74f541a353f1902e208a9c5d38b08614dbe1fc936e9a8b2a442548d44a7df0e2c53053ed82fe163c92853eb88d211ea9bac18926e94fa609c86c103b220441b653e7818e092c17d53e5824204a401453e389b2150a9eed3dd031e0cf29dfc689277d4f860f68386a7bb07249ee833ea7bf163486953dd8d6a15fa9edc48b109b213443a53d987ea49e2091c185024607029ebc32f245d4f3609c93cca7ab03f419e53d3829615129e8c1410a894f3e99785d6a45b158491653cd8b861024360832f06da4f2e409889ca79302c40578c5ea78f4b4c17d53c58852109c2be53c383da210a9e0c127038d4efe06582faa77b1b041b653bb893e49dc96e53b990de1762233c46703261602947d28f02ea05cc09491d6a51f01e403f91d7251e00a29dbc1151fad4ed60c781f6a76715642a253b18e861d149cd53af902a4eb64588720a7571f140d553a98f86206a96bc5ab25ad4e9e43888970e494bae2cb92eaa74b0a7c42153a3881220543c983b1025e0cb41c153a1902a212c1d8848b02f2115c2c0539f84860bdc17a875327314e762368582a737090c17d939983da0e129cbc63d00d2114a9cac29d25bb032c96e5393807210c49c8c0a5271f1eb441b417b801a1faa087c10f02f54e3623088450f194e2e3259389910a20ba9c3c4a50d4149be020926f00514ace95985d6a70b) (ReplayFast.packedGroup 6 0x58c3768f9c9c97146470c4e3b8b92173471cc0970cc611a205bc03501e61084280879124c102d605a80b70f091ba645286e89c6f172c2e48e149c6b097ca124e33859e1932717cb1f0b163552715c7590e8e1a7a712c70528124f5a70fc2030eea1bf42c483e5288a4d2c3904e1b805a034c163922300e938662e585c901fe13b270ac429247d36ae3248dab00dd383e02f844e8e4b1d9c39245b58ef616d4a084b2b96661624595464d8caa18843264e03897e4d3245fc5bf0b2622fc6ffd2b10dcd1bce3be86f29bf30e7c1c24df3a7121922325c6e104d6192a6f5c27f2411379602b823e9baf205c1d84dd58bea135a08ec2d10239373e1da83730679372e3a9869c823b0d640cf811d0451371e30d8da31b8b4d7c8de4dc3811602926e0c08b1b81111e3168053088d370632a845e9b7f195c161926a9b770dcc12a47898fbe1e223ebc7d7242536c63699400866700fc11440f5854606441e140ed81ea0d3419980ed045136be3b784171b2a1b9a076c0ed0fa136ae188823e9b53195c3364d9d87aa2f026cac829115536463ee823e8deb195c334464d8866483c334425185ce0c9a112c6f5044a193475a861f04420944707486985aa46f237ac64d10d200c46d586f5044a3ad430f846b08e2370471d8dc31c6a38e416a8655011646f43e887d90faa20e43d5920d1b2921a6707948d10d129be045856b08c121a66ce8dab044a193475a861f14de36447178431106e1f6c8de8869059236ba6c8ca6f044a36ac37a864d1d6a187c6c8846b237a38ec71a87d50d2a19543c74a6f844a193401b8dc28deb383c37a82b528e608946df86f5056e193237ac2251c1e29bc3268eb50c3e36ec37a8031237a1f443ec87d30f0e1e7c4428dc48deb36a432686f5007608947078411082638ec6d88de500ba51ec30382568deb3ad46dd864d0c3e46f43e988850de936ee1128e0f28ee36ea6e2c62d00a6192403784ab088d36761128e0f081e104420986050c1a095c00d805d068a36726e0d48d1c1d36be1128e0f081e10442098e3b1c4a36c4159805d004251f26d4c2250c9a383c6d58daf290a0b246d48dc10cae36fa6e0ceb5044a383ca3b94931b7536fea468e149b5f089470794771b5e36eea468e329b6b487c3344daf844a3ad47078da91b5e524c32a948d1c6936be164864c9b53383c1128a6fa91a38da112cd9114de193475a861f1c1e51dc1128dab237a36a43ea920d25b2195c32a8e1f290a39aa6d5ceb504e619326d4ceb50c5a08946c88a6f0c9a187ca4091bc9b4718b46cfc6930c91365623080a90b2247ba112cdd71c1e51dc7398d91044a29bc3268eb50c3e1d6c0f9874903c21a7c13991bd0fb21f4c3d588850dea3a44235847109463a0c753808b014a02a406780d3034236c46f281610bd2131237ac62d1b4d0896537864d1d6a187c70782250dea367c6d1944704b246f43ea920d1b29369e34c86489b3f3ad470794771ca6193430f8279237a3666a4a87d88deb0894537864d1d6a187c903864d1d6a187ca2b422594de193475a861f1c1e367c11294471cca096470c834928b108965378d9f1c1e0ad4a39864d1d6a187c21882251b320afc6d84225906e1f6c70782b528e6193475a947704f21bd470f82bf0449367e7078e1b0c9929be5378d918c9a0b24a4e4a6f9b3e383c75a864d0c3e3644a23825914de088a6c8c64d006200dc6c84d9f8c9a00c41a48db51c1e39947264a6f8c9a00dc75a87d5241a29bc6eb4d958c9a3ad430f8e612402195c32a8e569077022c22f464d9c1e193441d8dfd1baa52440168dae9077383c41d94911c0520ee326883b1b2a00b46df483b8c9a36ac6cf8e0f28ee189c41d802f005a36ec6e5947f0c5a37141408df9110e4834537d2d90cae19546d4483b9c1e19346d58d9128ee369c2158d9f0eb607cc3a481e101ca1a7ca5286952416221c90692d90caa29bc93840058902001441d91e89b3f19346ff8e0f2922367a6d5cdab006600b46e34dab9b4600e46c84d9f9bae00b46d84a5f86060c64623464da43a09646f98e0f28ee1d6c0f9874903c237aca4880e50d3e193472f8e711b5e3acc6ea805301a60b3c52f86971d1e11ac740808b014a1e943cd806e8c9b1d6c3a48e0f0d3e07cc0f0949101ca0a0c12c864d1b3e195c32a8da90d2a29ba6d4cdc1290a373a537ce0f2922297c06980d91b4636ac2358da894bf0a0c2088a7f14be52345378a4d071638aa326c75b0e921a7c0f981e101ca383ca3b84131cc239cc6d88e4b1bae18b402980d300de1e743d087a71116193434c8e9108d63a0c04580a5060a28b2326c4110c9a29fc1c98a5e9b3f367c96cc61b1c1e1a5433482b505760b3ca398dc0a41718b46fcc61b2411367e707949104b251dc449888f0f5622146fc8d9f0c361a541678df51c1e51dc6d38e1f01a65214052808b1cd537e630d920b1b9537d631686489b3f223c44288930f5622343f28e0f01120b0c14c80a50c360a0ca48825908221a5418680d3199252246cf8647071e32826f5c75b0e92104c6fe8dbf1bfe186c6fa8deb0cae0b0c16e869f0d2a2eec5ed8669061a4b644494df59bfa1a5490e82591bfa383ca3b8df528e60ad4a428df90caa186c3169342a933221432454938c3618b434993438c924d0c33452d98f56522a90ece0f24e2511c6ca8dfd0eb6))) (q (q (ReplayFast.packedGroup 6 0x4dd29abc1fd26ad4d1e1069346a4c3106c93048a78836229a3fec2150ff920ae3ba882aa80304344e553d383b6079c07453b587fe10140c483caa71f187443c5359a80e09bc13e8ed6a69b022432b8298a67b011c96cc1bd02594a4e8f2812ca4e31b4c9e948bf8aa222fa91fc5a3247d49ae35f836ca4871764426848ca47f136490ec18b0afd485e033844ea42307940ee81c089d3006c0a284e8a417196c23452078b72169c27852038c6a1142900c06303ed47be1248384a3d309eca034fc1863a0c945eb4eb38c5e08fa754cfcb06a2431a753d0bd06a23f02746d0d506a23f6a724c22504c209747244e8ba5223c7412a4e8583d607a473fc6b1068539be2e680c103ed39b62c585d69af3153c6bc4d878b7e170c6c34e5b865e0d7a72ac6a5051e19ec12b46818d02185a729c03f267938ce3a2874d0e55389e3bb86ea9c47082c45793710b924ed2706c5071cd138060bf8dc69bdb152c456937f0ba9377e0fe81a89bab080425494129b8f07f40d54dbb83f64d626bcc76d27f91a7634e8e889aeb171c2e48d5f1642165c6b2473b8ae21cec3c94b999732153c5ce4c87914a1b9a596c5cb194d2cae16a8dc695ff2cac5964a6f82c2191242dc28501052006a258c868f3715ac6ea8a6e8a170dcc6dd86071bbd116614e94148223044473484590076187c08884f5021a39cc2e385cb0b92141c9518e131d4a10a491f84ed2526390c077801b0c0e1aa41a8850b06620d8c12a82591bda1b5c2b3450b95fe200222cc1111c0e13d408685cb0b9211649518e13050613b4a279292899717fc11b445989ea04340f885cb0eaa17249518e13085248fc949929d0706181c6ba41118222189c703811109ea17fc9498e0d08de11c422c411189ea10f408844599d12377475e82d523d104467398e011af236e40868ebf08de10ac70380530b0a107474082110c3e09e43c592850f321e843cd878711161f4c22384490c92369c2a686bd0ed60d5c08886e70f0a22a442d850b099617e422c8e889af335e4706ceb109fe3a726bcc4f50b9617246bc84ec9c0313d4a314dfb805e1e2a397c3f90e5d37de07e812c9bcf113c00791dc9bbf0cfc1da82f89b7b03cc27d811a9b6707c40f189cb021a05ba6d6c28324b1369e13c82269b2f058c3224d85821a05c26bac285252935562e585cd08992ad630f82731b4d275601f8430939700146ee478d86820f2a322cdbd000b37a432280051c0d1a7671d8e28800b3af4002869d1d7238ec30d8e691c5200e421882c30cae480a34ece3b1d721d640fa874703c61d54313878d0a42147c3758e291d4a1a74753947f2482210c34f8e1305121a541738db901ca034c51a469d9d6211ac75c87590e8e171c34e8e990d2617446c7478d8c4e011c8ee466d84b24962322ceb909a61f5490682c70c3e001471d86451bbe19b46f346459c76088416e87590e8e1a7c75c84d30faa48343ec88350f560b1c01b861f0c8a272c7548e27291603640698e931b6611ac0b0878d1d3e140c21949cb8b8e172434a92010cd6302460186570b12388a3c6ce631c3a19b632b92008c8b1d643a3869f1d72134c3ec8835006e187c70c864509ea14848f7464588de134c3ec8835006e187c23684310c8a3972002ceb91aaa37a4002861f006e0b1c26987d90f5620d43368e850116029406c8e9308e210c4731466d9d72187c01b82c709a63a2432a808b1d6613d4290920a89a700dc30f82c7240d00166aa8de9000a134a322c1f503c6396c07486990f19001675c87590e8e1a7c002851d1ca5001601680390056386433686451cfe39746d68e5708e239bc0028e8a8c8b07d40f189d50a42191423880e913963a324eac0391cd1191630d802d0002171c2e5852113aa37ec6cb86550d2a0b3c72b92011bee18b432249d580565192322c52f0c8a36124e5c6930f1b03642e585c9156919b67008e630a42519226ad38f0151134e75e8de91aaa3ae43ac87470d3e134c27a85211d1239a434a8e3289a7386474484d50d2a134a26ac6550c36171c2e682cf2402224c3d58dc3019e03642628e8a89a71954045841f0c36171c2e585c9059e4804336888d1126483441c87ab1b8211846e180a901b206642de871913aa10cc4e58d7509a6135472a92170f1a18ac706804f248611c473649d58c36172c26484cf13aa3a0490b466d8caa022c2e385c9106e20c43d6866c9ce339c4417520b8fb220d48f7c4331cd147a630d8e991ce64844240888d10723702759c5c70b921f643ea87ab0cdb4834054866d1d23066438c85bc956b2a8c55a84c91559224630f88909d1f187c8de4e198a2e3862741d38f08611916446888f0f0e2214224854f0c8935566aa8de89c972c9c2c58d689af3004c8ee4d559d6211ec7448d551d06392c3a387550b921bac7528e8f1d3a15ac27b8d789d1f13d47474d559d6211ec7448e4b1d22171c2e48ea51d3a15ac6af85cb0b92153c6aa4ea79d4a1b847274e918dae171c2e5851f0acd3a3e2e385c91ac635a46a8858b024e2c9a741c51f1ca5395626a84410f0938362e585cd0c5e18b470692d51ca93a06317862d1ce7172c2e68e1325aa39ea729c7470eaa394a114c61f006e08a2738c8850c8939ae07e83429ccb0a2497f43338c4a0cca21ad45f271e10d2730c8a510f9397e02f92429caf172c2e68e0e9ca7) (ReplayFast.packedGroup 6 0x428e39087c503510ade85182b7206d395637f83ae81d703ac05e8e54aa2709cc12d8ee4a96f52dca2c828eaa23544481a825b21014b9e98992e6aa2309cc1338fe6aa1f09fc13282711fd93d1e313915c9e6b3d1c79a45a98b524c3aa86c6bf2885523e35f8bb58b82389250fcc2d065e30e250dc76d0bb50da6405881506d2281e17383ae85ff2ed45038a1b06260bfc5154a1b943e0c1c50d4a07976a281c5048301141d2ed6a478315063e0c245da548fa91e0c641818b50aa1728b417f8a10a567052c1c34725a5661c92a84d19904e640e2a83c76d274d541609c8536a74f165c9ab83f1274d38962058e24a5834b042ec54cf84860a328ffc27f04e24132746ce8d20993aa675490389b8f48dc6e34ed9a3fe3b62a40d481062e533a3f0c7e11bc94f2e20586c127965032a81c7670b26175aa80c59707d648c2a5ec14509e13b4ea5e827f04e63b4aa7fc5810af6063c94354bda06a09c478452f78eea4bdc4155495912e228aa3ec7710ba53a9e753902c977715842d685e8969b0f8ca5c4305860a5254511947d17b52cf65a694bd167a2f6c1838bbaa9fb52cc0fb5283a50637d2a7dc3bf03ed1a6e3b8869b0bb553e608281f6a9ef00c444880532449525e0a583849b2336443e852fd807e525a6f2c6331bc9073e43b884f0ba6176c2c281cf25f952be08294aea9eb1fd43e991bca9e707ec1f5889a915722ac5f554f190ce208aa77c5b9260d2d36a5e8b3d169953b610784c101d1516e01b948b28b646f28ffcecd06a23bba0d7d1ff08c106b60d681cb035d53ae24694e9887e1512958d35725621b92a73c17d2587045496154e585920b1c7c554cfa99e2d1aa71c76725d5538622880c705e9515ea69806928ad4726528838f147d297e13e82631fd90c1652f831b063a0c1451550efa39243bc34a90eca9b7019412a540fa81e3be41338edea81f09fc13290609e6b503c79a4fd99fb2536c0409228a99b0a9c1ff5229a452530ea6694c2a9bf48ac1c354dda45222cea4488b3299d536e7cb9228a9b30a2492754d7a9ae0c6c1828c3ea9a3169439554bda97a0c1418b8b529f2f3e5ca6854d798ae0c0468454d5832a0f2aa5ed4bd170a0c045ad54d380d2094a966d2cd1d9d53465c983131a113e5e18b831b16f93e567ca86951f2d3fde820869520853cd67fb82b91e69533e18e8a10a99b0c7418d8a74a99740dc1678f2ea9932014406540f859e0aec7944ff5a06e0aec7fa4f159e2a46a48a8940f211537fe6ff85daa98f1afc45f54b383ce52cc17a480990122272a57c3b70685513e18c8a4c9fb3531c9148fd9298617f42fd944f295e4cb4a6154c7a4523f6407394c2a98b201c3e04a5f94be29fc1808a34a9872a3c18c8d08a95f52bca4454bd86260bfc6235489a91222cc50b4fc9822a05fc9614fc79f923f1a7ecd229297a0c1418e831b14ea4cb461f4fc98d321a5c7ec4fc79f921a547e354bd862e0c7418d94bca9833f6ca5fc6951fb952f6a578a0ea9771d8c373549f81b23cc27f4d04104ce3fa2914d49f17d52f365e68bcf07162f728f0c84f115120fe8f0823e8fc31f8441f9228a96b52ec34b94b4a977412c34c9036a93f3f04a4f88aaa973080ca5354b7892a01a422854b58d2a40d2a0ac55b27a122aea0a8b4686df2284455880b10520dbc0e68416a9670ee404986829e373e240698f1a979b0e3c1cc8bcca9631d6c3ac8341067e0edc08081f69f833f041928a209f833f0450f4b3da9620c3c1908b3ca9632d141858bb4a95f082c055c0ab295b07b40725231a59e48c441554a78eea4d4c4155283a50601baa52c0532479528e382927ea9433dd40698f0aa93f4cb4a4ecbb7061e2f5aa4ad49506220c3c50f5495976a0c9450d5493820613caa48c2431bf11ba63d58dc2815717f42fd875b28ee039473780bf0d15029e35f86e8800702ac00180a6a47b00cc91e548d832a160aa44c319062a2e12a40d481143e0c84503548186460c945a2523d80de48f443c547f83120f1a44cd09104ca3c6a43ac0bf05e91a6e43a88990d3551f61868bbaa8f70e6487043ef87de34325efcbc317ae0f945f74bd585e21a2a5e8cbd107ca0f3c5ea4bd197a20f645ef547783b6079c0725465840e06faa31c5f328c1517e9c78033106e1e8403a545980be1142a2bc689240537ce6f98430a89f12e4345544b892a480aa07c62f281d50ce3178648859b50cc16682cb1e6950ce79682cf203945068a082cd05963e2a8a0d141059e3d9aa13c0470461509605f9419840e0392a0ac32117ad4d0e32a9342a81f00cc9c78dab80a220b441b882f0fba1e844428daaa7134e246f5538b81260aba355c61d271503b635580ec8faf00dc3eb455f8abe503a3f6c41f0fd94e96a1b93a4a4db49b4a1953e98b864fa2095c74d025547e630991f89bdb161c6f64b2b806e2caa70dc2711c35367e30d8d9ea82700e4218411d806e047245fc763117d37ae30d8deaa82312a4a1353b78b324eda8dac54f23694bae1ec92ea9187511c4614e85820a3a12736c1fd1cd938062c58e009b4f187c6d34869806e21a2970c61d25c1502601c84329b47186c6d14d7f8b1635fa8dbc0c7236d1f2e1fa87caa69b16dc39552ef8b1e4bba4eac62513a947be161934c828f051c8f74891806222426fcc13f1bf1501e1ef94188e631c34398537587ee)) (q (ReplayFast.packedGroup 6 0x2bf607e8afca9fb153c681468b8bfa1a2aa40cb0d1a1a55546834afd95fa5072a3dd50115e94df61f18b28a6f7188491e533b87ca51ea6c7c1fb07c655bc9bd81a6992307ec1f1937d2add2c263a692a495fb184c1a048bd827a055ca8540eb841601f43a9932b03da02f405d80c12abe33f410c822b167600a4075839f264e0cd445e816c95df0f4c60a4ae387c60f3c571412382462bf41e98c9082470f8c1e78b0881d74cac05e80e72abe082c0558cfd01d651dc0e7829302c606fc03e822b018202ec0f6812323ba13045774b3b8c12554a577c99d240608643a985670a8e10a401484e724163f02181caef1675048e99580bd01ce557c1058cfd01d651dc0e7829302c606fc1c48219094a15242b094892902048c65783031ada342c577c30f15dd048e0918d8f2a4a0c3c60c8aef87c60f945774d8f9a1232b459dc3e307ca2cea67ec75b0e9a1d643a29558839f1d6c3a687590e8a5602075d4fd0416557c055932b018202ec05e81ed28ee039c03e874d043208ac16c8cfd039e03ac0b6868b0c1e00a49a480fd19b70f2c20041cfa656030403e82d90456086405d80bd03da0e241cf8163079a082c8ee81cf0982480c3a686710ea6159c2a38429039200a41e584e719b6363a0e7d203079a12942a4874d0ce21d4c2e794b90ace151c21481c900520f2c27384010382161499d8caf1a5e34ec6778d17199634dc3b293d7039e206a99dd4b92a36343267ec74529fa557c03e874d0e56039c1fd83cd07ee17742c2932b018201f411580bd03da152433887532406159c2d285470a264cec1c4839f19fa55dc6c7cd8f1a660c3c63c5577a462342a67ed57719b7341c3b78cfd19b6523e1878c5499fb32e41878c2099b7336c6c5948f19f955de9188b0d19c23404a738c94a9fb4cac05e875b0e9a1d643a294fd2ab30a54147839f2b0153f6105955f01ce4cac0608561079a129405d80bd03da152410c948129fa522409183030712542e0759558a9fb1d6c3a687590e8a1d4c6fc839f252205b4345860f27c9522662a8d07061e359a091c0e7094a4cac06080bb017a51dc10594fd0d16183c9f2812329124ceaa7ec60901d6048ca44c38929725492a40c5b71c653e5e4c888fd07c6255a181d4b91a1501f603e8f9729020c0a179c75b0eb20bc417994fca90322ac33f94812911018e0318450860701f47cb88ab2aee0c0ca855589817e53b2ac3c32f27793e5e03e88ab26823e5aac2c0bf01c9560e072952d817e2cf2a61c09303ed01f603e88ab2a5a530aac0d29104ad54b6996952caadb15249e88d6d0a9e3562a96c8ab00fa535aa92cb0d192a555468640eb8c6e0a4a03ec07d11565494a9688aa80fb3f64ab687451fb219fc105839f0102130c03e80eaa79b1bfc9e68d24aaff153ca8051bf8a9e04e48df557d83f604543e2548d8846148a03ec23900fa039a4cbc20727a607024bec429084e265ca46897caac30774ab0557b8c3a48f2abcd3fd0d7e2962abbca2d062a2d4aabac43f0a8d55cea0583aca94716fca518e6caa7310fc99a47c58dfa16440bf87c494b71bfc46cd27f0bb5235e46b88d914ae296ca9c8616a8070654a0151bf8b1605fc8df54c58b3e508a49cc76d0b7e24eca8689388d0700640638682a80b05f408a8e5b298a069aa01c59f246529a6a029402933b1d3448fc7450e59244e1978a68862f0c5c4ce8313123d0c5e18b831b1225527649489270c2d4b5e10692d6915752749a088ab176d007633d867d0ea6548c0a085592a62151495b801d08a155c6040813f073e4a02ab7c1fb07c6105a5dbcbb717ad55b6040955aa93b52745f55557aaae05caab5c21b04320a2aab4c4e50d71559e10084a90bb555966ca94ba8f8b06a43e29274aac716ec71948f387c623ca9c5c82b0d7a510c41043c5878a4e2c1e3556183da03a2aafc4c301cd557626d8542a147166485155558ec65552aadc29526c64ceaaacc2570525555e0a08566a93b22aca4e555583fa551aaa9c60f0d1555461ea94b8aa9f05f41eb9250aa9b12e4074554b8b72071aaa4c21b043e0e02aa3c3f10b2e54642eb55458b864bbc37e8bd990ce22025dcd0f121ee177487e468597720c3c5ec46818d0a1a02aa1c4a5091955061018775072654fe2a785db2a6e21caa91c5592a4522ae455867f17d554f6a988616aa772f945f6854d17c554e626f921caa6f22949fe5535848a01aa5a6c38b16993f062de847a915722ac9968fc08293150c29f814908a154c621484250a7d24ce1e794b89263087c21486b70c2d24be49889330c2d24b6496892f0c2d47fe8ff8ed8915719fc4555215a42a43d2a06c23b28193fa6a988fe8aa67476c2a2553184e6096c843552389b6498a9acc43f248547a68f493589feb3fd418095229feb30fc1818a74856f0adc7fa552f874a1bcaa90c18b09e12edea908bb6aa3f04fc993817502da03f428e933c9fb3547c7ec5527828253a27eccfd92a4e54b6181830114e9546e3b6951aaa5707f44fc5527aa4e3f62a94c5a50b01549e5eb9521861a28827eccfd9268254847ec95258cfe548e5168319187d54867ec867f176d143608a850caa3f4d047ec53b382824ecaa8ec1410ab24f8aa8dc5d32a3321cc43888a5112e1b9ca8bc73724e9371e6e385d4a97b1514a5e853eaa2b023c15742b785920ada643c6bf190d) (ReplayFast.packedGroup 6 0x27ce5258a4f13e628fcabf8a46ab2702ac54854c9827e295c765867b2b853c56171822b2bf1295e765867d027e564c0f681dd03ca01f4aaf80ab04b21d34338815702a634e4115822d0d421294afc83f505b20f2ca5886130132115c52b93db08d6570478a53db98f22bb45608a9b27924f6c9ab4a5780fa34e43a6822b2bf20b6409f83f5079a3b2c35084a50442053c0ab8389028202aca6495f72b5a312c52889f514ba298c52b85512a0156b6ad68c78abef57dc65755f9827e04ec0f2955f05be0f1c15183410c26475aa64c13f03ca01f4aaf874d29920b641e581c9254e149c2358098abef292c51f8a472a8228eaa64d55f05be0a8c95391d69a73054c09e8cfc98970e3c09781e507960cb493594c906b902660f281ed0132475a181cc4b06060fc469c480d901a49aaafac74525ad57ce11682dcab3b1d6c3ac865d0566567404781f69027102435f838f065e2274409881d2be349acaf7c1d1076131fe19b955f076a4ddc11582e2989731fc1928c4aabdb080493285d8abd71bfc3b495e9a65e1762ab3c5512a1b164c9e752b18b4238ca577c30d15de52e24aac937061a2552932c4a919fd47862e291e09a2f08b41714c81a4ca3d3c0698ef498bf2a0c1f88a3e94531d8c514950d144d2a6e54d8c5f061a345a560cc811581478637f87630d7e0cbc4408817280d321e33887530a86151c2a4843f0dce478499a4009883a165c1f8935710e2225c93a86fb0df21cdca838873114a1d9c6bc92b10c5a186c6fa88830f0e17e400484488fdb1db4ab387cd990e21ca3cbc6550c5a186c3e687ed0f2e0bb4af3c057048134d62548c4c999b280c5608d4526ad31ee69a830d18f530c6666830d1861375ea4182dc901b375c4064e2d8ec6102c35f8ce1065e1bfc1ec8e2d101320241ae4b1b87ae0f6458d55e5861a07fc6578c81185e30eca1e8c7093ef0f8c1e789f6abc70f941ec8cee933723a44a4830d133557863dd888a9843327c1868c20ab571dbcad555df816202bc62e4c2d998e0c346164c7998f22aea3e2c3f10f89577634c8697236522f609f8155117936563b181ff073251146ca93fcabb7156c0b85517aa2e52eaaecc3591f9551e6a3c95d91a3931fe625830d18fd57661868c64abaf29dc551830f145d57561c78cbeaba3328c1c78ccc99d31f3ca2186fd19d1320e641950d191552de2a4867d0cf61d4c350801d045a52dc9e89553061a53f2695cd212a4634aa634cc732a4631a2abcc2030bb54d4e10193530406529cae88a4f07aa28f2aa3c76d0406176c43988a52af21b9a693c76d0406176c43d882910de5744693528bab7a1db49458a8313f2551c51f55d387ca529aae8d4a7288a29ce1e78a72a5172814a534ecba51602ac76541cf852a0a3402e81ceab4b1d4c0a39327019a569401455cf861a52e41e78c3a92672a044998a70ab870a54146807904ad56b62e78a81158256b41018775288a209c43b93870bb134eeae188ec95db2c641868aec990332041868d3a93e30c3c4f855cd821213c2ae5c59d0e55572618683990726304a9f7c30d071630ba8e4d3ef23922a029f7d3ef07320e4c51d53efa7de32ba69ccb1715cb0c445724c4b9a720c4462555c78c4a4bf26a3c4a91a8d57163b39242940b28141f283eb13e5281650283e3149d570e4cf830d1299239e47388e9256d56fe49f830d132156de3b7876b14fd308eadb8a24982f308c1928311182d56de526830f147d349e51d8a47149e28f435f85c3288531deaaa8d6e98df08342f64aad98de2ab45184ab998ee2ae2637cc6f06220c346934c7798ee0c94adf4c6f98860c946374ab9ab6e2ae2556ca79061e2ab2ae0c01d1a0e31561868c54803b1544ae0830d29fa007468055c18aa2554c00e8c4eab6b2a34ad7c54f0aa22a2400e8a8698b3342c1868c5898f331e41868d32a9573b2c945d4ab2b5d31de698830d18ed3b2e5478a75061e28b263ed5b51d9634dc1868c7c9d973b2c94555b5ab6a2afa911d22300e156fe1888c44ab7b080ca9555bb8b3e13cc29355b994960f8c4ff55b794660c3c53e55b59d962a02accc75323f20e0cacc92b6ab673bf40698f5eab6331541868a8cab5f315c1868d08ab5b2aec56085971405371e0be8dc6ab571d8c69a55a9898611da055c0810155569e1eb8ce0ab4b1d6c3ac810129f1568e3b192eaab430a8c04c47738ee6105aacfc289050a0e12acec0932b21566e3b78416993b322c64e8af30812528aaccc0270685565e31a8454ab1b449c34a9124a6ef4ddcac695909e17565c34c86951e15565e78486971e3133b6060849c8247048c6508ced07ae2c5a913c031244d565631094a4ab2701940e74cd98d7a1afc66c55918cba0acaac7c01104564c62ac6c0210685562e31a844ca95b0774a56468b8bf61a2a59dd4b9167556060349202a3f3051c8fc5533aa6254ca585c3cf07c60f94585557785ba0b8c1fa82b2aadb08b4314555f843a086416e548f936e26c42a789aaa9130e6466a4b3ba91e359a075c76f0ee635b2055c0eb04164cac0f6816f2abe030405e80ab017655c459d9488aab30c3c62755259a06342c2a68d00a913039c260948896772cec0e7825900fa1d4c9018cfd27a2086411593e523ba3c54ab69525061e3164aa9c54f18a15496a7e8d0a9e2b45448d4861d1e29542e16f83c70565)))) (q (q (q (ReplayFast.packedGroup 6 0x22f610095d5192d22060ee8ecb0cfa0c3469a81dd06d2572403e8ecb110222f41f294b7297122f633e887c9103343433e8d4711792026338875327de0f9441594b9104e152442794ea86d331640eec0991d9619f4055807d0ce21d4c0ee8369073e37e4993832d2456235c44089130442237454c95ab157a29f45258a6d15561714203839907ca1bfc35e880891bb3b2c3a983691bf202640ee86a1094a220433e839f264e48ac46b832d01562374549491385c60b7420088e7840a567246ec67d14ea1d34338820311ba0e641f28e1f192e20ac5548a31152e29ac41080b90dfe57ac2c293a091bb080c203876d0b7e291c51e88d98a9e1af452d48819d9619f404c83690ea637e40ee839f264e48ac46b80ab18f22b045578d451101235e3a995810a8d22063b380ab1502080c5388caf1a760e7c3a99327245601f476586792b1e19f4aaf874d25d6280c102959d2b4a0b7c16e81872b3e547c90e9307156e37b4552436983ba02ac338836911022a0c53e8a65147e29443b185bf119f0f645134881815607741b48ecb0cfa19c43b7888115322af452e8a4b14da17141f28a26910302ac0ee8369239201f4765809911024e1c10189f50b7e1dbc33e867b0cf21d34338875326a615242a88545087e233c1e68401105608144128827104256744038877109e0b742ec8a25044208b42c285891452235c1ae93351225233e68b95b4910302ac0ee836923923b2c33e867113e6236452b83e514e50da68e48c79158228dc5408caf2bc629c4530882b0dfe0cbc41088152bde0da20eececb0cf619e403e955f01561d343a981dd11020e7c993833711ba0fd41da83b705ba08b4473861712621a8421388ef11aa233c2c184a52852239246ecd1713fa237430b49fd9a2e185c477933b11a92206055888114e9002600492429103220405591c903ba0264765807d13fa2af4519938714ba1afc525867d15321dbc3388753190e072451c83f513fe55bc4128827114a213c37393350a9253a251cc3e50e9a1d4c68b83c711ce06240ca952313fe2accabe8aa093fb220405591c901323b2c03e89fd079a0fd49c3882b104e213c43b82030cfa19c43a994a70a92151421f8a2526ae27ea512ca39266a2a724fec07d0156557c765809903ba4724440820313ea19f433d86791a2e56bc9c382030ede574c3a6875311de28e45318a9d0c2e1afca918aa7190e15440e4947f251527d633e86710ea6293c5218a3b144a02e4a638a450ab24f8c2a28a490d4210fc2c484a52b8922060558a7501562a340558ecb03ba29048e4867b0cf201f4aaf820311b222041e683f52b3652e4413854f10ee2ac49ab89fc9103345c44048d9a70e3b2a440c2031102238c5588a590c2e531c70f8a9f28062aa2440c203192d0776765867d00fa557c05587531a7607741c491c9264e0cdc0a3881798fe57cc95b41dd995e2a0456083e518f21d9c101882b104e351443b8ccd0bb208141fa858524f10266765867d015619c40978141027e02640ee8817110227d41cc838f2ba230b465e8cc1198a1d8c2df820108121bfc254854f0d7a23624fac07d1d9619f40a0813f0132077433880ab025e205c44081e518920f3420086a1094a27d463982011a52325c6624d2984021db42df8d0d192e289c6734c978eda54fa4fac30d03fe1dbcacd8825104e203c43b89f5185a287c93549f58bb617642a785510b0a4c1c63041cf827e04f411689f5039d312609f813b067a050433e867105c6088444086a1094a281c6248c73ab5633ac63d93cd185931260a0813f0442281c33885bf0eda34346248cbd198a102437f86bd1cc235e2624c2210ce238b2503c30d03fe281c63d8c2d18da50f461c4a0783fe0c3445e944507ca2094a5c88070a9e0d7461b832f185522f61868c312a8231ca440c671184216fc3b6820110fa328c6418c97193621bc254854f0bb521f61868c1f1836304c2549540902f31e45608caf2bc6361caf2876719de31246948ccb08121bfc19786c110fa22044078817140e0dc20eec099027e0504765867d015619c48e488bd13e607741e686a1094a295c5418a7d14ca29443b185bf144d295e3b78a5715322af452e8a6d1a4f17145134a578ede16fc693854f156229ac52c8a278dfe204a0eec0ab0282026409f91c9117a01f4513822d1d9607740f28a57037e053c0a895b521ed295e03e8a27045a02ac0a0813f013222f48e48ecb270e19c44f98a57150627e453e95a314c9295e33889f30cfa101c52a8a9913fe2af452e91e114d92956ad7954693e7293c51f8a3d07aa27ca513c13f1d9619ec69c95c293eb054c67e49f39496293c51f8a47147a16fc3b6938a917b31e45608a81195e29c45578a61040650f204cc13f028207b40ee81e51d9619f433d807d2abe02ac3a6867114ae3c541fa89f313ea08ac16c83cb2962184c04c8457144e22f4ae495d10ec6312c1c78c2d198229546624c4b9842325c64d8a558a9e504245ec67100fa02ac765867d0e9a3c541fa89f32abe19ec09f8a5713ea0b6411581dd03da07941e594b10c26026422b8a27045a22f4ae090f6944f31e46a293da93eb04fcae149f380fa1d3478a83f5079a04fc0a08ecb015609648e494c904420b64ac989f3270e19f4346874d0ce2312c52889f514ba298c52a8a27040600242cb80b92b89) (ReplayFast.packedGroup 6 0x240e780ab0ce21db404c8a2b14ca28fc4fc8a79081a05f41eb854f0d7a4b0ca518a77256229ea04cc3ab1d9619f400e813f0ea637e41cf932703ba48ac46b807d0012073c0558099103a0e649c395bd294e153c54443ab803a0e7c3a99327065a051c09f80091d9619f43a280ab00fa1d3469d8c79150232bc6a287970eea080c0e7881d14e2280c39585850bb221bc43888150f7e48bcaa78ab725622a921b4d55f0bfe08b49bb82dc839f08141fd836881730f5c91793a927d9007605c801d185a30840ee8ecb0cfa123403e81cf2abe02ac4cd92b71a0e0e3c35f86710ea60c340ff876f1872317450f83cf0b8a105c712882518ea203c45293bd18da1394373854924c5007624680b903ba0024765867d00fa2024932807d1d96077405c848d0012202464a801d071e01f47658809197d007603e955f1d96077405c848d039e00244048c950cf619e43a983ab12ca007458483cd07f61f3465e8cc329ce2c023e6c76d04021f342ed43aba9fa1db410085db10e621f420680af197e1db410085db10e621bc2df867d0fda04e41d587928fdb1fb468843ab901e19c435f926b0f9e0eaca9b8ce690fb54dc62148098402073c33e830d2b92202469a867b0cf2557c3a9887d0282259440b882b297220842a48551102a54c42a18c29186a4f5c95b84e518c5205e1e6881715c521f63b685bf0ce221f42a78551186e30ac63083cf0d7e4ac47128c6a90fb1db4a5385db079e21cca9b8c369013572418682010cfa557c3a9895518364adc254887d2a46050460e855115de529c57083cd102d0da6ace82de839f073c1b4448d81720774765867d015631e46a28a9b279232bc68586710ea60c349f78c3b185e573c19783cf0a9220ac4128827101e213c9de848d2a4e31c205cc1dd00123b2c33e807d015619c48e480b910122a6453e8a3314ba292c53685c50ede1afc19783cf1c4a2acc4408369113a56d4373489d8d7e1dbc450836f10162054173926b03a20eb2440c6bf14fa1dbc097814124d62aac40592b111422a842a686e6901302ac53a80b9015647240ee8ecb00fa29049c382030eda19f433d86792abe19c43a9880906d229544b2881d082e52e441385490aa2213c2a28a2f2a722a5240ec3cd13ee205e47382de901305040e78a5486d319ec33c822d05ba570c159959d0032059467e40b9815647240ee8ecb0cfa19c43a98c79153628dc5408caf14e229846a280b90eea080c19783cf1266105c2a48825104e203c42793bd091a549c55741dd80123b2c03e874d07ee4a9204cc0ab14810026765867d0cf201f4aaf80ab0ce21d4c04c81dd0012563c4898221045a0da41cf8df9264e567cacc832d24561a8446b84a51012205cad58c7b18423c6c44083990db633ac692840907b21bfc2e187cf113a200c40e8361280e04349468b14902f19f43a686710b7e08043b688171a1a3c6c44086e10db6176c437884b288630cc671840d26ca33a422b88bd8326160a40bc201080e0c3440b839911033bec0698f56902f1db42df8c1f184a236460a480998f22b0465795e304021d9c404830d19de1bfc9758b19251a471409385492a1a347a404c767040232bcaf18c3b0dfe4bac576928d238a049c2a4950d18cd0da603e80990012244c11081dd1d9619f40558671101231e4ad58c7b184230b435f838f0d42129440b836919d634541ec8d26902f30b41c78c7b2b5619c450393cd19d5202603e80990012244c11681dd1d9619ec33c955f0ce21d4c10088810a5a202440b88bd12722594467838f12792596a9185592a79233e467893d997a330c1ec86ff2acd233e3b685bf298e233c67249398eda080433e87531862351cae889a10d7e4adc69585511bfd22f63b685bf0cfa19c43a989551946320c95b886f2a4657b42c98c98902f14b4100822d0ce21d4c18695c9270e205c45e83e5288a387ca5c88210a92154449c9263256e1394a918c62917b1d4c61e894f079e4adca5c855118d1205eae4830d04021d4c4aa8c13184a4adca63952318392026100807d122608b4765867d2abe02ac3a98d3b1a8a2b0454d93c9195e578c95b87671012548c6778d1f0dfe164caf4400983ba0264765867d015601f43a983a900120e7c6fc9327028e1e5c2148d3b12aa235c4cd874d0ce216fc3b68817132a264c4be89a1127a1af437e8dd5081a49fa40bc30d129e250c2a78d948f2f0cdcaaf881686d319f4aef86710ea60c340ff944518ba209441388a5109e52ec2a485450d4210fcaa140098012341c0ee8c5500130da40ee80991d9619f403e888113e649944f982010eda0ea433e82b504b219c43a989f5192a00241c78c27198225944b380af117a2c041f8859726ae541c921887310de21c421f88a50fde212c44b93d126ca49d42a487370df21e5c3714009992a08043b6868d04b219c43a989fd016222f40048b010d7e531c46e8b110a924f8c2a28b13087e1624ae240098eda165c00449fd8cfa33fa4facd0d13e719f418695c91a6a080433e86710ea6316c4f983e5288a52e44138549109e151421f8c4d016212324f9c2010eda19c43a98c131836531c0588c1d117a156457085450b2e4d6245ec74d0ce21d4c10283f524f206241e38585039255d4921488186d20774765867d110232549328201117a3314498c6bf071e53f446ec76d1bfd)) (q (ReplayFast.packedGroup 6 0xa4969805d05f52aae2d98e030412071c0e081e70316061c0c294ed156e4a642f484b50a9215942ad816b15620fec5708843054211a45554ae1a4162aaa50ccb8714320c945d94aab89da557c54a847b008a10f401485ff0c4e01e402e94af256a2aac5b98e8d14c209cc1338fde955732bc5558aa914c12aae5558ac11fda098c8054ac184b609bc8304ab1830e06240f38ab100fa210a55bc2090b6607040f394ed030e062c0c492110e8a0bec421805d156e179c0b884b5050e020c0228aa524ee11ea55bc7450ab617845589397054212842348478952f32b46548643152d2ac693b82b10bfa10f423d4aaf80f254d2555d1a11fb62a5c8d784ff173529865308b969553190c5394aa78bf64772539cd6d1a9e35642a68a72954b0a849f54aa1873e471254fccef199634bc19793de953b0f641f28ce4953326e4a1f89ad1532269a54dcd0d079e33e254cc58d22752a5e8c191af0ad6468254ac427084611ea53cc13f02d929ce6848d59151e32b46ca8d6e943b2a145338a5315222a2454985c50ce61bfc1c993ca93ef109c211847287df27dc8ad43e197be0f8464a83e919610f861f083ee863b28745398ca1063a28fa539c31b289d28765e08a1d064a2f22493c927125200a2538c54d1b2929b6303806294d72a1c6a78a65864a3402530ca6116c1298e041805900be1282530cb8f172a28446ca8b7c94b72f445df8d9d1795296602f8082901b0fec39941cb839a072c4064a57904a208440788152bde0db252ac5b70e6529460a5927123f6289ca6f4a4f8e9a1d0434f4a49841a15943bf85ec948f1df43524a4384e221a251ec0530d2a186c13f928294772eac5d8859115a524e62ca893894731884a0949938b0e46d232ec65d1325236631288d8946f1b2caae4a33841a2eea274c6cb09d128c60188da690d3188c43445a98e1616a2515c6cb2a4528a63699496944f18f4a694a258b824e1250fd3c523a5220650f88811ad2152c6ad4995807a19321b0c99506c20e541ce8cbe872318dca2b436199aa0e4468542c385860d82440ca1f0aa2220250fcd4d1aa2153c6a442c385860b5c16082d31e510b0e1618f2d057e3d0a161c2d50585281e04983bf020a065a501c05f240527fe956850709f23f324fed13120da098480b487d90fa27f462b83071a1127f61858321187d15e604a8579032d27de8d085011fb527d689f907504c2407a4f9c307064231924d0c8530f49266e77b90f4932b2df45ca839316d9264e31b8bd4844f187c029822692fb3bb41358eda92f73b241358ec292f325e478c826b1dcd25e61408269211d0b0e16182d71fe5259ea56928092ab082c4a3d4ad02dd251610181fd159124f627e8f109273161c5684933aa1e544c966491396aa2dfc1878b9e91cf03cc2809256919f187c8d9427584ea233c76b8ecf04d63b42467c8cf04ee097477248cf919e3be213ac8e7050209a413a8fec91cf239c7ef826d2015239e13c825f20c12366310861d2095235e30f86230c4a4562467c2611dbd22f6874850121e522767668f030a023c42440c54d1aad21f65a98b7d061e2e4a426c103032d212e2b381410a8d20765ca8b910a9e2e3a40bd0ed20ba09b477a47ef8fde3b8a404cb95171a15445c847ef8fde09b413c8fe68fdf40d412f90808fdb186c310914c844f00c491282268f9b475c0ba479785aa4c2235bc6b72b991c0e32b82c301124db4052467ba9960b247ba82c7299519e679a88aa89cb0f445868bd707b63382246c84d26c910366b6839319a50f461e883e707a62f4a1e8cad907a22c1a1d5d55702d90da68889121226244cc7af8b2b202d0d867b29099057a40720eec10309d9073e0bf858b1bbd069e35f836a828f10544c841378f86069a099c2bd28b5044e14f82dc821f0a740c483f5079102ae14e83f705b5027607f86b881334d5c91c934e80ab32541868c18803b08ac03f829480133b2c9928008801b1af42e2876327fa2284a218ce080133b2c33e867900fa557c3a2874d0ea6002400e839f1bf204fc993814703ba563c0e7922b11ae026405583692b320214952872b079a16140068c211a0e577c3388753080e0c340ff876f073230e44a2894718ba2ba4636956f0b8a05f4413882127461e4c648884f0e061c14099813701b202749c6848a801b1d143a6839f0ea64c9caaf813f0cf2563c0a383692b321cac2c292a5079a19f46fc922b11ae073c196823b0eda0eac20695ed10e621bc43888070f7e499442588150fde1db410080850ce20034917811300aa153c2a88d232562346202ac201016219c49218815245e02143a687532822115c02a88bd1625015620e8815245e102410085bf021e371c0be809d27461e4c1d6870300aa08549c64113961e344caa792b11a1d003615a8b0519ce25e4619897b19c6043c05782ed26ca4cd414b925d08820b743f58221001a044c1b043698c020da2206c76d245619e4ac78753028e19f4aaf874d0ce2255464d8c4b06d2153c35e84572b3222f464e43ab8cfa0c3469a820118320e6440b9553294d02ae62c809980fa002400e813f03ba073c1cf8753264e0cb43a280ab0e9a0eac04c8a7d149629b44ff95b90ede0e640fd84170e56209c41085850f862054aa7922f15424ac4559409987563b2c33e801d027e1d4c6fc839f264e077491588d700fa) (ReplayFast.packedGroup 6 0x562108c1f50b8e078c2e680e92871075e0698a3c83a74e4443c41cb8a5e51520c0c7670e4904be044812e8263063c085412f825e17c42f7883f053104be8de812f0fa217cc3f28298825f36448de40df871e0cbc35f86ff0ec6309c40188a11162396c1ae94bb0dca1c8438f803b0a0a186c06f8819280e0ec41d781d30302195c15f88130d1e04643c787b481bf1bfc3b1832f071e309c458871f0e42161435f88a10dca186c4018e5b297614142a4835d0076043452b81cb11361ebc1b186d7101e0dac93593bd04c218bc0ea812f03ae04c440986710d1e19446148b8301be084401d8d1b1a622664692869f0e86498c9f184c71a5a1ab42c885f90f66046206fc20d162617a40b784a50f0201b40408a7f01be0bac1934b8397060e9c1068170985314142cb81192bc219220e5c38f065e072a613c80b102a57c2612ca2701962c2260dc59703fa4f3a433c58d11592176433885c8327064c60d4c23840a05ba610d3ab0e41083e2d5820f0bcd307e390934b2b35126624d84990fc530760ca8715078d306e0c780289833118c3f1449983ce12642c144bb841a12ea60bc77b0b62179260ac19526651c4e2d2857a8e1f1c3c38986169827030425048418ef21a8a258c039096221042184bdf8efa1b1c3754bd38932018a258c5c50b8212c222dc5c50b82195422d44438b8a170c221485189a6376a258c08b08b912be75b84b11d0e2f4c42885c50b7e3aec34984ae97a717142e0883908b6195475d44b18962399c2378bd297ab03fc0144bd38b8a16fc5e984631a8217142e184a51626156c69f4bd3894a2f545898bd50b8a17042e18bd30ab635ca5e9cebb1d6e1a4c5ea85c10b8612942ad8bd31b052f5675d85c10b7e129475b86930d42362a5e9c78123e912c62588dda97a3058475144b181b200e42e285bf0962214c41792471d7520362dd880c89db15dc27884ed0d964f425dfc07725012eee32a84609737012c8f340758aba01d25c2c7710bb12d4697f8b2b8bf64c4a58ac20325ed216e021805d10b52c260348b08962708342f34b0f9e3a095a584c63d08a12bbe21484dd25a52bb6358833e8d5f1acc357875e864f0b1c26982730faa1fdc1934ae9a9ea0c9a570d49524e9215642a8830956f12fc35243cb8e1a0f2a38ec6fd0b1a1c72555d3f1075d2a963b385930dfe4cbc2e946c59c8e39140fb46c38d8a1b0c30b4a9f8746231a2abc6c70aae1baa54dc6c92921176e3b885da95331ddc39545db840212b42ed4a178cd64dac00140758d8e1512039c075000201ca0a4c5fb0bfe0524a5e84f100361142179c2f316b6285c1868b84952f51e4aeb4a738c721d7a50ec1b105c508261449258801b0824a76800c941350fc54d499fa4be0702104c5b303ce08240e0899f001b003470194aa933f16cc10484c10bce05840734709982e308a179c2f3064a0c3c50442f396a20c44507402b8566520c2fe91dd08f5003610485b30f32003408f81250056267c0068a1d02a2156c10485b30f3200ac10e81250826171c9fd81f70316061c0d8870905422a542238a710c822abc23482f305c529c69cb82fb0d12562a50ec2090b661e64015821d001a049408f8aa50b8e17a42da8745133e28740ba91c7152a05d409e821d0f9a4e94a664a1d85f6049c209814f27f607dc0c581b11532111c9f38245074d267e10e8a9525a51e663bf85650bd100ae1048aa52b0a00340938125023e16cc701802b02c617a42da87430e8a50dc42192d32a62267c4dc8957132226ac46f8a71134d00ae55285b3041200ac2f481750e8a4f0a015c02b05ba00340a8802b024a047c20982090b8e08643cc82370c024b4c97182de8f33003410c8151154a08242d985c70526091454a84468cbb13f48d04447824a047c20992d30cb900ae0068125023e2a9420982090b8e00ac0a88163088e08649b182310c020a4c96982450cbb07dc0c39348888f00340158163154a380c03e8843017e0a54a6e402b801a049408f85b3041217a43a28a95286e4d12006c00d0d1208242d981c1030e062c9058aa5242205b4015807d03ce0bd416e828305e7496423d402b801a1a2410485b30382061c552925f0ab648442b2854928ee06240e38e0305e6197422382d912660a3c530400d841216cc0e08aa524be156c0c3818903ce071c17d8843272e1904015870907f60b6475f800c8e1349dc15885fd27ee11ea015c5b304122a940e08189030e079c17d88430056497c2ad93970c82071c223800c8c8312d49fa44478b661dec1fd82b10e121caa006c2090b660704552925f0ab6079c17d9397242205b4701823b1086062c2b0818509da0e242b2854928ee061c0c481c7079a0ffc16c82a108d211e42f08e85152e09641218a73001a32bc6a88d71153e33546ad8a9119ee07fca1e400d8ed62aac76c8e8d1d4e1904029878b0f321e1c22384490b8a19cc35e800d19ae33e47128d64801b19cc3b5800d1b2a2872555cca71962325464286bd06de52ea54bca7314c22a5c554c32315212a5e5548e8d152d2a962d98209155648b42b08127260e1d143bd85e7038e48440f381890316061c25a84c102e20bec421828700ba020c21c8aa507fd2aae20982090b8e2aac0a68ab7030e030c0fb4ab7841216cc55581610bd21d14092811f152a2ac24cfc9e9133e0c944764ab1a86e))) (q (q (ReplayFast.packedGroup 6 0x21cc4378871114a20543df922f03520d2c9fe42cf8d6613aa0a5c3a3270502de167845f029602dc22a92cb19c72d1c64eca1106322df2649cb45169e0e6459f445588aa052a63ac20527f50b3e0a58455016e117c0a5805f2596020c0218a3518c20b3c615ca21063e2f5a578c3eb15e12c2e5788b0b19252aae25b8b088f1f0f54ab340b78296115405b4717a1e240e41a9912888ab2c241a2c4b70d4102de22f814b0e2e0e4402f93bf19ca4b2c91d845103da020c14e86070c72004c020804500864b7c55585430a9205ac64e8455068a30ac0cc8b610f1e2dcc63a90f31f5602dc7ab4c7596e6440a615c779199a48ea555c14b08be4efc965805f08a233940ef923b053a4b7c3bc808300860104009860703ce0b8c5558400984b2c34686809919c12aae90381c094034fc4a794717a72e4efc70743918efa4b7a0edc6ff1555052e22f8ce30826395c02f814b277e339470784512406079c0ef81ed017e181c31c82f725e2004c02081db053a0d0c6188a0b07221c5c2ae86ea8e2f0e9c0b8855b0e2d0e4650083910ef61c5a500c77f0e2f1314a1c8ea887230e9caed878283b7017c22f8ce5017e53720a5c45f19c6017c612839123aa31d4041801100260114615814b263e53720a5cb0908c64b743318491197a4e5c2098e572776076c0a58a0105c5052e0a58ce725a24c9c0b585430f061c5c3af4ce7a45639fc61d87829857117c6718c7500be020c9cb91d5197a0e446128e57008a104ca6e931f185611ec17181b519ae16942004c2b829607dc61581672456150a66bc013002206d40cb41db8922076a63ad39723aa32f422f8b0925ba0e44612821b1cae017c2128c7494772f547cc834f1ff924e649c8a3a98eb052c2098cd7041601ec8fd91eb02d6024c63a932699cb4efc90182fa99c7010c52c80bf04164bfc2fd954d28b1215642a84b29407280c547831f1a11335e209820b00f607dc08180931561333614e8b1b88020b8a501c321064629d222fcc83199a05dc50186b5144e320c02f80830086333417f82e30d1a335c15a8043008a28d463088d705ba2c6ca41864f0c0a30bc33494590116117c4464cd799060bfc5138ccd00be020c0218a5f02a60e9c65e8387076a0b7238bc6af0e2d335635784f0999b320c5a94ccba90611ea5a9cb53142133161cc923096a72df41868b5299830fd496d4cbd8c721b4ca384ca9a09a096c8484c9d94be05ac7f44c9b82b20702648c1912b41321e56594e316ed320e9a0887c98ff07f42c592c098f715649314c798b4a11a262bc5650efe1baa560c4b91c1d198633083bb0565297e5608a5f18ad117e41c847f08bd28d663c825b146931e679e82731e4d280e33e8a0298eb04140144aa980fa30f222ad3bf1452565c22a82fb0c724e62505ca0b19422aa45264a3f96c60c8c5224a0b941628fc1918b5e94170c841928a0a98e70d4c89a4c71a93e40ca53bc32114ed0dee1bd94fa98db1d0435c4c6b8d925082575c5750b79280697487270e521d7a46cca01061a2baa166d023207614047c942c985920b3246bc8d711b2409c30d902496cf11943f14aa9863e2d9a50ccaa914312afe102844702e12aa65548abf063e34da551caa3173e0c7c68e4c6986460c945bf4c67a37656325d4c5510a962ea2632c2d929b1318e7ee85072355312e01c8431105e2214324862f21260b3c62542bb85760b9c32b8eb3000e0a62630cc6104ce09cc7f74c61a096096c8474c418b6e14aa4f9c6c70a850c2e4f98c4106163472517ca2f06120c1c53b4a2f98820c7c5174c47988e3f8c1339024988f09cc12d9076985f30bc139825b20f530be81882671fc929fe3068c2e946b099c799417782ee28d4184830714fd28d651a831f188d317601c8c598c3a18bc6f94c5795823f7c133900a98ab56ec2954ac184e62b02626c67f0011312e4178831110a4834a31864898931d0c6e5426f84de4cfa621c27d04de410261ec0bf05f512f6060867d097a1f8a61dc1410d8e15742a14c3983fa162c2ec4a1b8402286a61bc77925bd30d62b08b1283b7104c10691eb0ab6025498f800d03b530ce09f94da858b0f3416282cc915722ac34f4c318da64aca3c7c78f205130be15088c4985b0f6419793d728164ef23f3c5ad0ef617a2325c62f0c9509463f387f5065108f61338695059e18bc30d8ab705ce1f9c3ef88850fea08f4323839304a130ae0fb81650705075e01681d698530b948f74c2789222c2207bc0f70f912f565ea835106b242e25eacfb9069a3e925c2c24305f52a7e3648a9e908f211c5dd4b8383fa162c5c2937f0ae12c6e008804326312c1613c94f695e32bc45858b1b16092ade17391ee947b0cbc85649998b964d9a45ec4d9298922861a38cae909b1e0455b483fa9c632ba40cc17d0759204e0c784e10af9179e8f2812d02a24b8a0edc1eb03d2079c0f281db0bda179c3a1859b109a150a401c62528111ed60208bd487631cdc1d847018eda46fa343c0bf10ea210c0fb868729b5037e1ec80de85570aac04794c28adf15c42b7870108bd1ece45e8faa8d6f1adc6d847af837a0b8a3c7d0bb06a23efa3c4d271144e28a2392c4130f0219fc3af471f87320f941af46e98822050ca7c86c907051ab69b981be8d1f4adc34f45ef8f1208fa1d7c6231b6a21a21aec6e90fb10c9e02092930366) (ReplayFast.packedGroup 6 0x209441388070f861c7c4ae880b0a9e25bc32c89e0835b255c1e68585084e10a414d8389125604340de8991035a0e8c48485af104e1f0c964895d131230544ef45af905653ccab789e513da1d8451941ad837a26440af810d07120f342c28613003e18248e881ad074a09542d7891b1206202c3e0880712e20d6a405c42708524b244ae8983182a27422d7c01f0c12095447985af277a25c448845af803e182412a8991079a1614408880b0f862084415896f0b5e2574478897184e2096c76e496f879a16143948a330b42241c4ee895d83f605fc0d441ad879a2764484897511e607ec9de881110161f0c41081ad03524b24a2282c71a6a26241fb89ec9257152495345af879a264432c89d113c225c49de880b104220aca7989dd0b5e2412486c6fd0ed21c8232cc427085230542d184008537255c35983cd0a92184c0138423084e10a42dc890d06820d0c60a829b13b2240c4e88c6b0d92276c32c814b041a274c69494288cb32744481817f0846109c08686ef283e1d844e98d2918fd0a6e309802706860ed41d48423084e10a432c852f22ee3dec81e90a70536452a32cc423084a109c8b08f6d228a40b484d829b811600dc31282bd0cb210cc14d882c921b24342128429219614bc85e490d92ae2764968896f13220e2c85a48f3884a10a47fd852f1ff1232e2d589068e7721942e1852f0a6a1cea43cc4250852343a359c4f5004e108c00b842925b227fa34dc1eb0ebd16d616a90168b5325446d8895c87031b241c0414780de0ad43008017047101be2119151028e180400b8237084e16d40a3806f22f2187414282590b5245ec34a8c4a8b6b16d4310861d234d16d62da85a9011600e40a38601002e10c4416883710621f743d6920d014a1edc11b806f084a09641428695062245a46f290868b6b16a40458039028e01bc212916b086220b441b87dd0f5a02942da8259050a469c8448c4b062237922dac0cf121a01ba2d4c1470c02005c11b814712ae01bc14282891ea2369c4c8456b91e6248a266c3591fa50b365788b0a828f0b341e681470c26009c300860f0846182421388cb0ad616d41fc83fb0b5216ec1a18923125a24ac4c884cd06921acca5c456b884610a42b5800d10f2258c4ad89611b22164c34d91a490f301bc43c815f1b69232e16681471196005c013812d1b69232e2118427119627562db847a9197108c2148523079a01bc21184290b3e16ac293810d02be21e447b896312be25843b381cf246e39b243cc613004e108c21390f7069243448be9151068627541d483b5105a371c85542cd859a44d22b5c5b90a4513362138429219a43242b590be859b051c4ab835306b201bc7e9815f21ed051e1668147084e40bc21190232086188432a8431106248347fb8668828f405c211902300de00f47c9815f028e401a166c42320461334213902f1e62022c2119023059a10bc41b87ad014a033c416883910f231c423d90430b5619346e0868d08fe131243cc9a7059b009c2118017085213d481082cd025a06f481f469b804e005c96c44cd80723cc2097c037025d01be211806f229a3c0421291431ed2075c8a7406f9322133412c842500de1894ae3869b06323b1ca528f6a80df01bc2128ed520563cc402980d326f6410a34dc2c72b8d13362118427122e0c7c19088df2b5226ca037c601002e08e403784cd12ae2644adf8f9707ca0f3c4dc937512fd1336300801704720ad411b8dcb084a10a446f94ad0a8226ac07388cb0832109c25c89a308821a6c7878ec7099a022c78344cd807202943d187ad0f0a20dc266842e8d37237c07384c3136612e44d18673098226c4252825926f648f430e869b0f3b080c4c8406f90f2180400b8239056a08dc12c8dcb084e3bf488c803300a63754037879d0f4e370c7af4dd5ab6621e6300801704720ad411b82591b96109c16c8dd51bda034c7b78f451f0219543108ddf10f137b67838ec71dd63c4c32a80390c4210c46efc82d10621f9490694a90ff937566ea8ec71dd63c4c01c948b0c423a0a6eac03300a601bc3ce87a726f63e04a4590a89b97180400b8425084e3c148af803304720ad47b5916b01a6022c31081d29b8f1f9492e4db59b22269a3bfc77f266d369e1c5839912d22a7c4db4d9d8c4a46f26cac6332bcd3646211842922a2362e7e98501233925de4bb8db113b5361e21185bb08f927fe2a489fe893712dc2128427093534e60a08d389b0712e467643ed87da49426b9c0bf0c26009c3008017053a0fdc05582f5257608dc12183409a8f108c2138d458b7611ea69fc07d260134ee3a982f69a731094214855b0a8134d6213842902fe05f44958c15124934c6213842912fe30544d64d2b8846109c694c4a508ed349e4b98db113a5348e824835121a527a669189e50ee227a2691c76b0eda278a47cc8f91b62240a68cc42708524f142bd81e70e9a210a68bd33126ad344e68985910b2e2772689c9070b122412688c29d05bd343e0a0854099fb1e04910455f841a157a67cc1152145243600f801701051c4e21384290e161c4a469c689084a109c06584a291a3234418f830711a52346468830d121933be2148c3a893719f424d4ce983164f12673c425084e19c433984a313751cd606587348d671294239468f92da36c44e2445f8bf6181c347445582fa07f43b6854f1cda)) (q (ReplayFast.packedGroup 6 0x148e1f2839910550c06180895701460ad40378561136226dc29188a910ee34ac29845338846109c23b45318ece028cabc89908a47028ca5d84bd87322642259c42708521bfc37e8953182a257a24ec42508521af435f85a886030c041b7c99107ca0fa449143019322184c300849d002e08e40138423084e10a41b783010b0a14a425981271a26101460a8343068e255a180c0a30a460c044a48937198a25321b7c07d093a12f4291831306320dba291c0a30c2618043078609125a248c662892e897b008c3078423084e10a42c28529024e344c60a82b11a310dbe051836f195e258446a890f246202fc5c2839312a10dbe051836f24620e641c5892111da25d405f8b8486df1da405189e511d2247422e8399017e30f45c294bb04760dbc4b944b3884610a429181630a51127621184290ac216ac291448981024af2242c39d2a01120e2ac887888bb109421486bd0d7e349a220c5c30b82274220cc425084e360a14dc425085225ac6d889bc84df1db4051842508521b9c6bc86bf12ed073e21284290d7a1afc47c40a38a9221e414d85490146073c3bf89b0839f09bc0e789aa853726ac2a589a704df10a42a480a32919073e4db854d134d06b610281bf035707940b840b592ae0e2c4b440a38146180400b82370a9203dc05a85cf0a9221e4a4740b5816a16ac14d948f014615243008017046e03de1d286f0816b26c44d384190332028c05a85b11372073c07b40b5804e108c214933d13fd028e0d584410a9602d40d685c30a5a028c1968423084e523c4d392d10b6e16e42cf8969137223f44d6840b02721d9c23b817f03fa129425b84c31872268c13788de888306b44d840b5835a26cc05a89b0839f0fac4c840b5835a06ac051832d05921dc42a585c30a5a523c4d392d10b6e16e42cf8969137223f44d6840b0d824d5c0fe86fd10de02d40e787ce8593109421384a5094e12b44d18ced11bd09be962886e83b319cc33a89c111a625220e7c6710e7a1ce42a585c30b0a1094213817f170614cc3c980ad19ce128c2db89c304de264205ac771094e19cc05a41ad8356028c19685c30b6216ac2d9859b1372269c47e89ad25de15340bf886b136e4b445248969098212d4205813911be268c0fc80b10f8d02d643f8877187102ce192899081470a6c4d580b3035a10640ec80a30b7216dc48540a3816606b420c80a3039e06b405984190b720762051c0b5059200e432c808b03b213d4217883713221eb4054831901450766214845d0882076405a89a709f244b222ec45d0a9616ec480445d8b76241a220c9e70a96273a0ecc99107ca25842a581d8883316cc47e41d993220f944ad41cf93220f9447b41ab853626aa059c29b035a02cc0e781ab0b5627120d5c19901ee07644c840f789ea009c211801701ee06ac0968fac83b30fac2d889da839f02cc0e7899107d616c44dc41cf816606b42d58199016a269c0d5c027002e10a427a81ce8167066414d81ad004e005c21480b3135606ac05a89a7039f03dc27c812d1f6106ae0d5899107c6256a0d5c54b13220f8c4b040f7884610a427d8507220d02ce14d8585084e10a405980f713a6274460a85a11306276c37f94070ece0f7c9d740f7816606b42128429035603dc7bd852f1ed903de0e780f7084e10a40ec852f22ed0766212842722c103de07b852f09ea108c21291450116109401c842f105a20e423085f1205a0b4472983e3132103de27a84250852459c0cf819b03fa14d421184292296022c2e18419085200e4217882d1072118422e85f7088212243c28e9b01ed073e27a84250852196404580b5007210bc4168839177644ac2979114816b108c2128429016906ae2cf89dc816b441c2979104816702d405989c111a606a64a4899109360c3c4f140b3816a0a6c4c880b3137a234c4a184270352238c25e830f13ad06a6469830d128502ce0d6829b016a2644a4780b31346234c49f40b3861a02cc1f181ab12b206a406088d483531ddc212842709461d3439640b3835202b405982c90eea07f40bf8585084a109c180830f039e21940ec92c1094a12744d141d989ea161421181d8859310942148f590a5e3d720ecc17f006a02943d187a90f4a1eb441c91f710a620dc2b784b3085e076480841cf90de1ef461c8e010592073a0d4c1a90cb21dd420381fd02fe1704180830f0f921e4c3df886f1c02073c61c808b059300d405289a1096506a621284290a6614d488740b589ea0a6c0d685850b6e02d44c881a9135509be1f5877503fa17644388897121907663ba81fd25822c541ab8dbc83531dd420381fd02fe170427a8425085206ac32c81a904de443c299856d0f2607649dc426f8e7612049dc41a98cb2109421481a9091215b488741ab87d60f8c4b141a983aa1dd420381fd02fe170421184250cb2076424492c1162a404c882835704dd02d60bf8419084610944e988cd13ce1bf44c8840703f60fac32c82c90f86207c51281a9035615c4244803501e6404c88280b5105a200a164c3eb0ed2184c300860f0c1222e439182e3059224b20ecc659084a10a42408483090a443c0ec853110fd196621284270852442c29791168537152443c41ad8a9221e435989a70a924a9c0d681bd0536240c2a788ca8537255c14d81ac8b5f09c43c5429b837a04341e6858513220e643b781fb082e) (ReplayFast.packedGroup 6 0x5c0e7823714bd073e051809f122e076418b806f02d6027c48b801f039d07660ec8991028e23420ecc01f0c1209549658991060e24fa0e7c60904aa180400b82371265027e4d9802307461b2404f41cd8d82129a0d4c20d0b621e620c1c5952a9d051e1c88022816b02cc0a38991016a26cc187932d127d02d61c4802313221df405a86c90dd902ce01188df016656fc1c889b2828f245c4c8839712ad029e26080e6813f1df437640238306008c0d488fd013e13444d9409f828e027c4948d7313220c3c49f409f814626dc04f89b1014e34c424188710f7e07f418089a70b1e05fc1f689568353029c4bf41839a8e051a011c09f0602028c01185670b51008e04f81470046183c2128427085236c40a085470e861d4c3a581830a66131446984a30536079c0d482af07ee1cb20d4c613004e1e320c1c42508520504a168546813f34e404f80a7060207644d3409f828e029c1808027003e008c00b842925e616c44d38d3111be25fc006873111fa249c2c7809f1ef1051e4dc8147066216340c14147839a060c37e81468307029c69841478352028c69589b70532060c0a3826f090e1d8c2e287211162073c3e742999d423aac2ee8e94839f0cc46958301136e028c0138423002e10a4006849d025a073c6c892ab022a17747e5426f814610948b6916f0bba45920d4c9b70ec606a405380a3084e10a44c2845d182a277437e8721116e2294a5d8991073225820e6c1cd035226441f28960839b26441f283eb001a23da0d4c29904de028c4db8d2b066206a42c981cd10e2225c3b680a712a612cc39083cd1a220dba14cc26f014626dc69583310352164c0e6886f0eda051c2e28991080e0a6425989370cee1f3a14cc49d136d09be05189b71a560cc40d48593039a21ec41485231321074635f838f297506a61988d2b014e26dc05184270852262c60a89e10b0e073443988a504de12f44b141478532074446981a903a20cc469580a7136e028c3b683110b26051c0e68871112e1c74698431191a6253c20c849b11de0c444f54147814e051c698429b814e261c49d831111b5051e05189b71a560cc42c981cd10e2225c43988a50eda0a6437e87210536028c037814705a6411214dc9b70602028c21284291096159c35d8db129760ea44b441d185320cc469580a7136e028c2138429138626044e08c150b2607344df887310de217c452886507660a6c35e84c90a6e074496343b381461afca5d83a98726264214cc299096a268a14ccd39066234ac0538429231207664d584c91a6107363b685d28307028c2139175230217748be40a7814e00340c140a7899e0c0414c8901014e0ea40138423002e10a409688f707b2130a0c1c4cf053226dc1808183120e07644804183899e0c041d98ce9030627244ee858d0399060e1d98ce9099e26dc18083dd138e16240c1896d01be256a1eec9b703b2133a1d9c301134e16142d389b7099e07340ecc9910dfe080c3c741cd899e26dc0c1897301be25820c1c9b7099e1d8c37f84090602028c21284291b6211040ec84731392271c4e2818307ba26ec0e6881b104e21fc33b894113220f54415839d07660e2448c8297273d073643b8861103e175c2e9930d039a120429c43dd8146234c20c849b128223844e685db0cea49fa0ecc425085236c422089b7099e1d8c37f8409084e0f744e9845d13ba219c264881f22ee459c43f848703b2270424d89e287bb133c4db8425085236c437f856f07ba14022b7c3010146159c03745018f3a559a267c0a713710a6605389b906020a642cc89a685330f7c4db87630dfe0c04051829908e6256c39088b7114a12f43734299814e0f7c0cc83a9084610a414c84c38802442214cc301033215ba053c7130602029c14c92f3097e130c47080b31399130e0538299135a130c4db84cf097e163c69c87050b8210244d989ab0ed619cc35e8bd91159133e053800d11f9130e4d18299096a029a14cc299014d11ce4db8301084a10a42d942998846109c2d88472814f028c05387790532130c0378301084a10a426744d18846109cad444c38846109c26195a911c9130e18c89908533029c4c882990a66130c47487790602028c2128429063201bc267d42b10950a6614c83318602269a14cc423084e351447e858703061c144db80a30846109c0fe848310de21c440a88650f7e15cc2b8954f09a2133c2d082e513220f4c9648dbb245e48c41d9850101160e4c8a382b905321ffc19845a18b0e07f405189b7090621c43df954f1326126c49b89b70eda102405185a1053619dc24e94a28b43028c3b684090d7e528c33b8958814f26cc4f48301014e271c4ee80a31a8e24140fe8595255e21c43df954f12bd029e05389b0894f1324a8240a793d226dc18080a30166237c20c84a70ce626ec4c9858713220a6c1c992cf10e61a4405344a793d226dc18084250852129c2d085b38d7a1afc34745a18812028ca518d471201129e4f480b311be168425387050b82102405185870ba621bc3e786bb0602028c2128429109616a603781472399168620c87050b8210244db8301014626ec4c9858705361afc3e794a310de23fc2e984a51b0d15be0138017025915b610281be86030c04211842713a914d63bd8a328a63313434f445587ae162c22a44838eda39b2180c9b9060226dc24186bd1355))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d54375834f1d4a171c2e5881c869f1c8c03882510eba07d412c877f1c260174285421585aa571a038c0711c0e39441ac89ca81431cc475884c71c321e42038c21700e202847288ddd0596272c01a819f069e3ae4a008e9d1c5236e473492a3084203cc10a80890e3e4bd4453434f84a250041449259249e38a473492a3056a10d475e42cb85be2e6a050ce511d7202844e541cf9b56229a050ce3b052e0944a00869d1bba02846dc828924b2493c95182b51d7a1a543c240a1833e00d40458e9d01e6108412894010e3e073c1418e1304260b2c05041cf9d3a496473492a30c3a073a0bdc089042a01440bd4217842e0d3c4e542179ca2085c128c02f1c9d085e4e5810d065a1c944e58eb91d0203c410b875903ea09441448c6524b24bfc4218e291cd217ec6ee84810112106c01e8e5f1c2639ec173826700ae17ba128ceb91b721d3c12c82831c26377406987bd1cd22e6c16c8e291d7a0b9c34a82508f7b034c028957a8e9f3ae474092591cd23af411ad389271d05ee0bd8ab682232ea45d7402f8e9e1d640fa8eb913960d543de8e13022239cc728802f05b237744218ebd03ae12046dc402f83e21d545cd8e6925c220dc3d0802f046a567c927402f805e36e23dec74f1d72272c1aa8e510f7a1d541c487470dda07c411d838528021d640fa82fb16e6122434f83048f7b0b646ee8e29047a3af23a7d4010e9d1aae37086aa8e9f381c1ab8de88e6350043a740719c6e390a017c281005e01c46fd87308f6b04340b6479b9072215c3cd46c98d92165c2c48af88f271e4c01e80331b251e4e6f1802f1b490afe15f8da88e9f16143a7874703c607ac0e0872b0f251ea60af828e8f3b392c6b147998d2a398a3c9c5c70b920a646ba858b0b122ca23c8c5c90b961c9470a8e9c8f1f153c6ae478d898a3a623c5c563074d1e167348ebd132a3a223bfc2671d711d862e385cb05362e82002c0051ba51af6101854f0d7a19c239ecbfb0b122fca39dc5930b0e301a398c0511ce51c966f487239c860d447034721861e2b8a38fc05100a639ca38ec61f1c0d1c4e72e8e371c611c3e42788108e0f1d4c35a44bd9c9212f223ac3d5246110960c58425087211d215cca2724e1032606280c90b51051615c81450a811b9e0e48c148d932bec2c88cb68d871c2ca6841ab840a4c1c09381aa8ceb164433a46bb89b21502359c5a703161a42033c06724011ab610385b90d3718240e04663812e198c1574691840e0702347c205253e06fa340c0c9005119e6100956686df1bfc1b7467582fe4b1ca7894f286bb0b1c069803106ba290a15cc53f24e21b2c1a04251857209448f743bd877a100231ac7530e8a1bb2188c63514e5073618881cc88eb16e423184748ce30e64ab29444802f005c55f445f802e117a32cc017278d185e00b8a7e8c27005c3874193802e064a308c0170d59183e00b8ab08c13005c9b94601802e1b0a223c017088d17de00b91d88be3005c3e645ed802e1a022edc0171c45176600b93708baf005ca0d45d3802e4e922e0c017283916ce00b926c8b57005c9a445a9802e4f922d1c01724dd168600b928e8b2b005c4604573802e23122b8c017248915be00b87068ad7005c8eb4539802e476a014c017005114de00b861685932094410880f102a0b22299d4e52395140617882dd0cf113de2d58c3489a326d44d7854f1351133e2c9872089931d0c2f643cb879611da261c2190436297a25ec2251bfa09ac6f744b383d21a6a179c3eb05e5060e0fe8182895f0fdc9ad44a7879a28ea24ec0c7155d108e30a8422893700fc6ce44878e1654a2241c13d177d12061428b5088e7171c392445d895e3a5a220c01706024b4a214c38f2809109e3b19518884b167c50f44238d9a47e220cc21f15f910263b393a687db102c9f4422784f2089a1eec615004a4a1c0a389a4879711f42d38468876703043f143b1879e0e2c51e438187420e021d4c18b0b464c1a1b7c17d19f101d60a0807486db086410d893286631544a81431b88ee31e423e431787960ff2188c85d11590c0630a82190c061844305821d1e6a557ca4e42f38b222432164c3b106d90a6e95c8b98853335ac59185911abd09be65e88c683b31d4c3a286ea839f00f40798791086505de6a58cf11aa635246168cce828f4ab44ff8d8a816b011404140b38a0613dc8a540a38b1e16642ca8d8c813f3d6c89181a11f5d01be0bb82f2804f005c0f680c5019205d43da81708047008c1f283e31665008e65a83eb15ed007e5518c6914ee284a00bc0b3013e005c1908990802f264404f830f002e243c9968936802f005c04f831b1321005e0ec81cf002e184c0138429084e30541a185690b0a027c05a8023014626ac698859b13620b24a3e8873101e561c9688968802f028c03780230aca26c4051806f0046158c0ec8147014601bc04f89ab135a269c26482c9016a008c00f86010c12005c21490eb074a05ac1d18237122e09543f741d999de008a0e7c9f7028f028c03780230aca26c404f868d028e131446988eb1321051e4c884a5013e02d405194b9061e0f341f283e3079e051c0e7894f1216262c05f87ca839f2a542dd82df11ea0a7447d41478ad624d493e8924813f073c04f8023003e18240a38257127e0e944c8829301020c3446f4147828e26ca0e7c09f122e007c30482550c02) (ReplayFast.packedGroup 6 0x15bc39547b58c1a0cfa3ccc38f198d1e4e5e68bbd17820e4c65744a9895228823c8c4690aff064c2bf45b385ee0c120c7c6130af504c60c78131246607b42d9478d8c0a0aca3c2c35720711dfe38d919a8beb0b741dc82e289532f842548be889af17d432784d70ad211a23b0ca89061a340a3afc5390a8105ee16a817a8ebb0b5432a83ae835f19540d74759812a02440ac4307945a29d41838a108eab09441a0474f8cbe11a23a3ca1109522e2a398d26514e905ee045817a87770b8c16e840107761ba2364c6c916d2328c1908cba8e4b056408b81550a491c8e169871f85a23e0238ecbc1167e0c845e44713832200a2374c11b0e56103c20046e5824e1ab2362cfd306a24342358cf2b201206847c746af81d24f4c08585c08d4f2fb45f2854f17d11a962cb858916411a8e0c8818d00511a76016945c891b12349ab46878286042a322c1df267118c6208813f022d18961d0939e8bdf082c05f81168bcf2f5480f45cd9826298a2e5d2a108ed16763bd859d0bd1172608d80052895171e3bd85b10bd116be10681412bb501960328061022d168e7eb8fcd09fa3efa1bdc0e301c204fc1d192d1022e176c20d837b0bae15c604981968aab024c08b422385e25642033c623044500160028066862300141884553800a2bb2285c0051935111e0028cd4887f001463a4017800a005a1bdc00506f510d600285e6855700141554421800a1a1a193c005064d106e00286e883bb00140ee435f800a39fa1a7c005088d0cce00286ae85cf001458742c7800a4bc215fc00525250566002815884bf00147454251800a1ac2114c00527f5040e0028102842f00142d141f7800a4a420fac005118507c6002857083d700148f841e3800a1a9a0e5c00523c9046e002875e822f00140fb411182222e82050c0050d5e524a017c00500ce1142002c11b022e07ac00281cb0142171c2e585670e623ac4287802f1d7218744738e9c814329bc050400583c607c46c2800483d7046c050816b1d49045e08d80a1005e1cc42e381e303d6045c1c4816b02be19146558c952462374c1e6819f037e2bd208dceb9042e07d429781cb0856272c70692e1106e1eec0e5842b1396383401e802f1d3a38dc72180f10235085e0508e571cf508461f58b1483eb00bc59641cb9cd2072c3ac87470d4639a40fa81cb042107d673481cb1d31075ea34822882f7484c01b9468822f1d1c3aa86ec814302841c4817a814302847038db31b72045c6ee8217005e3e7427a8250822f36cc0eb8d971b7236cc01787311d62045c6e48dd9069e11c475c8dcd1ba209e4518935f1b45045e01787311d62045c731834f08e23ae473a81f51d25045e018802f24260b543ec87b90f56097c0cc80a90016045a12fc02f24261f4c44287311d62171c2e4825f0a3611bc2388eb90b7a3a0413c87191b3e4c2c32a8e7c84bf00bc90987d90f7200c43988eb10b8e172412f87190b7a13d4287949b1cb9097e01792130faa483431182bf2616387432a8e3b1cb1094640188370fb60b1c199423582fe31fa113cca71956153c65741d783e2078c3da81d683eb035411341d7814237c46d087311d6207d40f885c70b96078c0f58de103ae1b1428e8567042f1b5c018802f1d723a0413c886c83af07c40f1854902e90286050817ba8024a72050ce2b014207d43ac828305f600bc0f180e50e11028605092591b4a372475c802f0eb207d43a381e301ca1a7c3cc80d3149902866dc8ebd1d723a0411a407196c2325418f8a40805f097c050802f00e209443ac81f5051231947328e1310862caa050c0a1280207c40f1817b00da05ba0bdc21702f6085c11d81f50eb20bec050802f00e209443a385c70b961d5412f828918ca3ae437581d70d3e099c1738b5b16ba2d645ab86950a9e3a7a12fc0a11b65085e0508251005e50040f881e30c4e39940b741d7814209440179401042e1d1c2e587550b92388470b8d9b1c2a0a242938eb90dd6099c3b041cf8a36519a050c02f014213d40bd834f0c4e10f475c8ebd1b7237740eb8e7a82f7500410b85cb0b92390c70a92a2814302840bd8e7303ea1d6411d82fb0e8e1a7c128802f29b207d40f180e5060905ee128816b0eb207d4038802f05b2210c05087311d621d1c0f180e50d3e05ec28d8a9682f73ae475e802f28021e4c739807105b2191410b81cf1b4a1c4c6e48e1d084203cc0bd41cf9ce6186c7408db904ce073a050ceb904a23af46ee81d702d636e2017c251005e058c703825f087e00bc05082510e623ac42e387551bd200ec1af851b1d721c7442586d702d636e413c928486bf37a401d825f005e02841288e69254618940b5850b1b71097e01780a10b9617347038e7b25aa395c7098eb90c8a36e412f8e810e3a00ec1a78e692546073a1a7c7311d62172c2e68d550a3617ec6f341cb8e6211c4758402f9d4a0d3c050841b086a381c0f881e302de1cc475885211cd207c40f1816f09ea043403883cd042e00bc01f8625086620b4419878710c63a741af8db90a5e072c2aa880500a6154c3b688a3089218c4372450b886620dc3d085ae886b07c40f1834f02de1cc4758841b0a4213d47038e691b7238d4739441b9d4a1d1c2e385cb0eaa1bac440434f84a2057c322834f0eb21d1c20d84a50d4a171c2e680812871106e2e385cd1c5602043c6434f8e8e)) (q (ReplayFast.packedGroup 6 0x1e046374307860e0c2418f8c3e859b0b34a1f8d0c927f0b7449b82b29277341458694291a19132e2658e6a847313fc11c914a926f0b741da82e2926b34841f88b10925f1d8c60f45f7aa9217da432c86507165222496c2d919b50f261fb82b286770c0419d83c89257041408b48f991f22e4458a8b7c9253370c9b587b687d72b2c5cb83eb16f9249e86e827f1de124961b0891d29722482491d23129721614252899692432e1c5b58b751712037c5af490b92162bd248ecb7117622d945d780df16f1242e4858b2692370cf4274833e923335ac5918d0714022c8c9a78cf290ff21fc6b549179ad62c8c65593b71a99244668585511a010cee152833b078d243e58f854f164d14e629c8542921b076434f490b960e2ca406f8b0292132c9c6b894e319ed20fe6b88b27107e33da483c0930565241657a8c9507d632c20bbc1771949111e081844691fb2f5c5f6839917851b1e363942081c7038c070811691f72f5c47e88fa8a6714cc08d445f8efa117a47fc5c123d522ae0e8877d115523ae30088ea8d0f0e6c1ce8bdc80cb0194129451d8a1e147434348fd95b20f8c5e148f797c62fa42a88bec873b0e5c1ce8cae84ef2fbc1f58ad884bb09747ff8fe104d6406a12ec8f704ee0974838454b91fa152c605854d17f9152e47f854b17fd23f65fc88fd17e913c608184f0920706342ec4317862e1012480c631012a176247ac40f11e9075e01b81d689df508c277882883ef08940fb48ff8aa223f62a78bf091f72f5ca5c8be885730ae461846a58b1a300214cc2990d4a2ca42c58d6491f32e5c5c88597159523de82c826121b923d635187c891e70c040e281c700821822478c1930af923be5d18acc87b70f6c57946afaac21aba476c341276923ae376816b1c4d23a698284f0885b1874738842c9197232c68f48e7881e045a2c3c587166d00fe01f862f04c21f6a168cf75206e0b4489347239e621c8c7af42d39e5e0b4c7ad48e5812a064c234486190c24772471c0930f91215642a924691c315ac01481cb02e1237e02491dd0a4211e238fd1330e3e410a46ecb6116fa0e2c5b648db971e2e342a58b9091ab1564a1748d3874a0a523c2c7851f9523463669326919b05840b1828a917f024c15848b78c8a4ca2459c6d11fad229e58c8af3071e2c02377c7530e8a1bba107c4c1041d15163ab81ef0a8920a638a94d483a307444148ff482d305a40b181c090ff33cc66888d1195520a69a0882883c307840f980e4853717ec173411185360442435c065049d20a60e894d68fc707dc1734419808e10621ffc727116d0c4ea3981df2a2a181417341d187fe07443f192fb06251f8e0e888b307fe0ad469f460f8032183a002c005089d0ffe0e8886b07fd142e5be94b917210ffe15a81d129ba02fc180841307fe082c3f185bb2832175c28547e3a2820ee415a83fc8f3308c4119800f10510ffe15a81d129ba45041ff83b9841602fc20983b9114e045c03d94ac8d8b01248ef42a986f2046a0a2c1c9028908e628485a283a321fc61b81d1056a0aa411c8f34855321fc0e892ed25be1e0435084a50cfe1ad491d824300c2030c0f681df25f60c048a082b5080a16ac154816e83a321fc61b81d08c1f003c307453393321b3c29b41d183a221fc33f830122820ad42998043050a0a241c8865923e64b2c010801b03be07b420283ff26361a8496f84a50f0216ac0b882a98a920aa218cc7991a650aa68a083cd119a0aa418c8d071a1632fc10086b98d7e0e3c46e42a994ea472446a422f8d8a41120e8c87f186e14cc43f830122820ad41c892df0e861d043c0840507fe08141da82a9054e0ee48db85ab03a20a4c0b983ab048e1f8c11781c10a6e143c35c41d1a2820ad4202830110fe4b7c10291b70b5650943a194910f021a842528389050647cc0f6816f0a92450415a8405040a0f34a7781c10b0a169c469831903a2343468f951b1a35074668681d11a6634bc10088da83a319e464f8d2d198e1bf457081d08cf3080433c8737117d234e46994b914962af455d8a5d15660744a4a890c91b71bf49e748d5a9722a32469ca8314fa2a0453d85892a35234606f8d68919b290418c8c9491972cc46be95011b0108e6021828505ee3f6411c48c59e4246aa461c6132ad115d62ba8e388b4b38e42d2847c918338e44ea48b982064a1a45bc729023522c65758476915343f428490e88da3141c282915686230c4422846cd8da21b3429b48a78602104c15383b90ad6045a451c6130326160232fc65f023521fe15a932d24511f8e18082ef054e1f8a43dc553021521e6085844090df19cc5da486d87720ff2435d3410625219e13f87da90cb32fc1c78d0a90c7023c06648618a3611e242fd0e1227e1b8489a485d8e921d6c34f48538c021bb231fc0d328bd05760a8815d022d15be31f856e883f51dca32441d883a107c88548338c6a1ad2414c5fb04a9202e3bc880580fa1a7a401c7770e590c4e1898c9c8fff1a84a1c460f8036183a1f9c1e703be070a1f4c74b0e821bb21f3c3e707e62c321f3c3e907ce2ca218ac05f16123392189c313062a29d219dc33b0a6d1fbe08f81c283e318040f847e38ad610fa1f9c3f31a191f6e30e8df2858b05940a9811685870b1416147cd83ee095a3e4c16702aa045a3e3c609022d1f0607e80288f7b05fc37e8c208f73) (ReplayFast.packedGroup 6 0x467a47cc18b0af9163659c858d1669239e0e281870b5523468e88341027605ba2bcc1070af1231e5628acf15a20734563485d8a4e0724253434da26a43441a690448a671d2c3a987570a651a1e47383408cd340647c881a11e59184e89495d9207113ae3438c9288e716ac946439388e619a21a2c5fb0c0a181c73588d081332e445bb8b9701322b2a06ac6130b0500fe149803f0efa13aa01fc293134e26b447c803f07f6293c952403f935a0a4c1a2854911f200fc1e683f5281e231c35084a51c06249201fc30111f20a4c06a803f248217f41a28151024a08141c981c52386061c0c5860926ba01aa1c9c8f9135a0a4c06a803f248217fc2fe834502a2049408f82050366231c527885d05be26c41a0950b011e045a01fc68d21d24404832803f201d0356a0789ad11f21a3c1fd83cd072616140b98549040a29e46608293124248c406a891c91f30a4c47c877909d74b7c27548c7a85a231a47cc2930d4250b425284bf118e0d84a0783eb87d623e24d6c293268250b44638ce306c2503a06ac5dd01a9269ea1688c706c10e4e102929f03810c6618c8caf193e0e4c644499b9de2034c7a5497d9f720d2c85c497b811e057218cc31907160e6466e492783a22eda366c6cd118d241643289048aab023c2aa4905995e32141c98c94902f19ac90f806687cf269c4bd8caf072a2ef213bc3e704ed1f6e5028c5f13f11cc62f389048de74efc71c439d8e62341a06ad3410d1a284406a839c88e7483c218426992fa0a04134905281ab1bcc23980d51de6317476f44739d8a3d3401984731e711bce77c80d51ea511ce3178f530fb63d321cec81721da439482e8c5d1e9d0d164db823b044a50b4527925b08e60e74a1686f30d4212949a0830725be1de43c483451336142c1e693550e3d0e76527942d136e08ec112925b08e61dc40b98927285a1bcc35089b7068a0e7433f931f137220748f484cb264e0d82493ca4f285a26dc11d822524b6249c239c781041a11cc4d649278ee205cca1686f30d4226dc1a284eb25be19fc98f87791372220440e81270802249a4dccaab27a1249e2b78926936f1dc48f984eba6820c1e1838b5286670ccc27549b58cfe25624d9c26304f63b824d8c67f0cb11e261cd8b7d16c20e645ca439d86c21e241cd881c868b0e741a284bf12820d124d7ca1116fa0c945c949ad83ee01921c2cb09070926ae02482be868b0d141ce43b1968a2d0459f83b11685268e4d190f693532dbc5bf838b16c50e764b394dc868b0d14a1686f326821dc41ce8173284e265458493d1103a47345a347478e8e2e42297d1630a5e461a4d3cb4f16820e3c59f49a5871e2d823b8c1df257d08d63b88234873b05cca1391e887370e74685839b19291a1e1ce8687178125ee1cd838d179d0e16514844d242e18e41c242fd8d12032c17e426d84da25ec14082691e79237e46f847684db3d4c762826d1e710efe1df81968a7f47ec8ea853f0a8218eca6d49a398e641124d0c92b0685267e3a993e0926b3c9c0cf8f8c8b0f028c2c985868047008c49a8c988bcf179c68683f1161922ce8668fcf06a240fa391c8b30da11c7e5cb8b7d07aa2dda2f3c3e526f916d62db847c8b13343468385891a0915bea1f8a0919610b4e38f82d30e450b5e719856e85a70b5c2da42d185a20b4c16a82d7202916961309136894f129c2f344cf899e406a0ddc5a508ed06d60dd81b5022d260e29589830a4d26669a08aa91679265e34a8fba8dd71d5c3a486ea925704044954995a9ba47cc17f45a38e9648fa11cd2ab0472168a4c9c3b7036a10024c8cb4717da190c5f5498b8c3e4d848de4989999a0b724c3c74f08f521d617c887491cf041408088e7067d26166578b610c8632b24c1c57709e5260632d846892ff0f8c59749778eee1bb232fc2dd05c60fdca41465b8cb6197a1c3c5fd25fd0ce619c838689fb0ad427e497580fa4c0459e4973947e32ca4b8c0d91469081e1038cc092df09ccae3496d8c3e37124b5c937068509de13b8bd68a8b15142994969a2463dc40cf8fc492c73df40cf8fce8ecf0a843b345cb8c0a17f42e549138e36069450b44759a1235bc6b3847519e90c2e18589128643353c5c683211a01258602f944a92bf1d2c3a086ea8af715eca41495d9c7211ea458ce6f017611f44a188b08af7307471c457588d615ea27ec6631e69137e23b857508f90a8e27e919c831f137c0c74109843a0424a3582a30051256e621921492b34f9c2e947fda4a607da17cd44700ba50c405f82f88ecf093429b43b389720eca286c6cd0bed133e2678359069a3e8a267d0b706a23ed2046c7fd23c60232212c5990a190f6625b842486df0f641b742bd8ece133a013c1df004d04be15e812e8c230c04308434f840a0d3a189c2ef06251966a1b86588c2f17f430b45ef83a251822b9c3010ae50cae0e8832a8653074419444cb808e132a0fec1fd2495127620985ee8287050c98d413d827a12720fbc23b03ed074e01981d292af0fc467c442188261082214c1d115d10f5e1eb84288e03102c38043af85aa0eba276c10709d9254e1ec8aa492a31b4c528494f840a267a19dc3591f5506360c6833a9167140c45946d1a2a21b447df494d811e024c0ac4949945e25222e5c60d0b9525264a48b7e8f0b1e14878494994260c345aa494388ee11a42cf847c9283))) (q (q (ReplayFast.packedGroup 6 0x402c7a987d721fd1ed6746827d04e6403a3c5c3cd01324aa4993872586c2142a380c81d045d044e0898a170c6d1b9607480bf143d05ee040887c82274d0431b8081015a082c07084710982044c0f281ef028205340aa813f0e4a1bc40e489f7045d044e26084b908e218dc07080ad0416044c3788171024214643338d0f0d9e28140bd46cf84160ff420781170d930c0448146679c1e51643678c7a822711ac26084710c6e0384040807b00ee02b42b1851f0cce0ff49a080cf0676074452a898512d2044a333c30111e918de10580ad295a05d60ba851f02d902b631b807b015a01dc18086e48c6f02b40938955015a146ca3b816886db0db448a457d92be2a6420045758c3e186c82744398d2a199c449888f0f3e22140398df51e0902b6056815f0253048409483bf86020f021a6c093077d044e0898f8282f71ccc169817b069a46944f191fd0ae905ee39989692349044e82391ad02f645fa056c11302d6039c056825924b2044c288816b02ae1e2c499821b06e610e41e09477021502b6089851b0ac21444252816b0a920e24105934101ca51dcac280ad08d615f431b87330e622cec49d8d068c6f158c2b085590a920e241e6850b079a0e241cf8b3b197e2c346838d0b1a061c046824515926e1ed449f44dd83a223ea1dbd3412b05044e10589470102496408983b702a6020423882e326824f4c26dc49d16790ede0409259076e044c180851500f6082c23886ae89a3087c105840113260cd42e08630876f044c2db8405126e100217cc08128624a5417c849d0c0a22fa15cc2b913d2411a15cc27304ce3faa089c11306020204509852502a60e9c375819109a20ae20c8c08100f6082c26e92710b8217648f58191012621e44a842b98a4a0c04457808124b22894253820f26821b2431b422f845e26148d44113944e020450992590a4a01ec0a983a70dd6134426d84dd076e0ae4618849d04361764089819107f90ede105821f06860edc47f44d184161f9c04092590a4a4d04512863709a2261411391a889a328940409341045e3a342688a01115e27fa31bd259268222cc4e48226849f4a5431b824f05f1289e0a98401080a020492c8a09142f02041059341142e03a2512c21f115e3852509c525074628940e4808124b2129c50948af8416138445785d8944b257c54c8405080207649908a1f8102320a34dc3010d35278e56d89e2942f02fc43e49038322240a509d34105c6074438e4a09881e17d40714a0585c627da501d3172655280640e8d670c8635a2459c8b3130a468a4ffc79d0a9e38ba4fbc1d10d4d27b60f392ec8a73008426e8538828b49c40a249eb84864efa4e6c34d23a213323aac9cd0ea92486a5c8bc68e1f31146758cc71a4a3454ac3870f26c924764908361246224724f4c25b2119279e78680d31eed0636010818d056527964ec8717195d25364a685a890c70bbc43145a5a0de169480c44d589aa504a27cc4f9235d0d4e87e913b06a64122384c3350e110aee13382ba92cb14cc4b24901a7e60cea391c5490e450f6618083d88627079c189445f8c16117a30bc3010c2d1f0610f87c082630c0409848eb8eee23aa1bdc37b153d238e10589008f7b16443de4867811e238a2c6c03310cd161e57f85870b19278e6068c010b222b721a3c33b23a20d1a3d9c7b307de09ac84249e18c1207124b4cbcb15ae165c5e3409f813e25a24efd1c121d10f6e03e85b2820b0d0419f810524f50f461e88c8b07b62f024eec39f14f1276e73591d1027e10fa1abd3e704961d4c2fb433b86760d5c80f83551f310cee870833b201d14ce3a1853289ab00e426a49d9a31e43c4370919893af0804a95435786ae0d4c7dc493d927a3c5a4e9ccaf12fb25f487049d192560cf2266d135099a41124e4cd231fad270e1928ae4816b017405a44fb89f644b2384d1b90051027e4e4809e80d71c248e1806a85e3091417845d3848a174a24fcb09093e270a4e7c5d304ad1d7e07f875e8dd7104437583a68bc317843c1424fa88e093c17781030ba52736207833c93970a7c473411b8802103c08d49399a9e190c6a848ef882652aa002ce6f00090ef649c88ee8237045c1de811a90f34b7443c40cb94e2031c065844e8ae715cc99188e6937b09141a74879937a2c242fd94e08dcf1b9c19f44e389c621e24e4c1a3034a3c7a4e3c93306e647fa4d7cb97190e2e424a7c1a1034a3ed2271c57309c6239e22082f485e30bc42e947db84ce09fc77447098602239c4a7454d98fa2ab42a68a96861f34346b7830f18b50c0e38483030fb514b650189ae83a7001c0e944498a5a11224e2cc8d192a0f4c57a49c3a72e47eca3a49c1851e0e7ca3a493b927632523e6c28f073e1f324dfccb1192a51ec65549bda5ba2c242b98a6d05e921e617a81e703da21e219ccd3b0671027617b857305ea1d4c3a6844101fa02724ddc441108512ce64884008783170499443398ae60bd40f6833908810dd61ba8377078212cc08b45178a2e498a4dcca41192a0c9465649b794222e4c2568b90935b16e49e04681818a1a023fec3cf160d06e666c8cdf0d8236220d9c1b90366045a1e0c1170782268232ec7fd04a513e632e915a816702cc27c493d927a3c0a151ca9d1a420f3c67d40b381660a8c8a848ef91de2e724d3c80f2819249661d91fb074d13e68d2915709f2) (ReplayFast.packedGroup 6 0x3a40f680bb017a02fc2d492bd091203842ec80ad01de0cd459e82df05c60e1c15940ad81d207b40508301017a02ec2d4820b02e2158c95e80c10ab2158407081f3015a098a074c0970602028410580e909064ca403d80f101ea104431888e101260b7a07ac0f12652020405080e90906025c180820b023628ac0a08171024216a408483010b5203d4378836102520b3487041298626145c399411ba652020405080e909060c04056820b268204a497f85ff0322046c43e419182e204ec62a412981e2025c17140f1a65203a418080f1082204a40c891fa8253025c18080f101d2028410593290c62240c241807b08222384049808104620b0c9a086f1041e04a435389a281e34ca4040924f01e1046e0408413129a21d2078c0a1012e4ca404080e9015a082c9a081d101e2053409084dd022e1d243ad840f097a1d541d840f190ba1c72074c11b2682158c994808100f6025c180807711ea05540b080a104160b8c97f85ff01d210444d083830e861d2c39682cd12fa261489f40e9a652020404b820b01d2129405093410ac601ec180807711ea15842a4836114aa03c2094c12903a213aa094c98507a2437208dd3410ac64ca4040807b012e0c0403b88f502c2028411881d1132213ac7d490dd20160d641e84097849e025a077c37f070618ec97340978252025c050822701de01dc10581ed017605c4aaf85a881df082c07787570e921d6c3a881ef269a046a077c20b01d2025caaf8227025201ec03b80ef014202b40ac88e1188212cc236852a844f04a403d80ef0416089c31880972abe1704077812902aa1044071807b015a16d423e84d10a39089e09485630ab202b411381f3017603840608263a68216d423b89430f06181430686d50cb5089e04b955f041603a409480ef0f921d440b080ad044e11b4131852908ce13842ec4227825203bc3e4875b0e921d5c0aa80ad0416089a131c7510e921cac14c8eac812f04a407780ad012e104409f80e30735025e26d8097025201ec03b80ef0142082c0749561017605c42d487c1043a0c5a04bc129010201ec07780ad04164d0413180e3167a0c04210856b0772025c4ea840289b704a404080ef2682055426d439b8b6a1012131c40f07f904a609480a1116d093e2b0820e81df03bca3b808127a64bfc2fe8219120601ec03b80ad097223944ea8400823b4404131909081e34404485824f10fd03be9e984b928ee07a40f381e5015a0c0448185db07fa100446082dc814303bc0a980a1015a05ac078808104164bfc2fe86eb022e038c73780bb1285028607780f10432057c056816b0a4e041c2ec80930142020416f924e814303bc0b5820f01de028420080ad02d6057c62040a1814203bc078808125fe17f4a6c815f015a05ac29381530416103c1fb811701c622c2050c0ef01e2020497f85ff015a05ac0af8527043201ec03b81e703d2064c08384f30322020405083a681e303c417180ef02d6057c07882dd023a02b4293820b01d2030426f411d81de057c056816b0a4e03c416e852b023a054c10580e101c61d5c3a4875b290a089e4ea811a823b0b742fa8577020e15c2050c15f015a05ac293852b0102054c10586eb022e15dc05087290d921002078c0ef02d6083c07840a18a4e1bac0ec8557014103c61cd850f01de05ac0af8153074610441808081015a13d49a0852711ae064451284a7130a089c7e891311efe433c82080f10239143e077808102a64d0426d84dd8602020422ac90305f226621cdc0ad01de10140a985b501c21b3a1b6c36d07810d3610c83c081df04a407743138e861d2c396430f851e086c1e040ef841603bc4a3400583c200120bad58510f90016a3b800481df082cac2934101de158c2b085490712039c2528a550e6205d2127c985135e24243218c7681df03bc105856101ce1294ac29341079a158c2a4838902eb514459d830f1a16341caaa8b0c81df082cac28c83015a05d410580ef13aa115c2db83f72b0a0f3410c8389073e08ac1e0820b0ac2039406080e7094a158c2ac8549015a4d0429484e128a22cec3878d0319c2342c58684551a0905d62028175043f082c1db4175815a082c1cf80e528ee02fc2db8175062e198c4ea4175839214a2077c20b128e082c0779585015a055c02680e528ee557c16e83c105c603040ba810b126e1004a4189d482eb143c270895c822715241c480e7094a1372077c20b076e0e7c2b085490712082c07380e5051e12941898f3511f502b605680ef022616e40d54113841602b4077811300f601dc093851b0d35044e093817502e6146c90841098686042464840ef8c6e020421b92ff022603bc290863700ee0b8c16e955f129a1d5c3a4875b0ea21ba2084c07700f61f0410f88e3012a4f54207815881df03bc056820b02e204fc0a093410c6e0204378820f022601ec03b956108e20b742928109049e297c38040ef89ea02b431b81130a3615842b1851f0a2203bc21b807b04160d3407480bf07351abe87c8fa903423d4a1cdc861126e375a1a6c4f5015a18dc089851b0ac2158c28f851101de01ec105955f0d5d03be0aa84a501c211ac50482e300f601dcaaf88f1079a0b742a48081041603bc1a689d1097a1c921a6c4110c6224ac1a640ef80f601dcaaf82dd052e152404093410f1612f4433802901de1ed44c2839b1f52)) (q (ReplayFast.packedGroup 6 0x1342028073000a55c40409477017e1ca423d84fd0cc60c5c10781c90165013626083a50102082c9a0932b2b0a02ec05e80a705ba198402687830f99013616e8661074a05d402687cc814f0014040932b262e02f405d94772abe082cac284c109720e94ab88389012e08b411582d9069a106407f80a7080224b40848104814f130425c84a5000a025c9a080a70012044a053c10d079a001404b93410e821ca42bf80b3014d044e3618113130e1caa089c3cd094a11b4393866506221514a28888104c503561808c1d0f1a035205fc073080a0ff438680052ae202041059477295a12743f1828e80e70014ab88081041651dc07294ad093a4c5c20c936304620c5a032c29b051d013639487828047454c34a9154800b0014105924d00e5001605f804d2892082c05f800501c2025c0aa811300ca0c042ed807b00ee008c47a8565009a05e40b6841b0c6a25620b6c3010972025c43a82a11c720632032c16d009a130c00280e100f601dc05f8023041623d40c1820b017e157400280e1012e05542ed81dd004605b40b0804d02264d04a1880650f660c2a0b6c301000a02fc070804d02da064431a8842832305b400280e102aa176c03d807711ea12e405f8565009a044c04b82a11c7205e40c6c47b0b7a063416c83e91005063631488ea82f3519c23883e915322c6a0b6c20b017e157400280e1012e05542ed81dd00f601dc01188f5022e05e40b08565022605b40c1d2d1153e4c4c30389a082db12942a48b8d03222514032816d0b0a231c2ea887116c21efc928818307c62dd20b6c2391719019625c946708e207ca002c0bf009a008c0898097041652b4ac2947701ca07840b680bb000a4b4454f8df7031a0192002c04d041652b40b68097000a0054012812c800b082c089802303c207340678097009a02fc25c958528ee52b42ae800502da039405d80bd03ea1594252825708da08d413a804708324904136940f0a260fa430c85fd136625e42c1950b007216f416c87190e0609a211ac4a50469095e11a8275008e490428983e908f617f43c842358a922d845658b6d17222d345be41f58aca157415a946708e211aca2691e907d22a642ff94ff077a45bc8d78f17160a41220e6d58528ee21aa05fc1130046013425c80970982159c6418141012e082c2099585017e0c042ed8315039a21d414f85d90206151c3a1874b0ea607d461e41f3a682282421e82dd0bfa1a2c48380e30eae1d243a8872b077506363028047127d05d632f847a82af20041cb838d1985048e105934102e9046e227844d001e2a9a082c74f1f8101360ab804d093a01ce0118c82809b079c0b593288047044c011932b017a02ec04081ed04160e940b6804d008e1f0496880bf03ce01cc14983e904ae1814a8540738226020499581e7017a008c10583a503da55ac05d804d02da011c3e080e7045a01ca053cd4d1a9e2c7411a8d4a80e70b641f481231259013604088d300474cac06080bf017a02ec0f68081012e082c011816d014e159c14a80470f82144c902829304ae2c2431d884a804702040738081014e4cac252839f071202fc05d81f303da079c08980810a92025c9a08567004611c4aaf804d04560f0403981c90a7a139c2de8105251251440778262820b16f400483fe80e70204089932b03ce07b40f980bb017e0e7c04b8567004603049a08471009a557c11583c109d208b423684a502c60e2412c8549019e042c48d86e70b7a0fdc082870d054a0634315945104c6046c1f7889d00e61e8441b888b271e37ac8ae411b82365564680411b92fe3472026c1630226025c02683bf05c60b7428a810b09ce14f42de83ff07ee5642011d32b0182025c2b3839f02c602fc05e80bb02260204011828304ae2c242fd86050c0e18ec42582ab009a0efc16e811b08f50aae23591dd05ba004c47482b28237139c71c4023a65603049a080970ace12941cf8163071202fc05d81f303da079c0898081051e0864a33822b078211ec08d82ab0f06008c29e84e71301008e2b384a50a9208e408580231196246c0848299122e546c6a942ab8ace15249a0873325520f3442584e728a2098e59d8d071a1634045868fc91a09046e0f681e700c614ec302810b08d2508c48d4113822602049a0952d02364c52127c939171908c62fe95148237044c040924f0235086e04b820b0bb613c208dc11301c20554040807b00ee046c4cc821b288e23d417c837b044f4d044ba411b82260384a7681130102046ca238998823712e40899341010207444c880970ace05540b5822714be046c5a78b4915862d2c5a086bf1191089e07180e1012e086c58489030bb60be40e6c6b72409044e10583b702260e94a56820b02da039405f80bd01760a54149955b008e17ec3e092d104ad044e10f80e70982082c07280bf017a02eca56947703c20734089816d044e011c9b182930f8217ec90282e6844f044c14a420f812e4d043428bf6839b025c2b341cba1ae413c1a88fdc83232e945698b7117562de42c781cc8253054410e81cb02ba1c4c15541238eee18d41f488530e5611b4332411b94522a7c2b341098e2a4e74a1140f58a66151a078c3010bad025e18080f100ee025c093807b0d5903c604b947729dd03bea2881230e4203a6ad38b0c815b15640a081708143032c4e0409784164d0405080970602) (ReplayFast.packedGroup 6 0x435415a90b9044e42d47208e3d0002001c142823920ae1fcc3fc87fb0c5e1f743d5888b112a08fc12082e905d60d941b390d70c361a542f780030c8e194c0cd819c800f08bc777925925fe42ec30c8039000e20bc2184007910a1f7c92c90bb21aa010c11390b50106017402f9057217a36544d2927280030ad485c8007000202943d287f50473435411390b5082a0cac11ac69521ad06760ce86df24d108be01682b521ae08d485c90d5044e42d420a827b01a600b434a89130656434c3fc87ab1b8611bc8604227844e3bbc86b90d5045e42ec92c8dad04b2415c31780511bd622243cf8e771e9108be86b90d5044e3bbc019c033045d08d686a822f217508c63108392845f1a5430d81d10b1a17cc1c9422785120594002804321ae38fc42d82c720ae079c86a82670d2a2e4c8f98306844b21a41d787d30be6521a10fc0890fd21e9c9068dbf01520f7c6d44095812a1f2210dc7db1131083e3bc94dc841748ac6d8891a840f00f401c8f2483eb3e9c85883512009055e0ab89a883e718142fe87b883df0ccc43d41e98d0205720f2c3e90e5505e601b946d02f1078e27a9287016507869df84c483bb0dd434340bd838e02f456c41cd8392508c9ee4191859a246458a8c24831b22042d49316830726841a18021020505ee0e895c6810700140414179806e46f20bac031244505b6092811f043a00a4304897a82530544092811f040a08740b68019011e0d3c094416d85620abc220843e8247032c39a41138b76071a084cbeb144212b45f441058026006c041410380b20332078c76118a103be2058407197d03a659289fb064a2c32072c44b12c9035606a8c0881c74efc34482a881c316ec39940d5a9722f6a067c74318d903062fe9362817f16b439940bd817a2b7c4b140bd9f663d7c0d0912e814f1a5419440978a4a11c4293409399422c5465c40818e564aa416b407b925a1012026c6c30e9e1caa002c081009a1044002809302be0584a29807a810302040494005809a07a40029465012e01340f7820b02e205bc04086ea812f01340498081044a08ec4cc8005001a01340f486910b0a024c0b580810a920fec1e68225081e1d2420887570dda3ad4133891c8127078402640778b5605c2039c1b103c50136026820b0dca013403b8005012e082c070807302b20c9c0d888f280e70134105800501c201cc04080972682024c18085d70f9218c48f580a68127013410580e100e602049a080bd02e204fc049887c817b001402680e101e21f22039c04d142e01340a9800501e2038a026c0e7009a0014039811f024a0db2026c00500e6047c092804c80e7001403980bd074a048a05ec20b128e001404b820b017a4a7c1d585dd0d2102f6002841f017a02fc10f40bd817e00149a08207284a0fec1d385e1000a025c105941928ee02f406086910bba1acc2b3865d18621b4c9158db1005e494c2e440bf800a107c06783cd07121294002809728ee1a442ee81d1017d033e1e6820b13ba0e242a484a5000a081c1fd94770d2216142ee934110fe11d4491947d1a16109c68640bb876a2742039c645283101361a6830e800b082c002924d268205ec02640658c461e5c434404d81ce0016002804d00ca02040399453082201ee1b08e4c80e7019404080050dd60132032c1e1009b0194070807b009a001404b820b00e6050406a407380ca2b0403280e1010200141058073017605048f59271019d02ee03280e100f601340028097041602ec09f80d5857e05c205dc04d00ca01cc0028081012e4d04053c6f103a22644a9d83e721e901ce03280e1000a01cc0a093d11a1e1b2c180821a8127020403d848304160c04049407380e60194070808100f60134002809704164d0415f8171027604fc05391dd098217ec2ff94db06821bc452f8809045d029e026806501c2082c04b807b057e00141058171027e020403d8483012e4d041ee887d0127024c470407380ca0384002821900e605049e88d0f0d96086a049c29f10e901ce03280e104160014026848300f60864470809728ce02049a082bf25fe17fc45c814700e60b7c14f830a80e70194040800501c2082c04b807b057e519c0a3804d02e204fc0f2934105b210841854065809a00144b3404d812e01cca33804d000a082c9a0806501c2057c0a9843d022e12e426084710bfe180c90c821b1206024c0e889a1014e129c5e14093800a01940398097097210f490c860302a603842ff821b0416045c48184710982057ca33804d26820b8c16e80930bb224ac053cd0f0afa22041174073814e054c0718073009a493c05d40cf8602115205fcbe917ae23dca5c40bb82a6057c002820b268202ec180890309ca266417c8373029607444c884cf178502ee4368226814f082c039804d076d01ce032955f01c2082c0a98117014e0b7404985d90206013403940a780ca557c0708153009a4bfc2ff821b00e700140af81472682025c1904065809a048a031c9c501d20f8c3fe404d809a025ca33820b01025614002957128ee280c032944c809b082c0409585098212e4252804d074a0e2404b806303a223dc47d4063800a020410580e5262e02eca3b83012b0a0e94ab88259012e4d0406782b505be0b8c116822b083217042bd80ff08f603542de871925120acc327860500c6343c44080ef226644c43f68438809b)))) (q (q (q (ReplayFast.packedGroup 6 0x1dd468541d39a0e12b468441af85c60f2416e411989ee10f2005c035086220dc3dd84d500160462019cfdb03a200cc7df81af1d9a02144b78f98835f3f6c7ee8033047105ee069861d03a500ce7928fdd1fb600cc76680851f3209cc7ed817b1f961a4c0198ecd010a3e6430f8869075e1f4c2f9949882f708d40198ecd010a3e647ee817b10d21f4441c82d51fb6187c119417b800a05ea036c08b10d201b40d7417b80663b340428f991fb6096413080b51f3d01b632a82d502f2164403240339e4a3f6c7ee86950c36034c01681d100da00cc4948fc308d6039c54740338d1a05ec7668fdd03a23c9401680d31fb61a8430d80331f7e11ac4948fc283a7074c91e408780a6021a11cc0331f7d08d62358fc282f708e47ed80851f32187c0e8817b1e4a3efc26987d110721a8411a8fdc82f708e4042817b1f3108e67ed808504e63e62042c0850472493a11ec60f010508e6042823905123eac03e81d129822fac419869f124e4ec43c9423983a23f6c9a094bf17d5051e0028239060d02167ee80851f7e3c940a382d91f7208f41034239800a010c42d8105047108f67ed86950c36074412c8289050a3eac7cf84152866222c44387fb241a0cac3db80d91f8611ac7e542078c4e4bfa0a3cf251fb61a5430d81d11f421bd444687e523de2adc17284811f3d02161038fdb1fba1a540428fcb0c3a074421883931062195c32a920d1f423f0c33582d91f721c6c2368fd6810b3f747ed8699094a187421581d11e4a081c06c9413072621549c9882d105e17cc32b865508fe002c0428857110a19247d08fc309be09f47e68fab09ae05ac0a34239936214b211ac46b1f8608ce32a808b02f2019423084710b223f5a117c3490001089e3c08530844b1b2c461421797821e4c49041e98e9a487490541dd93be43f20aecb17138627e20a5c00515722ab42a78c7c82771d6c3a4869f000a23ba091c73b0d4a3032081c1230de2048c00283a5020653743be890c8207040c09d815302ba10fa09dc103042e0e9400294dd0246257c09d81dd02060e94102814b0312103c3be825f126504ee0918103042e308c09d9317074a08140a581890f3208cc2ff856d12be07641fc88ed05f64e020eec1230206085c98b83a5040a103c00281d903d207743be94dc83d307440f44217840a33020f4c3a5024606244af83c707ea2d1a081c005023e049408183a5029e10fc22082ff0246040c0c483f503d2257c1e341e987460e940af820511a217fc92082e2837f0c0410b85f08207048c378408f800a1dc404781028253032c9fa4123825200141028cc1024601f4523922882bb0fd4a2041298246158c2ae8189081e0814180816102a2058c08f812502ba110434081bf03d2169c1128e3902da15540948061054a2a7c1e588df28ce17fc1a3827505222d82112c55d0ac6048c0928189081e057408f844106021a040df816307d24fe2094ce39025217f446f41e98aba158c09181250312103c0ae811f08820c0434081bf040a49e20dfc3f5037a11e4048866309de11a423e81698bfa5132091c189081e0c0411281e9044a12dc0028205031206fc09183f50609048e112856502d2157409142258aca0014262822502c620ca112c2051982159400288ab098905a60c4840f040a0014180846b08da05a40e08161023e04940ae84410d02024406684c500c200fa0f4c11f024a07a20efc9351fc1077612881dc833b0cec657419ba6f2227a054d2130fb21eac3e88839006e19540458461261602a42b48e9082e3077c0f6817082672a44544854f151902964a08880810f074413892268003021c0008ffd006e3d22043c08720ae435431780011ffa098405290c703a225b455a40a7800a2962052d0d5010e415c0008ffd04b6029485d846b21ae3d2486086950eb90296043905700023ff412d817a810f435411a90d7014a021c860865500023ff486a8273075e3d22043c08708d6431c06c8f48814b00047fe90d504e6187c0e892fd2175021e0008ffd21aa09cc30f81d103363bbc86b8695010e42ec24d87d3110a37d485e819d016d021e86a90d703363bbc02e823b00023ff47208e3d008a020c14390b51e921a54139861f03a200dc2698133044a0ebc3ec87d50dbe1b6c32886530f561fdc39f80a5014e1fc404382ec833b066c777828721aa435c34a805d00023ff4139863d08a64814a3a82e506521fd43e984d31e91066e0008ffd21aa074444887d3110a1f5490690d71bd617cc2f7400780ba020a001c61f04f2014c0ba40018002000c15a82d921ae3d2484a8657000e3bbc01680d329161eb444a85ef21a9001e000800321ae0b6484a86571e92089c85a90d5047a17bc82b888d09021f9461440039e922e6c85d8227216a43540018eef050218fa001d0d5173642ec01c924f050a096486b90570d2a3162000c0012172089c85a800303a201f420a8bc106aa3e94a1390d521ae1a545ed942d0d6a4e6c5e64003800242e411390b503a210545e083551f4a4d8c86a90d70bfa1a545ed8a4f10160f1452d40019e9200041178eef00060a1482b825901b2431c86a862f056a001c85d846b21ae430430d86952685001e01c823518b1000e86a925925fe435c85d86190072000c218882f110a02dc34a8df52179000e86a822704fa42d2000d0d5044e42d413e822f1dde) (ReplayFast.packedGroup 6 0x1ac432a869500ca094468e43358b621dec395873306661c3400683fd0d86189c32f8e3902921902199c5b10e661dec395870d001a0ff431382dc829316c43bd92a90d8610dc065855b182e12d40a4431586420c542f194bc80ab33f4ac48333066e06a41a18335064a015450a4343864a283219bcb7b03520cd402a8bac866b0d0c14b880d263a0cd41a18297263a2054410880d068a0cdc50c43458ee60c940fd89ee8687496416e43378732282a19ac8151042206c40f87c317662e7c56a876f0b1e22b40fd841725922e9c1c4810d0b5d0cce1fb829d24b20b6a14dc8470cd504ee09d829a858b04ec16241bf827606fa198c13b0eb1025609d8094865704ec2aa41ef827607ba0c1c13b0305038e09d80e282db04ec0b64073827601ca193c13b135502ee09d80ba864704ec4a641b3827606ca190c13b06650c5e09d89a0836b04ec0da43158276111a189c13b07fd0c4609d886a83e304ec0f8402f827600ba187c13b0aa50c2e09d8434861304ec1af42bf82760afa0acc13b02b107ae09d81ea822f04ec08b43078f0212fc2cd85ea8147161c6bf80a31af6165c6bb42ff8a1200ca17cc13b0aaa0aca176c4630e690ae60088021042108a6008822884fb0fd40cd4269850608b411582e884cf090c9cf829f0bed08c609d82050f8d08a601089ca8437083413442118ba619620efc13f002d067e2cb8210814f0114053411da9060b7a042c0850016456c10d811d04120214654400b843604740b5815f010a002c8d485070065002e10d811d02be00cc10d811d0856002c30c8e6511ad002e12c821b028e00f421788370f5a07440028a3500160ae40cf951112e231843508697151d067e0e8846d185e318432683231b850476042811c831f08a4341408584ce3cfc042826704e609f412c821b016e0bb40c781df05f205ac92c8f3b0462067c019423183a2419c8398e0920d2382c019869504610be682c819f1f350bb612c821b02be051c52f42eb840a18420c7c259043602140a381d105c62b64a20818e810b099c13980851fe108c601a862d0c3628e42838231085a20c400586510ca61b7436c920d0f9e4eb4335408584ce09f412c821b03a20214831869505d6414416c924e85d7195c336905b007208c2042c21b04b2099c632925920aa41e4732861902d6057c13382eb010a141c84542eb8072099c0e88433105a20dc3f287ad29160c248f790928017068400542bb8fca1f7415d4265807e01ba028c05104c90ba614e857285cf4c94163c4a509ee353c25284f714ca0b1a16bc5910dfa208c44b9274858f129427b8005150d0ac6002943883370a741e181e703350abe03c807f0051068e0d18ad8834b1bcca4141a383463edc79181a51fa90aae4f6807a81b7036c4f341a38556068c0cf8f8485573d940d0913883230a640c842a988fa11ec25b8e3881bb037429b426584ca4dea152cd01171a0c7c543429b800a296427682c68523007c4d8894884ff1b443918509234909ee89a8505227505ee0e8827f02f509d6026847a84e30e2c197835a84c707446158b4684bf1e1c2244007808a001a112c00510b508764068b9a80db188c03641fd802614e2095c6070255037630a80dc831f26644ca40558ef60152030c06110c50606101800513ad01ae102806a82631384098412b8bfe063a078c60b068903763038224815f08743b340ad9e56571c7a640558e16572a013c00504c6097ca558307189a0374a55830704be313493380270a9229d44268d07040230fc1198055015e03c458680ad197e4e1c35c40f1931e26342cb81fd07e2306c0c088730e6e1ce437d86f9114a1b8c2f7861b0d42223425284b70bf233fc31695c4804f09c4a558027264a341a013d4ab060e313401380f101b9009ea558307189a009c06ed3691a19009e183839f0b9e009c9338c3f00aa52ac38c80ad161a24eca71935719c221cc0ca871510b21a8425b8cff070a1234938845729fa160460a859f098e10946804027a4ce52ac1838c4d14ea015418084a501ba03644208d0d04da03c43b1839d015a0e7c2f38b0d0f7a34140958c1908c6009c24c40f184c609c49338055197e037c670886514ea09b46838201298e340438c94ab270e325c07888bd12760624a774271860e52ac383952e84db4c94a554263a956098c02a83072956080c12f8c4d24ce0e64138827515260f9429186bd1c3e2094413882301e22a2c4528877112e0cc454384d904da2c54a8b84a50a923124931426d8b2e27ec91f874104d909d69b494aa84e352ac186827126d2316a138c30d07320f9429186bd0cf2387c41380f1189e314c43b84d9295609c42a4942d24c509c6aaa8a1b15ce1294095923e84bf0c1ca5583a5106509261c58a5280ab015452040ad8e3202b41e6826d049215ba056c927015a1bfc67083f5049209b2056c30724ce341c0568a75040230fc3b1871929564f3cab385850b1234041ec8cff04da19dca08874108ae4c3a056d4fd015a2442124c94b066a0cdc49383070602092412f870884db52ac2988306815b08141cf8127015909a62b085a084c74c94ad84249860e09243a18df884bf08ac4b5425b860208144f042578092146497242519f0e00cc27f8f7a848341247cc84ff207908e62a185410c72114211ac7731056359a119c2330eda1dbc68342339ad2)) (q (ReplayFast.packedGroup 6 0x28c01080cc85ff11c435082e30609031603b9467011e0e8c02291dd0bfe03141a084a705fe11c4184cc670d4207441718bc885ff023c02291dd074601dca3385ff018a0d04253816b02163292062c3a50209023ea33807727fe0b8ca33833b178501de022946700ee057c0b0885f0de204b407e88a080ef01148ee85ff28ce01dc0418059018901de002804523ba17fca33830102be058403c800d029a031442f86f100ee005c12d8caf011e11c438b82e1058612a2062c15f02c2276c42f86f1114101de03b80c483eb017c0fa42ed8086011c0b940c9819205c2175d0db0dc2449216dc3310b510b56002922885a70e7c29642cf952235b41928d0a856f010409642b585da1312153c4c528721e12043ca69010d0a8e102812711a90a2e12186170d9a08b4a6742858aba1b1a13dc2e3042d05d624b817484f32a445498a8d14ea12144fd4107820e5482131c67d14c509860b187168247048c39e8bf484430884a848f77006e19ec8cc8e8f0fa622148cd86950c4647b41d7425180860b8a062c0c505d505e631182d502f1090601a946e800f001c042423981b22a3a10ec1d117d5085e0028262842b1dec99b420f81fa373a0fbc391004d07d602c84a283e7185c28640bd85c602f20f2cccf194a33c419780008347074417181c70345070e3cd87a328dd07064e189f083730a7416d40bd85a602f20dbc37706fa0a2a0c2c1f704a50566093888081f3053c1a7402d805a1ec2070c02d0f9d03560b18161052902ee147815302be0fcc07c828e80e720340028073036e0c12039c073037216ec06a80e1017619fc089811f024a26c44dd824524ee056412d40e1840a16ec03981b907f6007494b8211030a1fba05dc0e10b7601cc0dc8005060200343998e3301760f340e092dd05ee210c12281ed01860d3c2398017050a15242629439056e1e1410b41c1837201cc2dd80d50e6649dc08981598362047c092844102b211ec5cd829481ab08142dd830103124dbc1fc82a701aa070c8db85aa822708140e0921103ce03e494f40e18b7606e4954949081ab1c3439740bb8eee0792039c5bb03e6044c1fc83fb017601cc71982050382079c421927708f102ee0f981b702260fe41fd80e100e606e4002800d0b7638cc10284a5079a0e2412c81990382079ca598843048649dc05d816f063a3a342ba80d483e700140db811307f60c120b7d211040a05bc0e081e701f1044e039811281c303840dbc7792ac61a7a070c0e107f216ec719880d043a06e4141800508f649dc2d940d583a2152406a86951f1646140bc904e80e703840db85bb1c662034002811f024a01cc2209369060907c6092823083df06dc03941b9901a0014a6e820f100906be7b986951ee906a60e88ad882eb08e4227414983a21a72056c0470529025641c888d0bdd014e30e843280a31564687402d9d7600b422e80531d0e12442e285bf00a236dc4b08eb71a821a544268d4280a3117401680531d0e11ac7338ddb01a601446138e1080a7195422d8839111a17bc75b402d9cf2014c3c38883005a38443198eb70c360214904402d812a381401682251b6d014e2218eb6805b376c2e285c300a611143c3882d107a211422e802d1b823a1c92380ac812b376c0a48e67012a085413c8eb68293376c04a845d08d60d7474340ad88d6399a04ac0051b6e3adc6ed845d012a399c238846b1d5e3a1c036825904c202d470840959bb6188c22e80951d5e11b42588e86812b376c42887d9106a498417f850317a102460488094810f02b40a480d3010e400480195952019021eae390e721c6188c04341499de6571c768411b806613ec89a410b84f600ca07dc2a31932323c1ea8cb481af0c04220829f01ad033600284bb0f024b7c06640c5860204940a6823080ef081418081ed00b2031403b40f9860201fc03c823081af15ac08b408184d202aa032c20d0b8d015631a81f0803f0174146400380aa13d400f92f3060200342d8877b2622083425f84b50bd2519ca2691dd087a1ccc361872b1c661ee40f9855b0022004c386811b059e0c241fe824100ca0ad404080d71d4e000c74640d789ea519c505873307fa091c0d74055803e4bcc2d8877b262208340d48535097e12d4a33944d23ba10f439986c30e5638cc00983cd0e1a0c2406b89dd00a9035e1278e8d12e502e6807803306a20002032d255006501566528ccf1aa2340469e8d4b1a9e33c435f876f10dd00c651880311b31007e99285b10ef61cac3868627087610dc2fe92f3001a0ccc00f812d01f203ec10681170bd20be417788cd0a59007e2d8877b266e4c9400f92f31371007e2d8877b0e561c341998027029238cc95486c3087610dc03281e703da0bbc2208085282a0c840f7810b065a37e497985b10ef61cac38693250e6600341fe8027079a1b0c21b801f00aa09445078b7515922e0406b80b880cb16c43bd872b0e660cd423c85e325e617fc313870d264a00341fe802702920ad471992a90d8610ec21b8619062a0c5c7468ea700ca3b648ff805302ea090479b80d3150d0196753862d0ef600342d8872b0e1a1524172873307fa0ad41e68e3325524bcc38c823d02d60964a4881a90ab606e44828065161906e619b81f522061a543db81b9112a223c3fd88850652191c0ff8dae866f0e2c8e48399064a337a032c1f52206) (ReplayFast.packedGroup 6 0xe940938125001a0c04147942d012651d4156953301410296350809f010e081405293d9038a11e4760818b034a0b7a052c005060a028e043814f023e04941028301088203e4049818e81430b7479a854b0246469204fc11f024a021c0f780978882009a04ad19b22ea40e40bc8f76810f025401380f702a215740658086812b027c04a8151010e009a04ac097040a48d404a409f812e027a04ac097024e00342b388811542025204fc293272e050408f8125060201a4584868103e1025e03c8301029a0d3c0134095920a43da049c3011379021e180813d069d00a601482450cb1003e007835680fb043413f400b8016311a012c02503f901b62a4818c80d7271c8f4405fa38e01aa02dc2c1043d011e2e789fe808300cc000834b017100fe520824914e9005618c84ad002710346648ca1071e34da008c1250022011c036805e8023011c02f82e307ee004c3bc82dd002230dcac8869e8027010401f805f008e049402d898900264efc002816300ca1312009c04700be0494024803f00b6262416e82e3002600541bc8501062611ec314824d05de0dcc14e87b9015e033c0ad85790c61016e01f8013000a0e7c0374041807e004c02f804700920044171847d037a0b741718041053a009a020c5cb08fa100415981bb0e4e1ca4071403f80b6004c0078005027e00fc95a83830e861d2c0c292df0a5900fe002805b0a5a017c02389370092010401f812500b6004c02f8047001e03c4129867f26d22622009c07d008e010414a8163029e004c106807d024a017c0238041051e009c17182dd13120a7417782150b3a335c08b401380fa017c0238093002631349b4812500db26240134013810e017c024804705ba010403e828f05c6083c002801500260044092814f02b6009c14e82a1048e0bbc2008117032e025403680a1056a04a204ad56d01b9024e04383a500f9023e2c98b14810f016c03ec07d000a14b203ec04700820124007807d007e09548ea91e908be0d84043407d83ee0e9a036c4c50375017e02f82d500fa04949b4840480bf049416a8041008e01f4024936904ee235c77f8f671c36407a02dc0410159015e631915c807708bc8784035806a07445e18bed17de4d04510800d17d20f845eb88fd0cf21af470f8be317ca2f9c2d1951c806b07445e18bef2682288456c81f907e22f5c47e889b1046225c1798be7060e4e1c5f78be9033e2f5a00fc03502be007a01ac00500be016c27b805b00be02fc02b8033003e08241c4804503a212fc04b846b08e2131c0e3827b05c6068c12c828715b20c1403680350cd20b942ba8695102600ec2148c0f0cea300a02dc057003e082402d805f008a0c0403b9129098a025c238809304f60b8c05e86b5050e249c5028aef23e501de25287fe80af05ac00f4035897e024c17186590609007e00f805f0a3e146c02b86a103a200cc28884f5227644b47b380f3006a06840e1846b223d015e02f801f00b600142b084c5287244a200fc6f100be015c00f807706020c8c1654077803e01e4103401f90be01dc02e801f04ba2e5203bc05f00ae217c2908519008a020c3998301024e01e40518323195e23c417082c306a62b6460285911821015e0b8807700ae016c1c2805f0cce217c0e489d280af001402b805b00be009c11291f305f657d42624057844a025489391252242443486d808f20d6186c316864b04d6015c44180050fba2a44685830d047d025602d805f0d4213dc158408f85d6448202dc05b08e2023c89b808f00b611c404f846b03ea12e425b847f00be0c0404a8225227a3d8c88e93bf1b820744182884905be1eb41918033129e090204ac04501060964036408f808a016c238809f08d607d412d84b508fe017c04a808f014a0c040e882e315b20684019851914aa23c44f140a580be016c2358471096e12d404f81f50972011423f8095011e10dc7b2825b0602074434a82e318122b64182858b0e6a4efc601863d1145025689c8f612236195404a8dc0813f016c23f805f06021254249841d013e17b423884b50d5204ac4ce8093044a44fc4d6829922723d84889911b20de186c31686551b82084c3ca406da27a3d8c88e913700da406a04fc43700bd024e171807c80b7016c047c225277e009a02dc05f086e1a8402d912903a20b8c002810880b7017c2b080450126118c237805f0602027c05380830b9a016c02e8745252e17b40ec8a370bca029414c954b02b2023a052d12f0b4a207204fc09308de017c180809f014701e416d409f83a20b8c04f81a30d2e1a845f54093808a218446f8479023216140e882e300ee319c350838900fa0ecc08486130125027e0e3809f0351023e4fe836880ef217c378819c80bf001405180b500be023c0b580c500ee519c05d810b019a129c26681451102029425f824f227d03364fa8b6281770114051805f011e05ac0b28153018a01dca3384710276150408d8ca5014b133430980a5058e2202051c05f011e05ac0b280c500ee01148ee85ff28ce0a1c03c80a308e2319c350830903a20b8c7b38a2301b2184a051c39f28ce042c05d80cd094e27340518145067e07440dc953a819b07441718bc480bf023c0b5816500ee01148ee85ff0bf6519c053805f28b20a1c1cf93bf05fe042c05d8c4f014632641868a448147042c39984a7227607341a08687152e))) (q (q (ReplayFast.packedGroup 6 0x477419385fb0d42011c6878881182e007c00a404797a6127a01dc5490092048401d805124c647ec034863d0ea631244e782d4807704842908c351b5a00142a48049103a1a8400a82d505e20b7201cc5490072029c0a7803b008e0e944f98a4911b5011e00280468077001401d80478d420b3a01dc521186a00641c483a507d64aa47134039807200ec0238b95289a189c14a40478a921bc201dc0390a92496c00c85190a42011c9cb91fb24c628ac01d874b2552474403d4047986a152492d80510a921bc45938d691ab614bc02385970cde35c201cc15f0a921bc48cc86a100721a546b6403d800e45248cc803d23361a8434a8b930f520a3201ec0090c4e4d8c16c9083007a3c247c4919721422adc04487eb0f56052201ed0a500be466a00fc989080900560a5854d0a422c4a003d1490cda3b4c12c80072291004e00887c08013004c004856328cd004e3508009039e519c61a86270012012c5cd8861000a024411281cf0d8a007c732821925fe0abc0b3811300b2004c95a86cd0086108c0a184650305004e00a91c900260c940d78fc7007a06844534059801208940e786270d8a007c7328033012601dc17e80590d5e020c0d08f391e82017c7aa40938c4e39948784083a1f6417c02f9096807b41fc8c9919100be427a004c0050c4e399400490f70de2519c025821909ee08940428083007a1a84a1c80930ea637e4482409381921284137890481070894004801f2316427483e805f2319002600f86271cca012c3508005044a002404182f5013a05c2004c04b0c4e399435080050de2519c27b8225010a02e400f821928720bf40648009029628ac07285ed16cd002637880090941007e5cd82d9003e1a84313804b000a024c21e86c5044a552c05d409397360b643138e650126001400f86a100960894a3380bb94aa0b341748302817300f44ec8a18816720fc6b440af8b720064089409f853a20a201dca2b02e604841a0803a81071bc44ec8c7c80771bc44ec803b195d005600a91c880ff34242558a7480830c3c020402b8ab6050403f8083005603fc04f84c924c502b600c928c814f006412b40a5874a0a12051c3f7113d02863c489eb1209027e90d82bf025a03fc0ba4097803205ba049c0190359021e16e83da8107006415b40798ac61bbc98f80c702e2030c2d440659e16034c0d7405982ba070446c40578032308a029c2212071013e34a821c80874e7c14f81f2807b12944db82630e8d00e60028f8b0072466c35095dd047100e601c904f1f1646cc26987d1107200f42f9862f0c5a424c8b88c271612461423f883a807b00e48278f8b2366134c3e9888504e6021c01b81d113161924462868d0a5a0b541438027277e13140068065131100e67c58225212646ac8d9803d0512440c021915d0c5e021401c86aa808700f414486f1118a0014548804308e23e2c06c919a8087519c8d5803d05121bc446281d117da32bc03c8043043246c40278d690ba2466c23581ab164e1e742048193090e35c2027c005266e09b48e7821a807b089484991b30c5e021402180b70106024c0af9171009e006c02c8e6504120b1401980570bfe3d1c01e8053171a20b412f8982812746cc881826b118a1bc45ca40878c46233a037c2f5133e0bda01dc03b2071018600c868e80bf195c2f782bb111901760068d06805700843af4019840a049408f802b010e0064030805d03ce11042ca80f106210176030805f00320174015811f024e049410282dd05c606c41858097037d018602f801900ba047c092800500de0c04340806105b901be0f782e28033017c02e82dd00ba017c08f8125040a006450e80d68033024c04f8087024e08140428019029e05a417c4019824e017402f801902d255da00cc02b024e00341028019065605b409f81410de201ba04fc0871995025e06b832b027e0c42049c05d0f5e017a02ec08700be00ac08f8127024a003410282370bf617f404b805d0126054409f8c3302821bc4042806f82220d8487b405d80be049401582370bfe17f492c8087023e049c02e806f0362061c08382df056619649df81e908f501be015805d010a021c2658097256a017c092811f024e003410281c505b2239c037809f0de2202487b409f823e00ac92c8125012e017c02e82d911ce00140b0826480df00141b0883300dd017602f809700e6049401582370bfe17f42fd9259010e047c0938205060230cc2ca8117046206c40c3810700ba0b7c159800f013e077449e84f90502237204fc15701f643747788f4b02f6436204bc073024a00ac11b85ff0bfa17ec92c808700be047c093820506020e240b1814f0126025c2ca81ef03d608c416f818b020e241c49280b3049605da04bc02b024a047c002812705220814092811f00be021c002802b046e17f40a7809302c617fc2659259024e078c0598c31020e07ac22083a717be01ba049c1bd03660b7c22082f8810f009c02f83f50312047c09282050882043c45a86310e221a1a02fc2170057047c0928087029e00ac04b81b28057001402f802b060a028c015c127010e017c052809f029e04940068205000a4f6476082df06560784015405f80e6027c10281c5024e021c0b1809f02be079c0c381890316024c141946700be47cc23d811d01824ba2049c09f05c6062c0c48187010e053c0af839f02c6) (ReplayFast.packedGroup 6 0x9c4dc890500860c945298047065a03f49ea8441053a043c17a80e9047655bca1d81a6808f294c48289b92452009c023804993f601cc13e8006808f03ac1679229004e07ecab78825100e004c533809f01462a2c3e28a9280270f8c0fd801304e1010e48289b9059e04349148027151e334c0ff8043008e00d4acd8009104a0cbc06f88071ade0d6c039801301d1010e54780112452009c00780fd27aa2c9422087ca806f00444dc8a8f245214b4013803701fa1104108875300864f5401a87cb07c603a2021c3a104cd00de2968027006e090c1c04037951e009c91489b9008e00d40048cd3065e00dc0be8042808f0f341e7819b19e900de29683a51372334c1c590ad006e010e00c8b24806f2a3c01a80091372334c1c5810d03fe14b40cc8401014a3564ac383ed1022034409b4013865e05f41f1838b0a5a096401382e5059e03ac35f959b1b1e209441082c9101e205409a836b025e2062007c32d064a103466980eb059e009c18089b903920f8cab78035104a002419f833d101e05f4ac386070c1a17fc00d81010052356422880f480070c0412189eb073e524495a82290c2e00dc0db800f0026000a01cc32d07a605f41929417102a2084a798039059e0e646564039995a14b4013838b1536334a01ad2290a5a0c940ff8027053a21e401c80e9006a189466980431ac2065404f845913720cb46b7838b0ed2105c412880f277a00f2021c03901d200d4914852d064a07fc013830102fe010c0cd83f7137235bc3b486fd12ae29ac1d28078808700e4074817f064a14b49148027053a00d43128cd3272a350c058887903fe0cb44dc838b00830fb401ec0751ab100e6013922907ea344201ac325195a03ac167802724520a7443c852d064a07fc1cc956f104a208c4078897006a4e7c66980391ade00ee257870d07ee247a01cc6bf073219c417985491ac2027c1968145277a356201ac199245214b4013808104d22622000c073004a48a4013808100c60e2407482e503a209641d282cf0002294c53a95b714ce1afc19781fb082e05f40148825104e208452b82c9150a203c42788150e721c140ea8139034e20643f0808d091d0006012807301d20e24914802701020e9416780ef00c607e4004817d000232fc197802919fe00d4058926b005b203c0164035804a01cc07483892452009c04083a5059e00240008d090ed6018c65f817d065e00a467f86730d7e2ed468281391a06246c01a820d0ab6167201accff00fe342426290c50d2a430a014d3bf25ba08ec14b9573034d0006012807301d248a40138081001207e41c483a5059e018c192959b19a62094410832f101e20540d3881904760a5c000400999c20c9467a4003804a26e4914802700060e9405594cf0c6a008a001c073004a26e4914802704b20b3c01a838901020a1c031822900020a5c0048003005100d6012807301d226e4019811514d614d415340238eee0102001c027245202ac03980e90e3207440018a8f1a1233d401a81f90136566c0be8821102a0eb498e832d0536072a001c07301d2074401c95c70006131402940038b62000c01181a1132e3ef201cc07301d252d47ca84c5022a1dec96b8a6a806b2a3c6848d4319ea07e4068959b02fa209c410884f102a4c0c24540299eee13143bd85b1000609d2004c4a52872000c18d4001800200940434001804a48a40398027000200249ca80a1277e4b74031822505060b6486e899b21be1a545474009804a48a401384c50ef616c4001847b009a16c471982b88003009491480270602000401a90ef151e3204004822508fa11dc1148617277e31e2000c22b045a0c0414182290c2e4efc18d842b28ce000c2db943908f200042348029039a295416c8338805308a4115822d09c604c416c9297005100de115822d0486010a01ac28b12090096013867f004a4da4013839100690096013942d2922009c1c882270466293ca16867f26d224140128d07151a334443f8cab1ad60f940ff8417053a00dc41282f7134e355a012c0270cfe4da41c88227285a293c35084a5120a0ae4012810f006e1cc40c0803b0072067c48794b88073325465f89311a1500964828027060215bc0038039004a00ec01e803119c100f60cf8b152972242c2c28549012d00ee6868d710f1e52e201cc56f120a00ec6868d711aa61544a5c4025920a13d4a8e802500720abc14b82a3032100ee482803b1aa2023c685403b8cf200ec65240258ab2009201dccf101be333a01cc87925ba4ecc10581e4806f4c7c14e81e703da21e445d4031992a32fc06f8d0a805f0aa416e40159102159c87b400794a62a445208a6701be2a4a000c0152292001c01c851f0d8a519c2fd86190bfe0984894803b007a11bc1688047007a40e47bb9175012a019c01b80a903320f7c3e887d500b6177c2cd8839214a4a6c0b08dc1231211fc0768001140e00bc018403ba292001c00a803a808f3dd481b919722e6022c0eb8161294100ee8cd80390a3e519c1688261007640d435082e3009d00ee40b8695233100e601d80390a4244a401e815f000a00e429086a10e662a4c0328d6e807b1dfc8ca403b8de227944ec80090de2039c78680db152100568a48007007a00548c7851f0073519c02940319e1a459481c80312331005600c800500721b5c2a4804913b236b40ad80a70076)) (q (ReplayFast.packedGroup 6 0x2dca1693d1002e002c177815302be003c0da82a500fa00ca00bc81d0a15000e00080270cfe009410b8301000647cc91d81ed018e0a5c14e80190d420214252871f00360e4442680170f121524285401b99fa026200cc027186e000200ac001004a2a345c8831f1a0d004653a8a8d2aa2299a001c001004e33f40088002801300040128009172d004e000802500e100460fb80008013343418f8a928007000c2a480270002009461b800902821564152878900221cc40038a11172a2e5c33c8b9080230004013867f004a085c00c80ad0066051c05a823d1152094416e82ef0369002600080250f12000c2b38001004a085c0138c370cfe00240a380b502aa08f412882dd05de007c007c1b5075200ba004c0030002009410b8027186e152453080070032018432292ed05b247a2003c9bf04f20c7ca408d0a8007009c000802506020e4400380030042006c08281730b5203fc3c4853f0029001e99280008007009c0008391004a085c003800906c243dc001881d063e04ca001d1d5000500260008025042e1a84252867f26d20e4418089b527ce004417681df02e205cc976931f016e0a5c9388099063e04cc4ad40078d42129433f936907220c045be8d0b1a1a341c0038cbf136a4f9c00881df02e22c3498f8d1719c1001e1b1839523aa43dca7e8003a85a4f42000c009059e000c0218cbf14ea26e40038d0703a6080400085490d7100060018a75000e074c6838009008624144dc8001059e32fc01390f7122253f4515800f19c20cfc018832f1a1a42cc03984c501d2018c0be8028801f000c00482cf000e341c0008043120a43dca7e8141122229d40e992290a5a009c180829d007621e409e86bb002e24ea003c009008624140008003245214b40138301001a083400390f7001e54949a3802b0b5d003e180821b239e4b5a003c0030012009c9148043120a26e453a82cf001a03a4009803b1a1a001c65f800f000215242b08a6b0b322ee2009c1f9041a00344828cbf19c2018c018832f02fa343401485c719fe156c05883ed1a05003e0fc802701b212ac67f82e7272a0f5c670400180120b3c0018043197e48a429680271372000468680df19c20a7413482dc801314b41d2800f0012001c296800314ea01740398d0d002621c444b8ce10dfe02bc535856f0579004e00c92490b0a044a004c003001e3384004823b008632fc0778a75004e03a40fc817d003a004c1978c94803b14b4914800314ea03a40fc800f19c2009c0048247000e0c0415089b900c6007411682d900aa46ec68694e30eca0dbc683855f14d5007629692290086009c004800f053e26e4111801d0046035407b401d9372003c02184011201004e43c92dd00ea33fc68180b10d8204e40168370801f001c0018027245214b49ca8cff0ce60a7443c8009048a010c65f80ef060226e40078103003a01d403c80e90d46340c535811508b21b0468687652a8a341404f84ef039237dc60a846d1f8d003e1d2852c801314b41d28003004e4efc67f807f0a5a48a4146822d04560ba44dc8ce10012341c18086170c0225dc07b8d0d0a92158c4a98a6a801314b4914828d045a009c18086170c02315a003cd09000748a42968027060226e40018007001e002414e88790c4a294c01f803b15260f94a228825104e203c3e18103074a01e403a80e914d62a249f693bd15160cb404f4009800e003c5478003137214b40138a67079e002443c862514a600fc3b98825101e561c03a8a888013001c53382970086294c01f8009001f080c0fd8a8d001a27ea004c9b9065e0f3c0038a8f001e1dcc549882100e6205440c80e8800f000c4dc852d004e07fc192803700260024003829715360f3c669838b065e003c6b7807301d200cc40c8115102a29ac41085350469003e197838b079e076ca2240079372004c004832503fe000c296802710f24b743128d4319a602c41c58007164a01cc6b7943d0079001e669832f02fa0102001d2290a5a009c003800f0486000c14e803505ea0bdc1e681e726a1000e013852d001e090c003832503fe26e4167839900120f3cacd8821102a000c6b7803900de30c414b8d59269e1af4592800d1acd00e64dc82cf0732001c0ff8325000635bc00483cf0dfe24bc2c2959b1042205491480270a5a003c121822913d60cb49158039245e39545928d61052e23e40f482f68007009c296800f000648a2007c007064a07fc4dc82cf073214b412c802705ca334c0238009079e0cbc06f959b1ade209441080730002203c40a80e9286a561c40c800f0fc20a5c43c90ae808f001c009c325137248a4013803500760f946b7400793720b3c1cc80eb2452009c003803b15260f94009827d013e03a454582d72add004e013852d2452001c0098269126d004e1678043039226e401392290732001c01d8a9307ca294c35f801301d600cc99d83f501d207ecab7811505ae19c45358a8b0a92167c2924007859e010c529801313720e64075852d004e299c00383cf065e01cc00080e9006655bc0be8115059200a453581390a6a2a242629439123642ca021c52d2452009c18082d30515004e008810d245214b401389b9120a010c02383250dee1d34529821101fa012416786bf064a03ac9148027080e55bc4128821100e0384009867314ce4e54542404781d60b3c008810d2452) (q (ReplayFast.packedGroup 3 0x15242b78011297208046858c970cf2340c2ac82a4800f00540008025042e009c001800b0d421294a168a4f25be0e441d3814707120c041f58085000e0dcc006935501661544152800f052e0644a8e8133063e53f2007c5490cfe4f9c43c92ed24e2030c036400d85b20aaa005c001004a085c1718001004a1a8425280270006005c61b800f001a15241c4839102c6002c1e6850b074e01ac0094017804e00041c8800b0006009400b92f900ad005e01380010cfe4da4007c001004e00944c4821680170004013867f004a085c9b48989004e000c0008025042e19fc16e816b047a01141c48391109a09441e686a1094a) (ReplayFast.packedGroup 1 0x50002009c33f884d0002009c33f8025042e000c005936900121a842528a4f07220e9c09f8147071200540038057021e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29808 : (runProg 6 (evenMask 217) (s29808,get4 s29808 0) p29808).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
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
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6249 := (m.poolC false [18, 29] [30] 0 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h58 h70 h76 h88 h90 h96 h100 h102 h116 h118 h122
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29808 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3560,Z7228,(R u1 Z3 1)⟩,⟨(R u15 Z767 15),Z4765,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1549 u90 90) u96 96),Z5408,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2528 113),(R Z6228 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u76 Z184 76),Z3774,(R Z7380 u116 116),(R u76 Z184 76)⟩,⟨Z990,(R Z4857 u96 96),Z990,Z990⟩,⟨Z1978,Z5508,Z1978,Z1978⟩,⟨(R u127 Z2846 127),(R Z6618 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4164,(R (R (R Z7686 u58 58) u116 116) u122 122),(R u65 Z446 65)⟩,⟨(R u24 Z1184 24),(R Z5116 u96 96),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2145,(R (R (R Z5710 u36 36) u96 96) u100 100),Z2145,Z2145⟩,⟨(R u63 Z3138 63),Z6843,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4484,(R (R Z7814 u58 58) u122 122),(R u15 Z630 15)⟩,⟨Z1389,(R Z5263 u96 96),Z1389,Z1389⟩,⟨Z2345,Z5852,Z2345,Z2345⟩,⟨(R u127 Z3298 127),(R (R Z7029 u70 70) u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3614,Z7251,(R u65 Z28 65)⟩,⟨Z864,(R (R Z4789 u36 36) u100 100),Z864,Z864⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5427 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2547 49),Z6332,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z268,Z3858,(R Z7471 u116 116),Z268⟩,⟨Z1053,Z4885,Z1053,Z1053⟩,⟨Z2028,(R (R Z5539 u90 90) u96 96),Z2028,Z2028⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R Z6685 u58 58) u122 122),(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u76 Z489 76),Z4248,Z7713,(R u76 Z489 76)⟩,⟨(R u24 Z1200 24),(R (R Z5152 u36 36) u100 100),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2180,(R Z5737 u96 96),Z2180,Z2180⟩,⟨(R Z3200 u58 58),(R Z6896 u70 70),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨Z689,(R Z4552 u96 96),(R (R (R Z7841 u58 58) u116 116) u122 122),Z689⟩,⟨Z1429,Z5296,Z1429,Z1429⟩,⟨Z2380,Z5984,Z2380,Z2380⟩,⟨Z3359,(R (R Z7081 u58 58) u122 122),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3661,(R Z7284 u116 116),(R u65 Z63 65)⟩,⟨Z941,(R (R (R Z4816 u36 36) u90 90) u100 100),Z941,Z941⟩,⟨Z1783,(R Z5457 u96 96),Z1783,Z1783⟩,⟨Z2652,(R (R Z6447 u58 58) u122 122),Z2652,Z2652⟩⟩,⟨⟨(R u79 Z335 79),Z3882,(R (R Z7611 u58 58) u122 122),(R u79 Z335 79)⟩,⟨Z1085,Z4903,Z1085,Z1085⟩,⟨(R u102 Z2071 102),(R Z5600 u96 96),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u63 Z3037 63),(R Z6714 u70 70),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4344,(R (R (R Z7732 u58 58) u118 118) u122 122),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1285 u90 90),Z5195,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2237,(R (R Z5764 u36 36) u100 100),Z2237,Z2237⟩,⟨(R u127 Z3248 127),(R Z6934 u70 70),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z719 u70 70),Z4636,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1492,(R (R Z5329 u90 90) u96 96),Z1492,Z1492⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6042 u70 70),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3454,(R (R Z7144 u58 58) u122 122),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3722,(R Z7340 u116 116),(R u65 Z126 65)⟩,⟨Z974,Z4836,Z974,Z974⟩,⟨(R Z1896 u38 38),Z5488,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2744 113),(R Z6562 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z386,Z4024,(R (R Z7642 u58 58) u122 122),Z386⟩,⟨(R (R Z1127 u70 70) u118 118),(R Z5088 u90 90),(R (R Z1127 u70 70) u118 118),(R (R Z1127 u70 70) u118 118)⟩,⟨Z2116,(R (R (R Z5653 u36 36) u96 96) u100 100),Z2116,Z2116⟩,⟨Z3091,Z6769,Z3091,Z3091⟩⟩,⟨⟨(R u76 Z606 76),(R Z4408 u90 90),(R (R Z7775 u58 58) u122 122),(R u76 Z606 76)⟩,⟨(R Z1313 u58 58),(R (R (R Z5225 u36 36) u90 90) u100 100),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨(R u76 Z2281 76),(R (R Z5780 u36 36) u100 100),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3264,(R Z6988 u70 70),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z745 79),Z4708,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1511,(R (R Z5374 u36 36) u100 100),Z1511,Z1511⟩,⟨Z2497,Z6124,Z2497,Z2497⟩,⟨Z3505,Z7177,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3570,Z7234,(R u1 Z10 1)⟩,⟨(R u79 Z788 79),Z4769,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5412,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2532 113),Z6249,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3799,(R Z7390 u118 118),(R u1 Z200 1)⟩,⟨Z1010,(R (R Z4862 u36 36) u100 100),Z1010,Z1010⟩,⟨Z1990,(R Z5517 u90 90),Z1990,Z1990⟩,⟨(R u127 Z2852 127),(R (R Z6628 u58 58) u122 122),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4184,(R (R Z7696 u58 58) u122 122),(R u65 Z452 65)⟩,⟨(R u24 Z1188 24),Z5135,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2154,(R (R (R Z5714 u36 36) u96 96) u100 100),Z2154,Z2154⟩,⟨(R u127 Z3152 127),(R Z6866 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4508,(R (R Z7822 u58 58) u122 122),(R u79 Z647 79)⟩,⟨Z1394,(R Z5267 u96 96),Z1394,Z1394⟩,⟨Z2351,Z5860,Z2351,Z2351⟩,⟨Z3319,(R (R (R (R Z7035 u58 58) u70 70) u116 116) u122 122),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3619,(R (R Z7256 u58 58) u122 122),(R u65 Z34 65)⟩,⟨Z889,Z4801,Z889,Z889⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5436,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R (R Z2593 u116 116) u118 118) u122 122),(R (R Z6348 u58 58) u122 122),(R (R (R Z2593 u116 116) u118 118) u122 122),(R (R (R Z2593 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R Z272 u38 38),Z3863,(R Z7481 u118 118),(R Z272 u38 38)⟩,⟨Z1064,Z4889,Z1064,Z1064⟩,⟨Z2039,(R (R (R Z5546 u36 36) u90 90) u100 100),Z2039,Z2039⟩,⟨Z2912,(R Z6696 u118 118),Z2912,Z2912⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4276 u36 36) u100 100),(R (R Z7717 u58 58) u122 122),(R u76 Z500 76)⟩,⟨(R u24 Z1205 24),(R (R Z5156 u36 36) u100 100),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R Z2187 u122 122),(R Z5741 u96 96),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3219,(R Z6902 u70 70),Z3219,Z3219⟩⟩,⟨⟨Z694,(R (R Z4566 u36 36) u100 100),(R (R (R Z7847 u58 58) u116 116) u122 122),Z694⟩,⟨Z1447,Z5301,Z1447,Z1447⟩,⟨Z2384,Z5998,Z2384,Z2384⟩,⟨Z3376,(R Z7115 u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3670,(R (R Z7289 u58 58) u122 122),(R u65 Z70 65)⟩,⟨Z951,(R Z4821 u90 90),Z951,Z951⟩,⟨(R Z1789 u36 36),(R Z5462 u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2670 u36 36),(R Z6482 u116 116),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u79 Z344 79),Z3886,Z7618,(R u79 Z344 79)⟩,⟨(R u24 Z1089 24),(R Z5062 u96 96),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2084,(R Z5605 u96 96),Z2084,Z2084⟩,⟨(R u127 Z3051 127),(R (R Z6728 u70 70) u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4356,(R (R Z7753 u58 58) u122 122),(R u79 Z556 79)⟩,⟨Z1290,Z5201,Z1290,Z1290⟩,⟨Z2242,(R (R Z5768 u36 36) u100 100),Z2242,Z2242⟩,⟨(R u127 Z3252 127),(R (R (R Z6970 u58 58) u70 70) u122 122),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z723 u70 70),Z4660,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1497,(R Z5337 u90 90),Z1497,Z1497⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6064 u70 70),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3462,(R Z7156 u118 118),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3739,Z7344,(R u65 Z130 65)⟩,⟨Z978,Z4841,Z978,Z978⟩,⟨Z1923,Z5493,Z1923,Z1923⟩,⟨(R Z2776 u38 38),(R (R Z6568 u58 58) u122 122),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z4036,(R (R Z7651 u58 58) u122 122),(R (R Z403 u70 70) u88 88)⟩,⟨(R u24 Z1135 24),Z5098,(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2125,(R Z5658 u96 96),Z2125,Z2125⟩,⟨Z3096,(R (R Z6778 u58 58) u122 122),Z3096,Z3096⟩⟩,⟨⟨(R u76 Z610 76),(R (R Z4432 u36 36) u100 100),(R Z7788 u116 116),(R u76 Z610 76)⟩,⟨Z1362,(R Z5234 u90 90),Z1362,Z1362⟩,⟨Z2295,(R (R Z5784 u36 36) u100 100),Z2295,Z2295⟩,⟨(R u63 Z3268 63),(R Z6996 u70 70),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4724,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1515,(R (R Z5378 u36 36) u100 100),Z1515,Z1515⟩,⟨Z2503,(R (R Z6168 u58 58) u122 122),Z2503,Z2503⟩,⟨Z3521,Z7183,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3578,Z7238,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4774 u36 36) u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5417,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2536 113),(R (R Z6291 u58 58) u122 122),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3813,(R (R (R Z7396 u58 58) u116 116) u122 122),(R u65 Z233 65)⟩,⟨(R Z1020 u116 116),(R (R Z4866 u36 36) u100 100),(R Z1020 u116 116),(R Z1020 u116 116)⟩,⟨Z2004,(R Z5529 u90 90),Z2004,Z2004⟩,⟨(R u24 Z2866 24),(R Z6646 u118 118),(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨Z469,Z4204,Z7700,Z469⟩,⟨(R u24 Z1192 24),(R Z5141 u96 96),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2164,(R Z5726 u96 96),Z2164,Z2164⟩,⟨(R u127 Z3163 127),(R (R Z6873 u58 58) u122 122),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4516 u36 36) u96 96) u100 100),(R Z7827 u116 116),(R u79 Z658 79)⟩,⟨Z1399,(R (R Z5273 u36 36) u100 100),Z1399,Z1399⟩,⟨Z2358,(R Z5954 u70 70),Z2358,Z2358⟩,⟨Z3324,Z7042,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3635,(R Z7269 u116 116),(R u1 Z38 1)⟩,⟨(R Z911 u90 90),Z4807,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5442,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2608 49),Z6412,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3873,Z7570,(R u15 Z309 15)⟩,⟨Z1074,Z4893,Z1074,Z1074⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R (R Z5550 u36 36) u90 90) u100 100),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u113 Z2953 113),(R (R Z6700 u58 58) u122 122),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z524 15),Z4306,(R Z7724 u116 116),(R u15 Z524 15)⟩,⟨Z1259,Z5176,Z1259,Z1259⟩,⟨Z2192,(R Z5747 u96 96),Z2192,Z2192⟩,⟨(R Z3227 u118 118),(R Z6912 u70 70),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z703,(R (R Z4576 u36 36) u100 100),(R (R (R Z7851 u58 58) u118 118) u122 122),Z703⟩,⟨Z1470,Z5309,Z1470,Z1470⟩,⟨(R u102 Z2388 102),(R Z6022 u118 118),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3403,Z7122,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3689,Z7295,(R u1 Z91 1)⟩,⟨Z965,(R Z4827 u96 96),Z965,Z965⟩,⟨(R Z1814 u100 100),(R (R Z5467 u36 36) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2701 49),(R (R Z6532 u58 58) u122 122),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u24 Z356 24),Z3984,(R (R Z7626 u58 58) u122 122),(R u24 Z356 24)⟩,⟨Z1093,Z5068,Z1093,Z1093⟩,⟨Z2090,(R (R Z5613 u36 36) u100 100),Z2090,Z2090⟩,⟨(R u127 Z3062 127),Z6752,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4372 u90 90),(R (R Z7762 u58 58) u122 122),(R u76 Z595 76)⟩,⟨Z1296,(R Z5211 u96 96),Z1296,Z1296⟩,⟨Z2254,(R (R Z5772 u36 36) u100 100),Z2254,Z2254⟩,⟨(R u127 Z3256 127),(R Z6977 u70 70),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4676,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1502,(R Z5352 u96 96),Z1502,Z1502⟩,⟨Z2465,(R Z6076 u70 70),Z2465,Z2465⟩,⟨Z3488,(R Z7164 u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3759,(R Z7350 u116 116),(R (R Z165 u12 12) u36 36)⟩,⟨(R u24 Z982 24),Z4847,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u102 Z1961 102),Z5497,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2806,(R Z6590 u116 116),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z414 1),Z4124,(R (R Z7672 u58 58) u122 122),(R u1 Z414 1)⟩,⟨Z1168,(R Z5103 u90 90),Z1168,Z1168⟩,⟨Z2134,(R (R Z5665 u36 36) u100 100),Z2134,Z2134⟩,⟨(R (R Z3121 u116 116) u122 122),Z6818,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u76 Z614 76),Z4452,(R (R (R Z7796 u58 58) u118 118) u122 122),(R u76 Z614 76)⟩,⟨Z1367,Z5243,Z1367,Z1367⟩,⟨Z2318,(R (R Z5788 u36 36) u100 100),Z2318,Z2318⟩,⟨(R u63 Z3272 63),(R Z7018 u70 70),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4753,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1519,Z5397,Z1519,Z1519⟩,⟨(R u49 Z2510 49),Z6188,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3540,(R (R Z7187 u58 58) u122 122),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3593,Z7244,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4782,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1659,(R (R (R Z5421 u36 36) u90 90) u100 100),Z1659,Z1659⟩,⟨Z2541,Z6302,Z2541,Z2541⟩⟩,⟨⟨(R Z244 u70 70),Z3829,(R Z7442 u118 118),(R Z244 u70 70)⟩,⟨Z1046,Z4879,Z1046,Z1046⟩,⟨Z2016,(R (R Z5535 u90 90) u96 96),Z2016,Z2016⟩,⟨(R u24 Z2878 24),(R (R Z6652 u58 58) u122 122),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R Z481 u12 12),Z4228,Z7707,(R Z481 u12 12)⟩,⟨(R u24 Z1196 24),(R Z5146 u96 96),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2171,(R Z5732 u96 96),Z2171,Z2171⟩,⟨Z3177,(R (R Z6881 u116 116) u118 118),Z3177,Z3177⟩⟩,⟨⟨Z671,(R Z4539 u96 96),(R (R (R Z7831 u58 58) u116 116) u122 122),Z671⟩,⟨Z1407,Z5292,Z1407,Z1407⟩,⟨Z2367,Z5970,Z2367,Z2367⟩,⟨Z3351,(R (R Z7052 u58 58) u122 122),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3642,(R (R Z7277 u58 58) u122 122),(R u1 Z42 1)⟩,⟨(R Z915 u90 90),Z4812,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u102 Z1756 102),Z5450,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2634 113),Z6434,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3878,(R (R Z7587 u58 58) u122 122),(R u15 Z320 15)⟩,⟨(R u24 Z1079 24),Z4898,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u102 Z2060 102),(R Z5581 u90 90),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R Z2961 u122 122),(R (R (R Z6708 u58 58) u116 116) u122 122),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u15 Z531 15),Z4320,(R Z7728 u118 118),(R u15 Z531 15)⟩,⟨Z1277,Z5189,Z1277,Z1277⟩,⟨Z2214,(R Z5751 u96 96),Z2214,Z2214⟩,⟨(R u63 Z3238 63),(R Z6920 u70 70),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z710,(R (R Z4588 u36 36) u100 100),Z710,Z710⟩,⟨Z1481,Z5320,Z1481,Z1481⟩,⟨(R u102 Z2392 102),(R (R Z6028 u58 58) u122 122),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3418,(R (R Z7127 u58 58) u122 122),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3710,Z7332,(R u65 Z115 65)⟩,⟨Z970,Z4832,Z970,Z970⟩,⟨Z1887,(R (R Z5471 u36 36) u100 100),Z1887,Z1887⟩,⟨(R u49 Z2719 49),Z6540,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u24 Z369 24),Z4000,Z7633,(R u24 Z369 24)⟩,⟨Z1107,(R (R Z5078 u36 36) u100 100),Z1107,Z1107⟩,⟨Z2110,Z5640,Z2110,Z2110⟩,⟨Z3079,(R (R Z6763 u58 58) u122 122),Z3079,Z3079⟩⟩,⟨⟨(R u76 Z602 76),(R Z4392 u90 90),(R (R Z7766 u116 116) u118 118),(R u76 Z602 76)⟩,⟨Z1305,Z5218,Z1305,Z1305⟩,⟨(R u76 Z2272 76),(R (R Z5776 u36 36) u100 100),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u127 Z3260 127),(R Z6983 u70 70),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4688,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1507,(R Z5366 u96 96),Z1507,Z1507⟩,⟨Z2478,(R (R Z6096 u70 70) u118 118),Z2478,Z2478⟩,⟨Z3495,(R (R Z7170 u116 116) u118 118),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3763,(R (R Z7361 u58 58) u122 122),(R u76 Z175 76)⟩,⟨Z986,(R Z4853 u96 96),Z986,Z986⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u118 118),Z5504,(R (R u102 (R Z1974 u70 70) 102) u118 118),(R (R u102 (R Z1974 u70 70) 102) u118 118)⟩,⟨(R u127 Z2834 127),(R (R Z6599 u58 58) u122 122),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4140,(R Z7682 u116 116),(R u65 Z434 65)⟩,⟨(R Z1179 u88 88),(R Z5110 u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2138,(R (R Z5671 u36 36) u100 100),Z2138,Z2138⟩,⟨(R u63 Z3125 63),(R Z6826 u116 116),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z618,(R Z4469 u96 96),(R Z7809 u116 116),Z618⟩,⟨Z1376,Z5254,Z1376,Z1376⟩,⟨Z2339,Z5845,Z2339,Z2339⟩,⟨(R u127 Z3292 127),(R Z7023 u70 70),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4757 u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1536,Z5401,Z1536,Z1536⟩,⟨(R u49 Z2524 49),Z6202,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3550,Z7218,Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3563,Z7229,(R u1 Z4 1)⟩,⟨(R u15 Z768 15),Z4766,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1550 u96 96),Z5409,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u113 Z2529 113),(R (R Z6230 u58 58) u122 122),(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3793,(R (R Z7382 u58 58) u122 122),(R Z190 u100 100)⟩,⟨Z998,(R Z4858 u96 96),Z998,Z998⟩,⟨Z1980,(R (R Z5510 u90 90) u96 96),Z1980,Z1980⟩,⟨(R u127 Z2847 127),(R Z6622 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4168,(R (R (R Z7687 u58 58) u118 118) u122 122),(R u65 Z447 65)⟩,⟨(R u24 Z1185 24),(R (R Z5117 u36 36) u100 100),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2147,(R (R (R Z5711 u36 36) u96 96) u100 100),Z2147,Z2147⟩,⟨(R u63 Z3139 63),(R (R Z6847 u58 58) u122 122),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4492,(R (R (R Z7816 u58 58) u116 116) u122 122),(R u15 Z634 15)⟩,⟨Z1390,(R Z5264 u96 96),Z1390,Z1390⟩,⟨Z2347,Z5854,Z2347,Z2347⟩,⟨(R Z3316 u96 96),(R (R Z7031 u70 70) u116 116),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3615,Z7252,(R u65 Z30 65)⟩,⟨Z886,Z4796,Z886,Z886⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5428 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2548 49),Z6336,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3859,(R Z7472 u118 118),(R Z269 u38 38)⟩,⟨Z1057,Z4886,Z1057,Z1057⟩,⟨Z2029,(R (R Z5541 u90 90) u96 96),Z2029,Z2029⟩,⟨(R (R Z2909 u88 88) u118 118),(R (R Z6687 u58 58) u122 122),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨Z492,(R Z4260 u90 90),Z7714,Z492⟩,⟨(R u24 Z1201 24),(R (R Z5153 u36 36) u100 100),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R Z2183 u122 122),(R Z5738 u96 96),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3201,(R (R Z6899 u70 70) u118 118),Z3201,Z3201⟩⟩,⟨⟨Z690,(R (R Z4560 u36 36) u100 100),(R Z7843 u116 116),Z690⟩,⟨(R u76 Z1430 76),Z5297,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2381,Z5990,Z2381,Z2381⟩,⟨Z3372,(R Z7104 u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3663,(R Z7285 u118 118),(R u65 Z64 65)⟩,⟨Z948,(R Z4818 u90 90),Z948,Z948⟩,⟨(R Z1786 u36 36),(R Z5458 u96 96),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2665,(R (R Z6448 u58 58) u122 122),Z2665,Z2665⟩⟩,⟨⟨(R u79 Z340 79),Z3883,(R Z7615 u116 116),(R u79 Z340 79)⟩,⟨Z1086,Z5057,Z1086,Z1086⟩,⟨(R u102 Z2072 102),(R Z5601 u96 96),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u127 Z3045 127),(R Z6715 u70 70),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4348,Z7736,(R u79 Z550 79)⟩,⟨(R Z1286 u90 90),Z5196,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2238,(R (R Z5765 u36 36) u100 100),Z2238,Z2238⟩,⟨(R u127 Z3249 127),(R Z6935 u70 70),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z720,Z4648,Z720,Z720⟩,⟨Z1494,(R (R (R Z5330 u36 36) u90 90) u100 100),Z1494,Z1494⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6050 u70 70),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3456,(R (R Z7151 u58 58) u122 122),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3729,(R Z7341 u118 118),(R u65 Z127 65)⟩,⟨(R u24 Z975 24),Z4837,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u102 Z1899 102),Z5489,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2745 113),(R Z6564 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z397,Z4028,Z7643,Z397⟩,⟨(R (R (R Z1128 u70 70) u88 88) u118 118),Z5090,(R (R (R Z1128 u70 70) u88 88) u118 118),(R (R (R Z1128 u70 70) u88 88) u118 118)⟩,⟨Z2119,(R Z5655 u96 96),Z2119,Z2119⟩,⟨(R Z3092 u58 58),Z6772,(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨(R u76 Z607 76),(R Z4420 u90 90),Z7778,(R u76 Z607 76)⟩,⟨Z1341,(R Z5228 u90 90),Z1341,Z1341⟩,⟨(R u76 Z2284 76),(R (R Z5781 u36 36) u100 100),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u63 Z3265 63),(R (R Z6989 u70 70) u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4712,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1512,(R (R Z5375 u36 36) u100 100),Z1512,Z1512⟩,⟨Z2498,Z6132,Z2498,Z2498⟩,⟨Z3506,Z7178,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3572,(R Z7235 u116 116),(R u1 Z12 1)⟩,⟨(R u79 (R u76 Z789 76) 79),(R Z4770 u90 90),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5413,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2533 113),Z6251,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3800,(R (R Z7391 u58 58) u122 122),(R u1 Z201 1)⟩,⟨(R Z1017 u88 88),(R (R Z4863 u36 36) u100 100),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2001,(R (R Z5521 u90 90) u96 96),Z2001,Z2001⟩,⟨Z2855,Z6632,Z2855,Z2855⟩⟩,⟨⟨Z455,Z4188,Z7697,Z455⟩,⟨(R u24 Z1189 24),Z5137,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R Z2157 u58 58),(R (R (R Z5715 u36 36) u96 96) u100 100),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u127 Z3153 127),(R Z6867 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4512,(R Z7824 u116 116),(R u79 Z648 79)⟩,⟨Z1395,(R (R Z5269 u36 36) u100 100),Z1395,Z1395⟩,⟨Z2352,Z5863,Z2352,Z2352⟩,⟨Z3320,(R (R (R (R Z7036 u58 58) u70 70) u118 118) u122 122),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z35,Z3620,Z7260,Z35⟩,⟨Z902,(R Z4802 u96 96),Z902,Z902⟩,⟨Z1712,Z5437,Z1712,Z1712⟩,⟨Z2594,Z6402,Z2594,Z2594⟩⟩,⟨⟨(R Z273 u38 38),Z3864,(R (R Z7482 u58 58) u122 122),(R Z273 u38 38)⟩,⟨Z1070,Z4890,Z1070,Z1070⟩,⟨Z2040,(R (R (R Z5547 u36 36) u90 90) u100 100),Z2040,Z2040⟩,⟨(R u49 Z2932 49),(R (R Z6697 u58 58) u122 122),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z503,Z4296,(R Z7721 u118 118),Z503⟩,⟨(R u24 Z1208 24),Z5173,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R Z2188 u122 122),(R Z5742 u96 96),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R (R Z3224 u118 118) u122 122),(R Z6905 u70 70),(R (R Z3224 u118 118) u122 122),(R (R Z3224 u118 118) u122 122)⟩⟩,⟨⟨Z695,(R (R Z4568 u36 36) u100 100),(R (R (R Z7848 u58 58) u118 118) u122 122),Z695⟩,⟨Z1466,Z5303,Z1466,Z1466⟩,⟨(R u102 Z2385 102),Z6002,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨Z3378,(R (R Z7117 u58 58) u122 122),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3680,(R (R Z7290 u116 116) u118 118),(R u65 Z71 65)⟩,⟨Z960,(R Z4822 u90 90),Z960,Z960⟩,⟨Z1808,(R Z5463 u96 96),Z1808,Z1808⟩,⟨(R Z2671 u36 36),(R Z6486 u118 118),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z3934 u36 36) u100 100),(R (R Z7622 u58 58) u122 122),(R u79 Z346 79)⟩,⟨(R u24 Z1090 24),(R (R Z5063 u36 36) u100 100),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2086,(R Z5606 u96 96),Z2086,Z2086⟩,⟨(R u127 Z3056 127),Z6731,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4360,(R (R Z7758 u58 58) u122 122),(R u79 Z557 79)⟩,⟨Z1291,Z5204,Z1291,Z1291⟩,⟨Z2243,(R (R Z5769 u36 36) u100 100),Z2243,Z2243⟩,⟨(R u127 Z3253 127),(R Z6971 u70 70),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4661,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1499,(R Z5339 u90 90),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6066 u70 70),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3463,(R (R Z7157 u58 58) u122 122),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z139,Z3741,Z7346,Z139⟩,⟨Z979,Z4843,Z979,Z979⟩,⟨(R u102 Z1951 102),Z5494,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R Z2777 u38 38),Z6570,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R Z404 u88 88),Z4040,Z7667,(R Z404 u88 88)⟩,⟨(R u24 Z1136 24),Z5099,(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2130,(R Z5659 u96 96),Z2130,Z2130⟩,⟨(R (R Z3118 u116 116) u122 122),Z6788,(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R u76 Z611 76),Z4440,(R Z7789 u118 118),(R u76 Z611 76)⟩,⟨Z1363,(R Z5236 u96 96),Z1363,Z1363⟩,⟨Z2300,(R (R Z5785 u36 36) u100 100),Z2300,Z2300⟩,⟨(R u63 Z3269 63),(R Z7004 u70 70),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4728,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1516,(R (R Z5379 u36 36) u100 100),Z1516,Z1516⟩,⟨Z2504,Z6174,Z2504,Z2504⟩,⟨Z3524,Z7184,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3579,Z7239,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4777,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5418 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2537 113),(R (R Z6292 u58 58) u122 122),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3816,(R (R (R Z7397 u58 58) u118 118) u122 122),(R u65 Z237 65)⟩,⟨(R (R Z1021 u88 88) u116 116),(R (R Z4867 u36 36) u100 100),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2006,(R Z5531 u90 90),Z2006,Z2006⟩,⟨Z2871,(R Z6648 u118 118),Z2871,Z2871⟩⟩,⟨⟨Z476,(R Z4212 u96 96),Z7701,Z476⟩,⟨(R u24 Z1193 24),(R Z5143 u96 96),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2166,(R Z5727 u96 96),Z2166,Z2166⟩,⟨(R u127 Z3164 127),(R Z6876 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4524 u96 96),(R Z7828 u118 118),(R u79 Z659 79)⟩,⟨Z1401,(R (R Z5274 u36 36) u100 100),Z1401,Z1401⟩,⟨Z2360,Z5960,Z2360,Z2360⟩,⟨Z3325,Z7048,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3637,Z7273,(R u1 Z39 1)⟩,⟨(R Z912 u90 90),Z4809,(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R Z1736 u36 36),(R Z5443 u96 96),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2610 49),Z6414,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3874,Z7571,(R u15 Z314 15)⟩,⟨Z1075,Z4894,Z1075,Z1075⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5569 u90 90),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u113 Z2955 113),(R (R Z6702 u116 116) u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z525 15),Z4308,(R Z7725 u118 118),(R u15 Z525 15)⟩,⟨Z1260,Z5177,Z1260,Z1260⟩,⟨Z2193,(R Z5748 u96 96),Z2193,Z2193⟩,⟨(R (R Z3228 u118 118) u122 122),(R (R Z6914 u70 70) u116 116),(R (R Z3228 u118 118) u122 122),(R (R Z3228 u118 118) u122 122)⟩⟩,⟨⟨Z704,(R (R Z4580 u36 36) u100 100),(R (R (R (R Z7852 u58 58) u116 116) u118 118) u122 122),Z704⟩,⟨Z1471,Z5310,Z1471,Z1471⟩,⟨(R u102 Z2389 102),(R Z6024 u118 118),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3412,Z7123,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3690,(R Z7304 u116 116),(R u1 Z92 1)⟩,⟨Z966,(R (R Z4828 u36 36) u100 100),Z966,Z966⟩,⟨(R Z1815 u100 100),(R (R Z5468 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2705 49),Z6534,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u24 Z365 24),Z3992,(R (R Z7629 u58 58) u122 122),(R u24 Z365 24)⟩,⟨Z1094,Z5069,Z1094,Z1094⟩,⟨Z2095,(R (R Z5614 u36 36) u100 100),Z2095,Z2095⟩,⟨(R u127 Z3063 127),Z6757,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4376 u90 90),(R Z7763 u116 116),(R u76 Z599 76)⟩,⟨Z1299,(R (R Z5212 u36 36) u100 100),Z1299,Z1299⟩,⟨(R (R Z2264 u12 12) u36 36),(R (R Z5773 u36 36) u100 100),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u127 Z3257 127),(R (R Z6979 u70 70) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4680,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1503,(R (R Z5353 u36 36) u100 100),Z1503,Z1503⟩,⟨Z2475,(R Z6084 u70 70),Z2475,Z2475⟩,⟨Z3489,(R (R Z7166 u58 58) u122 122),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3760,(R Z7351 u118 118),(R (R Z166 u12 12) u36 36)⟩,⟨(R u24 Z983 24),Z4848,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R (R u102 Z1971 102) u118 118),Z5498,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u63 Z2814 63),(R Z6594 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4128,(R (R Z7677 u58 58) u122 122),(R u1 Z415 1)⟩,⟨Z1171,(R (R Z5104 u90 90) u96 96),Z1171,Z1171⟩,⟨Z2135,(R (R Z5668 u36 36) u100 100),Z2135,Z2135⟩,⟨(R Z3122 u116 116),Z6819,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u76 Z615 76),Z4456,(R Z7801 u118 118),(R u76 Z615 76)⟩,⟨Z1369,Z5245,Z1369,Z1369⟩,⟨Z2319,Z5823,Z2319,Z2319⟩,⟨(R u63 Z3273 63),(R (R Z7019 u70 70) u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4754 u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1520,Z5398,Z1520,Z1520⟩,⟨(R u49 Z2514 49),Z6194,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3545,Z7191,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3595,(R Z7245 u116 116),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4784,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5423 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2542 49),Z6310,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨Z249,Z3830,(R (R Z7460 u58 58) u122 122),Z249⟩,⟨Z1048,Z4881,Z1048,Z1048⟩,⟨Z2024,(R (R Z5536 u90 90) u96 96),Z2024,Z2024⟩,⟨Z2880,(R (R Z6669 u58 58) u122 122),Z2880,Z2880⟩⟩,⟨⟨(R Z483 u12 12),Z4232,Z7708,(R Z483 u12 12)⟩,⟨(R u24 Z1197 24),(R Z5147 u96 96),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2173,(R Z5734 u96 96),Z2173,Z2173⟩,⟨Z3197,(R (R (R Z6882 u58 58) u116 116) u122 122),Z3197,Z3197⟩⟩,⟨⟨Z679,(R Z4540 u96 96),(R (R (R Z7832 u58 58) u118 118) u122 122),Z679⟩,⟨Z1409,Z5293,Z1409,Z1409⟩,⟨(R u102 Z2376 102),Z5972,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3352,Z7056,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3644,Z7278,(R u1 Z43 1)⟩,⟨Z917,(R Z4813 u90 90),Z917,Z917⟩,⟨(R u102 Z1757 102),Z5452,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2635 113),(R Z6442 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3879,(R (R Z7596 u58 58) u122 122),(R u79 Z328 79)⟩,⟨(R u24 Z1080 24),Z4899,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2064,(R Z5585 u90 90),Z2064,Z2064⟩,⟨Z3018,(R (R (R Z6711 u58 58) u118 118) u122 122),Z3018,Z3018⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4324,(R (R Z7729 u58 58) u122 122),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1280,Z5191,Z1280,Z1280⟩,⟨Z2217,(R Z5752 u96 96),Z2217,Z2217⟩,⟨(R u63 Z3240 63),(R Z6927 u70 70),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z713,Z4624,Z713,Z713⟩,⟨Z1482,Z5324,Z1482,Z1482⟩,⟨(R u102 Z2394 102),(R Z6030 u70 70),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3420,(R Z7134 u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3713,Z7333,(R u65 Z116 65)⟩,⟨(R u24 Z971 24),Z4833,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R Z1892 u38 38),(R (R Z5472 u36 36) u100 100),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2738 113),Z6544,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u24 Z372 24),Z4004,Z7636,(R u24 Z372 24)⟩,⟨(R (R Z1124 u88 88) u118 118),Z5083,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2112,Z5647,Z2112,Z2112⟩,⟨Z3080,Z6764,Z3080,Z3080⟩⟩,⟨⟨(R u76 Z603 76),(R Z4396 u90 90),(R (R (R Z7767 u58 58) u116 116) u122 122),(R u76 Z603 76)⟩,⟨Z1309,Z5219,Z1309,Z1309⟩,⟨(R u76 Z2275 76),(R (R Z5777 u36 36) u100 100),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u127 Z3261 127),(R Z6985 u70 70),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4692,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1508,(R Z5370 u96 96),Z1508,Z1508⟩,⟨Z2479,(R (R (R Z6099 u58 58) u70 70) u122 122),Z2479,Z2479⟩,⟨Z3496,(R (R (R Z7171 u58 58) u116 116) u122 122),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3764,(R Z7374 u116 116),(R u76 Z178 76)⟩,⟨(R u24 Z987 24),(R Z4854 u96 96),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u118 118),Z5505,(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118)⟩,⟨(R u127 Z2837 127),(R (R Z6600 u58 58) u122 122),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4144,(R Z7683 u118 118),(R u65 Z437 65)⟩,⟨(R Z1180 u88 88),(R Z5111 u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2140,Z5692,Z2140,Z2140⟩,⟨(R u63 Z3126 63),(R (R Z6828 u58 58) u122 122),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4471 u96 96),(R Z7810 u118 118),(R u15 Z619 15)⟩,⟨Z1381,Z5255,Z1381,Z1381⟩,⟨Z2342,Z5846,Z2342,Z2342⟩,⟨(R u127 Z3293 127),(R (R (R Z7026 u58 58) u70 70) u122 122),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4758 u36 36) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1546,Z5402,Z1546,Z1546⟩,⟨(R u113 Z2525 113),Z6204,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3551,Z7221,Z3551,Z3551⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3564,Z7230,(R u1 Z7 1)⟩,⟨(R u79 (R u76 Z785 76) 79),Z4767,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R (R Z1552 u90 90) u96 96),Z5410,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u113 Z2530 113),(R (R Z6231 u58 58) u122 122),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z194,Z3794,(R (R Z7387 u58 58) u122 122),Z194⟩,⟨Z999,(R (R Z4860 u36 36) u100 100),Z999,Z999⟩,⟨Z1981,(R (R (R Z5511 u36 36) u90 90) u100 100),Z1981,Z1981⟩,⟨(R u127 Z2849 127),(R Z6624 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4172,Z7688,(R u65 Z449 65)⟩,⟨(R u24 Z1186 24),(R Z5127 u96 96),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2149,(R (R (R Z5712 u36 36) u96 96) u100 100),Z2149,Z2149⟩,⟨(R u63 Z3140 63),Z6851,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4500,(R (R (R Z7817 u58 58) u118 118) u122 122),(R u79 Z645 79)⟩,⟨Z1392,(R Z5265 u96 96),Z1392,Z1392⟩,⟨Z2348,Z5857,Z2348,Z2348⟩,⟨Z3317,(R (R Z7032 u70 70) u118 118),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3616,(R Z7254 u116 116),(R u65 Z31 65)⟩,⟨Z887,(R Z4799 u90 90),Z887,Z887⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5430 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2551 49),(R Z6342 u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R Z270 u38 38),Z3860,(R (R Z7473 u58 58) u122 122),(R Z270 u38 38)⟩,⟨Z1058,Z4887,Z1058,Z1058⟩,⟨Z2030,(R (R (R Z5544 u36 36) u90 90) u100 100),Z2030,Z2030⟩,⟨(R (R Z2910 u88 88) u116 116),(R (R Z6688 u58 58) u122 122),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u76 Z496 76),Z4268,(R Z7715 u116 116),(R u76 Z496 76)⟩,⟨(R u24 Z1202 24),(R (R Z5154 u36 36) u100 100),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2185 u122 122),(R Z5739 u96 96),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R Z3203 u58 58),(R (R (R Z6900 u58 58) u70 70) u122 122),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨Z691,(R (R Z4562 u36 36) u100 100),(R (R Z7845 u58 58) u122 122),Z691⟩,⟨(R u76 Z1440 76),Z5299,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u102 Z2382 102),Z5992,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3373,(R (R Z7106 u58 58) u122 122),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3665,(R (R Z7286 u58 58) u122 122),(R u65 Z65 65)⟩,⟨Z949,(R Z4819 u90 90),Z949,Z949⟩,⟨(R Z1787 u36 36),(R Z5460 u96 96),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2668 u36 36),Z6474,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u79 Z341 79),Z3884,(R Z7616 u118 118),(R u79 Z341 79)⟩,⟨(R u24 Z1087 24),Z5060,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R Z2081 u100 100),(R Z5602 u96 96),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u127 Z3049 127),(R Z6719 u70 70),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4353,(R (R Z7740 u58 58) u122 122),(R u79 Z551 79)⟩,⟨Z1287,(R Z5197 u96 96),Z1287,Z1287⟩,⟨Z2240,(R (R Z5766 u36 36) u100 100),Z2240,Z2240⟩,⟨(R u127 Z3250 127),(R Z6941 u70 70),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z721 u70 70),Z4652,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1495,(R Z5333 u90 90),Z1495,Z1495⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6054 u70 70),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3458,Z7154,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3733,(R (R Z7342 u58 58) u122 122),(R u65 Z128 65)⟩,⟨(R u24 Z976 24),(R Z4838 u96 96),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u102 Z1900 102),Z5491,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2750 u118 118),(R (R Z6566 u58 58) u122 122),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z4032,Z7645,(R (R Z400 u70 70) u88 88)⟩,⟨Z1129,(R Z5091 u96 96),Z1129,Z1129⟩,⟨Z2121,(R Z5656 u96 96),Z2121,Z2121⟩,⟨(R Z3093 u58 58),(R Z6776 u116 116),(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R u76 Z608 76),(R Z4425 u96 96),(R (R Z7781 u58 58) u122 122),(R u76 Z608 76)⟩,⟨Z1349,(R Z5231 u90 90),Z1349,Z1349⟩,⟨(R u76 Z2287 76),(R (R Z5782 u36 36) u100 100),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u63 Z3266 63),(R (R Z6990 u70 70) u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4716,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1513,(R (R Z5376 u36 36) u100 100),Z1513,Z1513⟩,⟨Z2501,(R Z6162 u118 118),Z2501,Z2501⟩,⟨Z3517,Z7180,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3574,(R Z7236 u118 118),(R u1 Z18 1)⟩,⟨(R u79 (R u76 Z791 76) 79),Z4772,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5414,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2534 113),Z6256,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3810,(R Z7392 u116 116),(R u1 Z213 1)⟩,⟨(R (R Z1018 u88 88) u116 116),(R (R Z4864 u36 36) u100 100),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2002,(R (R (R Z5522 u36 36) u90 90) u100 100),Z2002,Z2002⟩,⟨Z2859,Z6636,Z2859,Z2859⟩⟩,⟨⟨Z459,Z4196,Z7698,Z459⟩,⟨(R u24 Z1190 24),(R (R (R Z5138 u36 36) u96 96) u100 100),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R Z2159 u58 58),(R (R (R Z5716 u36 36) u96 96) u100 100),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u127 Z3154 127),(R (R Z6868 u58 58) u122 122),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4513 u36 36) u96 96) u100 100),(R Z7825 u118 118),(R u79 Z656 79)⟩,⟨Z1396,(R (R Z5270 u36 36) u100 100),Z1396,Z1396⟩,⟨Z2354,Z5865,Z2354,Z2354⟩,⟨Z3321,Z7037,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3632,(R (R Z7264 u58 58) u122 122),(R u1 Z36 1)⟩,⟨Z903,(R (R Z4803 u36 36) u100 100),Z903,Z903⟩,⟨(R (R Z1733 u36 36) u38 38),Z5439,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2597 49),Z6407,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z300,Z3866,Z7567,Z300⟩,⟨Z1071,Z4891,Z1071,Z1071⟩,⟨Z2050,(R (R (R Z5548 u36 36) u90 90) u100 100),Z2050,Z2050⟩,⟨(R Z2935 u58 58),(R (R Z6698 u58 58) u122 122),(R Z2935 u58 58),(R Z2935 u58 58)⟩⟩,⟨⟨(R Z510 u90 90),Z4298,(R (R Z7722 u58 58) u122 122),(R Z510 u90 90)⟩,⟨Z1235,Z5174,Z1235,Z1235⟩,⟨Z2189,(R Z5743 u96 96),Z2189,Z2189⟩,⟨(R (R Z3225 u118 118) u122 122),(R Z6906 u70 70),(R (R Z3225 u118 118) u122 122),(R (R Z3225 u118 118) u122 122)⟩⟩,⟨⟨Z696,(R (R Z4572 u36 36) u100 100),(R (R Z7849 u116 116) u118 118),Z696⟩,⟨Z1468,Z5304,Z1468,Z1468⟩,⟨Z2386,Z6008,Z2386,Z2386⟩,⟨Z3380,Z7118,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3684,(R (R (R Z7291 u58 58) u116 116) u122 122),(R Z87 u70 70)⟩,⟨Z961,(R Z4823 u90 90),Z961,Z961⟩,⟨(R Z1812 u100 100),(R (R Z5465 u36 36) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2672 u36 36),(R (R Z6490 u58 58) u122 122),(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨Z349,Z3958,Z7623,Z349⟩,⟨(R u24 Z1091 24),Z5066,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2087,(R Z5607 u96 96),Z2087,Z2087⟩,⟨(R u127 Z3057 127),(R (R Z6747 u58 58) u122 122),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 Z593 76),Z4364,(R Z7760 u116 116),(R u76 Z593 76)⟩,⟨Z1293,Z5205,Z1293,Z1293⟩,⟨Z2245,(R (R Z5770 u36 36) u100 100),Z2245,Z2245⟩,⟨(R u127 Z3254 127),(R Z6972 u70 70),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4664,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1500,(R Z5341 u96 96),Z1500,Z1500⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6068 u70 70),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3465,(R (R Z7162 u58 58) u122 122),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z141,Z3756,Z7348,Z141⟩,⟨Z980,Z4845,Z980,Z980⟩,⟨(R u102 Z1952 102),Z5495,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R Z2778 u38 38),Z6576,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z4044,(R Z7670 u116 116),(R (R Z405 u70 70) u88 88)⟩,⟨Z1155,Z5100,Z1155,Z1155⟩,⟨Z2131,(R Z5660 u96 96),Z2131,Z2131⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z6790 u116 116),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u76 Z612 76),Z4444,(R (R Z7790 u58 58) u122 122),(R u76 Z612 76)⟩,⟨Z1364,(R (R Z5237 u36 36) u100 100),Z1364,Z1364⟩,⟨Z2312,(R (R Z5786 u36 36) u100 100),Z2312,Z2312⟩,⟨(R u63 Z3270 63),(R (R (R Z7008 u58 58) u70 70) u122 122),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4732,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1517,(R (R Z5380 u36 36) u100 100),Z1517,Z1517⟩,⟨Z2505,Z6182,Z2505,Z2505⟩,⟨Z3525,(R Z7185 u116 116),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,Z7241,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4779,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u24 Z1617 24),(R Z5419 u90 90),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2538 113),Z6298,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3817,(R (R Z7422 u58 58) u122 122),(R u65 Z238 65)⟩,⟨(R (R Z1022 u88 88) u116 116),Z4876,(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z2009,(R (R (R (R Z5532 u36 36) u90 90) u96 96) u100 100),Z2009,Z2009⟩,⟨(R u24 Z2872 24),(R (R Z6649 u58 58) u122 122),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z478,(R (R Z4214 u36 36) u100 100),(R (R Z7704 u58 58) u122 122),Z478⟩,⟨(R u24 Z1194 24),(R Z5144 u96 96),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2167,(R Z5728 u96 96),Z2167,Z2167⟩,⟨(R u127 Z3166 127),(R (R Z6877 u58 58) u122 122),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4532 u96 96),(R (R Z7829 u58 58) u122 122),(R u79 Z660 79)⟩,⟨Z1403,(R (R Z5275 u36 36) u100 100),Z1403,Z1403⟩,⟨Z2361,Z5962,Z2361,Z2361⟩,⟨Z3326,(R Z7050 u116 116),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3639,(R Z7275 u116 116),(R u1 Z40 1)⟩,⟨Z913,Z4810,Z913,Z913⟩,⟨(R Z1737 u38 38),Z5447,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2632 113),Z6418,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3875,(R (R Z7577 u58 58) u122 122),(R u15 Z315 15)⟩,⟨Z1076,Z4895,Z1076,Z1076⟩,⟨(R u102 Z2058 102),(R Z5571 u90 90),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u113 Z2956 113),(R (R (R Z6706 u58 58) u116 116) u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z529 15),Z4312,(R (R Z7726 u58 58) u122 122),(R u15 Z529 15)⟩,⟨Z1273,Z5183,Z1273,Z1273⟩,⟨Z2198,(R Z5749 u96 96),Z2198,Z2198⟩,⟨(R (R Z3229 u118 118) u122 122),(R (R Z6915 u70 70) u118 118),(R (R Z3229 u118 118) u122 122),(R (R Z3229 u118 118) u122 122)⟩⟩,⟨⟨Z707,(R (R Z4582 u36 36) u100 100),Z707,Z707⟩,⟨Z1478,(R Z5316 u96 96),Z1478,Z1478⟩,⟨Z2390,(R (R Z6026 u58 58) u122 122),Z2390,Z2390⟩,⟨Z3415,(R Z7125 u116 116),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3691,(R (R Z7306 u58 58) u122 122),(R u1 Z103 1)⟩,⟨Z967,Z4830,Z967,Z967⟩,⟨Z1817,(R (R Z5469 u36 36) u100 100),Z1817,Z1817⟩,⟨(R u49 Z2706 49),Z6536,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z366,(R Z3996 u90 90),(R (R (R Z7631 u58 58) u116 116) u122 122),Z366⟩,⟨Z1095,Z5070,Z1095,Z1095⟩,⟨Z2096,(R (R Z5615 u36 36) u100 100),Z2096,Z2096⟩,⟨Z3068,Z6759,Z3068,Z3068⟩⟩,⟨⟨(R u76 Z600 76),(R (R Z4380 u90 90) u96 96),(R Z7764 u118 118),(R u76 Z600 76)⟩,⟨Z1300,Z5215,Z1300,Z1300⟩,⟨(R (R Z2266 u12 12) u36 36),(R (R Z5774 u36 36) u100 100),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u127 Z3258 127),(R (R Z6980 u70 70) u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4681,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1504,Z5362,Z1504,Z1504⟩,⟨Z2476,(R (R Z6090 u70 70) u116 116),Z2476,Z2476⟩,⟨Z3491,(R Z7168 u118 118),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3761,(R (R Z7352 u58 58) u122 122),(R (R Z167 u12 12) u36 36)⟩,⟨Z984,(R (R (R Z4849 u36 36) u96 96) u100 100),Z984,Z984⟩,⟨(R u102 (R Z1972 u70 70) 102),Z5499,(R u102 (R Z1972 u70 70) 102),(R u102 (R Z1972 u70 70) 102)⟩,⟨(R u63 Z2815 63),(R Z6596 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4132,(R Z7679 u116 116),(R u1 Z426 1)⟩,⟨(R Z1176 u88 88),(R (R (R Z5105 u36 36) u90 90) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2136,(R (R Z5669 u36 36) u100 100),Z2136,Z2136⟩,⟨(R (R Z3123 u116 116) u122 122),Z6822,(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R u76 Z616 76),Z4464,(R (R Z7802 u58 58) u122 122),(R u76 Z616 76)⟩,⟨Z1370,(R Z5247 u96 96),Z1370,Z1370⟩,⟨Z2326,Z5840,Z2326,Z2326⟩,⟨(R u63 Z3274 63),(R (R Z7020 u70 70) u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4755,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1534,Z5399,Z1534,Z1534⟩,⟨(R u49 Z2518 49),Z6198,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3546,Z7195,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3596,(R Z7246 u118 118),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4785 u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5424 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2544 49),Z6312,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z258,Z3837,Z7469,Z258⟩,⟨Z1051,Z4882,Z1051,Z1051⟩,⟨Z2025,(R (R Z5537 u90 90) u96 96),Z2025,Z2025⟩,⟨(R (R Z2906 u116 116) u118 118),(R (R Z6672 u58 58) u122 122),(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩⟩,⟨⟨Z484,Z4240,(R Z7709 u116 116),Z484⟩,⟨(R u24 Z1198 24),(R (R Z5150 u36 36) u100 100),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2175,(R Z5735 u96 96),Z2175,Z2175⟩,⟨(R Z3198 u58 58),(R Z6884 u70 70),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨Z685,(R Z4544 u96 96),(R (R Z7836 u58 58) u122 122),Z685⟩,⟨Z1412,Z5294,Z1412,Z1412⟩,⟨Z2377,Z5978,Z2377,Z2377⟩,⟨Z3353,Z7063,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3645,(R (R Z7282 u58 58) u122 122),(R u1 Z44 1)⟩,⟨Z939,(R Z4814 u90 90),Z939,Z939⟩,⟨(R Z1762 u100 100),Z5453,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2636 113),(R (R Z6445 u58 58) u122 122),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3880,(R (R Z7604 u58 58) u122 122),(R u79 Z331 79)⟩,⟨Z1082,Z4900,Z1082,Z1082⟩,⟨Z2066,(R Z5587 u96 96),Z2066,Z2066⟩,⟨(R u63 Z3024 63),(R (R (R Z6712 u58 58) u118 118) u122 122),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4328 u96 96),(R (R Z7730 u116 116) u118 118),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1282 u90 90),Z5193,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2218,(R (R Z5761 u36 36) u100 100),Z2218,Z2218⟩,⟨(R u63 Z3245 63),(R (R Z6929 u70 70) u116 116),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨Z716,Z4628,Z716,Z716⟩,⟨Z1483,(R Z5327 u90 90),Z1483,Z1483⟩,⟨Z2397,(R Z6032 u70 70),Z2397,Z2397⟩,⟨Z3451,(R Z7135 u118 118),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3718,Z7336,(R u65 Z117 65)⟩,⟨Z972,Z4834,Z972,Z972⟩,⟨(R Z1893 u38 38),Z5484,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2739 113),Z6548,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u24 Z373 24),(R Z4008 u96 96),(R Z7640 u116 116),(R u24 Z373 24)⟩,⟨(R (R (R Z1125 u70 70) u88 88) u118 118),Z5084,(R (R (R Z1125 u70 70) u88 88) u118 118),(R (R (R Z1125 u70 70) u88 88) u118 118)⟩,⟨Z2113,Z5648,Z2113,Z2113⟩,⟨Z3088,Z6766,Z3088,Z3088⟩⟩,⟨⟨(R u76 Z604 76),(R Z4400 u90 90),(R (R (R Z7768 u58 58) u118 118) u122 122),(R u76 Z604 76)⟩,⟨(R Z1310 u58 58),Z5220,(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨(R u76 Z2278 76),(R (R Z5778 u36 36) u100 100),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3262 127),(R Z6986 u70 70),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4696,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1509,(R Z5371 u96 96),Z1509,Z1509⟩,⟨Z2491,(R (R (R Z6100 u58 58) u70 70) u122 122),Z2491,Z2491⟩,⟨Z3498,(R (R (R Z7172 u58 58) u118 118) u122 122),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z179,Z3765,Z7378,Z179⟩,⟨(R u24 Z988 24),(R Z4855 u96 96),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u118 118),Z5506,(R (R u102 (R Z1976 u70 70) 102) u118 118),(R (R u102 (R Z1976 u70 70) 102) u118 118)⟩,⟨(R u127 Z2840 127),Z6604,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4152 u36 36) u100 100),(R (R Z7684 u58 58) u122 122),(R u65 Z440 65)⟩,⟨Z1181,(R Z5112 u90 90),Z1181,Z1181⟩,⟨Z2141,Z5702,Z2141,Z2141⟩,⟨(R u63 Z3127 63),Z6834,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4472 u96 96),(R (R Z7811 u58 58) u122 122),(R u15 Z621 15)⟩,⟨Z1382,(R (R (R Z5258 u36 36) u96 96) u100 100),Z1382,Z1382⟩,⟨Z2343,Z5848,Z2343,Z2343⟩,⟨(R u127 Z3295 127),(R Z7027 u70 70),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4762,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1547 u90 90) u96 96),Z5404,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2526 113),(R Z6222 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3553,(R (R Z7226 u58 58) u122 122),Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3566,Z7233,(R u1 Z8 1)⟩,⟨(R u79 Z786 79),Z4768,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5411,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2531 113),(R (R Z6232 u58 58) u122 122),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3795,(R Z7389 u116 116),(R u1 Z195 1)⟩,⟨Z1004,(R (R Z4861 u36 36) u100 100),Z1004,Z1004⟩,⟨Z1989,(R Z5514 u90 90),Z1989,Z1989⟩,⟨(R u127 Z2850 127),(R (R Z6627 u58 58) u122 122),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4176,Z7691,(R u65 Z450 65)⟩,⟨(R u24 Z1187 24),(R (R Z5128 u36 36) u100 100),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2151,(R (R (R Z5713 u36 36) u96 96) u100 100),Z2151,Z2151⟩,⟨(R u127 Z3151 127),Z6858,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4504,Z7819,(R u79 Z646 79)⟩,⟨Z1393,(R Z5266 u96 96),Z1393,Z1393⟩,⟨Z2349,Z5858,Z2349,Z2349⟩,⟨Z3318,(R (R (R Z7033 u58 58) u70 70) u122 122),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3618,(R Z7255 u118 118),(R u65 Z32 65)⟩,⟨Z888,Z4800,Z888,Z888⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5432 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2577 113),(R Z6344 u118 118),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3861,(R (R Z7478 u58 58) u122 122),(R Z271 u38 38)⟩,⟨Z1063,Z4888,Z1063,Z1063⟩,⟨Z2038,(R (R (R Z5545 u36 36) u90 90) u100 100),Z2038,Z2038⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),(R Z6694 u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z4274 u36 36) u100 100),(R Z7716 u118 118),(R u76 Z498 76)⟩,⟨(R u24 Z1204 24),(R (R Z5155 u36 36) u100 100),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R Z2186 u122 122),(R Z5740 u96 96),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3213,(R Z6901 u70 70),Z3213,Z3213⟩⟩,⟨⟨Z692,(R (R Z4564 u36 36) u100 100),(R (R Z7846 u116 116) u118 118),Z692⟩,⟨(R (R Z1442 u90 90) u96 96),Z5300,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u102 Z2383 102),Z5994,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3375,Z7110,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3668,(R Z7287 u116 116),(R u65 Z69 65)⟩,⟨Z950,(R Z4820 u90 90),Z950,Z950⟩,⟨(R Z1788 u36 36),(R Z5461 u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2669,Z6476,Z2669,Z2669⟩⟩,⟨⟨(R u79 Z343 79),Z3885,(R (R Z7617 u58 58) u122 122),(R u79 Z343 79)⟩,⟨(R u24 Z1088 24),Z5061,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2083,(R Z5604 u96 96),Z2083,Z2083⟩,⟨(R u127 Z3050 127),(R Z6726 u70 70),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4355,(R Z7746 u118 118),(R u79 Z555 79)⟩,⟨Z1289,(R (R Z5198 u36 36) u100 100),Z1289,Z1289⟩,⟨Z2241,(R (R Z5767 u36 36) u100 100),Z2241,Z2241⟩,⟨(R u127 Z3251 127),(R (R Z6944 u70 70) u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z722 u70 70),Z4656,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1496,(R Z5336 u90 90),Z1496,Z1496⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6062 u70 70),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3460,(R Z7155 u116 116),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3735,Z7343,(R u65 Z129 65)⟩,⟨(R u24 Z977 24),(R (R Z4839 u36 36) u100 100),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u102 Z1906 102),Z5492,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2775,(R (R Z6567 u58 58) u122 122),Z2775,Z2775⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z4034,(R Z7650 u118 118),(R (R Z402 u70 70) u88 88)⟩,⟨(R u24 Z1130 24),(R (R Z5092 u36 36) u100 100),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2122,(R Z5657 u96 96),Z2122,Z2122⟩,⟨(R Z3094 u58 58),(R Z6777 u118 118),(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨(R u76 Z609 76),(R Z4427 u96 96),(R (R Z7786 u58 58) u122 122),(R u76 Z609 76)⟩,⟨Z1350,(R Z5232 u90 90),Z1350,Z1350⟩,⟨(R Z2289 u100 100),(R (R Z5783 u36 36) u100 100),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u63 Z3267 63),(R (R (R Z6991 u58 58) u70 70) u122 122),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4720,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1514,(R (R Z5377 u36 36) u100 100),Z1514,Z1514⟩,⟨Z2502,(R Z6164 u118 118),Z2502,Z2502⟩,⟨Z3519,Z7181,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3575,(R (R Z7237 u58 58) u122 122),(R u65 Z19 65)⟩,⟨(R u79 Z793 79),(R Z4773 u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5416,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2535 113),(R (R Z6290 u58 58) u122 122),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3811,(R (R Z7395 u116 116) u118 118),(R u65 Z232 65)⟩,⟨(R (R Z1019 u88 88) u116 116),(R (R Z4865 u36 36) u100 100),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z2003,(R Z5525 u90 90),Z2003,Z2003⟩,⟨Z2860,(R Z6642 u116 116),Z2860,Z2860⟩⟩,⟨⟨Z465,(R Z4200 u90 90),Z7699,Z465⟩,⟨(R u24 Z1191 24),(R Z5140 u96 96),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2163,(R Z5725 u96 96),Z2163,Z2163⟩,⟨(R u127 Z3162 127),Z6869,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4515 u36 36) u96 96) u100 100),(R (R Z7826 u58 58) u122 122),(R u79 Z657 79)⟩,⟨Z1398,(R (R Z5271 u36 36) u100 100),Z1398,Z1398⟩,⟨Z2355,Z5869,Z2355,Z2355⟩,⟨Z3322,Z7041,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3633,Z7267,(R u1 Z37 1)⟩,⟨Z906,Z4806,Z906,Z906⟩,⟨(R (R Z1734 u36 36) u38 38),Z5441,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2598 49),Z6410,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3868,Z7569,(R u15 Z308 15)⟩,⟨Z1072,Z4892,Z1072,Z1072⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R (R Z5549 u36 36) u90 90) u100 100),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u113 Z2952 113),(R (R Z6699 u58 58) u122 122),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z512,Z4300,Z7723,Z512⟩,⟨Z1236,Z5175,Z1236,Z1236⟩,⟨Z2191,(R Z5745 u96 96),Z2191,Z2191⟩,⟨(R Z3226 u122 122),(R Z6910 u70 70),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨Z697,(R (R Z4574 u36 36) u100 100),(R (R (R Z7850 u58 58) u116 116) u122 122),Z697⟩,⟨Z1469,Z5308,Z1469,Z1469⟩,⟨Z2387,(R Z6018 u116 116),Z2387,Z2387⟩,⟨Z3392,Z7121,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z88,Z3686,(R (R (R Z7292 u58 58) u118 118) u122 122),Z88⟩,⟨Z964,(R Z4825 u90 90),Z964,Z964⟩,⟨(R Z1813 u100 100),(R (R Z5466 u36 36) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2700,(R (R Z6492 u58 58) u122 122),Z2700,Z2700⟩⟩,⟨⟨Z353,Z3980,(R Z7624 u116 116),Z353⟩,⟨(R u24 Z1092 24),Z5067,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2089,(R (R Z5610 u36 36) u100 100),Z2089,Z2089⟩,⟨(R u127 Z3061 127),Z6748,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u76 Z594 76),Z4368,(R Z7761 u118 118),(R u76 Z594 76)⟩,⟨Z1294,Z5206,Z1294,Z1294⟩,⟨Z2248,(R (R Z5771 u36 36) u100 100),Z2248,Z2248⟩,⟨(R u127 Z3255 127),(R Z6975 u70 70),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4672,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1501,Z5350,Z1501,Z1501⟩,⟨Z2454,(R Z6070 u70 70),Z2454,Z2454⟩,⟨Z3467,Z7163,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3758,Z7349,(R Z164 u36 36)⟩,⟨(R u24 Z981 24),Z4846,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u102 Z1955 102),Z5496,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z2779 u38 38),Z6580,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z406,Z4048,(R Z7671 u118 118),Z406⟩,⟨Z1167,Z5101,Z1167,Z1167⟩,⟨Z2133,(R Z5661 u96 96),Z2133,Z2133⟩,⟨(R Z3120 u122 122),(R (R Z6817 u58 58) u122 122),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u76 Z613 76),Z4448,(R (R Z7793 u58 58) u122 122),(R u76 Z613 76)⟩,⟨Z1366,Z5240,Z1366,Z1366⟩,⟨Z2317,(R (R Z5787 u36 36) u100 100),Z2317,Z2317⟩,⟨(R u63 Z3271 63),(R Z7011 u70 70),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4751,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1518,(R (R Z5381 u36 36) u100 100),Z1518,Z1518⟩,⟨(R u49 Z2509 49),Z6186,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3536,(R Z7186 u118 118),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,Z7243,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4781,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1629,(R (R Z5420 u90 90) u96 96),Z1629,Z1629⟩,⟨(R u113 Z2540 113),Z6300,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3823,Z7430,(R u65 Z239 65)⟩,⟨Z1023,Z4877,Z1023,Z1023⟩,⟨Z2010,(R (R Z5534 u90 90) u96 96),Z2010,Z2010⟩,⟨(R u24 Z2875 24),(R (R Z6651 u58 58) u122 122),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z4216 u36 36) u100 100),Z7706,(R Z480 u12 12)⟩,⟨(R u24 Z1195 24),(R Z5145 u96 96),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2169,(R Z5730 u96 96),Z2169,Z2169⟩,⟨Z3175,(R (R Z6880 u58 58) u122 122),Z3175,Z3175⟩⟩,⟨⟨Z669,(R Z4536 u96 96),(R (R Z7830 u116 116) u118 118),Z669⟩,⟨Z1405,(R (R Z5276 u36 36) u100 100),Z1405,Z1405⟩,⟨Z2364,Z5964,Z2364,Z2364⟩,⟨Z3328,(R Z7051 u118 118),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3641,(R Z7276 u118 118),(R u1 Z41 1)⟩,⟨(R Z914 u90 90),Z4811,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u102 Z1755 102),Z5448,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2633 113),Z6422,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3876,(R Z7585 u116 116),(R u15 Z318 15)⟩,⟨(R u24 Z1077 24),Z4896,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u102 Z2059 102),(R Z5577 u90 90),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u113 Z2958 113),(R (R (R Z6707 u58 58) u116 116) u122 122),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4316 u90 90),(R Z7727 u116 116),(R u15 Z530 15)⟩,⟨Z1274,Z5186,Z1274,Z1274⟩,⟨Z2212,(R Z5750 u96 96),Z2212,Z2212⟩,⟨(R u63 Z3237 63),(R (R (R Z6916 u58 58) u70 70) u122 122),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z709,(R (R Z4584 u36 36) u100 100),Z709,Z709⟩,⟨Z1479,(R (R Z5317 u36 36) u100 100),Z1479,Z1479⟩,⟨(R u102 Z2391 102),(R (R Z6027 u58 58) u122 122),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3417,(R Z7126 u118 118),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3697,(R (R Z7331 u58 58) u122 122),(R u1 Z104 1)⟩,⟨Z969,Z4831,Z969,Z969⟩,⟨Z1871,(R (R Z5470 u36 36) u100 100),Z1871,Z1871⟩,⟨(R u49 Z2707 49),Z6538,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u24 Z367 24),Z3998,(R (R (R Z7632 u58 58) u118 118) u122 122),(R u24 Z367 24)⟩,⟨Z1096,(R Z5074 u90 90),Z1096,Z1096⟩,⟨Z2108,(R (R Z5616 u36 36) u100 100),Z2108,Z2108⟩,⟨Z3071,(R Z6761 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z601 76),(R (R (R Z4384 u36 36) u90 90) u100 100),(R (R Z7765 u58 58) u122 122),(R u76 Z601 76)⟩,⟨Z1302,Z5216,Z1302,Z1302⟩,⟨Z2271,(R (R Z5775 u36 36) u100 100),Z2271,Z2271⟩,⟨(R u127 Z3259 127),(R (R (R Z6981 u58 58) u70 70) u122 122),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4684,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1506,(R (R (R Z5363 u36 36) u96 96) u100 100),Z1506,Z1506⟩,⟨Z2477,(R (R Z6094 u70 70) u118 118),Z2477,Z2477⟩,⟨Z3493,(R (R Z7169 u58 58) u122 122),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3762,(R Z7359 u116 116),(R u76 Z172 76)⟩,⟨Z985,(R Z4852 u96 96),Z985,Z985⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u118 118),Z5503,(R (R u102 (R Z1973 u70 70) 102) u118 118),(R (R u102 (R Z1973 u70 70) 102) u118 118)⟩,⟨(R u63 Z2826 63),(R (R Z6598 u58 58) u122 122),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z429,(R Z4136 u90 90),(R (R Z7681 u58 58) u122 122),Z429⟩,⟨(R Z1177 u88 88),(R Z5108 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2137,(R (R Z5670 u36 36) u100 100),Z2137,Z2137⟩,⟨Z3124,Z6824,Z3124,Z3124⟩⟩,⟨⟨(R u76 Z617 76),Z4468,(R (R Z7807 u58 58) u122 122),(R u76 Z617 76)⟩,⟨Z1371,(R (R Z5248 u36 36) u100 100),Z1371,Z1371⟩,⟨Z2328,Z5843,Z2328,Z2328⟩,⟨(R u127 Z3291 127),(R (R (R Z7021 u58 58) u70 70) u122 122),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4756,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1535,Z5400,Z1535,Z1535⟩,⟨(R u49 Z2520 49),Z6200,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3547,(R Z7200 u118 118),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,(R (R Z7247 u58 58) u122 122),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4788 u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5425 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2545 49),Z6314,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z261,Z3854,Z7470,Z261⟩,⟨Z1052,Z4883,Z1052,Z1052⟩,⟨Z2027,(R (R Z5538 u90 90) u96 96),Z2027,Z2027⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),(R Z6684 u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u76 Z486 76),Z4244,(R (R Z7711 u58 58) u122 122),(R u76 Z486 76)⟩,⟨(R u24 Z1199 24),(R (R Z5151 u36 36) u100 100),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2177,(R Z5736 u96 96),Z2177,Z2177⟩,⟨(R Z3199 u58 58),(R Z6894 u70 70),(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨Z688,(R Z4548 u96 96),(R (R Z7839 u58 58) u122 122),Z688⟩,⟨(R u76 Z1428 76),Z5295,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u102 Z2379 102),Z5982,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3357,(R (R Z7067 u58 58) u122 122),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3649,Z7283,(R u1 Z45 1)⟩,⟨Z940,(R (R Z4815 u90 90) u96 96),Z940,Z940⟩,⟨Z1765,(R (R (R Z5454 u36 36) u96 96) u100 100),Z1765,Z1765⟩,⟨(R Z2645 u116 116),(R (R Z6446 u58 58) u122 122),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u79 Z334 79),Z3881,Z7607,(R u79 Z334 79)⟩,⟨Z1083,Z4901,Z1083,Z1083⟩,⟨(R u102 Z2070 102),(R (R (R Z5598 u36 36) u96 96) u100 100),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u63 Z3025 63),(R Z6713 u70 70),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4332 u36 36) u100 100),(R (R (R Z7731 u58 58) u116 116) u122 122),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1283 u90 90),(R Z5194 u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2236,(R (R Z5762 u36 36) u100 100),Z2236,Z2236⟩,⟨(R u63 Z3247 63),(R (R (R Z6931 u58 58) u70 70) u122 122),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z718 u70 70),Z4632,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1490,(R Z5328 u90 90),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6034 u70 70),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3452,(R (R Z7136 u58 58) u122 122),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3719,Z7339,(R u65 Z118 65)⟩,⟨Z973,Z4835,Z973,Z973⟩,⟨(R Z1894 u38 38),Z5486,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2743 113),(R Z6558 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z375,(R (R Z4012 u36 36) u100 100),(R Z7641 u118 118),Z375⟩,⟨(R (R (R Z1126 u70 70) u88 88) u118 118),Z5087,(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R (R Z1126 u70 70) u88 88) u118 118)⟩,⟨Z2115,Z5650,Z2115,Z2115⟩,⟨Z3089,Z6767,Z3089,Z3089⟩⟩,⟨⟨(R u76 Z605 76),(R Z4404 u90 90),Z7771,(R u76 Z605 76)⟩,⟨(R Z1311 u58 58),(R (R Z5224 u90 90) u96 96),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2280,(R (R Z5779 u36 36) u100 100),Z2280,Z2280⟩,⟨(R u127 Z3263 127),(R Z6987 u70 70),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4704,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1510,(R Z5372 u96 96),Z1510,Z1510⟩,⟨Z2493,Z6112,Z2493,Z2493⟩,⟨Z3500,Z7176,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3773,Z7379,(R u76 Z181 76)⟩,⟨(R u24 Z989 24),(R Z4856 u96 96),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z1977,Z5507,Z1977,Z1977⟩,⟨(R u127 Z2841 127),Z6608,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4160,(R (R Z7685 u116 116) u118 118),(R u65 Z441 65)⟩,⟨(R u24 Z1183 24),(R Z5114 u90 90),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2143,(R (R (R Z5709 u36 36) u96 96) u100 100),Z2143,Z2143⟩,⟨(R u63 Z3128 63),(R (R Z6838 u58 58) u122 122),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4476 u36 36) u100 100),(R Z7812 u116 116),(R u15 Z622 15)⟩,⟨Z1388,(R Z5261 u96 96),Z1388,Z1388⟩,⟨Z2344,Z5849,Z2344,Z2344⟩,⟨(R u127 Z3296 127),(R (R Z7028 u70 70) u116 116),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4764,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1548 u90 90) u96 96),Z5406,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u113 Z2527 113),(R Z6226 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3557,Z7227,Z3557,Z3557⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29808 ok29808)
