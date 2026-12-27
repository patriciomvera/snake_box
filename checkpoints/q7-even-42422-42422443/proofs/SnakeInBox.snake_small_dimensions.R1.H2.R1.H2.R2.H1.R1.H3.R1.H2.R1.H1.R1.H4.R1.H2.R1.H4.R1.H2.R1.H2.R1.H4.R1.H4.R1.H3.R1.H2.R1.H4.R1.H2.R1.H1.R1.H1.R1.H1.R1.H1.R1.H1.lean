import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s25313 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473755) (lf 90117) (lf 90117)) (node (lf 1826967) (lf 13825065000) (lf 1826967) (lf 1826967)) (node (lf 57729259970569) (lf 1044940126843371540) (lf 57729259970569) (lf 57729259970569)) (node (lf 1657395039200723052) (lf 13556596772) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 83572548509830) (lf 1335368) (lf 83572548509830) (lf 83572548509830)) (node (lf 102816082649227) (lf 12080185396) (lf 102816082649227) (lf 102816082649227)) (node (lf 134155184259220) (lf 1098993770618060882) (lf 134155184259220) (lf 134155184259220)) (node (lf 16577880247) (lf 8707773031077955321912) (lf 16577880247) (lf 16577880247))) (node (node (lf 1319057) (lf 8264843990133075312664) (lf 1319057) (lf 1319057)) (node (lf 64324987297813) (lf 819754092523339828) (lf 64324987297813) (lf 64324987297813)) (node (lf 1585320401457348640) (lf 8707773004689676255240) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 974959) (lf 134155183489116) (lf 974959) (lf 974959))) (node (node (lf 101715094446217) (lf 1134992876326158364) (lf 101715094446217) (lf 101715094446217)) (node (lf 138001260109979) (lf 1117015860944044104) (lf 138001260109979) (lf 138001260109979)) (node (lf 62129453998121) (lf 8707908114877520871436) (lf 62129453998121) (lf 62129453998121)) (lf 3522841))) (node (node (node (lf 1597579) (lf 3178857) (lf 1597579) (lf 1597579)) (node (lf 10805780625) (lf 100059853537320) (lf 10805780625) (lf 10805780625)) (node (lf 59928551710789) (lf 14966636582) (lf 59928551710789) (lf 59928551710789)) (node (lf 8255348851) (lf 101166210285606) (lf 8255348851) (lf 8255348851))) (node (node (lf 13624500363) (lf 83572547584016) (lf 13624500363) (lf 13624500363)) (node (lf 16040452263) (lf 12482773050) (lf 16040452263) (lf 16040452263)) (node (lf 67626072694811) (lf 630578718649188360) (lf 67626072694811) (lf 67626072694811)) (node (lf 136905641238713) (lf 990900775847247932) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 29139004497941) (lf 98966247473176) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107957911) (lf 981883680853688372) (lf 101717107957911) (lf 101717107957911)) (node (lf 1990885) (lf 945832893064970252) (lf 1990885) (lf 1990885)) (lf 2105473)) (node (node (lf 14698127515) (lf 6715425576528734748700) (lf 14698127515) (lf 14698127515)) (node (lf 68723570810909) (lf 1135039055815114828) (lf 68723570810909) (lf 68723570810909)) (node (lf 7449960491) (lf 990873288056471572) (lf 7449960491) (lf 7449960491)) (lf 3162411))) (node (node (node (lf 13221601413) (lf 3309941) (lf 13221601413) (lf 13221601413)) (node (lf 1368103) (lf 5100863528) (lf 1368103) (lf 1368103)) (node (lf 16040714439) (lf 12348547128) (lf 16040714439) (lf 16040714439)) (node (lf 66528306159669) (lf 7305793452179133595690) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 85771571798148) (lf 95667175669776) (lf 85771571798148) (lf 85771571798148)) (node (lf 63225878437907) (lf 622664) (lf 63225878437907) (lf 63225878437907)) (node (lf 1810525) (lf 891787497707962376) (lf 1810525) (lf 1810525)) (node (lf 16846315739) (lf 8707755023276515573828) (lf 16846315739) (lf 16846315739))) (node (node (lf 99516339626117) (lf 810731500911099928) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953558553) (lf 1008908577555349562) (lf 35737953558553) (lf 35737953558553)) (node (lf 7852630117) (lf 101164465455116) (lf 7852630117) (lf 7852630117)) (lf 17248952545)) (node (node (lf 85837127663781805736280076) (lf 85766739329052) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 565315) (lf 882810539452432392) (lf 565315) (lf 565315)) (node (lf 13429788193594314408036) (lf 990883183660941348) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3375425))) (node (node (node (lf 13356032135) (lf 3359103) (lf 13356032135) (lf 13356032135)) (node (lf 57727112241189) (lf 1135024762163740712) (lf 57727112241189) (lf 57727112241189)) (node (lf 16309215443) (lf 14966882372) (lf 16309215443) (lf 16309215443)) (node (lf 136905641205941) (lf 120958225186866) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 7600842263877932630150) (lf 1116971880478670864) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64325255864371) (lf 131955220676686) (lf 64325255864371) (lf 64325255864371)) (node (lf 139103053766813) (lf 101164197019656) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067245805) (lf 129755660517446) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12282159239) (lf 1116976278525280280) (lf 12282159239) (lf 12282159239)) (node (lf 136901614297269) (lf 136347495530560) (lf 136901614297269) (lf 136901614297269)) (node (lf 6912794663) (lf 8707745985290935238668) (lf 6912794663) (lf 6912794663)) (lf 3260685)) (node (node (lf 516129) (lf 1116978477548535836) (lf 516129) (lf 516129)) (node (lf 47834058006599) (lf 1004410478438940684) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584211023) (lf 107756703416356) (lf 7584211023) (lf 7584211023)) (lf 3424585)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375457) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2214830097) (lf 16107044904) (lf 2214830097) (lf 2214830097)) (node (lf 50033081294923) (lf 105015708942372) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194349) (lf 15570108452) (lf 16175194349) (lf 16175194349))) (node (node (lf 5033271307) (lf 14362632278) (lf 5033271307) (lf 5033271307)) (node (lf 1053944579064422562) (lf 123157382692916) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1761367) (lf 15571083368) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 129754720993336) (lf 2039929) (lf 2039929))) (node (node (lf 3422773267) (lf 819738698689347608) (lf 3422773267) (lf 3422773267)) (node (lf 134702322573461) (lf 837768491569725492) (lf 134702322573461) (lf 134702322573461)) (node (lf 17248821469) (lf 134149546344456) (lf 17248821469) (lf 17248821469)) (node (lf 2105583) (lf 8707908158857985982556) (lf 2105583) (lf 2105583))) (node (node (lf 828750302635278484) (lf 102265050841116) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1126004372998078618) (lf 981897974504865868) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 108807751456828358694338600) (lf 81367887282196) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3522845))) (node (node (node (lf 2483101701) (lf 3244397) (lf 2483101701) (lf 2483101701)) (node (lf 319523) (lf 1135007169977434152) (lf 319523) (lf 319523)) (node (lf 59928551710733) (lf 945860936517435434) (lf 59928551710733) (lf 59928551710733)) (node (lf 8255332403) (lf 909818389160493094) (lf 8255332403) (lf 8255332403))) (node (node (lf 9887580933094851559428) (lf 702640709391581200) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1425552) (lf 131953878499386) (lf 1425552) (lf 1425552)) (node (lf 121510733439179) (lf 76974940848136) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153058410315284664) (lf 1044946171204288572) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10182836931263069331460) (lf 10201137176) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 100617327796375) (lf 9298167918430513791028) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990887) (lf 1062926485121433612) (lf 1990887) (lf 1990887)) (lf 8658067521)) (node (node (lf 14698111115) (lf 7600869292068403839004) (lf 14698111115) (lf 14698111115)) (node (lf 532543) (lf 105012488036360) (lf 532543) (lf 532543)) (node (lf 16846266603) (lf 8560172037099036901396) (lf 16846266603) (lf 16846266603)) (lf 3506479))) (node (node (node (lf 1006706695) (lf 3408249) (lf 1006706695) (lf 1006706695)) (node (lf 88858040197222780681601030) (lf 136347495497768) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15101190289) (lf 990896933730746424) (lf 15101190289) (lf 15101190289)) (node (lf 112434676557187077582389300) (lf 828760191998033970) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 5301739535) (lf 9664299024) (lf 5301739535) (lf 5301739535)) (node (lf 102816619602099) (lf 15033172040) (lf 102816619602099) (lf 102816619602099)) (node (lf 68725718605901) (lf 1062924286098178056) (lf 68725718605901) (lf 68725718605901)) (node (lf 16846119099) (lf 8707773037675025088580) (lf 16846119099) (lf 16846119099))) (node (node (lf 1237015) (lf 9150404799263056248856) (lf 1237015) (lf 1237015)) (node (lf 66524279136281) (lf 1135009369000869946) (lf 66524279136281) (lf 66524279136281)) (node (lf 7852564517) (lf 882782497342455820) (lf 7852564517) (lf 7852564517)) (lf 3219847)) (node (node (lf 88521223348365) (lf 1116978477548437532) (lf 88521223348365) (lf 88521223348365)) (node (lf 1614019) (lf 12818907144) (lf 1614019) (lf 1614019)) (node (lf 13429788193594314358860) (lf 97860561813540) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3506497))) (node (node (node (lf 22541666230281) (lf 10939924496) (lf 22541666230281) (lf 22541666230281)) (node (lf 31338833158153) (lf 1117015860944044072) (lf 31338833158153) (lf 31338833158153)) (node (lf 14832787653) (lf 1062972120760156228) (lf 14832787653) (lf 14832787653)) (node (lf 16980549813) (lf 9003056040948131495986) (lf 16980549813) (lf 16980549813))) (node (node (lf 1224996691971784716) (lf 1008885487811231760) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 29140480991253) (lf 131956025983066) (lf 29140480991253) (lf 29140480991253)) (node (lf 16980353181) (lf 9127297032) (lf 16980353181) (lf 16980353181)) (node (lf 141304224653533) (lf 127556905664586) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 31338296188949) (lf 810733698323644444) (lf 31338296188949) (lf 31338296188949)) (node (lf 136351858475188) (lf 1117024657037197376) (lf 136351858475188) (lf 136351858475188)) (node (lf 15638257831) (lf 111060070252556) (lf 15638257831) (lf 15638257831)) (lf 3440913)) (node (node (lf 86441664369572614215221262) (lf 8265123215508996046876) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 98531217785703672605851654) (lf 12818939916) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175194343) (lf 127550328635428) (lf 16175194343) (lf 16175194343)) (lf 3408207)))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 1335429) (lf 1335429)) (node (lf 4362346521) (lf 98960341893160) (lf 4362346521) (lf 4362346521)) (node (lf 99740291233316286277107722) (lf 115461539381284) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175177961) (lf 1098999263142838308) (lf 16175177961) (lf 16175177961))) (node (node (lf 9597722763) (lf 16644333688) (lf 9597722763) (lf 9597722763)) (node (lf 1433647) (lf 102266795671606) (lf 1433647) (lf 1433647)) (node (lf 118211661586583) (lf 1098999268176199772) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872496543863466164280) (lf 8707908139066776682552) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12013707411) (lf 927825091356852248) (lf 12013707411) (lf 12013707411)) (node (lf 134152768102548) (lf 98961147297844) (lf 134152768102548) (lf 134152768102548)) (node (lf 942181) (lf 6124985642184786214924) (lf 942181) (lf 942181)) (lf 2056431)) (node (node (lf 1269787) (lf 113260167282716) (lf 1269787) (lf 1269787)) (node (lf 35738222026781) (lf 981902372551442508) (lf 35738222026781) (lf 35738222026781)) (node (lf 1117024664621465828) (lf 801722101559345172) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3178789))) (node (node (node (lf 4630618117) (lf 3408241) (lf 4630618117) (lf 4630618117)) (node (lf 1400995) (lf 4832362536) (lf 1400995) (lf 1400995)) (node (lf 59929625468941) (lf 882810542271004722) (lf 59929625468941) (lf 59929625468941)) (node (lf 16443662547) (lf 7305793449980110340134) (lf 16443662547) (lf 16443662547))) (node (node (lf 9887797112474236461060) (lf 702640711807500304) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 16107552912) (lf 622656) (lf 16107552912) (lf 16107552912)) (node (lf 138003407855819) (lf 666607515668217864) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056315) (lf 15570108476) (lf 2056315) (lf 2056315))) (node (node (lf 99516339626131) (lf 119856968712216) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653869361651826838) (lf 100060658925622) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1925283) (lf 7748380185467472363532) (lf 1925283) (lf 1925283)) (lf 8657969249)) (node (node (lf 33537051025429) (lf 9297969746852769595420) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564859) (lf 1564767) (lf 1564859) (lf 1564859)) (node (lf 16040943787) (lf 120956211920916) (lf 16040943787) (lf 16040943787)) (lf 3424565))) (node (node (node (lf 9597689991) (lf 3506553) (lf 9597689991) (lf 9597689991)) (node (lf 127005875364007) (lf 119852807847976) (lf 127005875364007) (lf 127005875364007)) (node (lf 15034073232) (lf 1564732) (lf 15034073232) (lf 15034073232)) (node (lf 16712114419) (lf 909824986230259762) (lf 16712114419) (lf 16712114419))) (node (node (lf 9731956871) (lf 131951059927056) (lf 9731956871) (lf 9731956871)) (node (lf 8929061901273753084066) (lf 13825065036) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 53332555702301) (lf 8117315064743311228936) (lf 53332555702301) (lf 53332555702301)) (node (lf 68727329366077) (lf 129755526299716) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3691175955) (lf 1008889885857677336) (lf 3691175955) (lf 3691175955)) (node (lf 31339638497305) (lf 5100863552) (lf 31339638497305) (lf 31339638497305)) (node (lf 15638241477) (lf 1044912086343712780) (lf 15638241477) (lf 15638241477)) (lf 3416479)) (node (node (lf 720662262378037388) (lf 981870486714122268) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1613893) (lf 1062954524547579912) (lf 1613893) (lf 1613893)) (node (lf 1135039063399416036) (lf 1062947375842476068) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3195205))) (node (node (node (lf 79790579942186610048679940) (lf 10940022812) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10920940896786378440712) (lf 102266258800686) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 14161584277) (lf 1062958376529264710) (lf 14161584277) (lf 14161584277)) (node (lf 8121147479) (lf 7453367412465659838520) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731956873) (lf 1008885487811264528) (lf 9731956873) (lf 9731956873)) (node (lf 33538930286613) (lf 138553498501216) (lf 33538930286613) (lf 33538930286613)) (node (lf 778331) (lf 1098953083654209544) (lf 778331) (lf 778331)) (node (lf 1153060609606975708) (lf 8707854105766852788298) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10330428896601853558792) (lf 85766739132444) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1531963) (lf 119852807848008) (lf 1531963) (lf 1531963)) (node (lf 16577781927) (lf 9002920912068589207564) (lf 16577781927) (lf 16577781927)) (lf 3277077)) (node (node (lf 1564833) (lf 9298275991627431346204) (lf 1564833) (lf 1564833)) (node (lf 1035945575865442498) (lf 1062972117002059788) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040943791) (lf 909834881834975268) (lf 16040943791) (lf 16040943791)) (lf 3539279)))) (node (node (node (node (lf 1335431) (lf 3195235) (lf 1335431) (lf 1335431)) (node (lf 6510092321) (lf 981883680853491752) (lf 6510092321) (lf 6510092321)) (node (lf 1053955576127045770) (lf 127556167467044) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 17248952553) (lf 765703200144965670) (lf 17248952553) (lf 17248952553))) (node (node (lf 11476787339) (lf 138546787221539) (lf 11476787339) (lf 11476787339)) (node (lf 11142328850567594819598) (lf 123157516910646) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1108007568553853078) (lf 5460866824533992112136) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905775554745) (lf 1044942872669356092) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12013756563) (lf 1080947480969150488) (lf 12013756563) (lf 12013756563)) (node (lf 65424633258023) (lf 98961147363380) (lf 65424633258023) (lf 65424633258023)) (node (lf 942115) (lf 828739301008506892) (lf 942115) (lf 942115)) (lf 2023647)) (node (node (lf 6107389979) (lf 131951865233436) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860061) (lf 1117012562409111628) (lf 68723570860061) (lf 68723570860061)) (node (lf 136355549880548) (lf 828743699323617300) (lf 136355549880548) (lf 136355549880548)) (lf 3309861))) (node (node (node (lf 9463472261) (lf 3506545) (lf 9463472261) (lf 9463472261)) (node (lf 10773348927599102173218) (lf 119852807749672) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 12322920488879339913230) (lf 1062954527366152242) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846315731) (lf 127554489745446) (lf 16846315731) (lf 16846315731))) (node (node (lf 702640716170477700) (lf 79169132494864) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 63225610018867) (lf 15033172032) (lf 63225610018867) (lf 63225610018867)) (node (lf 8191345281055680184474) (lf 8559955857719852957704) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599027) (lf 1098999263142838332) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537345173) (lf 138548666662936) (lf 10537345173) (lf 10537345173)) (node (lf 31339772813353) (lf 1116992771199664182) (lf 31339772813353) (lf 31339772813353)) (node (lf 7315726437) (lf 9002812825677532119052) (lf 7315726437) (lf 7315726437)) (lf 17249050865)) (node (node (lf 51129237020685) (lf 837755297698627612) (lf 51129237020685) (lf 51129237020685)) (node (lf 11806492703664705601592) (lf 105012487553032) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 9224444023324234301610) (lf 801731996492808228) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3391803))) (node (node (node (lf 11208351879) (lf 3391869) (lf 11208351879) (lf 11208351879)) (node (lf 1035927981061849222) (lf 1117005965339246632) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1728595) (lf 909834889686761540) (lf 1728595) (lf 1728595)) (node (lf 139104933028069) (lf 107764085456946) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13892706443) (lf 819734301314039824) (lf 13892706443) (lf 13892706443)) (node (lf 1482805) (lf 16107044940) (lf 1482805) (lf 1482805)) (node (lf 139103322218715) (lf 93467615510536) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792889672658419772) (lf 9003074065242245660740) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12282175639) (lf 1008889885857742872) (lf 12282175639) (lf 12282175639)) (node (lf 66524816023593) (lf 138546787188800) (lf 66524816023593) (lf 66524816023593)) (node (lf 1099008067021611204) (lf 7453367388276404027404) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3326217)) (node (node (lf 990878240020267148) (lf 927827290380402716) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11953940561512599404548) (lf 860285394758287372) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 138554573168868) (lf 12348489764) (lf 138554573168868) (lf 138554573168868)) (lf 3162439))) (node (node (node (lf 84122371432581) (lf 12080930868) (lf 84122371432581) (lf 84122371432581)) (node (lf 10994520702000933650442) (lf 123156980039726) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 16443482261) (lf 1062972121162809418) (lf 16443482261) (lf 16443482261)) (node (lf 16712130791) (lf 8707746009480191049784) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805715085) (lf 6641530511643681980440) (lf 10805715085) (lf 10805715085)) (node (lf 64325255864341) (lf 6862999539014284247086) (lf 64325255864341) (lf 64325255864341)) (node (lf 1827035) (lf 108860778528776) (lf 1827035) (lf 1827035)) (node (lf 1056887) (lf 127557442535506) (lf 1056887) (lf 1056887))) (node (node (lf 101715094462613) (lf 981870486713860124) (lf 101715094462613) (lf 101715094462613)) (node (lf 94905178124558541550665754) (lf 1117005965339246664) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 62129454227529) (lf 129751768203276) (lf 62129454227529) (lf 62129454227529)) (lf 3408153)) (node (node (lf 1564827) (lf 12482723880) (lf 1564827) (lf 1564827)) (node (lf 8486466157489704943750) (lf 105013293056020) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1974385) (lf 1062957271447273508) (lf 1974385) (lf 1974385)) (lf 3359063))))) (node (node (node (node (node (lf 155653) (lf 3490139) (lf 155653) (lf 155653)) (node (lf 1564815) (lf 14362001448) (lf 1564815) (lf 1564815)) (node (lf 1477220814650114056) (lf 1098983322371915796) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1657395039200723048) (lf 990902974870536228) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 83572548509828) (lf 1597512) (lf 83572548509828) (lf 83572548509828)) (node (lf 129205167055019) (lf 12080218164) (lf 129205167055019) (lf 129205167055019)) (node (lf 134154513055892) (lf 14765514844) (lf 134154513055892) (lf 134154513055892)) (node (lf 16577781975) (lf 115461069619256) (lf 16577781975) (lf 16577781975))) (node (node (lf 1204243) (lf 9150287705672744402968) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593337364) (lf 9150404814656219037748) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12987084341976450695200) (lf 120955406614536) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 115457138689183988937637950) (lf 129757942218856) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 101715631349897) (lf 95667980976156) (lf 101715631349897) (lf 101715631349897)) (node (lf 138001260044443) (lf 1135030259721961544) (lf 138001260044443) (lf 138001260044443)) (node (lf 66527500509225) (lf 9003074034455920082956) (lf 66527500509225) (lf 66527500509225)) (lf 3375389))) (node (node (node (lf 7158066364012550996100) (lf 3211625) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15100813465) (lf 100060390408232) (lf 15100813465) (lf 15100813465)) (node (lf 42336231399437) (lf 860288695306485802) (lf 42336231399437) (lf 42336231399437)) (node (lf 7852679251) (lf 8117396146029278461990) (lf 7852679251) (lf 7852679251))) (node (node (lf 7453250302387237781643) (lf 684626312492679184) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 12482838586) (lf 96218744414351) (lf 96218744414351)) (node (lf 104576584825608357357961290) (lf 7231754255613330292744) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 141303956185273) (lf 1062958370958917692) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10182836931263069331474) (lf 100065759117336) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 135802102669491) (lf 1008905279020564532) (lf 135802102669491) (lf 135802102669491)) (node (lf 1876163) (lf 9395535884) (lf 1876163) (lf 1876163)) (lf 8658067577)) (node (node (lf 12550627475) (lf 810733699129049116) (lf 12550627475) (lf 12550627475)) (node (lf 11658900736126696767540) (lf 1135043453861691468) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 8255266859) (lf 1098959680723976212) (lf 8255266859) (lf 8255266859)) (lf 3244331))) (node (node (node (lf 13221666949) (lf 3342709) (lf 13221666949) (lf 13221666949)) (node (lf 30239724216359) (lf 113254932742184) (lf 30239724216359) (lf 30239724216359)) (node (lf 13893165199) (lf 12819300408) (lf 13893165199) (lf 13893165199)) (node (lf 68727329415221) (lf 8560172049193664806954) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1171471) (lf 100065222246416) (lf 1171471) (lf 1171471)) (node (lf 92487031319406406334308386) (lf 13825065032) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 53332555817037) (lf 9127100424) (lf 53332555817037) (lf 53332555817037)) (node (lf 16846315707) (lf 111063828348996) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537312389) (lf 8264952076524132401176) (lf 10537312389) (lf 10537312389)) (node (lf 66524816023607) (lf 1080966172667019322) (lf 66524816023607) (lf 66524816023607)) (node (lf 7315693637) (lf 8117396131735627300876) (lf 7315693637) (lf 7315693637)) (lf 1157563659344281824)) (node (node (lf 85837127663781805736230924) (lf 85767007764508) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 581699) (lf 891817738707189768) (lf 581699) (lf 581699)) (node (lf 13429734148749317144652) (lf 1062940778772611108) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3408193))) (node (node (node (lf 7305658333200028598407) (lf 3383707) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31338833174537) (lf 1080983764853276712) (lf 31338833174537) (lf 31338833174537)) (node (lf 14430134419) (lf 990899682979577924) (lf 14430134419) (lf 14430134419)) (node (lf 16712114357) (lf 127555295051826) (lf 16712114357) (lf 16712114357))) (node (node (lf 1187857) (lf 79169938063376) (lf 1187857) (lf 1187857)) (node (lf 33538661834789) (lf 123159664394326) (lf 33538661834789) (lf 33538661834789)) (node (lf 16980386013) (lf 8117396129536604045320) (lf 16980386013) (lf 16980386013)) (node (lf 139105067245789) (lf 134153707094086) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14429642887) (lf 1134990677303197720) (lf 14429642887) (lf 14429642887)) (node (lf 136901614297241) (lf 138546787221568) (lf 136901614297241) (lf 136901614297241)) (node (lf 16040927463) (lf 9002893890470824935436) (lf 16040927463) (lf 16040927463)) (lf 3293453)) (node (node (lf 221207) (lf 1134992876326453276) (lf 221207) (lf 221207)) (node (lf 56630151028807) (lf 909832137485139980) (lf 56630151028807) (lf 56630151028807)) (node (lf 7584210991) (lf 111055640952868) (lf 7584210991) (lf 7584210991)) (lf 3457353)))) (node (node (node (node (lf 1106053) (lf 3408225) (lf 1106053) (lf 1106053)) (node (lf 4362346525) (lf 16643981352) (lf 4362346525) (lf 4362346525)) (node (lf 58829979623499) (lf 107764957872164) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175194345) (lf 15838576676) (lf 16175194345) (lf 16175194345))) (node (node (lf 5033287691) (lf 14631067738) (lf 5033287691) (lf 5033287691)) (node (lf 1053937981793255562) (lf 131953475846196) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12618104422856248672278) (lf 15839256684) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 66528306077753) (lf 134152767569976) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5570453523) (lf 83567179005976) (lf 5570453523) (lf 5570453523)) (node (lf 134702591025301) (lf 8264979113515059462196) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101304993) (lf 8560280116893024223240) (lf 15101304993) (lf 15101304993)) (lf 2105567)) (node (node (lf 828746454143238280) (lf 10469507100) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1126004372998013082) (lf 1008919572671742028) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 136905372803303) (lf 9932406804) (lf 136905372803303) (lf 136905372803303)) (lf 3359007))) (node (node (node (lf 4630585349) (lf 3342701) (lf 4630585349) (lf 4630585349)) (node (lf 352291) (lf 102258876825640) (lf 352291) (lf 352291)) (node (lf 59929625468997) (lf 12819185706) (lf 59929625468997) (lf 59929625468997)) (node (lf 7718199347) (lf 11140562982) (lf 7718199347) (lf 7718199347))) (node (node (lf 9887797105876965343236) (lf 85771570872336) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1966254) (lf 136351925076026) (lf 1966254) (lf 1966254)) (node (lf 138003542139091) (lf 8117197971152999383048) (lf 138003542139091) (lf 138003542139091)) (node (lf 1121531563521933496) (lf 1062960569982206012) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 86321931657363) (lf 10201169944) (lf 86321931657363) (lf 86321931657363)) (node (lf 7010591510958326464662) (lf 837769590544482358) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1892547) (lf 6789149493632830849036) (lf 1892547) (lf 1892547)) (lf 8658034801)) (node (node (lf 14698373275) (lf 8043591149838238384156) (lf 14698373275) (lf 14698373275)) (node (lf 516155) (lf 105012756471820) (lf 516155) (lf 516155)) (node (lf 15906726091) (lf 108861583835156) (lf 15906726091) (lf 15906726091)) (lf 3522863))) (node (node (node (lf 2617319431) (lf 3424633) (lf 2617319431) (lf 2617319431)) (node (lf 88859811084653856798556166) (lf 138546787188776) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16174932113) (lf 1044940129259290680) (lf 16174932113) (lf 16174932113)) (node (lf 13724918087124272316468) (lf 101167015591986) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 3154239499) (lf 113259361976336) (lf 3154239499) (lf 3154239499)) (node (lf 100617462112403) (lf 16107044936) (lf 100617462112403) (lf 100617462112403)) (node (lf 51133398229021) (lf 1098953083654012936) (lf 51133398229021) (lf 51133398229021)) (node (lf 9298289549712696230074) (lf 9002920942854914785348) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1677910023) (lf 9297978751853001097240) (lf 1677910023) (lf 1677910023)) (node (lf 35737953542185) (lf 9298167921729048674362) (lf 35737953542185) (lf 35737953542185)) (node (lf 6778560549) (lf 909804095509331980) (lf 6778560549) (lf 6778560549)) (lf 3252619)) (node (node (lf 121506840682645) (lf 1134992876326354972) (lf 121506840682645) (lf 121506840682645)) (node (lf 1630403) (lf 14966390792) (lf 1630403) (lf 1630403)) (node (lf 139104396091627) (lf 11945787428) (lf 139104396091627) (lf 139104396091627)) (lf 3522881))) (node (node (node (lf 40133852274697) (lf 10939990040) (lf 40133852274697) (lf 40133852274697)) (node (lf 57728185999397) (lf 1135030259721961512) (lf 57728185999397) (lf 57728185999397)) (node (lf 16443482323) (lf 1098986074036666436) (lf 16443482323) (lf 16443482323)) (node (lf 16443547829) (lf 12348522552) (lf 16443547829) (lf 16443547829))) (node (node (lf 1224996691971784712) (lf 1116971880478736400) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 64324987412517) (lf 138553095848026) (lf 64324987412517) (lf 64324987412517)) (node (lf 1135030266232520860) (lf 990866690986704904) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139104664527069) (lf 129755928952906) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 31337759285257) (lf 819740897712603164) (lf 31337759285257) (lf 31337759285257)) (node (lf 1116994424628740248) (lf 1135039055815114816) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 16040911047) (lf 8117477196528920117260) (lf 16040911047) (lf 16040911047)) (lf 3457297)) (node (node (lf 1319067) (lf 9298167905236374257692) (lf 1319067) (lf 1319067)) (node (lf 98531217821732469624815622) (lf 990896930777956364) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175194319) (lf 129749620326436) (lf 16175194319) (lf 16175194319)) (lf 3440975)))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 1597573) (lf 1597573)) (node (lf 6509830169) (lf 98960878764072) (lf 6509830169) (lf 6509830169)) (node (lf 129207314800843) (lf 1564708) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175177961) (lf 1062977062656868388) (lf 16175177961) (lf 16175177961))) (node (node (lf 10403029131) (lf 16644595832) (lf 10403029131) (lf 10403029131)) (node (lf 25841409253391) (lf 12214337590) (lf 25841409253391) (lf 25841409253391)) (node (lf 1108007568553951430) (lf 1062977068226936936) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 13872528070710259417144) (lf 909834881834975292) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14161191059) (lf 963853888912687128) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 1008905279020466228) (lf 1499191) (lf 1499191)) (node (lf 942183) (lf 81373255860236) (lf 942183) (lf 942183)) (lf 2056415)) (node (node (lf 3959660571) (lf 117658213859356) (lf 3959660571) (lf 3959660571)) (node (lf 68723839311931) (lf 1117010363385823308) (lf 68723839311931) (lf 68723839311931)) (node (lf 131957033582820) (lf 97866467393556) (lf 131957033582820) (lf 131957033582820)) (lf 3195173))) (node (node (node (lf 2483200005) (lf 3441009) (lf 2483200005) (lf 2483200005)) (node (lf 1466531) (lf 5100797992) (lf 1466531) (lf 1466531)) (node (lf 1695823) (lf 891817741525762098) (lf 1695823) (lf 1695823)) (node (lf 16443662515) (lf 107763280150566) (lf 16443662515) (lf 16443662515))) (node (node (lf 86321394720907) (lf 8264843985735028801552) (lf 86321394720907) (lf 86321394720907)) (node (lf 1966224) (lf 13825065024) (lf 1966224) (lf 1966224)) (node (lf 120410684874907) (lf 7231790284410349322248) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615707) (lf 16375513148) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537312403) (lf 123155503644696) (lf 10537312403) (lf 10537312403)) (node (lf 9076653868811560468630) (lf 1116992771199598646) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990819) (lf 8560036924712169029644) (lf 1990819) (lf 1990819)) (lf 8657969217)) (node (node (lf 33537319477269) (lf 819740898383806492) (lf 33537319477269) (lf 33537319477269)) (node (lf 1564855) (lf 134153237332063) (lf 1564855) (lf 1564855)) (node (lf 16846250187) (lf 127553281785876) (lf 16846250187) (lf 16846250187)) (lf 3359031))) (node (node (node (lf 10134560903) (lf 3539321) (lf 10134560903) (lf 10134560903)) (node (lf 819750800901554310) (lf 123151745384488) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16107815056) (lf 1826876) (lf 16107815056) (lf 16107815056)) (node (lf 136905641320629) (lf 11945869362) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 11745239183) (lf 136349106503696) (lf 11745239183) (lf 11745239183)) (node (lf 8929043885775664726162) (lf 14362001484) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 68725987057693) (lf 8707610875103090622472) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727329235005) (lf 8560280149878373056580) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5838921751) (lf 1116976278525181976) (lf 5838921751) (lf 5838921751)) (node (lf 66524279119913) (lf 123151745351744) (lf 66524279119913) (lf 66524279119913)) (node (lf 16443613413) (lf 1062926485121630220) (lf 16443613413) (lf 16443613413)) (lf 3383707)) (node (node (lf 8117288054694580748428) (lf 1008892084880998428) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11953940561512800755778) (lf 1098983321566609416) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 131957302051044) (lf 1098976173398310948) (lf 131957302051044) (lf 131957302051044)) (lf 3227973))) (node (node (node (lf 79791760605864921497911300) (lf 10469531676) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10920940896786378424328) (lf 11677466670) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 16443400341) (lf 1098987173548294214) (lf 16443400341) (lf 16443400341)) (node (lf 8121147447) (lf 107764488110136) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187983) (lf 1116971880478769168) (lf 1187983) (lf 1187983)) (node (lf 64325524332597) (lf 136355548954736) (lf 64325524332597) (lf 64325524332597)) (node (lf 778327) (lf 7453367386077380771848) (lf 778327) (lf 778327)) (node (lf 1153060609606910172) (lf 8707908148962381332554) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 10330428900450345598984) (lf 85767007567900) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 33539064487979) (lf 123151745384520) (lf 33539064487979) (lf 33539064487979)) (node (lf 15503777959) (lf 8560235083095773691916) (lf 15503777959) (lf 15503777959)) (lf 3293461)) (node (node (lf 1826977) (lf 11677319208) (lf 1826977) (lf 1826977)) (node (lf 963883583311200390) (lf 1098983321835044876) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040911055) (lf 13153894436) (lf 16040911055) (lf 16040911055)) (lf 3162451)))) (node (node (node (node (lf 1597575) (lf 3228003) (lf 1597575) (lf 1597575)) (node (lf 10805813401) (lf 1008905279020367912) (lf 10805813401) (lf 10805813401)) (node (lf 1053962173196812426) (lf 129755190755364) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1974505) (lf 801731997163995174) (lf 1974505) (lf 1974505))) (node (node (lf 13624270987) (lf 138546787221571) (lf 13624270987) (lf 13624270987)) (node (lf 11745452199) (lf 131953610063926) (lf 11745452199) (lf 11745452199)) (node (lf 1794139) (lf 630578717038575624) (lf 1794139) (lf 1794139)) (node (lf 136905775456441) (lf 1062957271447273532) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14161240211) (lf 1116976278524985368) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407855638) (lf 1008905279020531764) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 106994141370981130044981282) (lf 76969840771084) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 2023615)) (node (node (lf 10537361555) (lf 136349911810076) (lf 10537361555) (lf 10537361555)) (node (lf 35738221977629) (lf 1135026961187029068) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925227) (lf 101165002326036) (lf 1925227) (lf 1925227)) (lf 3326245))) (node (node (node (lf 10000343173) (lf 3539313) (lf 10000343173) (lf 10000343173)) (node (lf 10773348921001831055364) (lf 131948912050216) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13893198023) (lf 1098983324385181746) (lf 13893198023) (lf 13893198023)) (node (lf 16846315699) (lf 8560280133385698639910) (lf 16846315699) (lf 16846315699))) (node (node (lf 79174300680324) (lf 79169937801232) (lf 79174300680324) (lf 79174300680324)) (node (lf 63225878454323) (lf 16107044928) (lf 63225878454323) (lf 63225878454323)) (node (lf 9224371956933029675162) (lf 801715503818375176) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599019) (lf 1062977062656868412) (lf 16980599019) (lf 16980599019))) (node (node (lf 99516071190661) (lf 6715425574329711493144) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772813337) (lf 1116992771199696950) (lf 31339772813337) (lf 31339772813337)) (node (lf 7852597349) (lf 7231952416195958210572) (lf 7852597349) (lf 7852597349)) (lf 17249050849)) (node (node (lf 51131384569877) (lf 8264979100320919928860) (lf 51131384569877) (lf 51131384569877)) (node (lf 96718788228421268288241696) (lf 860280996443275272) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1941613) (lf 91263491948580) (lf 1941613) (lf 1941613)) (lf 3522875))) (node (node (node (lf 13355835527) (lf 3416479) (lf 13355835527) (lf 13355835527)) (node (lf 8486322024707295297670) (lf 1135020364117164072) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12470512451469747699730) (lf 1004413780731969604) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16980582645) (lf 9002893911361545863218) (lf 16980582645) (lf 16980582645))) (node (node (lf 11745222791) (lf 9150404794865009737744) (lf 11745222791) (lf 11745222791)) (node (lf 33538930286643) (lf 16643981388) (lf 33538930286643) (lf 33538930286643)) (node (lf 123709890977949) (lf 8560054936911655288840) (lf 123709890977949) (lf 123709890977949)) (node (lf 114852675792889672658288700) (lf 111063962566726) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14429659287) (lf 1116976278525247512) (lf 14429659287) (lf 14429659287)) (node (lf 66524816023577) (lf 119852807848000) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892455) (lf 107761535320076) (lf 1892455) (lf 1892455)) (lf 3178765)) (node (node (lf 990879889489035404) (lf 963856087936237596) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15369543813) (lf 860288693293219852) (lf 15369543813) (lf 15369543813)) (node (lf 1957999) (lf 990893079265738788) (lf 1957999) (lf 1957999)) (lf 3211591))) (node (node (node (lf 684626317392527492) (lf 12215148598) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10994736881380318601250) (lf 100067638165556) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 16443285653) (lf 1098989372571549770) (lf 16443285653) (lf 16443285653)) (node (lf 16712130775) (lf 108863999754296) (lf 16712130775) (lf 16712130775))) (node (node (lf 1187981) (lf 702645109048705048) (lf 1187981) (lf 1187981)) (node (lf 33538661720085) (lf 810743594733699118) (lf 33538661720085) (lf 33538661720085)) (node (lf 1827031) (lf 8707754990291166740488) (lf 1827031) (lf 1827031)) (node (lf 1056879) (lf 129756465823826) (lf 1056879) (lf 1056879))) (node (node (lf 101715094462601) (lf 1008892084880736284) (lf 101715094462601) (lf 101715094462601)) (node (lf 94905178124558541550600218) (lf 1008926169741606984) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66527500738601) (lf 134149814779916) (lf 66527500738601) (lf 66527500738601)) (lf 3424537)) (node (node (lf 1826971) (lf 524328) (lf 1826971) (lf 1826971)) (node (lf 57729259987013) (lf 882810540257738772) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129856946281) (lf 1098986069003108388) (lf 62129856946281) (lf 62129856946281)) (lf 3424599))))) (node (node (node (node (node (lf 286725) (lf 3539291) (lf 286725) (lf 286725)) (node (lf 8191210140627507527822) (lf 14630469672) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1477237857281687560) (lf 105014769303588) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 1657395039200706664) (lf 1062960569982205988) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1138699) (lf 1335372) (lf 1138699) (lf 1138699)) (node (lf 129204361715851) (lf 113261777895476) (lf 129204361715851) (lf 129204361715851)) (node (lf 1098999269451923604) (lf 14967079004) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16577781943) (lf 120958627840056) (lf 16577781943) (lf 16577781943))) (node (node (lf 3422724115) (lf 9297861658262689251352) (lf 3422724115) (lf 3422724115)) (node (lf 101716973740181) (lf 9297978767246163886132) (lf 101716973740181) (lf 101716973740181)) (node (lf 12987084341976450695200) (lf 127552476479496) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105595) (lf 134155988795496) (lf 2105595) (lf 2105595))) (node (node (lf 6789122479188201341064) (lf 98966515908636) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 855786745484361882) (lf 1135043453861691464) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 108807751488355205487820840) (lf 801722100888141844) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3391773))) (node (node (node (lf 1089541) (lf 3309929) (lf 1089541) (lf 1089541)) (node (lf 15100813457) (lf 100060658843688) (lf 15100813457) (lf 15100813457)) (node (lf 59929625469003) (lf 882810541734133802) (lf 59929625469003) (lf 59929625469003)) (node (lf 7852679219) (lf 8707691956389057855526) (lf 7852679219) (lf 7852679219))) (node (node (lf 1155085) (lf 684626313297985552) (lf 1155085) (lf 1155085)) (node (lf 8781505959233624260750) (lf 12482871354) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 104576584825608357357961242) (lf 7305541231908302716936) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153058410315284712) (lf 1098987168514752572) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10182836929063844724740) (lf 102264782405656) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101717107859607) (lf 1135006070465986612) (lf 101717107859607) (lf 101717107859607)) (node (lf 1876131) (lf 990868890009763852) (lf 1876131) (lf 1876131)) (lf 8658067569)) (node (node (lf 14698111123) (lf 810733699665920028) (lf 14698111123) (lf 14698111123)) (node (lf 11658900734477227950108) (lf 9298167939321234718810) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 7181262891) (lf 7305793440084505690132) (lf 7181262891) (lf 7181262891)) (lf 3309867))) (node (node (node (lf 882786900221427845) (lf 3252619) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 30239724199943) (lf 119852807815208) (lf 30239724199943) (lf 30239724199943)) (node (lf 8781650092016033906830) (lf 12348809272) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867061) (lf 8560181056392919564330) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1140973575) (lf 9664200720) (lf 1140973575) (lf 1140973575)) (node (lf 92487031301390908245950482) (lf 14362001480) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 68725987057755) (lf 990866690986508296) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846250203) (lf 8117477227315245695044) (lf 16846250203) (lf 16846250203))) (node (node (lf 12147990677) (lf 9150395792063801491480) (lf 12147990677) (lf 12147990677)) (node (lf 31339772715033) (lf 1116994970222854202) (lf 31339772715033) (lf 31339772715033)) (node (lf 7315693605) (lf 8560117989505461846028) (lf 7315693605) (lf 7315693605)) (lf 3162371)) (node (node (lf 121506572230805) (lf 1008892084880932892) (lf 121506572230805) (lf 121506572230805)) (node (lf 614467) (lf 909832137216704520) (lf 614467) (lf 614467)) (node (lf 13429788193594314408012) (lf 1098969576328445988) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3440961))) (node (node (node (lf 1122313) (lf 3441023) (lf 1122313) (lf 1122313)) (node (lf 57728185999399) (lf 1135026961187029032) (lf 57728185999399) (lf 57728185999399)) (node (lf 16309248211) (lf 1044942878508122180) (lf 16309248211) (lf 16309248211)) (node (lf 16980549861) (lf 134152364916786) (lf 16980549861) (lf 16980549861))) (node (node (lf 10035172900632860393480) (lf 927820693310603280) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 33538661834773) (lf 131955757547606) (lf 33538661834773) (lf 33538661834773)) (node (lf 15101304989) (lf 8560117987306438590472) (lf 15101304989) (lf 15101304989)) (node (lf 139105067180253) (lf 8707908146763358076998) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14429905047) (lf 9150593950447406153752) (lf 14429905047) (lf 14429905047)) (node (lf 136901614280857) (lf 1117015860944044096) (lf 136901614280857) (lf 136901614280857)) (node (lf 16577798375) (lf 108861046964236) (lf 16577798375) (lf 16577798375)) (lf 3326221)) (node (node (lf 221199) (lf 8043744272225569259548) (lf 221199) (lf 221199)) (node (lf 56630687883271) (lf 1004413776973873164) (lf 56630687883271) (lf 56630687883271)) (node (lf 7449731119) (lf 491556) (lf 7449731119) (lf 7449731119)) (lf 3162443)))) (node (node (node (node (lf 1138821) (lf 3440993) (lf 1138821) (lf 1138821)) (node (lf 6509830173) (lf 16912449576) (lf 6509830173) (lf 6509830173)) (node (lf 50032947060747) (lf 108864469516324) (lf 50032947060747) (lf 50032947060747)) (node (lf 16175194345) (lf 16375513124) (lf 16175194345) (lf 16175194345))) (node (node (lf 2885902347) (lf 15033720928) (lf 2885902347) (lf 2885902347)) (node (lf 1053944578863022218) (lf 136351522422836) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12618104422856248573974) (lf 16376127604) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 113643749955258445950943288) (lf 8560280143281303289912) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10134659219) (lf 83567715876888) (lf 10134659219) (lf 10134659219)) (node (lf 134152768102578) (lf 9297996781644673400884) (lf 134152768102578) (lf 134152768102578)) (node (lf 1153045214564941984) (lf 8707908112678497615880) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 2105535)) (node (node (lf 828750302635278472) (lf 10469572636) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9224227823600260169882) (lf 1117005965339246668) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136905372803301) (lf 1062930883167944724) (lf 136905372803301) (lf 136905372803301)) (lf 3490079))) (node (node (node (lf 1409392645) (lf 3285391) (lf 1409392645) (lf 1409392645)) (node (lf 417827) (lf 102259682132008) (lf 417827) (lf 417827)) (node (lf 51132458639373) (lf 1044940128319766570) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577896691) (lf 1044926379994873894) (lf 16577896691) (lf 16577896691))) (node (node (lf 9887797112474236461066) (lf 702640711002193936) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 16107552912) (lf 138550948364346) (lf 16107552912) (lf 16107552912)) (node (lf 138003542139083) (lf 8559919828922833928200) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153058410315186360) (lf 1098989367538040892) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 99516071190675) (lf 113259898847256) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653869361651925158) (lf 837769591349788726) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1892515) (lf 747674507984289804) (lf 1892515) (lf 1892515)) (lf 8658034785)) (node (node (lf 8043618171440365453450) (lf 8264952078723155656732) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516151) (lf 12818571300) (lf 516151) (lf 516151)) (node (lf 15906726059) (lf 8560181044298291658772) (lf 15906726059) (lf 15906726059)) (lf 3162419))) (node (node (node (lf 4764803079) (lf 3449251) (lf 4764803079) (lf 4764803079)) (node (lf 88859811120682653817520134) (lf 113254932774952) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16175079569) (lf 1098983324787834936) (lf 16175079569) (lf 16175079569)) (node (lf 13724936101522781798452) (lf 9002839868166017318962) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5301985295) (lf 119856431841296) (lf 5301985295) (lf 5301985295)) (node (lf 133603213631667) (lf 16643981384) (lf 133603213631667) (lf 133603213631667)) (node (lf 68725718605853) (lf 747672308961034248) (lf 68725718605853) (lf 68725718605853)) (node (lf 2072701) (lf 120959433146436) (lf 2072701) (lf 2072701))) (node (node (lf 3691192343) (lf 83567716073496) (lf 3691192343) (lf 3691192343)) (node (lf 35737953542169) (lf 9298239979323086733370) (lf 35737953542169) (lf 35737953542169)) (node (lf 15906709733) (lf 9395732492) (lf 15906709733) (lf 15906709733)) (lf 3285391)) (node (node (lf 121506840682637) (lf 85767007830044) (lf 121506840682637) (lf 121506840682637)) (node (lf 1663171) (lf 990896930509520904) (lf 1663171) (lf 1663171)) (node (lf 139104396091621) (lf 990889780730806308) (lf 139104396091621) (lf 139104396091621)) (lf 3547567))) (node (node (node (lf 40134926016521) (lf 819744752580083736) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727112224777) (lf 1135039055815114792) (lf 57727112224777) (lf 57727112224777)) (node (lf 14832787605) (lf 14966898758) (lf 14832787605) (lf 14832787605)) (node (lf 9298276040563618513076) (lf 1044936275599523896) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1224996691971768328) (lf 1134986279256653840) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 64324987412501) (lf 131956428636256) (lf 64324987412501) (lf 64324987412501)) (node (lf 1826911) (lf 1044909887320457224) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345131228) (lf 134153975529546) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 84626873552489231146975240) (lf 837755296490520604) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 136351858475160) (lf 1135043453861691456) (lf 136351858475160) (lf 136351858475160)) (node (lf 16040911015) (lf 8560199054298754662412) (lf 16040911015) (lf 16040911015)) (lf 3490065)) (node (node (lf 1319063) (lf 9150666010240467468316) (lf 1319063) (lf 1319063)) (node (lf 118211393151111) (lf 1044940126306500620) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175194287) (lf 134148203708452) (lf 16175194287) (lf 16175194287)) (lf 3457359)))) (node (node (node (node (lf 1138823) (lf 3539297) (lf 1138823) (lf 1138823)) (node (lf 4362346513) (lf 98961147199528) (lf 4362346513) (lf 4362346513)) (node (lf 1053962173398212802) (lf 1826852) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 17248952557) (lf 1099005860212703268) (lf 17248952557) (lf 17248952557))) (node (node (lf 11476770955) (lf 16912769148) (lf 11476770955) (lf 11476770955)) (node (lf 61026049810471) (lf 12214403126) (lf 61026049810471) (lf 61026049810471)) (node (lf 999917328870719638) (lf 1099005865245966440) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 13872528070710125199416) (lf 13153894460) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12013723795) (lf 981868287690604568) (lf 12013723795) (lf 12013723795)) (node (lf 31339772796967) (lf 1116991671687970868) (lf 31339772796967) (lf 31339772796967)) (node (lf 942187) (lf 8559955859918876213260) (lf 942187) (lf 942187)) (lf 2056383)) (node (node (lf 6107144219) (lf 119857237147676) (lf 6107144219) (lf 6107144219)) (node (lf 33539064504349) (lf 1008926169741606988) (lf 33539064504349) (lf 33539064504349)) (node (lf 136355080093924) (lf 8707664924895688933396) (lf 136355080093924) (lf 136355080093924)) (lf 3227941))) (node (node (node (lf 4630683653) (lf 3457393) (lf 4630683653) (lf 4630683653)) (node (lf 55528894308389) (lf 113254932676648) (lf 55528894308389) (lf 55528894308389)) (node (lf 12322848423038629232654) (lf 12819251250) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16577880275) (lf 8560172046994641551398) (lf 16577880275) (lf 16577880275))) (node (node (lf 86321394720901) (lf 9664004112) (lf 86321394720901) (lf 86321394720901)) (node (lf 1466419) (lf 14362001472) (lf 1466419) (lf 1466419)) (node (lf 138003407790235) (lf 7305577260705321746440) (lf 138003407790235) (lf 138003407790235)) (node (lf 8389615675) (lf 1044956066809086012) (lf 8389615675) (lf 8389615675))) (node (node (lf 86321931657349) (lf 131951596797976) (lf 86321931657349) (lf 86321931657349)) (node (lf 1515577) (lf 1135007169977516086) (lf 1515577) (lf 1515577)) (node (lf 8929278100447367282850) (lf 801717703512834060) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 8657838145)) (node (node (lf 33537319477261) (lf 9150404801462079504412) (lf 33537319477261) (lf 33537319477261)) (node (lf 1564847) (lf 860264503768612872) (lf 1564847) (lf 1564847)) (node (lf 16846250155) (lf 129752305074196) (lf 16846250155) (lf 16846250155)) (lf 3424567))) (node (node (node (lf 11208302727) (lf 3187075) (lf 11208302727) (lf 11208302727)) (node (lf 1035927981531652258) (lf 136347495530536) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 131956429406352) (lf 134153237332028) (lf 131956429406352) (lf 131956429406352)) (node (lf 16980549875) (lf 990889780730888242) (lf 16980549875) (lf 16980549875))) (node (node (lf 13892722831) (lf 810727102059282448) (lf 13892722831) (lf 13892722831)) (node (lf 8929061900174174208146) (lf 14630469708) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 68725718491165) (lf 7231889363602151653384) (lf 68725718491165) (lf 68725718491165)) (node (lf 68726792364093) (lf 8707854102468317904964) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10268893331) (lf 1134990677303099416) (lf 10268893331) (lf 10268893331)) (node (lf 66524279119897) (lf 131948912115776) (lf 66524279119897) (lf 66524279119897)) (node (lf 15906676933) (lf 1098955282677465100) (lf 15906676933) (lf 15906676933)) (lf 3211529)) (node (node (lf 990879889489084564) (lf 1116978477548503068) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 97926681079912863791333380) (lf 860268902083624972) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 138554573168874) (lf 101159096746020) (lf 138554573168874) (lf 138554573168874)) (lf 3293509))) (node (node (node (lf 79791760605869319544422404) (lf 1335336) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1400875) (lf 11677532206) (lf 1400875) (lf 1400875)) (node (lf 16443482309) (lf 13557555274) (lf 16443482309) (lf 16443482309)) (node (lf 7986667575) (lf 8117450199120411656248) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731940489) (lf 702645107438092312) (lf 9731940489) (lf 9731940489)) (node (lf 31339638464533) (lf 138554572243056) (lf 31339638464533) (lf 31339638464533)) (node (lf 778319) (lf 107761266884616) (lf 778319) (lf 778319)) (node (lf 1139548161054703836) (lf 9003074068540780544074) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10330428900450345582600) (lf 927827290380107804) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 33539064422427) (lf 136347495530568) (lf 33539064422427) (lf 33539064422427)) (node (lf 9076870068535266164902) (lf 120955675049996) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3326229)) (node (node (lf 1269911) (lf 12080021544) (lf 1269911) (lf 1269911)) (node (lf 1035941177349128326) (lf 860280997248581652) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040911023) (lf 990899676335603748) (lf 16040911023) (lf 16040911023)) (lf 3277139)))) (node (node (node (node (lf 1204363) (lf 3309923) (lf 1204363) (lf 1204363)) (node (lf 10805813393) (lf 1080962874132037672) (lf 10805813393) (lf 10805813393)) (node (lf 8634058124478159274122) (lf 134153237332004) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2105585) (lf 828753594928267302) (lf 2105585) (lf 2105585))) (node (node (lf 11476885643) (lf 5756068777307456864272) (lf 11476885643) (lf 11476885643)) (node (lf 16040452267) (lf 136351656640566) (lf 16040452267) (lf 16040452267)) (node (lf 51133398278219) (lf 6124949611188743929864) (lf 51133398278219) (lf 51133398278219)) (node (lf 141303956283625) (lf 1098986069003108412) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14161436819) (lf 1134990677302902808) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730989123407757334) (lf 1080962874132201524) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1892581) (lf 882782497342259212) (lf 1892581) (lf 1892581)) (lf 1958079)) (node (node (lf 10537361547) (lf 138548935098396) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311925) (lf 1117015860944044108) (lf 68723839311925) (lf 68723839311925)) (node (lf 7315742795) (lf 9002839851673342902292) (lf 7315742795) (lf 7315742795)) (lf 3162407))) (node (node (node (lf 13221568645) (lf 3178869) (lf 13221568645) (lf 13221568645)) (node (lf 88255274414891845003001860) (lf 136347495432232) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 16040714443) (lf 105015708975160) (lf 16040714443) (lf 16040714443)) (node (lf 16309182643) (lf 8707908129171172032550) (lf 16309182643) (lf 16309182643))) (node (node (lf 85771571798154) (lf 1116971880478474256) (lf 85771571798154) (lf 85771571798154)) (node (lf 63225878470707) (lf 16643981376) (lf 63225878470707) (lf 63225878470707)) (node (lf 9224371956933029609626) (lf 74770817515528) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599003) (lf 7453376426261984362564) (lf 16980599003) (lf 16980599003))) (node (node (lf 10268876933) (lf 810731500105793560) (lf 10268876933) (lf 10268876933)) (node (lf 66524279136309) (lf 102259413745722) (lf 66524279136309) (lf 66524279136309)) (node (lf 7047258181) (lf 7305739392490930634764) (lf 7047258181) (lf 7047258181)) (lf 17249018097)) (node (node (lf 51131384569869) (lf 8855274910680699322396) (lf 51131384569869) (lf 51131384569869)) (node (lf 11806492703664705601568) (lf 860285394489851912) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 62129722712141) (lf 882796790993436708) (lf 62129722712141) (lf 62129722712141)) (lf 3277117))) (node (node (node (lf 11208417415) (lf 3506557) (lf 11208417415) (lf 11208417415)) (node (lf 31338833174565) (lf 1080981565829988392) (lf 31338833174565) (lf 31338833174565)) (node (lf 12470512453668770955282) (lf 945863686705791044) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 139104933028021) (lf 108863597101106) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 13892706439) (lf 79169937997840) (lf 13892706439) (lf 13892706439)) (node (lf 31339638579237) (lf 16912449612) (lf 31339638579237) (lf 31339638579237)) (node (lf 16980353243) (lf 97865662087176) (lf 16980353243) (lf 16980353243)) (node (lf 114852675792889672121417788) (lf 120959567364166) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12282159251) (lf 981868287690899480) (lf 12282159251) (lf 12282159251)) (node (lf 66524279021593) (lf 123151745384512) (lf 66524279021593) (lf 66524279021593)) (node (lf 7047274567) (lf 8117450174931155845132) (lf 7047274567) (lf 7047274567)) (lf 3195149)) (node (node (lf 270359) (lf 981870486714155036) (lf 270359) (lf 270359)) (node (lf 125357547602052) (lf 105012756185100) (lf 125357547602052) (lf 125357547602052)) (node (lf 7584211051) (lf 1062950674377408548) (lf 7584211051) (lf 7584211051)) (lf 3260743))) (node (node (node (lf 684626317392527492) (lf 12483584058) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10994736874783047434250) (lf 102266661453876) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 134155184259268) (lf 14094426194) (lf 134155184259268) (lf 134155184259268)) (node (lf 16712130743) (lf 111063023042616) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805715081) (lf 702645109585575960) (lf 10805715081) (lf 10805715081)) (node (lf 64325524299813) (lf 1135002771931004974) (lf 64325524299813) (lf 64325524299813)) (node (lf 1827023) (lf 111059801817096) (lf 1827023) (lf 1827023)) (node (lf 1007735) (lf 127558113624156) (lf 1007735) (lf 1007735))) (node (node (lf 88520954912905) (lf 1080949679992406044) (lf 88520954912905) (lf 88520954912905)) (node (lf 102816351084699) (lf 1135026961187029064) (lf 102816351084699) (lf 102816351084699)) (node (lf 66528037642313) (lf 8560280119092047478796) (lf 66528037642313) (lf 66528037642313)) (lf 3473689)) (node (node (lf 1237135) (lf 589864) (lf 1237135) (lf 1237135)) (node (lf 40136939708425) (lf 12819005460) (lf 40136939708425) (lf 40136939708425)) (node (lf 13577380161132323242088) (lf 13288128548) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3490135))))) (node (node (node (node (node (lf 155659) (lf 3318163) (lf 155659) (lf 155659)) (node (lf 2214830105) (lf 15033172008) (lf 2214830105) (lf 2214830105)) (node (lf 1663051) (lf 105015306240036) (lf 1663051) (lf 1663051)) (node (lf 132507192107241) (lf 14764703780) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 2885787659) (lf 13825761358) (lf 2885787659) (lf 2885787659)) (node (lf 837765199679471754) (lf 119858847760436) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 134155184144532) (lf 15570821224) (lf 134155184144532) (lf 134155184144532)) (node (lf 16577650871) (lf 127555697705016) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570207763) (lf 10200875032) (lf 5570207763) (lf 5570207763)) (node (lf 134702591025331) (lf 837768491032854580) (lf 134702591025331) (lf 134702591025331)) (node (lf 1585337444088922144) (lf 129751499767816) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2105591) (lf 134156257230956) (lf 2105591) (lf 2105591))) (node (node (lf 720660063086346376) (lf 100066027552796) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1126004372998078634) (lf 963883575726948428) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 108807456308923179341512744) (lf 828743699055018004) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3490077))) (node (node (node (lf 872488965) (lf 3178861) (lf 872488965) (lf 872488965)) (node (lf 303139) (lf 1116992771199516712) (lf 303139) (lf 303139)) (node (lf 51132458688525) (lf 891817740988891178) (lf 51132458688525) (lf 51132458688525)) (node (lf 7986896947) (lf 882796790993616934) (lf 7986896947) (lf 7986896947))) (node (node (lf 42333143965709) (lf 8264825971336519286800) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174669969) (lf 123157785346106) (lf 16174669969) (lf 16174669969)) (node (lf 104576584825608357357895706) (lf 7453115184498247565320) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445854497302812360888) (lf 990902974870536252) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10182836931262867980292) (lf 10201071640) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135802102669479) (lf 8265123228703135580212) (lf 135802102669479) (lf 135802102669479)) (node (lf 1925351) (lf 1044912086343516172) (lf 1925351) (lf 1925351)) (lf 8658067553)) (node (node (lf 12550627467) (lf 810733699934355484) (lf 12550627467) (lf 12550627467)) (node (lf 1564735) (lf 9150666047623862812768) (lf 1564735) (lf 1564735)) (node (lf 16040960235) (lf 107762072190996) (lf 16040960235) (lf 16040960235)) (lf 3359023))) (node (node (node (lf 1105927) (lf 3375481) (lf 1105927) (lf 1105927)) (node (lf 56628540203047) (lf 123151745351720) (lf 56628540203047) (lf 56628540203047)) (node (lf 16175079631) (lf 14966784056) (lf 16175079631) (lf 16175079631)) (node (lf 66528306044981) (lf 127554758180906) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 3154255887) (lf 9664266256) (lf 3154255887) (lf 3154255887)) (node (lf 92487031319405306755432466) (lf 14630469704) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 53332555816989) (lf 1044909887320260616) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846250171) (lf 8560199085085080240196) (lf 16846250171) (lf 16846250171))) (node (node (lf 6641530511650192507012) (lf 819738699360550936) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 66524279136297) (lf 102259682246714) (lf 66524279136297) (lf 66524279136297)) (node (lf 7852564549) (lf 8707691942095406694412) (lf 7852564549) (lf 7852564549)) (lf 3187075)) (node (node (lf 121506572230797) (lf 1080949679992602652) (lf 121506572230797) (lf 121506572230797)) (node (lf 680003) (lf 945860934235734024) (lf 680003) (lf 680003)) (node (lf 13429788191944845590604) (lf 828760191729549348) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3473729))) (node (node (node (lf 13745036271621) (lf 3506559) (lf 13745036271621) (lf 13745036271621)) (node (lf 57727112241161) (lf 1080987063388209192) (lf 57727112241161) (lf 57727112241161)) (node (lf 8929206034056095482002) (lf 1062957277017636932) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104664461493) (lf 9003001997752602951730) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1224988445433233416) (lf 981863889644355600) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 64325524299827) (lf 123159932829786) (lf 64325524299827) (lf 64325524299827)) (node (lf 139103322218653) (lf 945830694041911304) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224719085) (lf 120959835799626) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1253401) (lf 10469310492) (lf 1253401) (lf 1253401)) (node (lf 101717040857240) (lf 1135030259721961536) (lf 101717040857240) (lf 101717040857240)) (node (lf 15638257863) (lf 8560181039900245147660) (lf 15638257863) (lf 15638257863)) (lf 3375377)) (node (node (lf 188431) (lf 8265105201110486532124) (lf 188431) (lf 188431)) (node (lf 98531217821735768226848834) (lf 945860934504169484) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16175194347) (lf 120952453562404) (lf 16175194347) (lf 16175194347)) (lf 3359055)))) (node (node (node (node (lf 1204357) (lf 3473761) (lf 1204357) (lf 1204357)) (node (lf 2214797329) (lf 837768490630152232) (lf 2214797329) (lf 2214797329)) (node (lf 99740291179273090748661770) (lf 111063492804644) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1974511) (lf 1044956066809085988) (lf 1974511) (lf 1974511))) (node (node (lf 5033517067) (lf 16107462768) (lf 5033517067) (lf 5033517067)) (node (lf 8633913991695749628042) (lf 138550545711156) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 135804116164807) (lf 16376389748) (lf 135804116164807) (lf 135804116164807)) (node (lf 13872528070710259515448) (lf 8707854095871248138296) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10403094675) (lf 83567984312344) (lf 10403094675) (lf 10403094675)) (node (lf 134152566751380) (lf 98960878862388) (lf 134152566751380) (lf 134152566751380)) (node (lf 876645) (lf 666609713080860684) (lf 876645) (lf 876645)) (lf 2056439)) (node (node (lf 828750302635262088) (lf 10469605404) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 35738222026805) (lf 1135020364117164108) (lf 35738222026805) (lf 35738222026805)) (node (lf 1117024664621465828) (lf 1098959680723779604) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3522847))) (node (node (node (lf 2483134469) (lf 3375473) (lf 2483134469) (lf 2483134469)) (node (lf 1368227) (lf 1135009369000722472) (lf 1368227) (lf 1368227)) (node (lf 59928551661581) (lf 1098983323848310826) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846332147) (lf 1062940778772791334) (lf 16846332147) (lf 16846332147))) (node (node (lf 9887797112474035109892) (lf 702640711539064848) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 16107552912) (lf 589888) (lf 16107552912) (lf 16107552912)) (node (lf 121510733373595) (lf 8707493781512778776584) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153058410180968632) (lf 14764703804) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10268876947) (lf 117657945423896) (lf 10268876947) (lf 10268876947)) (node (lf 9076653869361651925142) (lf 100060390490166) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990891) (lf 7231871351402665394188) (lf 1990891) (lf 1990891)) (lf 8658034753)) (node (node (lf 1286173) (lf 8855247889082935050268) (lf 1286173) (lf 1286173)) (node (lf 516143) (lf 107764958093380) (lf 516143) (lf 516143)) (node (lf 16040943819) (lf 111060607123476) (lf 16040943819) (lf 16040943819)) (lf 3227955))) (node (node (node (lf 4765048839) (lf 3473785) (lf 4765048839) (lf 4765048839)) (node (lf 100617059360903) (lf 117653516156968) (lf 100617059360903) (lf 100617059360903)) (node (lf 16107962574) (lf 107764957872188) (lf 16107962574) (lf 16107962574)) (node (lf 139104933028083) (lf 882803388063383602) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9731956875) (lf 123154966773776) (lf 9731956875) (lf 9731956875)) (node (lf 6863008549520194945170) (lf 16912449608) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 68725987057741) (lf 91268592222216) (lf 68725987057741) (lf 68725987057741)) (node (lf 68727329366109) (lf 127556503011396) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5838675991) (lf 83567984508952) (lf 5838675991) (lf 5838675991)) (node (lf 66524816023605) (lf 9298276008120105762874) (lf 66524816023605) (lf 66524816023605)) (node (lf 16443580645) (lf 990868890009960460) (lf 16443580645) (lf 16443580645)) (lf 3318163)) (node (node (lf 121506572181645) (lf 927827290380369948) (lf 121506572181645) (lf 121506572181645)) (node (lf 1728707) (lf 1044940126038065160) (lf 1728707) (lf 1728707)) (node (lf 1135039063399416036) (lf 1044932977064558628) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3178821))) (node (node (node (lf 40134926082057) (lf 10469269532) (lf 40134926082057) (lf 40134926082057)) (node (lf 57728185999369) (lf 1135043453861691432) (lf 57728185999369) (lf 57728185999369)) (node (lf 16443400389) (lf 1044943978019749958) (lf 16443400389) (lf 16443400389)) (node (lf 2023543) (lf 1098979471933276216) (lf 2023543) (lf 2023543))) (node (node (lf 9731956877) (lf 963849490866470928) (lf 9731956877) (lf 9731956877)) (node (lf 33538930286629) (lf 136354475212896) (lf 33538930286629) (lf 33538930286629)) (node (lf 794719) (lf 1062924286098374664) (lf 794719) (lf 794719)) (node (lf 1153060609606975724) (lf 8560280153176907939914) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10330428900450345598996) (lf 85766202261532) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 136351858458776) (lf 113254932774984) (lf 136351858458776) (lf 136351858458776)) (node (lf 16577781959) (lf 8707773006888699510796) (lf 16577781959) (lf 16577781959)) (lf 3522833)) (node (node (lf 1319055) (lf 9298239962830412316700) (lf 1319055) (lf 1319055)) (node (lf 127008023044231) (lf 1062954524816015372) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040943823) (lf 891820483057057828) (lf 16040943823) (lf 16040943823)) (lf 3490127)))) (node (node (node (node (lf 1204359) (lf 3162467) (lf 1204359) (lf 1204359)) (node (lf 6509830161) (lf 927840484519739432) (lf 6509830161) (lf 6509830161)) (node (lf 981897982089117834) (lf 120959097602084) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1974509) (lf 1099008059235991588) (lf 1974509) (lf 1974509))) (node (node (lf 13624254603) (lf 102265520652346) (lf 13624254603) (lf 13624254603)) (node (lf 11142328850567594852366) (lf 117659958689846) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1108007568553951382) (lf 1099008064269221996) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905775554793) (lf 990899676335603772) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14161207443) (lf 1008889885857480728) (lf 14161207443) (lf 14161207443)) (node (lf 30239992635415) (lf 1135006070465888308) (lf 30239992635415) (lf 30239992635415)) (node (lf 942147) (lf 747674506507878412) (lf 942147) (lf 942147)) (lf 2023663)) (node (node (lf 3959644179) (lf 123155772080156) (lf 3959644179) (lf 3959644179)) (node (lf 68723570860085) (lf 1080983764853276748) (lf 68723570860085) (lf 68723570860085)) (node (lf 136355549880550) (lf 9002812830075578630164) (lf 136355549880550) (lf 136355549880550)) (lf 3260709))) (node (node (node (lf 4630814725) (lf 3482023) (lf 4630814725) (lf 4630814725)) (node (lf 10773132748219717271556) (lf 117653516058664) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 12322920488879339945998) (lf 1044940128856637490) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577880243) (lf 8560181054193896308774) (lf 16577880243) (lf 16577880243))) (node (node (lf 702640716170477700) (lf 819734300642836496) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 32439284441139) (lf 14630469696) (lf 32439284441139) (lf 32439284441139)) (node (lf 9224371956933029675210) (lf 8117233999950018412552) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255135803) (lf 1062970465587003452) (lf 8255135803) (lf 8255135803))) (node (node (lf 99516339658901) (lf 136349643374616) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737953558581) (lf 100060658991158) (lf 35737953558581) (lf 35737953558581)) (node (lf 1876069) (lf 97865930522636) (lf 1876069) (lf 1876069)) (lf 17249050873)) (node (node (lf 33537050976269) (lf 837755297430192156) (lf 33537050976269) (lf 33537050976269)) (node (lf 11806208975238779568160) (lf 860268901815189512) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15772246187) (lf 134150351650836) (lf 15772246187) (lf 15772246187)) (lf 3359035))) (node (node (node (lf 13355786375) (lf 3219847) (lf 13355786375) (lf 13355786375)) (node (lf 1035923583015338118) (lf 138546787221544) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16107962512) (lf 891820491177246788) (lf 16107962512) (lf 16107962512)) (node (lf 16443662517) (lf 1098976173398392882) (lf 16443662517) (lf 16443662517))) (node (node (lf 11745222795) (lf 8264952072126085890064) (lf 11745222795) (lf 11745222795)) (node (lf 8929061901273685835922) (lf 15033172044) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15101305051) (lf 7305676339897124077576) (lf 15101305051) (lf 15101305051)) (node (lf 114852675792889672658419804) (lf 8707908145663846449220) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10268893319) (lf 927825091357114392) (lf 10268893319) (lf 10268893319)) (node (lf 35737953443865) (lf 136347495497792) (lf 35737953443865) (lf 35737953443865)) (node (lf 16443547845) (lf 7305793435686459179020) (lf 16443547845) (lf 16443547845)) (lf 3293449)) (node (node (lf 990879889489084556) (lf 1134992876326420508) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11953940559313576148996) (lf 860280996711710732) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 138554371817700) (lf 882806686598234148) (lf 138554371817700) (lf 138554371817700)) (lf 3342661))) (node (node (node (lf 84122371432583) (lf 11678277678) (lf 84122371432583) (lf 84122371432583)) (node (lf 58827831894059) (lf 11677564974) (lf 58827831894059) (lf 58827831894059)) (node (lf 14832672917) (lf 14966931530) (lf 14832672917) (lf 14832672917)) (node (lf 16712130803) (lf 8560172056890246201400) (lf 16712130803) (lf 16712130803))) (node (node (lf 9731940489) (lf 85772107743256) (lf 9731940489) (lf 9731940489)) (node (lf 64325255864357) (lf 138555109113976) (lf 64325255864357) (lf 64325255864357)) (node (lf 1843423) (lf 8707745983091911983112) (lf 1843423) (lf 1843423)) (node (lf 1153060609204256988) (lf 120960372670546) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 84122774184073) (lf 963856087935942684) (lf 84122774184073) (lf 84122774184073)) (node (lf 32439015923739) (lf 138546787221576) (lf 32439015923739) (lf 32439015923739)) (node (lf 1908841) (lf 127552744914956) (lf 1908841) (lf 1908841)) (lf 3375385)) (node (node (lf 1269903) (lf 12214255656) (lf 1269903) (lf 1269903)) (node (lf 1035945575395639430) (lf 860285395295158292) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040714415) (lf 1044942872669356068) (lf 16040714415) (lf 16040714415)) (lf 3342675)))) (node (node (node (node (lf 1335435) (lf 3342691) (lf 1335435) (lf 1335435)) (node (lf 15100813469) (lf 1135006070465789992) (lf 15100813469) (lf 15100813469)) (node (lf 51132458688581) (lf 12819152934) (lf 51132458688581) (lf 51132458688581)) (node (lf 1990771) (lf 7231952430489609371686) (lf 1990771) (lf 1990771))) (node (node (lf 13624369291) (lf 684626310882066448) (lf 13624369291) (lf 13624369291)) (node (lf 11745419407) (lf 138550679928886) (lf 11745419407) (lf 11745419407)) (node (lf 67626206978131) (lf 6789032397843495747592) (lf 67626206978131) (lf 67626206978131)) (node (lf 141303956283577) (lf 13288128572) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1220629) (lf 95667712540696) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 1135006070465953844) (lf 101717107957927) (lf 101717107957927)) (node (lf 1925349) (lf 909804095509135372) (lf 1925349) (lf 1925349)) (lf 9445859000902036996286)) (node (node (lf 12550643867) (lf 783712102170083356) (lf 12550643867) (lf 12550643867)) (node (lf 68723839311901) (lf 1135030259721961548) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315742763) (lf 9932603412) (lf 7315742763) (lf 7315742763)) (lf 3424553))) (node (node (node (lf 10000375941) (lf 3277173) (lf 10000375941) (lf 10000375941)) (node (lf 10773348927598900822020) (lf 138546787123240) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13893197967) (lf 882810542673657912) (lf 13893197967) (lf 13893197967)) (node (lf 2007157) (lf 101166478721066) (lf 2007157) (lf 2007157))) (node (node (lf 85771370446980) (lf 1134986279256391696) (lf 85771370446980) (lf 85771370446980)) (node (lf 63225610002451) (lf 16912449600) (lf 63225610002451) (lf 63225610002451)) (node (lf 9224371956382669815962) (lf 882780298319003656) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980598971) (lf 108864805060676) (lf 16980598971) (lf 16980598971))) (node (node (lf 12147957909) (lf 810731500642664472) (lf 12147957909) (lf 12147957909)) (node (lf 35737953558569) (lf 102259682181178) (lf 35737953558569) (lf 35737953558569)) (node (lf 7047258149) (lf 7453313345080875483148) (lf 7047258149) (lf 7047258149)) (lf 17249018081)) (node (node (lf 85837127663781805736280084) (lf 9150422815860589019164) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11806492703664705568800) (lf 860288693024784392) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 68727060930637) (lf 11140382756) (lf 68727060930637) (lf 68727060930637)) (lf 3350935))) (node (node (node (lf 13355901063) (lf 3539325) (lf 13355901063) (lf 13355901063)) (node (lf 22542605918217) (lf 1117010363385823272) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698602707) (lf 13154902084) (lf 14698602707) (lf 14698602707)) (node (lf 16712114405) (lf 9002920932959310135346) (lf 16712114405) (lf 16712114405))) (node (node (lf 13892968591) (lf 1008885487811166224) (lf 13892968591) (lf 13892968591)) (node (lf 31339638579221) (lf 123159127523406) (lf 31339638579221) (lf 31339638579221)) (node (lf 14832853149) (lf 9002812823478508863496) (lf 14832853149) (lf 14832853149)) (node (lf 114852675792886373586534460) (lf 127556637229126) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14429642899) (lf 1008889885857775640) (lf 14429642899) (lf 14429642899)) (node (lf 101717107974297) (lf 131948912148544) (lf 101717107974297) (lf 101717107974297)) (node (lf 7047274535) (lf 8560172032700990390284) (lf 7047274535) (lf 7047274535)) (lf 3244301)) (node (node (lf 270351) (lf 1008892084881031196) (lf 270351) (lf 270351)) (node (lf 1630279) (lf 882810539720867852) (lf 1630279) (lf 1630279)) (node (lf 7584211047) (lf 1098979471933243428) (lf 7584211047) (lf 7584211047)) (lf 3293511))) (node (node (node (lf 79174032212100) (lf 1335360) (lf 79174032212100) (lf 79174032212100)) (node (lf 10994736881380117200906) (lf 12080119860) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 120960373522580) (lf 14966997074) (lf 120960373522580) (lf 120960373522580)) (node (lf 16577880279) (lf 8117477220718175928376) (lf 16577880279) (lf 16577880279))) (node (node (lf 1187977) (lf 702645109854011416) (lf 1187977) (lf 1187977)) (node (lf 64325524299797) (lf 6863008549512073887796) (lf 64325524299797) (lf 64325524299797)) (node (lf 1843297) (lf 8560199052099731406856) (lf 1843297) (lf 1843297)) (node (lf 1007727) (lf 129757136912476) (lf 1007727) (lf 1007727))) (node (node (lf 101715631349909) (lf 1116978477548240924) (lf 101715631349909) (lf 101715631349909)) (node (lf 138001260109995) (lf 1080987063388209224) (lf 138001260109995) (lf 138001260109995)) (node (lf 66528037642281) (lf 8707854071681992327180) (lf 66528037642281) (lf 66528037642281)) (lf 3490073)) (node (node (lf 1564823) (lf 622632) (lf 1564823) (lf 1564823)) (node (lf 57729259986953) (lf 14966489108) (lf 57729259986953) (lf 57729259986953)) (node (lf 1657386792662171752) (lf 1044943972181000228) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3391835))))))
set_option maxRecDepth 524288 in
private def p25313 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x392c741862508b60f5c2448f849f23376401b82270a6e08fa7bcc0391ef13e3e6ec80371e5e3a2c29b8f890faa1d3c3cc80371f1b39ac7c5c22705fa08fa7c4c3c107b13e1e2cf85c29f0b148c28e83fb07ee39ea7c1c16702493dde10d8188800b3ddc7ba8e89000a39aa7bac5551bb200dc73940059eea38fc7bb80571cf6157402a8e21008e005c6ec859f000208a47978e8b0a6e1494290826105fa08e43c887470f3a1e843d6824d04fe0014189837105ae392a7bac0551c4208a47978e8b0a6e376413082fd1eea08e27bdc6d11cd53dde7bb8f7b1bb13e0642288289eff0a447bec0e30bf20ab27bdc0551c4208a47978e8b0a6e0984207c40f047908ee11485371bb2098411d4f779bb2005c02380571cf63ddc73985551d121e443a388170f421e7402a8e21045215741e1800b1e5e3a2c29b85250a42098412683131eea38fc2cf851b0c4a392c16b837104fe021c6a08f7981ea02ea7bbc7990e9e1f541e1853707f60f5a7bac51f0a4a015c73d855d00aa38843c887470f3a011c114826104960a441454f3b85fa1b443264f2f8aa63a247978f3b1bb2155c7398037044e14dc292851d1886311c11f8dd304c209b47108ce100aa095c14f80fd1b360bec73540fd8a4a148c01d8023021a05f407e807a9ed3149428e82611ed13cee6ec85571ce600dc1e085531d1214dc7b88f3b00420f5279dcdd90aa63a2404280150aae39cc01b82270a6e149428e87cf0faa1d1c3a787a10f32374c1308e2104ae0a6c1488f3b1c7d3dc6210842f1edb39f404b8d409ed710cc21d8e7b0aba01341f44f2f8f321d3c3ea8dd90aae39cc01b83c10a6e3cbc73e842107b13cbe6ec85571ce600dc1e0854f1d0e14dc291851d07ae0fec2008e7b19c210ec02b83f48feb1fd441f8f5d0c9a1b3c74247e58e9a20fc3264643844e14dc11f840f85fa39aa1f1c27f0f421d1c3e783d88043008473e8f6b0faa1d3c3cc87d30e961d7c04b8d411ee214dc0428f2f015500867b883c10a6e14740428021002a3db43e787d30faa1d1c3a5874f0fca205c41487991eea3a1c2a6854f1bb23a2474582270b3a171c11f840f0c8610cc28d83f507c639ea7bac015001a10046708f7381fe01fa7b8cc43188e00c401a802b1a82366c67080930ea53dbe6e985810b853db61e0853707b13dae1e08537012e350401883d89ed338847b3c29b04ad3cbe04b8d410062028471f822b1e5e08ec6ec4f6588760fd2797c0e3002a0034036807f19c11e2e16a8e4a882315547448dd9010a1e2c6cd8f651a8210a42aa8e890b3a0f142ab8e8b0a6e11dc2388e851d061b3c24e8f451e5e10427b2cdd90f16366c2aa8e890b3a0f1411385511d0e14dc0428c43188e024c3a98ce1005209b423b847104763a147418791084a12743a387e508211e2e2aa8e890b3a0f142ab8e8b0a6e02141138c41188a00cc180878b1a82025471f8f610f221e543cb87470e961d343a287a10fca20a43b8883f04fe3d942128e8508d23d6474181930c46041c32686d100913d962ce83c5081e170c21985f901f6114a3c5c5551d121674042875a8ef300c4115854b04751d4e00a800d012203dc03e875182fa05dc102414b8a8e00d41ec4049824e04940048207029607043c187850ea61d443c5877903d201240b94f63820e049a7b0c549060208fa7afc68702ca125a7aec49b09523a0c7adc3c70c46041c22e4f59844e11d42348e8b1d060c04083823f1eaf049c7aac7971ea720b43b8475b8a8a00bc11383c508521d6c7458301047e1e443ca87470e961f943af8829081e02ac2e1843301c617e4229475b878a11bc23a8e831d0a12740dc8427082202bc3f288550eb53d4634b869d0e3d3d3e02083dc9e9b053c33881730d263d2e3bf881310a1020e35e84ba8103020c0058080821f0f3408745c98ad20c9402e82588b8b172428785c49e933d1c0bf81469e8f04341028179028d3d162ce84250b8d043e2db80a108310436087810d04093cfe79f879c9e870f242aa83dc8def13f42fb84448deb1bd438286f69e3308cc1848f189e8305641af81848fbf201c3ef482f90c620ba798c7470fb10016002800305ce3cc279fc85510413cf642a87a09e77167c13e4f3982b6081279bc55d07d13cd63a488229e6715447964f3186e6189416347db8e921f6a797c7e510aa209a796c3c907b93cae30d85928f4721543ce476b908a1e8a2ecc80f0bab20dc3b5415f82be058c01141618bb2147c2ea415d82c205740114f2982ae05540114f278d7a068425d4f25818e03aa791c06104b10ef61d483bc9e430c1478fc11105a53c7678e834f066e0d2c5134f1d9e3a2ccc19c8a3c9e3b0cf41a98a209e373c6c78e8355067a251a78ecf1b16660cec4a94f1b869e0cdc1a689489e33044431982d29cff07b40fa81d69ce339c473a84231cfd39c6213842d1ce13c5e0ce81a108353a0678b8e81085e39c278bc429084639e278ac42f1d253c4e0e281cb04093c460f781f703ad3c3e7878d53085a3ada787c42f0856353a67cc3fb080233e26e9c22704750b766e982dd1e1d393669a8d1b05d6355216ecf111bda0b7472b4dd39c9a0bcc16d82ef1ba53c4617082f71b913c3e7878e4d9c9a0b9c17e8dc69c9b377c1718e4c9e1f375472482eb1cdd3c367868d79085a3bfa786c42f085635d2785c2190775) (q (ReplayFast.packedGroup 6 0x1fa002c537000a3a1c2a8854f1bb239cc74580371f1a39ac3cc874f0faa1e5c3a6883f000a3a1c2a88e730782376401b853707b20014743854f1d161544739854d1d12376429b85230a3e10847b8842b1cfa3a1420d8f3b0952188c741402181ee02e2002c5370a4a14847978e8b000a33841e980211cfa0f146ec822704da0124710855f0096103c73984010a261d1c3ce824d0626104411e82d906020bac6cd8f1f1c95104620087930e921d544118490881f001467080491c42012c2af8dd904da089c1e980211cfa3cbc74585370aaa3a242ce8dd30f221e5473587470e961b443ce88290b8e170412584290bf20a446a083db81f60ac2024c00519c20f4c0108e7d0a2a38fc0478dd904da14dc20785551d12374c3cb874d0ee21e543a588290f221d1c3f987450b3a3cbc74583db082201242e384291a82145e07d80ba8093167411383c51882311436786d11d0a11a423b8e831b36188c0838f590eb60c04024819508b914560028ce107a6103c0108e7d0a4a147c14d84110515103e0028ce11ce610041e980211cfa0f1429b840f0f321d3c3ea83d6881f00146708dd904da089c1e98f2f1d1614dc20745138f9e0f5a248c2290abe099c025824b00e63dfc2c3448f8d7e1c7a231c6af0e0e1aaa1e9c0291bb1008601085230a3e0f4c1e18e7b087610621f3c7390dd90f4e010800519c214dc291851f1bb209b420c8dd30f221d1c3ec8f6b08760ffc73d423b9f021e52010c00519c214dc04b8d41004e008473983c108020f5c0028ce1012e350401385370faa1d3c3cc8dd901fb09b46e94021800a338404b8d41004e028471f822b002a3cbc74585370a4614742aa8dd91d1209b42cf8dd30f221e543a3874b102e20a40108e8508d23a0c1e386230a36157407e40218d9e10c42e340059e5e3a2c29285230a4214746218005002a0074042823b0a26145428c86230c4a3a0c72580211ce615546ec8e8907a639f405080971c7e350401786430f221d1c3ce87a104fe1fd41b88e2105ae0984189824d009e39ec1fb8491091e0cc21e9c0050042104473940219e5e3a2c11d8517000a14dc1f38e851ece00841e987d30faa1d2c3a788290f321de47ba878a87cf3cbc745823b0c463a0c002801d0a4614842318e7d012e12a46a08467006212247978e8b0c463a0c25485170a2614dc291851f082a10cc21d8e7b07f60f5c1f38f310f9d118e7978e8b0476189472585190a2a0014042801d0a6e14942908c43188e118c6a08093012a38fc7b284211d123dd46ec8e6b1f161e443a387a104fe0dc416a875306213d960028f2f1d1608ec3118e830a6e00847b287d50e9e1e642368d9b006a1e2e7c68dd88ef33cbc745823b0a2a3a2429b877888c70f4479785770846118c2ac47799ef6171a11dc00504763a242aa8e730ef21e2c71f809501423e4a7b3c42d083e3db23c5c77904763a246ec82270aaa39cc7ba8005010a00740068f2f1d1614dc29285211cd63e2c3c887990e8e1d3c3d087d51ece350404b80f51cfa030420f85a51d0a09fc0e7837106e60c443c54f678ef208ec74485551ce60f047ba8537084639f430b80ff07ae0fec229843b1cf51de611d8e890aaa39cc6ec8f75000a3cbc745853700423d943ea874f0f323e32231c5371e5e3a2c00285551ce600847b287d50e9e1e643e9874b0ebe37647ba80151ece39f42318e3f1ed2374a231c7d50e9e1e643e787470f42376411385551ce6021400a85250a3a1de42d2826104fa118c7104f67844e021400e800d1886311c04f809b015e3d8411f81af1b360b643a88146847708ec6ec4f6587820f4a11dc5bb000a3cbc2bb8559082208ea7aec82710aa205a11dcf2f000a3a2c73e80971a8200bc11d8e210fea1e843a387910c851fd60028e7d014238fc2cf8227010a0054292851d04fa118e14882568477001404b8d41005e028471f859f044e005429b85230a3a157c1308dd30f221d1c40b851b078603f67b28e7a800b3cbc74585370a4a148c28f80051bb2089c7c28f5d1ce6155401e8e89004603f46cd80331ece118c710855f04761e443cb87470e9a205c3fa83c50b3a146a231cf2f1d16001429285231bb23e147ae8e73007a008c7b380fd1b3600cc2aa8e89044e14dc28f851d08c63da412b8e3f0522167c11f87910f2e1d1c3a687a104fa023c3fac7f51cf93d9e31186251d06047472544639bb203f46cd80331e5e3a2c0028f85044e14dc11e87910e8e205c3d087970e9a14942918f5d1ce600f401185551d1214746238f671c7e167c7c78e7d078a023c28d827d0aba0a4473d825b07ee118c7af4f8f8a6e148c28f87f58fea106a7b3c0050a4a14747b340fd9e5e3a2c0028dd91f0a14942918f5d1ce600f401181111c96189429b85551d1203f47c78239844e08e207ecdd9000a149428e8c43188e09847108257053e03f27c8c227005e08fa7c7c7970e9a20fc32686cf08ee3a127c2c5250a460c041758d9b1c9600ec08880229ebb3e3c7978e8b0a46147c7c887910e8e1fcc7c28039007635046cd8423085a39f47428f5d08353e167c887990e9e1f543cb874d0ee23e3c6ec80370782001429b85250a46147401181031f0a366c1eb812507f6059c73d807d07ea03dc21d8f939a82108c73e4f8582061e643a787d50f221d1c3f983c11e5e3a2c29b81110226) (ReplayFast.packedGroup 6 0x129a21bc4f5086d128e27884a28e8b1f343a247cb8f9a1f2a3ddc7cd0f751eae3e687aa8f031f343c0476f8f9a1dba0f4c81303d11e1e40987868fdf204c3f747bf9026200a3b6c8130ed91dfe409877e8f371efc3cd47658f7e1d923acc7bf0eb11d8e4038762905b20dc41a47ed906e1fb23f1c8370fc51ec642687b08ff721343fd47e1909a1f8240fc85b10b11ffe42d87fe8f73216c3dc481990c620623fcc8630ff11f9e43187e68f6f218c3db47b390c61eca40ec82d107d1ef641687bc8ebf21143af478f90aa1e3a004c85500111fce42a87f28e07219c381481b90ca1c0a40cc8610e05146e40d851a902f206428d478f902e146a3c6c81f0a351e1640e851a83d31e340f447458f1e07a2004c7450011141610684ef0a0a202c42d8785032606fc42c86b50db6202443187b705da0de61d5837886f70eac1bd44a589e21292245c4f309151236279848c886b13d421a443989ea10e222ec3c708b9140e27785028a0313bc2804fcb84323eda7d6c3b11f59020e27c8082944f13dc5134fa1845e3e827ccc4fb1f313e961188fa49e370ec478d4f69842e3da23a6c7350e993e4e2d28f92988b0f346224e4b879a392a3b8c3cd0ee1052e1e0814a9f2315147c846af843e1aba3a5c3ab0e950f761e483dc9e9f0f247a7475b89f21d6a793c4e11e4d0a961da82a4888b13f4222428784620a1a145c23105150a261188288896f13e425b441d879a107220bc3cd082d10561e684149e4308cc790432d87660cb2198c3b306610cce1d98332871b0ec41c6438787620e1a1c2c3b107090966117825884ab08bc12a425b845e096a146c23105190b3e11982ce85a708cc1694467879e119a129c22f04a50fde1e583f6893313ec24c449789f6125a195c3b306550cbe1d9832e85af08cc16b42d184660b4216ac23305a90a3e118828e87eb0f2c1fa43f187960fc21f9c3cb07e510661e6841888370f3420d449389f6124a24ac4fb0929143627b850c897f13e425f44bb89f212ea25cc4f9097112f627c84bc9e2f0f3478b43f987960fe27dcc3631f7135861188d609ebf13ec7af41db8466076a7e4c0411e65172611785c89f8f20343bdc84d0ef53f1609c81869f0b3e141eb4953820e254a7e1c5290cd91e7e426879e8ffb204c3fe47b5909a1ed27e0c19f03a13efe2e585cd0a690fe6030857307f13ef611986bf0d720b5a7ddc0db01ae008a1ebc3c107ad3ee61d9867d02b20cba7dbc4ef0e6a140a7dac4e30a193ece2a685949f63083440a81bf0f131f343c44faf84323e9a7d6c6bf070d32de14183868a0f13bc2834cb18ad21652655c5e90bce14d2510c3b302b20caa4a3c80d109721344254909928e28844858343121128861ad83491441251e1ae834706b2251a650cced195a06dc65c4c99994232ac0dd81bd193132ae65b81b7195532866588ca1037233aa7d5c03b00f53ea6150860d055535c6210842f1ae1254e1e08035024a3e141eb494992a62522555caab1335256e4ad806911d53e9e27787350a061d541de4fa5879a16dc29a4aab957a0e445554b3389ee088c39d850c87130ec41c44a27844614324a9c95306ae0d045134953947a0d1459949499292246c19f89529f473e7c7d0c05504b13e7e2b8856d0e3d0b1611682c49f3b086c0c24f1b8d7e0e223a3c7390e8d1d5e40387569e271c6c38c8f129d7f08840c6482f845e15a412a47a7905e1e9a6bfc0c705310e2e1d8838a9adf0ec435f838a9ad7067c0eb4d618b6e02841464d5d8e46191436d42798456021c13c4d598bea17c429a4b158456021c13f4945928a3b3c1ff8ebe928b10041fe8ede927b24f44a28d5d084235fa4a2c93d128a107c6b04b03880214f41eb4945884a24f66b78d6b0856356249dcf1b127624f4580835b160524f61a08349162924ee78d894512760d0c49e4f9b8e1e1c143564f9982b6125a76ac42708463b527cbc03107b13e560f581f5030d3e4e115808f04fd0f662a183d887c710bc2a1859f078208ac043803107c51f5640387d49f1f07ac0fa818c9f1b041c01983011ec23d540924773900e1dca30cc6190c1a1c7a7c2c7d70eeb1efc3ba4f7f885610b46574f7b8a4e14a436547d98ae61f627bac54d0ad21fd27b8c7150e221c3c128833303fa0a927b6c5e3075e031c14b483190b2216c4184f6b8e520eea7b4c4ef0e6214127b3c5410da2171a7b2c5450b3e08ac0438f9104fa3d7679e87909eb31fd439b871e9e5f1a6c351871e9e470a9404d80df08313c7e047827c8f5b21543d64dfb95ae16fc578418f831e15242a28ed8831f37e42a08dfa8317062c0f6818e86370eb418d474d87521d32741c02b07a9392e04b8416988b06840ce841698831f0442bc8630f4d20a6405882390b61e12408c15b03191fd635d86b90a6903062638ad4817b02f400680c084af08bc12b47d9845e3c8a2c8c54f0d4216423d0c1e501d11e7635e84e10de51e2e0ca84a68ef3178c3014771812e106a3adc6c108ca12ea3aac7c90ea7204c408474f875a0cfc3a6c219077d1d2e35b819906f11d261d886c70e8f179c38f46af89ee139428646ab89f20ec4364871e87bb010c1ee46438cb61bc20edc63d023a0b4a0ecc1d903d6076a28cc51b1eba171a28ac2ed020a049a289c53f0479124612f84119ba6103e03983d38f26215c3aa404981ee))) (q (q (ReplayFast.packedGroup 6 0x1dc27a2c545047e08ec7a251098aa20f72883c55507b944161da82a887b70ed430b83daa1a33e2486887d6a207416c0df51018c36113a87fc4a90ee143f602b83f6a1f7155c87650f981ee01f287bc0ff00f943d61cc8aa0a1e70ec41d990f1823a18f416b50ef8b56173a876c03d1e5943ae3af80aaa1d30ed486750e781ea0aa2143c3b1076a0a1a872c3b501f60aa2818c3b1076a40c2871c63305a143862cf8b148ebf1d7c3ca50df8b6e0a3a143c095050d43760198f55824a3d5428950db8ace0fda86cc64b103a1e5a86bd0cd06d13cce01e8f32a1ab192c869c84321a31e6c11f50cf8c360ac2866c70d0e361a92865c3b3076a015412950c9873a0ea21d5c3ab0d6a2062804c2152011431e80e8dd28c6f18ec31b50c5806608da861c5571e9d43066bb81b71b65411e0669046a17f056c0c3507b842e032483d8506a17b05bc3bd880d0a0d42ee0d586c9097542e639b865b0d5142de39f86a8a16b13947e9c73f1fa542ce0ce819b00f201dc0114fe79fce0efa858c1930d6a0de2857c685066542b610b9058a157085c28350a98cea054c18e50a7829e19c424550a58f361e32851c6930e0217f2850c15d00460b2c197509f8bc218026fdcdfb15d942762be8a66a13706ec0de8d12a13319c484888510ea61ff428381dd0915425e84b8aeb098e267284bc4c509a6265284ac57d14dd424e1098172a12319c43474a97829a053c54b4ef183360742762c93d10c23b142178ef0822f046c08b8204a11f3bac6bc84231da142362df8af6a11724e42df8934920b241426784d311fd24164b184d1120942260a281d09e1b3c34766501f8e5a084c80f50878762067c1025053833e0e2a7f2c06b20a51ee616c907705b90dee1bd87b90f853a0e04a85ad051532de10c8fe49017067c78d459989aa16fc392820d1d0632dc40545978b2e14742cc47a184121db43c387a0a10b04bc09e8022a037085c80d80ea816f00e405b508388be125a840c04b049941fe0358172a0fb083474146dd8d661b7283dc4370fdb1fb44075079829e07a283bc111059d41d60b28498a0e7056c24c480b8e4e202a838c19f03a941be0f380eaa04f409c3f54cb7901e1bfc65b450589a61412836d017077d41ae01d8f61004541a63bd87c5077d33be6778e2f04be37aa833c1590311419623d86f4a0c7068426d81d6a0c31cec7eb505fa07210da82ec3bd0382416e3c387c8a0b303240745057a03a0f5a819c193206541560cd819d004540ce1cc9032a0a705340b94329840a0ca415247e98ffe1fa2828c19f1add413e10d81391f2a0742826c19b026607527e3c5071f8e05d2415c7070e1e1bca3b2c7651055412e3f38436a0931024823c5e5086d18de31b871e852f179414b50459e6a1e4a821cf17088941063e487530a0d40fe363838aa07b1af426c86f2a0771cec4324ffd873e3ff281ccfb501d140de39385028ef3203c41685d51012215c06385e30ef2215413380eaa06b0e7c7d350338d6a0dea818c5ad05113ce627d8f38a05f1ca4816c3bd0dba40ae40f87c28fc71f8c4075029826a04ac01150278ff61232812c06b01d51d7679a875ca04704e40c54fd59faa1802810c21700d6407e2838fc702e540763cd87d6a037176428346b78d6e102425350198776405e3bf8172a02b05741985013819a10e27d3c20b09a63e9a808c6c9097d403e0ac832ea01b032421c83ff0c05402e01f80b8a0130ef4803cfe701d13fbe2df872509aa065435984090dba3fbc25347898f12217a802c1ef03fa061a801c1590661202e4058502a00315a412b4fff829e05ca7fec72907793fee0d084bc9ff3178421b4ff780da03aa7fac57307ed3fce0ca84cd1fe31acc2534fef8f7e21727f6cf910476171a402c21b0272074a3c0c1ab0d9212f2302c781100917fe30286fb0bfd3fae1058fe98e660ef27f3c76d0f91139e2738fd29fcb1cd41de4fe38baa03aa7f0c82d0c053f7e35e84bc9fbb17841f084389fb71f2c41d4fd9844a14327ebc22510c93f567e285069fa7087c286477f8efe1f227e8cf6100fd3f3e2c085e10c053f362818fc58ea620e279bcf3701d53ed63f387669f4703fc0404f978bca0a627c6c6b309493e2e2fc82b29eeb07f40c6480b8dba207c4054f6b87761f243a985029ec3014402982048f431e840e04f3b83d21c0a79bc76f10753c9601c80b71e47005403d4f1f84363f12785c6b30f153b5606480ea9d071c9c6bfc4d30a0532de41686008f771eec40a4b03823a18f416a46df903e1b7a4a4c22f1f450f361e68f22892300a424848678a923cea432c4f71f69218e1da8cb690c310a476a485b885e3e5a42cc02b16051d1e35d874690ab0ebc6bf484d92122522422c22f1ee90ea61d48f6a907f089c7c643d987820f6241bc3c11d0520d62d28f1e8f1713c43c5481387863cda403c0331ec1200e2a48f8a8a27089c289474f8e6a1d3a28ac0350a29012601c80488c871cdc3214237844e08da1dfc3a9077d0a5e1d7829684f708ac13d427f845609fa13ec22b04f90fae10a8f24875b0f0c1f5431d875a0c72126c2290499092e114824a849308a41244299875e0a6211ec227047908fe113823e858f08b416342c3845a0b0a3e6c3a91e150eee1d483ba87730ea41dc43b787520eda1eac3c107a9116e1e3845a87d30f0c1f444a789e2) (ReplayFast.packedGroup 6 0x1e2c345860502e5008601b807304c2144c3cc87d50ee60f0487983b1076600845f38bf3020e18cc42c812505ae2ed40b3800f002e43da010c03700e6098428987990faa1dcc0c28287078243cc1d883b3185230bc0838633024e216416b81af1776003c00e8020830b00dc03982610a261e643b981850a36040c0938785835e02e20c2c7990ee601cc2af83b10766041c09381af030a0b5c05cc00f003a03ec05c41858c3e18cc0c245a587620ecc16c830105f60b443198c54830b0f0403982290f221fcc3c7845d0b3e169424d8c97221631ea03ec2b507620ecc03e82d920ee10cc1808bfa80fb43cc62e83c717be01cc2af826104520ec41d983b500fa0b3c83b82d1020600745fd861f0a5e00cc1478513184a1e443f9878f08ba167c2d2849b18ce442c62c407d80e6098411c8bdf0f321e5c3b9881d030a2f041ed8c6721e631741d883b30f0a31ac184863317f60b5c0198017020e00e407a8f8300f906165ef818507b6319a3acc3b1076a16b41f4418580e609842af80650f263cd43cb881d17be06142c285f901f61d620c2c1ff03e20ecc3c28c6b06120c1c0c28909187d1e168798c5d0c46219c627423b8476170a3acc3b5055d1c0e5eb90df17c519b62ae85868c531b3c7a246278daa3d12039cc1f105e01ca2fdc1070a370ec41d990f305ae18cc64043d78fca1f721e1c5270bad08b63ab822c80e7444403983c30a7e14f460543c398ca152c60c4073a222307c03983b50c2e0aaa1d6c5270b9d0b8628e85270ba50afe1d883b302220b5a15dc14f21220ae67a5816e84b71b4c326422d809a01d2047c52f0cd901ce15c807305b2096c047822d18320bac61b422d85b2096c31f83b3045a301c17090d7181108b616c825b221e0ecc1da82eb0c5230ca047cc0b05d630c2039d10f076a023c62b8c65181615748658bc1009a0ffc1368029047a1e643c9875700e5023e15c910f0e0618943ac808f181a08b413683c2845b443c63882bb0bf6189c2cf90df184d023e3ac808f1836146c01b83fb04da3df41eb408f8eb20fec2ae8625045a0f041d883b3076a0afc8658bb9009a00ac1298255002a149c1478c050b3e023c3c28c0f0fbe0eb420c42bf8c4a0ec41d983b5057e09b41298255219617ec00a85270b3e0a3c5dd4759a21e31bc60c8c9321962f3c1fe90e517da10bc7c8901d106d1c0e3818759186d1c0e381875987620ecc1da87cf04a50afe01b83fb20ae08f215cc3b107660ed415c82bf0e061d643e7c01705ae14a412a475987660ed41294703a21e0ecc1da8c311866301c314cc3904a600dc02a8bbd04da44646e9425b87620ecc1da82d1059e14a400b825a88670ec41d98c6b21c630c215fc3b10766319460c8c95192630dc1e080370c660b4416b830905b20c1c0078103003a3004625823f0f321dcc3ea8127024a216c0d7816b17da02e407b8bce8573443c1d883b3076a08b415f8c6518de306464983c121962f3c1fe90e517da10bc41b87cf0fae1e6c7c882b904a6095400a85270ab60a3c3c7859f18590fa604a828e875b10cc1f442c1810e02aa15fc2bf05820eb48658bc0875b0eb428dd0cb17a10eb615d862721be146c2cf83ac8a370aec31385fb0c56146a313d0cb1789146e01b910f07660ed412982552196146c00a852717862f1c798841b07f61f3c25483d508562f322fdc2bb078217ec11688170fb6146e88783b3076a094c12a90cb008e00542938bc3178a10641fd843310250aee01b83c10bf608b4210859d05760ae43c2878d0a361f543cd8f811ede0f522fdd10f07660ed42ad855d04b601545e142bb884200dc887823f0f321f541ea83fb21962f0a15cc3b107660aec15c8b2c875b432c5dd42c1857e432c5dc42bf845a443c1d883b3076a0eb4136825304aa302c6068c1d1836011c00a85270ab60f040158401051e30142cf808f181e106421988131e621f6c3e78817106e18ac60b8c10811f167c1e0822d07620ecc210808f07aa1f3c3c7800905820afc59643ada21e31341d68c57181a0f0e200803720ae374a1d6c3a7218e302c5d68c1b07860eb460743c3805615741ff804d078608b4210859d07aa1f3c3eb87d11e621e3c3ac9116875b00ac5d6855d07fe01341e1822d074e437c602859f223620943c285870b1218ac31486270e5617ec60887030ffa305c1ea87cf0fae3cc43ac83ad214e01d260bc42b08d6305a88dc02b07fe1f541eb511980560ffc3cc87d5106e10bc2109118a18f431c62f4f7d805215741ff804d076a1f5c3e8875900e73cd40398f7d0b0d431e01483c3218e216288cc55d07fe01343c887990f263cc43ab8f35102601d40398587041e03242fd905ea1bf0ec41da8c738b6e02841474c4d87620e9c1da8c6b18e62ecc60e8c97078200dc200804d0aba44646178c4d106e10bc2108bf318f6025c86f4c4d87661f5c3e887590f363cd403a85130b12059c16c83550d120dac62651198aba0134116859f1ba61e443cc87931e621e3c3ab91179e6a204c1d6862b0c52189c03a85870b121784853872b0ffa1c0a888cc1f22220ed41d9851d04a9445600487910479444e2938418a223307c8888f2c87a70f4c6e944f589ea03340f44f55820a0ba47aa511187660ed40058252a21f0ecc1da857300c2096a886cc43191a1a2c643482f87660ed4417510b8b56)) (q (ReplayFast.packedGroup 6 0x212c0b9848d07fe1a4a310c6c903560e2a30fc7290d6640b2302c0611fe917ee39e86ac891f1ce424745c7809e092a2e0c56707e916f67a987608a2b14bc146451185fe06dc7b1450f8b5a174a219c6170ba5102e17d81b71eae08fa18ac5b708350b163978f3a857b0c7c12c428f8abe4202123c55d07fe1622122c44907e908de18f82d2824b1fdc3ba81248453147c28e843b07ea06c600a8418830b00dc11f4169805e00a4651410b82160b8c16385bd047d032e6098021046e00dc2a580cb02d22f645ea8bdd05d2041411f87910f321e543cd87ad0ee63e0409381bb057a2fac163846b0c562f9a0b4cc3502d20b8c1748bf882d3314461a854b006e0f0403983b3047e1e643b987d50362061418a8229020a049c09281af02ce310c1b586a1190e21640b48bc8845301cc1d883b5050e2fd41b98432836300dc2a5823f0f321dcc3c8879b186a06c45fe41b380ae01220d8c3c1020a049c0dd8c830cd21eb41da846b18fa18ac16382c506e60e641c88c2b048e2bf20c2c3b103e207e41d9818481970c3c1228511019630d20c2c18515fe2c040ea84e907262c12065c54b006e0f0403983b1074e0ed42058c0318aa2ecc082823f0f221e643cd8773024e06bc0dd81b3036206146488317051e2c1c57c839f04522c3406584e30e8a2c2c40a8fb6851f06bc0c28373051e30ba205c07307620ecc1da850f17f20a1c2058bf48a1f18942a5803700e60ecc082850f047e1e443cc87970f5a1dcc40e82c5024a192c18a81670d120dac61e450f820a18942a580370a1e08fa288c2450a9600dc5ec8bd517ba2fcc082823f0c4a143e3c887990f2e1eb43b9881d058e14541cc864c84f71cbc1dd845d0d1d09161228bf7060230ea11bcc1300422f7c618807317f608dc18a8c3f020a0ba40198c4f0b8208fc28785110a8a319c3ac8c2506e6431416382430f5e1dac13d45c198622fec08282e900661e643b9812502ce0ecc1b3836d0cc60c3a11bc073076a08dc12f90e7178108de08282e9006617046358c4f046e04143c887990f5a1dcc16281270c5606ec62e846b18c517062a48625047a0b142dec7ad0f211696105905c8b0b03ec05e424585d60ba460142298a9600dc1e082290486091488a42bd86e61c0c5eb810507820ecc1da81bb07320e445f5858517de1bac59a8afd057a091a2c2c4210b3a171a123c07304520ec41da8246851f01cc11483b1076a0af41c88afb048f091c122878d0012166c042828e8a370ec4289ca7d14fe0e444c24007800e0b1a242c39314fd11763e5885288170dcc57c840b15fd10ce57c840b8486283a1f4c211077d0f1e397868f10a609de3e583be83d31cbc1df41c1873e2ab20c2c3b107662bfc5808391134105a607b8f248297003c00e8516817f073c05f4021982600842a58c5e80430084882408b801e007405d4071802a02ea010c14b004203ec5ea402180e6008412e80e3030a00dc0a582f5047a1e643cb87730eae20740388be9011601cc01b80e304ba0bd411e87990eae01c43b981688207040c2fd416985ea00dc07a90f307620ecc5e38bd3020e18cc093878505ad022e87983b1076603d45e381070c463d8c092864b0c9a05a41a4835b01160e64595408b8c7e43cc15a83b107660d241ad8b2b0326121426081c10f061edc1bc90b10c421932010c185006e052c01090f303d203ec5d58be717aa2f6c045824917e5022e180808b047907a6039825f03d22f5407a8bb683d301cc01b90f3045207a45d58be717b609245f983010116201a124c3b1076609da0f4c07304be092418081e8849303d412442778c660c1c168424987662efc5e98bcf0d420c1c1b441e980e6097c01b90f3047e03d45d4808b178d06160a5802121e60ad40398c65175e2f7c62e8bfb0066061487483e904ee022c11e825f0491022e3118107078e01cc11483a70f221e643cb87f30ee6207422d845d1ec60494325864d0ce2053c35984cd032a081c39186931e9a214402587bf03d2002404584a684ef038c0198bdf04ee01ca1f4c0e3056a06140198073086631ac1838c3f04ef097411e87990eae01c4124c0f5178101c6025816b00e1061616c83010865052e01090f300e60ec41d98f19057e41dc30f852f05b20c140a58c6517be31746358c3f189e0fa41e3825d184a08e43c887990f2e1e543ab881d1f02102c5e080290492313c63583b5055e17e4309818518cd0926039804b0f460ec41d980e300e2092413b834106b62a441c9864884ef01cc11483b107662a4c550824704ee1e3a124c073076a09241a08a72881703d488241858da2167c2e0414b87660ec483b830505b201cc1da80370296210c3cd823d04ba06148738bda87d30ec41da83e882970ecc1d8907705b20afc290861f0a523c640a5864b1e5632520c2c07304ba097c5df414b87660ec483b8305057e148429486890b2a312c1d9813f121101f630d858e804301cc11483b1076609842af807d078200dc0108f19057e41dc30f82d9060a144c3c887990f2e1e4c3c787d5103a3cd40c28bf302962f6a0c2c57707b64434039855f0b0a3e2432585bd192d052e345864a80432ff403e8037078201cc2af826121e608a42d285130f221e643cb87730faa2074010814b10b231f43f981070c463d8c092878f08b61174325864d040e053c20586b30996) (ReplayFast.packedGroup 6 0x81202dc05b07e930e633883e1187212321e7c3cf09053f2e2008ca89f8f1c8c26785028f131acc26681950f110ae6338814f05721a4a7e2c883110214d27dbd05113f13ec61c789f89efb0f847be85069f07158c2c94f7d8fda404a7b7c01907e9354e11185e90bd61c2438b90731aa614326aec20b07360eea3c4c1bf0f1235727b5c34d15193da626e875a9eaf3d5c4c2839114f93d5e1cd838f13113d560d3828a88c3118424b484f8e5619142df884f0d19020e0fa80829e9b198c85b4f4b88b2429a0a3c03f028d3d16117823306593cfe4cc839f15e9300e7558c031d353cee1a6863c9e630e844c54c219e9605ba580ce891ce610bc6a0463d842218f20a6c14d04260cec610463d82420e6c5804163892e124c0b183f4879f08cc1e7863d0a69224e44888930a693c9e3f78fdc9e4b0d0c0564f2382b20d8c75f4ef585fe3832779c2ed1b9537fe6ff83fd1bed054e06481528df315f42c18a088d2b11847cc46918d2a1be43484ee58ce21a4a6a9c71717ee0fc47cc846d217d325e10688ac8fd308641cd8c968ceb10c46ad419983321fa435b415382a619d262ac14f18a9305e1ad8c168ceb0f8433a8d529db32f1c71a4ec19d820d6c1a789209d83249c1aa8a7e9d270e7c4cb44e189c23fea740c72d0a0d38de053898c9c0b05941994def8e5a2fd26d5c7090e2e1a926d3cfb10a05360e0f584ba9aa7409c21c4d4b89a60e7c3e64d299b4e36ac1fd8db2992b053c64a4cff85923c6a67cc1f50665325e2688f6a992b0f84649c6710919212640f88488f6b1cc4283431d8f6a0c7254fc987073e2a7a61cc1e7087125164a28c38992310041ff8dee8dbf1b7c3e14c819d02351c69d84211a7d31ee6868cff085232b21ecc42107b131c601480fd07fe013420745c790421e8c2e34c6f82ca0cc2636cd0d1dae0ff477245c78ac2171a635c7b30639319e7798d8108463b5a632cdb305d2398a631c20b073e0ea262ecf031aee10bc76747ff8ffe1f0a160c02f18ba0b02630c02f000231763af8dd298b3341c0baced107fa3b820b6c12102d905c60ba81dd02e120a6269907d1052070a282c7270a09315e02e825898ab084480c4c4f9bf234a42118e04989b1cb40584c4b83560e3261fc06104ad30be02e8c2e8497157c1258f3f0b0d30f61dd8c3b88ba1a4a608c7110e12304261ccd0519f233d2347c7230c8a1a3a61bc72d1867084c2834c31869a27ea617c32504b130b63e287b5215130a60068f22984f330c6f983fd1bf91f8e3f18506982f084460b4c25951e16fc5414c21824242f260fc3e10919307610c8c16981b0444169484f981a213a60dc4e9017930661ff84011d811f367e587550f99305e39a90410f99304627186ec90a3045c23340b190a2141a056c6730d25000605880010159251e4a38506981f212c4194c0d905a17f2556cc0d073a0e3c5564c0d95420e5c55f4c0b93f628341c989f8980f352c2108d48980b30146f884291a39301621784211a3d300e2118d52812b025405d4c0195ba2a941c98ab097f73b6477a84231b052fe610e81d097ef015c1fa462b941a259c1cf89fa821718ac0854bf584263f1a5f9c0331ea92fbe1078fe48a0b0e5c2824949a19625221e6c3b507992f4e2b18bd2978704645e14b218a7e2c825f6c02f1ba520be018882e891f0ec42474511805a144227ac3af09e91ade06690488333066435b4bdf8a962f7a07ec02901f90a3e133828e82d300dc0b44beb84163ff25f3c21f20c5218e111881090b71b1c43143c18782216a42cc3c110b120d61158834900f089c40347cd8e6a1f325f1c4f91e4d2f7e01b83d49767152c5d9427d810e167c13e4bdd8952106a5ecc68720e915962b185650e3d0c6e339831a97af140c3f6843897ab017c1f94bd38b4e153429a4bd18ad60fd25e7c05b04092f365e68d9305c6362a5e6c2fb05ca372a5e3c40107fa38da5e2c07304c209746254bc383f607e45e0c63705a905be108816e913b082c10a821111392ef65de842b08423a9a5dece97084a3a4a5ddc5e101921f243e3876d0fde20b480680ea976f03242f08438976b027c257841a976700dc8684baf812a0a325d6c7090e221bb25d5c7370d492e46331846293cf1cb484849e589f613e45c849db89ee13ec27c89db13ca130c4f34963898a258a5d4c30705a52e4626884c7172118c63188466965b00e402a90f896570c7c1b447d181fe1f42205c03308152c86136823c961702541454b05863e0b42580c16f0efe0eea2aec55f0aba268257fc01d028d124602584908497157c0258267049503f629f80fc95fb14fc6e94afb84321cd41df87551f952be64f084c71739283e064901a934313ec27e8c2107f231b2484c11105a911562fc845490cf18cc088830905a906162a581849037212c40d40f781ee1142428c9470d250f0e28e83c2906f2c8c4d384c7164120be2118f88904b14bc23348178c660b523f2c4c712b91f7e389870b0fbb19a437847db81f611423ebc0cd052d1f4627b84fd08a11f3e0e780bc8f5f13dc27e844e8f2b1e141df478f8e623da43c6cfc50c051e2e39983b88f0b3f843e34783a0561b6a3bac40107fe318463683f307e21dae005851d1e591d8618f83668eb30c0411e47578b561052381c05707e5139e39d84e68c9719c40a7872f06b60efc3e2877b0ff6)))) (q (q (ReplayFast.packedGroup 6 0x3efc33b864f0d4d3f9e10a8fe6a2b70d942cb51598cfa0594637849706660d84581515786c6400a8aac67b0d49424e10a80691fcf3f9c075477f80d2424c3bf874c9927053c649507f841e41fa8a9c77f1fa9454639890aa90331cdc37645c58e02180a278c35b0e9912862f283af09e21f143e487c10ff613d440c84a1091500062e2876500012f163278baa909b0ecc1b6884d178a30228a7c67b0931453655783591599452e1f88b43229315bc38f50299f2a074a09ac73f0a1904ae09a812b076a3eec102819d2051451e2be8a1ca28b08bc15247a79ac20a92318c4870c6211fa2f1c21507790a662f182990f4e40ce3959032824717948238123053130e62f0872b0afa180c41988390ff630e2424c8490db1093610a824c98731fbc61c51438afa1a4a7b7c52d1edd45062978f20a27f04e40ea513d97aa061a1d6c51d0759121653e8485151d44ee02b807e987730ec1df51398b66105289bc5a90ba144d627486f4a0831cac82051338cd21bd2898c65b175544be397911584323d523d4c58d0b161fd2094c15906dd048e3f787a8800704a400181229dc7159c2c944a78812178439285bf09921acc2fe88390f7e1fbc25381e583ca10da5a0cf0507fe3b8a4b6c39312d928ae4b78a3f073228aa4f7c39313dd26ee4dd8b4096d71cc43938b6aa1af16042ff4ffb844204dc85981d0915b152c86b45bb8b763fea33fc20f1159118633f846090cb088c43250138bca404a590c02916412fb62a28bec89c31af427046958cfe1a52637c68718dd30fe2b98c3e86530ed419450c98cd20c4259cc5f70bd60aaa598c35715612cbe88a8b31165e2d82598c33f06b22cea597c34716611e363c687b49447288c59c834706b22cba746ce871bb209847104b3996720cfc5ab4bd188822f42303c607219138e671c826b04ca36fa71cce0904ba38e2711cecd1aea108c7734dc184ca09ac6e04ddb9c463a341308ddaa25b158c2a8859284e309c43cf87c4a25716bc20a50639562418c4c74e2f9c5e37ac1308ebaa25302741be8119035938ae7588e2b04c23792893c173224b1dfc1db50cb80aa432a891c1f50975448604f84b3035933466688d1aa0af389c6f082611d3134be6978d1d04c2357a3eec60f0fb93f361058b4a998b331482b826d04be38ea2b6c56d04a918063988fcd0c01288e5188a490686288a5a5cb4b1fa909de399821104ee20ea88fc2c91f5944765578afb1591446e5188afb148d446629f83ff009a08f288bc9fb14160d0c4fb511594aa28cc1a18a24a1ef27ec483835b141534366828ccf04c2330a676cf6519b1334e4fd8afb140d33266648e3d1c26097c6864cc999da33241308cd299db09b487b47dd8fba33b2888ce3904be38227f4cb4b1fd133b6676844ea21f01bc0b94d0b93f630745034ca5994a0fec656464b8422192a5a5cfdb16952aa65548aba99a337842118de2998b334466282611a1535766ae8ab8a21710b45d951059a4e097c6994c9d993a098465650f99a4e099c68b50579c1e099c6e04185830a152c01b9056a1cf439c1b650f79b86099c709501d86b20d1c5494bdf830a40745ef50e98622439e18f830ea1af150c29e8e12a1a314fc2a2854b1dad432e2b6825699db17dc1554ccd8c46193265ed0cb19da32f41308ccca197432c6f482671b75432e12f826d1c5943262b190c78a9a164a85ecce11bb2097c710440f8cba2eaa11ec029081e08f2858cf2903190b062a582c09ff7150c0c74fe59ff62aba480c9011fc942a638887090de51e36398878c8f0b1ccc3c28feaa0eb215c3eb4ffb931a0e445514fe59ff63f92831c39115490936397824d077d2aa65548998a0831ed42be878ca06715f43014fd58e660efa7aad0410e99359e1fe8d669e371cc47ea475584321cd42838755196d35766ae89969ddb19743534ec98cba1aa2554c391155135761c88aa6969f3eb47aa8f1a96971ccc300492587222492480cffb0422082c48049bb96960e4c1cf89ba96972d2c1c889ea823b047424144a58d66065426684a493e30b5c18747bba0fa1eec81949e7a10613aa4dfc9e707260e7c4df49e793e20e445a743d38e2e0f4a348c39d0d2235724a3c72d128e279a762c3fd1ab50de60fa81fd01463ca218dc5af087a10520f1c31b03c60de249ec4dd0dd921866bd84291dd91b7e49e8ec510c210c42168ec88d23135436f424d88ba1a42027c04f049941760a281d89aff1c8c6bf505b89c61bc2824c4c103311e261d08788838704840e1502d8c8a1c8c10a834f2192117484847dd8e221c2427187dc915b084410388aca04f366472482e91ba91fa639a87e88fdb1fb42814f9d826e3e7280cc21718990f4e220907280eb0f4c03a500d87f619b26e8cd8b005e344a6c6ce7b1d0e0fec7394d6d883e10b46b64b3d872a2cf23f1ce911a8a10bc73b44058fc610121ddc72f07752d064e28b4107322d9a5a4c4c716b526e65a489e3072626e25a4cd4b07222d22147c7a3051d0bb66c682ed1ba13ff631982d29b2b0bac6ca4c3d8e5e30f2068c0d100c5104601484109ff70864106821311f531966328e089feb3ac474a840119d12d0e2b583f0938f2dac4e3839916853f964a88207138918f60a7863c879f18cc1e741c38736357482d81c2905308344144fe189aa13345ca4fdd8b5e1062049c0930122) (q (ReplayFast.packedGroup 6 0x540068f72845b155c79641b58c36115a093c22d0f31042617582fd06023642082c10505d20bec72b41059b460b8c6cb41038cfa455a065c671228502fe1368c70804331440108c5f03e207e40658103017e11d40ea40bf820a02fc28d410581962ff417d8c128207032c5fe8c8d05fe304c0198549020608fc3cc8773017e008462f83b1020a1b4c641846918fa3d8c1cf8399160d041605f8a8e8207304c0658bfd191a0bfc0108c5f0e2a1c3436686f1020611a463e40cb8042317c23b83b1017e0ecc83b8c350196323417387150e1a07c40fc8c830de21b4c5868b1706e60e4461589b1050e075a065c02108f6317a05fc07303fe080c0f881f905b202fc61a90f318fa032c6418c51020a2ff418283091826310c646825d199a1524421879b0471041660980bf186a43cc63e80cb190631440dd810705b201cc0ff820303e207e401981271ea61dcc3cb8841199a32341248c4304ba4312065cc510196323405f8c3521e631f416c802118be041464586d108ee2ff460981038c46040a082c3db0196323405f8c3521e631f40108c5f17d211dc5fe802d0a223d4c3cb88031825040e2a4803321a6193205fc0bf1825032e010847518bd02fe62882d90042317c1d883b5017e30ac8188c7305120a1c6458c750b362fa42a28429005e3fb431386d1190611d464640bf98a201cc1d883b3076a0dcc5389185152100860818c13004230d401b854b017e322c62880cb020a096c1b9810b08d631f2065cc13004230d462880bf1916040c01b854b07a20ed45f480cb1d0630ac1b99196820b320c6098021186a0b8c88541039826008461a80370a9602fc6458bb100e60e9c64682eb0c4a040c0828c51061a0c3c40187910f2e3cf43d6881d0f7a0afc366864904b618941b982c3162a09e416383a507460c5c18c85a10b460a4c08481b505890afe01b88030f321f540108c350c4a0bac2a580bf19160ecc86a882f0d1231d42d586b5190e21645e4818106d9096e8188c2a820b304c5f48c51017e322c1da8e831856008461a862505d600dc2a5880306e61e443cb810b1e7a207463e8f9318ea16ac87f825b1905040e6098021186a0bac05f8c8b07620ed4081810517d23a0c6158c5106e629f2082c021186a0bac01b854b18a22ecc211842d18ea320c86f8c2b06e6042c2368c7c8207304c0108c350a960f445fe80cb020a0f8a010c3b107660084646810305b20c0483b8bfc820743cc01083d107620ecc08190770905040e8798c7d004232343118037017e322c386871b02060afc18285290d5243547d9910c820743cc01083d1090500861e880210a960ec431f886717fa040c1f1c40b18a102fe1e883b1076602fc64683e3186a00843198c13085e0b4416c8bb287c743945f48e49185631441b983e29c933924018828717d1392662883b5076231cc63a8421017e32342a18e49050e2fa460980890b3a0b8c7c88fed0f321d8c0578399232f11cc0858c7c9c9331441da83b118e631d45fe82e5050e10842a18be9011206dc05787630f3208fc60940bfa32e3924217842108562fa463a8c83007e025c05f5197a32e10bc724519787a2032a724cc1307620ecc5d982d906020bac5fe907718690ade15b8e4897bb121c5ee8482822708740ea40ed8076044a073c0e703be03b22e2c72b0f8a1f1c425882d0b8a1a4a8cac1f103fe061a7f5c1f5071116963948195099a16921bdc3911fd6064c1bd439784c6099c34941e3872e078a8c9c3590e990b0e31283730585464633e86ac92c346447b58960a3230d3c1ad894082e305c4834c21120d1463e394872f17451d7e2d5841a815300bc11f875f015142368468af28b1f149c28f858ea28b08c48a2518d876a1d042f6871e86070d3c1ce86450605462e33e832e98431cbc0a78c211dc9462682a81d0a30f09845f95185848627e2635c02d036e02ba5f6c54504762fb25e1c3b107660c1416748a784220854453484782b20ecc38f900306660d7c1c08bc281631cb42c18347048602b4058884703ba31aa877c00d1e59411607d900a8d6b153430985d08d1f1554877433d8a7e09b407e9045048d078e19e82b70ce61ad40f188470d1d1ece111818883c71ecc3db81e2a307068410f84db03a9460632f86510a6906a61da85f50e3d06960d481a4a2ff026c20c517d8436061a8bdc5530b9d12f68b98535082612f28bcc1ab0d920e2242fc85f0f960ef20e1c34d038545de22e868c834b0694011517583ee12fa808c1ab202145ce36086c50a6933362a486d305fa3332304c6090e3d45c639e9154a2df1cfc8aa516d807e02ea0cbc0970175044e0898022811b3cf4046827f032e00228b5c0771d7d45a621d8e409ebb1cfc5134123819a048a721c3b30cfa1c7a18ac0a1062939060308f5c8b1b16342c585349bff004400f80ba99ab390472183ff19a933066ad8d6507f635da648ccc1192237fa7aec57307e9331e7ae823e9983331c65f83fb19811a0e34184988b2b149c28f8594a1ab152486a48fd92e201a447e46358c7218d438f4ff78ad20962452c20704122292317c62f0c5a1c7a7cbc2151fed311e0668f969887311c6218204a22b1cd488a482390461f0c1db51678e6644528b2c6790cee14d28b1c3bf03ce1f143bd907ea2c308541a0906917dd1dfe1ab877ea2bf16b45d7515d8e7a) (ReplayFast.packedGroup 6 0x1dec42b83b905520524623822e8293038c42b80c302921f5c117c44b110d0526119822f0186090c43d830d1112223427785330a4a14c42968295075619bc3388333065a224c0a48159066a0a4c1b0886b06ee21e40b98dc9046a01bc24845a5843644fa279c0c305220ee422682a88527030c1d78233045e090c149887b061a040c444886b09e641e21dcc0c305220aaa1c3c895046608c41c2819f10e20e1c1cf887e870f030c41d8387048621d21c3c22f1b7608cc70d82311c320e140cf83870d62388c1b8887f10ea222c438833f099a082c2d283b90c3e00bc1758549198e438241dc87b046608bc1188387070a1c3c67c4019803220ec7aa88749077030c14890ce80330064008807e8187030c44688771d96034c8a28c9d107621fc43e8393071e22543ee8878993b21d443b8ecb01a645142ed80fb01fe0a9c447887f0e62086465b8faf1fd21f1c41686030aee3c9c64e4e399c723a327b7c2631b7d3d8e2bf86029eab08bc65e4ecb90ee030c76584509ea7056c8a74f2b8cb6118a793c43111093a460648fe69c4b17845a54ddd9c4a3a441308ddc9d7b38841308e869bff16043ca4bbb842a1ccc5dd4cc990e20e4443e4bc78192307a448c2151fa921b6331836690d30d642bf8794907708cc1188385070e07dc3889144818721dc765822f046222145e3883b0bda0a9406181ef03fa21a4443887f10ea21b466485330a4a14c429688911f8a01b460f4cc99bfe14c400f8419003214940088f6f1e5a01fc29985250a6208bc29686170c36332464e914f085e10a44448fc507c23af2436c233003208bc0088335067e0d5c195886d00fe063264ec22f137b26f464e8c9a9e1717847e64c7ba16a04e41b7483b978e14c4765801f083214946ff85d31076223c63d84e710d221c476580a70412221c44585e10192102482f4c7b8e76136435e86df096e11bc376483b911e31ec7658869110e22540648725213e20e441d87ef0f963fe4204888b1c4621f443f8eed8726178a5e3c5311d96007c20c82a701a6451407d8bc698f716fc44a4bc78a6214942e980190a5a004407f8bd11e5a164c43a87970a661494298822f0a5a223c7e2858118f6097c5e34ed986ae424a765c0df0bee4512764c2611aa13ae675c8de705d63952763c6bd0de13ab62668c049d5713447d74e83828a0c3a711c1ab1c453a062f882a4983f1cbc7f3461980261ea430c47f987c21f9c3fc84390e02307a72fc65b09d205141b086431f7a0c3a056c72d0159396e00980f51ff52c2e1c483850b6a2c2a72bc29b0555392604b900a9c8b193c80145758cf215d271bcb1b15f62c3a3c1c03d00fd0ee63948783077138c61ce89e28d87004c36186c70b190836106820b0412237a711c23304621b241c64e0581be035415447958e661e522e7c54d0b9d2eee5dd8fd49bf303fc1594bc79db22f1c1ff8e309b971cd47aa41df83be3c9a6dbc7371fad369e3f786b69b2f1cdc77643eba0263ed41f54d938e221bc26c8c4011c8935c67388d429ad31c3c3784d639da6357c2138ec697f72fec6b88ecb0852358a5decbbd1d563a6c20f8eb69a7308447ea481386b244ba29dc583068e40621f4c72f07d10f5e29d83d7102533361098fc6991b17947be4c8b868644ba0f2c7ef0f7e10240f28ff081cb1d9c0724c87873e1692641c21b03a231f60fa818898eb11e42314c73889e115c06a844498e31ca47f34c5187c2404a627c4231d59310e0648fe2986b440c2f14c2b8cc604fc1b28310982710247854c05841606540df4bfd8d661ca436d4be99cbe34e42118e5a979307ec38f4bb18c2e0aca5a6c19f070920be74f83fb1d610f262a5882e8037089c2a2859d214a08fa009c3c901fe0f2400d801300fd220e17e82fb1b6d148e84785231d8610a46ad452b9c4614ac76184271ab5148e21085228b87108c6bb452b883e10b46b44523885e35a21e5c59d0842170a1e4c523079214ac1e588831e56251258ac2c9065a0cac3878fea961b09b41338dbe960f33d467e84211a0d2a462a58dd294e31c3c38286a88ac31cdc764404f8ac2013a4f7c70f0ddd066626181988213085c074410582120412281c5d5101e140a4e3c32704b126f687c826d220922de6648cc50daa32f2456c15b0929219639d886490b307d40f681d48def037c37b48438592462a420c2fd1b9520761368de48337066c09881d490070d8c83346018b7e18023dec21b210d1e5e6028c4e8ee70d741ac89548da7154c2e946b58dd21b9438f4659888e2fda327c56f0d0e43f2058c6730161192610684c71b4d10162c184048b5315bc33d90fc8b4f169c2d4871e8c4f36dc6c582eb1b25168e17b82ef1d650c2e185836e8b43271c2d089bd073e2d322d0c39113dd023e28f808e8b371c5c38486ac8a3743444568df90a7237da288c64f0cb214d2205c21b025606221b9c3b501ae027c10240cf81aa033c20c427f91720d0c45b400786e6001c13f43e382b60f6e33d849687a315a41d143a7a30245521d2c2171d010e8e0ac8c5686333e140014317862e0c6445a806f11410c66036806b120d0c5e4fe88c700d224a2186c6871c090b1e39d850c858b38dc46342c388762f5215fc5b3095a106a145c0a10b6e0a2a144c09b087e105a13cc4ad2271096e30d8596849308a421d8f2d0016003488983f48473))) (q (q (ReplayFast.packedGroup 6 0x221a194c0c106511c7e0608f608e3303043a3471381823e7a385c0c1129119b60608f2e8cc303043fa464981823d42321c0c10e9117960608f488b0f03047a3410d818204322aec0c10e3d0816060820489fb030431a885089f719a45e441f381fe07ca27bc0552001048e1218122815306dc054449f9f2200bc87540c18fa2030224ec3651f45115629485210b2508f63c98f350cd9030624f8bcb182a13dc27e849d018213dc27e855d0fb609b4590853f047a1e4c0718f3508aa161a24fcbcb09f613f424f8775191113e60ca86488943038c159449f89ee13f4880449da2023222060cc15093a0304642847918a60bec5ff449d991e314c17e8c1486932c9c26984c513550c6618c83510696253218cc90d069a28c2100c6a104b500d601a831883c3078454341f3830202020f0ca89098a2a3a07bc57d0b0225fa060c4f70f5a2b5c27c87ad01ee198406081e103e620dc100814f0e6a3cec4c741f381ee07cc4f142019692270a0f0c7e511fd03de06087ad09f203dc0f0834904020d5c40d41e181ee03043d681f303c207ee4b08b61129e0d5458841e1898203dc19a87af0e261c2c38c865b03c21bb20f9c4c10fbd03de07b87ad09f2276207bc0f70f5a1304389870b03e607ec27c84fd0de61bc40ea875708e6190c5cc8c77093a31fa0f0c6130d4d03de07b87ad13fd03de3d687af018203dc10c84fb0e5a13e427e8ad315a22b544958671029e1dfc46482a714ee12843a640f78f5a2ac2060c0f703c21bec06087af0f5a130427b84f9107a278c4ee8973093e179457c899f100a270c3a687c90ea642ac15388b0900b1eb41ac89c283c3078407bc4c103f6201409c80f684032d6c2628b6281ef080427b81f309fa03dc0c3481b94ae131452844ed802a01fa0f0c0c10f5a13044f1849f13c21cb44f184c10e261c2c0f0449f8e26190a060c7ad09f203021a4c96312b9078637884f90f5a277433089e309da18fc334865b106e278433889e50692251c848849f03c2206a4f2c35312e5278e3d684f709f2278c5cf8b95099a277a4f1c9db13c613144ee49db898e134c5cd48378f5a13dc27c883693b32b542628adc934314bc29085d2907b1eb427b84f909fa2e245c584c713b11eb63d687ae8fb7012c02689a08f5b13f427c87ad082a13dc30b87db10791eb630b87ac80e3002c03847ad8f5a20f44ed89e518f2107c63449e58856109462d49db8a3e3d3a41ec83d17e2109c63c483d886210945f247ad8a3e13e427e8e4b082e43bc3d68c6908622f823d6c42b085a2fc2330c9e513b5194e198833306be0b52072c20f01c919362678afa852f032414b45418e2e1c242f985ef0a821aa2312c7272041182630a860885db0bb41808d9483871ca426a80a70385150633086530a69001e31285410da2167c326883d1e7a1eb400340dd81b203744454e238c420b5a0edc1ab0d9218841c4828b03b64042593c9ad099a2c9a094c1290665386e80383b69c3319ec3544d7f8436201409c8c7c969716fc5a547ff899a1ffa5e7c6b3030d017e02f8bce9ab3029c3d0478b8e4a19141a786d920561e2a67cc88703a5332607486fb20961d9a663c2d505b932de40a87cb09e132ae06e802298c70d7c8334bad843607d40e880b3016a1aca449c4df03421692041c45f21061374041485390a642e23ffc1951f1a1ffc6314853a262196c797889317591eae3d588528dbb1c942df86dc81cb03240a7806b0ff2039264ec4d70a1a07b48414601899e1802609c20f00d63cdc8194bef8ad2164a5e9c56b22912f260a28310880b1cb4109806f0809102e1a587e88027004c2054511802614421d3c013074d03b600980ec978b004c8c044bd802612f25e1c01322e5069600981a496d7004c8c44a91802641523d4c0130f5124f6009915c914f004c8b2412b802604aa44bc01320291636009858c912b004c858437980260de2449c01317a5223e00990b2911b004c850488b80264212444c0131ab1221e009906a910b004c7df485d802632aa422c01310891fd60098f588daf004c3fa415d80260572359c0131e51057e009815e8047004c0114535802614d20f2c4c90bc216fc39286b303ca217436b46398c7212ac233487f8422449a43ec67b0bf521ee69582611a8907e60fc8bc8875714841d548798e523bb243bc4c9182514ee339853a81971cac06548758d7a24f2435c0c91f2d0e1e3978386908700dc548483b86c2210a348c15722d518f610c88a68a6313dc8c6452d8cee2f12279c73516d513860888bc28923004c14880c31f750f3e3948690875714a41e7438786b618f20e1c21103850d263969098863b09b488c4293840e35fa0ccc34917dd05263978f24803f0c743e24019910a14c4292801f0bf2174c0a48019052608741c380fb0525007e1498019046608c40a48fad0186007c298887d111e1134225888d110e106444284e10332222a1c3c4e9045f07640eb8f1720ca1b7a00cc871070e08bc1d5801887731cec81e43ab87560e4443f43ab846608c40a48fad1992225a1c3c387046608c40a48fad199221fa1c3c88d10e221fc755888486ef1f241db42b7871e0cdc15b42958e821aba149c0c305220aa211acec91a3505262798148845f030c148844d055505261c380c3052221fc44a887510fa22343948393043232dc3e287c90f82) (ReplayFast.packedGroup 6 0x2af44938aaf1572262c2c1806f1bde047c6504b0da22a24cc5648d5d00de123c0b84405a0ba13045ec84e9223a0f7c7768171157a249c2028ab882e344540b84397854e0e5c55e892714e62acc5578ab9156a1cb41098c8c872f44541cb4ae79d262bc20b8c93302e22bc2280c1310282008a1cbc2a715de29e44998ae30a021cbc1088671077e1f143e0884b10ae0e5c623844b15bd249649288f68fc3343458691108a032bbc4998ae30e5e08440a7906c845f0cd471682a70e7a14042258617089a03ec307810115ae2b2455c8a7912662b7c039821100de03340b8877715e22b8c33d855d091e1c6435e8d5d154e2b9c824822e82e30e7c3948393132e05c43f08aa69e5f24e41cf88f68fc3047c7e04501866a0a9c225861701fe03ec88a8ab315622abc4938a731d9603341098777156a100c1ef917117b221b2201d0130fd61f9c3f0880908063dfc2804777829e1dda793c857188d24be10c8735125e247c79389289e532b3c1cf898c9e4f3234496477782e61fe43bb4f25873a0e6c4ce4f1d95e20e745444073876601cc1218a989c5b3c745dc8f1d0eaa27ea70ecaaf06ae24a26ddce1d1baa36ec1328de89c3b3874135825d1c593c7607f861b103b3ac440e8ce8893f021c24f4c419882311a5dfca7f151e352c4c24bb9889a281a12fc07304be098c12e8bb8953b407455e833f1539097e0398bbf04be302278acdd91d0e09b46704f139e262af41ab89369e270d641ae89269b2f27ec483834113ed333e134825d199d24f649e86791b2d3bce544911514fd36b656b8a79140e2a6456f8dad15cd006e1e2801a9ddb3b2c57d893300de281a765c92700de27ea736c73d0c1a1a6c3614e1d9c3a09847364e1f9bce33ac1368eb49793133c70f46158b9a172c30a8613114e2f2437086089d9306944484ec5803201dc03c888f16d6075c0c081771e261ab259aca3f068a2cd263fc2c918fd39de26584c716e5387e26a897a9baf387c6eb82611ced36f6132826b1b7921ee43d8d189d1b17b48654e6f87620812696c0190a221bba4bfc97f12d60d0c4b74235846a34b2086c6b3004604340c44e438b6a157222ecd0704d2382a056c74d08ba02b270bca31222a291a6f9cbc50d4936b62048122980f36b46034ded94d61d5451f4dad88523c5227ec4fd090536a672083f117aa42ba186c30d1c822f626d2ce0904de330a3b5cd071e06382c18e8ee084ab09543b582529b33134457d4d9596e62ddc4e684d31b232dcc7d78b509acf243c5298a55027628ca6adc1650d0e0b2419946398c72120a6abc7390ddd28b62e585cd0dae28b267dcb51222a2dca67cc1fd03de062266dc1ef03fa036c0c68189007601fa66bc8a900d625c266ac09d05191a4e2a685d28b771cac34945478a8e152c2dd8e16812f025c22246358c5e18d42414cb799523b146b24cb5883e3baa659c7170e121aa2341c5670d05329638d81ff0931323e45386a4991304542de4c4b8d92312a642c00b01751a2e6bb868b1af531e602f83f6945b1a042ae497398f232942008d66828f1cdc3ba40b98172051a3ddc9730f7628b263fc35f201d28a61a08a288e271c4c12c4c799aae357c1ff8ca28c4f0c9c2ae41058c4e04147798e0c93cb17b414880c3076a17344f24c778426228a363c6c70a691a163ef83f487f70fec6d48cb907fa36b21fdc68508020fec65a468599660ffc6d246818d0a1a0429a45f58522030c2fa85f118db2f146d54c698b66157262dc47508c5314e34c869f0ab930667048df307f637f260accc31c1210046f94bff813203825f8ce6b1d621a2c7594be5843607425f0c43b18892f4e6368c1919ee0fec67d4bcb99aa2f2c6c88cd697970fec1fe8cda9793229c3534bc19aee3f2c6ad45d78b4e1ad42eb4b9b97161c3c6cb4b95821e148a4e3c571138d2e2e32e8b898e6e1bba5adc1f703de07525a4c70f0e0a1a9a0e6c1cd038e0812593d0e706dd2be6020809494ef39bc1808d9894a3155487649e5914e19824f1c18302f6024a4f0c18302f6081217cc2f91bd903e604980ba81df03e407782048f0b17843c249dd8d663dda4eccf1d14f629fc1a18a8c933f028c0114759978612da2a4c54900661d620afc15f0929258e31190d892bb027c04d8750929b0c0475945bd8c6e0b4a20ec4b50b6610721c1c3830519000e04481b9005a02bc2de80028c5300bc31446c387621b0c2ae49498112127a4a3c349151d23fe07f87828347069c0d18022916333a41fe8e9e9123027c20d488787660564102413b996e30da096c12d02761242429c22101a60812428c069041e0d5c80b8890908f06ac6b0484588261b148ba8444907b0d7c7ce483789ae420c383850c90371cec26c850c900b1244152428b85360a2a1fcc43b07f1017602e8059040905b6105834d02d91fd65658ac10b7e2b3a25dc419082e16cc25d47e58a9a211489b40c18cf61ab202fc0c100bd1f7e0608bd28fb7030467c47d18182214a304c0c10c111866060861886e703041b945a78182169a3dec0c10f791ad606086b48027030400941a9818206a23d7c0c1108d1eb60608bc08257030409540938182024a31ac0c10c6918be060862e8f2703048a5477f81823f423bac0c11c851d4606087508acb03042b2448f8182123a31bc0c10c6d1d260609086822f030408b47478182)) (q (ReplayFast.packedGroup 6 0x3427647bb8f76294a44bc89713760e741cf89ac94530bf41738dcc922f28a41a6834b122d28a64a18357143524fe1ab893e9407280c514834f125e2952514ca3306a62d82501ca15125e2c4212bc01504ad272e18c8a1293772c4c1d089c4912f27ac5b3839b165121864308f0688233d1444b404d9cf633840268e891ce633846ec8e7b0a8a0ff420849b9823208124d9c06f19c11fb63f689ba8f771eec52b496d8e7a1a9a4aaca1312e2291c3f48a30926f27241a389b28fdb26e43f64931926e24c24a4cb3512a924f6514891c83c72c645ba8b4716ee078c59b493794560e7c1c88a2e926326044b6896e925b2f346cf8de505d2394a18eceb11bca33a418e8e9e924b348c2148e008d1b1c8c322868c92470dfc18747af8f5e33aa05fcefd1c0e3b7405f8d02911f10a44a4483d907a329c2108cae907b10bc2118d008fdb2cfc4e1839916c5045e23f81170c6118e631c84868faf2694587839f163d1ebe75a8de7067a3a823d5c4cf09a2272a3a6c39d14191a1e76089371ed62af230cce871cf600146c683ff09eb43b467044038896100a242c7a90cd908be547822f14fd1136556848488973c947988abe880b229c8984403977e2a221cbc3a304420174429825686eb1ce437942a795ce2ae2121cac9222a2aba068c0d11115076e4538c8f0dc215720b8c353125e2af2089c09f082d02d605980b5004503c66f28bb31d2903be7978926819b0d5c19f892280e70a9c716807313f603c408980ef141a033400c84050f5627d40cf8fb0822703c403989fb1c5a0a9c48381db141a044c066c96707220e6c4fc89f50d7e05c42e580cc822701cc0ed8a0d13f60a9c4f98e2d089a112c5038a01048627d41c7834d13f21d3482881130f81090e03989fb03b628342268a070e6a084407883b30032090c1df84f1066a282c1cb867d0c31090e03981db141a1f742258a010e7227ec10880f107660a9c4f987c90f821fbc42b8243029e280c343855d0d7a281435b89fe83b703c403989fb054e38b41ce839f072627d44b389f9043a067c1648b0b211103c60398bb900e638b44fd80f101de28344fb801903b6259c1c8839b13f227d41d886bf06ea282c1a187390cd21bc42608afa86eb0d9430a8b8a83b701cc71689fb01e227dc15389f3089628041ba89f5071e0cdc4fc874d03b61f244ff8da714090dd600c8402826f0cd488a40ef844200641ce839f072627d44b389f9026e0ec40cf8bad01dd03c622680f084870a9c03989f31c5a112c50087d709ea09d41ba8fb681e301cc50389f7120e27ec1a08073018344544fd4073889a01ca058c20b077d01ce30d80c1054e01cc07880b104862af453f83531c5a006455785831d0e1ebc4c587ed1c121f84171831f1cc51fb607a818121811ebe0ac888e84872af453f835314e62a4c1b482430d22094c71047ab844203cc443440582b2396c41e40b180e603c455e8ab9054e29cc0608221155e02c454980ff02b20d7c0c640f1803203c42028613124910160788019110903c603980c1185629fc7168019157e0e84078898a82e30b245a740cd8cd2355a039c0cd1c5a01cc4978171222a10120f0c8870d021eba0b8c0cd00e624bc06082211c5a1fb488a815915120e3c55380f30e9101ce03980cd0182088471687dd02e2078409f80ff222a3d0454e41e1959235744cb8aef091e082c1ac872f0b0619bc61d4171819a03041108019054e112c09b8e5b1e822a740b8911514f22bbc54c8adf0b06090c0a487ab188d044e13a907480e70334716807315ce38b4409892c80e703340608e2d00e624bc09c889302262bec78e411389820784089819f155924be1a58359151901ce06680c1044238b400c82a71cb604dc5d68f41153a445453c8af100e60e4c553819f01df03bc7e0492d93360e7c57b41c187220702447c139111e3c7a201c2211cb604dc5d68186819b00640668613080624963d4865b1aad100e0608e2d124a3c946158402924b030400c80f1827203c4447c0f5111e2f92066c019019a2216296865b22621c3c33c88851aad1fb62258e2d054e1fb488a834b067e29ea3f6ca89071e2a9c0ed8dac82e32b2453a8a9515861d341218c40819b1cf40608e2d003203340b84403951e08be1cf898482e33c94573817118562efa0b8c335067e1ab433e8a9e819b0334078c139175a3c7a066c22101ea03c476240c18c360a9c117844b0c2e113407f80fb0c3a03344938a73155e2acc5588ab900de24f410984030e5a0f8455e80c11569033630e860f01fe1134225822f1c5a0a9c0b887ed125e03344968933124a24ac47b848f09a219ec7898afa925f3874564898d1582134488e47ed95ce3cbc3cec357222905c630e80ff089a185c225822f054e05c43ce8b9b019a1fb4496c35700de33942c180c1123f445457747ed923e24cc495892d12621cd410c86b709861fb2066c92f06ae0844037911514f22b7c57180cd0eed2e6e70e8ac915822b1c261911c82e3187408080fb089a112c1178e2d054e2e6c61980c11e262c340378170986724bc037835702e124be4978932973738745648acf0c9a2b0249ec213191a30cc55a8809127a3c9a586d115126524f6120824318de2a4a202ca890736265a1cbc93d173508be7168335045e0db41b7844b089a03fc07d860f02020e5c3438405161a) (ReplayFast.packedGroup 6 0x2be459887631a0e32a4661849f19b12cc616c806f16620d5c0378aae8ac316fc2b08a0c96632c046ec8bdf1ce5117622e85bf12720d5c55f4b1d9f5e2ac257cc0ab21792bde63783f117aa15bc1984ac78bee21724d9c61b17211eae1fb80150f5524fe2108ee6922f01cc05e42699e2a369413582689103330c1ff8dfc90bb037c15247ab80e632141fb476385360aa2248c06911e10a0e14184908d2f2cc40b0469381f62be22e7c597068a2d842e745a186fa06b22b0c5610e6e19744f7449985660aa407982a48927315c24c426984d2341219ec283055109be2df89fe829b0e7460e40ab999e1a4a026cafb14fd00060a680010156281c0ba89fd120e27d42608ce1062e01ac0398dd9009a3a2c17e87cd13f5013667089fd009a3a1c20084751ce5013600280211f06164c34b869d08ea19242b385d1009902ae0558921150205d44d940ab815601cc18b8ce104de1eaa055c175000a02ac78a404f809e181212fc46b009d0006000814d8d0e338449f8916809f3d7c3ec8493092a15c462b400182ea013c4fe8f150002013c4fe825f159222040ba854f029a01cc2c5831719c6194432d885d159e19242628bc3158d0536000854f009e27f40ba80ab8b2615a485e404f82ea1a2402780051d0a33846ec8e87062e100401480fd067a038c73987991cf609247a787631cfa350404484270155013e0ba804f00e61682027c0010d2e1a742a781750b2615a485e85670ad227d4503890714121cc40108e8519c237647108e7b0aca00a403583fd0ba239cc7448fc90a8a35046e984310f2231843d1814d009d09be131826f062e330c135861b1a0929de33e85fa84df01cc131c263199e09a41358a771a09098e661826f04c638246df8a778a9e2fba49fc0051e2a32c485e4917862e282c4fe80730df2165c74347ab9a120bdc66146939ede330a2d1c73d0565100e2d18de505e63832077ca771ba9000607780010b410d466ec8e6b05fa3a2a077c0ef0d0d0c6608a82d482eb2c741a8893e82d7186c15940ef88c6186c159800181f62db40718073188e118c1a286930dea03bc000855107ba07642018e6a8003118c1a286930dea35046ec8e6b1d0a3a2c7448b0105fa309400040ef80e60d143498af7063205d42a883dd03b230d476589170f563ebc6d8816b01dd05d636f844f087632dc61a8f0d086205d2623cb6d00e6165c3438f151bb239ac74582fd13e931066128a8a986b32a468184311a0d30ce21d894496db2db434385a096db0acc4dfc61b08c5168618b8ce0873324c42d089bf0afe0e625acc415168b120c2548486962312cc240439998662d141cc8b6c85572c445ac83a113810aa615582a88aeb19f42ba4b559cc236c41748e068c5f1a7c3178c348aeb22242ba4b2d96ee2d441cf89cc964b2d5c2bf8b5494d342745344b11873a0e6c4eb49bf926216842bf89be938700e459688048923124474041a5834a044a2bac5750cc1269e4e18b11134e0e7c5924c358d96314a155c07305550eae18283aa938730d45b183a1138530d61cd8e30986726fc4e44ab583ea2ad25d4c5ab176926e628e8fc2822b04544dc4b6b8ba605824d7c73f232126ae1b783670e7e26a633e86a48e1b26ac4d889a9135e129c4d346a78e361c34353441f9ce235c45d4841f1a7d28f651e8b6a986327f4566857f159517462a985a70dc217422bac2510ae9250661889409843169c6104bdd979a105250dca11222a286a58eca7f12420d5c4fa494192820d5c58848258906121c5ee84a910490b467fe86330233046408a8e6f05a1284e5468c33142615fc58e4c338b06451a2d7cbcd08350d461a8834b124d163e2d785b30cda163a618c3510696253a610c65b22f52f362d78c68939712c423f493f9862241a18cc9cb063224fc5874bbf828e0d9a5dcc7750e250476088811c97671dd41b34bad82c21cdc2e986a4975339c469d4b9b89ca417251ec583147a2da25b5ca3d14752d9e37f902e96c3229c2b04b4f868a1a4a59fcf29155d2cde21d911317ed2cd639f86a496631cdc3784a9183de11124cfca91133d252e1ab833f12952ca639b8c8e963f3f7420c84170d8a314a586cd75036e36c2585c7dd0d6924f649e894895ef24ac59889fe819b03346cb46d5926a0d5c50440018daa06f400043458a4e147c2c940cd819a2a4c1a28926924716d4491828c95cf2c3449349ed8e1e1c14352475995b624ac558813b15ad119623287588c7318e433641db8e6e076a07bc0f713da160c4be4a3d8b0215f451e45d38aa61b9c2d385d2955b1cbc5564ae395b227fc2bf8ada8b873ba42e18ece95bf1ca4748402d9ba200b46914aa5954a2b7c6fa84271a392b7e20f84231a492a9668f8df1085a380a282cadd15ae2a0c4c7850515492ad60f681d08d871cf436140a985f602a2556c35b18a9194e0ac8652800f0b9c0034aa7828a31ea4f2c01916d504ae10d812a8b97172c4f24a9f83fe32224edc4d113b51b7626486dc94f30d6c610452f8e663f3a1d5c52f075521162f7884494ab18cc5d44853876a214a2e6c5cd0b96006429a4a2f841230d2115c0ff0fc10236115808c9457086c814424b84ce092a446cf451119241656b911515611eae48287ab09a2133c1ab898093770bec17e8d9c935b3c4c87b4099813202743a844df8906121c26f846689db))))) (q (q (q (ReplayFast.packedGroup 6 0x5540c34885910a3ae208dc11b224124be6658e1504ce371248bcccb05ce32ea458c0a701cd22467ed85fe910b28a470882e31ccd2106442889105ce2102448ce6505c63832442ceb31ca60bac6f248638b56224208cc11905a520a656387d90ded1f8e0c28d23085a381a3ebcde71b1206e468d46a7965a36520b8c1710d4d07260e480f88f9f02741c147a78f4e25fa3ddc96f014e22e23d3c93706b20cfc4da4771919e029c4cb474d8552183c15246a793f6282c1a789f480c71acc03146919422287c4b48c871431024e049900a822304443d6466f858a2b020d8c3f107e6149c0d84393955e2a8c1c98ace89e701cc279465596ea2dbc5e38b508c2b19a41f346138c2a196c353460d887e08122d6c9f50e9a27ea1ebc62307ad15ee47b8341130d0e5e55f911515e10dfe1bf8396812f2f343b840918122025a155c2ab0fad0a1e1438e43175d15864629115119d151646288d306b62282271c09b0409127e2718545093e25422a2c355069a2d9211dc23b0a8a10b42178e8e8a8b351c2158d428a5f262c05388c489f33c3c6a48e9b08623a5a271ca8d16260d6c4a1449f869e2592249c6550cca14d213bc4e3226508fe2638afa847739e473a84311a7507c62a2823b047d02ae4588e94803f2f6424940018002007c05581df8566033611281f08157185c00fc01f01560004066873f135e118c23a8f5d1fb20c5c27c40cd803e02ac00082a903be01cc11280d3019a27f450586f904ee3e3c0c5888707ba04fc4ec800484ef26b474341df803e0004159874103be062c134c22308ee1432066c0ab04d1007e0558001003e062c066846308f23d72066c01f0f4e3e3c0008223110e0334125ca9d222d033600f824b05660004111818d10c602ac07d844917aa186461887e31581007e010824b01560004159849f0e7e26bc7cd86ad089203ec066866f0cf609dc67087930fc618644fe8acb12522abc54a8267152e007c69c449f8156092c4d6849e895b16fc5e9445d8b022bca125c00101561d04256818b0446143463a8001095a062c11187a71f1e221c125813f13b1092e00080ab095a062c11187a71f1e221c3a0850d031a111c4318bd508ba0aa414880730bf2338430c89fd159a231c5578ac1152a2b1439782150fc60efc2bd824b185912b600080ab00e60c5c25689af09f3033467044f3a16a02f2256c07303bf0c5c4d68ce08157000400c825b0e7e02ac2a8861b068a0acc4538fd908ea42da055c00104b61cfc00c85770552186c1a282b30ac2089422480f31fb203ec25681df09e63e3c0c688870d223fdc306818b00021cfc09f888b153e0a0405582b689e703340ba867d1e99077e6408ac113fe2ac456c8ad104ee14bc2f0886310721e540ef8ad2895b1cfc010810f0832105424c8015095a2ee213bcac113fe2ac456c892b15a209dc297426f941209bc50644bf919227fc034892a88bb03ec3e744039292252c49e43978b6a1b2a0ffce4115ed07c681d816083b7045416941b589c61bd2000c00108061a4403981ff036a0e5c23185531f36166c0f88019097e076c39b85ad08b90e5e1cb902300010e5e1cb8a0b13f600040c58967027e27d41cd834f1cd5100e20182b2897f100c0b081fe8807185c0ff42b793f627dc4fa82b713f107fe000902303fd0d46201835083ff06d4309859b00021eec0c584631e463c643488f9b03fe07c41cb8f8f071212fc24c8bb90e6e24c4503896713f63e9c50644bf836a184c231865b0f7600040da86131f1e3e6c0c5846308e63c8c78c83891ac212fc0ff8397023e24c45038967140a13cc27c47bb83fe0aca309c1ff072e00041598ebf02b2245a0ffc001031604e42e785eb036a00041cb818b1f1e07fc30984631f361cf43ba8f19071a11ec4b389fb13fa27e41c88ff48c2701cc00083970316047c7c78613140e282c4b389fb225e1d541a7839113ea24bc41441ff83fe06d4000839703163e3c154829b1662040c2318f1908c63e6c13a83891ac211ec00c888508f21eea598c2a9053607fc03981b5072e00040c5811f1662400c38788b512ce27f44ff8829014e355c23d8bc096630e5c3094829940e22d44b389fb13fe2834053839f10511eee36f87ba922f281c50589fb12ce27dc4ff83431b31184e5038a0b13f6322c4fb45cf80e611420ffc001031604e448b41b5836a186c12d800105663c8c3488ff70c2506d60008f8f03e206d411081ff0b9e186c12d85610f4e1a440c5823122021114050888a83ff186c000815b1d7e0aca0f8c1f103fe063257cc24f055124be67f89f88f4f07bc7ba427f84fe22f21cbc269000200847c7839715f1183630680730c27158424c460d85520acc66d860d0549173e2b38c788ac332cc2a78f8284c7098c64f43978ad20e5c0b54171925e05c453f4285850a0a92131cd4504da3462000c00104c62e4413189ad04d203060608a068a8317dc37b80df0f4d127e6708e871ce61004618445d97721262131c2630002184c2a680190b9d098e2bb80010032186c2cb834504c615442c98b610ad22be450389071412283410987310a0e203c416826f0bfd098e30d8597003200040da80fb2202150422e82631662127c6838cf5085e32a222ec00113fa28244ff85230876158462c42638b2e241c49a892b1602098c066845d14e2051a24fc0e305b2) (q (ReplayFast.packedGroup 6 0x18a42d08586884f000c0ed8477027a04fc23884268b4302742d046d18cda165a146d0bb1ac20a3436284b6884f3d0c37a8427108226dc3f18629a17624242908f2c884f1bd454784d31dfe3c043688eae817f01cc07180bf084e284c3b58e091aee3c143148ee8884f267c2138ae31c123c14328c2eb1cc5109e21884271dd50bce1799115097117162be85c48c7715540b082e10de112e651e8b2485e712e453382f28973160c2bf8b7e86f7284450f839f0ca1001e7238f05000e398a169d11514d10af631d82d283b712e411080ff200a3e544439195066a000c03982bd0aa23e0c22a8bef0b2e19b40ed84990d62041413a8a8b130a29fc105837b0e660efc53e87c30d7e45e440f8a8f150e0e7c36e8a82857b12e441f822101fe000c071818702ae05548028f95110e42fc1b489ed0fc2181415e8105063a04141c48512897303fc80282211f2a221c0c3883f00e6456c001830f02aa12e422787e10746395c1fd851d0a4e14a47968e23136912e607f900504423e544438187107e01cc8ad800311060c3c1b282d902ae055485f8167207611241f984bb0fc20e8c72b85291c46119c03980e30ed61fa425c488380e615547a181611342143c490468f93ea1a3c4ff483f907e000c44189f4907f0d9419a8073107e282c4b38a0913f61cbc10589a2907f01cc3f6ca0b0df227f23f4c7f50b064232347c9fb12ce1fa45034651942e285450f8917143912ee5698adb15822b6461c8ad089733be47828db3107e3822237ce0f04ba38ea001c47b000603fc0c5400388ea11ec00190fb1455000e07f800308ea3d741b186510cc61a6434f86a114520cd4237847b0aae0884039919505a63cb4610892d00e6113c0068f95232a059c07184b90fda113444b90bb15f616bc58b8a1107f622da25cc947217612e422682490639000e514847508de11ec2ab822102ce01cc4a882d9060e456c347850d08923d3c8768f2d0e0a42fc7ca800b001a0fcc1c484bb00051fb670f8de71caa36845f98eb487333aa475d8de9111e3542001c07301c60c741cc8efd1b663ba40018d768d1f03fc039895122b60c1c23a846f08f6059c3478a851c0e3bf41368d028d1f11ec11089512186061c7ca90bf00e6456c16c8a29066a11d423780e3152e42ec25c868f05860c743b587ed126210c44a64a9794521f8a515d0c314552a166d88ef71c0e3bf45aa810721b9299e2c08b80945b43b47ca4a298cd2196c4a8c47b0aae088487690051f2a221c1b4463d82c237ec1538eb68b7b18f42de48df8c7a254410788de9433299c52985bf14d527e614481131e7127c630782ce81e3210407849eb900a0aa23ffcadd131e2ac43ff8ad492a318f42de89508a0f1c9c28349e9940a281c2628a0c93bf0ecc5ee8417082a0c9c14249b199ee33cc2148ca291af210479088828b7b085c63b42cf859e16f20e4c0bd007e072246ac4bb09710eae53f8afb15110d2646a8afb11ad099e53f8a8915061934547411d890613741d5811d08cd06f666289bd197a099c1a481bd136126ee62583230d55227644e88fa933f35ec69b82eb1a45028e78880a28f732f243dc89808fc71f8c84b89df13d613244f4494d9aee32a41368d228f73134453542a3929a2a3204cc099111507be1518bfe825b07bc0fe812d03110b763dc89bb05ba0ec431b47d7933e1f5c0dc82e91a69267e6f382e91ca904c60ec8f110262267a4edc3b313e11ee63dc80ee8fc7276c3f1428581ae0a1220ec09f083927c639c8a2c8f170e743c549d98e6e34b24ddc0ef181a0b72269ca8f130a134c5444143958e0aba099c00d15fd028e0518023828604cc01149219ade276217bc31505ed218e05389fe90bb1cec82d475794fe2a2c4c28f0b1509138e3f089f485ff1cec26c8ec685c7218c271875e827704ec54641cb83960b8c552413b92422a2409d8a7e85f313a40b042f78eae1d7c2fb885d002a0962179cba7222a2da2077c0ef05ee0bcc17c8d8885e70bcc1788d8e81df03bc4dd8ddf05fe361a46cc217192d0bde17a82ef05ee368a1a3c359068e23624d1c5c5077d25364d1835b11f1220e4a688831dea362a3f1cfe10fc5099e1338cbc93b3003c02189f08147067405149b79d5e3c0417e8e06929b367c4a68de4936b003420d496580aa1e0a1fdc7d90dee0fea4aac4590ffd000e213800292872d0468449179fde2862211c42306d120be4178e94857b08dc29482bc859f0ec416742e385fa0b8c5f443fd99ba39641fe8e5c83c30dbc0f083688fc72e7c2658ba48c770b3c31d838a80c7018c01145bb8e7e323a1c8cb09161e0e444d2456d92aa2902211c681025107460fb81ef03a10e062be85ff181e16ea173c32106460e040fc820484cf1f8c4a182e7122e36e41338dce830b37a40c28e9887f730fc129856d00b211120e5ccd11c9a259421181cb05d63942054c0a907f5036606c8caa871f0e3c4db49ad8e12364a4bfcb5107362732497c7071ad10de61bc8186825304a41b447e3997a250c497460d976a18320e5cc4f1aa907160e581c5040903c607887e31d291bc636b86f092cb378472782eb1d390e061028381063105760ae83329297171469c49498e5245824a1c2e305fa337c1368e68927b4254536489191223f521f1c3e31ebe0da249bced31afa108c7774761860a1d82169cf2105a6) (ReplayFast.packedGroup 6 0x546820898c82130e9440a87cb131602be8c98966811b13fc228408780e6266439882130bb61c5c3da880f105a180c2bb913100cf2674300898e8097084c39885db10e621bc8a88f1b1012203c40a88570fce175441686030a7213f402589830bee2644507907b176e42b403384290112091c3ae80ae809714e410984ef075e031c42a8f6d021203ac025855f0b3e009c043806b0b1220843d18009011a42040a8874489fb203c2ea80690ef23b54270c9830bee2642259c07311561cb4507806912cd11f6032800088df16ac369446184c2348222ec9411466243c1a68a148583317c5ed8c090582308a215c42b1e1910b65ed842d189110ae21586751da1112e2ec80e6885710b42158d788863135c22f8c9d0a1a1c3c6c14075805201d203fc611169d003e007801700fd0e664c58bbb11550e564eb83cf13990c8e0b0832189ce115a17ec06b15cd0b2e1ca8ff4853b01744e340d581aa03ec0ec84e901aa03ec17e8b9b05522fe40d080730e860c3c8748323053a2b1c227429d853a0dca102c04d0579035615480d505fa034c37a87dd061e43a41658321054a040410284dd0b410bf6001836c81ab0c3c17e800306da0c84191830f059243a40398743089e035459c8101040a12642ae85b519a90bf60da80fb00060db416c830f21d20b2417e80a907323fd217ec2fd197a27f21ccc07301c602a42188249009a0e62218c0e30639001e75880071e05109e11b826d0f2d008e00c8022879f135426489d0872b418c5548aab0afa08ba0dcc1b921362c320dccd9f1a9a06e475743918e0231321c7c4251d850e1618f8118857b3c0c15e8d768707265c3aa898a813b0c8404e820486ff247c55e437d9e7e2aea0decf57037a144a1bcc31906650dce31b837f0ab90ce687a8abe85e72ac43e68ad6819f2f3406741cb85e6072c70b42fd9fca2cfc176c6bf0e761bba15ec2bd1c110b4e39d8fd885871f7c1fb42bd911e3ba2150c3910237046c1cd838e846f20f44d8422f926e35b46b141f9887a069604f81a503f108864bf8b18839728f417982d2831f151c0c74125824a3d6a0d2c4b5083504f61a58339152504a65118242823b0a84313409d813a0df428a8318800703fc07d904f0005046e59e89c081e3112c11740d1885632d2001c0fb01fe000c000404d809a1fb203cc25d1c69013661886f908b9000e07f8002808b12bc0894003809a112411080452076000c09f8179066a01cc0b082a910a601e42bb825b068a1a847ae8bb501a21e5c5fd80a105fa2a3c54585bf0ead03464d38ab115b2263c3c28ad080f301341108003008a04fc0108073207605842248179066a01e441b89f907c61164236823680f30134110804502f2000c154885320760064010807302c2112403c85f51eba1cfc23c84d70ab216ec4f681130f2603442dc407980320aa40b0813d027e0da403c824f1116069425d81a7089a028203cc2bd0fc216b2026c045023a05e4039804d00f21a0c8634079809a01cc0b08045027e047415480d307c611cc22f846d044201cc4d6892f22620da40788b2b00f21262078c045027e000c08e83e308da11cc0bc82a910a624bc89880730252395c7d6811b01e2144c0e5906281e33fd407841bd95420e544c5404d8006011409f811d02f20cd41108073009a1a0c15483e30042164422c846d08be1bd40de82378dbe1ffa0dec3730b1e106a026c003008a04fc097811d02f201cc15483e310a611cc236845f0dea013472b85a1037a16b415e404d808a05e4001813f025e047423082a90522030c1f184730ab2222423686f508be0cd40398499046e1f8c31e88850099034615482910186214c03980d083b7113465e411d823a01140bc807300320aa442981db01a3395c04e80d083b701cc0018045027e05e408e822100320aa44298021025e113c59c86f7158e0dcc445824f06d20a0420d914103b50a0625784b3096a314c23e41db8836216c0d641859eca2f2a08ec04502f201cc07982a90042214c08b829d013a04741a283830da10476022813f0c0a0cd4115868e822f18141528ac7168502866038c02810b02146af8d81085635f2042c0851dae10b47844085886210bc769404580e6000c11090bf0142045c0b082a906ca0b640228019179e456c042876305020af4054c7e112610216001851b0442011400c8bcf010a061c85f807301c60de4161811d01522cfa08ecff51862061208bc669061e047424340a9984e02a45e040a18442000c0228019179e061c0ac81551f2a40148ca90bf00e60da415481db1cae0a0414e80a1022e113415e86a10c710af665e8ff513f9045e08b865b0e6e137427e41db830e05641b4801902aa3e548ca8045057a0de40ed86a10b921a6c3518b45158e2f720edcf95070a05641b48157200a0cd42fa82a50746271c1709131089a3fd43fa8a81155e26345678ac105da0f3a08bcfdf022d045638787050ba101e61d98887022a168203bc46f1bb5000e07f800103b603d40ed807900ee000c09c822113c90bae010820483b703ec8278002817f250c05f86511c1102fe44082eb19ba0ffc72e400383b604fc2388477030204bc09e8003044203cc2138f5d0892143479683e306d21c1c384851d110e0fc41b480730b2e3d0c00c80fb01e60aa42708129049e069405f44e189c22cac24c44e189c2))) (q (q (ReplayFast.packedGroup 6 0x6ec57d419980de0844399858104e206620e4cf9b0b362ee207cc1fd039203e401c9004836f06dc02542f9866a000217bc0ff22750b2e07d83230b090b1e1638f78812b00e404a423d80aa012207ec53f04da03f41ff823c858f278c61442c185820e841cf8a10858325a41ce896e850301747fb422b927e3bfa114c70713dd075e35f86f2822f045c37b402383ae067401141cb96921bb2098c7170e3a26b42e990a88257392c08981d2819b16344f6401f803e2ec203bcddb1b8201da00fc0ff0002185c0b08101066a007c81d80c0803f185c0b081310a9a007c20783610552008408087dd0aaa147406680af04560a741fd828105ed033630b80cc803f185c0b08021020203ec09887dd066a03fc16c8003025615542a6836d058208ac72b8327223e1ad416380e3003e181418e89451fc9007e28e801f04520b2c67d81cb0b850b06001903b015e359c4fe81cb1866170a098c54d0aa604c430b81610dd20dac001836f13520d9a098c0ff026200020a0c39b009504c600180e301f60b0430b854d06de0d9c33e8bac8257185c0b082f90aaa154c243838305f204ac30b85530a9a149428f83af033e335407f8f17125e26b45d5800100060aa41b7836d093205041278130875f0e0c17c812b043a075a1ccc00306cd0dae07f8000858315542a9854d0766317c8669031109a24ec1b5842d05810e0e07d812a85f3185c17c412b8c2e0c8a03dc03b025601ea173c4d509a22bc2095c177025504661738118837307640dc804a86f31d241bc434b8a1a1d042294299815e0a5422940af8b9e113a043c0030565012e02588f700060acc4b38299010e02ba14cc98b009623dc1a5898518560d644cd40879316021c02588f7000622ac4328447133a2b7c4c84087931a012c47b8003010e22aa057c997131602bc4c3804b11ee000c45582170732267428388150f961d3c4b340af809623dc00188ab042e0e644ce8507102a1f2c27f80af133619f414c8382815f262c02588f7000622ac10b8399133a141c40a87cb015d0e664c583af12ce44541ac839913350ebe4b3898713160cfc88a43998cfa012c47b836321710a664c5804b11ee000c455899d01e221e463f898883db1c9c0f68624848f203c0f38fe28097012c4cb89670f3a262a0ffd01f03db079c80d419986ae0efa0b1c14f20fd0546108867106b60f1a084c0c90eed012e08488ab1316012c4c9814f12ce0d5c4c6907f10a21df44cc85d510d60662084c98b0422012c4c980731332259c1ab8d390f8a1dec4c6814f221d012e4c68109133607b4455898f02c626642248991044a059c4c582110096260c0a883350af607fc5ec41518e660efc0f287c9133a1fbc40d81508097262c22489910bc2089402583b501a60a642bd824685331cfc5ec830d1c8207fc31b82e71ab645620f6c4a102c704244cd867b0e7e059c03988ab041e263403584471322032414c81630a1a262c0f6914f07be3b543b387e708721bec76c8966853301cc455804b0aba14c4652898313160f7c1f5416380e602f44c78447009619ec39f871504f20a640b1851d0b16175c59a8475010208da14cc6b1098201cc45584471322263c22c84ab132a10242518c4310010426084898c83cb17845a541518d6e2652084c151021222aa0ccc4471321054603989990afa262c0a4c35b129504264c5808d841e01ac397835b22c63f9a025c98d0096266c046899900e617ac2f688ab1322260c08488f700d6083c76a87690ece1dec3fd87e703323254809898713260f7c5ec4109811a26642f689830bd6264403988ab0096266c4c68109132e05244c9867107c231443f587f10ff61dbc24681dd010e3b520a4c08d1aa62662084c08d133201cc455804b0212266a046c04b133626342ed8717206620e43f781511156079447b8149187202345db41e582a222ac025899b0bb6263481988390eda01ac1078c131daa031c27041518096266c4c6857d0bb6000c47b898b04220d6c3ca404b8c1e012c0018453009617dc001860f0559021e036896680cf032476a87f90ecd012e03385770c1e266402589970e12054411284491fb240ec043899082a3019c47b860f131a22ac040806b08a602f48968607087a08dc4c740678c1e26640258997131a1c2438b80670bde264435686a5066a18fc898815080cf019c2f989910a3a183c4cc804b132e2634384871710e21ab435283350c7e10140a8c99d02a23f641cc415189ae26540f2898e80cf1c2438b88711be5012e4c6887109fe012c47b80031156085c0a884c100ce26642f585e70bda17a44c88983053226743938c8d18da264c34a858c853317a42f3871d0e221c5c28886091031019e38b82992172019a14cc4ff009623dc00188ab042e26342ed8335048f262c6ff896680cf13fc02588f70bb6000c455821700cd054627f804b11ee000c455898d0bb605444cc878f0b02259a0a8c1510e6a262a0a8c4ff009623dc00188ab0bd6264406485ed1306085c4c685db0e2e32345eb808d93260f7c839408789ae263c4ce84a71329012e4cb8151133602344cc8087009622aa046c99700e617ac0464151932e05444cc85eb096626420a8c2130bb605420a4c9910bee260c06388f70bee260c2f589990bb61c5c1e9898d132640cc2be82991066090442580cb066a400c4c381491315) (ReplayFast.packedGroup 6 0x2b6c56c8ad315ae24ac3958213057619a40fd43ed87da02ba051c1d90032028a12cc2910186222203dc07b055105de1b38251093105d633d845e82e305e40bb8000827b023455c40f982ea05c426280f9027a27ec19b89f680bb017412c44c593ea29fc0ba8171067e03e453d411d823a0db2115c44d177a3fd45bb8b7116e613146c840d181a208aa1e1c70f00e6022c05e851d0786151c247915f100a0a9401f8b5a8b63046408244db80be156a218c77115ad062e21887070e0a062a244c4db0342087c0e9401f8c2e007a1f9c61b09110e3e29d8ab881a303441c78ed0845708ac76641c589de16520abc019001600540ab81c513b9097602f83f280f3097403c417380d6083c406880f0ef617540b981e70205129622c84a484e3085413845af80be17022d5c2cd0d7a15d21dac05d0aa9099639791770865049e025820b04122312014cb210052049a03ccdd7076a01e212ec5ab04ba16bc2178e1304ca370a2d7cd2704ca345a2d5cddd085e21ea12ec25d04d634cc2178e3c81ab344468782611a29008601080d488cb0084232409b8042026a2d3c02113c1168e010895c86f300841bc41c980420722140c02105010b0e01082c2813b008404e4119804204621b9c02106e50476010811c8b430084368409980420262171c02105c5071601081c48b37008430641118042044204bc021012d073601081cc8b230084317431980420c622c7c0210b5d162e010858e822b008408a458980422eb22c3c021179915ee0108b0a8aeb00845ee456980422c7a2b2c0211771157e0108b6a890b0084242410d804204322aec0210c69156e01086848aab0084389454d8042314a02ec02100b9151e01085d680bf008402f454380421f6a29ec0210fa114d601086b48a6300843d6452580421e4a28ac0210efd144e01087508a2300842b2450780421d1a27ec0210e3d13de010871889df0084336445f8042198216ac0210bc90b36010855c8317420c22f91228207083c81240f99856040c7dc836300060b3407c88670a0e1a740c58021001e0b543d68e8d08a90b3616683630cfa000c277896d056513be081867d000600647d484ee859b3ee4166810306c6006432f85070ad213f429a88890b6240fc27b8f8e8a0f0d8c33e80030bf60aca27ec0210ad21b1c32444ef8d860aca270c251055103e633e8363000603e415943398c420ee45f381c18096070419c44b9897228f4518429780420a5a1c8d0410afa0e421ddc35b077512f6104820b129e000c46e44b389261bd2009c1590025129e1118f40894719ec84144a18e8207c20d8c43b0361125e010803d21da13b43bf851f0aae106c5da8b1089231244529448d8c3637e2143c48f050d12262a88ee285e324ac560806f13fd0a762e3829c81eb008407a42ef8cde000c49442db85de0b6c1788d8484e3160c1384487841e454c83f416fa0d205ba1d8c3b10cfe2272131c87b1f42098a232c5650d5902c639980b088b701cc0018918811310a404440d580e6165c06a445189520c521d9c00301aa0ecc1b640898b3a02247b3876518d5049649e8a4a820f041c092444f842a19cc1384433841607a2216c0ff227620ba212c0031f45108647e88ae858f16ac21940f581ea0b1a206c42700110f96268804a85f303fc17c43c58c9e0cca113c72b1ec5026e29a86d70b4e1bca00dc09b01b21062004cee908423b3c212800908ee36ca004c42508ea3c1400484691df100267048ee9085a10343118107060200cc11383c5100e006c3c8855b0fe6002422d804709120f941fb8ede884b3ba42128efc8873183c22b442d9eb61fdc3cd8806881f000c039908a8797150c1e5429d8a7a403208bc0df022d080e38d829c819f080c06743eb8a520faa0f7c8df09fe16f202cc05903dd0a162f88284880b01cc00f4219843213fc480800311b10fd61d9857487d7148423240938042024a1efc907000622d21e9c22509ae04d20f8c22309ae1432017c02f03e1091e123901e878f012c43188b48763081c104820b1145007e00f850e8753125c24a856f07e905b6108839b224a05b217ec2fd0ac10e361c6872d0e5e2d4a1c6cb810e6a2d5a03cc0791bed0cf619e87330e522e8219ecb5f0e4a2d8a167c75b09790b2e02a8f72852f19b400042758c2e0b2a0c3c4291b5d03e639e86a881c31d3415940958436000c1d8819f027203e404a81870f7a062438f869b010e006436185eb0bda13b4070409581f204e400c8095031639b40434095827209d40bd8a7102f6000c641809520a509d607c8139033e0ec410d80030d42062c7e080390efd03e600c80f908c63e6c82980870bf619e419e8bc481f304e40cf8be504ea000c10d817b0f7a0ec407c4275827245f40aa821b10060a5c52a8b4d04ea0aa414d87e0852f000c1598dab13da04e48be815506ca086c401819f0e7a0b3c1c44275827240141b2821b0762000c13a8dab052e168c08c4297878e09d609c917d02aa0d9419a821b1006067c1d880030c7e295440585ad010e27ec45a8a0d042a1ca41d487c10f86215c40f83d3071a314c13a85ed0bd627cc14b8a0087a7283435886c90db613047ae89e8878f067c4f68388876b36f46eb43af80060dba1d0c92d13e9046631b8118873f081c1058926870703bc546432380061abc3a082b284e31cbc1ac8c3a83fb)) (q (ReplayFast.packedGroup 6 0x50c469438396ce3fa21bdc919123615f4486433f8456114a041c67b01050cde7b8849284d319f4331896c80a71d0403988ff0102014c13487b283bf185c0ef431188de1a9217ac6691d050b3e21d80af008a09e4285850909b50b1e481834d139109d650a8a33066e28920b4c2cf0c6100ae0bc817f05d5009e0158169197e009c68e403381e20372016c02d0066374212bc5ed0bd217ac12b8fdc84c3294c4af835716b905ce30b8452829b1c9c16c814d01f205ca0a6c2d901f2084c27f814d0f6a459c407882d156216fc86b80c0829b053411acabb00e623120b9c173215507ce56c80731191060e090804a82bf1ca442f8bfc81df15f41e140a18b7e1c9432280ef109e17f437e80a081df191438086ff10921a32050c8310db1009600f80dd01ea009441790571c5e08d42178ac0804b03d407f84ed003e037459b913b0142415c28d8e2f004a3e243e98f811bf217e41e58de31c520984754401f81fe007a06ec03d045a057c0f9842501ba02bc0af8fa3030600f41918a51036a23fc27e8051001e259406e8f3308a6183c30e84a101de09d418783231c560f1c3484275a25227aa0d3c30f0845057e799815f034743ec231415f94a2068c23b847b0dea03747998bf108e200f400c88ff002a015c02a815f1b7629645378a5f14920f847528ea30d9e3a820d1cf33007a3cb42ab82c681bb00f400c8b391e6643b428f85210aae3e8c13a812f01ba144c09f818108c62fc4546833f034e06ac0d1841b032d09d67d190ed0aae3ccc1638b39007a09d416fc1830006125a163c31117e2118c1c142ad92c61522145c3631f4501e630b807884fb367c81382f505be372213acf73032f015c22040318dc200c20a1c0a7009500de10c820d1389001623e8ce10286015447f847d19c2050c02a804904ea001423e8ce1028603fc0cb82ad053638fc1488e8917de3a1c7398dd90a9600dc6a083cf04fa1e9479e87d50f22209c1ea8afd0b023e1a13ac14308fa338400281971ce6376407f82c70ec609d41568e7d1c7e350414888350f4a1f541e441978c2e11f4670814300aa065c30d861d1d0e07241458039079e0b2e560858315b50a2e0a1847d059633820cbcdd9032e11f4670823d0285065e74485f9028635041e78bed0b3e167471f828b1cf9050e0a1800508fa13d20a1cdd908fa338407f848d1d7a007c7448e7310861e643ea8143078235020a1cdd908fa338407f848d1d7a39cc42187990faa00dc00f8e890072065c1bd401f803e185c0a18452879f11f4670800521da2c021bdc3d91cf90a5e1e885c9051b3e8c000418b842a0324664900882eb088c85f407f89ae062a03ec73710e900462a8801121da0002008c25b0c3615445f783f30d461a84008807f1e5a003487683dd225a0d14154829700fa106c15f84b1051a0f3203ec297055215dc63986f7216a114c08080f307a603bc1528923188203c43868cef06f500462a88f2d0022002c1e7856717a2436c0ba807c879f080403f85511e5a0044006844b04b61cdc27783cf10ea1aec20d444b80fe08ac6088438879f12146398db720762a4422942718ce209c21e1c0091e1103be16c85b101dd0e561e18395099a132c5bb43c396e20f3c5be4347977e0dba19fc2d9198d0aee4ed85cb06d909fe13f834705750cb648e89190b7e243a15dc8bd11c20cfc46d427b800a43b2107c0410a2d00c637382cc805700c401580371935072e3b9891d06b628fa04dc20f0c360cd404d865b041e01cc00c86130395083e19a836b0565072e27487370dda072c00c87a90565026e274868704f60064107833508220aa415987390bda0b3435c82bb0dea075c333832d04a2026a15dc4110e7217b416689db057609441e18e7e882320ac051892e84f713a413d91330d0d09ee19a820f014613a44978023016b002c00a8af90821008e10e904d003202d401181d8841f0cd427d893a80cf053c107806b00cd097e37f8fe8846f07ac63e40ed800600640ad88111f32062402b84ed01d908ae59c822a846703e4779422b815e096c85a80730e221c24119912d04b6158c86380af01f6176c07f8577000608dc025839f19660cd43ca8ab1155e3b2c115423780e644b412d8563218e03fc05780fb000601cc56c8acb126a2824037822b846e0f4c18d41b3842a09ea05dc44b074900fe30d822b09e606cc0578073012202ec01f8041011602f439e855d04be0e9e8b884de84bf01cc04880bb007e0104038804900021cf434c854d05521bdc15f89cb0b1d08ae00c85e70bd2182c63640b7815e02042768323016d06ce30d81b31e9e430c28e91710f5506ce30d873d00e602f4357822b08e606cc19a84c48457183c30d86170e7a006430285731c8245a433d9171074e111c16684f70cc6190c36281b304be08aa262c7e10181125630782cc88e717ec2d4800088df1c3c33d82c288bf1734376444180a211121a7c9251c150c1e090839b1b3d0b46183809d05a10cc643280ae8633240c47d834f11f108ce2a785110b25075e33282b30e7213a40eb82332266438a119c4e905661ce40eb886716b6216431982331056026c32d83310632086c1b782ba86630c1c15dc4e1066107ee22083f08147154c30b850f0dd609d40ec84730cb6139c09c846f03f6028c73f84e707da12520fdc47b08de047c375863f0a56) (ReplayFast.packedGroup 6 0x21c49a814f018a2bb42738af50e462aec108815106b607a40b7863f0f8a047c27287fb1e961202062cabb010e031457a809b15b224d40418ae509e22bec3e284c30ff62ba40ee90a6818b021c49a8ad9018a3332065c35d1411027655d808315ca3ebc04e8afa816b13546ac40978a0622c2041c083126a000c46880b515da0c8c025886500fe2bd45748abb012e321a05ac083126a13fc1e1408381062aec504879d15d902363268ad88107020c2738af5043e2aec85a84e500fe2bcc574835b1596023400288d108922b6457084c908123b9c553812a8107012c103808315ea2aec1be80b515360d046a58aed01962fac3e487bf190e133430f8ff308522b6205ac08315ea012c55d8beb0f921efc0b280e515e6128c05a40e581062bd40258abb17d61f243a9829306b62bb403f8f5f12aa2ba2065c07f15d102d67af84a515d1020e02580b501962aec545865d0e6e039457680831c322ba419a823e81cb418415940cb95e6032c5769061157623440468aca81972bcc61b80c5902a1f2c2788aba816b02d4576804b15760d340a08afb098e2ba40418c1715e502d6025820720c22aec4688acb069a05041db806b0f9205b43b6906e814b19a442e40a19ad602cc838409d957605045458aa906fa2aec565809d03ea021c49a864b06822bcc41d8a9a813b2aec67f8a9b06820d0c49a8c2b15e5025e0a18ad8811710ac04b80d080e3031405082a900e2034c10e800300e60a4406184c10822008c098904d0016005404580a5049e12640ae840522660272052c3671cbe0db2045c07101f6130403880c50046028420880b5043a076482e8d6b20ee0ada038c0c501420aa426082b30e7217b4038808b0822076482e8e7f091e04440528367056d029606583328117022c15482b30bda104414389c3014a02cc00040a581160aa415985ed0822123c39c8287014a14c44e1885916b6038406583670001032e27b85ed0522030c1978251057612ca052c2a9056617b439c8411059a1ae424782f5028a432416b8b5b063e0382038c4c100e20312050c0a1014a032a050c0a105660a5406240cb8142031445f80cb147e42d45058323123a023452540cb814203144f488bf14d628fc7c58a6d1126032c48e8a3f066a0d6c30d834d0806282c1348a1e8197085c6e540a1818a130405089e90342032c0728dec81970284052c4cf140d02860018073018a42d450580a114da247451f81250291028606290b5141613040018073099202841bd84b9014a01fc0d080e513fa0eec3e287fb0afa297455683ff192502961f08a44814342d4505800300e602845318915029228e2050d0b51416000c039807f0342039405080a512260cb4486867101961a1c0a2918281970e0422d40a58e460eec1ad80cb0f8a1f1c52e884b105a16fc85140a181ca01cc2cb8a0b043a000c5188a3b014205140e980a508490286505868701422842072c21d03aa05142d640cb94f2047c8c140c5839e1ee406280730006032c26484d512f225f447a896f12e20f4c07b81491415032e0e787b9018a000c039898114da247451f84cb0e66081c53283f307a6282c33881cb024a30f40dd82b8818b073c3dc84c1018a260426480cb12f103160e787b90982135426588bf07e6299410480a7018a3d7448e8a3f0c56039450f817f01d2100c70d40c5941622fc51f862b0e5e402406285e3123a1f1c250882d14da09bc09285fe818b08241c380c4819722a44b780cb11ea06cc084834d068225a40bf896a821322a410a849b084604244be8d390f8a1dec0b189708213126c21188a9088e25c466b810912e906ce24d84231416192c4b840cb92de085424d84231eba088c2508a0b12fa16fc0d9813f18c61e9c7ea87c51096032c4b841b392de25a4160825f0f15039651f849b07e622fc1a682d314b6039452540e9923a28fc16c88bf0192296c21780c502fe282a062c0c501920d6c1dd8671155a1f143e481b3187a01ac3fd80e907ae324a217c91d08060b4e0a78a3f117e111c525848714d9073e1f28a0709820b4c0e744258afa03ec6bb43e18afa298a0e7c4c1084a132c1598a05039e22e451887bb10ca01fc4858a3701ca111c51a41cf84162814432807f039e243444f8913014e206c0f584471fbe244420380c907c240e421a41cf940a219435e80190e76206c0f58f69085e196c0e7853c885f282c1ad800506de2ec430a442587ca25ec2129061141625c4454886511ea02344b7442592e20f944bd8db71152219447a806b010202f41e38ca8884725dc03f897887e7299403f8a6087d713dc35f848f0bd227620bfc67d0cc60d8485b4093800605fc0bc8092871f015407041dd88b22f8a0e7c67908bd01c609c800303b22164038804922f903a63fe876d0916079c0ee80e8816703ec8b681cf016604e40a2836e816702cc7e9803f08ad02b61af8365066a0c8c00180c107d60e3c1f988cf11a602b446143f3a22a2bbc2278a98871f2314549838f15790fae060858306fd0f662f6880487ab02d444642878e720a1a0fdc67908c906661ab8198834b161c0d2407d8cb601f20ebc56b03f5028e05181d687a3081c25e43bb84220eea1e7c53307d50f2e00c863a8793047c3eb4351a256277a118c8d706a105b61a6816c83f3161c0fc409984620262195c2c906550f0e00184568783)))) (q (q (ReplayFast.packedGroup 6 0x9e0a28023043a017401380fb1f8203cc15485230402017410e80731ac2162c78b82eb052e2b1c5ac402781f6008c10e82d900ba03fc0138fc11ac20be402e800701fe07645fc84c117c20aa488e8c9105222f4c0c2897280df27b45c4405d810a0dac0018011015627b46d5806f068e008c19a800700e6030c0418a1b019601c402e8e0b1e0e3bfc18084771b69030e1b58003002203fc03783670fc20c7c0038841046501be1b580ff0156008c008807301c60b641b080fb0186034c3f082550fb20a6c148876b02921fd4037816081a70dac0398083002202ac061800705b21a2401183351c2e032c038805d1dfe3c0c7058f0708ee15e46da82ad08d23bea065ca5322ce28ca061c9ed00462e22055c36b00460cd4008800701fe000c04283af0766051448080a5800e01cc0b14085a186032a02ec0830b7e286457d8a3e809b40ec26b808f0829009e21380218012319a003c2a901fe00041128073000e04d42cb804c800f008407d80ff044a01cc0038499080a034c02e818f004e418419a8449021e020c001850909ca135c025839f010a029412d85a1068a115434d808d0d960dcc2d7837107fa148c61380ab02161ffa052c073089203fc041833520c2000c272804b073e0214284805d01a6251402689ed22de149202ec0fb01fe418419a8449004201cc0038499021e101406980830006038c00889ab05b2013439f86a522de42d433c83f100960e7c04282bd0b0209bc3b5404d81f6000c06989ab05b211240108073000e1264087840501c60812003c0d3044a03fc001807305360004011805d0022029409a816f009a1d8400340a581fe0894000800301a6017400889ab05b2008c19a8073010609040bb84491c82038c284847702de26a44f683b5008a42d4830804b073e02143b580090b0209ba042c7f50149017607f822501f60004011800300e6020c120817708920084042805d0b4209e4291405d80e6089407d80ff0006020c1208177000202140118335089239040698291018615644a289fd155e2b0c49482110bc2029443487f5081a2b34594852d07ea0114293805c810b008c09a8597009a0212069c0ff01a60476011800081a7008411280ff01f6034c2248073023a1264087816508ea04d400082d102f90596224802101f603fc08e822500e6034c24c810f00060004168817d0e7e15340b9808d05d609740b2886c82fb04c4001807301c601341858c650579047607f800302fe05f400087070e1e1a6408e417f81f6032e23d80ca82fb000c07d80ff00e6020c12081770892390409880210002251419a89fd155e24a410880a50fea103439d85aa82ef24ac55889ff03322b020b9c13100e6020c1128003000214344a283350dc62abc5618929159e2b0410881e4804303fc14880c3000600840b9800082df03fc001802302dd008611280ff01f608ac3848449000601cc00089ab0a1a36ac011836d00420c1423b830d0976013462e40ef810601c40778a0a82e71c443848717035217c45e2836f0cae19ac12c416f80420dba0b1c163010505b60de91350899058e1bf824307222ae47ea85c506fd0586001840f12550576305843d067d007e07f823b02e6057411d841f02c2007a086c10d1f55058622b805501020ac40868223166608dc1d680f682bb185c11d402987fe00a2086c17d0076060400c85a3087e04320a8c00f0a2a13b40d6414f8b6e3a020a6c2a306320d5416341499986341c6768ca8828701c488d4131891a0804000412b8e82289a092cd5906ed045e41584f6822b084c3c64111889a037205cc0b3012602e2052cac31c4a2aba018c82f17ee3fd2011cbb1000601cc0888023022a00c40b086e5014a0d1a08ac02300e6101408884990552000c0bb85710af60eb2018c073080a044424c8c2f004601cc202811109320aa4069810105d605840578ba90a6a0c9c414402380e6101408884990552000c08a836d064e09441278023048a03ec8b4855f164e441c2cb804d045e1d62011c073000604542cb811705b23e8c071831d01c601cc0018fa3080a044424c8023022e0b6408a859706da04940958225064a0c9c0e08aa91fca2aac018873b05fe15f4171906301f60f2c117412b866a240418e8aa91aba3f941c88aaa824b1014039911f02c104560398111022a1a5c0398111022a101424c87e513d9045608a854c822f01cc20282a90222000c0bb90c709320d9c193858906dd008e10e8073080a044424c82a901a6058417084e7185e0bac0ce81a10ebe02bc63983fb022e0fb41938535004504460888b39015d0446388871700e605842af885c82130c8432d861b0c2e13a44f683e681ef0a7c443805c81d307dc82140e5859627fa065c4750371031678f813910b10276503890713ea28340a689fc811b16d43e74083810e24d404180c501060cd404681af15b2021c49a8abb069a0d045458a9b0cc619f485b809c818b032c5794083810e24d40418ae5018a039407488d11b6e2b2c579864b157503a60468ad9010e24d40418ae5159601ac0b1877d0baa22c2072caf501ca021c49a808d040e020c5728fff0ef61f145f58aba81cb2824043893500de2b2a062c08d035e2b6404ecaed09a20272046cabb010e1b540628af3009603940468af481cb012c273911515d9023604690b515d90316025808315ca) (q (ReplayFast.packedGroup 6 0x6402a807b0312004c30d83a30ae217ec125800480cf211c18a40598c36068c02c8053004200fc0398439015e17ec2d48c7519f21114641806680b3020401d85fb0cfa008439e803f00a635fc7cd81fb08c601640398439015e00643858f73032e196c5e284130fc601dc4ff408180421cf40298f9b03f6118c43e8073015e006411b800f0cbe05a202cc053004201cc21c80af0bf616a402c8081010e065c222809919f1021e6b0809500cd020623185fb0c5a3e6c39e81fb007e185c36f865f1f4901662fd85a91f361cf40fd846300a600840398439015e185c00c805919f21114040847f010e104c5e240878bf6118c316887d00e6003c23340818bf616a401080730e7a10e4057805319f21114033815703920382033c06709523e6c39e81fb08c6006403388451789019e79584ea80b3006402c85b917890166086843f071d014e0398080809b2b0456881f300ce2b4a010c05300e60204111800f0c1e186c026802100b2021c0ac8189007627aa043c04d0c3601cc22380b701c60204095832300fa118c0438479046d021e026861b00e6020401080590446003c27680190a0e33e4070407d80e6021403e827e80b301cc04082230e8201547b981c9007608dc67c88870495008603980810446111c010805500b20a6c7b98253110e00ec11b402180e602042238223016e186c0268021018626bc33180871c7209d2061c61701862e5450140c3810e2cbc510830918c5021e30b8b94809b038c03980810646059c2768053088e02dc3a085f900ca0084026861b135e1ab430c8f9b0cf20bbc38582a91a76351469e82631a560a4414e404d8256088c30b808719020aa420c80cf025a0132043c0730262186432a88e2804326fc12d8073088e02dc04089bf01860c8c111816709da014c01080e3010e092c00c861718c600ec1ea85590d01038e03980810446111c32c87030ade03b2010c0730102111c05b832302ce149c5fb8021010f18641778d408043111c0398081044604ac30b82a9016e26fc061812d019e149c5fb832300a6021460c8cc1078e09ac0108087165d033e293804501ee053a061c0f900a6111c03980b7010213b403280c30942105a061c6170bf232045688ab103e62f1c56d40a7846a2afc07382170bb240da052c9fb225e281a04ecab115b6204c56b409b91922b0403689fe8117029c82c408782b204fc3d94085a29a27f203ecb2f0f4e029c660406f84fa0b6c6cd82fb05ca371a016c0870007000c39e801708ea00444f6807d06ca36ac35286770aca23fc1b1823109c5000e39e800300fa0d8c1b289f0800701f423a8011004601bc03e836508ea021c39e801113da000c111832308ee0d8c08289f500663e541c483b503b5000e001807d06ca021423a8087007e11dc0168469066a13040b380af020a27d471b834900da022c10d904f11fe125c0cb408b89d6126c8bc844d004e0444678810719cd021600884751b5501f60088c5a80bb1a6434f831b0b0e1642013c44d1b3d001e17c809b01c6027404280a505f2009c0038ad6804f027404280270006033c002805d09d204cc06182bf01fd0176013805d010a02740028399075e19f403e87370115033e079809d010a009c02e80070006033c6cd80fb047613a454481831265033e07d809b004e0e6404283af0cfa027403e873701e60174003842b0186120c5448451019e0c6c0d2810502020ca415440ff8006009c07f80071202026c071809d00e60e641d783470e6e26a42ed85770f2a020a07fc09b013a021489a40f38136038c04e8085014b2bec26086f48137027432d80a501c6027401380070006026c24f8961029a03cc75540a5814a0012079c1410275038e0038ab90006249c071802714fd038e01380e315260cec1cc800481c7009c07c807301062abc07185db022a16044fd40e3955e01cc04182130f6a20243db880d0f3e038c398809d0006051c4fd8ecb0d7a1afc2c0827317ea2adc55082e905f61d2a071c0730106084c01380030d0e2af41c88aae813b0274071802700061172071c09d000e2412069c0f1033e113204ec36b00e6020c19a808500ba001c07f80fb013a02bc071802101a610ec256839681c7001c0578b39004e0cd4133810101e6029410086a30232210204ec003004e001c039808301a6160404e40d381f6021402e842b066a001c065c4c1223902ae1678944814b0ebc013c0ab0cd2009a042c0ff0239009e0558027000e01cc1b58023014a165c5c586bf01961bd426090630109032e1b5802300ba03ec0658522814b009c001800706d62404055802304520cd40528bab0155032e06580270006001c1b58901066a0292065c36b004602ac37a82cf0552040400380af04521cdc5c58bab06c207e435f82810a81030e02e80fb0a4502ae03980830156009c00382a7000624040398dfb01862ae439983bd0f8e20b456490d714d62f241c140c3920209845298b5d0d4e160444840ab804e012c0558a0d157e000c49c835715f6134456e40ab804e012c83e88150f962fac4fd8ab1009641f4407882d00e6020c2cc85bf21ae2cfa013c02706d6008c89a8669004f02ac1b58335004e001c6058d0a815703ec10e819f2111021658e8ad6804f03fc00080fb0006001c0138145043a3f04042802305f2417489a84c118020bca042c6630eb1) (ReplayFast.packedGroup 6 0x13040d884b708e204fc1e7865303c6165c7fa404d869a059c0d7814104160b640bb808f01260c1c099805d0c7e11ec026809080bb05dc047834d04161cfc0498167012a1aa4659867d00b9013609a81eb009902460d78133208a13e456a8add0122057a049c121035e050426084d70126208c6024095835e008c04781210282049c19a83b70f921e1c04a80930122301204ac1af02820b640118307026a07ac099804da08a01342fc806e809b01fc0418447009a235423884f881272bac06181c315a9024626684cb15b9023e32d81b4810b196c0bb8b890d721aec066806e80f701ec41780571fe901ee161882e80f3008c1dc406b8272024a02ec2d905b9014e03581ec805309b4014404f81be043201ac5830499000e09c804f007e2ad478f8139009e00fc5f2861b0342074410d8ef1012a1cf401a800302120c8c307855d015e0e9c34c805d08d615347cc84451ef643f2027c04f015a0c8c19a80cb0069013e01a8139043601e40278073038e017c029815502b60fdc28e852913723d3c26f405380f2013c19180af006a110c0e6404f80f200d409c821b1de23f040e88ab5209e015c1b4864f00f6013c58181051502028c19180530272041454689f50b0605b4758404f84360f8c02783f70a520de203dc46b102e013c1e24079864602bc2f5813900f201ec5f280e90a3e28b203dc079064602bc2f58091041d01e61b48323015e17ac09c821b00f62f9477881d1033a03a422285b300f2023c5ec882480f7056419180af006a38140e640358272076403983230c3600d201cc61d092900d604280ad043602841c9835f05b2066c0298eb100f616940d081391b3e21640ec81af02ce3c7c01c80dd05ee08f431888ad21e200d46f08e27230e393a042c08501a61692042c13903b2031401c80dd085a00fc04c4037823a0864042803682ef077c02941738d1635020b5c16b15b5014e30b805282df006c16a40bd86a615fc11387010d19021610a80bc801300247814007800e021200cc019034d054600381508213001c08440638032018a0b5c007078100de003803682d3001c2484127800e049a0b2c0070861058e00383c682c30064280401b8032006a070c00701c1055e003834a829f001c14c40cd80320332007c007001d053600381ee828f00640f040d9803203620a2c0070589050e003866e827b001c297413b800e3922098c0070ac104b600c8ec8825300645e7411d800e083208dc019114d046600388a4822f00642c6411580322252088c0190d65043600382ae8217001c45a4107800e22ea080c007119d03fe00388a081f7001c46240f7800e234a079c007118503b600388c081d7001c46540e7800e238a071c00711e1033e00388f2818f001c47740c3800e233205ec007116502de00388c8814b03c467440a3800e05aa04dc00708a50266034836880e702640398c1a8133022c03980bd0c2e1bd41ba86bf022e2ebc03980a3007e00641549133066e0da2045c0730002004c05e408583de0dfc2b08ae705fa021409e4087800e0c5a034c069155d02060408ac8810b091c61b4081800e231c4948acd062e1cb40ff4069800e021c04d8335018602041d88085148e23a44ac89d300d202942ea87c7076e0efc1cd838d06c22c6a042c007018602041d8809b066a111c05a8099016e022c2ea87c7076e07a415583610109022e003808b08423b544e7408b811622c204cc0b5088e001c06180810762026c19a80c70cfa0d8406780e3076e1f243b68099011612fa04cc8b10131038e30b83eb0541033e00383b10c2e10844e789a51daa17543e383b707d6046a063c6170136020413b836e816b001c46340818186026c19a800706c6031c2238081115e238c47288eb08661f243df886511da21dc25088e68103031c43280c3018e026c1af82ab066a08541db87c9088e0d8c3b68081159e033c32282150e82289c25084c102be274405a8b70819f269405a8b18818f026c1af836301860cd4043800711d2274c5c08b1b08660e6c3e480c7170602d45b940c7810e030c4e9809b06c60d7c58d839b17020cd421987c9018e2dec00388e916e639dc6ac40c78c2e137435e83748187021c14a8ac8816f001c25f8b6f15be2dda04dc087051a2b24223809a814b274c4588b7281333b545b7408b8116255c0348a42810b021404c409b82b202bc1118021031902660038a0b11d62e144ad8adf16f1021e88a8335010a186c53b408193aa2dd40458b7880f714fc29c8dea80f3185c274837480df001c1594053800e115a024c0070135007e06e842c8027014c10d802100e6006430b807700f6004c0cf84fd09da003c02487830a86320426082cf223a186c30c40138026008403b807309da01ec30b827b0c3601bc024801f190201e41678619028501be02981390032002c4ee4013804201dc057807312ca01ec11e801f098217ac00780530272004c30e853100de0eaa03dc01301f101de4ff802100b20272009c9b30042004c03b8004802726cc039801300f61514002407b80e626cc00988d30bf208d40b3911506b20f7a009c9b30026092c029821b0272318a009c0211366014c10b801300ca0dfc88a807b0e5a0e947228b15141e203c55985d50a8203ac0638a7280f704a41bf9115152614ec0524077940e2bbc1ac8ab88027014c10d82a900e6))) (q (q (ReplayFast.packedGroup 6 0xaa40058fa306de0d9c344873d0cfa0d443ba89bb0b0e16ac13c84b10d82045c2268ce91ebe0bc41fc87af103a01c2005c2570c2e002c1b487d90d121cf4009809f022612bc25a81ab188a15a47ae881909de1c2c0de804b0a0a0b9c3d740138026080c11180ae80270aa414f802b0b4e002c1b4873d0d121f6412b803f007215d42c385ab0d5609e43608117089a009c58281d91eba1ebc02583c909a5002e154829f007e0c9c01c8279083a00ac0dc40018002001600580050032002c01080590026006c55c8065157a03ec09e80ba80370194009800b0042016400c801b004a0d6400f40258e6a008401b8065009603dc26880968037002c02c802115de0d645034019801601da007c1fd0ea9002e7d1800f0472004c00c803b007a006c05780310016009455883350067445402340258e7a38142d38b3703f23d4c34c8824801700c400d80af0026006401d800b001e00cc022873d0c360a2c24e831107f6295432d89a7004a0e82022c03100360114023c09d14a501160188041826e2ac2019c01b015e17ac7028444806300fc0098019007a185c2918fa3003602bc21f85a700260064005861d00ce07e44e380e080373e8c0bd83350026006401e800b04721d042238a270982186c00d8033008a011c087841709b212a41c583a9038201ec01840338036004c00c803d0c2e00fc291401b80262ac4223833500ca00cc56880b70192307c638801b02d500ce00983351f461d04513861b1582111c0bd8019007a002c01f8cc10e06156c1d48459095621943ff40198c36006200fca0b02c6042c05d8a068033007c00c80f9000900667b98fa30066006405782f700ae01046b0801f00b2015411c8111007e0cac03e800480833dcc028805501c1007e00c80af1ee6014402b80551f46169c03380e080330aa47d1803f006601747b980510042169c3a08a270c2e146c02a82f702ce003c1ec808d0072006434c846b003e050c04c82d913fa34bc06a89531ae61184698401f807e007c66081b71a5100667d18f7300a200842d38055001e0f6404680390446017401986170ab212847b980511f46169c02a800f02a244a4141811b003100ce7b9805100aa003c7d1822d05520f6402080af0e82008402e886503e2169c0199129061d010615482f700821bda02bc5eb032d01067b980551f46010471c8fa300820164116803f1416058c0b9404183020b7a009cfa30006004a01fc08b01ea186c000805b007e010402b80730c2e0db41b7831300d20b644a28c151fea017c22384430876018c0308009160e2c842008791051e38ca030c0610ae618144e38c2f039a279a031c61701a1017e1b7836d1c82017c164814f0151017e1868da880b700fc02b82f101ca3412020c585052a000402b814b0166010411680af007e2c9c06c869301c1015e00080030b09013e68981871b69010e04280f08053004411181752279008e720805b0549006e0428adc802f33f465484291a0d0046111805d011e008c0088017003601ac014847708e2010c884812f1eba04ac51381570e0e1c2406c8f99088a18143f080ee8053008c291401b811e05e4191813b10ca005c008805d0446059c02783dd027e11ec0219109049204bc28f852102de006c04f841b00c606ac1c2844d1bca3ac405f8ce900523a7a027c0470046088c02b804f0855015e7ae80ab02ba13ba027c0ab0b2a013a023c2230e0a16cc0278a26802f023c09f80b90022008c02e82230646059c02b83dd08ee11c423d80432212219409785370a3e289c0ab801701b21c146748eb11bca00ac136805f025a011c03a405f896e0e546a78eb708523a9a02bc08f002204fc05c832300ae2194155405780460cd427c84c10061013e5da859b22fe0baa018c04b024e02d40928aae802f0a8417682aa802304fc027803100ba0c8c02f88650106269c03f80170122004402b408390ca017c02780310646023c19a811f1506012c55883d1067a269c1df87c90f0e02540418b970f122e8204acb991d5a2e8a041c57d067a0f4455883bf0f8e20b43e2884b2066224438085dd0bbe1a34132889b1132191c320851880bf023c0278031023e2c645ba80830646012c19a8223156202c43e287c7109620b404a805f09822ccc5bb80bd148102560258ab101621f143d88b1916ea064c0ca8b4716e2206c5bb8303056a45e2027c031011e05e4111809b012a064402782ea812b0c8c025808f07a22ac47ae84c106ca00c419a811f10ca0cf44d39103077d017e558804b0106039c1108733145d00c60478179025600c402f846d07b5017e047803106ca04ac260832300960f44558833500be039c11083b70f92050c3d0405f811e00c41b2812b08ee1304191804b07a22ac41118447066a017408f8865134e0edc3e48787037e064412e805e806304fc018409380923a42018c08f025611dc223817900ba0c8c04c8091012611b41d483ef0c3621944d3803081270174047812b08ee02640488223088e1d0430283f103ae097428e852703ee051a048c25b1289023e111805d02e2063202fc61b128901760c0802100dd005e0f8873f0e820c8c00b90db09ae06c43c0906300af2b8c75840178c0a07c439f87410e0a1c1c390832300960f44111881b1562002c00a801700ae017c08a8129032206ac19a811f20c60efc3e48787037e) (ReplayFast.packedGroup 5 0x33c06385831dc900660098005002a047c00083350c362ac4001804b001e00341e8918f077e007c0ba84470f921db400c801d003640b43228035149d007e0718a53173a2dcc2c1806d1a0900360008335003e111c006401f8662004a00dc00100262ac4001804b07a20cd400a811f000a02bc00d83bf0f921db40ba801d003e29341388b86803f0004558833501250076505886b1719006e0ba86fb0e5e033c5ba8b8d17262a340a984a7167500665c7886b14ad005e0208000802b0004009861b066a241400880050092039465c40138026005c14a804a802724ac00083351562006c558814d1256000419a801506de44540098b23073a02145cf4015800e3e8c16c8014802f001c7d1801705b2006200bcab1002e04640d7892b00020cd402182f115060134009401ba22a05a200cc2f10029005e0d7861b007e00141788ca91a0a058c0b585830285005601f86170bf2341c6548cfd19861674017400b807e185c00b40078002001c00a836506c2002c2238335048604c40428ae7072e014c55c8949153100560058447000e005419a83670006012c00c856d15022b24560840b155d0066003800b088e00541b3800300860cd40028019009617e44fd8ab101f62ae409e84d1010a01b40534019803230740428af08033012c3669035014a281c0368100802b0cd41b18069010e04c40428ae71de60e5c0298ab918e20e740f3887e80270edc3e4876d222a21fc83780e2801b00cc55840078016111c19a8013000e002c223800d013a27fa006c00b0006012c009861b088e0cd4002803f001a00546cc816515de160c6bb401581f62af409e806d0b0632b2009c00b088e0cd45648ac10102004c00183e480270cd488e400d80e2334a005c001066a002c203800d016e2b4402480c9002624ac1b28ab1183e2b6a009c0b715a2032456081030ece1f9c21b86fb1fce2ac2006c001066a002c2038013016a03ac085800d01da411c09187f101e61f2c1b0835f01f603dc1f480fe8027004c00c8ac280270aa4006c0af0e820014000810f007e17b40068419082e149c28f85b3004607144a283dd091207c426b8012801b17b414880af0e820014000800b05b2043c01f8617001a005400e8805138e15d40f880870291006605787410002043c20389fd00d22a540918a750032006c89c8417002a155200dcaaf13fa032401f8617067201e40c58acf028a1ca41918ed912510066057810f0c3617b44fe8005001600fc07083cd050a26f414480db028a0584244400b8002043c00582a90bda0f3415280d70b66105c01c8707003207c4057401997660dba009c04b010e3262005c257021e)) (q (ReplayFast.packedGroup 2 0xc01f861b088e17e40068009000a002c07e861d0022289c014804f08ea3a7c6b28ee11db60224430400d807e185c1a740038c36004c001800d088e3d74002802d00522514560400d802e2b5a001cac10026001400a811f00020cd430d8ab10006012c007800d07a2463c1df87c51096007c0ba8019020e) (ReplayFast.packedGroup 1 0xde001c01f86170006148c001861b00020cd4003861700120034002800b04da03040038003000a002c0438617000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25313 : (runProg 6 (evenMask 217) (s25313,get4 s25313 0) p25313).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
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
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h22 h44 h82 h84 h86 h88 h94 h96 h100 h102 h104 h106 h108
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25313 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3738,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z753 79),(R (R (R Z5200 u22 22) u84 84) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1834,Z6158,Z1834,Z1834⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R (R Z7267 u44 44) u82 82) u108 108),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R (R (R Z4274 u22 22) u86 86) u100 100),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z1063,(R (R (R Z5330 u22 22) u86 86) u100 100),Z1063,Z1063⟩,⟨(R (R u106 Z2185 106) u108 108),Z6670,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u127 Z3057 127),Z7665,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4917,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1308,(R Z5510 u96 96),Z1308,Z1308⟩,⟨(R (R Z2476 u40 40) u44 44),Z6861,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u63 Z3241 63),(R (R Z7845 u44 44) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z605,(R Z5072 u84 84),Z605,Z605⟩,⟨Z1492,(R Z5784 u100 100),Z1492,Z1492⟩,⟨Z2666,Z7034,Z2666,Z2666⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3793,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u79 Z789 79),(R (R Z5236 u84 84) u96 96),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1930,(R (R Z6276 u44 44) u108 108),Z1930,Z1930⟩,⟨(R u49 Z2917 49),(R (R Z7338 u44 44) u108 108),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4735 u22 22) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1162 88),(R (R (R Z5352 u22 22) u86 86) u96 96),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2314,(R Z6720 u94 94),Z2314,Z2314⟩,⟨Z3112,(R Z7701 u94 94),Z3112,Z3112⟩⟩,⟨⟨Z471,(R (R Z4938 u22 22) u86 86),Z471,Z471⟩,⟨Z1370,(R Z5554 u102 102),Z1370,Z1370⟩,⟨(R u113 Z2527 113),(R Z6911 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3264⟩,⟨⟨(R u79 Z648 79),Z5102,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1519,(R Z5815 u102 102),Z1519,Z1519⟩,⟨(R u49 Z2713 49),(R Z7124 u94 94),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3848,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z917,(R (R (R Z5268 u84 84) u100 100) u102 102),Z917,Z917⟩,⟨(R u104 Z2009 104),(R (R Z6473 u44 44) u108 108),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2969,Z7444,Z2969,Z2969⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z4784 u22 22) u86 86),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1254,(R (R (R (R Z5373 u22 22) u86 86) u100 100) u102 102),Z1254,Z1254⟩,⟨Z2348,(R Z6755 u82 82),Z2348,Z2348⟩,⟨(R u127 Z3162 127),Z7739,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z502,(R Z4970 u102 102),Z502,Z502⟩,⟨Z1400,(R Z5659 u96 96),Z1400,Z1400⟩,⟨(R u49 Z2546 49),(R (R Z6977 u44 44) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u127 Z3298 127)⟩,⟨⟨Z695,(R (R Z5138 u96 96) u100 100),Z695,Z695⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5990,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2775 u22 22),(R Z7184 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3880,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z974,(R Z5302 u84 84),Z974,Z974⟩,⟨(R u106 Z2112 106),(R (R Z6552 u44 44) u108 108),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3006,(R (R Z7623 u44 44) u108 108),Z3006,Z3006⟩⟩,⟨⟨Z349,(R Z4857 u96 96),Z349,Z349⟩,⟨Z1292,(R (R Z5394 u22 22) u86 86),Z1292,Z1292⟩,⟨Z2384,(R (R Z6824 u44 44) u108 108),Z2384,Z2384⟩,⟨Z3208,(R (R Z7789 u44 44) u108 108),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z555 79),(R Z5027 u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1424,(R (R Z5723 u96 96) u102 102),Z1424,Z1424⟩,⟨(R u49 Z2610 49),Z6999,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3376⟩,⟨⟨(R u15 Z729 15),(R Z5163 u102 102),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1770,Z6064,Z1770,Z1770⟩,⟨(R u63 Z2814 63),(R (R Z7238 u82 82) u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3758,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z760 15),(R (R (R Z5205 u22 22) u84 84) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1873,(R Z6186 u82 82),Z1873,Z1873⟩,⟨(R u88 Z2889 88),(R (R (R Z7284 u44 44) u82 82) u108 108),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4290 u22 22) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1071 u86 86),(R (R Z5336 u22 22) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2189,(R (R Z6680 u44 44) u108 108),Z2189,Z2189⟩,⟨Z3071,(R (R Z7680 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z423 1),(R Z4924 u84 84),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1324,(R Z5522 u100 100),Z1324,Z1324⟩,⟨(R u104 Z2494 104),(R (R Z6877 u44 44) u108 108),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3250 127),Z7849,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z5076 u22 22) u86 86),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R Z1496 u94 94),(R Z5791 u102 102),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2671,(R (R Z7042 u82 82) u94 94),Z2671,Z2671⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3813,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5246 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1934,Z6326,Z1934,Z1934⟩,⟨(R u49 Z2930 49),(R Z7345 u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4751 u84 84),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R Z5360 u22 22) u86 86),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2326,(R (R Z6726 u44 44) u108 108),Z2326,Z2326⟩,⟨(R Z3120 u108 108),(R Z7709 u94 94),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z485 u42 42),(R (R (R Z4942 u22 22) u86 86) u100 100),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1381,Z5583,Z1381,Z1381⟩,⟨(R u113 Z2531 113),(R Z6915 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z659 79),Z5107,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5875,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2731 113),Z7134,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3859,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z938,(R (R Z5275 u84 84) u100 100),Z938,Z938⟩,⟨(R u104 Z2065 104),Z6478,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2987,(R Z7567 u94 94),Z2987,Z2987⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4790 u22 22) u86 86) u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1262,(R (R (R Z5378 u22 22) u86 86) u100 100),Z1262,Z1262⟩,⟨Z2356,(R Z6762 u82 82),Z2356,Z2356⟩,⟨(R u127 Z3166 127),Z7746,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z512,Z4989,Z512,Z512⟩,⟨Z1404,(R Z5679 u102 102),Z1404,Z1404⟩,⟨(R u49 Z2550 49),(R Z6982 u94 94),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3320⟩,⟨⟨Z708,(R Z5146 u96 96),Z708,Z708⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6010 u44 44) u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2779 u22 22),(R (R Z7216 u82 82) u94 94),(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3618⟩⟩,⟨⟨⟨Z158,(R (R Z3986 u22 22) u86 86),Z158,Z158⟩,⟨Z984,(R Z5308 u84 84),Z984,Z984⟩,⟨(R u106 Z2167 106),Z6564,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u106 Z3010 106),Z7631,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4864 u100 100),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1296,(R (R Z5409 u22 22) u86 86),Z1296,Z1296⟩,⟨(R u106 Z2393 106),(R (R (R Z6834 u44 44) u94 94) u108 108),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3217,(R (R Z7809 u44 44) u108 108),Z3217,Z3217⟩⟩,⟨⟨Z577,(R Z5059 u84 84),Z577,Z577⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5750 u96 96),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u113 Z2624 113),(R (R Z7011 u44 44) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3394⟩,⟨⟨(R u15 Z741 15),Z5183,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1788,(R (R Z6082 u44 44) u108 108),Z1788,Z1788⟩,⟨(R u127 Z2837 127),(R (R Z7245 u82 82) u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u15 Z764 15),(R (R Z5224 u84 84) u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1896,(R Z6210 u82 82),Z1896,Z1896⟩,⟨(R u104 Z2897 104),(R Z7289 u82 82),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4306 u22 22) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1129,(R (R Z5340 u22 22) u86 86),Z1129,Z1129⟩,⟨Z2230,Z6698,Z2230,Z2230⟩,⟨(R Z3095 u44 44),Z7685,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4929 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R Z5533 u96 96) u102 102),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u49 Z2511 49),Z6885,(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u127 Z3254 127)⟩,⟨⟨Z618,(R (R Z5080 u22 22) u86 86),Z618,Z618⟩,⟨Z1503,(R Z5802 u102 102),Z1503,Z1503⟩,⟨(R Z2695 u84 84),(R Z7096 u94 94),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3827,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5258 u84 84) u96 96) u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1944,Z6410,Z1944,Z1944⟩,⟨(R u113 Z2946 113),Z7353,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z273 u22 22),(R Z4759 u102 102),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R (R (R Z5364 u22 22) u86 86) u96 96) u102 102),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2338,(R Z6737 u94 94),Z2338,Z2338⟩,⟨Z3124,(R (R (R Z7724 u44 44) u94 94) u108 108),Z3124,Z3124⟩⟩,⟨⟨Z491,(R (R Z4947 u22 22) u86 86),Z491,Z491⟩,⟨Z1392,(R (R Z5599 u96 96) u102 102),Z1392,Z1392⟩,⟨(R u113 Z2536 113),Z6926,(R u113 Z2536 113),(R u113 Z2536 113)⟩,(R u63 Z3272 63)⟩,⟨⟨Z677,Z5114,Z677,Z677⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5935 u44 44) u108 108),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2739 113),(R (R Z7163 u44 44) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3863,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z961,(R (R Z5280 u84 84) u102 102),Z961,Z961⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),(R (R (R Z6514 u44 44) u94 94) u108 108),(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R u106 Z2994 106),(R Z7580 u94 94),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4796 u22 22) u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1283,(R (R (R Z5382 u22 22) u86 86) u102 102),Z1283,Z1283⟩,⟨Z2363,Z6775,Z2363,Z2363⟩,⟨Z3195,(R (R Z7761 u44 44) u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z524 15),(R Z5008 u96 96),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1408,(R (R (R Z5708 u96 96) u100 100) u102 102),Z1408,Z1408⟩,⟨(R u113 Z2570 113),(R Z6989 u94 94),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3331⟩,⟨⟨(R Z718 u94 94),(R Z5152 u100 100),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1712,Z6022,Z1712,Z1712⟩,⟨(R Z2801 u86 86),(R Z7225 u82 82),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3633⟩⟩,⟨⟨⟨Z162,(R (R Z4126 u22 22) u86 86),Z162,Z162⟩,⟨(R Z995 u24 24),(R (R Z5315 u22 22) u86 86),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u106 Z2171 106),Z6594,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3024 63),Z7644,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4872 u102 102),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1300,(R (R Z5414 u22 22) u86 86),Z1300,Z1300⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6838 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3226 u94 94),Z7813,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z5063 u84 84) u100 100),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1447,(R (R Z5756 u100 100) u102 102),Z1447,Z1447⟩,⟨(R u113 Z2635 113),Z7015,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3417⟩,⟨⟨(R u79 Z745 79),Z5192,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1812 u100 100),Z6096,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u127 Z2847 127),(R Z7249 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3767,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u15 Z768 15),(R Z5230 u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1920 u102 102),(R Z6222 u82 82),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u88 Z2903 88),(R Z7296 u94 94),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4617 u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1154 u24 24),(R (R Z5348 u22 22) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2240 u108 108),Z6713,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3101,(R Z7694 u94 94),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z449 65),(R Z4934 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1356,(R (R Z5542 u100 100) u102 102),Z1356,Z1356⟩,⟨(R u49 Z2522 49),(R Z6905 u82 82),(R u49 Z2522 49),(R u49 Z2522 49)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u15 Z634 15),(R (R Z5085 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1510,(R Z5809 u102 102),Z1510,Z1510⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z7107 u94 94),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3831,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z886 u22 22),(R (R Z5263 u84 84) u96 96),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R Z2002 u40 40),Z6442,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2955 113),(R (R Z7389 u44 44) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4773 u84 84) u96 96),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1239,(R (R (R Z5369 u22 22) u86 86) u96 96),Z1239,Z1239⟩,⟨Z2343,Z6745,Z2343,Z2343⟩,⟨(R u127 Z3151 127),(R Z7729 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u106 Z498 106),(R (R Z4951 u22 22) u86 86),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1396,(R Z5615 u100 100),Z1396,Z1396⟩,⟨(R u49 Z2542 49),Z6970,(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u127 Z3292 127)⟩,⟨⟨Z689,(R Z5129 u102 102),Z689,Z689⟩,⟨(R Z1628 u24 24),(R Z5962 u82 82),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2750,(R Z7175 u82 82),Z2750,Z2750⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3874,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z967 u84 84),(R Z5290 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2083,Z6538,Z2083,Z2083⟩,⟨Z3002,(R (R Z7592 u44 44) u108 108),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z341 79),(R Z4827 u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1288,(R (R (R Z5387 u22 22) u86 86) u102 102),Z1288,Z1288⟩,⟨Z2377,(R (R Z6788 u44 44) u108 108),Z2377,Z2377⟩,⟨Z3199,Z7768,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z544 79),(R Z5017 u100 100),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1412,(R (R Z5716 u96 96) u100 100),Z1412,Z1412⟩,⟨(R Z2593 u82 82),Z6993,(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3359⟩,⟨⟨(R Z722 u94 94),(R Z5157 u102 102),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1737 u42 42),Z6050,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R (R Z2805 u86 86) u102 102),(R (R (R Z7233 u44 44) u82 82) u108 108),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3642⟩⟩,⟨⟨⟨Z178,(R (R Z4258 u22 22) u86 86),Z178,Z178⟩,⟨(R Z1044 u22 22),(R (R Z5323 u22 22) u86 86),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u106 Z2181 106),Z6624,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3049 127),Z7650,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u88 Z393 88),Z4907,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1304,Z5419,Z1304,Z1304⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6851 u44 44) u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3233 63),(R (R Z7834 u44 44) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z594,(R Z5068 u84 84),Z594,Z594⟩,⟨Z1470,(R Z5766 u100 100),Z1470,Z1470⟩,⟨Z2659,(R (R Z7029 u44 44) u108 108),Z2659,Z2659⟩,Z3433⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5196 u22 22) u84 84) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1817,(R Z6126 u94 94),Z1817,Z1817⟩,⟨Z2859,(R Z7255 u82 82),Z2859,Z2859⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3739,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z754 79),(R (R (R Z5202 u22 22) u84 84) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1840 u40 40) u44 44),Z6166,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7268 u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),(R (R (R Z4276 u22 22) u86 86) u100 100),(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨Z1064,(R (R (R Z5331 u22 22) u86 86) u102 102),Z1064,Z1064⟩,⟨(R (R u106 Z2186 106) u108 108),(R (R Z6674 u44 44) u108 108),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u127 Z3061 127),(R (R Z7673 u44 44) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z406,Z4919,Z406,Z406⟩,⟨Z1311,Z5519,Z1311,Z1311⟩,⟨(R Z2477 u44 44),(R (R Z6874 u44 44) u108 108),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3247 63),(R (R Z7846 u44 44) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z608,(R (R Z5073 u22 22) u86 86),Z608,Z608⟩,⟨Z1493,(R Z5785 u100 100),Z1493,Z1493⟩,⟨Z2667,Z7036,Z2667,Z2667⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3794,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u79 Z791 79),(R (R Z5237 u84 84) u100 100),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1931,Z6302,Z1931,Z1931⟩,⟨(R u49 Z2920 49),Z7339,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z244,(R Z4740 u96 96),Z244,Z244⟩,⟨Z1167,(R (R (R Z5353 u22 22) u86 86) u100 100),Z1167,Z1167⟩,⟨Z2316,Z6721,Z2316,Z2316⟩,⟨Z3115,(R Z7703 u94 94),Z3115,Z3115⟩⟩,⟨⟨(R Z482 u42 42),(R (R Z4939 u22 22) u86 86),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1371,(R Z5555 u102 102),Z1371,Z1371⟩,⟨(R u113 Z2528 113),(R (R (R Z6912 u44 44) u82 82) u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z656 79),(R Z5104 u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1522 u22 22),(R Z5816 u102 102),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u49 Z2718 49),(R Z7127 u94 94),(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3849,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z922,(R (R Z5269 u84 84) u100 100),Z922,Z922⟩,⟨(R u104 Z2010 104),(R (R Z6474 u44 44) u108 108),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2972,Z7450,Z2972,Z2972⟩⟩,⟨⟨Z300,(R (R Z4786 u22 22) u86 86),Z300,Z300⟩,⟨Z1257,(R (R (R Z5374 u22 22) u86 86) u100 100),Z1257,Z1257⟩,⟨Z2350,(R (R (R Z6759 u44 44) u82 82) u108 108),Z2350,Z2350⟩,⟨(R u127 Z3163 127),(R (R Z7743 u44 44) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u106 Z503 106),Z4975,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1401,(R Z5660 u96 96),Z1401,Z1401⟩,⟨(R u49 Z2547 49),Z6978,(R u49 Z2547 49),(R u49 Z2547 49)⟩,(R Z3316 u96 96)⟩,⟨⟨Z697,(R (R Z5139 u96 96) u102 102),Z697,Z697⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5994,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2776 u22 22),(R Z7186 u82 82),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3615⟩⟩,⟨⟨⟨Z139,Z3881,Z139,Z139⟩,⟨Z978,(R Z5304 u84 84),Z978,Z978⟩,⟨(R u106 Z2113 106),Z6554,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u106 Z3007 106),(R (R Z7624 u44 44) u108 108),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z353,(R (R Z4859 u100 100) u102 102),Z353,Z353⟩,⟨Z1293,(R (R Z5404 u22 22) u86 86),Z1293,Z1293⟩,⟨(R u106 Z2386 106),Z6825,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3209,(R (R Z7790 u44 44) u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z556 79),(R Z5028 u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1430,(R (R Z5724 u96 96) u102 102),Z1430,Z1430⟩,⟨(R u113 Z2621 113),Z7000,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3378⟩,⟨⟨(R u15 Z731 15),(R Z5164 u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1771,Z6070,Z1771,Z1771⟩,⟨(R u63 Z2815 63),(R (R Z7240 u82 82) u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3759,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z761 15),(R (R (R Z5206 u22 22) u84 84) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1879,(R Z6194 u82 82),Z1879,Z1879⟩,⟨(R u104 Z2891 104),(R (R (R Z7285 u44 44) u82 82) u108 108),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4294 u22 22) u86 86),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1072 u86 86),(R (R Z5337 u22 22) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2212 u44 44),(R (R Z6682 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3086,(R (R Z7681 u44 44) u108 108),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4926 u84 84) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1330,Z5528,Z1330,Z1330⟩,⟨(R u104 Z2495 104),Z6878,(R u104 Z2495 104),(R u104 Z2495 104)⟩,(R u127 Z3251 127)⟩,⟨⟨(R Z615 u108 108),(R (R (R Z5077 u22 22) u86 86) u96 96),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R Z1497 u94 94),(R Z5792 u102 102),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2678,(R (R (R Z7048 u44 44) u82 82) u108 108),Z2678,Z2678⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3817,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5247 u84 84) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1941,(R (R Z6330 u44 44) u108 108),Z1941,Z1941⟩,⟨(R u49 Z2932 49),(R (R (R Z7348 u44 44) u94 94) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4752 u22 22) u86 86),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R Z5361 u22 22) u86 86),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2327,Z6727,Z2327,Z2327⟩,⟨(R Z3121 u108 108),(R Z7710 u94 94),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z486,(R (R (R Z4943 u22 22) u86 86) u102 102),Z486,Z486⟩,⟨Z1388,(R Z5587 u96 96),Z1388,Z1388⟩,⟨(R u113 Z2532 113),Z6920,(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z660 79),Z5110,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5879,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2732 113),(R (R Z7140 u44 44) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3860,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z940,(R (R Z5276 u84 84) u100 100),Z940,Z940⟩,⟨(R u104 Z2066 104),Z6482,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R Z2989 u42 42),(R (R Z7573 u44 44) u108 108),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4791 u22 22) u86 86),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1264,(R (R (R Z5379 u22 22) u86 86) u100 100),Z1264,Z1264⟩,⟨Z2357,(R Z6763 u82 82),Z2357,Z2357⟩,⟨Z3175,Z7747,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z517 15),Z4990,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1405,Z5704,Z1405,Z1405⟩,⟨(R u49 Z2551 49),(R Z6984 u94 94),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3322⟩,⟨⟨Z710,(R Z5147 u96 96),Z710,Z710⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6012 u44 44) u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2781,(R (R (R Z7222 u44 44) u82 82) u108 108),Z2781,Z2781⟩,Z3619⟩⟩,⟨⟨⟨Z159,(R (R Z4058 u22 22) u86 86),Z159,Z159⟩,⟨Z985,(R Z5309 u84 84),Z985,Z985⟩,⟨(R u106 Z2168 106),Z6566,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u106 Z3011 106),(R (R (R Z7638 u44 44) u94 94) u108 108),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4866 u100 100),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1297,(R (R Z5411 u22 22) u86 86),Z1297,Z1297⟩,⟨(R Z2398 u102 102),(R Z6835 u94 94),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3220,(R (R Z7810 u44 44) u108 108),Z3220,Z3220⟩⟩,⟨⟨Z579,(R Z5060 u84 84),Z579,Z579⟩,⟨(R Z1443 u96 96),(R Z5751 u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u113 Z2632 113),Z7012,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3395⟩,⟨⟨(R u79 Z742 79),Z5189,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1789,Z6086,Z1789,Z1789⟩,⟨(R u127 Z2840 127),(R (R Z7246 u82 82) u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u15 Z765 15),(R (R Z5225 u84 84) u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1911,(R (R (R Z6214 u44 44) u82 82) u108 108),Z1911,Z1911⟩,⟨(R u88 Z2898 88),(R Z7290 u82 82),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4308 u22 22) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1141,(R (R (R Z5341 u22 22) u86 86) u96 96),Z1141,Z1141⟩,⟨(R Z2236 u108 108),Z6702,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3096 u44 44),(R Z7689 u94 94),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4931 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1341,(R Z5538 u96 96),Z1341,Z1341⟩,⟨(R u49 Z2515 49),(R (R Z6896 u44 44) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u15 Z621 15),(R (R Z5082 u22 22) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1504,(R Z5805 u102 102),Z1504,Z1504⟩,⟨(R (R Z2696 u84 84) u100 100),(R (R Z7102 u44 44) u108 108),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3828,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5259 u84 84) u96 96) u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1977,Z6414,Z1977,Z1977⟩,⟨(R u113 Z2947 113),(R (R Z7357 u44 44) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z275,Z4764,Z275,Z275⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R (R Z5365 u22 22) u86 86) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2339,Z6738,Z2339,Z2339⟩,⟨(R u63 Z3127 63),(R (R (R Z7726 u44 44) u94 94) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4948 u22 22) u86 86),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1393,(R Z5606 u96 96),Z1393,Z1393⟩,⟨(R u113 Z2538 113),Z6929,(R u113 Z2538 113),(R u113 Z2538 113)⟩,(R u63 Z3273 63)⟩,⟨⟨Z683,(R Z5116 u96 96),Z683,Z683⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5951,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2743 113),(R (R Z7164 u44 44) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3864,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z964 u84 84),(R (R Z5281 u84 84) u102 102),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),(R (R (R Z6516 u44 44) u94 94) u108 108),(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨Z2995,(R (R (R Z7583 u44 44) u94 94) u108 108),Z2995,Z2995⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4797 u22 22) u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1285,(R (R (R Z5384 u22 22) u86 86) u102 102),Z1285,Z1285⟩,⟨Z2364,Z6777,Z2364,Z2364⟩,⟨Z3196,Z7763,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z531 15),(R Z5010 u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1409,(R (R Z5713 u96 96) u100 100),Z1409,Z1409⟩,⟨(R u113 Z2572 113),(R Z6990 u94 94),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3341⟩,⟨⟨Z719,(R Z5153 u100 100),Z719,Z719⟩,⟨(R Z1733 u42 42),Z6026,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z7226 u82 82),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3635⟩⟩,⟨⟨⟨Z164,(R (R Z4127 u22 22) u86 86),Z164,Z164⟩,⟨(R Z996 u24 24),(R (R (R Z5316 u22 22) u86 86) u96 96),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R u106 Z2172 106),Z6598,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3025 63),(R (R Z7647 u44 44) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4874 u102 102),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1301,(R (R Z5415 u22 22) u86 86),Z1301,Z1301⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6840,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3227 u94 94),Z7815,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z5064 u84 84) u102 102),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1452,(R (R Z5757 u100 100) u102 102),Z1452,Z1452⟩,⟨(R u113 Z2636 113),Z7024,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3418⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5193 u22 22) u84 84) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1813 u100 100),Z6098,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2849 127),(R (R (R Z7252 u44 44) u82 82) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3769,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u79 Z785 79),(R Z5231 u84 84),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1922 u102 102),(R Z6226 u82 82),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z7321 u94 94),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4619 u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1156 88),(R (R Z5349 u22 22) u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2295,(R Z6714 u82 82),Z2295,Z2295⟩,⟨Z3106,(R Z7695 u94 94),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z450 65),(R Z4935 u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1364,(R Z5547 u100 100),Z1364,Z1364⟩,⟨(R u49 Z2524 49),(R (R Z6906 u82 82) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z645 79),(R (R Z5086 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1512,(R Z5810 u102 102),Z1512,Z1512⟩,⟨Z2700,(R (R Z7113 u44 44) u108 108),Z2700,Z2700⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3832,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z887 u22 22),(R (R Z5265 u84 84) u96 96),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u104 Z2004 104),Z6446,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2956 113),Z7392,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z4775 u84 84) u102 102),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1242,(R (R (R Z5370 u22 22) u86 86) u96 96),Z1242,Z1242⟩,⟨Z2344,(R Z6751 u82 82),Z2344,Z2344⟩,⟨(R u127 Z3152 127),(R Z7730 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z499,Z4966,Z499,Z499⟩,⟨Z1397,(R Z5623 u102 102),Z1397,Z1397⟩,⟨(R u49 Z2543 49),Z6972,(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u127 Z3293 127)⟩,⟨⟨Z690,Z5134,Z690,Z690⟩,⟨Z1629,Z5970,Z1629,Z1629⟩,⟨Z2753,(R (R Z7177 u82 82) u94 94),Z2753,Z2753⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3875,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z969,(R Z5291 u84 84),Z969,Z969⟩,⟨(R Z2107 u42 42),Z6540,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u106 Z3003 106),Z7596,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 Z343 79),Z4836,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1289,(R (R (R Z5388 u22 22) u86 86) u102 102),Z1289,Z1289⟩,⟨Z2378,Z6790,Z2378,Z2378⟩,⟨Z3200,(R (R Z7771 u44 44) u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z545 79),(R Z5019 u100 100),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1413,(R (R Z5720 u96 96) u102 102),Z1413,Z1413⟩,⟨Z2594,(R (R Z6996 u44 44) u108 108),Z2594,Z2594⟩,Z3372⟩,⟨⟨(R Z723 u94 94),(R Z5159 u102 102),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u106 Z1758 106),Z6054,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2806,(R Z7234 u82 82),Z2806,Z2806⟩,Z3644⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4262 u22 22) u86 86),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1045 u22 22),(R (R Z5327 u22 22) u86 86),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u106 Z2182 106),Z6626,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3050 127),(R (R Z7655 u44 44) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4910 u96 96),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1305,(R Z5420 u96 96),Z1305,Z1305⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6854,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3234 63),(R (R Z7835 u44 44) u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z599,(R Z5069 u84 84),Z599,Z599⟩,⟨Z1471,(R Z5779 u100 100),Z1471,Z1471⟩,⟨Z2662,(R (R Z7030 u44 44) u108 108),Z2662,Z2662⟩,Z3434⟩,⟨⟨(R u79 Z750 79),(R (R (R (R Z5197 u22 22) u84 84) u86 86) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1821,Z6130,Z1821,Z1821⟩,⟨Z2860,(R Z7256 u82 82),Z2860,Z2860⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3741,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z757 79),(R (R (R Z5203 u22 22) u84 84) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z6174 u82 82),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7270 u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z194,(R (R (R Z4278 u22 22) u86 86) u102 102),Z194,Z194⟩,⟨Z1065,(R (R Z5332 u22 22) u86 86),Z1065,Z1065⟩,⟨(R u106 Z2187 106),(R (R Z6676 u44 44) u108 108),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u127 Z3062 127),(R (R Z7678 u44 44) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4920,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1317,Z5520,Z1317,Z1317⟩,⟨(R Z2478 u40 40),(R (R Z6875 u44 44) u108 108),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3248 127),(R (R Z7847 u44 44) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z612,(R (R Z5074 u22 22) u86 86),Z612,Z612⟩,⟨(R Z1494 u94 94),(R Z5788 u100 100),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2669,(R Z7040 u82 82),Z2669,Z2669⟩,Z3452⟩⟩,⟨⟨⟨Z35,Z3799,Z35,Z35⟩,⟨(R u79 Z793 79),(R (R Z5238 u84 84) u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1932,Z6310,Z1932,Z1932⟩,⟨(R u49 Z2921 49),Z7341,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z247,(R Z4742 u102 102),Z247,Z247⟩,⟨Z1181,(R (R (R Z5354 u22 22) u86 86) u102 102),Z1181,Z1181⟩,⟨Z2318,Z6722,Z2318,Z2318⟩,⟨(R Z3118 u108 108),(R Z7704 u94 94),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4940 u22 22) u86 86),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1375,(R Z5558 u102 102),Z1375,Z1375⟩,⟨(R u113 Z2529 113),(R Z6913 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z657 79),(R Z5105 u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1525 u22 22),Z5865,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u49 Z2719 49),Z7128,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3524⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3854,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z934,(R (R Z5272 u84 84) u100 100),Z934,Z934⟩,⟨Z2029,(R (R Z6475 u44 44) u108 108),Z2029,Z2029⟩,⟨Z2978,Z7458,Z2978,Z2978⟩⟩,⟨⟨(R u15 Z305 15),(R (R (R Z4788 u22 22) u86 86) u96 96),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1259,(R (R (R Z5376 u22 22) u86 86) u100 100),Z1259,Z1259⟩,⟨Z2351,(R Z6760 u82 82),Z2351,Z2351⟩,⟨(R u127 Z3164 127),Z7744,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u106 Z504 106),Z4977,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1402,(R Z5661 u96 96),Z1402,Z1402⟩,⟨(R u49 Z2548 49),Z6979,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3317⟩,⟨⟨Z704,(R Z5144 u96 96),Z704,Z704⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5998,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2777 u22 22),(R Z7187 u82 82),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3616⟩⟩,⟨⟨⟨Z141,Z3883,Z141,Z141⟩,⟨Z979,(R Z5306 u84 84),Z979,Z979⟩,⟨(R u106 Z2115 106),Z6558,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u106 Z3008 106),(R (R Z7626 u44 44) u108 108),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4860 u100 100),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1294,(R (R Z5405 u22 22) u86 86),Z1294,Z1294⟩,⟨(R u106 Z2387 106),Z6826,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3211,Z7794,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z557 79),Z5052,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1436,(R Z5748 u96 96),Z1436,Z1436⟩,⟨(R u113 Z2622 113),(R (R Z7004 u44 44) u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3380⟩,⟨⟨(R u15 Z732 15),Z5178,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1785,Z6072,Z1785,Z1785⟩,⟨(R u63 Z2826 63),(R (R (R (R Z7243 u44 44) u82 82) u94 94) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3760,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z762 15),(R (R (R Z5207 u22 22) u84 84) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1880,(R Z6198 u82 82),Z1880,Z1880⟩,⟨(R u88 Z2892 88),(R (R (R Z7286 u44 44) u82 82) u108 108),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4298 u22 22) u86 86),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1074 u86 86),(R (R Z5338 u22 22) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2214 u44 44),(R (R Z6686 u44 44) u108 108),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3093,Z7682,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4927 u84 84) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1336 u82 82) u94 94),Z5531,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R Z2503 u108 108),Z6881,(R Z2503 u108 108),(R Z2503 u108 108)⟩,(R u127 Z3252 127)⟩,⟨⟨(R Z616 u108 108),(R (R (R Z5078 u22 22) u86 86) u100 100),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1499,(R Z5794 u102 102),Z1499,Z1499⟩,⟨Z2684,(R Z7051 u82 82),Z2684,Z2684⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5249 u84 84) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1942,Z6338,Z1942,Z1942⟩,⟨(R u113 Z2940 113),(R Z7350 u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z271 u22 22),(R Z4757 u96 96),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5362 u22 22) u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2329,Z6728,Z2329,Z2329⟩,⟨(R Z3122 u108 108),(R Z7711 u94 94),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z488,(R (R Z4944 u22 22) u86 86),Z488,Z488⟩,⟨Z1389,(R Z5589 u102 102),Z1389,Z1389⟩,⟨(R u113 Z2533 113),(R Z6921 u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,(R u63 Z3270 63)⟩,⟨⟨Z669,Z5111,Z669,Z669⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5887 u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2733 113),Z7142,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3861,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z941,(R (R Z5277 u84 84) u102 102),Z941,Z941⟩,⟨(R u104 Z2076 104),Z6490,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R Z2990 u42 42),Z7577,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4794 u22 22) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1274,(R (R (R Z5380 u22 22) u86 86) u100 100),Z1274,Z1274⟩,⟨Z2358,(R Z6768 u94 94),Z2358,Z2358⟩,⟨Z3177,(R (R Z7759 u44 44) u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z5002 u96 96) u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1406,Z5706,Z1406,Z1406⟩,⟨(R u113 Z2568 113),(R (R (R Z6987 u44 44) u94 94) u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3324⟩,⟨⟨Z712,(R (R Z5148 u100 100) u102 102),Z712,Z712⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6014,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2790,(R Z7223 u82 82),Z2790,Z2790⟩,Z3620⟩⟩,⟨⟨⟨Z160,Z4070,Z160,Z160⟩,⟨Z986,(R Z5311 u84 84),Z986,Z986⟩,⟨(R u106 Z2169 106),(R (R Z6584 u44 44) u108 108),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3013,(R Z7640 u94 94),Z3013,Z3013⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4867 u100 100),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1298,(R (R Z5412 u22 22) u86 86),Z1298,Z1298⟩,⟨Z2401,(R Z6836 u94 94),Z2401,Z2401⟩,⟨Z3224,(R (R Z7811 u44 44) u108 108),Z3224,Z3224⟩⟩,⟨⟨Z586,(R Z5061 u84 84),Z586,Z586⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5752 u96 96),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u113 Z2633 113),Z7013,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3397⟩,⟨⟨(R u79 Z743 79),Z5190,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1809,Z6090,Z1809,Z1809⟩,⟨(R u127 Z2841 127),(R (R Z7247 u82 82) u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3764,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z766 15),(R (R Z5226 u84 84) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1918 u102 102),(R (R (R Z6216 u44 44) u82 82) u108 108),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u88 Z2900 88),(R Z7291 u82 82),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4310 u22 22) u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1142,(R (R (R Z5342 u22 22) u86 86) u100 100),Z1142,Z1142⟩,⟨(R Z2237 u108 108),Z6706,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3097 u44 44),(R (R (R Z7692 u44 44) u94 94) u108 108),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4932 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1343,(R Z5540 u96 96),Z1343,Z1343⟩,⟨(R u49 Z2518 49),Z6898,(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u15 Z622 15),(R (R Z5083 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1506,(R Z5807 u102 102),Z1506,Z1506⟩,⟨(R (R Z2697 u84 84) u100 100),Z7105,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3829,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z879,(R (R Z5260 u84 84) u96 96),Z879,Z879⟩,⟨(R Z1999 u40 40),(R (R Z6430 u44 44) u108 108),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2952 113),Z7359,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z284,(R (R (R Z4768 u22 22) u84 84) u86 86),Z284,Z284⟩,⟨Z1235,(R (R (R Z5367 u22 22) u86 86) u96 96),Z1235,Z1235⟩,⟨Z2341,Z6739,Z2341,Z2341⟩,⟨(R u63 Z3128 63),(R Z7727 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z496,(R (R Z4949 u22 22) u86 86),Z496,Z496⟩,⟨Z1394,(R Z5607 u96 96),Z1394,Z1394⟩,⟨(R u113 Z2540 113),(R Z6960 u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,(R u63 Z3274 63)⟩,⟨⟨Z685,Z5125,Z685,Z685⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5954,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2744 113),(R (R Z7165 u44 44) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3866,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z965 u84 84),(R (R Z5283 u84 84) u102 102),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z6530 u94 94),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u106 Z2997 106),(R Z7584 u94 94),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4815 u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1286,(R (R (R Z5385 u22 22) u86 86) u102 102),Z1286,Z1286⟩,⟨Z2368,Z6783,Z2368,Z2368⟩,⟨Z3197,Z7764,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z539 79),(R Z5011 u96 96),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1410,(R (R Z5714 u96 96) u100 100),Z1410,Z1410⟩,⟨(R u113 Z2573 113),(R Z6991 u94 94),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3352⟩,⟨⟨(R Z720 u94 94),(R Z5155 u100 100),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1735,Z6030,Z1735,Z1735⟩,⟨(R (R Z2803 u86 86) u102 102),(R (R Z7227 u82 82) u94 94),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3639⟩⟩,⟨⟨⟨Z165,(R (R (R Z4190 u22 22) u84 84) u86 86),Z165,Z165⟩,⟨Z1023,(R (R (R Z5317 u22 22) u86 86) u100 100),Z1023,Z1023⟩,⟨(R u106 Z2179 106),(R (R Z6610 u44 44) u108 108),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u63 Z3037 63),Z7648,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4904 u84 84),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1302,(R (R Z5416 u22 22) u86 86),Z1302,Z1302⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6843 u44 44) u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3228 u94 94),Z7817,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R Z591 u44 44),(R Z5065 u84 84),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1455,(R (R Z5759 u100 100) u102 102),Z1455,Z1455⟩,⟨Z2645,(R (R Z7027 u44 44) u108 108),Z2645,Z2645⟩,Z3420⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5194 u22 22) u84 84) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1814 u100 100),Z6110,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2850 127),(R Z7253 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3773,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z786 79),(R Z5232 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1923,(R Z6230 u82 82),Z1923,Z1923⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z7332 u94 94),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u65 Z237 65),Z4733,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 Z1159 88),(R (R Z5350 u22 22) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2300,Z6715,Z2300,Z2300⟩,⟨Z3108,(R Z7696 u94 94),Z3108,Z3108⟩⟩,⟨⟨(R u65 Z452 65),(R Z4936 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1366,(R Z5548 u100 100),Z1366,Z1366⟩,⟨(R u113 Z2525 113),(R Z6907 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z646 79),(R (R Z5087 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1513,(R Z5812 u102 102),Z1513,Z1513⟩,⟨(R u49 Z2706 49),Z7117,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3842,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z888,(R (R Z5266 u84 84) u96 96),Z888,Z888⟩,⟨(R u104 Z2006 104),(R Z6450 u94 94),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2958 113),Z7395,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4782 u84 84),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1248,(R (R (R Z5371 u22 22) u86 86) u96 96),Z1248,Z1248⟩,⟨Z2345,(R (R Z6753 u82 82) u94 94),Z2345,Z2345⟩,⟨(R u127 Z3153 127),Z7733,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4968 u96 96),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1398,(R (R Z5653 u96 96) u100 100),Z1398,Z1398⟩,⟨(R u49 Z2544 49),Z6973,(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u127 Z3295 127)⟩,⟨⟨Z691,Z5135,Z691,Z691⟩,⟨(R Z1630 u24 24),Z5978,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2756,(R Z7178 u82 82),Z2756,Z2756⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3878,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z972,(R Z5300 u84 84),Z972,Z972⟩,⟨(R Z2108 u42 42),Z6546,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3004,(R (R Z7600 u44 44) u108 108),Z3004,Z3004⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4850 u96 96) u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1290,(R (R (R Z5389 u22 22) u86 86) u102 102),Z1290,Z1290⟩,⟨(R u106 Z2380 106),(R (R Z6813 u44 44) u108 108),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3201,(R (R Z7787 u44 44) u108 108),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z550 79),(R Z5024 u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1414,(R (R Z5721 u96 96) u102 102),Z1414,Z1414⟩,⟨(R u49 Z2597 49),Z6997,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3373⟩,⟨⟨(R u15 Z727 15),(R Z5160 u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z6058 u94 94),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u63 Z2808 63),(R Z7236 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3647⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4266 u22 22) u86 86),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z1046 u22 22),(R (R Z5328 u22 22) u86 86),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R u106 Z2183 106) u108 108),(R (R Z6654 u44 44) u108 108),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u127 Z3051 127),(R (R Z7662 u44 44) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4911 u100 100),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1306,(R Z5463 u96 96),Z1306,Z1306⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6858 u44 44) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3237 63),(R (R Z7843 u44 44) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z602,(R Z5070 u84 84),Z602,Z602⟩,⟨Z1490,(R Z5782 u100 100),Z1490,Z1490⟩,⟨Z2664,Z7031,Z2664,Z2664⟩,Z3436⟩,⟨⟨(R u79 Z751 79),(R (R (R (R Z5198 u22 22) u84 84) u86 86) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1822,(R (R Z6150 u44 44) u108 108),Z1822,Z1822⟩,⟨(R Z2880 u40 40),(R (R (R Z7260 u44 44) u82 82) u108 108),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3756,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z759 15),(R (R (R Z5204 u22 22) u84 84) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1871,(R Z6182 u82 82),Z1871,Z1871⟩,⟨Z2886,(R (R (R Z7283 u44 44) u82 82) u108 108),Z2886,Z2886⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4282 u22 22) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1070 u86 86),(R (R Z5335 u22 22) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R u106 Z2188 106) u108 108),(R (R Z6678 u44 44) u108 108),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u127 Z3063 127),(R (R Z7679 u44 44) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4921 u22 22) u84 84) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1318,(R Z5521 u96 96),Z1318,Z1318⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z6876 u44 44) u108 108),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3249 127),(R (R Z7848 u44 44) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z5075 u22 22) u86 86),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R Z1495 u94 94),(R Z5790 u102 102),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2670,(R Z7041 u82 82),Z2670,Z2670⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3810,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5245 u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1933,Z6314,Z1933,Z1933⟩,⟨(R u49 Z2927 49),(R Z7343 u94 94),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z262,Z4747,Z262,Z262⟩,⟨(R u88 Z1218 88),(R (R Z5359 u22 22) u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2319,Z6723,Z2319,Z2319⟩,⟨Z3119,(R Z7708 u94 94),Z3119,Z3119⟩⟩,⟨⟨(R Z484 u42 42),(R (R (R Z4941 u22 22) u86 86) u96 96),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1376,Z5577,Z1376,Z1376⟩,⟨(R u113 Z2530 113),(R Z6914 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z658 79),(R Z5106 u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1553,Z5869,Z1553,Z1553⟩,⟨(R u113 Z2727 113),(R (R Z7132 u44 44) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3536⟩⟩,⟨⟨⟨Z88,Z3858,Z88,Z88⟩,⟨Z935,(R (R Z5273 u84 84) u100 100),Z935,Z935⟩,⟨(R u104 Z2064 104),(R (R Z6476 u44 44) u108 108),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2980,(R (R Z7480 u44 44) u108 108),Z2980,Z2980⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4789 u22 22) u86 86) u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1260,(R (R (R Z5377 u22 22) u86 86) u100 100),Z1260,Z1260⟩,⟨Z2352,(R Z6761 u82 82),Z2352,Z2352⟩,⟨(R u127 Z3165 127),Z7745,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z506,(R Z4980 u96 96),Z506,Z506⟩,⟨Z1403,(R (R Z5663 u100 100) u102 102),Z1403,Z1403⟩,⟨(R u49 Z2549 49),Z6980,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3318⟩,⟨⟨Z706,(R Z5145 u96 96),Z706,Z706⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6006,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2778 u22 22),(R Z7215 u82 82),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3617⟩⟩,⟨⟨⟨Z152,Z3885,Z152,Z152⟩,⟨Z980,(R Z5307 u84 84),Z980,Z980⟩,⟨Z2135,Z6562,Z2135,Z2135⟩,⟨Z3009,Z7629,Z3009,Z3009⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4863 u100 100),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1295,(R (R Z5408 u22 22) u86 86),Z1295,Z1295⟩,⟨Z2390,(R Z6833 u94 94),Z2390,Z2390⟩,⟨Z3214,(R (R Z7808 u44 44) u108 108),Z3214,Z3214⟩⟩,⟨⟨Z565,(R (R (R Z5057 u22 22) u84 84) u86 86),Z565,Z565⟩,⟨(R (R Z1441 u84 84) u96 96),(R Z5749 u96 96),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R u113 Z2623 113),Z7006,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3392⟩,⟨⟨(R u15 Z735 15),Z5179,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1786,Z6078,Z1786,Z1786⟩,⟨(R u127 Z2834 127),(R (R Z7244 u82 82) u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3761,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z763 15),(R Z5223 u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1894,(R Z6202 u82 82),Z1894,Z1894⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z7287 u82 82),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4302 u22 22) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1075,(R (R Z5339 u22 22) u86 86),Z1075,Z1075⟩,⟨Z2229,(R (R Z6688 u44 44) u108 108),Z2229,Z2229⟩,⟨(R Z3094 u44 44),Z7683,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4928 u84 84) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z5532 u96 96) u100 100),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u49 Z2510 49),(R Z6884 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 Z3253 127)⟩,⟨⟨(R Z617 u108 108),(R (R (R Z5079 u22 22) u86 86) u102 102),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1501,(R Z5795 u102 102),Z1501,Z1501⟩,⟨(R Z2694 u100 100),(R Z7052 u82 82),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3826,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5257 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1943,Z6346,Z1943,Z1943⟩,⟨(R u113 Z2943 113),(R Z7351 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4758 u100 100),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R (R (R Z5363 u22 22) u86 86) u96 96) u100 100),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2330,Z6729,Z2330,Z2330⟩,⟨(R Z3123 u108 108),(R (R (R Z7723 u44 44) u94 94) u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u106 Z489 106),(R (R Z4946 u22 22) u86 86),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1390,(R (R Z5598 u96 96) u100 100),Z1390,Z1390⟩,⟨(R u113 Z2534 113),Z6922,(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u63 Z3271 63)⟩,⟨⟨Z671,Z5112,Z671,Z671⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5915,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2738 113),(R (R Z7147 u44 44) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3557⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3862,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z960,(R (R Z5279 u84 84) u102 102),Z960,Z960⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),(R Z6494 u94 94),(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨Z2992,(R Z7578 u94 94),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4795 u22 22) u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1282,(R (R (R Z5381 u22 22) u86 86) u100 100),Z1282,Z1282⟩,⟨Z2362,(R (R Z6774 u44 44) u108 108),Z2362,Z2362⟩,⟨Z3194,(R (R Z7760 u44 44) u108 108),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z5003 u96 96) u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1407,Z5707,Z1407,Z1407⟩,⟨(R u113 Z2569 113),(R Z6988 u94 94),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3326⟩,⟨⟨Z715,(R Z5149 u100 100),Z715,Z715⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6018,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2800 u102 102),(R Z7224 u82 82),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3632⟩⟩,⟨⟨⟨Z161,(R (R Z4125 u22 22) u86 86),Z161,Z161⟩,⟨Z990,(R Z5312 u84 84),Z990,Z990⟩,⟨(R u106 Z2170 106),Z6590,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3018,(R Z7642 u94 94),Z3018,Z3018⟩⟩,⟨⟨(R u88 Z382 88),(R Z4870 u102 102),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1299,(R (R Z5413 u22 22) u86 86),Z1299,Z1299⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6837 u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3225 u94 94),Z7812,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z5062 u84 84) u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R Z1446 u84 84) u96 96),(R (R Z5753 u100 100) u102 102),(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨(R u113 Z2634 113),Z7014,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3399⟩,⟨⟨(R u79 Z744 79),Z5191,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1811,Z6094,Z1811,Z1811⟩,⟨(R u127 Z2846 127),(R Z7248 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3765,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z767 15),(R Z5227 u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1919 u102 102),(R Z6218 u82 82),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z7292 u82 82),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4470 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1153 u24 24),(R (R Z5346 u22 22) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2238 u108 108),Z6710,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3099,(R Z7693 u94 94),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z447 65),(R Z4933 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1355,(R Z5541 u96 96),Z1355,Z1355⟩,⟨(R u49 Z2521 49),(R Z6901 u82 82),(R u49 Z2521 49),(R u49 Z2521 49)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z630 15),(R (R Z5084 u22 22) u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1507,(R Z5808 u102 102),Z1507,Z1507⟩,⟨(R (R Z2698 u84 84) u100 100),Z7106,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3830,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z885 u22 22),(R (R Z5262 u84 84) u96 96),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z2001 u40 40),Z6438,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2953 113),Z7367,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4771 u84 84),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1236,(R (R (R Z5368 u22 22) u86 86) u96 96),Z1236,Z1236⟩,⟨Z2342,Z6744,Z2342,Z2342⟩,⟨(R u63 Z3140 63),(R Z7728 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z497,(R (R Z4950 u22 22) u86 86),Z497,Z497⟩,⟨Z1395,(R (R Z5608 u100 100) u102 102),Z1395,Z1395⟩,⟨Z2541,(R (R Z6966 u44 44) u108 108),Z2541,Z2541⟩,(R u127 Z3291 127)⟩,⟨⟨Z688,(R Z5128 u100 100),Z688,Z688⟩,⟨(R Z1627 u24 24),Z5958,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2745 113),(R (R Z7166 u44 44) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3868,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z966 u84 84),(R (R Z5284 u84 84) u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),Z6534,(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨(R u106 Z3001 106),(R Z7587 u94 94),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u79 Z340 79),Z4822,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1287,(R (R (R Z5386 u22 22) u86 86) u102 102),Z1287,Z1287⟩,⟨(R u106 Z2375 106),Z6784,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3198,Z7766,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z543 79),(R Z5013 u100 100),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1411,(R (R Z5715 u96 96) u100 100),Z1411,Z1411⟩,⟨(R u113 Z2575 113),Z6992,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3357⟩,⟨⟨(R Z721 u94 94),(R Z5156 u100 100),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1736 u42 42),Z6042,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z7228 u82 82),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3641⟩⟩,⟨⟨⟨Z172,(R (R Z4254 u22 22) u86 86),Z172,Z172⟩,⟨Z1038,(R (R (R Z5318 u22 22) u86 86) u102 102),Z1038,Z1038⟩,⟨(R u106 Z2180 106),(R (R Z6612 u44 44) u108 108),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u127 Z3045 127),Z7649,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4905 u22 22) u86 86),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1303,(R (R Z5417 u22 22) u86 86),Z1303,Z1303⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6846,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3229 u94 94),(R (R Z7833 u44 44) u108 108),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z593,(R Z5067 u84 84),Z593,Z593⟩,⟨Z1464,(R (R Z5760 u100 100) u102 102),Z1464,Z1464⟩,⟨Z2647,(R (R Z7028 u44 44) u108 108),Z2647,Z2647⟩,Z3432⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5195 u22 22) u84 84) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1815 u100 100),Z6118,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2852 127),(R Z7254 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3774,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u79 Z788 79),(R Z5234 u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1929,(R (R Z6274 u44 44) u108 108),Z1929,Z1929⟩,⟨Z2912,Z7333,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z238 65),(R Z4734 u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 Z1161 88),(R (R Z5351 u22 22) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2301,Z6719,Z2301,Z2301⟩,⟨Z3110,(R (R (R Z7700 u44 44) u94 94) u108 108),Z3110,Z3110⟩⟩,⟨⟨Z459,(R (R Z4937 u22 22) u86 86),Z459,Z459⟩,⟨Z1369,(R Z5550 u100 100),Z1369,Z1369⟩,⟨(R u113 Z2526 113),(R Z6909 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z647 79),(R Z5093 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1516,(R Z5813 u102 102),Z1516,Z1516⟩,⟨(R u49 Z2707 49),(R (R (R Z7123 u44 44) u94 94) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3847,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z889 u22 22),(R (R Z5267 u84 84) u96 96),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u104 Z2007 104),Z6454,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2965,(R (R Z7429 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4783 u84 84),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1251,(R (R (R Z5372 u22 22) u86 86) u96 96),Z1251,Z1251⟩,⟨Z2347,(R Z6754 u82 82),Z2347,Z2347⟩,⟨(R u127 Z3154 127),(R (R Z7736 u44 44) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u106 Z501 106),(R Z4969 u100 100),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1399,(R (R Z5654 u96 96) u102 102),Z1399,Z1399⟩,⟨(R u49 Z2545 49),Z6974,(R u49 Z2545 49),(R u49 Z2545 49)⟩,(R u127 Z3296 127)⟩,⟨⟨Z694,Z5136,Z694,Z694⟩,⟨(R Z1631 u24 24),Z5982,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2767,(R (R (R Z7183 u44 44) u82 82) u108 108),Z2767,Z2767⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3879,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z973,(R Z5301 u84 84),Z973,Z973⟩,⟨(R u106 Z2110 106),(R (R Z6550 u44 44) u108 108),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u106 Z3005 106),Z7611,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4855 u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1291,(R (R Z5393 u22 22) u86 86),Z1291,Z1291⟩,⟨(R u106 Z2381 106),Z6817,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3203,(R (R Z7788 u44 44) u108 108),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z551 79),(R Z5025 u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1423,(R (R Z5722 u96 96) u102 102),Z1423,Z1423⟩,⟨(R u49 Z2598 49),Z6998,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3375⟩,⟨⟨(R u15 Z728 15),(R Z5161 u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1765,Z6062,Z1765,Z1765⟩,⟨(R u63 Z2811 63),(R Z7237 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3649⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R (R Z4270 u22 22) u86 86) u96 96),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1048 u22 22),(R (R (R Z5329 u22 22) u86 86) u96 96),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R u106 Z2184 106) u108 108),(R (R Z6656 u44 44) u108 108),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u127 Z3056 127),Z7663,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4912 u102 102),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1307,Z5509,Z1307,Z1307⟩,⟨Z2454,Z6860,Z2454,Z2454⟩,⟨(R u63 Z3238 63),(R (R Z7844 u44 44) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z603,(R Z5071 u84 84),Z603,Z603⟩,⟨Z1491,(R Z5783 u100 100),Z1491,Z1491⟩,⟨Z2665,Z7032,Z2665,Z2665⟩,Z3437⟩,⟨⟨(R u79 Z752 79),(R (R (R (R Z5199 u22 22) u84 84) u86 86) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1828,(R (R Z6152 u44 44) u108 108),Z1828,Z1828⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7262 u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3735⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25313 ok25313)
