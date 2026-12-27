import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s16557 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131955757547606) (lf 57349) (lf 57349)) (node (lf 57727112241161) (lf 127554489745446) (lf 57727112241161) (lf 57727112241161)) (lf 9224371956933029675162) (lf 3285391)) (node (node (lf 1138699) (lf 12819005460) (lf 1138699) (lf 1138699)) (node (lf 16308986035) (lf 8707908141265799938108) (lf 16308986035) (lf 16308986035)) (lf 7315693605) (lf 3162451)) (node (node (lf 1243008891726479364) (lf 1044940129527726140) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 12953559197) (lf 1135039063399416036) (lf 16107724912)) (node (node (lf 1564827) (lf 8560172032700990390284) (lf 1564827) (lf 1564827)) (lf 15906611397) (lf 66528306077753) (lf 963875879145439256))) (node (node (node (lf 1335431) (lf 8265105211006091182126) (lf 1335431) (lf 1335431)) (node (lf 127554691580068) (lf 458800) (lf 127554691580068) (lf 127554691580068)) (lf 15101304989) (lf 3490077)) (node (node (lf 86321394720907) (lf 1062954526426628132) (lf 86321394720907) (lf 86321394720907)) (node (lf 134153036513428) (lf 129755928952906) (lf 134153036513428) (lf 134153036513428)) (lf 7047274535) (lf 3260771)) (node (node (lf 14429905047) (lf 14765514844) (lf 14429905047) (lf 14429905047)) (lf 141300197728417) (lf 62129722695729) (lf 85771570872336)) (node (node (lf 12953329821) (lf 9932570644) (lf 12953329821) (lf 12953329821)) (lf 1071978770998018190) (lf 68727329366109) (lf 7084369465202851627036))) (node (node (node (lf 11074084997) (lf 1008926171352268890) (lf 11074084997) (lf 11074084997)) (node (lf 1433647) (lf 1098999263142838320) (lf 1433647) (lf 1433647)) (lf 1153045214564941984) (lf 3178801)) (node (node (lf 13892706439) (lf 1098983323848310826) (lf 13892706439) (lf 13892706439)) (lf 66524816023607) (lf 132506789404841) (lf 3342709)) (node (node (lf 14698111123) (lf 90169080578056) (lf 14698111123) (lf 14698111123)) (lf 6912860231) (lf 16443662515) (lf 963849493148254224)) (node (node (lf 1315106069458231330) (lf 90163711967268) (lf 1315106069458231330) (lf 1315106069458231330)) (lf 16443400389) (lf 9335178535360133824700) (lf 131952670539816))) (node (node (node (lf 11208417415) (lf 105012756086796) (lf 11208417415) (lf 11208417415)) (node (lf 35737416622097) (lf 1044942872669356088) (lf 35737416622097) (lf 35737416622097)) (lf 1892547) (lf 3506497)) (node (node (lf 3422724115) (lf 12819251250) (lf 3422724115) (lf 3422724115)) (lf 103916399583387) (lf 16040943787) (lf 105564055535640)) (node (node (lf 103914654638221) (lf 107761266884616) (lf 103914654638221) (lf 103914654638221)) (lf 7046995977) (lf 2007283) (lf 12885426200)) (node (node (lf 100617059360903) (lf 120957285662756) (lf 100617059360903) (lf 100617059360903)) (lf 1108007568553951382) (lf 8658067577) (lf 12214796342)))) (node (node (node (node (lf 90119) (lf 131956025983066) (lf 90119) (lf 90119)) (node (lf 31338833158153) (lf 11408965674) (lf 31338833158153) (lf 31338833158153)) (lf 68725987057755) (lf 3350935)) (node (node (lf 5033517067) (lf 105014366699556) (lf 5033517067) (lf 5033517067)) (node (lf 12685041829) (lf 127556503011396) (lf 12685041829) (lf 12685041829)) (lf 15906709733) (lf 3342675)) (node (node (lf 1220755) (lf 13154902084) (lf 1220755) (lf 1220755)) (lf 532543) (lf 7449927727) (lf 100066497855542)) (node (node (lf 8191210140627507527822) (lf 111060070252556) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 129757137682628) (lf 8389615675) (lf 1008923970718318616))) (node (node (node (lf 7158066364012550996100) (lf 9297996782744185028662) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 990895278289027120) (lf 1400875) (lf 1400875)) (lf 16980353181) (lf 3522847)) (node (node (lf 10537279629) (lf 105014769352746) (lf 10537279629) (lf 10537279629)) (node (lf 31339772796967) (lf 134154512400466) (lf 31339772796967) (lf 31339772796967)) (lf 15638257863) (lf 3178861)) (node (node (lf 3825410069) (lf 15839256684) (lf 3825410069) (lf 3825410069)) (lf 140750441922720) (lf 141303419347177) (lf 102264245534736)) (node (node (lf 15101075617) (lf 111060607123476) (lf 15101075617) (lf 15101075617)) (lf 12470512451469747699730) (lf 114852675792889672658288700) (lf 963856090218020892))) (node (node (node (lf 13221601413) (lf 860280996443275272) (lf 13221601413) (lf 13221601413)) (node (lf 91277957943849737030778894) (lf 120958225186866) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 827459) (lf 3424567)) (node (node (lf 26939175854093) (lf 107764957872176) (lf 26939175854093) (lf 26939175854093)) (lf 35737953443865) (lf 1080992019110461608) (lf 3219847)) (node (node (lf 51129237069837) (lf 91268592222216) (lf 51129237069837) (lf 51129237069837)) (lf 1035945575865442498) (lf 16846315699) (lf 837755296490422296)) (node (node (lf 11342749829) (lf 846766893926121508) (lf 11342749829) (lf 11342749829)) (lf 14832672917) (lf 2105591) (lf 819747499211669544))) (node (node (node (lf 1677860873) (lf 909832137485139980) (lf 1677860873) (lf 1677860873)) (node (lf 62126769446953) (lf 14093533240) (lf 62126769446953) (lf 62126769446953)) (lf 1925283) (lf 3260741)) (node (node (lf 10403094675) (lf 1564728) (lf 10403094675) (lf 10403094675)) (lf 9224227824150620029082) (lf 68727060930667) (lf 10939727896)) (node (node (lf 8117414157133615939724) (lf 127552476479496) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12175256455500754599946) (lf 8121147507) (lf 16107044888)) (node (node (lf 8486322021408760414342) (lf 8707908128071660404772) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 8120967255) (lf 8658034801) (lf 12483231802)))) (node (node (node (node (lf 286739) (lf 138553498501216) (lf 286739) (lf 286739)) (node (lf 57728186064937) (lf 108863060230186) (lf 57728186064937) (lf 57728186064937)) (lf 1567320846489067610) (lf 3293453)) (node (node (lf 13624254603) (lf 882810541331480612) (lf 13624254603) (lf 13624254603)) (node (lf 16443138213) (lf 115462009143366) (lf 16443138213) (lf 16443138213)) (lf 16443613413) (lf 3293533)) (node (node (lf 3691192343) (lf 1098986074036666436) (lf 3691192343) (lf 3691192343)) (lf 1581247) (lf 16175194287) (lf 1135024766928781398)) (node (node (lf 4362346525) (lf 129751768203276) (lf 4362346525) (lf 4362346525)) (lf 1695823) (lf 16846315739) (lf 131949449314328))) (node (node (node (lf 1409392645) (lf 1135009369001230394) (lf 1409392645) (lf 1409392645)) (node (lf 10994736881380117200906) (lf 13288128560) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 778319) (lf 3260709)) (node (node (lf 5301985295) (lf 882810541734133802) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730989123407757334) (lf 134155988795496) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 16577781959) (lf 3285391)) (node (node (lf 1946378251) (lf 1062964973599031378) (lf 1946378251) (lf 1946378251)) (lf 680003) (lf 140753663525096) (lf 123154966773776)) (node (node (lf 352291) (lf 129752305074196) (lf 352291) (lf 352291)) (lf 16309248211) (lf 139105067180221) (lf 95668786282536))) (node (node (node (lf 2617319431) (lf 860290892048072712) (lf 2617319431) (lf 2617319431)) (node (lf 855780147877691534) (lf 882808885621522488) (lf 855780147877691534) (lf 855780147877691534)) (lf 106994141370981130044981282) (lf 3309881)) (node (node (lf 88520417976457) (lf 115461539381296) (lf 88520417976457) (lf 88520417976457)) (lf 11511308765289750265880) (lf 1925227) (lf 3359103)) (node (node (lf 51131384569877) (lf 846751500763267080) (lf 51131384569877) (lf 51131384569877)) (lf 581701) (lf 68727597867123) (lf 1134992876326060056)) (node (node (lf 56628540137479) (lf 1098968476816965668) (lf 56628540137479) (lf 56628540137479)) (lf 120960373522580) (lf 2056439) (lf 105564793733166))) (node (node (node (lf 92918464454791) (lf 1062954524816015372) (lf 92918464454791) (lf 92918464454791)) (node (lf 11216124835161333678120) (lf 16375513144) (lf 11216124835161333678120) (lf 11216124835161333678120)) (lf 8929278100447367282850) (lf 3162443)) (node (node (lf 14161207443) (lf 127550328660024) (lf 14161207443) (lf 14161207443)) (lf 35738222026781) (lf 1639378441399517284) (lf 11275624488)) (node (node (lf 221199) (lf 7453223273088327909388) (lf 221199) (lf 221199)) (lf 13893197963) (lf 7986798647) (lf 864786790262095896)) (node (node (lf 31338833174565) (lf 1044926379994775590) (lf 31338833174565) (lf 31338833174565)) (lf 8120885273) (lf 17249050865) (lf 123158187999296)))) (node (node (node (node (lf 1204357) (lf 7084369475098456277038) (lf 1204357) (lf 1204357)) (node (lf 128104447402149) (lf 129753781469226) (lf 128104447402149) (lf 128104447402149)) (lf 15101305051) (lf 3293461)) (node (node (lf 7453250302387237781643) (lf 11006631972) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16443220117) (lf 9003074066341757288518) (lf 16443220117) (lf 16443220117)) (lf 16443547813) (lf 3473761)) (node (node (lf 12282159251) (lf 13556768842) (lf 12282159251) (lf 12282159251)) (lf 1581121) (lf 16040911023) (lf 864770297587499024)) (node (node (lf 4362346513) (lf 91269397528596) (lf 4362346513) (lf 4362346513)) (lf 131405532717255) (lf 9298289549712696230074) (lf 117658213859356))) (node (node (node (lf 4630683653) (lf 1135012667536113728) (lf 4630683653) (lf 4630683653)) (node (lf 1053944579064422562) (lf 15570108464) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1827023) (lf 3211559)) (node (node (lf 13892722831) (lf 945860936517435434) (lf 13892722831) (lf 13892722831)) (lf 1107989974220161174) (lf 8121098345) (lf 3178869)) (node (node (lf 10537361555) (lf 76974940848136) (lf 10537361555) (lf 10537361555)) (lf 1728707) (lf 7852679219) (lf 7084369458605781860368)) (node (node (lf 1400995) (lf 7453232293481722200100) (lf 1400995) (lf 1400995)) (lf 133605092909203) (lf 139104664527037) (lf 113260972589096))) (node (node (node (lf 11208302727) (lf 9127583752) (lf 11208302727) (lf 11208302727)) (node (lf 8781505959233624260750) (lf 990895278289027128) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1876163) (lf 3350935)) (node (node (lf 87970662154376) (lf 134153237332016) (lf 87970662154376) (lf 87970662154376)) (lf 32439015923739) (lf 16040960235) (lf 10939924496)) (node (node (lf 85837127663781805736230924) (lf 9127264264) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 581641) (lf 1675407238955417700) (lf 92367030124568)) (node (node (lf 96218610196615) (lf 108862657576996) (lf 96218610196615) (lf 96218610196615)) (lf 1761367) (lf 2023615) (lf 138550143057966))) (node (node (node (lf 756683911430455428) (lf 105013292957716) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 12550856883) (lf 107764756545596) (lf 12550856883) (lf 12550856883)) (lf 7047258181) (lf 3359055)) (node (node (lf 7748434236364146507923) (lf 882810542942093372) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12953559227) (lf 16980484331) (lf 15033720928)) (node (node (lf 1319055) (lf 9395699724) (lf 1319055) (lf 1319055)) (lf 13624713357) (lf 16577781975) (lf 864791188308672536)) (node (node (lf 26940786663433) (lf 1098969576328593446) (lf 26940786663433) (lf 26940786663433)) (lf 991257) (lf 17248952513) (lf 119860592590926))))) (node (node (node (node (node (lf 90117) (lf 14362280022) (lf 90117) (lf 90117)) (node (lf 31339370061861) (lf 129753513033766) (lf 31339370061861) (lf 31339370061861)) (lf 9224371956933029609626) (lf 3293443)) (node (node (lf 2885787659) (lf 9932890132) (lf 2885787659) (lf 2885787659)) (node (lf 16308920467) (lf 9003074060844199149628) (lf 16308920467) (lf 16308920467)) (lf 7852564549) (lf 3195219)) (node (node (lf 1243008891927830532) (lf 1062954528037240892) (lf 1243008891927830532) (lf 1243008891927830532)) (lf 16980123837) (lf 1957999) (lf 983075)) (node (node (lf 1237135) (lf 8707745985290935238668) (lf 1237135) (lf 1237135)) (lf 14832672909) (lf 8121131065) (lf 1008911876090232856))) (node (node (node (lf 1597575) (lf 963865985822670894) (lf 1597575) (lf 1597575)) (node (lf 1044928033423917192) (lf 127550328602672) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 2072797) (lf 3522845)) (node (node (lf 9731940491) (lf 1098983323445657636) (lf 9731940491) (lf 9731940491)) (node (lf 134152365310100) (lf 134153975529546) (lf 134152365310100) (lf 134152365310100)) (lf 6912794663) (lf 3309923)) (node (node (lf 963870385950048390) (lf 14764728412) (lf 963870385950048390) (lf 963870385950048390)) (lf 106115624304800) (lf 70926084186161) (lf 92368640737296)) (node (node (lf 15100813469) (lf 1044916484390191124) (lf 15100813469) (lf 15100813469)) (lf 1728595) (lf 68727329366077) (lf 819740902141902876))) (node (node (node (lf 13221568645) (lf 1135026961187274842) (lf 13221568645) (lf 13221568645)) (node (lf 26941189349415) (lf 1099008059235991600) (lf 26941189349415) (lf 26941189349415)) (lf 140752589668512) (lf 3244337)) (node (node (lf 13892968591) (lf 105015306240048) (lf 13892968591) (lf 13892968591)) (lf 31339772715033) (lf 132506789388457) (lf 3252619)) (node (node (lf 12550627467) (lf 8560027915313891016712) (lf 12550627467) (lf 12550627467)) (lf 5302181895) (lf 16577880275) (lf 1008885489422041104)) (node (node (lf 10773348921001831055364) (lf 11006246948) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 14161584277) (lf 9445872510601273245884) (lf 11275272232))) (node (node (node (lf 13356032135) (lf 105012756152332) (lf 13356032135) (lf 13356032135)) (node (lf 62126769446959) (lf 13288128568) (lf 62126769446959) (lf 62126769446959)) (lf 1892515) (lf 3547567)) (node (node (lf 5570207763) (lf 11946156082) (lf 5570207763) (lf 5570207763)) (lf 138001260109995) (lf 15772246187) (lf 117658683621400)) (node (node (lf 121508719730829) (lf 108860778528776) (lf 121508719730829) (lf 121508719730829)) (lf 860169) (lf 16980549861) (lf 14362001432)) (node (node (lf 6715398561535624495238) (lf 127554355527716) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1108007568553853078) (lf 8658067569) (lf 105565599039546)))) (node (node (node (node (lf 155655) (lf 14630715482) (lf 155655) (lf 155655)) (node (lf 57728185999397) (lf 1044928579018096682) (lf 57728185999397) (lf 57728185999397)) (lf 53332555816989) (lf 3211529)) (node (node (lf 9597722763) (lf 860285396368900132) (lf 9597722763) (lf 9597722763)) (node (lf 12685041813) (lf 129755526299716) (lf 12685041813) (lf 12685041813)) (lf 16443580645) (lf 3178845)) (node (node (lf 10537312389) (lf 13154115652) (lf 10537312389) (lf 10537312389)) (lf 516155) (lf 16175194347) (lf 105564055994432)) (node (node (lf 1318945) (lf 115458116829196) (lf 1318945) (lf 1318945)) (lf 129755929673868) (lf 8255135803) (lf 1080981565829988376))) (node (node (node (lf 1409359877) (lf 864791192066850870) (lf 1409359877) (lf 1409359877)) (node (lf 10994520702000933650442) (lf 1062952873400696880) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 794719) (lf 3178789)) (node (node (lf 702640716170477700) (lf 860285396771553322) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 31339772698647) (lf 129757136912476) (lf 31339772698647) (lf 31339772698647)) (lf 15638257831) (lf 3244397)) (node (node (lf 3825410057) (lf 15838576735) (lf 3825410057) (lf 3825410057)) (lf 565315) (lf 132507124990184) (lf 105562780467216)) (node (node (lf 1008911880453062800) (lf 115458653700116) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 12470512453668770955282) (lf 114852675792889672121417788) (lf 981870488727535644))) (node (node (node (lf 13221666949) (lf 105012487651336) (lf 13221666949) (lf 13221666949)) (node (lf 96218744414351) (lf 129754318340146) (lf 96218744414351) (lf 96218744414351)) (lf 942183) (lf 3178809)) (node (node (lf 26939175837705) (lf 516144) (lf 26939175837705) (lf 26939175837705)) (lf 66524816023593) (lf 128108541542568) (lf 3391869)) (node (node (lf 51129505521685) (lf 8560036922513145774088) (lf 51129505521685) (lf 51129505521685)) (lf 963883583311200390) (lf 16309182643) (lf 864776894657298456)) (node (node (lf 15369314469) (lf 11006312484) (lf 15369314469) (lf 15369314469)) (lf 16443482261) (lf 2105583) (lf 864783495485456424))) (node (node (node (lf 2751602697) (lf 12818939916) (lf 2751602697) (lf 2751602697)) (node (lf 62125695639569) (lf 14764703800) (lf 62125695639569) (lf 62125695639569)) (lf 1990851) (lf 3293509)) (node (node (lf 12013707411) (lf 778296) (lf 12013707411) (lf 12013707411)) (lf 9224227824150619963546) (lf 13429788193594314408036) (lf 13087211544)) (node (node (lf 8117414155484147122316) (lf 129751499767816) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 12175328513094792527882) (lf 8121147495) (lf 983064)) (node (node (lf 8486322024707295297670) (lf 9003074047650059616292) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 6510272537) (lf 8658034753) (lf 113262583201856)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16107110512) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727649128457) (lf 8707755008982864412714) (lf 57727649128457) (lf 57727649128457)) (lf 1567305453124927516) (lf 3326221)) (node (node (lf 11476787339) (lf 891817740586237988) (lf 11476787339) (lf 11476787339)) (node (lf 16443138197) (lf 127556637229126) (lf 16443138197) (lf 16443138197)) (lf 15906676933) (lf 3318163)) (node (node (lf 3691175955) (lf 13289119814) (lf 3691175955) (lf 3691175955)) (lf 1564859) (lf 16040943823) (lf 123158389522528)) (node (node (lf 6509830173) (lf 134149814779916) (lf 6509830173) (lf 6509830173)) (lf 12322920488879339946054) (lf 16846315707) (lf 92369446043676))) (node (node (node (lf 2483134469) (lf 8265105220901695832128) (lf 2483134469) (lf 2483134469)) (node (lf 90068884532267569981440010) (lf 13556596784) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 1843423) (lf 3309861)) (node (node (lf 9731956875) (lf 891817740988891178) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730988573316399126) (lf 134156257230956) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 16577781927) (lf 3457393)) (node (node (lf 3959660571) (lf 1098993770618060882) (lf 3959660571) (lf 3959660571)) (lf 1614019) (lf 7986913395) (lf 131951059927056)) (node (node (lf 417827) (lf 134150351650836) (lf 417827) (lf 417827)) (lf 14698569875) (lf 141304224719085) (lf 100066832859176))) (node (node (node (lf 4765048839) (lf 882780300131205128) (lf 4765048839) (lf 4765048839)) (node (lf 1071961176664260774) (lf 909830483788398648) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1892581) (lf 3359035)) (node (node (lf 79724123619464) (lf 120959097602096) (lf 79724123619464) (lf 79724123619464)) (lf 11511308769138242289688) (lf 7315742795) (lf 3383707)) (node (node (lf 51131384569869) (lf 9127198728) (lf 51131384569869) (lf 51131384569869)) (lf 7047012421) (lf 13724936103172250681444) (lf 11274616856)) (node (node (lf 88859811084653856798556166) (lf 103365099356196) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 134155184259220) (lf 2056431) (lf 123156980039726))) (node (node (node (lf 92918464454789) (lf 1098983321835044876) (lf 92918464454789) (lf 92918464454789)) (node (lf 1466419) (lf 1062977062656868408) (lf 1466419) (lf 1466419)) (lf 1876069) (lf 3244363)) (node (node (lf 12013756563) (lf 127550328922168) (lf 12013756563) (lf 12013756563)) (lf 68723839311931) (lf 1639378441600868452) (lf 11274838056)) (node (node (lf 86441664369572614215221262) (lf 90169349013516) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 8634058124478159274122) (lf 7986667575) (lf 963865983540641816)) (node (node (lf 22542605918217) (lf 11140530214) (lf 22542605918217) (lf 22542605918217)) (lf 991329) (lf 17249050849) (lf 131954281152576)))) (node (node (node (node (lf 1335429) (lf 819750797746552878) (lf 1335429) (lf 1335429)) (node (lf 128104447402121) (lf 134151828045866) (lf 128104447402121) (lf 128104447402121)) (lf 1843421) (lf 3326229)) (node (node (lf 1155085) (lf 945860936114782244) (lf 1155085) (lf 1155085)) (node (lf 16443023509) (lf 115462277578826) (lf 16443023509) (lf 16443023509)) (lf 15369543845) (lf 3514795)) (node (node (lf 14429642899) (lf 14093533247) (lf 14429642899) (lf 14429642899)) (lf 35738222010417) (lf 16040714415) (lf 963849490866044944)) (node (node (lf 6509830161) (lf 93468420816916) (lf 6509830161) (lf 6509830161)) (lf 1071978770998051014) (lf 2072701) (lf 123155772080156))) (node (node (node (lf 4630814725) (lf 8855446079352376918102) (lf 4630814725) (lf 4630814725)) (node (lf 1053937981793255562) (lf 15838576688) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 12987084341976450695200) (lf 3326247)) (node (node (lf 11745222795) (lf 990896932791222314) (lf 11745222795) (lf 11745222795)) (lf 1107989974220062870) (lf 66528037642281) (lf 3228021)) (node (node (lf 10537361547) (lf 6125057697579801018376) (lf 10537361547) (lf 10537361547)) (lf 1459221259480481796) (lf 7718199347) (lf 819734305072136208)) (node (node (lf 1466531) (lf 91270471270436) (lf 1466531) (lf 1466531)) (lf 14832787653) (lf 9445872513900345131228) (lf 117659019165736))) (node (node (node (lf 13355786375) (lf 860268902083624972) (lf 13355786375) (lf 13355786375)) (node (lf 35737416622121) (lf 1044938474622779448) (lf 35737416622121) (lf 35737416622121)) (lf 1876131) (lf 3375425)) (node (node (lf 1204243) (lf 105015306289202) (lf 1204243) (lf 1204243)) (lf 94905178124558541550665754) (lf 16846266603) (lf 1335320)) (node (node (lf 86322065875085) (lf 1044909887320424456) (lf 86322065875085) (lf 86322065875085)) (lf 7047012361) (lf 1675407239156768868) (lf 11677319192)) (node (node (lf 127005338443943) (lf 111061680865316) (lf 127005338443943) (lf 127005338443943)) (lf 5839151175) (lf 1958111) (lf 105565330604086))) (node (node (node (lf 92368171745412) (lf 105013293023252) (lf 92368171745412) (lf 92368171745412)) (node (lf 12282388627) (lf 120958896275516) (lf 12282388627) (lf 12282388627)) (lf 7047258149) (lf 3457359)) (node (node (lf 1220629) (lf 12617244732) (lf 1220629) (lf 1220629)) (lf 12685107357) (lf 16175177957) (lf 15033983072)) (node (node (lf 1564833) (lf 1044912086343680012) (lf 1564833) (lf 1564833)) (lf 15906611403) (lf 16577781943) (lf 100063611633688)) (node (node (lf 57727649128487) (lf 107763280150566) (lf 57727649128487) (lf 57727649128487)) (lf 1794139) (lf 17248821441) (lf 123159127523406))))) (node (node (node (node (node (lf 155653) (lf 138552827412566) (lf 155653) (lf 155653)) (node (lf 26940786647049) (lf 134151559610406) (lf 26940786647049) (lf 26940786647049)) (lf 9224371956382669815962) (lf 3318163)) (node (node (lf 5033271307) (lf 1062954525352886292) (lf 5033271307) (lf 5033271307)) (node (lf 133603213598867) (lf 108864805060676) (lf 133603213598867) (lf 133603213598867)) (lf 7852564517) (lf 3227987)) (node (node (lf 10537312403) (lf 1098983325056270396) (lf 10537312403) (lf 10537312403)) (lf 16980091037) (lf 7584211047) (lf 983107)) (node (node (lf 1564823) (lf 108861046964236) (lf 1564823) (lf 1564823)) (lf 15906414733) (lf 8121032761) (lf 105561169854488))) (node (node (node (lf 1204363) (lf 1008901982096457774) (lf 1204363) (lf 1204363)) (node (lf 127554691580040) (lf 891816085010481200) (lf 127554691580040) (lf 127554691580040)) (lf 1810589) (lf 3359007)) (node (node (lf 86321394720901) (lf 882796792805621798) (lf 86321394720901) (lf 86321394720901)) (node (lf 134153036398740) (lf 120960372670546) (lf 134153036398740) (lf 134153036398740)) (lf 16040927463) (lf 3342691)) (node (node (lf 31337759285257) (lf 15570821224) (lf 31337759285257) (lf 31337759285257)) (lf 140750441922748) (lf 13577380161132323242088) (lf 95667175669776)) (node (node (lf 12953329809) (lf 103364025614356) (lf 12953329809) (lf 12953329809)) (lf 12470512453668972421186) (lf 68727329235005) (lf 837755300651417628))) (node (node (node (lf 10000375941) (lf 1080987063925211232) (lf 10000375941) (lf 10000375941)) (node (lf 61026184060967) (lf 846774590507515954) (lf 61026184060967) (lf 61026184060967)) (lf 876645) (lf 3162419)) (node (node (lf 1187857) (lf 12818251824) (lf 1187857) (lf 1187857)) (lf 66524279136297) (lf 131957033582820) (lf 3449251)) (node (node (lf 14698111115) (lf 747672308155727880) (lf 14698111115) (lf 14698111115)) (lf 47834057990151) (lf 16577880243) (lf 10469212184)) (node (node (lf 10773348921001831055364) (lf 1044925280483147812) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 16443400341) (lf 115457138689183988937637950) (lf 138549740404776))) (node (node (node (lf 7305658333200028598407) (lf 860290892316508172) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 62125695688721) (lf 1062958370958917688) (lf 62125695688721) (lf 62125695688721)) (lf 1990891) (lf 3178821)) (node (node (lf 5570453523) (lf 105015977410616) (lf 5570453523) (lf 5570453523)) (lf 7010609527555859234970) (lf 9224444023324234301610) (lf 117660831105048)) (node (node (lf 8117288054694580748428) (lf 111059801817096) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1663051) (lf 16980549861) (lf 14630469656)) (node (node (lf 8486322024707362447522) (lf 129753378816036) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 9076798001593970114710) (lf 8658067553) (lf 123157785346106)))) (node (node (node (node (lf 155659) (lf 131956428636256) (lf 155659) (lf 155659)) (node (lf 57727112224777) (lf 107763548586026) (lf 57727112224777) (lf 57727112224777)) (lf 68725718605853) (lf 3293449)) (node (node (lf 10403029131) (lf 105014366765092) (lf 10403029131) (lf 10403029131)) (node (lf 16443220147) (lf 134153572876356) (lf 16443220147) (lf 16443220147)) (lf 15638241477) (lf 3244381)) (node (node (lf 1286293) (lf 1044942872669577284) (lf 1286293) (lf 1286293)) (lf 516151) (lf 16175194343) (lf 1008923977362178134)) (node (node (lf 2214830105) (lf 120955675049996) (lf 2214830105) (lf 2214830105)) (lf 129757137682572) (lf 16980599027) (lf 117655797940248))) (node (node (node (lf 2483101701) (lf 9298023804341949300790) (lf 2483101701) (lf 2483101701)) (node (lf 10994736881380318601250) (lf 1098981670956531760) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 778331) (lf 3195173)) (node (node (lf 1171471) (lf 105014769418282) (lf 1171471) (lf 1171471)) (node (lf 65424767508519) (lf 134155183489116) (lf 65424767508519) (lf 65424767508519)) (lf 16040911047) (lf 3260781)) (node (node (lf 1269787) (lf 16376127604) (lf 1269787) (lf 1269787)) (lf 581699) (lf 140753663541484) (lf 113259361976336)) (node (node (lf 303139) (lf 120956211920916) (lf 303139) (lf 303139)) (lf 14698602707) (lf 139105067245805) (lf 1008892086491807772))) (node (node (node (lf 13221798021) (lf 860285394489851912) (lf 13221798021) (lf 13221798021)) (node (lf 131403384971431) (lf 134152364916786) (lf 131403384971431) (lf 131403384971431)) (lf 942187) (lf 3211577)) (node (node (lf 26940249612301) (lf 1564720) (lf 26940249612301) (lf 26940249612301)) (lf 66524816023577) (lf 131957033582760) (lf 3416479)) (node (node (lf 33537050976269) (lf 93467615510536) (lf 33537050976269) (lf 33537050976269)) (lf 1035941177349128326) (lf 9224480056519836713138) (lf 963856087935844376)) (node (node (lf 1026913085091496068) (lf 1044925280483213348) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 16443285653) (lf 2105567) (lf 100067235512366))) (node (node (node (lf 2751668233) (lf 9396019212) (lf 2751668233) (lf 2751668233)) (node (lf 62126769446929) (lf 15570108472) (lf 62126769446929) (lf 62126769446929)) (lf 1990819) (lf 3342661)) (node (node (lf 14161191059) (lf 115461539381304) (lf 14161191059) (lf 14161191059)) (lf 9224227823600260169882) (lf 1639371844329750628) (lf 963877533110681628)) (node (node (lf 8117414157133615890572) (lf 134149546344456) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 12175328519691862294538) (lf 8121147479) (lf 16912449560)) (node (node (lf 1384489) (lf 91263223595046) (lf 1384489) (lf 1384489)) (lf 991319) (lf 8657969249) (lf 117660629778496)))) (node (node (node (node (lf 1106053) (lf 138554572243056) (lf 1106053) (lf 1106053)) (node (lf 57728185999369) (lf 120957688315946) (lf 57728185999369) (lf 57728185999369)) (lf 1567320846489067548) (lf 3178773)) (node (node (lf 11476885643) (lf 909832139095752740) (lf 11476885643) (lf 11476885643)) (node (lf 12684927125) (lf 129755660517446) (lf 12684927125) (lf 12684927125)) (lf 15906676901) (lf 3375457)) (node (node (lf 3691175943) (lf 13288333382) (lf 3691175943) (lf 3691175943)) (lf 1564855) (lf 16040943791) (lf 9663873040)) (node (node (lf 2214797329) (lf 8707908114877520871436) (lf 2214797329) (lf 2214797329)) (lf 12322920488879339945998) (lf 16846250203) (lf 95667980976156))) (node (node (node (lf 4630618117) (lf 963875881427320896) (lf 4630618117) (lf 4630618117)) (node (lf 102816082649227) (lf 14093533232) (lf 102816082649227) (lf 102816082649227)) (lf 1827035) (lf 3326245)) (node (node (lf 9731956871) (lf 12819185706) (lf 9731956871) (lf 9731956871)) (node (lf 855784546461073558) (lf 9003074085033454960744) (lf 855784546461073558) (lf 855784546461073558)) (lf 15503777959) (lf 3482023)) (node (node (lf 6107144219) (lf 1099008064269221996) (lf 6107144219) (lf 6107144219)) (lf 1630403) (lf 8255348851) (lf 9664659472)) (node (node (lf 1351843) (lf 8707908119275567382548) (lf 1351843) (lf 1351843)) (lf 16309182611) (lf 141304224653533) (lf 102265856147496))) (node (node (node (lf 9597689991) (lf 891817738707189768) (lf 9597689991) (lf 9597689991)) (node (lf 1071961176664260750) (lf 12616958008) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1925349) (lf 3391803)) (node (node (lf 87970662170764) (lf 127556167467056) (lf 87970662170764) (lf 87970662170764)) (lf 1531963) (lf 7315742763) (lf 3473791)) (node (node (lf 85837127663781805736280084) (lf 1044909887320358920) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 4765294601) (lf 1675407239156768882) (lf 819747494782369816)) (node (node (lf 88859811120682653817520134) (lf 8707709969688055742500) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 134154513055892) (lf 2056383) (lf 131953073193006))) (node (node (node (lf 756683911430455428) (lf 860277698713649172) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11289920813158002606098) (lf 1099005860212703288) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 7315726437) (lf 3260747)) (node (node (lf 14161240211) (lf 129755190755384) (lf 14161240211) (lf 14161240211)) (lf 68723570860061) (lf 139104396091627) (lf 11678277678)) (node (node (lf 1319067) (lf 91268860657676) (lf 1319067) (lf 1319067)) (lf 14832722117) (lf 16577880279) (lf 1008901980485435416)) (node (node (lf 57727112241189) (lf 1044926379994841126) (lf 57727112241189) (lf 57727112241189)) (lf 794649) (lf 17249050817) (lf 12885884992)))) (node (node (node (node (lf 1138823) (lf 9297996778346138517550) (lf 1138823) (lf 1138823)) (node (lf 128104447385737) (lf 8707908131370195288106) (lf 128104447385737) (lf 128104447385737)) (lf 16980386013) (lf 3375389)) (node (node (lf 1206973497100812292) (lf 990896932388569124) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 103366039732372) (lf 120959835799626) (lf 103366039732372) (lf 103366039732372)) (lf 1892455) (lf 3162467)) (node (node (lf 12282159239) (lf 14094426194) (lf 12282159239) (lf 12282159239)) (lf 96718788228421268288241696) (lf 8855513644349823500462) (lf 1008885487810838544)) (node (node (lf 6510092321) (lf 9932505108) (lf 6510092321) (lf 6510092321)) (lf 999912930287337614) (lf 68727732084845) (lf 131951865233436))) (node (node (node (lf 9463472261) (lf 1008923972329013334) (lf 9463472261) (lf 9463472261)) (node (lf 1053944578863022218) (lf 16375513136) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 140752589668572) (lf 3162411)) (node (node (lf 13892706443) (lf 1044940128319766570) (lf 13892706443) (lf 13892706443)) (lf 35737953558569) (lf 8121032745) (lf 3277173)) (node (node (lf 12550643867) (lf 738665108900970504) (lf 12550643867) (lf 12550643867)) (lf 1876165) (lf 16577896691) (lf 864770301345923088)) (node (node (lf 1351717) (lf 8560036937906308562980) (lf 1351717) (lf 1351717)) (lf 16443482323) (lf 9445872513900345131196) (lf 119858042454056))) (node (node (node (lf 11208351879) (lf 860277698176778252) (lf 11208351879) (lf 11208351879)) (node (lf 26941189333009) (lf 1062952873400696888) (lf 26941189333009) (lf 26941189333009)) (lf 1925351) (lf 3408193)) (node (node (lf 1543675923) (lf 860290894866645042) (lf 1543675923) (lf 1543675923)) (lf 94905178124558541550600218) (lf 15906726091) (lf 1597464)) (node (node (lf 103914386186381) (lf 1062924286098341896) (lf 103914386186381) (lf 103914386186381)) (lf 860229) (lf 16980549875) (lf 12214255640)) (node (node (lf 100616656707719) (lf 8707773020082839044132) (lf 100616656707719) (lf 100616656707719)) (lf 1108007568553951430) (lf 1958079) (lf 123157516910646))) (node (node (node (lf 92368641532038) (lf 860290892853379092) (lf 92368641532038) (lf 92368641532038)) (node (lf 16308953267) (lf 127555966140476) (lf 16308953267) (lf 16308953267)) (lf 7852630117) (lf 3490127)) (node (node (lf 1243008891927830546) (lf 945860937725395004) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 16980091067) (lf 16980517101) (lf 16107462768)) (node (node (lf 1269911) (lf 103363488743436) (lf 1269911) (lf 1269911)) (lf 14832722061) (lf 16577650871) (lf 864793387331960856)) (node (node (lf 31338833174537) (lf 115459861659686) (lf 31338833174537) (lf 31338833174537)) (lf 51133398278219) (lf 3162371) (lf 131955220676686))))) (node (node (node (node (node (lf 548869) (lf 123159932829786) (lf 548869) (lf 548869)) (node (lf 57727649128485) (lf 11408900138) (lf 57727649128485) (lf 57727649128485)) (lf 1810525) (lf 3326211)) (node (node (lf 2885804043) (lf 860280998322323492) (lf 2885804043) (lf 2885804043)) (node (lf 8929061901273685835922) (lf 120959433146436) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 6778560549) (lf 3277139)) (node (node (lf 10537312403) (lf 909834889686761540) (lf 10537312403) (lf 10537312403)) (lf 1135012671898730652) (lf 7584211023) (lf 864791194952532022)) (node (node (lf 1564815) (lf 8707754992490189996044) (lf 1564815) (lf 1564815)) (lf 15906611341) (lf 8389615707) (lf 1135012667535654936))) (node (node (node (lf 1597579) (lf 7084387493895012302902) (lf 1597579) (lf 1597579)) (node (lf 127554691563656) (lf 12616958000) (lf 127554691563656) (lf 127554691563656)) (lf 16980353181) (lf 3490079)) (node (node (lf 9731940485) (lf 12819152934) (lf 9731940485) (lf 9731940485)) (node (lf 1499191) (lf 129756465823826) (lf 1499191) (lf 1499191)) (lf 16577798375) (lf 3211625)) (node (node (lf 1677893641) (lf 15570108511) (lf 1677893641) (lf 1677893641)) (lf 1153027620231151776) (lf 132507192107241) (lf 100065222246416)) (node (node (lf 15100813457) (lf 108861583835156) (lf 15100813457) (lf 15100813457)) (lf 12470404365078690807826) (lf 68726792364093) (lf 864776898415689756))) (node (node (node (lf 11074117765) (lf 1135030259722158176) (lf 11074117765) (lf 11074117765)) (node (lf 25841409253391) (lf 1044932977064607794) (lf 25841409253391) (lf 25841409253391)) (lf 942181) (lf 3309875)) (node (node (lf 9346855575561) (lf 105015977410608) (lf 9346855575561) (lf 9346855575561)) (lf 66524279136281) (lf 1080992019110461608) (lf 3187075)) (node (node (lf 14698373275) (lf 747672308692598792) (lf 14698373275) (lf 14698373275)) (lf 98531217821735768159698950) (lf 16846315731) (lf 819740897712504856)) (node (node (lf 1315106069256880132) (lf 97867541135396) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 16443482309) (lf 2105595) (lf 7084369471799921393704))) (node (node (node (lf 1122313) (lf 882810539720867852) (lf 1122313) (lf 1122313)) (node (lf 35737416572945) (lf 13556596792) (lf 35737416572945) (lf 35737416572945)) (lf 1925315) (lf 3227973)) (node (node (lf 10134659219) (lf 107764957872184) (lf 10134659219) (lf 10134659219)) (lf 9224227824150620029098) (lf 1941613) (lf 123158389325848)) (node (node (lf 8117414157133615939732) (lf 120955406614536) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12175328519692063694914) (lf 2072821) (lf 15033171992)) (node (node (lf 8486285992611741450374) (lf 134151425392676) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 794711) (lf 8658067521) (lf 131953878499386)))) (node (node (node (node (lf 548875) (lf 15033368672) (lf 548875) (lf 548875)) (node (lf 31339370061833) (lf 8707746001783609655338) (lf 31339370061833) (lf 31339370061833)) (lf 68725987057693) (lf 3244301)) (node (node (lf 11476770955) (lf 860290893927120932) (lf 11476770955) (lf 11476770955)) (node (lf 12013838485) (lf 8707908145663846449220) (lf 12013838485) (lf 12013838485)) (lf 15638241445) (lf 3277149)) (node (node (lf 1237015) (lf 1062957277017636932) (lf 1237015) (lf 1237015)) (lf 516143) (lf 16175194319) (lf 117660831383638)) (node (node (lf 2214830097) (lf 127552744914956) (lf 2214830097) (lf 2214830097)) (lf 129757137633420) (lf 16980598971) (lf 1080987063388209176))) (node (node (node (lf 4630585349) (lf 864793391090106426) (lf 4630585349) (lf 4630585349)) (node (lf 10994736874783047434250) (lf 13153894448) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 778327) (lf 3227941)) (node (node (lf 5301739535) (lf 860290894329774122) (lf 5301739535) (lf 5301739535)) (node (lf 93696104730989123407855638) (lf 129757942218856) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 16040911015) (lf 3342701)) (node (node (lf 1946378259) (lf 16375513183) (lf 1946378259) (lf 1946378259)) (lf 614467) (lf 140753663541480) (lf 119856431841296)) (node (node (lf 319523) (lf 127553281785876) (lf 319523) (lf 319523)) (lf 16309215443) (lf 139105067180253) (lf 1134992876326813724))) (node (node (node (lf 1105927) (lf 105012487716872) (lf 1105927) (lf 1105927)) (node (lf 131403384938639) (lf 8707908135768241799218) (lf 131403384938639) (lf 131403384938639)) (lf 876611) (lf 3277113)) (node (node (lf 79724190736521) (lf 778288) (lf 79724190736521) (lf 79724190736521)) (lf 66524279021593) (lf 131957033566376) (lf 3539325)) (node (node (lf 51129237020685) (lf 74770549178376) (lf 51129237020685) (lf 51129237020685)) (lf 1035945575395639430) (lf 2007157) (lf 85769960259608)) (node (node (lf 1368103) (lf 1062939679261130788) (lf 1368103) (lf 1368103)) (lf 134155184259268) (lf 2105535) (lf 102266258800686))) (node (node (node (lf 79790579942186610048679940) (lf 945860934504169484) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11215908654132681310224) (lf 15838576696) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 1597603) (lf 3211591)) (node (node (lf 12013723795) (lf 120959097602104) (lf 12013723795) (lf 12013723795)) (lf 1548349) (lf 1639378441600868458) (lf 11274616867)) (node (node (lf 221207) (lf 81373255860236) (lf 221207) (lf 221207)) (lf 99740291233317385788735498) (lf 8121147447) (lf 819750793317302296)) (node (node (lf 26940786663461) (lf 11140464678) (lf 26940786663461) (lf 26940786663461)) (lf 712729) (lf 8657969217) (lf 119859653066816)))) (node (node (node (node (lf 1138821) (lf 16912449656) (lf 1138821) (lf 1138821)) (node (lf 92919941079177) (lf 127554758180906) (lf 92919941079177) (lf 92919941079177)) (lf 15101305051) (lf 3277077)) (node (node (lf 13624500363) (lf 12819136548) (lf 13624500363) (lf 13624500363)) (node (lf 16443220133) (lf 134153707094086) (lf 16443220133) (lf 16443220133)) (lf 16443547845) (lf 3408225)) (node (node (lf 5838921751) (lf 13557555274) (lf 5838921751) (lf 5838921751)) (lf 1564847) (lf 16040911055) (lf 819734300642705424)) (node (node (lf 4362346521) (lf 90169885884436) (lf 4362346521) (lf 4362346521)) (lf 12322920488879339913230) (lf 16846119099) (lf 105563585773596))) (node (node (node (lf 2483200005) (lf 1008911877701107776) (lf 2483200005) (lf 2483200005)) (node (lf 837765199679471754) (lf 14764703792) (lf 837765199679471754) (lf 837765199679471754)) (lf 1827031) (lf 3162407)) (node (node (lf 11745239183) (lf 11409285162) (lf 11745239183) (lf 11745239183)) (lf 1107989974220161190) (lf 1908841) (lf 3506545)) (node (node (lf 6107389979) (lf 7231754255613330292744) (lf 6107389979) (lf 6107389979)) (lf 1663171) (lf 7852679251) (lf 138548129792016)) (node (node (lf 1368227) (lf 747687701855387684) (lf 1368227) (lf 1368227)) (lf 120410953375891) (lf 141304224653501) (lf 105564391079976))) (node (node (node (lf 10134560903) (lf 12818907144) (lf 10134560903) (lf 10134560903)) (node (lf 1071961176664227982) (lf 945859281344233528) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1990885) (lf 3506491)) (node (node (lf 87970662170760) (lf 129755190755376) (lf 87970662170760) (lf 87970662170760)) (lf 33539064487979) (lf 7181262891) (lf 3506559)) (node (node (lf 85837127663781805736280076) (lf 882780298319167496) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 860231) (lf 1675405039932162148) (lf 864783491727163416)) (node (node (lf 100617059377319) (lf 9002857874867945439268) (lf 100617059377319) (lf 100617059377319)) (lf 1098999269451923604) (lf 2023663) (lf 11677925422))) (node (node (node (lf 79174032212100) (lf 860280997248581652) (lf 79174032212100) (lf 79174032212100)) (node (lf 11289920815357025861650) (lf 1099008059235991608) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 7852597349) (lf 3293515)) (node (node (lf 14161436819) (lf 134153237332024) (lf 14161436819) (lf 14161436819)) (lf 68723839311901) (lf 16175177963) (lf 13087801408)) (node (node (lf 1319063) (lf 9395634188) (lf 1319063) (lf 1319063)) (lf 15906463941) (lf 16577880247) (lf 95665565057048)) (node (node (lf 31339370061863) (lf 1062940778772758566) (lf 31339370061863) (lf 31339370061863)) (lf 8120967193) (lf 17248952545) (lf 138551351017536)))) (node (node (node (node (lf 1204359) (lf 864786794020339758) (lf 1204359) (lf 1204359)) (node (lf 92919873962120) (lf 11945787440) (lf 92919873962120) (lf 92919873962120)) (lf 16980386013) (lf 3391773)) (node (node (lf 1206980094170578948) (lf 1044940127917113380) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 134153036513444) (lf 127556905664586) (lf 134153036513444) (lf 134153036513444)) (lf 7047274567) (lf 3228003)) (node (node (lf 14429642887) (lf 14093639762) (lf 14429642887) (lf 14429642887)) (lf 96718788228421268288176160) (lf 1974385) (lf 79172890460176)) (node (node (lf 10805813393) (lf 97866467393556) (lf 10805813393) (lf 10805813393)) (lf 1071978770998050958) (lf 70926889558109) (lf 10469965852))) (node (node (node (lf 10000343173) (lf 1080981566367072342) (lf 10000343173) (lf 10000343173)) (node (lf 8633913991695749628042) (lf 1062970465587003440) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 123709958095008) (lf 3359023)) (node (node (lf 11745222791) (lf 1062954526829281322) (lf 11745222791) (lf 11745222791)) (lf 35737953558553) (lf 108807751488355205487820840) (lf 3309941)) (node (node (lf 12550627475) (lf 738665109437841416) (lf 12550627475) (lf 12550627475)) (lf 1630279) (lf 16846332147) (lf 8265105194513416765456)) (node (node (lf 1315073083908046852) (lf 93469494558756) (lf 1315073083908046852) (lf 1315073083908046852)) (lf 14832787605) (lf 9445872513900345000124) (lf 123156577386536))) (node (node (node (lf 13355835527) (lf 860280996711710732) (lf 13355835527) (lf 13355835527)) (node (lf 62125695688745) (lf 13153894456) (lf 62125695688745) (lf 62125695688745)) (lf 1990887) (lf 3440961)) (node (node (lf 1812111379) (lf 882810542271004722) (lf 1812111379) (lf 1812111379)) (lf 103916399648939) (lf 15906726059) (lf 100066497314840)) (node (node (lf 88521223348365) (lf 7305793433487435923464) (lf 88521223348365) (lf 88521223348365)) (lf 565257) (lf 16980549875) (lf 12482723864)) (node (node (lf 127005875314855) (lf 115459727441956) (lf 127005875314855) (lf 127005875314855)) (lf 999917328870719638) (lf 9445859000902036996286) (lf 131953610063926))) (node (node (node (lf 92368641532036) (lf 882810540257738772) (lf 92368641532036) (lf 92368641532036)) (node (lf 12550824083) (lf 134153036005436) (lf 12550824083) (lf 12550824083)) (lf 7315693637) (lf 3539279)) (node (node (lf 1243006692703223812) (lf 990896933999181884) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 139100906021021) (lf 16980484325) (lf 16107044931)) (node (node (lf 1269903) (lf 107761535320076) (lf 1269903) (lf 1269903)) (lf 15906463885) (lf 8121131113) (lf 1135009369000722456)) (node (node (lf 57728185999399) (lf 120957419880486) (lf 57728185999399) (lf 57728185999399)) (lf 8191345281055680184474) (lf 3219847) (lf 123159664394326))))))
set_option maxRecDepth 524288 in
private def p16557 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x141435046cf86e60e2a311c6230d9d108656483a88347068c210439b89520e6a57dc19315f52c7e05480d4963b051c2cb8402963702e406a4b17816e0952586c4ff1607158c2dd4afb83362b9c0ab4af3834e110256fc51b04a918a607f861b0c512b6e24684a909952b5e30086688d8b1a043624ac98b561ac434b4421884211023aac1a115c11b5e02a80570311180e3018626898f122426346d582e61a8a369c03d0156007403a46d18a22094a366c5a908fa16aa365c1bb1639056e022815a8d930c5458b46c7862e2c32361c1b7163d1af60d98af28d6b11f456b469b88fa2b6a15ec75505791a4e2198b028cfb0c2457d4663835a2b2219dc32b0675191626b8644838b06b40e24161807a058221dc03915bd06fe0d681be845b06c41164231836208c2119c1b1046508be0d8822e86df0cbc1b743a9885610ea158c30d056107560d781d483a706bc0e9436b865e0daa159c30d05650926187824884ef06cc13b431d86120c72198c33107510d1e1968346874b0cc41d243a786620e9a1cac43107291896331862482e71a6c0b946218d36188232cc69b0cf9004e32c80128c6b196431a46138cb2184a301c6930c051a4634986908c231a4c30846b38d6a1aca33dc6b50cf51ac636686ca8cab1b3432a46a18da61a82303c6d30c0d19e636986788ca71b4c32946a58d621af2347c6b10d1d193e358864e8d1b1b0c34646738d8619ca321c6c30c85183e361860e8c9b1b24326469d8d8e1a722fec6c70bf91a0636386808b8b1b542e246a38dae1712350c6d10b89114635084508d3f1a7c228469d8d3a1142314c6a508a1189e351845082e7189c0b946258c5205ca303c62502e5004e30380128c07180c00945fd8bfa004a16dc30b05b50b7618582dc872710c41c9439788620e5a1b4c32f06d10db6197836c86cf0cbc1b343ab86620eaa3bdc3130ef50ca60d48328963306dc58d4af986262c620cdc19b15f12b460d28afe959b0cac566443589022b420b6c43502d914c618b853084a70c5c1294259862e096211bc1b9046d08ee0dc823a847306e411c4373866e0dca1cec43907390e6e21c839a874310e41d042b7862a0ada15dc31505750bb618982ec85cf0c4c17342e586260b920f4c1b703d107ae0db81ea847b06e411e41e3836e078a1a7c335069d0f9621b83e487c710dc1f143e1886e0f8215ac31505690ae618a82b8850f06ec143423f837208fa1a6c33506990d2619a834886970cd41a543dd886e0f721efc43707bd0c96188832486470c441914405886a1012200c43508010ffe21a83fe880710d4201443f886610fa21ec43308791106219844096231254575446f83722c42011c46f00452b4e18a8ad28d8b1ae42ab46498d8a1922590c1a1064d20ae30c86be8b1b06ec2c7858d050d1f1e05f80bb0051188e33186228ef7163c17347798956132a3abc50d0a1611c23aac7790ef61d5c16087548ef70b3416387c68ef30b3c16282cb0ef1013624d804c857b1dec15e47cb8f3e1f263fa82f10fd1008e230802303d10ba618982e88ef71dec16482bf0f911dee3e582c310550af63bd8759057a1e1258fc4b316352c761438029046a050c1754b1b80b207a2259c4b3095e177a13ac1b304e92c662c782e88c1b1a4c3064b178576047403d4b15866a12a41a641e5836e12ac0f242eb86260baa589c3130b1e0baa588c4e3012e08f212bc31704ad2c3e18881a1064508ae0d8808304552c361298b0b8a32145423843298bf60ca2584c035067711fc19d466b8d2619aa564c0e3006e2b24583cac501fd18663498618960b0b3c2ab461b8cb2186a026c04d03992aee25a8aba960717ec2204b018bf606a41934aff816e035257ec5f5064d2bee2f3831c95f310ac2f6843a95ef0694193468788fa1a1a57ac48109aa06c40418ad1045e18f43154af38a72038407f827515e3036430a4ae3834e2b8a221c5fb08851916044822e81b31b1c32240d381b205e40694443886606a422142af861a0aba577c48f03992bb62478aeb808e0732574c437023600a409c81888c7f1b4c31f4ae78d2e187e366861e95cb0694571c0b701ad07360da81cc83cf06dc0f34abb836e2aea570c31106510e7e21c80c3073d05b62c883b1080105ae0b5817502d92b7e0708100838b11ec0e2460b8c5a1b243054add8d5618ba56dc5a109e12b6629084ec95af16842ac41c1835a0702568c1ad15a1057e195833a82b702ac0ad815f03111aae36186aa82c3058406880aa95ab168c2ac4ad38afa048415c41c7835a071a338c6710d8e1992568c033038d2b3e00e801700ed2b36241803906752b2e0718100959312140e34ac782022b1631886178d62185a298c51104ad01fe04780aa80fb01fc00a807c89e710cc22144ef89e61114277452b8a56172c2984ac389a613c2074c0e901ce06222e1c6450d8e1ae21cfc51b073d095618b82548b8317042e385c28c7710e41cf46098c1218ea560c6c70ce11a9e1c289e48c7b1b1c31e46878b4613c2300c6010d0d17fe2ff86a68cdf17fc3374a8f8ce61b0c34246398d9218e233bc48f093612545474251862e0942302c6050ced18de36386368237046c08f8028957f047408c8028864f0c441934abd8a5a12242974abb80c607a218fc309063d2ae6038807300512ade0db802308c207aa0e1c1ad0385) (q (ReplayFast.packedGroup 6 0x2e2445a84d508e913b656e84ec910b245c269847583ca2e5c23d81c10c5e1aac56c88cc800f2e5c0f2847b035a001c442847506f20e0c483832d093e22cc0e1862b0c5e1aac49289171242134c561869d0b4214ec49683c112392496442892508e9241e4538b7d122511d623a88b383ca2e5c45381ed040e0834483447583ca22cc0038b9708f6070c31786ab119a11d426a84d3116a2e2448b48b3925221ac0c3888506ee0e040038b9703ca11ec4538315062e2adc0db81811166078c02c804303da070c3158633158218445bc8099005222d40418b5f122e220426b80ed17060db2459c007172e079423d8313062e215c1068b81038618cc3088b8d013a22cc0408b9a916707944538b7d11660d6c4244885910a2422483c1e3109522160f288a716fa0d4c4894869974618aa003c00710ab2e5c01d8909172e00cc1c2886a800f229c0f28b9708f621540f181ed0382001c4664855972e00b40f288a716fa2152003cb97006600ec0f2862f0d562214003886910e122165cb81e508f6243c56c84d509a6241a003c379000d21565d28854800f24a400384d3122d001e31786ab0c56229c0f28b97005a2e2c01b800708f606b434e85390a762b644428935078a24c2434c47509aa134c4344ba586b6215a492c385125107960f2892490d3217c5c48868972f079444b8b9712492e8e560836a972f229c5cb8b7d10ae0d6c4894b7996f2229a5d0c12917412e7e4538b7d173d2e8607180fe83cb229c5be81e5173f0d644894b9d8b4e2dda0f2c8a7062a0c5c0f2821b10ad24ce0718313062a2dbc14385411265222e07080e311162dbc44d490791622e244834b9b89be08fa5ccc2c7059a1f6a5bcc313062a0c5c11c8b79046d2e5e10b81e2972b1ec413087b697270c4c18a8b9181d60a1a5c7c08f047d2e36041809c97172df418a8317093a127c0f5805910a92e261898317170f138c04b823e970b18ac0e04b8392420ff448e48819242053c4404b81819623325bfc1eb08be0a1a3a1c48503851cfe1f883f70e7d1d063a0871f07d61d0a38cc431016205ca38bc71705821c625bec315062e2dee25a806303d52de622e801d03d52dde24081c716eb2b745614b738076121c0af866d0c6a071a5b8c05b069d058e0b18306903319ac0af4771862a0c5c1888819058e1dc25b7c313062a2db607b854b050d2dae307809c96d30afc3b54b6786221d825aec313062e2d725b2c7f50fb60b1c3b04b638fea0afc3f04b0586260c5c35846478a72038416282750c8e036430c86b901fe0b342ab42c585820afc5b042c38a72038416182750c8e036430c86b9160a03fa161c2c3058a2d8607f882b0aad11d623a8ad896bf020c04f460f8c1e18ba5aec08f046d2b1601b80ff158a070a5adc4a9069d2d6629d80e506612d5e0e38b558aae2d4e3528630968b14e42ab41e3862a0c5c02c81e296870c2c2c486a08a9306e40db82528a8b15242a241bf806e06fa5a0c5f715e52c660d385f709e5182e30a80fe82d302a40cf81688b2f182c0e14147828e165c2004693816602d401445738266162416d41a983521a4a08bc573022e0ac2572c2f50fcd008e0d280b700462d0a4e2c40f02ad202e10489c48b9b173440589cd040a288a405c213041a27022e6c94f12b6081c49f4023834a02dc568808f0b9a09340dc802316822b8419185c905f208f423380a70f1b2afc014827b0571173612b85cb064e0b7617c86a880470b74568808f037202dc0d285cd064e171c2e5825700462b9401e8059163200a422e823d027e09fc17445cd85ba2b4404780b705f21aa411e845d16890b7616e8ae48653131411342dd95a2023c0d2832305f208f423380b715c2172c12b81d906020bbc2e685c706220ca411481b9013600f455c80f10f1a2d3c1f987e90f3e202c0c982dc96a329dc5398583156929de2bf858514ed20f61f783f910792d3e40783f90ecd1e3623781b9080a02540a0823d08ce00a207ac3f507e60f9c3c640f181ea03c40c44b4d808601ea00bc017003a01ea5a5c1a5169317e45704b4786062bf25a2cb1915c92d0e12a85cb15c11abe189813d0311197609e82ea8187146c06183a08cab195432e4657811e162e26f823a899f0bfc35742dd8266162c20582dd0cae055a266c4cd08a6133a5a0c0bf03c2095a59fc03d0155014602881d495bf146c56f46d78dae01da59ec67b0d31041e09c810702c92cee09083e2967309ac3e145e583b21aa2210c5e508412cde3e3825695bf030c12b467f873e11bc56f46258c4a19fa311c62302ad195e3108656966b01140554b3183ae094c12885d716612cce0eb82571663060c15d4b2f896a018c1a74adf81862b7a596c17f01ad2cae1c38440962701640144ae9814a2ba2366c1330d9904ee09c813b00511b3617a86cc95fb069457e46af827a2c4a309c6130d5d2ca62ba85de8a8b15142ef4b27834217e41934b2580b601da591c13305e2055a18fc2f70bce0c7a564c40f0bca0ea2366c58905b91ac626f8238834717dc0d1419b8bda2b240cd441f8be6107c57946a984a2095c28a823c8b5718d43364509957e0aea0aac58902660c2c20785e5032610ac34a86970ca6187c35882dd05b605540ab85ab0b521b3404184d50a72038427686a90c7a036434e822f04ea15c428486a08a0b036434e82750ae2) (ReplayFast.packedGroup 6 0x243e28d880a91fb115422988fc921312e43e149078202003404f490581c221fa481c7c50f260bdc3db490184ce1fca470c8150fce23841798b210fe523f612681e7003a08ea47cc5d305ce0ba41268095047523d612682388f9f174c2e587ce91db0de41ad48e18f3a2b9440a48518066214240dc0331035213623b884c90e311f443848d58072057a361c1931389078e0f186c2910f102c44348d18066070a45fc037038522f601a815e8e330c3c38c41dd88462c3208ec11d03b91dc601d87708ae70bd42b9431f83220c7a45cc193159122ce1958b088c8b06c4322489180822242451c17502fe0352450c08309aa08ba44fc57d1675227625284a70bbd226e207819a855f15bc1574895843e123c1124893811e022c12a439787522cf41cb4891843a2bba405c4ad069907760ee82ba8dcb083c10a880a86b7224c372889106b62a22372c6e512c1224e44986e512bd224e542889186c20d5454946e592d20d4c4b146e38dc61b94238488f8d1a1a12289c51308e12236047823c9117172c2e985ba9113069c06a4887826a064c0ab488183222c8a43fc53904e921f602c807690f700dc56381c290f3016410b8877808201ea43ac08f047521ce02c8b4c90e316842a9486f8a6e155a350c03308f6081c0e146278ade1a82312c4df04791816312839480230ff419781e50cea1814300862700220eaa435c4df0a01109e1fe842690cf112418e486589a60ff41b34439886e10e442b4863812e138c1b94861803a02aa42fc0ff10bb20ac2ac41df85720aec13e81df08e11e261f683f307f21e2242dc05900f5215e02d834a8efb0bdc17a877c8e8306dc0da82208e7f1cfc3a0485580a6074a428cac70869212616f823c904f021404e436b810a0daa40fc3fb07490dae269836a8c7318e40e1481b960e10d23e7c5650b791dc6019802d126d1dbe56b815e8c7318e431645418076121c0af4475890a14e40e1827501b218aa224c6070cb5109e072853b07550b6e38c86a2858b003413b41bf8d4a1ab20b1c44b04e9036e0df82c510ba036c451828d111a223c5ae888708fe222206dc1bf058a217406d8b5d110d036e0df82c51122112442e8163172621d401c8313062a0a1c06d8b6f113614dc3b7855708ea2b34450866d1166186c08080ff031a0b6c446416396de226c29b846510ae221c0b188a1084e11d61c3837f113a225404484d707fa0eac547836c884f119442b888716de226c29b8005111621d4145888d111e057c33486a50aae1dc4444416388ca215c44384d516de226c29b816310ea0a2c44785a30ab21aec355868682c72dbc44d853711c21afc2ac859b06260c442d185a1111e058c44e42c5884e0a3c2248b6f051211d416288e710f623b43e788e4858b11d4144842705220a3c2248b6f058a219c47c8b5d110222c2162c2c510b621f45ae887708fe21e2162c5cf09ce17542de8541058a1f3c43242c586222d7416288af1152168c18d87f6858b038c29b8039000e0c5c18887cf118e090c3ec82c50fa11f6618a83170f991f3e459876f91c21afa2a0c86f11fa2d74468847f117111d6144829110e6241447b8b5d0a822302213c291037e109c23a454188fe2362213c541084e21c447a828912062d7445f847f11ad109e22484270ede218a3e4c63703a51dbe1448865160a217c23f88608c2b16043e54427960a2dbc189831116220a3c144842710ee22e445688af0072038c30a8acb01fe0494424821d117a16043e446158c2e19a456644278a9e001c18983170622185447288c504861f443e783d705e60bc43ec84270f291856588861510fa23f401c853701c6231c43e8007062a0c5c121881b10a204945b382c50edd206e18a8317062208744808581103e2da440d461596220c4c188847f10f2234401c853701c6185410e88d50b021f242ab882b0201185643c8315109604945b382c50eb915064878b0511620a2447c888111cd11fe0038317062221aa224c1bf000e0c5c1888449090611f4448890f05122c1446488f911ce21ac4584449837e2dbc1898315104e11fc23a8541050e0a4414980db1136112443a4475800e0c5c18888a3126a0a24582890511ee236443588c0889300e423c847f088e112400381af06260c542a08287003e0a4444f885d1142223423a8887120e1854340833107b20dfc44a80890bfa014c5ad8892904f22441488910837f001c42a8487090a244414988e710fe07c401b8827037e18cc30c8907825203fa45ac077043d215645a8909000e00ec42a482781b624ca16dc54f16de09cc189831506220b1c166882702660f5c20381570c3a194c16d85730a6a156245ac909116a2062470c66b1599206601d8818916b001c0f788c4916714dc56a48a780d21d6a440c007062e0c44464886b84860c6c3e84771800e0c6c121877090af0c4c18b8b8e90ab07c440cc819038521362c0855690332064319447586260c5c26f8b8e847f135434d41e5810a0ff41b64007916611d40038b9703ca11ec4538b7d062a0c5c11f8913125223840e086330c2221545cf885700b207ac22f8b93109a0d4c484484d870a0e04435888116bd08fe5cf8007114e0c4c18a8317109a238442b823f1169213600388a706260c5418b845d08ca07ac00f8059050e2132442c025050d08fe11f8059004a2dfa23ac8b3110a))) (q (q (ReplayFast.packedGroup 6 0x221c361862b0f7a05c4096812f02620e5c1ca85fd06ca013c1a284050f760edc051862684d7174c2e58407160507862b183a91172101c44587c4833717742ed8abf0d5e0624354813903c200a20c5c1b1031610ec0d685cb064a110c570880d03421e7417786ff05f20c0c3f3881502aa22e20c5c19b03a2090421d85cb04d61d5430d832508862b84398818b05de0be4181872904ee04cc2c4840f1172108434a86970ca6187c3668af50d8524ce1a989868eab10ec2e58754833710ec2e5832508862b840d082ef03a2090421d82f906061f0430d87230f7e1ed413b840f117204cc2c4869515f6066c3298af50d99056620788b915ce0562480c203040a256230dc61b0f2507460e887c10e6609743ea443b88761f044808732921f23f4031890e907f0fac41f46d788aa114c57f86d6926302441ce492d85be0a8a494c5d30bb6172c2eb81e300b21e32492c2890571244e537852114d9242603081e890ff21fc4ad81fb128d21fe10981f913e920f622a845315a21b5e43f80d481eb03d441e878e84bf2b3c01e825f159e17742ed803d02c21b5a47ec06303cd077605d8908836726c429089ae836306c40d98813139624743f9844303b9229e2b781110da9218600a88608c4f029c014449989320fdc40645058ed6203c1f5880284bf057405541d183a2097c13587248977099445341d18e4609943d841b3836214142e585d709760be42218ae111c205dc0bc81b303a2189c10d82bb13962b3c354865d11ea0b1c38a82650eb523d63e682650e4d23ce121875a8c4f272c313889b8ece0fcc3b54627825625022a8c7150ebe1db43a285510ecd06ce03e81b31396250410780690e4501b6391806d0e2915462c4889a897706c42eb84bb03a2189c4e5855104361dac3b088f185821d7415d81210f670fb43b14551836212ec31389cb0aa21cde3b082630eb5154610f81d70aa21daa313c1d11396189c1fc86478e421fd425e8071057e146c1f787e1162a227c4014627843e0fe42ce44bd897a1fd22cec7f504c60afc3eb81d70fc115463b084e985821d7225ec2630fad12ee0d889210e6e244c4e78521099a273224cc1a708aa114c57188fc891f069c27941d183a2278a195c2e10479074629089e4836306c40e882cf88860b0e40981dd901a0fdc3b441d1836212ec16185050fe6123c24c849b05de072c14a82890f82204c2f584bd14ea23cc53089a3148e074418e81970ed1074601c80e10a7217ac18484730ba6172c281865b02be0774332881501b216743138274836312ec1618505124a172c570817703162384221848f0932175c24d82ef03960a5414482f90606191c15c827703620b3c0d9c71504d61d4a0d8c4e908aa11cc2818a7514c2268c52381b10aa20cac01c8acd0366038447a823d0cca27d404080d90d3a17f40e88274859f0b1c16787b2836323c453a88f314c2268c52381b11415249625d848f03961cdc536891312431d4c134876092270b3416787b69213023c12846778ec209b438a464796721cd230ec61d04c609a43d8461d8f6e097c3e842c3891e141425d8a730586204c30e84bd859e1da2161c48f09322ad433b8473039629cc2e584bd11c20a5414489b5149e00e416186470f6d12f62e585d708762b840bb8a73052a0a244da8a4f057200e416187b30f860b1c3a944bb8976072c40984bd0f8123f606b887f8172147225dc5cb097623840e5887e91c30694570487f89721cde3fa82690f8512ee0e584ba8e431fd4351c26d0e69197639a82650fad16ee4c880cb12d515c601280aa8847108c2dd45658aca0994131872a8acb1f4413687248977242413584bb0e6914162b2865d0a0a172c19285d313a6278c24585bd0ae21fdc18d89ca8ae3122c2b845058b960c942e98499091e16f428287f3102a204c351831b0b4629d2351c48f14b60b2c30ec1cb0f8114162e585050b961264247861d064a168c53a831b0fea072c47e45058396141230ec48f14f9186e13587208ae3168c4f3452380b62c52282c7c504ee09a457b87f6887710ec39582690e4510ee135826d0f6d0b6609e82e884ef1f1413587368363038429c84d50362148c01c832b0b42167456686650cda0364282869d0c3621fc13b86950c3a15c421d80ff05b20ea4351811102ae05cc06487308cbb15942e5865d11c20c9448989cf0636273c4f585830fe9244e24781cb0b960c94539831b0fea23f63db88f9859e1d82470c48b093227a2359c0b704a11a6634c86b30a491976540848f13a9159648985210b960c9425b87f311fa126449089c9124a089c110805908a6174c2e5856511f2205447081eb05ee093432e879c924b12642e583250fe624844e484b70ba6176c3e081fb0b9a26dc0f188f988aa172c2b288e104f223e2490c813123b0b343b4491784c21f5247ec5210b960c943f985d30b7a20544098917063623842d182f713a21e740e5865d0f8223f40fd89f8922f148425e87c10396275c2c089c8922727940e585cb0932174c2de8325122e2474489892112121f02490c1fb042227da489c4990b96245c2e985bd08b223f41758143027e244c108821312ba0104589491d91c2247425d82690fe924763db87c505e61ed248bca8314ba160410887c292271f1448987b502ea04f4193890292270bcc17a87b716421e4a488c05b0699) (ReplayFast.packedGroup 6 0x243b081a700e601c406281ed0362116422a847308a6175c16387db03820aec317878d03060484321834f04de090428e89310dad05765a783f307ea1daa0adc60f0ed5056610d85d7059a23c2004c00908b6003c40984990ed102be13187d28013116c007804f03da06c40de84730b962384113848d001202bc0de8227097a1234245835f14be160c546408194ce0204504411587e61fc2004c1bd043e172c47080c503da090428d81d9049e202c057800909aa101a057c81912c100260f6802d038618ac319862f0c7a1834321822f04de0024037808702b6297a043c2cd0b39020626980890101020e2518346810300ec43481c2801f06c40278081001e146c04187330faa098416787f2801f06c402780810106021c409848d0ffa1154229851d048207b4239800f0436244405788d10c5618bc31b8643072e247413840af83da26144ba81590689003e0d8804f0102020c399824103da06b423985030b761dc40e1862b0c5e190c35582710bd609ac26a800f09d5021e0d8804f0102021c04181bd022a0884229891108aa147412081ed08e609340eb87df031e2344315862f0c5a18f431b86430bfe22840ae8271141202bc508418f930a263c4bc835312fe125c4c9858110250456027861f0361021e041873303da021a057c2c1093e12fa043c47308a62abc4c885bb0d4224443168a950bfe127c1a984bf1516125c53b4083815e020c043821b0886045428d86790cb904562e58ae102f20c94567818e810f11cc0f68083091a1dc40e1862f0c8618ac560863d022a02bc0de845503660e4428d865d010e0dac3138265097622844a6896506e208ea043c93912fe0d540438984836718f418c81ed08aa114c28e824104de06cc45080cb0d2a25320d9c48d127225fc10f81d906aa202c4c24115810602bc08a821b0bae172c570817705762b3c22a81b30a36197411d88f514de280c50c82c711e506ce2e58ae102f20c940c7c45508a60b7428e411588e6020c246877103da070c3178643015e0c6422a845312d616ec545826f06aa090454a851d010f0e641c5408383da11cc30f8087022a00cc468862b0c6618f431b86110a422b3c22a815d0a3608ec50b80831142099404e415d88aa114c28e891104822a4c4508a17049a0d1450041158a42263a043caaf0c3e06f44c886a10c6619ac0c784731516021c02d8077007e23540d941138076070a057c5650a360b54120825f03da11cc2298911015e0454246821b02ba00cc468862b0c6618dc33581d302260cec4fd41d386762a120aec5650a360b54120898506860d040ae8974822b097c0de8115031f0884021887c822b02bc0de822108e607b4290818f022a18aa0c7c1c311a200ec4c041158a42063c2b282410c7a228408a418f8aca09342b18a0a822b14842b1897a815f114c12f85650a3624440f68473015e122c10d8721022a05642b2851b05aa09040898a02822b29942c18a98815f02bc24b811483171f243154131803e01da08acb510e4102be12f81bd08e602bc110411386860d040e940af8aca146c16a824103da140c02c81d7049a202c0c5822d0066070c08980af0c55044e50e8a0f06a6284a057c63d0066070c3198611061a10c40d68645010608ac5af8131045e04cc0c780af089e181408981150bf908b64ca89331305021e5458aaf06a62a52007c63d08621914117822d001e021c1858589072a19ec2e285690ad61a7212fc25f08e607b430f848d0ee21594120826b038618cc335862b0c7a228419d897e84bf187c25b85650a36140c39085e90a4a1adc32c848d04bd0b563f5826d0e59097e30d85bb07160cfc39683650725020602781b105aa097c04082ce84bf172c12f8acf16422cfa33ec3f70fa50206040865d088619e633c862787f21c52040c6270a4211cc33e848d010209ae44a824f8a3609340ec880b04d5020644a848d091609040f685cb03ae093c57081770342020234ac24d112919f628d824103da06f41118969049a07640168a171016070c315863d0c8a23b454f467984ca18e63e983f50eb5189e30f848d12d60d7c545461f837a089a30dc40712d5183e1fa8b4e8ac715940eb818b0cee0b1c390440795160d5454a43b794be0e5c01d8638872f27cc53183458946215216ac19b0587204c13bc3f90ed1066e0cd872082b70d545314081837a115c23985dd0bb6070431586330c7a19ac040815b01560a8c00c828705aa08b426a8ab313622b3454540818c8a0204048822f09aa2a82135ca0d14220d544a6419b87f219da0c5c7db04da1c9a027c18b009e066c0d2883c84d3064417b867c8337066c027818b04d21fcc12d87d5016e2224161426984d2187405b888904d61fc20cdc19b033909ae1fa892083c30fd43a9419d8c3a1f020cdc18b009e02dc06a81a702e31d4c1fa87be82bb074c0acc637170904c60198b8d0c1e070a097c5cb11c1013e0d8804f031607bc10184590146029c480892913e5013e0c581b10f82172c470804f014b172c247404f8f6e17bc04d87bf033a013c052879304d6078434b861f11021ed417e87ce814b187405b845908a617742ed819f014202940cd87cf02ba0bfc0c489090d51013e30e851b0f721efc3db819d0bde1bcc04d81ad08b211cc2e985030f8a02a43c98903081e22e40ac86950d2e00dc33c861f0386)) (q (ReplayFast.packedGroup 6 0xf8c13544e1944e28f451c86151441113e17e8267089e06ec1a3444f85fa0a0413343b7859a0b0436f42af889e0abc59741df8726077a133c77b04ce2be2157c1b7095e0abc28e8063076d130e3d182bf0e9d12fe076854c897b12f417982f70f4912f63d782f11061032e4bc80cb12b112ee02981d4897304340b544b7882e06a224fc11b04d51266536857f14e1125e113822100b20aba041c0530105123e2478717059a0b1c39c448f8e7a1c7c15f873a87d70fac411440787ee0fc441043b1878615321cbc74b05821d1a027c5dd0bb603bc027431d834e2c6a187c5ef06390b7619a830e85b70e5c16e82db07620fa43c542dd872e0b7441f8406872f0e5c16d83b107d21e04131877285b70fdc1f882da872f0b7420383eb072d0c3e19b830f01720e72239c0b500c9113e03082ae823b0cd42eb821f023a018c157411d823a1e3220ec48d06c9101e3c8878504c61dda202c06310150ede2eb83b687631e3c1d88782876f0f941618339068d0ec6131877482370b5408d424d82ee09321cbc82304c620d216dc2db1041088e25284af04450d0e2448364861f11841cb42af8bba174c2ed85cb055d0b76422883704c6209216dc83b04c620ca16cc4e104750ae604a8188855f12cc0f54271894a12bc112424982ea2cb2117c177045d06c60bb82b880ff011c03f41a188da11ac14182810bca00a20cdc55f02ab174c2e585bd070e16fa09ec2fb05020b62099c55f0a9904be25284c8816302c43b5819b0ed2143c00486dd0db61d5c28685d705ba1eca058c0b10686172c1fc8443091e0682096c41d087904860bb84408163226c05881b0821f05dc1f040b18336002405883f7101a1be437d81550ead02c6097819b0686002428185d707ee20343f886f90df62044285850f0bd60b340cb87570ff610c4058813d0fca0bcc18e865b168615bc2b687dd0ffe048413840b188621fc40cb82cd0bd620443e985d30a061e6c17b831d0cbe198432d86490c7e02c43ee81110ade0abc38c8b4304e604b409a87e5100e0bb411d809707621012058c0b10ba6140c2eb827d04e20adc087817d039e1c64124813304520bb43f2413d827a0bec1db4267828608ea0aac55d0ba6172c0aa424d8306035a097c5cb11c204ba083c0a9084a034c06a88a3020e059401f8692845f060c06a415589fa108a097c34302aa068411783f7025d08be1338714834308bc3fa415583360d0c00485cb05b6204c38287030ed6203c570832503420bbc3cf840706061fa440b815504990b6e0cd83430012172c28185d7089e203439887d30df21bec3b3850f032a0c3c3ab87fb08622b84192817703421e6c20383030fca204409985e10b1209c43ee81110ade0b6a227c19b0012172c2eb8ae102ee0fdc3b486db0dba1d5c1f48763075f0ebc1f044078b960be41db8175064d0ede28585d305d20bac0dd82810476009c3ab439788ce14721cac4d90a010e4e0db81bb056d0d9625284c486ab098c3ca43478a2e144a1a1c511033600243b485111026144437e870116160d0c1f888008687146c28c85d705b90d0614082e883370574052819b067f110c0ae430b8ba6175c1d785610a990b761d7811f87c20f7408f834c85ab0ce419a83dc859f2e645b142c3875e0f9213bc6db0dba11c2138c27d057109be01e807a84d71e2428242618902070a12fc1b9036e1aca08dc11b07c508be39a82610fad04be12f8730822b024c11d4009801208bc00481150a2204bc3e187f504b61f5a0adc0e310f50456135815b00122c640048511022a09c4137825b0cf909be1fb87be83f707ec13742718ea6096c3ad4115822a04be097815a84df278c0f78a0083f7081c0fd89ba82b7056c135c009045f130c11742678eb609843b0425f8fe209843e9424f85be08e2126c3f7102e22e43cf422f89f614aa0adc0090a22056c116c22d045e1cac12d8724845f1c8c116cb9504ce09743e8421384f22b4a0adc0090a22056c27d822f045a0fe4109422d8f8a110c11687930de61bbc28f85cb0f7e22e419282ef05f205543da422f86061f3a116c301164d084e38a825d0eb5056e3e1873504ba1f5a004c00904261da2004c21302b6002427385cb11c20c9422182ef05f20c0c18085508457016c1ce421382b6110c30741d3833e2c7a0adc15b058506ce1fc8812835b106c21e415b8336056c004845508a6172c0d6851d016e22241c38af2835b069c2e580b9165603520adc1ad02b506c61fa880e835b00242448493092a12e44f18b73151106760ce8213040e25020cec9e3040a25a20c7c5650e66245c3f94159833a18743f9825b0fa9048e3b0875b04c61da2037c59700dd021e074812280130024409800904ed013e0798188801f0fbc40140098012244c22d804f036206f400482210b96003c4708081010e1cdc3b581d709d102063b083f90fe9002622d804f0012003c2e588e1031e05640ae826308b6013c004821b091a07b40d8847308a6020428d8911076d020622d800f034e12342e5804f03da06c422a847308a614741c886d714de110452f887506fa02020acc1590c8e1daa0c7c45b009e00240ae821b031e116c02780090436003c06281ed08a606b4120851b04de24443208637072d06b622d800f034e172c47084550fa21b5c4f98875048628220c7c5cb08b6003c47087f5009e) (ReplayFast.packedGroup 6 0x119c23083e70a3115ce20d83f2872f141c1cb43f387e60fd41fc871287e71b9c1f986ea8a330fd437144bb8caa15ca25bc03b090e1dbc2134113890e044a258c4871031112613c82b7056a174428c4439894612ea210c5670b810ee60138b1684ef0fd413b434986660ce408683d082fb05f40bb8166827304e4082816683c324b4152408181020d240f080631576084c33f4349965e2b7c42b425b95be202c12b41fb86f618ea0f0c08100b62b7c4058257016e01f2040c07d0102096c0f04133896215f45b8408180b601ec0208081026607ec02d826f06920c743df43498f7e016c1a6845d0962117c22980b1080a02040998439066a0d2430283110bf6177c5808b4705f212dc2cc43498bee0d2212dc05b00f60104040813303f5020626684a90772132c55e85f70bf205c4040825b0c71064e207819308410c3e224830e8c1b11341d243b98a1e0ee2302c1590876180e05885ec8bff2c2c23884df04a917f60d3843f070e035226cc4d909be2c5a2f9c43f087a17be0bc85cb04a90b163fa86a31025002600483948127137c049410f8b92043a118c2d7058a08c2049c6250472024c12b45ed816e095a036c4df111901a6036806b00d21d4a2f5c45f08ae13122f4c1d704ad179636086350381176e18880a68b8b10dc59445bd8a6e038c5b0451982fa0ba2263c5f906490d062c98340860309c426342b986022c3a11bc23701260ae2072c0e50a3116ee23d81c0810f021c0c445ab88c6116c26240a7814e2d9222ac45d08aa131213dc27b056916a6018814d013d167624084ed0335098e2d585dd0b9e16a429688c911ce167418a82630fbe0afc3b4459d800e0c4c18a831706221f443ed859d055208e411b88df08ca22122d5c8c9160a16742d4c315062e0c443e887cd11ce0afc3ad459d800e090c45840a78632029a106c1af0419165e10d8872875714dc1d5418b8316070a1a4c7570a5d05162548348828305140a0439d873a104a2cac6230b5116460d283228b03106c2bac1a7087d05060a0802886cb143c1b2412d8be604b22b6c5910b2a11c22b5c483117915a605c83a08acb0d9426284a90741158e253857508e1157602380aa86df00fc5924089886210b404484d706dd154629b854d0d021ae4426451d86ce14742a14369886210b41b4454d885a10bc29b83a48a8f10b421785370a86223c1d24543885a10ac2a3433b885a10bc29b85430675151e2d084108a872b5c1d2453f8116024431d4367886210b4269836686d302141b4453d843a21da29dca8f0a4114960a784128a4310b421780e3074d147e1b4851d95821a2a28cc53b04e9144e2fa832486db134c1b6406380c6144a28bc3050b81144e25a834c87c715e41f140bb8176094a285c45d08aa132a282c48516ad07a61298255017e07a2281c5470a86177a1f2c5750bbe151c1f240bb817608f2274c53f0a7a177a26dc10502161f1a261c489098912be2fb852e894b12c42ef43af913a13121a7c54900521f1c02c8256855f087c25584c484e3114c22e850080f301e402a805b0741017e1a7805f0c7507d602d807883c7136c28041038ba6171c29640fd8206001407e41cd8aea0eba0cdc48111a104f62c9813c826712d447e40278336107c1388027168e073415780b10bae078c15e81f500b201ec021813283eb1b2415d803d045d04ce257890f0265078e2e985db0b962704511826b02e207d44f681e3095e243c44f42af8a4e0aba24bc5ab0869073602081cc889f129424684c88847108c54283571511108e1ae835115250e660fd8398880b006c010807a8773016c40543a988220e763468666839b12540e64399938628e40fa89ee850f0aec14343978bda1a641d44201929e288c10089ec86a71edc3a982cd0f8509c613880d2841b014c30141f383e608344a1893b03fe24fa106c20d041607c44a5420d86a6256a0f9c1f3042a07f410489bc83e707cc4db8201139907ce10681f313e90d4e0fa894686872554105893c85bb251449e81f1129d0b0e4a9835f145d09c60cd84fd004e09c4157c4a5098d09c61c280b10447254c51c8361145d0726111827103922502138c1fd041226ea111c9f3139607cc4ac41c983e225220d0ca5f12b20d845364027804e066e2e985cb0ace108a099ca2f14620d4c51c411d836a072401440a7859e13a43b5404f89860b341cb4027809e146c28c80a7122201cc12f841f0bae0474013849e823b029c027851b0a32244412f84ff083e175c585855f023a08bc161826a823b01cc05b825f0bba174c2ed85d70146034455c81a101e21532053c04f016e097c27f84fd01a60e140518343014e0cd41ad40a78a362c2c0cd82fd0d5210141ad404f89fa029c26c851d095a013c20f85d7045e13aa053c11d036a013c27f84fd083e13642eb80b90a2e0b74069822f1146113c11c826b07c60f841cc8099014d047627e8343009e08bc26c84fd05ba13fc2eb81df092d029e23883b91571013e27f84fd083e17742ed85d70146029c16e811d036a088c03880d1019e2ae402780f102660d1c405849e8267174c2eb8132844713f426c82710a3a0d0c2eb84d909fa0b7427f824d03be0dfc05c839d055e089208ec4fd0686047403884fd05ba029c05185d70e821e3424b411d89fa029c051837f09b2088c28e80b9073a087c0db811c89d7)))) (q (q (q (ReplayFast.packedGroup 6 0x2a9a066c62f0d5618c4352848509a613c42d08485154a03262c1886e80230274002800307860f341e481ef00b2086c0f68523070a07940088a91037e2612008c4850192262c4c6858307b614dc1fe8010819312140198085038618ac31986310c6e2b0430886a506d2113c04f80c9019a06fc552891b13fa05242c1834508720b742ad8245055a0aac29a859f0da907962b68aad13262a5c1fe83db0066079204ec005013a121400183c3079201640f681fb06ee070431886a50b06155c2ad8537154a168455341fb83f6160c2428a9b154214dc5aa83aa83f70e144c48a9b037f14dc2c182dc813b000c1e68523152e001400183c3079a0f240f78059043607b404e8ab309022a8c1bc8993140a00cc02984a3031609041218563143502761bb8aa2800b000c1e68059043a279c02c821d00060f244f0852300b208744ec8059043a000c1e189df0a6e016410e800503f607bc10d81ed0b060f6c11d809d13ca06fc43889bf0d72218c340881e813b14dc4dc897113ba21c435c86bf0d7618dc34086110d560d14198809d04f508ee1bb89da83f70de44ed400580060f0c1e683c900b20874291800513ce27844ec89df0a6e0ff42c183db074a1a0435c88710d4d001602c821d000a25ca008c6c50749001600181fb07860f2402c821b043a07b429189e113b2277c4dd801107b60012008c4a307fa14dc00884d109ae14dc2c183db00420e9434486810c121ae41a28553048216944df89c7049e274a0fdc3cd00b208744f3409d84ca0272001c1ef00b2086c10e81ed03f60e8c4cc89971356014c25183db047626b4001838506ee25bc4d4803307fa079600281c30c562b04340860d03c900161fe8445088e079454783a4800726b44d589b10902142c1bc89a907fa151431581c3000600141b68a8f074d1516560868106da00341d3450b936212041c6896f0066062c12082430ac6266a11dc23b132d0e8e29189a683f7148c4d383bb07820e8c02c821d03da07ec1c28379132e15b44d689b1135212142d08b75038107ee02c821d132e0eec1e083a303de016410d81ed133215b44d6896f00a6128c24285830066070c0c582dd03f618c43178241048611344cf86a50d56266c2ad869b0b4a26c428589a484770f1c4d985830475142e26f824e889f00cc41343b38766051a11dc485135614dc2f2855683df016410e81ed0a46270c5108a31133a0f341e18a3d146a160c24283db0a6e155c35c86c10d0218d41988005038505b61c6816d06e501665a6805500b2113c00e807d0a8a26744cc804d132e07bc3d882430a1608ec4cd4545879215d45a6852300ae15141354573939628840f789f2889f14c422782568adb2aa41e189b28ad307dc10189ba8ac72e1c0a388628a1f26cc4c989e71566143c5544559863620b2277c2a90d79100e2778402841b0cb41064435810a10d2228c0d5071a02cc23683b306e5097623e84d3065e0ff429b869f08a219cc300825c841b14dc23e80850062134c106450f81c6206a097c13f005101e6246812f008601e2097c50f025d15161f1806080f315a403c411b89b6046a030c48d09950176030805d03110eae24081c080eb0eac03a44a587561292043c3ab010d08de1d5823687cb0eac1f243af87560eba281c3ab0a0513a61d584e88a0b0eac44e44d587561512078c3ab01e112ce1d584b281d30eac07443438756177a0c4c3ab03110676372819d0685041e0cf8106813b0034002809c836f0eac0db85ad0b6613e425983f2886f14dc1064435886a00cc5b544338a720aa448285c310990bce24882f287cf1c7438d83e90e3d0eae219843704d50bce26f85b90a010b76019850484bb0db400683aa84631df43a482f30e95031627b84fb07e501d618885f90a0501ae29c847d0b4613542ac86b90c7a036411840218d8a2d6200dc3e70db207b403580c507ce1b6412e801b03da00840da81b700ea0b721f3c6f1004206d41f3451989121402256c09709c608ea060c0c100510006000800b01fd019623184ab0952019401444a5895a1292166c2cd0bfd14261668b3689df0b342b644db859a158a0a0c2cd02810d3e166834e89930b34574413b859a04ea25bc2cd09b511c6166850883bf0b340ef411d859a04721a3c2cd068d041e166810688db0b34349446b859a2c2a234c2cd0ead119e16686ca88c30b34363445b859a2afa22cc2cd157100a6166802887e70b34238427b8b4213ba0dfc23f037e21c20fdc5390a0902e605c81fa8233046413d4319859a090406287c6861b0c34453404f8632013a0b4c429114605a21dbc0b90c750b061db8709057e0b0437443e7836e006c45a406b80d61bc213bc6f908da116c234846304ed031637a80c504be1b62062c3f30de206dc06281b507ce087a1f9c6f5036e06e4368845b08c607b40da81b709920e621f3c01b004201da1efc3e707be0d444b143e792c20f7e1ac835f15090f464be8a7b029e2692106c4a301c608321a4c64d0c590ce62e985be866f17442df4335804e17b2199c0b70bd10b562fb852c859b0cd419c8573059a0b541ef85c902ee11041f942cd8ae60d242b983e70a321c340d486f708ce118422c846b0dc60ccc19b83390dda0f3c1e8870f0ace0a6c14c8293059a1c4417b8a5114a6291452c89c9096e295a28cc3ef07da1baa1f3c46b08b2) (ReplayFast.packedGroup 6 0xaac03e41b789fe06da166c25f05990586155816083830bdc0e043218a92142216ec25f08c107e616e81f8818b031417bc2ab0035097e12f801a84ef073c13b42cb85961fd2164c2c90fd90a1614282e884f709ec1a9423b8556006c11d420592b208144e54207840e29b2176c39308e10b8628183e081e703cc0c442dd800e07f40fb884a83f3001c46281f9109d080643f820084c309ac24f85d904c108ee234823a83f709f423441f183f60d0a0f3c5730ad207c202ec05d03cd0ab6156876085ab270c5b98a2e85971e7c17b881685931e6417b8804858304140858028855b1db417b874485572c640ae427b84f61fd4164876a84f70b2c47c4277800e12ca0a0c14107fd06760ce85cc84c30f941f183f284bb28c41a88a2e83e3270c4f781f1144101be016806e80f3000c56d807884b708c43a8424f87c607aa122c8910a55047e08f81830c75025604a832a84831064367423d87160e3c20c8862847713941f942378eea101c412422b89520f8a0b6c59305d9050e0b6823681430284264413f96da0f5a08ec28905da050c09f811c841b124443541e9827e062407782ec803f0dc431d401d83160d0a004c271001207a200ac01d002a007a0fdc5c50af20fca0f7c21700c50796252834c837f0bf40cdc06d01a5062e2bd857707e5061e39f83e6804314e401040938126094a0c0c4df07e505b6170818882cf16c42db834282cb1454235813d047905860138394826b05ec0c380d682032174080411b851e0ec208cc46f00c718ec03140ab811a02aa083c49510d5007e00f834e819b05fc0bc816680c7018c1ad40c982f204e204cc05b00c6096a03ac5b309d101860d280d480ab16842d38a2c802704d42c3859480230154115400380ea00442cb848d0086004c00180610132029c2638b49159e058204ccacf03150186001838300260184008859701462d2c5a080a704ee046422c4003891a165c00880750026026400d80c90bf2000c234852c8007004c00880c9169205d4001859700ea026456788910a4611940df816c8193165c0088075002602642468043159e062c0534099969608bc053805982920aea009c0110b2e12340098099019208bc02c80a681930264009848d098a118c20e807500c207b444880110b2e000c2918043037e0e34064818f0a12094c23783b310c5032651d89c3146e25dc0cd814f019218ca04cc013091a131425384630022165c02180cd014611c40534013891a131425384630a46110c00985910131004e2cb811b0622123426281070a0a0c8400880751122000c291804302ca0604009838c8303035405988a308c611741ba837308a210020b2c11b091a131422184a708c6148c02180a3093d046e221848d098a129c23185230133010c04c41078886123426284a708c6148c02185c711c20266567849e80eb01d427e84c301320c442fa85130b62141204cc07509fa010c246859700220264066c11b014d01d624681e5000603ec030809900ea006c1c08385112212340e085270a5207bc15182a505021354183818102f6059203ac01b0702123418881e50a52149c0e0807509d20f4a04cc099169623840d28323098616dc1384099870a08bc0308071112200442cb800301f6123402180cd08c606ec26282b509fa0262066c385045e018403888910022165c00180fb091a010c0668099057601642538577018903360218523070a123420f84fd09f2033204cc09905821c2c37082c70e0d02664518377091a041c0f782a303de0a9418382df04fe11b404c802883df15840e081e584e213120e0c4c101890186008807d0382165c0218061094e1b2415e41c1969613320dfc38306ea004a0c5c01b08b60aec08d81498b92175c29640c980621864308890680a704a42774013878e0eec06480310316014c4ed89e5137627644ef832f0025014e018814900a5062e07d81290a1d0526094866280a72a9c54889fd15522a6c51a847d09a610d402984a303ee1674132818a819304a4064411b80b2015c03b40cd898a09ac231811b07c608bc56740c992e6264c331898a80b30aec25384c4802300442cb88910ae5004602c837906ea22440018011139600dc04e86330c3218444bc8907029e29aa04fc0b104ae0b540c74059912201640088003139600dc04e86330c22299c064838514d625e4042814f013d032604e862f0d5629bc24284d309e21684535409d890a22fa02cc0110b2e000c291838107760e0c4f98a6712f2298c537820d14d1004e04284d308fa10da008c8910b2e000c0088a7107820ddc1ba837914d625e44e58a6f14d2053c07188508023000c291801114e20f044f98a631396299c5358a69035e014c196803707fa0f6c07183a70d1218d4009808512f20e141308a6e80230f1c5384003800600444d083cd14e1004600181ef00b2086c10e81ed0a46004453389a113e6298c4e583c9078606bc251848514d629a41ed853707fa09741d28a6f0d120e1431a88d112f100460f6837906ee25e44d089f314c6272c537803303360f0c02984a3090a062c3158a6904861a041ed853714120e941fd8862800b028c22c4003802202740028003079a01640f6852301922acc1e68a97079a0f241d5862b155a15b41ed83fd0a890326008809d000a000c1e183c900b207b424281c1090a18c435280cd0192)) (q (ReplayFast.packedGroup 6 0x5c2064c58905ea064a062c3e104d502fe1108014815b080c14f827f05c6119a047c5f1091616b427a852700ea06f2020c025008208740fa4047892a097c5888047015a03bc03684df011e163c17e8081066a15741c38165017d02060ec81db01020fca056c0471622125412f8101112602b4155855d070e02fc0ec81db027600a40628105050604f4036825503060ed407c40bf81260c8412b82fb019102b624a81011126011c588825f0a02078c13881f100ae21ac1c284dd09b20e7c1c380ad02fe05e418c80bf05ba15742018139023a085c10c81d705720bbc0a182230612065440a87330ed21ff43f387df1012179c0cc811108620afc09b8866832b0c2413687150e5a1c9c397848f0e5204440cb8431026e0c3a0a1c2230ec21fdc3f187eb0fe61cac3f787db032a16242838137058a029c47581fa820314441ca40ef87720e141c38b11092a097c07780b108d6157c04f83050aba077410b8219044503be023889304aa050c2ae8179060a04e2074c53901c20402067c015022902ce3cf83f90e89029625d831e804b057401282ab063a1154001888901660c74155841f0a320902012c0a3002a0aac01285ab08b1009620d841f034e005406780250886087422085c70b9e07a407480ef053a02a41834025802a086c01280a50bd9009601282ab08aa21d2012c015037206ac11e81a715fe00942c5423d863a000c11e41ab80e611b422c808f1111021e0d5808680fb01f408a42f18432087400e42e9885205aa173c3ef0f510b6621485c0815f1fc4057880c85a70e141c185c085970b2c1fc82ac85770aec3cb40558b4a015452142c9947e168c52041238556048a163c4a103a90af6155835285770d543ce42318462274a0aac37f02aa18ea132c26510d504fe09f82a084c3053c20a420b8f8a103c3df420594f62ab45558a4900d628520a2c261028a081205ac20b068a02d2105ca391386082c510416583720592140c25f066106060dc818082370f3408d416582ca0b62009c40d002502061408080834306843d687af08121eaa13ec3250bde0c8a13dca2712ee054c51b4279813e0e52133c0b10286063a0f8c27100ae0b320d0c1a1081e102c421407b83e201ea132c4df04ce1ac2128c31908d6095202cc5c900b108de415812e831712642c18585156103de0c581de817b152c07b80bd068e18ea0f8c1f107a104c6512835912a1006600c8130830f02f41d0416d945e12c44e1401f805202f400f40f582da061c13280f4846312c453c4207840e28ba0fdc5e10619005e11883f9002d05b611b81fb02da1dda0fdc237080e0faa0f8c15102a625ba0d1c5ad0b660eba0d0c27b108d05b61f483f70ee503ae12982dd04a2175c2e9831901d612fa0a1c31904a90486090835d06c62582090ca8906be25a2060c3f907da1d3205ec0bd0181032e5a9812e813f172c19c408d8b920cda034c5c90ba2175c0f840598ba2175c2ec81f0808700642b8401d80b20894021806902ba0aac00d84fb067e0af416981fb003901a60d0805980d2010c02c84c102ba110c24482ab003613dc06280a704fa050a034c2ab00d2032c313873480d301642608043018a13f40ae81a3043e110c29385f7055615741c382c700fe0234220817702f60f9426a816d060e295415682c907e21f2a02cc05902ba010c22184890a4e007615e83150bee0aac00d84fd09ee0b4c00e818b09aa09e42cc82bb0832048202cc2ab00d22562021c15d0086106c1c4809103460aac2ae821f02ba17dc20d844102ee0cfc04f80590579027e0ae85f7083611040bc833f0556027c51042e1945a28ac2d08a28858f1574430853f0699013e02787a10e960b1c3d342d38556006c15e84f7028509ee2068840835b17dc0d6422b84560fcc26d82e084b7120427681c684070a7c5c882a4828b080c107894080bf017c0a242318462096c3c382f10efd005e25e8016822b09ec266811484f7057422182d3055609ec034894f016212ba169c15d0bee0aac16984890ef2110c279827b00d205e41ad894e85a70b4c08ac1150ea60fe43e1411582ba110c13d811485a713340ae85f705a61234296850d09950b4e266815d0bee14b405882c284df0b4c1a481c284c3270c4a982091441032e0658a20837b14141f9414383160ada08ac19d037a0452097c55b088e155208ac11506c60d7c4e6804d14c1045649f895b009a0d744ab40d1816e0452040c2e705d208d40974017802e20bc17a883880af11941a1404388360e3a00bc4bd0f4d005603e82ab00ae005c18880150085015e4668016802b005413740178086020417b8017070606a200bc043070a01f4068826f00ae016c067803d002e10141bc84eb067a17242e885d700460984193814309c9020603e82ab0086133401e885b01020e0c026857506590566155860302b103ce5138a3d143e281c0358a3a81df03bc079435b887614c4116400f86b6003c3b5435b87da0fe43b1435381622c5c0ac43458422080c4f14015816200540ac420786ba28e205ac2071395007618a801c80f729ec4c6814d1359010e03e82f7008601ec05a807d1112057217bc33f01030bdc1a284cd01010d3e29e805b04b90d1613d8a2080c311b4030424184820e3a1a1c4570a010cc62358256865b0e640b842ed83160bb2040c08108450cae013816685ef) (ReplayFast.packedGroup 6 0x220a043c3c30a9a247a040c06d125e21b40408377121502060438927010210b4215856b00f619b433485a50c6a1a3c47d8413029e220c14a88990d42233a043c4dd010e017c28c40878b3601ec040c37b124501ee216842b075215aa03bc3690ce222f2036c92f00da10b4215837f070e0e1445b89191216248c044867515821a3c3328411159a15042d2888311320a5447d406d8cae10c4216837f073e1fe40368387163901d60ed807480c30304173874e801f0184007407581760a02039c1ed002a01d40398077129607dc100407780e60844100407580e6083c100407380e6080410a81fd13e101ce4a2895503fe0802038c21915d901be31886a510dd018647483150bb50166012807680af0e140b5404f89a6021434386130b51007e23e801e807f087403c402784122b12005cac5001601ba00fc0e10a72217a002c2ab0009003e0cf80a0801306ec05e4005800a137c06885fc800b00144358009160a137c0dc826b00b20caa004c009002a0014435800900e2003c2d785b50702007c01380b8803f009458281e50845003e002886b00c209e4004800f0cae00fc036400f80120184002886b00e601c413c808d003e137c068822f001e08e404c84ea801f001411781b909be0184004802510d601c413c80f7114603440e98afd15f200fc007828f009e01ec15d8a20801f088402b800e807f163c03984df037202042f6401f89be03440dc8155076e007c45184ad010e11ba002c009002a018400484ff08a6124c24a84df007e025400280d100ea028c0388025044203540cf8307046a07ac109826a80eb12540dc862508b20b7c08482a2800b137c0688b05037206940c4801500e6001407880e707a900fe2c884df01a2074c00484ff00c20b2c2498495007e1254077403f854a00fc42d81ed04610026004807509be045406880d702ea023c435833503b606041a0819a811f00240df886a8013137c249849509fe0b0c28c82270011021e2c783170a36021c0b38285059901d632b80d2809f01ec0274061892221ac24884df037201842af83f280c3124422f85b30b5a09dc0308075004a0bcc1328291017d01d6106807503722c140474075892221ac0b08b0500ea06dc112811480c302dc1404005800a0182045c4250199021e56f84b5018501ae15181e116d900760f68014800f0434430804500ee043403581cb000e011400e81ad088601fc021808704ce088a043c07f0086006c2f58251031e0b0a00ec10d00d6001c00e82f10241007600e810d052a0a6c03581cb10c2010c00d8045011609e400f80868117001c00e810d166a02441c44087821a001c4308121162a0f7a00ec10d052a0a6c147806b0396001c59a83bf070e0072035c6d302290076048808b00fe2bac035808704b20074079818f01ea0c8c0878324810f08640f7406b80fe02c40794007808a0a6c14a828f021a2cd40458091070a013424d838307860b4c03f8acf00d6021c430800701d6089406d8565162a031206dc49b09820524081811b0475031600d845501e603e407a4087815601fc17288610086006c22181ad087e10f40bb85c90b960f8412c801f031e0d2c00b813080d7006c1c2810d00fe0a6c1478b35012201341e18861008a0e0c0a0829505a602ac17282190a5601ac0438443031e1382043c18b03420812035c10d09360e0c0268295051e2cd4045886100860114055807f0036001c598889304a209f42f9830b010d015e5bd824e803b091400e405585c201541644007800e106c0628057052a041a02bc00700ae06142ec8317062201ac1df83e105b501ae003809b018a036c5ae81011186231c454806b070e235a080c10111b1001e0628007020f225c08384b104c5001e0888b5d0136031406d8101000e175418985cf062e0a542df8119118a23dc47288ad11b6169412182d7103904665ae800706260c5408c88d9118622a446382a905ae1694414411996ba001c18a831102320aa43ec8243118222bc2d285588233237423f88aa82232d7445d88d3052a23bc23f88fe820f07b400a81f8818b06140bd85cf09e617641e180c480af17742e7852f0bba173c02b852c820306142e7817b0bb20f141e583e1088209aa047c491011e068a03ec18d03221d82034c3ad082e051a02fc1ad020201f402b85290a4e1224155801b038213dc281826b00d2017c1ee4101891201f402b85270a520aac00d84c109ba0fcc28184e906ee0dec1e740f980d20f7203ec2ab00f9015e18b8007039e0c4407c8057119903e6294817b09e606140e081cd04d5017e254805f023e08aa077c025017d03260a880fc8127121401682090385018e09982b68033000c1b28b25003600fc00c818680bb086c00a405782b208b2004c0b100ba074421d805704aa00240bc8183060200540318323033a2b842e4892480c7017421d84e701de1ed415c8443019202ca02bc01509be1464083805d087607440588057012607cc077405780ae09c40c0849309be1464083805d08760744058824b033a03bc08c405d81620054069837f070a017426f86570a3202dc03185ec80bb00540698b11026a092413882bd00ba072407c405d81620af458b81a500b903263e280c90f7d03e63a9801501621f0427380a906fe0e141c380b3076e06a4105818d0f721efc1cb8a8706c2259a077c2f91602))) (q (q (ReplayFast.packedGroup 6 0x66246804b004a0062026c3c305860094161836f04b901261c1897680870ddc51d403d90f227ba01ac2911479006e05a816c80230dd41c18a33009e25da000ca1f01c207b44a981250036270c0008a2f090e2b12000c00113de006c11384ab091a004200dc00113de086451c836312a5000650f80e103da0aa40008953005604940284001943e0aa407081ed0036270c01b8475147a00041e08a3501ca2bc45d040018552038451781130c5618cc31b80d90c3209d422581d50252000200dc21d1472287c15481ed02521614168864b0ca218dc30c8001058d005e510821d1472085c4f78a1f007a28dc07d8297144e054400b801b0165005e14b8a27042e010c22482b5006a05f400b4043944202cc15c80a6807b10cc51e4035864a0c8c2e481b0805b12240084029807a25da00fc01512a5004e06485a5046d004602284c4800f0de400380450011001e0018007091a004402282ae8023000c08a4009891a10741cd84c4800f00fc0088009070a12341bc8383009a08640228007052a0a2400f80b10bd6131422a849d006a00b4014830305fa04b403a8013031d00d64d88a6f12d6280c525802b055204940708050805b11f42d08a9d135a27fc4b38a4914d60cbc269802b035e038429c81250c5100a640b83f90ed9007e51b8953133a28ec5108a1f0b420494015801e8027048c1fa80ae800f01340228219009200fc0da8385091a0e0c20e85eb098a115425484a700260424003846d0146093403240138b8206d41508013014602a4126859105da11cc014827f002e029c52a4013802621d402b807e80270a841298013031e0ae41928323008602ac2e3817705d60a1a009c5c112a6267402a8a21024a1db2008c1ed009a07b403c814480130e141bc8383006a2a8c5598aad13ce00241e18aa9002225b40168481038e2ddc31585a70d0229fc213828b14990046024800300220162004c03513ce0e14559848106f22a8c2698383155a1234024809b1366016c01b82ef038e096c5bb8a71054618ac31985e315821864009896d00060e4400488651551004e2408209024a2b1407e800d0296004c1b6405b870a2acc01a89e7136600dc53f838306f22ab45ce8aa2806b0e1401f896d147a29c4107805b136600ac0928035051201c45268a0501c20aa4028c60b0c6e03640b18050806b016c01f838314e228f453f831b12da26cc0928aad02a200d202dcab3147a29c400382950706164453f8aad0b820c6c2d387f680af022c12b4005800a2c5a023ca39042a254a01dc03b0cb501160d6815c807b053c4ce402f805e05ca01dc02f0c0d006e2b38429021a006c18282a48037145c086801b060a015a00dc305021a00ec00d813f099e0bfc32b816a8077145c24a810d007a0c14046817d09f2077a00dc429060a145c00d80470971006e01e8429060a027c0468b330076006c152829f096e0414085858d04ae09542df81db03b202b42f882c108ae2b3c194403d821a00f418282e8807b043418282a516220b6201dc0a9060a05a201ac0b3161e1d82017c03b10b200d4017835d124d00d601a803d004a2c9402d403b86be00be485802f006a0e0c4918431070a0de4036892b123214ec432402f9106011401d802e80b7017448a404591060d7401a804500ba0d7c493891510b2016c02c405d80ba0d44485405d80ba01b6036802e80bb0d4403b86830cde020402e80770d0a19cc01a8383124610c41c283791256219448c405d914a0d641ab885300ba243203bc351005e1484441803b879a242a01ac077006a00bc1e58882806b01dc441802f006a248c01d8077110621b4017842d0856054c209868f0cd2150414d889880ef00bc03b891f077a01ec493886d007610b42158923029e104c34786690a82021a03dc077123e00ec436842d085611e403d8923029e0e7445e407b877a00ba03bc86d0076148434286010ce61a3433488b3125610b4215836912320dec2928922807700bc485803b079a21b41ba88831246053c216842b082600bc34586810a4201b61e0891e8077242c4368919005e0f34441802f078e01dc4914035853223ea017c07b006a21b40178383121500be03d892f00da24ac23e803510da00bc44c803b010900be03d803510da01b4495892f01062164017847d010b02140af4083806a21b403d892f00da24ac0418883159a02163328ac106ce0df448c4083806a21b403d892f000e00941df8927123e1544475407b925e01b4495847d006a21b4491807b1216151c2a1891f0d161a3c560866906ce057c2a08acd123200bc44c8883012221640da800701da116400a407b806a21b4491806d125624bc1bc851d123100d6497806d1256020c48f80351246168403d890b010a0f0c441408580ee24642d0842b04c21a3c356823f116e025c27186910d7e053c018847d0d6a03a422688e30d0e212447d4035925e01b4495808512160d744938035010f021c44c4035810a242c01a847d092e057a043c35f06a221640208914810b020c1dd891e8107020c48580851232151c1ba8922810b10c41b586750c021532041c03506750206218842f010501de0428431085a147c044406d810e02040368077125d0226216842b0a4901de43689191216120c03b4087810201b4497886d1232021c1c08922810f10b421583690cea180434780870a4a) (ReplayFast.packedGroup 5 0x2b140e2815b0c5600a4340837914660ff41f783a68003001c51e800d002a26745108129002207b4022800112a6000c01f83c1138628d40718ac50902010c0044001800228d40038a3d07820032000c0670022000410f84ab144200544e1899d0252038c0138481005a28ea000c015133a0044510806700160002008c00d00f20452006c015133a00340948a20801b00344e18007147a081c2458015133a28bc01c8a210022185c07f8ba101c228d450f828d144e03241de8a36802318c408981ed0ef2079a006c207069e0b0a005c035000f001c161801d0015001e0088007001607b403c80b4801700544ce8011138600dc5108129090a160c2de8a350a9e0a8c13988cb013a09bc562862b0c6618c400680df01ba18f430c86a50c9e03f4097855705a202940c8831f089a14cc153865f0cc201ac324802f140e0acc1238232800f00544ce8a210252160c00889c3090a00dc2a788cb12a605141b1800b0126009c1378a390c6618c406f80dd0332001c30c86a512ee03f409780c700760c7a008c019058600544ce801914420044513828900020452008c015133a28840948583002628dc1c080111475006601e8015133a288409485830032254c00d8039006228bc4bb803f147210cc50f8289144e004c1c18a36803700544ce8a210252160c0298a1f0512289c0098a370032254c01080fd029a25dc1c1801a804300544ce8a210252160c0098a370032254c30c86bf025e168c51d838100370d3c1034019802a267451081290b06019c0158053143e0a245138013146e006435f812f0b4628ec1c082c2803300544ce8067144204a430c80fd029a01241614015802a254c02780330036006414a8007006628f40108a3b144e168c00a8953144204ac00c83c9084212e413d875080330b0c00ac01b0536288400c8a39147a15fc00d828f002a287c10b835713de28c415480630fc1006600d804100320972010c01b0042224400d802100be12544a98359146212a4262402180420e141034021840e00cc00d828f143e28f451c857f08ee0a541c083c3097209ec51a802107b20182019c29b0037013451c801b006615fc0254033803601441c2801b00aa287c1498a3d009a270c51c847b078628d403789c312ee00cc02680b5038a28e202ac01b00a2013405a89c31472012c23d8b450d8218d43a18033070a25da028c04d016a270c51c847b00a228f42bf8055143e2d1436086350b7501560268a3900a228f42bf8a3b016a270c1458a270b46032c1d54051879a006e026801a809f0d8c51c404d85aa013451a89c3079a28f400c853712a62884242858316aa024a025c3cd1479)) (q (ReplayFast.packedGroup 3 0x244a003c02301a6026c003876b0ade02c458b8229019e17b40ec81cf016e0ccc12f80a70012003c3d940098ec21db405982ad00fa09a432f86610cb619243108653022e0ac4366876302de1d7c0ab86c3081a1d9c0348764800f033c05883330fc202c4067833307f21d72001c58102b900060008a390006002451085850eb200040038a21008e21e403940078012000451c800d000e28f400a899d138611ec1e08a3501c602d45624009800600544ce8127003d000e00189530002013a001c00d000e28f41e38015133a000c4e18291002d000e0f68001147211ec00a899d006e001c51e800d078228d407183c7146e) (ReplayFast.packedGroup 2 0x2ba110c000800307f201140024003808a000c1624005800e001409140078cee1da2002c005083e0572002c023000a2b8c0ae4005819e02c4002800706660b3c01282ab122606ca003c0b1019e0ccc00282ab0ed2001c0128023014e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16557 : (runProg 6 (evenMask 217) (s16557,get4 s16557 0) p16557).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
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
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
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
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6481 := (m.poolC false [27, 51] [30] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h40 h44 h76 h86 h88 h90 h92 h100 h102 h104 h106 h124
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s16557 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5405 u22 22) u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z980,(R (R Z7380 u40 40) u104 104),Z980,Z980⟩,Z2344,Z3324⟩,⟨⟨Z194,(R (R Z6142 u40 40) u104 104),Z194,Z194⟩,⟨(R u90 Z1268 90),Z7730,(R u90 Z1268 90),(R u90 Z1268 90)⟩,(R u49 Z2548 49),Z3697⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z6522,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,(R u90 Z1538 90),(R Z2801 u86 86),(R (R Z4304 u22 22) u86 86)⟩,⟨⟨(R u79 Z749 79),Z6998,(R u79 Z749 79),(R u79 Z749 79)⟩,(R u102 Z1967 102),Z3086,(R Z5006 u76 76)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z5495,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1018 u88 88) u92 92),(R (R (R (R Z7505 u40 40) u88 88) u92 92) u104 104),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,(R u102 Z2389 102),Z3456⟩,⟨⟨Z275,Z6226,Z275,Z275⟩,⟨(R (R u90 Z1337 90) u92 92),(R (R Z7801 u40 40) u104 104),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,(R u49 Z2598 49),Z3771⟩,⟨⟨(R u79 Z557 79),(R (R Z6638 u40 40) u104 104),(R u79 Z557 79),(R u79 Z557 79)⟩,Z1648,Z2872,(R (R Z4752 u22 22) u86 86)⟩,⟨⟨(R u79 Z787 79),(R (R (R Z7111 u40 40) u92 92) u104 104),(R u79 Z787 79),(R u79 Z787 79)⟩,(R Z2028 u104 104),Z3194,Z5116⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5864 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1129,(R Z7563 u88 88),Z1129,Z1129⟩,(R Z2504 u104 104),Z3545⟩,⟨⟨(R u79 Z344 79),Z6346,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1401,Z2680,Z3849⟩,⟨⟨(R u79 Z657 79),(R (R Z6757 u40 40) u104 104),(R u79 Z657 79),(R u79 Z657 79)⟩,(R u36 Z1771 36),(R u113 Z2947 113),(R Z4892 u124 124)⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R (R Z7203 u88 88) u92 92),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,(R u106 Z2170 106),Z3228,(R (R Z5205 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6046 u88 88),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1190,(R Z7649 u92 92),Z1190,Z1190⟩,(R u113 Z2532 113),Z3618⟩,⟨⟨(R u1 Z414 1),(R (R Z6422 u40 40) u104 104),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1481,(R u113 Z2739 113),(R Z4078 u76 76)⟩,⟨⟨Z711,(R (R Z6841 u40 40) u104 104),Z711,Z711⟩,(R u36 Z1834 36),(R u106 (R u90 Z3001 90) 106),(R (R (R Z4941 u22 22) u76 76) u86 86)⟩,⟨⟨Z960,(R (R Z7274 u40 40) u104 104),Z960,Z960⟩,(R Z2238 u108 108),(R u63 Z3265 63),(R (R (R Z5350 u22 22) u86 86) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5409 u22 22) u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z984,(R (R (R Z7427 u40 40) u92 92) u104 104),Z984,Z984⟩,Z2351,Z3328⟩,⟨⟨(R u1 Z213 1),(R Z6178 u88 88),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 Z1319 90),(R (R Z7751 u40 40) u104 104),(R u90 Z1319 90),(R u90 Z1319 90)⟩,(R u113 Z2568 113),Z3706⟩,⟨⟨(R u106 (R u90 Z495 90) 106),(R (R Z6542 u40 40) u104 104),(R u106 (R u90 Z495 90) 106),(R u106 (R u90 Z495 90) 106)⟩,(R u63 (R u15 Z1563 15) 63),(R u63 Z2824 63),(R Z4462 u124 124)⟩,⟨⟨(R u79 Z757 79),(R (R Z7009 u40 40) u104 104),(R u79 Z757 79),(R u79 Z757 79)⟩,(R (R u102 Z1971 102) u104 104),(R u63 Z3128 63),(R Z5043 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5597,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,(R Z7518 u88 88),Z1023,Z1023⟩,(R u102 Z2394 102),Z3467⟩,⟨⟨(R u102 Z288 102),(R Z6294 u88 88),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1343,(R (R Z7822 u40 40) u104 104),Z1343,Z1343⟩,(R u113 Z2623 113),Z3810⟩,⟨⟨(R u44 Z581 44),(R (R Z6646 u40 40) u104 104),(R u44 Z581 44),(R u44 Z581 44)⟩,(R (R Z1657 u88 88) u92 92),Z2896,(R (R Z4787 u22 22) u86 86)⟩,⟨⟨(R u79 Z794 79),(R (R Z7145 u40 40) u104 104),(R u79 Z794 79),(R u79 Z794 79)⟩,(R Z2107 u42 42),Z3200,(R Z5181 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5970,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1155,(R (R Z7614 u40 40) u104 104),Z1155,Z1155⟩,(R u49 Z2512 49),Z3575⟩,⟨⟨Z356,(R Z6362 u88 88),Z356,Z356⟩,Z1411,(R Z2696 u100 100),Z3868⟩,⟨⟨Z680,(R (R Z6772 u40 40) u104 104),Z680,Z680⟩,(R Z1812 u100 100),(R u113 Z2956 113),(R Z4909 u76 76)⟩,⟨⟨(R u90 Z904 90),(R Z7227 u92 92),(R u90 Z904 90),(R u90 Z904 90)⟩,(R u106 Z2180 106),(R u127 Z3249 127),(R Z5245 u124 124)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z6070,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1200,(R (R (R Z7667 u40 40) u92 92) u104 104),Z1200,Z1200⟩,(R u113 Z2536 113),Z3637⟩,⟨⟨(R u65 Z437 65),(R (R (R Z6466 u40 40) u92 92) u104 104),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1496,Z2755,(R (R Z4114 u76 76) u124 124)⟩,⟨⟨Z721,(R (R Z6866 u40 40) u104 104),Z721,Z721⟩,(R Z1893 u38 38),(R u63 Z3019 63),(R (R (R Z4949 u22 22) u76 76) u86 86)⟩,⟨⟨Z967,Z7290,Z967,Z967⟩,(R u44 Z2248 44),(R u63 Z3269 63),(R (R (R Z5361 u22 22) u86 86) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5414 u22 22) u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z988,(R (R Z7454 u40 40) u104 104),Z988,Z988⟩,(R (R Z2369 u38 38) u42 42),Z3378⟩,⟨⟨(R u65 Z227 65),Z6194,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1323 90),(R (R Z7776 u40 40) u104 104),(R u90 Z1323 90),(R u90 Z1323 90)⟩,(R u113 Z2572 113),Z3747⟩,⟨⟨(R u15 Z518 15),Z6566,(R u15 Z518 15),(R u15 Z518 15)⟩,(R u127 (R u79 Z1589 79) 127),(R u127 Z2841 127),Z4692⟩,⟨⟨(R u15 Z761 15),(R (R Z7020 u40 40) u104 104),(R u15 Z761 15),(R u15 Z761 15)⟩,Z1977,(R u127 Z3162 127),(R (R Z5054 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5707 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1048 u22 22),(R (R (R Z7532 u40 40) u88 88) u104 104),(R Z1048 u22 22),(R Z1048 u22 22)⟩,(R u63 (R u15 Z2421 15) 63),Z3493⟩,⟨⟨(R u15 Z320 15),Z6310,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1366,(R (R Z7831 u40 40) u104 104),Z1366,Z1366⟩,(R u113 Z2634 113),Z3823⟩,⟨⟨(R u15 Z620 15),Z6666,(R u15 Z620 15),(R u15 Z620 15)⟩,(R u49 (R u1 Z1679 1) 49),(R (R Z2911 u88 88) u104 104),(R (R Z4795 u22 22) u86 86)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z7156 u40 40) u104 104),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R u106 Z2115 106),Z3212,(R (R Z5193 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5986,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1176 u88 88),(R Z7633 u92 92),(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R u49 Z2524 49),Z3586⟩,⟨⟨Z390,(R Z6378 u88 88),Z390,Z390⟩,(R Z1418 u26 26),Z2700,Z3880⟩,⟨⟨Z690,(R Z6795 u88 88),Z690,Z690⟩,(R u44 (R u36 Z1820 36) 44),Z2966,(R Z4920 u76 76)⟩,⟨⟨Z937,(R Z7237 u92 92),Z937,Z937⟩,(R (R u106 Z2184 106) u108 108),(R u127 Z3253 127),(R (R Z5316 u22 22) u86 86)⟩⟩,⟨⟨⟨Z173,Z6094,Z173,Z173⟩,⟨(R Z1204 u22 22),(R (R (R Z7672 u40 40) u92 92) u104 104),(R Z1204 u22 22),(R Z1204 u22 22)⟩,(R u113 Z2540 113),Z3661⟩,⟨⟨(R u65 Z447 65),(R Z6481 u92 92),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1503,(R (R Z2778 u22 22) u38 38),(R (R Z4190 u22 22) u86 86)⟩,⟨⟨(R u15 Z732 15),Z6909,(R u15 Z732 15),(R u15 Z732 15)⟩,(R u102 Z1901 102),(R u63 Z3036 63),(R Z4955 u76 76)⟩,⟨⟨Z972,(R Z7317 u88 88),Z972,Z972⟩,(R u44 Z2252 44),(R u127 Z3292 127),(R (R Z5369 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5432,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1000,(R (R Z7472 u40 40) u104 104),Z1000,Z1000⟩,(R u102 Z2376 102),Z3418⟩,⟨⟨Z244,(R (R Z6207 u40 40) u104 104),Z244,Z244⟩,⟨(R u90 Z1333 90),Z7796,(R u90 Z1333 90),(R u90 Z1333 90)⟩,(R u113 Z2576 113),Z3761⟩,⟨⟨(R u79 Z550 79),(R (R Z6603 u40 40) u104 104),(R u79 Z550 79),(R u79 Z550 79)⟩,Z1606,(R u127 Z2850 127),(R Z4740 u76 76)⟩,⟨⟨(R u15 Z766 15),(R (R Z7061 u40 40) u104 104),(R u15 Z766 15),(R u15 Z766 15)⟩,Z2015,Z3175,(R (R Z5082 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5752 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1071 u86 86),(R (R (R Z7549 u40 40) u88 88) u104 104),(R Z1071 u86 86),(R Z1071 u86 86)⟩,(R u127 (R u79 Z2447 79) 127),Z3500⟩,⟨⟨(R u79 Z335 79),Z6326,(R u79 Z335 79),(R u79 Z335 79)⟩,(R Z1390 u92 92),(R u36 Z2664 36),Z3842⟩,⟨⟨(R u79 Z645 79),(R (R Z6724 u40 40) u104 104),(R u79 Z645 79),(R u79 Z645 79)⟩,(R u113 (R u65 Z1705 65) 113),(R u49 Z2921 49),Z4827⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z7180,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,Z2125,Z3221,(R (R Z5200 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z6003 u40 40) u104 104),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1181,(R Z7639 u92 92),Z1181,Z1181⟩,(R u113 Z2528 113),Z3613⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z6398 u88 88),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,Z1464,(R u113 Z2727 113),(R (R Z3986 u22 22) u86 86)⟩,⟨⟨Z697,(R (R (R Z6822 u40 40) u92 92) u104 104),Z697,Z697⟩,(R u44 (R u36 Z1827 36) 44),(R (R Z2990 u26 26) u42 42),(R (R Z4935 u76 76) u124 124)⟩,⟨⟨Z949,(R (R Z7258 u40 40) u104 104),Z949,Z949⟩,Z2189,(R u127 Z3259 127),(R (R Z5326 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z6114 u88 88),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u90 Z1262 90),(R (R Z7690 u40 40) u104 104),(R u90 Z1262 90),(R u90 Z1262 90)⟩,(R u49 Z2544 49),Z3680⟩,⟨⟨Z455,Z6494,Z455,Z455⟩,(R u90 Z1527 90),(R u102 Z2787 102),(R (R Z4298 u22 22) u86 86)⟩,⟨⟨(R u79 Z744 79),(R (R (R Z6975 u40 40) u92 92) u104 104),(R u79 Z744 79),(R u79 Z744 79)⟩,(R u102 Z1957 102),(R u127 Z3061 127),(R Z4980 u76 76)⟩,⟨⟨Z976,(R Z7342 u92 92),Z976,Z976⟩,(R u44 (R u36 Z2262 36) 44),(R u127 Z3299 127),(R (R Z5392 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5406 u22 22) u86 86) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z981,(R (R Z7381 u40 40) u104 104),Z981,Z981⟩,Z2345,Z3325⟩,⟨⟨(R u1 Z200 1),(R (R Z6143 u40 40) u104 104),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1271 90),Z7732,(R u90 Z1271 90),(R u90 Z1271 90)⟩,(R u49 Z2549 49),Z3699⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z6526,(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,(R u90 Z1539 90),Z2806,(R (R (R Z4305 u22 22) u86 86) u124 124)⟩,⟨⟨(R u79 Z751 79),Z6999,(R u79 Z751 79),(R u79 Z751 79)⟩,(R u102 Z1968 102),(R u44 Z3087 44),(R Z5008 u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5497 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1019 u88 88),(R (R Z7509 u88 88) u92 92),(R Z1019 u88 88),(R Z1019 u88 88)⟩,(R u106 (R u102 Z2391 102) 106),Z3458⟩,⟨⟨(R u102 Z277 102),Z6230,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R (R u90 Z1338 90) u92 92),(R (R Z7802 u40 40) u104 104),(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,(R u49 Z2610 49),Z3773⟩,⟨⟨(R Z562 u76 76),(R (R Z6639 u40 40) u104 104),(R Z562 u76 76),(R Z562 u76 76)⟩,(R (R Z1653 u88 88) u92 92),Z2874,(R (R Z4768 u22 22) u86 86)⟩,⟨⟨(R u79 Z788 79),(R Z7115 u92 92),(R u79 Z788 79),(R u79 Z788 79)⟩,Z2083,Z3195,(R Z5125 u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5868 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1130,(R Z7566 u88 88),Z1130,Z1130⟩,(R (R Z2505 u104 104) u108 108),Z3547⟩,⟨⟨(R u79 Z346 79),(R Z6350 u88 88),(R u79 Z346 79),(R u79 Z346 79)⟩,Z1402,Z2686,Z3854⟩,⟨⟨(R u79 Z658 79),Z6761,(R u79 Z658 79),(R u79 Z658 79)⟩,(R u36 Z1772 36),(R u113 Z2952 113),(R Z4899 u124 124)⟩,⟨⟨(R Z887 u22 22),(R (R (R Z7208 u40 40) u88 88) u104 104),(R Z887 u22 22),(R Z887 u22 22)⟩,(R u106 Z2171 106),Z3229,(R (R (R Z5206 u22 22) u86 86) u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6054 u92 92),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1191,(R (R (R Z7653 u40 40) u92 92) u104 104),Z1191,Z1191⟩,(R u113 Z2533 113),Z3620⟩,⟨⟨(R u1 Z415 1),(R (R Z6423 u40 40) u104 104),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1491,(R u113 Z2745 113),(R Z4098 u76 76)⟩,⟨⟨Z717,(R (R Z6849 u40 40) u104 104),Z717,Z717⟩,(R u44 (R u36 Z1838 36) 44),(R u106 Z3008 106),(R (R (R Z4946 u22 22) u76 76) u86 86)⟩,⟨⟨Z964,(R (R Z7275 u40 40) u104 104),Z964,Z964⟩,(R Z2240 u108 108),(R u63 Z3266 63),(R (R Z5352 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z5410 u22 22) u86 86) u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z985,(R Z7431 u92 92),Z985,Z985⟩,Z2352,Z3352⟩,⟨⟨(R u65 Z221 65),Z6182,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1320 90),(R (R Z7752 u40 40) u104 104),(R u90 Z1320 90),(R u90 Z1320 90)⟩,(R u113 Z2569 113),Z3742⟩,⟨⟨(R u90 Z502 90),(R (R Z6543 u40 40) u104 104),(R u90 Z502 90),(R u90 Z502 90)⟩,(R u63 (R u15 Z1569 15) 63),(R u127 Z2834 127),(R Z4546 u124 124)⟩,⟨⟨Z758,(R (R Z7016 u40 40) u104 104),Z758,Z758⟩,(R (R u102 Z1973 102) u104 104),(R u63 Z3140 63),(R Z5044 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5606 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1044 u22 22),(R Z7520 u88 88),(R Z1044 u22 22),(R Z1044 u22 22)⟩,(R u63 (R u15 Z2411 15) 63),Z3488⟩,⟨⟨(R Z294 u86 86),Z6298,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1349,(R (R Z7828 u40 40) u104 104),Z1349,Z1349⟩,(R u113 Z2624 113),Z3813⟩,⟨⟨(R u44 Z585 44),(R (R Z6647 u40 40) u104 104),(R u44 Z585 44),(R u44 Z585 44)⟩,(R u49 (R u1 Z1669 1) 49),(R (R Z2908 u88 88) u104 104),(R (R Z4788 u22 22) u86 86)⟩,⟨⟨(R Z810 u76 76),(R (R Z7152 u40 40) u104 104),(R Z810 u76 76),(R Z810 u76 76)⟩,(R Z2108 u42 42),Z3201,(R Z5185 u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5974 u88 88),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1167,(R (R Z7616 u40 40) u104 104),Z1167,Z1167⟩,(R u49 Z2515 49),Z3581⟩,⟨⟨Z365,(R (R (R Z6373 u40 40) u88 88) u104 104),Z365,Z365⟩,Z1412,(R (R Z2697 u100 100) u124 124),Z3874⟩,⟨⟨Z684,Z6776,Z684,Z684⟩,(R Z1813 u100 100),(R u113 Z2958 113),(R Z4910 u76 76)⟩,⟨⟨(R u90 Z905 90),(R (R (R Z7231 u40 40) u92 92) u104 104),(R u90 Z905 90),(R u90 Z905 90)⟩,(R u106 Z2181 106),(R u127 Z3250 127),(R Z5266 u124 124)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z6074 u40 40) u104 104),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1201,(R (R (R Z7669 u40 40) u92 92) u104 104),Z1201,Z1201⟩,(R u113 Z2537 113),Z3639⟩,⟨⟨(R u65 Z440 65),(R (R (R Z6467 u40 40) u92 92) u104 104),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1497,(R Z2775 u22 22),(R (R Z4116 u76 76) u124 124)⟩,⟨⟨Z722,(R (R Z6867 u40 40) u104 104),Z722,Z722⟩,(R Z1894 u38 38),(R u63 Z3023 63),(R (R (R (R Z4950 u22 22) u76 76) u86 86) u124 124)⟩,⟨⟨Z969,Z7292,Z969,Z969⟩,(R u44 Z2249 44),(R u63 Z3271 63),(R (R Z5365 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5415 u22 22) u86 86) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z989,Z7459,Z989,Z989⟩,(R (R Z2370 u38 38) u42 42),Z3380⟩,⟨⟨(R u65 Z232 65),Z6198,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1324 90),(R (R Z7779 u40 40) u104 104),(R u90 Z1324 90),(R u90 Z1324 90)⟩,(R u113 Z2573 113),Z3756⟩,⟨⟨(R u15 Z524 15),(R (R Z6574 u40 40) u104 104),(R u15 Z524 15),(R u15 Z524 15)⟩,(R u127 (R u79 Z1595 79) 127),(R u127 Z2846 127),(R Z4716 u124 124)⟩,⟨⟨(R u15 Z762 15),(R (R Z7021 u40 40) u104 104),(R u15 Z762 15),(R u15 Z762 15)⟩,(R Z1998 u40 40),(R u127 Z3163 127),(R (R Z5057 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5739,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1049,(R (R (R Z7539 u40 40) u88 88) u104 104),Z1049,Z1049⟩,(R u127 (R u79 Z2437 79) 127),Z3495⟩,⟨⟨(R u79 Z328 79),Z6314,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1367,(R (R Z7832 u40 40) u104 104),Z1367,Z1367⟩,(R u113 Z2635 113),Z3829⟩,⟨⟨(R u15 Z621 15),Z6670,(R u15 Z621 15),(R u15 Z621 15)⟩,(R u113 (R u65 Z1695 65) 113),(R u49 Z2914 49),(R (R Z4796 u22 22) u86 86)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z7157 u40 40) u104 104),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R u106 Z2116 106),Z3214,(R (R Z5195 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5991,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1177 u88 88),(R Z7635 u92 92),(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R u113 Z2525 113),Z3589⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z6386 u88 88),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,(R Z1420 u26 26),(R u49 Z2706 49),Z3881⟩,⟨⟨Z691,(R (R (R Z6799 u40 40) u88 88) u104 104),Z691,Z691⟩,(R u36 Z1821 36),(R Z2986 u42 42),(R (R (R Z4921 u22 22) u76 76) u86 86)⟩,⟨⟨Z940,(R (R Z7241 u40 40) u104 104),Z940,Z940⟩,(R (R u106 Z2185 106) u108 108),(R u127 Z3254 127),(R (R Z5323 u22 22) u86 86)⟩⟩,⟨⟨⟨Z179,Z6098,Z179,Z179⟩,⟨Z1235,(R Z7685 u92 92),Z1235,Z1235⟩,Z2541,Z3665⟩,⟨⟨(R u65 Z449 65),(R Z6483 u92 92),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1504,(R (R Z2779 u22 22) u38 38),(R (R Z4191 u22 22) u86 86)⟩,⟨⟨(R u15 Z741 15),(R (R Z6910 u40 40) u104 104),(R u15 Z741 15),(R u15 Z741 15)⟩,Z1923,(R u63 Z3037 63),(R Z4960 u76 76)⟩,⟨⟨Z973,(R (R (R Z7336 u40 40) u92 92) u104 104),Z973,Z973⟩,(R u44 (R u36 Z2259 36) 44),(R u127 Z3293 127),(R (R Z5370 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5441 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1006,(R (R Z7473 u40 40) u104 104),Z1006,Z1006⟩,(R u106 (R u102 Z2385 102) 106),Z3420⟩,⟨⟨Z247,Z6210,Z247,Z247⟩,⟨(R u90 Z1334 90),(R (R Z7797 u40 40) u104 104),(R u90 Z1334 90),(R u90 Z1334 90)⟩,(R u113 Z2577 113),Z3763⟩,⟨⟨(R u79 Z551 79),(R (R Z6629 u40 40) u104 104),(R u79 Z551 79),(R u79 Z551 79)⟩,Z1617,(R u127 Z2852 127),(R Z4745 u76 76)⟩,⟨⟨(R u15 Z767 15),(R (R Z7075 u40 40) u104 104),(R u15 Z767 15),(R u15 Z767 15)⟩,(R Z2024 u104 104),Z3177,(R (R Z5084 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5857,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1072 u86 86),(R (R (R Z7550 u40 40) u88 88) u104 104),(R Z1072 u86 86),(R Z1072 u86 86)⟩,(R Z2478 u40 40),Z3506⟩,⟨⟨(R u79 Z340 79),Z6334,(R u79 Z340 79),(R u79 Z340 79)⟩,(R Z1392 u92 92),Z2665,Z3845⟩,⟨⟨(R u79 Z646 79),Z6748,(R u79 Z646 79),(R u79 Z646 79)⟩,(R (R Z1737 u38 38) u42 42),(R u49 Z2932 49),(R Z4836 u124 124)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z7181 u40 40) u104 104),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R u106 Z2167 106),Z3224,(R (R Z5202 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6030,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1187,(R Z7640 u92 92),Z1187,Z1187⟩,(R u113 Z2529 113),Z3614⟩,⟨⟨Z406,(R Z6402 u92 92),Z406,Z406⟩,Z1470,(R u113 Z2731 113),(R (R (R Z4058 u22 22) u76 76) u86 86)⟩,⟨⟨Z702,(R Z6826 u92 92),Z702,Z702⟩,(R u36 Z1828 36),(R (R Z2991 u26 26) u42 42),(R (R (R Z4937 u22 22) u76 76) u86 86)⟩,⟨⟨Z950,(R (R Z7265 u40 40) u104 104),Z950,Z950⟩,(R u44 Z2191 44),(R u127 Z3260 127),(R (R Z5341 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z6122 u92 92),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u90 Z1264 90),(R (R Z7714 u40 40) u104 104),(R u90 Z1264 90),(R u90 Z1264 90)⟩,(R u49 Z2545 49),Z3684⟩,⟨⟨Z459,(R (R Z6507 u40 40) u104 104),Z459,Z459⟩,(R u90 Z1532 90),(R u102 Z2791 102),(R (R Z4300 u22 22) u86 86)⟩,⟨⟨(R u79 Z745 79),(R Z6979 u92 92),(R u79 Z745 79),(R u79 Z745 79)⟩,(R u102 Z1958 102),(R u127 Z3062 127),(R (R Z4989 u76 76) u124 124)⟩,⟨⟨Z977,(R (R Z7355 u40 40) u104 104),Z977,Z977⟩,Z2295,(R u127 Z3300 127),(R (R Z5393 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5407 u22 22) u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z982,(R (R Z7382 u40 40) u104 104),Z982,Z982⟩,Z2347,Z3326⟩,⟨⟨(R u1 Z201 1),Z6162,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1280,(R (R Z7734 u40 40) u104 104),Z1280,Z1280⟩,(R u49 Z2550 49),Z3701⟩,⟨⟨(R u90 Z491 90),Z6530,(R u90 Z491 90),(R u90 Z491 90)⟩,(R u90 Z1545 90),(R u63 Z2811 63),(R (R (R Z4307 u22 22) u86 86) u124 124)⟩,⟨⟨(R u79 Z752 79),(R (R Z7002 u40 40) u104 104),(R u79 Z752 79),(R u79 Z752 79)⟩,(R u102 Z1969 102),(R u44 Z3091 44),(R (R Z5010 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5504 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1021 u88 88) u92 92),(R Z7513 u88 88),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,(R u106 (R u102 Z2392 102) 106),Z3460⟩,⟨⟨Z284,Z6255,Z284,Z284⟩,⟨(R (R u90 Z1340 90) u92 92),(R (R Z7819 u40 40) u104 104),(R (R u90 Z1340 90) u92 92),(R (R u90 Z1340 90) u92 92)⟩,(R u113 Z2621 113),Z3774⟩,⟨⟨Z579,(R (R Z6642 u40 40) u104 104),Z579,Z579⟩,(R (R Z1654 u88 88) u92 92),(R Z2880 u40 40),(R (R Z4784 u22 22) u86 86)⟩,⟨⟨(R u79 Z792 79),(R (R Z7121 u40 40) u104 104),(R u79 Z792 79),(R u79 Z792 79)⟩,(R Z2104 u42 42),Z3196,(R Z5136 u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5869 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1136,(R Z7567 u92 92),Z1136,Z1136⟩,(R u49 Z2510 49),Z3553⟩,⟨⟨Z353,(R (R Z6354 u88 88) u92 92),Z353,Z353⟩,Z1403,(R (R Z2694 u100 100) u124 124),Z3861⟩,⟨⟨(R u79 Z659 79),(R Z6765 u88 88),(R u79 Z659 79),(R u79 Z659 79)⟩,Z1783,(R u113 Z2953 113),(R (R (R Z4905 u22 22) u76 76) u86 86)⟩,⟨⟨(R Z888 u26 26),(R Z7212 u88 88),(R Z888 u26 26),(R Z888 u26 26)⟩,(R u106 Z2172 106),(R u63 Z3247 63),(R (R Z5207 u22 22) u86 86)⟩⟩,⟨⟨⟨Z139,Z6058,Z139,Z139⟩,⟨Z1192,(R Z7658 u92 92),Z1192,Z1192⟩,(R u113 Z2534 113),Z3632⟩,⟨⟨(R u1 Z426 1),(R Z6450 u92 92),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1494,Z2750,(R Z4100 u76 76)⟩,⟨⟨Z719,(R (R Z6856 u40 40) u104 104),Z719,Z719⟩,Z1871,(R u90 Z3009 90),(R (R (R Z4947 u22 22) u76 76) u86 86)⟩,⟨⟨Z965,(R (R Z7276 u40 40) u104 104),Z965,Z965⟩,Z2241,(R u63 Z3267 63),(R (R Z5359 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5412 u22 22) u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z986,(R (R Z7446 u40 40) u104 104),Z986,Z986⟩,Z2358,Z3357⟩,⟨⟨(R u65 Z225 65),(R Z6186 u92 92),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1321 90),(R (R Z7753 u40 40) u104 104),(R u90 Z1321 90),(R u90 Z1321 90)⟩,(R u113 Z2570 113),Z3745⟩,⟨⟨(R u106 (R u90 Z504 90) 106),Z6559,(R u106 (R u90 Z504 90) 106),(R u106 (R u90 Z504 90) 106)⟩,(R u63 (R u15 Z1572 15) 63),(R u127 Z2837 127),Z4680⟩,⟨⟨(R u15 Z759 15),(R (R Z7018 u40 40) u104 104),(R u15 Z759 15),(R u15 Z759 15)⟩,(R (R u102 Z1974 102) u104 104),(R u127 Z3151 127),(R (R Z5045 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5607,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1045 u22 22),(R Z7521 u88 88),(R Z1045 u22 22),(R Z1045 u22 22)⟩,(R u63 (R u15 Z2417 15) 63),Z3489⟩,⟨⟨Z300,(R Z6302 u92 92),Z300,Z300⟩,⟨Z1350,(R (R Z7829 u40 40) u104 104),Z1350,Z1350⟩,(R u113 Z2632 113),Z3814⟩,⟨⟨Z618,(R (R Z6650 u40 40) u104 104),Z618,Z618⟩,(R u49 (R u1 Z1675 1) 49),(R (R Z2909 u88 88) u104 104),(R (R Z4791 u22 22) u86 86)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z7154 u40 40) u104 104),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,(R u106 Z2110 106),Z3208,(R Z5188 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5978,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1168,(R (R Z7617 u40 40) u104 104),Z1168,Z1168⟩,(R u49 Z2518 49),Z3582⟩,⟨⟨Z367,(R (R (R Z6374 u40 40) u88 88) u104 104),Z367,Z367⟩,Z1413,(R (R Z2698 u100 100) u124 124),Z3875⟩,⟨⟨Z688,(R (R Z6786 u40 40) u104 104),Z688,Z688⟩,(R Z1814 u100 100),Z2961,(R Z4915 u76 76)⟩,⟨⟨(R Z913 u86 86),(R Z7235 u92 92),(R Z913 u86 86),(R Z913 u86 86)⟩,(R u106 Z2182 106),(R u127 Z3251 127),(R (R Z5314 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z6075 u40 40) u104 104),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1202,(R (R (R Z7670 u40 40) u92 92) u104 104),Z1202,Z1202⟩,(R u113 Z2538 113),Z3641⟩,⟨⟨(R u65 Z441 65),(R Z6470 u92 92),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1499,(R (R Z2776 u22 22) u38 38),Z4168⟩,⟨⟨Z723,(R (R Z6868 u40 40) u104 104),Z723,Z723⟩,(R Z1896 u38 38),(R u63 Z3024 63),(R (R (R Z4951 u22 22) u76 76) u86 86)⟩,⟨⟨Z970,(R (R Z7308 u88 88) u92 92),Z970,Z970⟩,(R u44 (R u36 Z2250 36) 44),(R u63 Z3272 63),(R (R Z5367 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5416 u22 22) u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z990,(R (R Z7470 u40 40) u104 104),Z990,Z990⟩,(R (R Z2374 u38 38) u42 42),Z3412⟩,⟨⟨(R u65 Z237 65),Z6202,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1331 90),(R (R Z7780 u40 40) u104 104),(R u90 Z1331 90),(R u90 Z1331 90)⟩,(R u113 Z2574 113),Z3758⟩,⟨⟨(R u15 Z529 15),(R (R Z6575 u40 40) u104 104),(R u15 Z529 15),(R u15 Z529 15)⟩,(R u127 (R u79 Z1598 79) 127),(R u127 Z2847 127),(R (R (R Z4735 u22 22) u76 76) u86 86)⟩,⟨⟨(R u15 Z763 15),Z7034,(R u15 Z763 15),(R u15 Z763 15)⟩,(R Z2001 u40 40),(R u127 Z3164 127),(R (R Z5073 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5741 u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1063,(R (R (R Z7546 u40 40) u88 88) u104 104),Z1063,Z1063⟩,(R u127 (R u79 Z2443 79) 127),Z3496⟩,⟨⟨(R u79 Z331 79),(R (R Z6322 u40 40) u104 104),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1388 u92 92),Z7852,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u113 Z2636 113),Z3830⟩,⟨⟨(R u15 Z622 15),Z6710,(R u15 Z622 15),(R u15 Z622 15)⟩,(R u113 (R u65 Z1701 65) 113),(R u49 Z2917 49),(R (R (R Z4797 u22 22) u86 86) u124 124)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z7170,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,(R u106 Z2119 106),Z3217,(R (R Z5196 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5994,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1179 u88 88),(R (R (R Z7636 u40 40) u92 92) u104 104),(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R u113 Z2526 113),Z3591⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z6390 u88 88),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,Z1447,(R u49 Z2707 49),Z3884⟩,⟨⟨Z694,(R Z6803 u88 88),Z694,Z694⟩,(R u36 Z1822 36),(R (R Z2988 u26 26) u42 42),(R Z4924 u76 76)⟩,⟨⟨Z941,Z7246,Z941,Z941⟩,(R (R u106 Z2186 106) u108 108),(R u127 Z3256 127),(R (R Z5324 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z6102,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1259 u26 26),(R Z7686 u92 92),(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R u49 Z2542 49),Z3666⟩,⟨⟨(R u65 Z450 65),(R Z6486 u92 92),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1510,Z2781,(R (R Z4254 u22 22) u86 86)⟩,⟨⟨(R u79 Z742 79),(R (R Z6925 u40 40) u104 104),(R u79 Z742 79),(R u79 Z742 79)⟩,(R u102 Z1955 102),(R u127 Z3056 127),(R Z4962 u76 76)⟩,⟨⟨Z974,(R Z7340 u92 92),Z974,Z974⟩,(R u44 (R u36 Z2260 36) 44),(R u127 Z3294 127),(R (R (R Z5371 u22 22) u86 86) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5453,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1012,Z7486,Z1012,Z1012⟩,(R u106 Z2386 106),Z3451⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z6218,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R (R u90 Z1335 90) u92 92),(R (R Z7799 u40 40) u104 104),(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,Z2594,Z3765⟩,⟨⟨(R u79 Z555 79),(R (R Z6630 u40 40) u104 104),(R u79 Z555 79),(R u79 Z555 79)⟩,Z1629,Z2855,(R Z4747 u76 76)⟩,⟨⟨(R u15 Z768 15),(R (R (R Z7088 u40 40) u88 88) u104 104),(R u15 Z768 15),(R u15 Z768 15)⟩,(R Z2025 u104 104),Z3182,(R (R Z5085 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5858 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1074 u86 86),(R (R (R Z7551 u40 40) u88 88) u104 104),(R Z1074 u86 86),(R Z1074 u86 86)⟩,(R (R Z2501 u104 104) u108 108),Z3517⟩,⟨⟨(R u79 Z341 79),Z6338,(R u79 Z341 79),(R u79 Z341 79)⟩,Z1399,(R u36 Z2667 36),Z3847⟩,⟨⟨(R u79 Z647 79),(R Z6750 u88 88),(R u79 Z647 79),(R u79 Z647 79)⟩,(R u106 (R u102 Z1755 102) 106),(R u113 Z2940 113),(R Z4857 u124 124)⟩,⟨⟨Z864,Z7185,Z864,Z864⟩,(R u106 Z2168 106),Z3225,(R (R Z5203 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6034,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1188,(R Z7641 u92 92),Z1188,Z1188⟩,(R u113 Z2530 113),Z3615⟩,⟨⟨(R u1 Z408 1),Z6406,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1471,(R u113 Z2732 113),(R (R (R Z4060 u22 22) u76 76) u86 86)⟩,⟨⟨Z705,(R Z6827 u92 92),Z705,Z705⟩,(R u44 (R u36 Z1832 36) 44),(R u106 Z2997 106),(R (R (R Z4939 u22 22) u76 76) u86 86)⟩,⟨⟨Z951,Z7270,Z951,Z951⟩,(R Z2236 u108 108),(R u127 Z3261 127),(R (R Z5348 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z6126,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u90 Z1265 90),(R (R Z7715 u40 40) u104 104),(R u90 Z1265 90),(R u90 Z1265 90)⟩,(R u49 Z2546 49),Z3686⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z6510,(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,(R u90 Z1533 90),(R u102 Z2793 102),(R (R Z4302 u22 22) u86 86)⟩,⟨⟨(R u79 Z747 79),(R (R Z6985 u40 40) u104 104),(R u79 Z747 79),(R u79 Z747 79)⟩,(R u102 Z1959 102),(R u127 Z3063 127),(R Z4991 u76 76)⟩,⟨⟨Z978,(R (R Z7377 u40 40) u104 104),Z978,Z978⟩,Z2300,Z3317,(R (R Z5394 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5408 u22 22) u86 86),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z983,(R (R (R Z7404 u40 40) u88 88) u104 104),Z983,Z983⟩,Z2348,Z3327⟩,⟨⟨(R u1 Z206 1),Z6174,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1287,(R (R Z7750 u40 40) u104 104),Z1287,Z1287⟩,(R u49 Z2551 49),Z3703⟩,⟨⟨(R u106 Z492 106),Z6538,(R u106 Z492 106),(R u106 Z492 106)⟩,(R Z1550 u86 86),(R u63 Z2814 63),Z4426⟩,⟨⟨(R u79 Z754 79),Z7007,(R u79 Z754 79),(R u79 Z754 79)⟩,(R u102 Z1970 102),(R u63 Z3127 63),(R Z5011 u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5587,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1022 u88 88) u92 92),(R (R (R Z7515 u40 40) u88 88) u104 104),(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,(R u106 Z2393 106),Z3465⟩,⟨⟨(R u102 Z286 102),(R (R Z6266 u40 40) u104 104),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1341,(R (R Z7821 u40 40) u104 104),Z1341,Z1341⟩,(R u113 Z2622 113),Z3794⟩,⟨⟨(R u44 Z580 44),(R (R Z6643 u40 40) u104 104),(R u44 Z580 44),(R u44 Z580 44)⟩,(R Z1656 u88 88),Z2886,(R (R Z4786 u22 22) u86 86)⟩,⟨⟨(R u79 Z793 79),(R (R Z7138 u40 40) u104 104),(R u79 Z793 79),(R u79 Z793 79)⟩,(R Z2105 u42 42),Z3197,(R Z5146 u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5871 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1141,(R Z7575 u92 92),Z1141,Z1141⟩,(R u49 Z2511 49),Z3560⟩,⟨⟨Z354,(R Z6358 u88 88),Z354,Z354⟩,Z1404,(R Z2695 u124 124),Z3866⟩,⟨⟨(R u79 Z660 79),(R Z6767 u92 92),(R u79 Z660 79),(R u79 Z660 79)⟩,Z1791,(R u113 Z2955 113),(R Z4908 u76 76)⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R Z7220 u40 40) u104 104),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,(R u106 Z2179 106),(R u127 Z3248 127),Z5236⟩⟩,⟨⟨⟨Z141,Z6062,Z141,Z141⟩,⟨Z1199,(R (R (R Z7660 u40 40) u92 92) u104 104),Z1199,Z1199⟩,(R u113 Z2535 113),Z3635⟩,⟨⟨(R u65 Z434 65),(R Z6454 u92 92),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1495,Z2753,(R Z4108 u76 76)⟩,⟨⟨Z720,(R (R Z6865 u40 40) u104 104),Z720,Z720⟩,(R Z1892 u38 38),(R u106 (R u90 Z3010 90) 106),(R (R (R Z4948 u22 22) u76 76) u86 86)⟩,⟨⟨Z966,(R (R Z7277 u40 40) u104 104),Z966,Z966⟩,(R u44 (R u36 Z2247 36) 44),(R u63 Z3268 63),(R (R Z5360 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z5413 u22 22) u86 86) u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z987,Z7451,Z987,Z987⟩,Z2364,Z3375⟩,⟨⟨(R u65 Z226 65),Z6190,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1322 90),Z7766,(R u90 Z1322 90),(R u90 Z1322 90)⟩,(R u113 Z2571 113),Z3746⟩,⟨⟨Z512,Z6562,Z512,Z512⟩,(R u63 (R u15 Z1573 15) 63),(R u127 Z2840 127),(R Z4688 u124 124)⟩,⟨⟨(R u15 Z760 15),(R (R Z7019 u40 40) u104 104),(R u15 Z760 15),(R u15 Z760 15)⟩,(R (R u102 Z1976 102) u104 104),(R u127 Z3154 127),(R Z5051 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5661 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1046 u22 22),(R (R (R Z7524 u40 40) u88 88) u104 104),(R Z1046 u22 22),(R Z1046 u22 22)⟩,(R u63 (R u15 Z2420 15) 63),Z3491⟩,⟨⟨(R u15 Z309 15),Z6306,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1364,(R (R Z7830 u40 40) u104 104),Z1364,Z1364⟩,(R u113 Z2633 113),Z3817⟩,⟨⟨(R u15 Z619 15),(R (R Z6651 u40 40) u104 104),(R u15 Z619 15),(R u15 Z619 15)⟩,(R u49 (R u1 Z1678 1) 49),(R (R Z2910 u88 88) u104 104),(R (R Z4794 u22 22) u86 86)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z7155 u40 40) u104 104),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R u106 Z2112 106),Z3211,(R Z5192 u124 124)⟩⟩,⟨⟨⟨Z88,(R Z5982 u92 92),Z88,Z88⟩,⟨Z1174,Z7630,Z1174,Z1174⟩,(R u49 Z2519 49),Z3585⟩,⟨⟨Z380,(R (R (R Z6375 u40 40) u88 88) u104 104),Z380,Z380⟩,Z1414,(R (R Z2699 u100 100) u124 124),Z3879⟩,⟨⟨Z689,(R (R Z6794 u88 88) u92 92),Z689,Z689⟩,(R Z1815 u100 100),Z2965,(R (R Z4919 u76 76) u124 124)⟩,⟨⟨Z917,(R Z7236 u92 92),Z917,Z917⟩,(R (R u106 Z2183 106) u108 108),(R u127 Z3252 127),(R (R Z5315 u22 22) u86 86)⟩⟩,⟨⟨⟨Z162,Z6078,Z162,Z162⟩,⟨(R Z1203 u22 22),(R (R (R Z7671 u40 40) u92 92) u104 104),(R Z1203 u22 22),(R Z1203 u22 22)⟩,(R u113 Z2539 113),Z3644⟩,⟨⟨(R u65 Z446 65),(R Z6478 u92 92),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1500,(R (R Z2777 u22 22) u38 38),(R (R Z4189 u22 22) u86 86)⟩,⟨⟨(R u15 Z731 15),(R (R Z6894 u40 40) u104 104),(R u15 Z731 15),(R u15 Z731 15)⟩,Z1897,(R u63 Z3025 63),(R Z4953 u76 76)⟩,⟨⟨Z971,(R (R (R Z7313 u40 40) u88 88) u104 104),Z971,Z971⟩,(R u44 (R u36 Z2251 36) 44),(R u63 Z3273 63),(R (R Z5368 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5417 u22 22) u86 86) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z999,(R (R Z7471 u40 40) u104 104),Z999,Z999⟩,(R u106 Z2375 106),Z3417⟩,⟨⟨(R u65 Z239 65),(R (R Z6206 u40 40) u104 104),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1332 90),(R (R Z7781 u40 40) u104 104),(R u90 Z1332 90),(R u90 Z1332 90)⟩,(R u113 Z2575 113),Z3759⟩,⟨⟨(R u15 Z531 15),(R (R Z6602 u40 40) u104 104),(R u15 Z531 15),(R u15 Z531 15)⟩,(R u127 (R u79 Z1599 79) 127),(R u127 Z2849 127),(R Z4738 u76 76)⟩,⟨⟨(R u15 Z764 15),(R (R Z7046 u40 40) u104 104),(R u15 Z764 15),(R u15 Z764 15)⟩,(R Z2002 u40 40),(R u127 Z3166 127),(R (R Z5077 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5748 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1070 u86 86),(R (R (R Z7548 u40 40) u88 88) u104 104),(R Z1070 u86 86),(R Z1070 u86 86)⟩,(R u127 (R u79 Z2446 79) 127),Z3498⟩,⟨⟨(R u79 Z334 79),(R (R Z6323 u40 40) u104 104),(R u79 Z334 79),(R u79 Z334 79)⟩,(R Z1389 u92 92),Z2647,Z3831⟩,⟨⟨(R u15 Z634 15),Z6721,(R u15 Z634 15),(R u15 Z634 15)⟩,(R u113 (R u65 Z1704 65) 113),(R u49 Z2920 49),(R (R Z4798 u22 22) u86 86)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z7176 u92 92),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,Z2122,Z3218,(R (R Z5197 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z6002 u40 40) u104 104),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1180 u88 88),(R Z7637 u92 92),(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R u113 Z2527 113),Z3595⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z6394 u88 88),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,Z1452,(R u49 Z2719 49),Z3885⟩,⟨⟨Z695,(R Z6819 u92 92),Z695,Z695⟩,(R u44 (R u36 Z1826 36) 44),(R (R Z2989 u26 26) u42 42),(R Z4926 u76 76)⟩,⟨⟨Z948,Z7247,Z948,Z948⟩,(R u106 Z2187 106),(R u127 Z3257 127),(R (R (R Z5325 u22 22) u86 86) u124 124)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z6110,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1260 u26 26),(R Z7687 u92 92),(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R u49 Z2543 49),Z3668⟩,⟨⟨(R u65 Z452 65),(R Z6490 u92 92),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1516,(R u102 Z2782 102),(R (R Z4272 u22 22) u86 86)⟩,⟨⟨(R u79 Z743 79),(R (R (R Z6952 u40 40) u88 88) u104 104),(R u79 Z743 79),(R u79 Z743 79)⟩,(R u102 Z1956 102),(R u127 Z3057 127),(R (R Z4964 u76 76) u124 124)⟩,⟨⟨Z975,(R Z7341 u92 92),Z975,Z975⟩,(R u44 Z2261 44),(R u127 Z3298 127),(R (R Z5372 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5462 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1017 u88 88) u92 92),(R (R (R Z7494 u40 40) u88 88) u104 104),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,(R u102 Z2388 102),Z3452⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z6222,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R (R u90 Z1336 90) u92 92),(R (R Z7800 u40 40) u104 104),(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,(R u49 Z2597 49),Z3769⟩,⟨⟨(R u79 Z556 79),(R (R Z6631 u40 40) u104 104),(R u79 Z556 79),(R u79 Z556 79)⟩,Z1630,Z2859,(R (R Z4749 u76 76) u124 124)⟩,⟨⟨(R u79 Z786 79),(R (R Z7100 u40 40) u104 104),(R u79 Z786 79),(R u79 Z786 79)⟩,(R Z2027 u104 104),Z3189,(R (R (R Z5086 u22 22) u86 86) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5860 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1075,(R Z7562 u88 88),Z1075,Z1075⟩,(R (R Z2502 u104 104) u108 108),Z3536⟩,⟨⟨(R u79 Z343 79),Z6342,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1400,Z2669,Z3848⟩,⟨⟨(R u79 Z656 79),(R Z6752 u92 92),(R u79 Z656 79),(R u79 Z656 79)⟩,Z1765,(R u113 Z2943 113),Z4890⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R (R Z7195 u40 40) u104 104),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,(R u106 Z2169 106),Z3226,(R (R Z5204 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6042,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1189,(R (R (R Z7645 u40 40) u92 92) u104 104),Z1189,Z1189⟩,(R u113 Z2531 113),Z3616⟩,⟨⟨(R u1 Z411 1),Z6410,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1478,(R u113 Z2733 113),(R Z4070 u76 76)⟩,⟨⟨Z708,Z6839,Z708,Z708⟩,(R u44 (R u36 Z1833 36) 44),(R u90 Z2998 90),(R (R (R Z4940 u22 22) u76 76) u86 86)⟩,⟨⟨Z952,(R (R Z7272 u40 40) u104 104),Z952,Z952⟩,(R Z2237 u108 108),(R u127 Z3263 127),(R (R Z5349 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z6130,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u90 Z1267 90),(R (R Z7717 u40 40) u104 104),(R u90 Z1267 90),(R u90 Z1267 90)⟩,(R u49 Z2547 49),Z3688⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z6518,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,Z1536,(R u102 Z2796 102),(R (R Z4303 u22 22) u86 86)⟩,⟨⟨(R u79 Z748 79),(R (R Z6994 u40 40) u104 104),(R u79 Z748 79),(R u79 Z748 79)⟩,(R u102 Z1960 102),(R u44 Z3085 44),(R Z5001 u76 76)⟩,⟨⟨Z979,(R (R Z7379 u40 40) u104 104),Z979,Z979⟩,Z2343,Z3320,(R (R Z5404 u22 22) u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16557 ok16557)
