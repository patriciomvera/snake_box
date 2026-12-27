import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s21319 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116992774085738550) (lf 57349) (lf 57349)) (node (lf 88859811120682653817520134) (lf 837765192095268910) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1062970471896088716) (lf 1004403883919212594) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16712098005) (lf 7674737338654227218470) (lf 16712098005) (lf 16712098005))) (node (node (lf 5033517067) (lf 954848888546885656) (lf 5033517067) (lf 5033517067)) (node (lf 63225878470707) (lf 1116998268757999680) (lf 63225878470707) (lf 63225878470707)) (node (lf 5704818709) (lf 1004423676739420234) (lf 5704818709) (lf 5704818709)) (node (lf 2105567) (lf 8117513249515194957880) (lf 2105567) (lf 2105567))) (node (node (lf 14161207443) (lf 117654187327512) (lf 14161207443) (lf 14161207443)) (node (lf 136351858475176) (lf 1062924286098661384) (lf 136351858475176) (lf 136351858475176)) (node (lf 12839492374438441861204) (lf 666609713080860684) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3162407)) (node (node (lf 103914386137229) (lf 9150449844055423057960) (lf 103914386137229) (lf 103914386137229)) (node (lf 1630403) (lf 105015708942372) (lf 1630403) (lf 1630403)) (node (lf 7315742763) (lf 7305739396888977145876) (lf 7315742763) (lf 7315742763)) (lf 3514795))) (node (node (node (lf 1335443) (lf 119859854442586) (lf 1335443) (lf 1335443)) (node (lf 31339370061861) (lf 864791188308672564) (lf 31339370061861) (lf 31339370061861)) (node (lf 8781650092016033906830) (lf 1004411580903374904) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2039929) (lf 990893079265738800) (lf 2039929) (lf 2039929))) (node (node (lf 10537246859) (lf 1116985074618007576) (lf 10537246859) (lf 10537246859)) (node (lf 33538661834773) (lf 981901273442500692) (lf 33538661834773) (lf 33538661834773)) (node (lf 999917328870719638) (lf 6936606350433440595976) (lf 999917328870719638) (lf 999917328870719638)) (lf 8658034801)) (node (node (lf 117108525670533) (lf 117658213859356) (lf 117108525670533) (lf 117108525670533)) (node (lf 9224227824150619963546) (lf 891789698409218060) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827035) (lf 846753699786522636) (lf 1827035) (lf 1827035)) (lf 3359031)) (node (node (lf 1319067) (lf 116559910174766) (lf 1319067) (lf 1319067)) (node (lf 581701) (lf 120959097602084) (lf 581701) (lf 581701)) (node (lf 1639378441399517284) (lf 8117459186528457113620) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3539321))) (node (node (node (lf 13221601413) (lf 100065222246416) (lf 13221601413) (lf 13221601413)) (node (lf 1053944579064422562) (lf 1135012667535654964) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 131955422773392) (lf 990895278490615868) (lf 131955422773392) (lf 131955422773392)) (node (lf 16846315739) (lf 1062963868517138480) (lf 16846315739) (lf 16846315739))) (node (node (lf 11745222791) (lf 963865983540641816) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361651925142) (lf 860264503768612872) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510256153) (lf 6936741458422261956616) (lf 6510256153) (lf 6510256153)) (lf 3350935)) (node (node (lf 1677893641) (lf 864776896805077020) (lf 1677893641) (lf 1677893641)) (node (lf 139101174472891) (lf 860280997248581652) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892547) (lf 81367081975828) (lf 1892547) (lf 1892547)) (lf 3342661)) (node (node (lf 2214830105) (lf 12214599734) (lf 2214830105) (lf 2214830105)) (node (lf 15772278987) (lf 1004423674323501094) (lf 15772278987) (lf 15772278987)) (node (lf 16040943791) (lf 107756703318052) (lf 16040943791) (lf 16040943791)) (lf 1335320))) (node (node (node (lf 1677860873) (lf 8855301925681393827856) (lf 1677860873) (lf 1677860873)) (node (lf 1071961176664227982) (lf 927841585239539766) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 133605361377491) (lf 1062957277017636932) (lf 133605361377491) (lf 133605361377491)) (node (lf 17249050813) (lf 7674728341350577111096) (lf 17249050813) (lf 17249050813))) (node (node (lf 7674566190327676371080) (lf 963870381587218456) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 66524816023605) (lf 1004403881100640264) (lf 66524816023605) (lf 66524816023605)) (node (lf 138003407790235) (lf 7305739390291907379208) (lf 138003407790235) (lf 138003407790235)) (lf 3293461)) (node (node (lf 1286173) (lf 136350717116456) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 1004411578487455764) (lf 1581121) (lf 1581121)) (node (lf 1892519) (lf 765693303735009300) (lf 1892519) (lf 1892519)) (lf 3227987)) (node (node (lf 352291) (lf 119860995244116) (lf 352291) (lf 352291)) (node (lf 14832722061) (lf 105015977410608) (lf 14832722061) (lf 14832722061)) (node (lf 17248952529) (lf 936857579513495588) (lf 17248952529) (lf 17248952529)) (lf 837761900606865448)))) (node (node (node (node (lf 155655) (lf 1116994973108994106) (lf 155655) (lf 155655)) (node (lf 6715398561535624495238) (lf 8855256906177794457646) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 100949364644900102929465358) (lf 882803389875388466) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16644980948) (lf 7231952432688632627242) (lf 16644980948) (lf 16644980948))) (node (node (lf 11476787339) (lf 1080949679992307736) (lf 11476787339) (lf 11476787339)) (node (lf 102816619585683) (lf 954876377143345230) (lf 102816619585683) (lf 102816619585683)) (node (lf 14295916741) (lf 1004418179583852624) (lf 14295916741) (lf 14295916741)) (node (lf 2056415) (lf 8117504244514963456060) (lf 2056415) (lf 2056415))) (node (node (lf 7748434236364146507923) (lf 119853210615832) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 32439015923739) (lf 76972189581324) (lf 32439015923739) (lf 32439015923739)) (node (lf 16980353243) (lf 7231790286609372577804) (lf 16980353243) (lf 16980353243)) (lf 3326247)) (node (node (lf 6936696433977169445004) (lf 7896161319033439420456) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11953940565910645915652) (lf 107764957872164) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906726091) (lf 8707691946493453205524) (lf 15906726091) (lf 15906726091)) (lf 3260781))) (node (node (node (lf 1409359877) (lf 9663873040) (lf 1409359877) (lf 1409359877)) (node (lf 12416524455) (lf 100062001020980) (lf 12416524455) (lf 12416524455)) (node (lf 5436465169) (lf 945860937456959544) (lf 5436465169) (lf 5436465169)) (node (lf 16712130745) (lf 936852081955274800) (lf 16712130745) (lf 16712130745))) (node (node (lf 10537246853) (lf 12885426200) (lf 10537246853) (lf 10537246853)) (node (lf 31339638464533) (lf 1135023662652194900) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510272597) (lf 6789068426640514777096) (lf 6510272597) (lf 6510272597)) (lf 17249050873)) (node (node (lf 116558232961156) (lf 138548935098396) (lf 116558232961156) (lf 116558232961156)) (node (lf 35738222026781) (lf 936825694683004940) (lf 35738222026781) (lf 35738222026781)) (node (lf 6510321697) (lf 7231925394598193938444) (lf 6510321697) (lf 6510321697)) (lf 3359035)) (node (node (lf 1826977) (lf 138550143057966) (lf 1826977) (lf 1826977)) (node (lf 581641) (lf 105014500917286) (lf 581641) (lf 581641)) (node (lf 16980484331) (lf 8117477200926966628372) (lf 16980484331) (lf 16980484331)) (lf 3416479))) (node (node (node (lf 4764803079) (lf 116557896908816) (lf 4764803079) (lf 4764803079)) (node (lf 1433647) (lf 116554675683380) (lf 1433647) (lf 1433647)) (node (lf 63227757748243) (lf 1004411581708681284) (lf 63227757748243) (lf 63227757748243)) (node (lf 16846119099) (lf 7231952437086679138354) (lf 16846119099) (lf 16846119099))) (node (node (lf 26939175854093) (lf 1135002771930857496) (lf 26939175854093) (lf 26939175854093)) (node (lf 35737953558581) (lf 1004384089891045384) (lf 35737953558581) (lf 35737953558581)) (node (lf 991329) (lf 891787497708060680) (lf 991329) (lf 991329)) (lf 3178765)) (node (node (lf 3825410057) (lf 963856088607408156) (lf 3825410057) (lf 3825410057)) (node (lf 138551351550138) (lf 1004400583371014164) (lf 138551351550138) (lf 138551351550138)) (node (lf 1925283) (lf 891794094777729044) (lf 1925283) (lf 1925283)) (lf 3260743)) (node (node (lf 2214797329) (lf 116560715481146) (lf 2214797329) (lf 2214797329)) (node (lf 15772246155) (lf 860290894329774122) (lf 15772246155) (lf 15772246155)) (node (lf 8855513644349823500462) (lf 936846584397053988) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 100066497314840))) (node (node (node (lf 92918464454791) (lf 8855364976076177129488) (lf 92918464454791) (lf 92918464454791)) (node (lf 62125695688745) (lf 9298023806540972556346) (lf 62125695688745) (lf 62125695688745)) (node (lf 8929188018558074372242) (lf 936857580520210502) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980484285) (lf 7453376419664914595896) (lf 16980484285) (lf 16980484285))) (node (node (lf 936836693155217544) (lf 963875879145439256) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 35737953443865) (lf 1004410478170505224) (lf 35737953443865) (lf 35737953443865)) (node (lf 9224371956933029609626) (lf 8117396129536604045320) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3490077)) (node (node (lf 51129237020685) (lf 9297942731852075089960) (lf 51129237020685) (lf 51129237020685)) (node (lf 96718788228421268288241696) (lf 1004418175557320724) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577781927) (lf 828743699055116308) (lf 16577781927) (lf 16577781927)) (lf 3211609)) (node (node (lf 1466531) (lf 138552693194836) (lf 1466531) (lf 1466531)) (node (lf 14027366541) (lf 108864469516336) (lf 14027366541) (lf 14027366541)) (node (lf 8255332403) (lf 1062963868517138468) (lf 8255332403) (lf 8255332403)) (lf 13825761358)))) (node (node (node (node (lf 1138821) (lf 113260637192270) (lf 1138821) (lf 1138821)) (node (lf 8486322024707295297670) (lf 927837187193028654) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912858267791) (lf 1004423675128807474) (lf 114912858267791) (lf 114912858267791)) (node (lf 16712130803) (lf 828760191729549360) (lf 16712130803) (lf 16712130803))) (node (node (lf 1155085) (lf 92362466721816) (lf 1155085) (lf 1155085)) (node (lf 1089973376620322978) (lf 981897974907617358) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 121510330671253) (lf 990907373118521426) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023615) (lf 8117504248913009967172) (lf 2023615) (lf 2023615))) (node (node (lf 46732801155093) (lf 138546787385368) (lf 46732801155093) (lf 46732801155093)) (node (lf 94905178124558541550600218) (lf 105012756086796) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14832803997) (lf 7748299120674179547148) (lf 14832803997) (lf 14832803997)) (lf 3260715)) (node (node (lf 8117414155484147122316) (lf 963862685677174824) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 98531217821735768159698950) (lf 108858027065380) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16846250187) (lf 7674692292762348781588) (lf 16846250187) (lf 16846250187)) (lf 3375473))) (node (node (node (lf 4630618117) (lf 1116971880478343184) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 954865381221548084) (lf 1400875) (lf 1400875)) (node (lf 7584096337) (lf 882808887433527356) (lf 7584096337) (lf 7584096337)) (node (lf 17249018041) (lf 1062957271447273520) (lf 17249018041) (lf 17249018041))) (node (node (lf 5301739535) (lf 786456) (lf 5301739535) (lf 5301739535)) (node (lf 31339772698647) (lf 1135024762163822678) (lf 31339772698647) (lf 31339772698647)) (node (lf 794711) (lf 828737101985251336) (lf 794711) (lf 794711)) (lf 17249018049)) (node (node (lf 5838659603) (lf 981870486713958428) (lf 5838659603) (lf 5838659603)) (node (lf 68723570860061) (lf 990868890211549196) (lf 68723570860061) (lf 68723570860061)) (node (lf 942181) (lf 7674674273965792755724) (lf 942181) (lf 942181)) (lf 3473729)) (node (node (lf 1826971) (lf 14227767348) (lf 1826971) (lf 1826971)) (node (lf 663561) (lf 1004403883113906214) (lf 663561) (lf 663561)) (node (lf 7584211023) (lf 8707800032884510294036) (lf 7584211023) (lf 7584211023)) (lf 3383707))) (node (node (node (lf 11208302727) (lf 138548129792016) (lf 11208302727) (lf 11208302727)) (node (lf 25841409253391) (lf 131948912312372) (lf 25841409253391) (lf 25841409253391)) (node (lf 102158438002440724053245970) (lf 936856481008582724) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 14020102025499227422780) (lf 7305793456577180106802) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 82209907429036952849072140) (lf 117653515960344) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 35737953558569) (lf 860278797419986952) (lf 35737953558569) (lf 35737953558569)) (node (lf 12691900407449786155032) (lf 6789203534629336137736) (lf 12691900407449786155032) (lf 12691900407449786155032)) (lf 3293453)) (node (node (lf 10537361547) (lf 9298239962830412316700) (lf 10537361547) (lf 10537361547)) (node (lf 1564735) (lf 860290892853379092) (lf 1564735) (lf 1564735)) (node (lf 7315693637) (lf 990873288056274964) (lf 7315693637) (lf 7315693637)) (lf 3244363)) (node (node (lf 6509830161) (lf 116561118134336) (lf 6509830161) (lf 6509830161)) (node (lf 14027415749) (lf 990896932791222314) (lf 14027415749) (lf 14027415749)) (node (lf 13577312605488510795824) (lf 909828284765110308) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 117660831105048))) (node (node (node (lf 756683911430455428) (lf 963849491537641488) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 35737416572945) (lf 8855365002464456196160) (lf 35737416572945) (lf 35737416572945)) (node (lf 6241820755) (lf 990900782491205702) (lf 6241820755) (lf 6241820755)) (node (lf 1056863) (lf 8707755016679445807160) (lf 1056863) (lf 1056863))) (node (node (lf 5570256915) (lf 1116998268757737496) (lf 5570256915) (lf 5570256915)) (node (lf 94300641405253634983526424) (lf 909832137216704520) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 68725987057755) (lf 7453331357280361742344) (lf 68725987057755) (lf 68725987057755)) (lf 3490079)) (node (node (lf 85837127663781805736280084) (lf 7600878305864728363048) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1153027620231151800) (lf 1062930883168428052) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16711999657) (lf 909808493555744788) (lf 16711999657) (lf 16711999657)) (lf 3178845)) (node (node (lf 88255274414891845003001860) (lf 14630518874) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15906611397) (lf 114362027737136) (lf 15906611397) (lf 15906611397)) (node (lf 1990867) (lf 6936804525309719674918) (lf 1990867) (lf 1990867)) (lf 1597536)))) (node (node (node (node (lf 1204359) (lf 116559172075604) (lf 1204359) (lf 1204359)) (node (lf 22542605918217) (lf 963865984212058158) (lf 22542605918217) (lf 22542605918217)) (node (lf 8781650092566125297862) (lf 882806688410271800) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577880279) (lf 882806686598234160) (lf 16577880279) (lf 16577880279))) (node (node (lf 1206980094170578948) (lf 954855485616750616) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 33538930286643) (lf 8043744303011894837332) (lf 33538930286643) (lf 33538930286643)) (node (lf 5839151175) (lf 1062970465587028060) (lf 5839151175) (lf 5839151175)) (lf 8658067577)) (node (node (lf 83418980840614172431630340) (lf 7895963154052764991516) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 138001394393259) (lf 860290892316508172) (lf 138001394393259) (lf 138001394393259)) (node (lf 794719) (lf 828739301008506892) (lf 794719) (lf 794719)) (lf 3195187)) (node (node (lf 221207) (lf 11677368366) (lf 221207) (lf 221207)) (node (lf 1035941177349128326) (lf 114355585286180) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1941613) (lf 7674728321559367811092) (lf 1941613) (lf 1941613)) (lf 3539313))) (node (node (node (lf 9463472261) (lf 756683908678221840) (lf 9463472261) (lf 9463472261)) (node (lf 10994736874783047434250) (lf 963875879145439284) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16174948559) (lf 936853738470637628) (lf 16174948559) (lf 16174948559)) (node (lf 16980599027) (lf 936859778536783920) (lf 16980599027) (lf 16980599027))) (node (node (lf 11745239183) (lf 819750793317302296) (lf 11745239183) (lf 11745239183)) (node (lf 101717107859607) (lf 9298239996915272777818) (lf 101717107859607) (lf 101717107859607)) (node (lf 712729) (lf 747672308155727880) (lf 712729) (lf 712729)) (lf 3219847)) (node (node (lf 14429642887) (lf 7084387479601361141788) (lf 14429642887) (lf 14429642887)) (node (lf 68723570810909) (lf 81370236092436) (lf 68723570810909) (lf 68723570810909)) (node (lf 942187) (lf 7674692288364302270476) (lf 942187) (lf 942187)) (lf 3178821)) (node (node (lf 1564815) (lf 102266795671606) (lf 1564815) (lf 1564815)) (node (lf 12175328513094792527882) (lf 891817740720455718) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194343) (lf 882796790993436708) (lf 16175194343) (lf 16175194343)) (lf 927831143100301328))) (node (node (node (lf 11208417415) (lf 8855220860888101011472) (lf 11208417415) (lf 11208417415)) (node (lf 131403384971407) (lf 7822284278442500816950) (lf 131403384971407) (lf 131403384971407)) (node (lf 133605092925651) (lf 1004418178778546244) (lf 133605092925651) (lf 133605092925651)) (node (lf 139105067180253) (lf 7231970454783723536440) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 88520417976457) (lf 136347495333912) (lf 88520417976457) (lf 88520417976457)) (node (lf 66524279136297) (lf 860285394489851912) (lf 66524279136297) (lf 66524279136297)) (node (lf 104576584825608357357895706) (lf 8117369107938839773192) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3522833)) (node (node (lf 14698111123) (lf 113260972589096) (lf 14698111123) (lf 14698111123)) (node (lf 1581247) (lf 882786897200971796) (lf 1581247) (lf 1581247)) (node (lf 6912794663) (lf 6936723450620822208532) (lf 6912794663) (lf 6912794663)) (lf 3490127)) (node (node (lf 12953329821) (lf 138551351017536) (lf 12953329821) (lf 12953329821)) (node (lf 14832722117) (lf 105015306240048) (lf 14832722117) (lf 14832722117)) (node (lf 16175194349) (lf 1062950674377408548) (lf 16175194349) (lf 16175194349)) (lf 136352529055768))) (node (node (node (lf 1812045835) (lf 1134986279256850448) (lf 1812045835) (lf 1812045835)) (node (lf 1466419) (lf 8855392024062220468288) (lf 1466419) (lf 1466419)) (node (lf 51132995624981) (lf 936859779543466058) (lf 51132995624981) (lf 51132995624981)) (node (lf 115457138689183988937637950) (lf 8707773031077955321912) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10403094675) (lf 981901273039798296) (lf 10403094675) (lf 10403094675)) (node (lf 136902151184553) (lf 945860934235734024) (lf 136902151184553) (lf 136902151184553)) (node (lf 68725718605853) (lf 7305793433487435923464) (lf 68725718605853) (lf 68725718605853)) (lf 3227941)) (node (node (lf 103914386186381) (lf 7600923341861002149928) (lf 103914386186381) (lf 103914386186381)) (node (lf 581699) (lf 12818186276) (lf 581699) (lf 581699)) (node (lf 16644882600) (lf 7231925398996240449556) (lf 16644882600) (lf 16644882600)) (lf 3318163)) (node (node (lf 30239724199943) (lf 16912449632) (lf 30239724199943) (lf 30239724199943)) (node (lf 1062970472298791108) (lf 122610311200816) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 16846315731) (lf 7674674288259443916838) (lf 16846315731) (lf 16846315731)) (lf 10939531316))))) (node (node (node (node (node (lf 90117) (lf 927843788759089210) (lf 90117) (lf 90117)) (node (lf 100617059377319) (lf 954858784151732270) (lf 100617059377319) (lf 100617059377319)) (node (lf 1062970472298741900) (lf 860290894866645042) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 16980582613) (lf 828755793683021866) (lf 16980582613) (lf 16980582613))) (node (node (lf 9597722763) (lf 963856087935844376) (lf 9597722763) (lf 9597722763)) (node (lf 92484965266054652776169490) (lf 1135012667535917120) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 51132995510293) (lf 1062960569982378058) (lf 51132995510293) (lf 51132995510293)) (node (lf 2105535) (lf 8707809059874974351416) (lf 2105535) (lf 2105535))) (node (node (lf 12013756563) (lf 1080981565829988376) (lf 12013756563) (lf 12013756563)) (node (lf 136352328261800) (lf 860268902083624972) (lf 136352328261800) (lf 136352328261800)) (node (lf 12839366271999406669852) (lf 666609713886167052) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3211559)) (node (node (lf 121506572181645) (lf 9298023796645367906344) (lf 121506572181645) (lf 121506572181645)) (node (lf 1663171) (lf 122607894986788) (lf 1663171) (lf 1663171)) (node (lf 7181262891) (lf 7453313349478921994260) (lf 7181262891) (lf 7181262891)) (lf 3162467))) (node (node (node (lf 7158066364012550996100) (lf 131952334995552) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786647049) (lf 927841584031383604) (lf 26940786647049) (lf 26940786647049)) (node (lf 1712209) (lf 909828286174543928) (lf 1712209) (lf 1712209)) (node (lf 1693423836756623416) (lf 1062950674377408560) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 86321394720901) (lf 11677319192) (lf 86321394720901) (lf 86321394720901)) (node (lf 29140480991253) (lf 9150566961834990714964) (lf 29140480991253) (lf 29140480991253)) (node (lf 1108007568553951382) (lf 7231754255613330292744) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8657969249)) (node (node (lf 85771907383428) (lf 119857237147676) (lf 85771907383428) (lf 85771907383428)) (node (lf 9224227823600260169882) (lf 1004411577950584844) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827031) (lf 936825693676109836) (lf 1827031) (lf 1827031)) (lf 3424567)) (node (node (lf 1319063) (lf 11677728814) (lf 1319063) (lf 1319063)) (node (lf 4765294601) (lf 120952655151140) (lf 4765294601) (lf 4765294601)) (node (lf 1639378441600868452) (lf 8707754996888236507156) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3187075))) (node (node (node (lf 13221666949) (lf 102264245534736) (lf 13221666949) (lf 13221666949)) (node (lf 1053937981793255562) (lf 113256140750900) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1728595) (lf 1062954528037240892) (lf 1728595) (lf 1728595)) (node (lf 16846315707) (lf 1062964968028782640) (lf 16846315707) (lf 16846315707))) (node (node (lf 13892706439) (lf 95663954444312) (lf 13892706439) (lf 13892706439)) (node (lf 9076653869361651826838) (lf 630578720997998600) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 991317) (lf 828737101985349640) (lf 991317) (lf 991317)) (lf 3211529)) (node (node (lf 3825410069) (lf 9298023790048298139676) (lf 3825410069) (lf 3825410069)) (node (lf 139100906021021) (lf 105013292957716) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892515) (lf 828743699055018004) (lf 1892515) (lf 1892515)) (lf 3162439)) (node (node (lf 2214830097) (lf 131953610063926) (lf 2214830097) (lf 2214830097)) (node (lf 13893197963) (lf 105014769352746) (lf 13893197963) (lf 13893197963)) (node (lf 16040911055) (lf 108856349163556) (lf 16040911055) (lf 16040911055)) (lf 1597464))) (node (node (node (lf 2751602697) (lf 7896134284241535614992) (lf 2751602697) (lf 2751602697)) (node (lf 8781505959233624260750) (lf 963870382258569270) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 120410953375891) (lf 1062957271447494724) (lf 120410953375891) (lf 120410953375891)) (node (lf 141304224653533) (lf 7748515317645549535288) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 936828446616682632) (lf 100062001020952) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 31339638497305) (lf 1004406080123928584) (lf 31339638497305) (lf 31339638497305)) (node (lf 9224371956933029675210) (lf 7453313342881852227592) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3375389)) (node (node (lf 33537319477269) (lf 7084333443002902364200) (lf 33537319477269) (lf 33537319477269)) (node (lf 35738222010417) (lf 909808493555867668) (lf 35738222010417) (lf 35738222010417)) (node (lf 16040911047) (lf 6936741465019331723284) (lf 16040911047) (lf 16040911047)) (lf 3277139)) (node (node (lf 417827) (lf 14227865684) (lf 417827) (lf 417827)) (node (lf 15906463885) (lf 107764957872176) (lf 15906463885) (lf 15906463885)) (node (lf 1153054011731837136) (lf 936859778536783908) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 963862690173468712)))) (node (node (node (node (lf 155659) (lf 105564055797824) (lf 155659) (lf 155659)) (node (lf 8486322024707362447522) (lf 7822284274044454305838) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 100949364644900102929432590) (lf 1004410480989077554) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16913416404) (lf 7305739408983605051434) (lf 16913416404) (lf 16913416404))) (node (node (lf 11476885643) (lf 1134992876326060056) (lf 11476885643) (lf 11476885643)) (node (lf 133603213631667) (lf 9298113889528636407886) (lf 133603213631667) (lf 133603213631667)) (node (lf 117112149942421) (lf 990906273606893648) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056383) (lf 7674737355146901635140) (lf 2056383) (lf 2056383))) (node (node (lf 1220629) (lf 1135026961187029016) (lf 1220629) (lf 1220629)) (node (lf 67623924949035) (lf 122604942032908) (lf 67623924949035) (lf 67623924949035)) (node (lf 14832853149) (lf 7305577262904345001996) (lf 14832853149) (lf 14832853149)) (lf 3162411)) (node (node (lf 8117288054694580748428) (lf 8043735271623384268840) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 14295801989) (lf 107758515421220) (lf 14295801989) (lf 14295801989)) (node (lf 15906726059) (lf 7231970434992514236436) (lf 15906726059) (lf 15906726059)) (lf 3309933))) (node (node (node (lf 2483101701) (lf 819734300642705424) (lf 2483101701) (lf 2483101701)) (node (lf 11342766217) (lf 1080963973643681844) (lf 11342766217) (lf 11342766217)) (node (lf 62128917192783) (lf 1004418177973239864) (lf 62128917192783) (lf 62128917192783)) (node (lf 2105593) (lf 990895278289027120) (lf 2105593) (lf 2105593))) (node (node (lf 702640716170477700) (lf 13825064984) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 33538661720085) (lf 981902372954128470) (lf 33538661720085) (lf 33538661720085)) (node (lf 712789) (lf 6936642379230459625480) (lf 712789) (lf 712789)) (lf 17249050865)) (node (node (lf 954848892909928580) (lf 837755296490618908) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 68723839311931) (lf 945860934504169484) (lf 68723839311931) (lf 68723839311931)) (node (lf 106390194929471084095471648) (lf 7231952416195958210572) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3522875)) (node (node (lf 1269911) (lf 12214255668) (lf 1269911) (lf 1269911)) (node (lf 663621) (lf 122606686961702) (lf 663621) (lf 663621)) (node (lf 16980517101) (lf 8707773011286746021908) (lf 16980517101) (lf 16980517101)) (lf 3473789))) (node (node (node (lf 4765048839) (lf 9664462864) (lf 4765048839) (lf 4765048839)) (node (lf 26941189349415) (lf 1080980466318344244) (lf 26941189349415) (lf 26941189349415)) (node (lf 63228026183699) (lf 909834889686761540) (lf 63228026183699) (lf 63228026183699)) (node (lf 9298289549712696230074) (lf 7674674294856513683506) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 26939175837705) (lf 100059182432280) (lf 26939175837705) (lf 26939175837705)) (node (lf 31339772813353) (lf 105012487553032) (lf 31339772813353) (lf 31339772813353)) (node (lf 794649) (lf 936823494652854280) (lf 794649) (lf 794649)) (lf 3195149)) (node (node (lf 3959660571) (lf 8855419025868775440412) (lf 3959660571) (lf 3959660571)) (node (lf 1135012671898730652) (lf 860288693830090772) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990851) (lf 909808493555646484) (lf 1990851) (lf 1990851)) (lf 3342663)) (node (node (lf 4362346521) (lf 12483035194) (lf 4362346521) (lf 4362346521)) (node (lf 129207314800843) (lf 882810541734133802) (lf 129207314800843) (lf 129207314800843)) (node (lf 1974385) (lf 846777889042399268) (lf 1974385) (lf 1974385)) (lf 102265520603160))) (node (node (node (lf 92918464454789) (lf 8043735258429244735504) (lf 92918464454789) (lf 92918464454789)) (node (lf 35737416622097) (lf 954865382027067450) (lf 35737416622097) (lf 35737416622097)) (node (lf 8929206032956583854226) (lf 1004417079401119814) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16980353213) (lf 7674737348549831868472) (lf 16980353213) (lf 16980353213))) (node (node (lf 1204243) (lf 981890277923356696) (lf 1204243) (lf 1204243)) (node (lf 66524816023593) (lf 891817738707189768) (lf 66524816023593) (lf 66524816023593)) (node (lf 9224371956382669815962) (lf 8707691939896383438856) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3522845)) (node (node (lf 51131384569877) (lf 819747494782468136) (lf 51131384569877) (lf 51131384569877)) (node (lf 96718788228421268288176160) (lf 990896931314827284) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 15503777959) (lf 846758097833033748) (lf 15503777959) (lf 15503777959)) (lf 3277145)) (node (node (lf 10773132748219717271556) (lf 119861129461846) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 15906611409) (lf 122608834625584) (lf 15906611409) (lf 15906611409)) (node (lf 7718199347) (lf 828753594659766310) (lf 7718199347) (lf 7718199347)) (lf 14362632278)))) (node (node (node (node (lf 1204357) (lf 113262784675918) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 8855364992568851546158) (lf 1384489) (lf 1384489)) (node (lf 131405532717255) (lf 860290895269298232) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712130791) (lf 882803388063301680) (lf 16712130791) (lf 16712130791))) (node (node (lf 9887580933094851559428) (lf 819747494782369816) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1089971177395601554) (lf 9298140911126400680014) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 14832803989) (lf 1004423677276291154) (lf 14832803989) (lf 14832803989)) (node (lf 1958111) (lf 8707800059272789360708) (lf 1958111) (lf 1958111))) (node (node (lf 46732801187861) (lf 1117024657037197336) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916399648939) (lf 860285394758287372) (lf 103916399648939) (lf 103916399648939)) (node (lf 16980353181) (lf 8117234002149041668108) (lf 16980353181) (lf 16980353181)) (lf 3309867)) (node (node (lf 8117414157133615890572) (lf 9298122875837170237480) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 127008023109831) (lf 122608834625572) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250155) (lf 7748479269057321205780) (lf 16846250155) (lf 16846250155)) (lf 3457393))) (node (node (node (lf 2483200005) (lf 92368640737296) (lf 2483200005) (lf 2483200005)) (node (lf 32438747488267) (lf 102261024309300) (lf 32438747488267) (lf 32438747488267)) (node (lf 6510223377) (lf 1004411581171810364) (lf 6510223377) (lf 6510223377)) (node (lf 8389615707) (lf 936857579513495600) (lf 8389615707) (lf 8389615707))) (node (node (lf 5301985295) (lf 16107044888) (lf 5301985295) (lf 5301985295)) (node (lf 30239992635415) (lf 1080983764853325914) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120967255) (lf 846751500763168776) (lf 8120967255) (lf 8120967255)) (lf 17248952513)) (node (node (lf 12282159251) (lf 85768349843484) (lf 12282159251) (lf 12282159251)) (node (lf 35738221977629) (lf 1004423672578670604) (lf 35738221977629) (lf 35738221977629)) (node (lf 827459) (lf 7748461250260765179916) (lf 827459) (lf 827459)) (lf 3506497)) (node (node (lf 1237135) (lf 786484) (lf 1237135) (lf 1237135)) (node (lf 1663051) (lf 882810541465698342) (lf 1663051) (lf 1663051)) (node (lf 7584210991) (lf 8707809040083765051412) (lf 7584210991) (lf 7584210991)) (lf 3506559))) (node (node (node (lf 13355786375) (lf 6715398548333900709904) (lf 13355786375) (lf 13355786375)) (node (lf 61026049810471) (lf 136347495694388) (lf 61026049810471) (lf 61026049810471)) (node (lf 102158438020455122562727954) (lf 1004417079266902084) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980599021) (lf 7674728338052042227762) (lf 16980599021) (lf 16980599021))) (node (node (lf 82209907429036952849072136) (lf 119852807651352) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 35737953558553) (lf 1004393985495842824) (lf 35737953558553) (lf 35737953558553)) (node (lf 1794139) (lf 7231925392399170682888) (lf 1794139) (lf 1794139)) (lf 3326221)) (node (node (lf 12550643867) (lf 95668786282536) (lf 12550643867) (lf 12550643867)) (node (lf 532543) (lf 846758100181942292) (lf 532543) (lf 532543)) (node (lf 7315693605) (lf 1062930883167944724) (lf 7315693605) (lf 7315693605)) (lf 3260747)) (node (node (lf 6510092321) (lf 12885688384) (lf 6510092321) (lf 6510092321)) (node (lf 14832771275) (lf 990885382885965866) (lf 14832771275) (lf 14832771275)) (node (lf 111225898279995991998988336) (lf 936849882931986468) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 10939531288))) (node (node (node (lf 92368171745412) (lf 981863890047156240) (lf 92368171745412) (lf 92368171745412)) (node (lf 62126769446953) (lf 7896161332227578953792) (lf 62126769446953) (lf 62126769446953)) (node (lf 5704933445) (lf 990900776048754758) (lf 5704933445) (lf 5704933445)) (node (lf 1007711) (lf 7674755362948341383224) (lf 1007711) (lf 1007711))) (node (node (lf 5570453523) (lf 1135012667535654936) (lf 5570453523) (lf 5570453523)) (node (lf 106115288719529) (lf 909801897895477256) (lf 106115288719529) (lf 106115288719529)) (node (lf 53332555816989) (lf 7674692286165279014920) (lf 53332555816989) (lf 53332555816989)) (lf 3522847)) (node (node (lf 85837127663781805736280076) (lf 7822239234749645635624) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1153027620231151776) (lf 105014500835364) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16712081577) (lf 936830091722620948) (lf 16712081577) (lf 16712081577)) (lf 3195229)) (node (node (lf 10773348927598900822020) (lf 138553095848026) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14832672909) (lf 114355585286192) (lf 14832672909) (lf 14832672909)) (node (lf 1990835) (lf 7231952430489609371686) (lf 1990835) (lf 1990835)) (lf 16107462768)))) (node (node (node (node (lf 1335431) (lf 117658683703382) (lf 1335431) (lf 1335431)) (node (lf 31339370061863) (lf 1080959575597514798) (lf 31339370061863) (lf 31339370061863)) (node (lf 8191291231262545068174) (lf 1004410481391730744) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577880247) (lf 891813885987192880) (lf 16577880247) (lf 16577880247))) (node (node (lf 1206980094371930116) (lf 963862685005709336) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 31339638579237) (lf 963886874932985940) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804116164807) (lf 1062972122370768988) (lf 135804116164807) (lf 135804116164807)) (lf 8658067569)) (node (node (lf 83418980840616371454885892) (lf 95667980976156) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7010609527555859234970) (lf 882810539720867852) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778331) (lf 882782497342259212) (lf 778331) (lf 778331)) (lf 3227955)) (node (node (lf 778267) (lf 100067235512366) (lf 778267) (lf 778267)) (node (lf 1035945575395639430) (lf 122609505796132) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13429788193594314408036) (lf 7453376399873705295892) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3252619))) (node (node (node (lf 10000343173) (lf 8855193839290336739344) (lf 10000343173) (lf 10000343173)) (node (lf 10994736881380117200906) (lf 105559559241780) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14027448465) (lf 936852082962071612) (lf 14027448465) (lf 14027448465)) (node (lf 16980599019) (lf 1062960569982206000) (lf 16980599019) (lf 16980599019))) (node (node (lf 13892722831) (lf 864786790262095896) (lf 13892722831) (lf 13892722831)) (node (lf 100617327796375) (lf 1135039055815114848) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120885273) (lf 6789149491433807593480) (lf 8120885273) (lf 8120885273)) (lf 3285391)) (node (node (lf 14429905047) (lf 837755299040804892) (lf 14429905047) (lf 14429905047)) (node (lf 11658900736126696767540) (lf 122605478903828) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 106994141370981130044981282) (lf 7674728317161321299980) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227973)) (node (node (lf 1826959) (lf 105565330604086) (lf 1826959) (lf 1826959)) (node (lf 12175328519691862294538) (lf 936853736994242598) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194319) (lf 936839987327189028) (lf 16175194319) (lf 16175194319)) (lf 89619862126608))) (node (node (node (lf 13355901063) (lf 7084369458605781860368) (lf 13355901063) (lf 13355901063)) (node (lf 855780147877691534) (lf 864791190456238134) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 118211795902611) (lf 990899682979577924) (lf 118211795902611) (lf 118211795902611)) (node (lf 139105067180221) (lf 7674692312553558081592) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 114908697043081) (lf 138546787024920) (lf 114908697043081) (lf 114908697043081)) (node (lf 66524279136281) (lf 801715506838388744) (lf 66524279136281) (lf 66524279136281)) (node (lf 121510733439179) (lf 8707664918298619166728) (lf 121510733439179) (lf 121510733439179)) (lf 3424531)) (node (node (lf 12550627467) (lf 117659019165736) (lf 12550627467) (lf 12550627467)) (node (lf 1564859) (lf 1004410478975811604) (lf 1564859) (lf 1564859)) (node (lf 1958119) (lf 7453232284685629177876) (lf 1958119) (lf 1958119)) (lf 3539279)) (node (node (lf 12953329809) (lf 13825212494) (lf 12953329809) (lf 12953329809)) (node (lf 15906463941) (lf 122607492284464) (lf 15906463941) (lf 15906463941)) (node (lf 16175194321) (lf 936852081955274788) (lf 16175194321) (lf 16175194321)) (lf 927831143905607708))) (node (node (node (lf 2885787659) (lf 10469212184) (lf 2885787659) (lf 2885787659)) (node (lf 32439284441139) (lf 963875879816708160) (lf 32439284441139) (lf 32439284441139)) (node (lf 46734814781461) (lf 1004417079669555274) (lf 46734814781461) (lf 46734814781461)) (node (lf 2105595) (lf 7748569360841078079544) (lf 2105595) (lf 2105595))) (node (node (lf 12013707411) (lf 116554675683352) (lf 12013707411) (lf 12013707411)) (node (lf 105565532897448) (lf 945830694914506760) (lf 105565532897448) (lf 105565532897448)) (node (lf 68725987057749) (lf 7674728314962298044424) (lf 68725987057749) (lf 68725987057749)) (lf 3260709)) (node (node (lf 88521223348365) (lf 7822284270745919422504) (lf 88521223348365) (lf 88521223348365)) (node (lf 614467) (lf 14965669924) (lf 614467) (lf 614467)) (node (lf 16644964520) (lf 7674647256766074994708) (lf 16644964520) (lf 16644964520)) (lf 3408225)) (node (node (lf 56628540203047) (lf 136355548954736) (lf 56628540203047) (lf 56628540203047)) (node (lf 990906280788394124) (lf 129755190755376) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16846315699) (lf 8117396146029278461990) (lf 16846315699) (lf 16846315699)) (lf 864791194952532022))))) (node (node (node (node (node (lf 155653) (lf 102265520914490) (lf 155653) (lf 155653)) (node (lf 100616656707719) (lf 1135002771930906670) (lf 100616656707719) (lf 100616656707719)) (node (lf 1695823) (lf 1004406082942500914) (lf 1695823) (lf 1695823)) (node (lf 138555110080724) (lf 936842186350526506) (lf 138555110080724) (lf 138555110080724))) (node (node (lf 10403029131) (lf 981870486713761816) (lf 10403029131) (lf 10403029131)) (node (lf 92487031301390908245950482) (lf 9150666030031676768320) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14832804051) (lf 1062972121162809418) (lf 14832804051) (lf 14832804051)) (node (lf 2056439) (lf 8707854095871248138296) (lf 2056439) (lf 2056439))) (node (node (lf 14161240211) (lf 1117010363385823256) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 666609717040283660) (lf 1531963) (lf 1531963)) (node (lf 12839492374438441861148) (lf 6789068428839538032652) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3260711)) (node (node (lf 121508719730837) (lf 927833888658145320) (lf 121508719730837) (lf 121508719730837)) (node (lf 1728707) (lf 105015977410596) (lf 1728707) (lf 1728707)) (node (lf 16040960235) (lf 7674674278363839266836) (lf 16040960235) (lf 16040960235)) (lf 3178861))) (node (node (node (lf 1089541) (lf 136350381572192) (lf 1089541) (lf 1089541)) (node (lf 31338833158153) (lf 954863182198259764) (lf 31338833158153) (lf 31338833158153)) (node (lf 6510223439) (lf 936849883938816056) (lf 6510223439) (lf 6510223439)) (node (lf 2040055) (lf 882808885621522480) (lf 2040055) (lf 2040055))) (node (node (lf 9731940485) (lf 426008) (lf 9731940485) (lf 9731940485)) (node (lf 33538930286629) (lf 1080980466318442580) (lf 33538930286629) (lf 33538930286629)) (node (lf 1108007568553853078) (lf 666607514862911496) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 8657969217)) (node (node (lf 954848892909928580) (lf 10469769244) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1548349) (lf 909832137485139980) (lf 1548349) (lf 1548349)) (node (lf 1827023) (lf 990868890009862156) (lf 1827023) (lf 1827023)) (lf 3522871)) (node (node (lf 1319055) (lf 131953073193006) (lf 1319055) (lf 1319055)) (node (lf 663623) (lf 122610311200804) (lf 663623) (lf 663623)) (node (lf 139104396091627) (lf 7674755343157132083220) (lf 139104396091627) (lf 139104396091627)) (lf 3219847))) (node (node (node (lf 1105927) (lf 105562780467216) (lf 1105927) (lf 1105927)) (node (lf 1053944578863022218) (lf 1080977167783411764) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 50033618231379) (lf 891820491177246788) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846250203) (lf 1062970465587003440) (lf 16846250203) (lf 16846250203))) (node (node (lf 13892968591) (lf 1080959575597105176) (lf 13892968591) (lf 13892968591)) (node (lf 9076653868811560468630) (lf 860268901815189512) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 696345) (lf 846751500763267080) (lf 696345) (lf 696345)) (lf 3260681)) (node (node (lf 31338296188937) (lf 954848889352650780) (lf 31338296188937) (lf 31338296188937)) (node (lf 139101174472861) (lf 122605479002132) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990891) (lf 846758097832935444) (lf 1990891) (lf 1990891)) (lf 3211591)) (node (node (lf 4362346525) (lf 136351656640566) (lf 4362346525) (lf 4362346525)) (node (lf 15772377291) (lf 860285396771553322) (lf 15772377291) (lf 15772377291)) (node (lf 16040911023) (lf 114354578391076) (lf 16040911023) (lf 16040911023)) (lf 95668450738200))) (node (node (node (lf 2751668233) (lf 8043708236831480463376) (lf 2751668233) (lf 2751668233)) (node (lf 35737416622121) (lf 981884780768084022) (lf 35737416622121) (lf 35737416622121)) (node (lf 8929206034056162730178) (lf 909835982755938374) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 141304224653501) (lf 8117450199120411656248) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 936836693155233932) (lf 1080963973643681816) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 66524279119913) (lf 882810539452432392) (lf 66524279119913) (lf 66524279119913)) (node (lf 8191345281055680184474) (lf 7674674271766769500168) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3391773)) (node (node (lf 51129505521677) (lf 783718700582027304) (lf 51129505521677) (lf 51129505521677)) (node (lf 35737953509409) (lf 909808494965243924) (lf 35737953509409) (lf 35737953509409)) (node (lf 16040911015) (lf 7674611227969055965204) (lf 16040911015) (lf 16040911015)) (lf 3293523)) (node (node (lf 1368227) (lf 131955623329876) (lf 1368227) (lf 1368227)) (node (lf 14832771269) (lf 107758515421232) (lf 14832771269) (lf 14832771269)) (node (lf 1990771) (lf 945870276460675108) (lf 1990771) (lf 1990771)) (lf 92369916264488)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116998271643877440) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486285992611741450374) (lf 864786792409727022) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912858300615) (lf 1004411580500721714) (lf 114912858300615) (lf 114912858300615)) (node (lf 16913465556) (lf 7674674290458467172394) (lf 16913465556) (lf 16913465556))) (node (node (lf 13624500363) (lf 11274616856) (lf 13624500363) (lf 13624500363)) (node (lf 133602945163411) (lf 963883576398102606) (lf 133602945163411) (lf 133602945163411)) (node (lf 14295916693) (lf 1004423677142073424) (lf 14295916693) (lf 14295916693)) (node (lf 2023663) (lf 7674755369545411149892) (lf 2023663) (lf 2023663))) (node (node (lf 29139004497941) (lf 131948912312344) (lf 29139004497941) (lf 29139004497941)) (node (lf 67623924883483) (lf 860280996711710732) (lf 67623924883483) (lf 67623924883483)) (node (lf 139103053766813) (lf 7453151215494289850380) (lf 139103053766813) (lf 139103053766813)) (lf 3195179)) (node (node (lf 8117414157133615939732) (lf 954855486422417448) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 116561454579844) (lf 122608700391460) (lf 116561454579844) (lf 116561454579844)) (node (lf 16040943819) (lf 7305757411287486660628) (lf 16040943819) (lf 16040943819)) (lf 3342701))) (node (node (node (lf 1409392645) (lf 963849490866044944) (lf 1409392645) (lf 1409392645)) (node (lf 12416524425) (lf 1116992771199516724) (lf 12416524425) (lf 12416524425)) (node (lf 53331750412305) (lf 1062972119954849848) (lf 53331750412305) (lf 53331750412305)) (node (lf 17249018041) (lf 891820483057057840) (lf 17249018041) (lf 17249018041))) (node (node (lf 1171471) (lf 14227767320) (lf 1171471) (lf 1171471)) (node (lf 1499191) (lf 1080981565830070358) (lf 1499191) (lf 1499191)) (node (lf 8120885333) (lf 7231790284410349322248) (lf 8120885333) (lf 8120885333)) (lf 17249050817)) (node (node (lf 116558702747780) (lf 864776894657495068) (lf 116558702747780) (lf 116558702747780)) (node (lf 33539064504349) (lf 945832893937762316) (lf 33539064504349) (lf 33539064504349)) (node (lf 843877) (lf 7305739392490930634764) (lf 843877) (lf 843877)) (lf 3277117)) (node (node (lf 1269903) (lf 12482723892) (lf 1269903) (lf 1269903)) (node (lf 5436383241) (lf 860285396503117862) (lf 5436383241) (lf 5436383241)) (node (lf 138554573168874) (lf 7748569341049868779540) (lf 138554573168874) (lf 138554573168874)) (lf 3506557))) (node (node (node (lf 9597689991) (lf 131951059927056) (lf 9597689991) (lf 9597689991)) (node (lf 26941189316623) (lf 117654187327540) (lf 26941189316623) (lf 26941189316623)) (node (lf 102158438020456222141603906) (lf 909834883244310596) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2072701) (lf 7231970451485188653106) (lf 2072701) (lf 2072701))) (node (node (lf 26940249612301) (lf 105557411659800) (lf 26940249612301) (lf 26940249612301)) (node (lf 31339772813337) (lf 74773166325768) (lf 31339772813337) (lf 31339772813337)) (node (lf 8120967193) (lf 990866690986606600) (lf 8120967193) (lf 8120967193)) (lf 3244301)) (node (node (lf 6107144219) (lf 9298140883638609985564) (lf 6107144219) (lf 6107144219)) (node (lf 138551150198940) (lf 828743701672427540) (lf 138551150198940) (lf 138551150198940)) (node (lf 1990819) (lf 936830091722522644) (lf 1990819) (lf 1990819)) (lf 3162443)) (node (node (lf 6509830169) (lf 131953878499386) (lf 6509830169) (lf 6509830169)) (node (lf 129206509461643) (lf 882798991828877354) (lf 129206509461643) (lf 129206509461643)) (node (lf 62129722499121) (lf 882806686598234148) (lf 62129722499121) (lf 62129722499121)) (lf 105564055535640))) (node (node (node (lf 756683911430455428) (lf 954842292282884112) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 62126769446959) (lf 1135009369001033786) (lf 62126769446959) (lf 62126769446959)) (node (lf 8929206034056095482002) (lf 945864779774967878) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9445872513899808129212) (lf 7748524324844804292664) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 3422724115) (lf 105559559241752) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023577) (lf 891787499385962504) (lf 66524816023577) (lf 66524816023577)) (node (lf 1810525) (lf 7231970428395444469768) (lf 1810525) (lf 1810525)) (lf 3359007)) (node (node (lf 51131384569869) (lf 864783491727261736) (lf 51131384569869) (lf 51131384569869)) (node (lf 96718788228421268019740704) (lf 990873288258060308) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16712081639) (lf 882786895388868628) (lf 16712081639) (lf 16712081639)) (lf 3391835)) (node (node (lf 10773348927599102173218) (lf 14362083414) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 14832771213) (lf 111063492804656) (lf 14832771213) (lf 14832771213)) (node (lf 2023667) (lf 936839987327270950) (lf 2023667) (lf 2023667)) (lf 14631067738)))) (node (node (node (node (lf 1335429) (lf 1080977171206242382) (lf 1335429) (lf 1335429)) (node (lf 26940786663461) (lf 954858784957300782) (lf 26940786663461) (lf 26940786663461)) (node (lf 113813078204559) (lf 1004406083345154104) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712130775) (lf 936846584397054000) (lf 16712130775) (lf 16712130775))) (node (node (lf 1206973497100812292) (lf 864783491727163416) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1089973376418857106) (lf 1080977167783559246) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 14295802005) (lf 1062972121699680338) (lf 14295802005) (lf 14295802005)) (node (lf 1958079) (lf 8707854103567829532742) (lf 1958079) (lf 1958079))) (node (node (lf 83418980732527781374738436) (lf 1135039055815114776) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 138001394393267) (lf 860288693293219852) (lf 138001394393267) (lf 138001394393267)) (node (lf 1135028616763703452) (lf 8707529812508821061644) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3326251)) (node (node (lf 270351) (lf 1080956277062631464) (lf 270351) (lf 270351)) (node (lf 1035945575865442498) (lf 111057050353700) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15772246187) (lf 8117414150532183326740) (lf 15772246187) (lf 15772246187)) (lf 3482023))) (node (node (node (lf 4630683653) (lf 6420223621556246741008) (lf 4630683653) (lf 4630683653)) (node (lf 58827831894059) (lf 1135009369000722484) (lf 58827831894059) (lf 58827831894059)) (node (lf 7583965201) (lf 909832140706365500) (lf 7583965201) (lf 7583965201)) (node (lf 8389615675) (lf 990900775847247920) (lf 8389615675) (lf 8389615675))) (node (node (lf 9731956875) (lf 16643981336) (lf 9731956875) (lf 9731956875)) (node (lf 65424633258023) (lf 1117012562409160794) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510272537) (lf 936823494652755976) (lf 6510272537) (lf 6510272537)) (lf 3162371)) (node (node (lf 14429642899) (lf 1134992876326256668) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311925) (lf 1062926485121916940) (lf 68723839311925) (lf 68723839311925)) (node (lf 876647) (lf 8117396131735627300876) (lf 876647) (lf 876647)) (lf 3522881)) (node (node (lf 1564823) (lf 16107044916) (lf 1564823) (lf 1564823)) (node (lf 12175328519692063694914) (lf 882796792805621798) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7449731119) (lf 8707854076080038838292) (lf 7449731119) (lf 7449731119)) (lf 3539327))) (node (node (node (lf 11208351879) (lf 7084333429808762830864) (lf 11208351879) (lf 11208351879)) (node (lf 96218744414351) (lf 138546787385396) (lf 96218744414351) (lf 96218744414351)) (node (lf 102158438020456222074355730) (lf 945863686705791044) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16980599005) (lf 8707746006181656166450) (lf 16980599005) (lf 16980599005))) (node (node (lf 79724190736521) (lf 6442876952) (lf 79724190736521) (lf 79724190736521)) (node (lf 66524816023607) (lf 105012487651336) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398278219) (lf 7453286321284087955464) (lf 51133398278219) (lf 51133398278219)) (lf 3457297)) (node (node (lf 14698127515) (lf 100066832859176) (lf 14698127515) (lf 14698127515)) (node (lf 516155) (lf 1004406080929234964) (lf 516155) (lf 516155)) (node (lf 6778560549) (lf 747678905225494548) (lf 6778560549) (lf 6778560549)) (lf 3342667)) (node (node (lf 87046201075363972785569808) (lf 131954281152576) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 15906513099) (lf 1004423674591936554) (lf 15906513099) (lf 15906513099)) (node (lf 13577380161132323012656) (lf 945857082320945188) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 13087014936))) (node (node (node (lf 92368641532038) (lf 9298140877041540218896) (lf 92368641532038) (lf 92368641532038)) (node (lf 62125695639569) (lf 8043735284817523802176) (lf 62125695639569) (lf 62125695639569)) (node (lf 5704933397) (lf 1004423676470984774) (lf 5704933397) (lf 5704933397)) (node (lf 974943) (lf 7748542339243313807416) (lf 974943) (lf 974943))) (node (node (lf 82814444134824463330082835) (lf 113256140750872) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 136902151184567) (lf 936823495659749384) (lf 136902151184567) (lf 136902151184567)) (node (lf 68725718605909) (lf 8117414143935113560072) (lf 68725718605909) (lf 68725718605909)) (lf 3277089)) (node (node (lf 86322065875085) (lf 819747497601056808) (lf 86322065875085) (lf 86322065875085)) (node (lf 1153027620231119008) (lf 122606686879780) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16644964582) (lf 990873288056373268) (lf 16644964582) (lf 16644964582)) (lf 3244381)) (node (node (lf 1368103) (lf 16107044960) (lf 1368103) (lf 1368103)) (node (lf 15906414733) (lf 122609505796144) (lf 15906414733) (lf 15906414733)) (node (lf 16577880275) (lf 7305739406784581795878) (lf 16577880275) (lf 16577880275)) (lf 16644333688)))) (node (node (node (node (lf 1204363) (lf 117660831187030) (lf 1204363) (lf 1204363)) (node (lf 26940786663433) (lf 1116988373153349678) (lf 26940786663433) (lf 26940786663433)) (node (lf 8781650092566125297806) (lf 891817741928415288) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577781975) (lf 909828284765110320) (lf 16577781975) (lf 16577781975))) (node (node (lf 86321394720907) (lf 92365419511832) (lf 86321394720907) (lf 86321394720907)) (node (lf 31339638579221) (lf 8855401042256591503444) (lf 31339638579221) (lf 31339638579221)) (node (lf 118211661586583) (lf 6567671468958578475016) (lf 118211661586583) (lf 118211661586583)) (lf 8658067553)) (node (node (lf 83418980840616371656237060) (lf 10469408796) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9224227824150620029098) (lf 882782499154460684) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778327) (lf 6789149493632830849036) (lf 778327) (lf 778327)) (lf 3277107)) (node (node (lf 778255) (lf 102266258800686) (lf 778255) (lf 778255)) (node (lf 8486466157489704943750) (lf 115461539381284) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1639371844329750628) (lf 7674737328758622568468) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3375481))) (node (node (node (lf 13221568645) (lf 95667175669776) (lf 13221568645) (lf 13221568645)) (node (lf 129205167055019) (lf 1080969471201902644) (lf 129205167055019) (lf 129205167055019)) (node (lf 132505178595473) (lf 1004418178241675324) (lf 132505178595473) (lf 132505178595473)) (node (lf 16980599003) (lf 945870276460675120) (lf 16980599003) (lf 16980599003))) (node (node (lf 11745222795) (lf 927837185984806936) (lf 11745222795) (lf 11745222795)) (node (lf 7010591510958326464662) (lf 105013293342740) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 794709) (lf 8707610875103090622472) (lf 794709) (lf 794709)) (lf 3293443)) (node (node (lf 31337759301641) (lf 9297996768450533867548) (lf 31337759301641) (lf 31337759301641)) (node (lf 11658900734477227950108) (lf 860278798225293332) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1925351) (lf 8117504218126684389388) (lf 1925351) (lf 1925351)) (lf 3260741)) (node (node (lf 8191210140627507527822) (lf 113261912113206) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 99740291233317385788735498) (lf 936839988334166054) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194287) (lf 1062940778772611108) (lf 16175194287) (lf 16175194287)) (lf 1080953530431176720))) (node (node (node (lf 13356032135) (lf 8855256889685120040976) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176664260774) (lf 8855301946572114755638) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 133605361361107) (lf 990899676537126980) (lf 133605361361107) (lf 133605361361107)) (node (lf 17249050861) (lf 7305793459875714990136) (lf 17249050861) (lf 17249050861))) (node (node (lf 114909770817673) (lf 864791188308672536) (lf 114909770817673) (lf 114909770817673)) (node (lf 35737953542185) (lf 860288693024784392) (lf 35737953542185) (lf 35737953542185)) (node (lf 138003542139091) (lf 6936804508817045258248) (lf 138003542139091) (lf 138003542139091)) (lf 3178773)) (node (node (lf 14698111115) (lf 11275075624) (lf 14698111115) (lf 14698111115)) (node (lf 1564855) (lf 891817739512496148) (lf 1564855) (lf 1564855)) (node (lf 2023655) (lf 7674593213570546450452) (lf 2023655) (lf 2023655)) (lf 3162451)) (node (node (lf 303139) (lf 131955220676686) (lf 303139) (lf 303139)) (node (lf 13624713357) (lf 105015708942384) (lf 13624713357) (lf 13624713357)) (node (lf 17248952557) (lf 891820483057057828) (lf 17248952557) (lf 17248952557)) (lf 92369915904040))) (node (node (node (lf 5033271307) (lf 783712100156669976) (lf 5033271307) (lf 5033271307)) (node (lf 32439150206995) (lf 981890278326222912) (lf 32439150206995) (lf 32439150206995)) (node (lf 6241820741) (lf 945866978798223434) (lf 6241820741) (lf 6241820741)) (node (lf 2105591) (lf 8117504242315940200504) (lf 2105591) (lf 2105591))) (node (node (lf 14161191059) (lf 1080980466318344216) (lf 14161191059) (lf 14161191059)) (node (lf 1116998273120780456) (lf 1004423672310235144) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 68725987057693) (lf 7674737322161552801800) (lf 68725987057693) (lf 68725987057693)) (lf 3309861)) (node (node (lf 103914654638229) (lf 864783493874843688) (lf 103914654638229) (lf 103914654638229)) (node (lf 680003) (lf 105015306240036) (lf 680003) (lf 680003)) (node (lf 1925227) (lf 6936804515414115024916) (lf 1925227) (lf 1925227)) (lf 3473761)) (node (node (lf 88859811120685952419553314) (lf 138554572243056) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1062963874826322060) (lf 129749620613168) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16309182643) (lf 8707691956389057855526) (lf 16309182643) (lf 16309182643)) (lf 927841589735833654))))) (node (node (node (node (node (lf 90119) (lf 1080966176089964602) (lf 90119) (lf 90119)) (node (lf 127005875364007) (lf 7084369475098456277038) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535523139655) (lf 882810542271004722) (lf 44535523139655) (lf 44535523139655)) (node (lf 16913465586) (lf 7674647268860702900266) (lf 16913465586) (lf 16913465586))) (node (node (lf 11476770955) (lf 85768349646872) (lf 11476770955) (lf 11476770955)) (node (lf 92487031319405306755432466) (lf 8043735292514105196622) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 121510330785941) (lf 945870277333106768) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056431) (lf 7305793462074738245692) (lf 2056431) (lf 2056431))) (node (node (lf 14161436819) (lf 1135024762163740696) (lf 14161436819) (lf 14161436819)) (node (lf 33539064487979) (lf 105012755988492) (lf 33539064487979) (lf 33539064487979)) (node (lf 14832853205) (lf 6936642381429482881036) (lf 14832853205) (lf 14832853205)) (lf 3309863)) (node (node (lf 121508719730829) (lf 8855364989270316662824) (lf 121508719730829) (lf 121508719730829)) (node (lf 1613893) (lf 122608163455012) (lf 1613893) (lf 1613893)) (node (lf 16846266603) (lf 8117396136133673811988) (lf 16846266603) (lf 16846266603)) (lf 3244397))) (node (node (node (lf 872488965) (lf 136352529055840) (lf 872488965) (lf 872488965)) (node (lf 31339370061833) (lf 963870381587218484) (lf 31339370061833) (lf 31339370061833)) (node (lf 7583965263) (lf 1004417078461595704) (lf 7583965263) (lf 7583965263)) (node (lf 16712130745) (lf 891816085010481200) (lf 16712130745) (lf 16712130745))) (node (node (lf 10537279629) (lf 12214255640) (lf 10537279629) (lf 10537279629)) (node (lf 33538930286613) (lf 1117009263874277460) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798001593970114710) (lf 6567707497755597504520) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8657838145)) (node (node (lf 116558702747794) (lf 131951865233436) (lf 116558702747794) (lf 116558702747794)) (node (lf 35738222026805) (lf 909804096918732812) (lf 35738222026805) (lf 35738222026805)) (node (lf 6510321745) (lf 1062926485121531916) (lf 6510321745) (lf 6510321745)) (lf 3277113)) (node (node (lf 1564833) (lf 136351119769646) (lf 1564833) (lf 1564833)) (node (lf 5436399625) (lf 129755190755364) (lf 5436399625) (lf 5436399625)) (node (lf 16175177963) (lf 7748542319452104507412) (lf 16175177963) (lf 16175177963)) (lf 3375485))) (node (node (node (lf 2617319431) (lf 113259361976336) (lf 2617319431) (lf 2617319431)) (node (lf 8633913991695749628042) (lf 981901273039798324) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 50033618214931) (lf 891820484734795844) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846250171) (lf 6936804531906789441586) (lf 16846250171) (lf 16846250171))) (node (node (lf 1187857) (lf 1116988373152940056) (lf 1187857) (lf 1187857)) (node (lf 1515577) (lf 666607518017028104) (lf 1515577) (lf 1515577)) (node (lf 8120868889) (lf 882780298319101960) (lf 8120868889) (lf 8120868889)) (lf 3293449)) (node (node (lf 3825475609) (lf 9150539909450900865052) (lf 3825475609) (lf 3825475609)) (node (lf 105565801365660) (lf 860285395295158292) (lf 105565801365660) (lf 105565801365660)) (node (lf 1925315) (lf 882786895388770324) (lf 1925315) (lf 1925315)) (lf 3227975)) (node (node (lf 6509830173) (lf 105565599039546) (lf 6509830173) (lf 6509830173)) (node (lf 14698504331) (lf 860288695306485802) (lf 14698504331) (lf 14698504331)) (node (lf 16040714415) (lf 129749620228132) (lf 16040714415) (lf 16040714415)) (lf 10939170840))) (node (node (node (lf 79790579942186610048679940) (lf 927820694518611984) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26941189333009) (lf 1135007169977778230) (lf 26941189333009) (lf 26941189333009)) (node (lf 8043744303020015894674) (lf 936857586962661446) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980484317) (lf 8707746009480191049784) (lf 16980484317) (lf 16980484317))) (node (node (lf 936836693155233928) (lf 1116992771199516696) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 66524279119897) (lf 882780300131205128) (lf 66524279119897) (lf 66524279119897)) (node (lf 9224371956933029675162) (lf 7748461248061741924360) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3473693)) (node (node (lf 33537050976269) (lf 8855220874082240544808) (lf 33537050976269) (lf 33537050976269)) (node (lf 70922862534689) (lf 936830092729516052) (lf 70922862534689) (lf 70922862534689)) (node (lf 16577781959) (lf 801722100888240148) (lf 16577781959) (lf 16577781959)) (lf 3342675)) (node (node (lf 1400995) (lf 136353669906516) (lf 1400995) (lf 1400995)) (node (lf 15906513093) (lf 122608700391472) (lf 15906513093) (lf 15906513093)) (node (lf 7986896947) (lf 990906273405468708) (lf 7986896947) (lf 7986896947)) (lf 12483584058)))) (node (node (node (node (lf 1106053) (lf 981897979403911246) (lf 1106053) (lf 1106053)) (node (lf 8486322021408760414342) (lf 8855301942174068244526) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 131405666967751) (lf 936846585403932722) (lf 131405666967751) (lf 131405666967751)) (node (lf 8121147447) (lf 7674728333653995716650) (lf 8121147447) (lf 8121147447))) (node (node (lf 7453250302387237781643) (lf 783718697226534936) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 837769598262853778) (lf 8855401038958056620110) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14832804037) (lf 1062963868517261392) (lf 14832804037) (lf 14832804037)) (node (lf 2023647) (lf 7748569367438147846212) (lf 2023647) (lf 2023647))) (node (node (lf 46731190542357) (lf 136347495694360) (lf 46731190542357) (lf 46731190542357)) (node (lf 94905178124558541550665754) (lf 765688908842614796) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353237) (lf 7674512144379207122956) (lf 16980353237) (lf 16980353237)) (lf 3244331)) (node (node (lf 8117414157133615939724) (lf 8043744278822639026216) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 5839118407) (lf 108864469516324) (lf 5839118407) (lf 5839118407)) (node (lf 16040943787) (lf 7453331363877431509012) (lf 16040943787) (lf 16040943787)) (lf 3285391))) (node (node (node (lf 2483134469) (lf 79171279847440) (lf 2483134469) (lf 2483134469)) (node (lf 101166412513416) (lf 864793387331960884) (lf 101166412513416) (lf 101166412513416)) (node (lf 62127843434513) (lf 882810542942093372) (lf 62127843434513) (lf 62127843434513)) (node (lf 2039993) (lf 936856480001851440) (lf 2039993) (lf 2039993))) (node (node (lf 3154255887) (lf 14362001432) (lf 3154255887) (lf 3154255887)) (node (lf 31339772796967) (lf 1117010363385905238) (lf 31339772796967) (lf 31339772796967)) (node (lf 5839167513) (lf 74770012209160) (lf 5839167513) (lf 5839167513)) (lf 17249018097)) (node (node (lf 3691192343) (lf 954848888547082268) (lf 3691192343) (lf 3691192343)) (node (lf 68723570860085) (lf 990896930777956364) (lf 68723570860085) (lf 68723570860085)) (node (lf 876645) (lf 7453313345080875483148) (lf 876645) (lf 876645)) (lf 3350935)) (node (node (lf 1564827) (lf 12885426228) (lf 1564827) (lf 1564827)) (node (lf 565257) (lf 860288695038050342) (lf 565257) (lf 565257)) (node (lf 1957999) (lf 8117504222524730900500) (lf 1957999) (lf 1957999)) (lf 3539325))) (node (node (node (lf 10134560903) (lf 136349106503696) (lf 10134560903) (lf 10134560903)) (node (lf 61026184060967) (lf 119853210615860) (lf 61026184060967) (lf 61026184060967)) (node (lf 102157552558725185994768402) (lf 936856480001851455) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68726792364093) (lf 7674692309255023198258) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 44533509398541) (lf 116553870114840) (lf 44533509398541) (lf 44533509398541)) (node (lf 66524279136309) (lf 122604673597448) (lf 66524279136309) (lf 66524279136309)) (node (lf 991257) (lf 1062924286098276360) (lf 991257) (lf 991257)) (lf 3260685)) (node (node (lf 10537361555) (lf 1134992876326617116) (lf 10537361555) (lf 10537361555)) (node (lf 138551351550108) (lf 1004403881905946644) (lf 138551351550108) (lf 138551351550108)) (node (lf 1089999768120737954) (lf 945837291111481364) (lf 1089999768120737954) (lf 1089999768120737954)) (lf 3195211)) (node (node (lf 4362346513) (lf 138550948364346) (lf 4362346513) (lf 4362346513)) (node (lf 8634058124478159274122) (lf 909832139498405930) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380161132323242064) (lf 891813885987192868) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 117658683621400))) (node (node (node (lf 79174032212100) (lf 9298113855443775946768) (lf 79174032212100) (lf 79174032212100)) (node (lf 62125695688721) (lf 927847082797678656) (lf 62125695688721) (lf 62125695688721)) (node (lf 1744981) (lf 1004418178912763974) (lf 1744981) (lf 1744981)) (node (lf 1056879) (lf 8117459206319666413624) (lf 1056879) (lf 1056879))) (node (node (lf 5570207763) (lf 1080969471201902616) (lf 5570207763) (lf 5570207763)) (node (lf 66524279021593) (lf 1004411577682149384) (lf 66524279021593) (lf 66524279021593)) (node (lf 53332555817045) (lf 7305757404690416893960) (lf 53332555817045) (lf 53332555817045)) (lf 3440927)) (node (node (lf 85835946946058649289785356) (lf 7084369471799921393704) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 869299194305118368) (lf 1004423673115541524) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16175128745) (lf 891794094777827348) (lf 16175128745) (lf 16175128745)) (lf 3440987)) (node (node (lf 10773348921001831055364) (lf 138552827412566) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15906513037) (lf 111057050353712) (lf 15906513037) (lf 15906513037)) (node (lf 2056435) (lf 1062940778772693030) (lf 2056435) (lf 2056435)) (lf 1335392)))) (node (node (node (node (lf 1138823) (lf 1135020366734786638) (lf 1138823) (lf 1138823)) (node (lf 31338833174565) (lf 8855392014166615818286) (lf 31338833174565) (lf 31338833174565)) (node (lf 131405532684431) (lf 882810542673657912) (lf 131405532684431) (lf 131405532684431)) (node (lf 16712130743) (lf 846777889042399280) (lf 16712130743) (lf 16712130743))) (node (node (lf 1206980094371930122) (lf 927833887449874456) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 8929061901273685835922) (lf 1135020364117311566) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 990909030104334484) (lf 1062970471157170268) (lf 990909030104334484) (lf 990909030104334484)) (lf 9445859000902036996286)) (node (node (lf 83418980840616371656237074) (lf 7822176177757792567324) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 103916399583387) (lf 1004403881369075724) (lf 103916399583387) (lf 103916399583387)) (node (lf 1826911) (lf 76969035464716) (lf 1826911) (lf 1826911)) (lf 3162419)) (node (node (lf 778273) (lf 9298239969427482083368) (lf 778273) (lf 778273)) (node (lf 963883583311200390) (lf 114362027737124) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9224444023324234301610) (lf 8707709960891962720276) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3506545))) (node (node (node (lf 4630814725) (lf 7084306408210998558736) (lf 4630814725) (lf 4630814725)) (node (lf 10994736881380318601250) (lf 954868679756480564) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 62128917192721) (lf 909830485197799484) (lf 62128917192721) (lf 62128917192721)) (node (lf 8255135803) (lf 1062958370958917680) (lf 8255135803) (lf 8255135803))) (node (node (lf 9731956871) (lf 16912449560) (lf 9731956871) (lf 9731956871)) (node (lf 93696104730989123407855638) (lf 1135026961187078234) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 991319) (lf 1062924286098178056) (lf 991319) (lf 991319)) (lf 3187075)) (node (node (lf 12282159239) (lf 819740900531290140) (lf 12282159239) (lf 12282159239)) (node (lf 68723839311901) (lf 105013292859412) (lf 68723839311901) (lf 68723839311901)) (node (lf 942183) (lf 8707691942095406694412) (lf 942183) (lf 942183)) (lf 3547567)) (node (node (lf 1826967) (lf 16912449588) (lf 1826967) (lf 1826967)) (node (lf 12175256455500754599946) (lf 1004410480183771174) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194347) (lf 828753594659684388) (lf 16175194347) (lf 16175194347)) (lf 10939924496))) (node (node (node (lf 13355835527) (lf 7822203192758487072784) (lf 13355835527) (lf 13355835527)) (node (lf 131403384971431) (lf 1135039055815114804) (lf 131403384971431) (lf 131403384971431)) (node (lf 120410953392339) (lf 945863680263340100) (lf 120410953392339) (lf 120410953392339)) (node (lf 16980598973) (lf 7674737345251296985138) (lf 16980598973) (lf 16980598973))) (node (node (lf 114908697059465) (lf 131948911951896) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339772715033) (lf 74773166424072) (lf 31339772715033) (lf 31339772715033)) (node (lf 104576584825608357357961242) (lf 7674647250169005228040) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3490065)) (node (node (lf 12550627475) (lf 105564391079976) (lf 12550627475) (lf 12550627475)) (node (lf 516151) (lf 882810540257738772) (lf 516151) (lf 516151)) (node (lf 1892455) (lf 6789149498030877360148) (lf 1892455) (lf 1892455)) (lf 3359055)) (node (node (lf 10805813393) (lf 136352327729216) (lf 10805813393) (lf 10805813393)) (node (lf 14027415693) (lf 1062954526829281322) (lf 14027415693) (lf 14027415693)) (node (lf 13577380161132188794928) (lf 990893079265738788) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 136350381572120))) (node (node (node (lf 92368641532036) (lf 1080943082923098128) (lf 92368641532036) (lf 92368641532036)) (node (lf 62126769446929) (lf 954868680561950784) (lf 62126769446929) (lf 62126769446929)) (node (lf 51132995625029) (lf 1062972120894373958) (lf 51132995625029) (lf 51132995625029)) (node (lf 909407) (lf 8117477220718175928376) (lf 909407) (lf 909407))) (node (node (lf 10134659219) (lf 963886874261880856) (lf 10134659219) (lf 10134659219)) (node (lf 136901614297257) (lf 1004417075240370184) (lf 136901614297257) (lf 136901614297257)) (node (lf 51133398294557) (lf 8707709954294892953608) (lf 51133398294557) (lf 51133398294557)) (lf 3178789)) (node (node (lf 103914386186389) (lf 9150404808059149271080) (lf 103914386186389) (lf 103914386186389)) (node (lf 565315) (lf 105014769303588) (lf 565315) (lf 565315)) (node (lf 16108011688) (lf 1062930883168043028) (lf 16108011688) (lf 16108011688)) (lf 3277149)) (node (node (lf 30239724216359) (lf 16643981408) (lf 30239724216359) (lf 30239724216359)) (node (lf 15906611341) (lf 120959097602096) (lf 15906611341) (lf 15906611341)) (node (lf 16577880243) (lf 7453313359374526644262) (lf 16577880243) (lf 16577880243)) (lf 95668451147822)))) (node (node (node (node (lf 1335435) (lf 119857706958938) (lf 1335435) (lf 1335435)) (node (lf 31338833174537) (lf 837769590141796404) (lf 31338833174537) (lf 31338833174537)) (node (lf 8781650092566125265038) (lf 891813887665029176) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577650871) (lf 936849882931986480) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731940491) (lf 1080956277062172696) (lf 9731940491) (lf 9731940491)) (node (lf 33538661834789) (lf 9298122900026426048596) (lf 33538661834789) (lf 33538661834789)) (node (lf 1108007568553951430) (lf 6789032397843495747592) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 8658067521)) (node (node (lf 117108525670547) (lf 105563585773596) (lf 117108525670547) (lf 117108525670547)) (node (lf 9224227824150620029082) (lf 891817738975625228) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778319) (lf 828739301008605196) (lf 778319) (lf 778319)) (lf 3309875)) (node (node (lf 86441664369572614215221262) (lf 105564793733166) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 5436399685) (lf 122609640030244) (lf 5436399685) (lf 5436399685)) (node (lf 1639378441600868458) (lf 7748524305053594992660) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3449251))) (node (node (node (lf 10000375941) (lf 9664102416) (lf 10000375941) (lf 10000375941)) (node (lf 837765199679471754) (lf 1116998268757737524) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16174948497) (lf 990896933999181884) (lf 16174948497) (lf 16174948497)) (node (lf 16980598971) (lf 990906273405468720) (lf 16980598971) (lf 16980598971))) (node (node (lf 13892706443) (lf 954858784151683096) (lf 13892706443) (lf 13892706443)) (node (lf 9076653869361651925158) (lf 107764958093380) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120967253) (lf 6789167505832317108232) (lf 8120967253) (lf 8120967253)) (lf 3326211)) (node (node (lf 31337759285257) (lf 7822284264148849655836) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115557187741) (lf 1004393986301149204) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990887) (lf 747678904554389524) (lf 1990887) (lf 1990887)) (lf 3293509)) (node (node (lf 1318945) (lf 116560447045686) (lf 1318945) (lf 1318945)) (node (lf 14698537163) (lf 990896932522786854) (lf 14698537163) (lf 14698537163)) (node (lf 16040943823) (lf 101158828245028) (lf 16040943823) (lf 16040943823)) (lf 92369915805720))) (node (node (node (lf 1122313) (lf 7822284257551779889168) (lf 1122313) (lf 1122313)) (node (lf 1071961176664260750) (lf 9150449851752004452406) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 120410819158163) (lf 1004423676336767044) (lf 120410819158163) (lf 120410819158163)) (node (lf 17249050845) (lf 7453367412465659838520) (lf 17249050845) (lf 17249050845))) (node (node (lf 720655664502898824) (lf 954863182198259736) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 35737953542169) (lf 828737104602660872) (lf 35737953542169) (lf 35737953542169)) (node (lf 138003542139035) (lf 7231952413996934955016) (lf 138003542139035) (lf 138003542139035)) (lf 3277077)) (node (node (lf 14698373275) (lf 131952670539816) (lf 14698373275) (lf 14698373275)) (node (lf 1564847) (lf 891794096455729172) (lf 1564847) (lf 1564847)) (node (lf 1892551) (lf 8117315071340380995604) (lf 1892551) (lf 1892551)) (lf 3195219)) (node (node (lf 319523) (lf 117661971955796) (lf 319523) (lf 319523)) (node (lf 15906611403) (lf 122607894986800) (lf 15906611403) (lf 15906611403)) (node (lf 16175177937) (lf 936856480001851428) (lf 16175177937) (lf 16175177937)) (lf 819747502097350696))) (node (node (node (lf 2885902347) (lf 864776894657298456) (lf 2885902347) (lf 2885902347)) (node (lf 32439284424723) (lf 1080969471202164800) (lf 32439284424723) (lf 32439284424723)) (node (lf 6241820693) (lf 990902975072010314) (lf 6241820693) (lf 6241820693)) (node (lf 2105583) (lf 8707800052675719594040) (lf 2105583) (lf 2105583))) (node (node (lf 12013723795) (lf 1135023662652096536) (lf 12013723795) (lf 12013723795)) (node (lf 136352328261814) (lf 1062954524547579912) (lf 136352328261814) (lf 136352328261814)) (node (lf 68725718556701) (lf 8707854069482969071624) (lf 68725718556701) (lf 68725718556701)) (lf 3326245)) (node (node (lf 103914654638221) (lf 8855301938875533361192) (lf 103914654638221) (lf 103914654638221)) (node (lf 1614019) (lf 122607492284452) (lf 1614019) (lf 1614019)) (node (lf 7315742795) (lf 7231952420594004721684) (lf 7315742795) (lf 7315742795)) (lf 3490145)) (node (node (lf 88859811084653856798556166) (lf 819750793317351470) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1062970472298791052) (lf 860288695843356722) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 16980582643) (lf 7674728331454972461094) (lf 16980582643) (lf 16980582643)) (lf 100066497658934))))))
set_option maxRecDepth 524288 in
private def p21319 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7c60ee81f083db07740f641f383ba07ca143c1e3050d1cde1a98e9687130ddc1c4445186fa11421c8c379072111361be844c88ab0df422a444f86fa113a26cc51b09b1102628f84088db71cdc36d47358e6e1cd2395c7370e551c9639b87248db31cdc36c419f8f02067a374c7810dd11cbe3c087588daf1e0436b400d8e5e003237fc72f0dfd1b4e39786d28d6b1de435a46d18ef21b423b2c7790ec91dae3ca879281eb1e7c07a47698f521db235ec7b10d791ca63d887288e431ec439041d58f1e07523aec78f0eed1d463c7876a8e5b1e3c39647278f1e1c9a37ac79b0ee91bce3cd87508d9b1e6c36646f18f4a1da229dc7a30a75135e3d184d68ddf1e8c3ae46798f6a19e2376c7b30cf114ee3c1853a83ab1bd40ea419f8de2067a36dc6f3033d1afe377819e8d7b1bb40cf40f58db603d2006c6bf00191ad635e800c89af1ad4006430f86aa0c3a188c3550621114e28d84d68817147c20543b786f60eda1ddc37b07750ed61bd83b4871b0df4229437f86fe0e3278bc1e51e2d297e0f38a5e863f0d6c18f4f19870a3c6277bc1d11ded3c062c18f008eaf17f43ab4ed98aa63b62761c1e91d853ba62908ee8825b0d7c0964ea38a1a3a8a12ec35f04b9098e1af826288431494210423f83ce08fa121c1e7048509060f3824089c7148427143cf87060f3a20dc525083510662928418883f149420f42bf86ba0afa161c35d05850b161ae82c488cb0e14232432386b60c8a18ec35b06390c6e1ad831a841f0794107421183ca0842122c1e704890a3e0f4828e852707a4149446d870a11b2233c38508cd08260f2820887370e041cd44a78a46129a252c5230949128e29184a2857b0d7415e42c186ba0b0214bc1e9052d0a460f48290852b07a414a424783ce091a1ccc38107310e561c08394872f0e041cb446b870a11aa24fc523093d128629184a086e30d641b8436f86b20dba275c52109d5139e29084e689cb148427244e98a4213a21cec38107393c561c28f149e17079c7854ec18a463b020c9c1e903253b3e1ae8ece8573079415c425f8412083c2b2825e9e4703f40954f218a7e181a391c79f0e4538ae2d2854e873b01742b5839c9aeb030405e80229a4b35d471581671a493c7e0a581708dd71cdc375438d807a0e3278ec5610af112fe26384bf095a240278dc5b90b6e153a4b7cf1b12de225416a889292df0bb416d896e9e370bbc16c82eb11b926064c08f1a94bf0e0c2ca854e80db014403647158e5e1c524c0c98105d20b4c4bb498193020b5c52f4f1b91ce228416888f09e3303f42354f1780a2083a78ac5210a461192789c5690aca1a5a142c1e3050911a61c280fd08d10c7e31f831e9e230e1423446c78ef21b1a787c2c3026e01ca786c3810abe0e62105c1e50ac2082a190c35b06413c2e2ca808d048909861af82609e130d640ec836e9e0f0974782c5c50b82153a74ec1e100f608ea51fcd690282330a516ce9d1e0a28fc51082ed145928fe16982db147d3c1674e88d911960b544664f0380623bfa780c1e1010208ea77fc55107111cfe3bc873e9dfb3af408c46e18ef21b8277dc53d0a7e192a750c56b1d413be63ca87930ba90da634f83689def146435184370a551b7607486dc9deb18e435486969de705240a08d7e9de318a431886968e2f020411c40e98f461c5a071c0e9034a038a42ac26904e62152777c0bb01c136e67778225043e36e2777cdf3043237323abc10708d90ade1ab82b6851b008c099828d0581118e22d8463150d1b963bd87a90dc91d163a287568c7318ec31c854e9ddb02e4073420d83ca0832750c1e51d410dd61ac86b105ea0dd2775c35906e9107629280c508393ba6320845d09cd3b9e399877f8f021dfa772c03f1d56008a771c35b0c8e16dc34b41938bfa041c1494191832206840c946c38f4a1b0a770c0db00e13b7e2de85e29dbb00fc0c081229db71e1c37c4ed983ba00bc0f94ed78afe167276ac5810b393b4e055817502f606f2768c73b0f0f1e6c3c3417f82fe03640554ecf8c3e04ec160474d8e9a1e8c39c4ecd802e00440374ecb8e9a1e8c37b4ec9802e0044763c0db00dd3b162ee85d90d2d3b0e2fd864905293b0630f813b09453afe08d8ebd8df61b7e3c786de9d771d343d186c89d73189431586969d6f05a404d4eb588723ace2dd85e28b4706940d182610d1a0b0a096c5bd04c1049e0968013024d01de04380aa80eb01dc00780748573158411482b900b2083a2cfc5a30a5e167a758ceab02453abe2bf85a09d5b153c2e485ef0d2d3aae07c80f7037910762e3841c9c9f0d7c12f47918a4a171c210476383d2393a384c52508391b0636087088e8b1ec43c847438f461d3235bc6b70e851c2e3d1870a8d771aec3b1471d8d761c7235cc6b90e891c663a8879b0ec11c0e38187a50e31096e1af825a8e1b1c0c3d2870c8e031e8c3804ea986fe0e32753c71b0e1f1e6c38746d58efa1e5436a4ea5826a04e40114133826e04cc011437386b20dca751c63d02aa139a750c05d041d0dae1a9836a9d3f01a403580229d3b3a7474f82e7059e237274fce9d14be0b344784e9d85c20b2416f88e69cb7130425f84a91209393e07d85f3052507be0ee81ee9b93396c7278299054a3722727ce4f0536376a72dce4b1ba60a7c72d4e9b80aa01640de4e99807e04aa74bc1d306d1) (ReplayFast.packedGroup 6 0x15841088c4b0032003c7f1c4950251312e7f1802506ba0d7c2b082110032003c1058213045208ac5c48ae5182e2f8c0158763180e0a6c0f586fd0da2305c5728359024605846258b1b030230bc1b189ae9897032c62580969fc70ebc7f14fe587460eb46334fe3804a0d741af820b04563ef41d08aea9fc30a6c7e68b46851f0d6c1ae828e9fbf0d741af820b04563ef45c783a315953f7614e8fcd16f93e7e07680ef16fa3e7c5ce4c4b80f601f45e58fc918953f6e5bc80cb160d3f6631085749faf019c1d18b1f97d2032c58f4fb98bbe15d2391c35b06ba0d7c1208fb9047d1afe39186be9fab254c13589569fa7199c302446589b611924b6c96d12d53f462a286069f9f17c407e848d1e213f361ad835d06be0a44147853f00320842123c087048d3f2e03d80949f930d6c1af8fc78b2a02341234fc58b060ee27e1c02b00522cda7e0c4d70dee07c27dfc68b035e122424784e69f7b0d741af8fbb8ad601741084fb98a7a005c1084fb78aa607cc76d8eae9f6b01f47d54fb380a60e6a7d8c0810b060eea7d7c07d01313eb639f83889d8f014c7634fab8dfa1b4404c4fa98be218127cfc35b06ba041c2fe82969d4f000c002823b1d4e0a1a5d4c35b06be2ea25b9c35b06be294a012c02516e52ebe0c08346946b0ca451a4bad80f60262012cf93175a009414d8baf0c5e3e7a366c6cd0df13e5e1ad83591f2e049a7cfcf93175a009414d8baf17770d741ac82fe804b00945dcc35d06b22ece31782fe926b060c74c492d8be2199c305492b925a24ac19589349753021c11f4b3d8066046475e81f095a3157c1cd48db8bd603cc2284025975e2ea410981b506ba1a441ac8a2d004a15c446d8bb30aaa0ebc1d081f115a22ee437e805307361b842518bbb167a3e6601d8f95891a2efe07e812897773e7c0a184810231236e46d837f1d522b44021814907622cf44678bbb08fe0f945df48db86ba0d64516868b035e1254301848f09122cf45df84e70286234e46a87b391a613c446d4025804a00dc0198bb30f662cf25d4cba91f262eb25d4cb7306ba0d647ca835d1f320d64510896b06be2ea27d3c64d02c20d2a7d2c4951f47010c7544ba9975227fa7ccc35d06b20bec7cc4fa18cd20d227cfc35b06ba03ac076828f17593e667cc835912da2eba7cec5f11e3125b64b682d105ae23324b6c89105a625b27cdc35d06b20bea7cccb731f262eb41ae83591f2b0a6c7ca4f978c060d2a7cac2fb175d2ea61328ba89f270d6c1ae8f918be60a427c7c35d06be0826028820890e30cd41a9486383ce079412e45fb8bf610cc21288628bf721c42148a8c8bef17ec2fb4f8d806607aa7abc5b3086a3d5a798c0b31e613e2e05381d7031d3e260af864909cd3e1e05a80b700453e160ed8f8385f23b963588eea8dcf1dac37344c7810e079c77244bb8976131c54d44b7896e24027c0c4b9099e2aba7bfc9f7099e22c2491c92313e613cc494492389e213f4491490589962412445c4f11115241626484b112090416082810103793df601e80729ef7115c24f4f798022005c0394f7789f20eea7bac2290af13dce1ad815303793dc60aa83c509d13dbe32186470a9d02a628880a9029e008a7b6c5c7018a107a7b5c0870b16090a42ac1d310a90c7e0a9831e8dab1b540684f6988ae128a7acc5c71eb13d9e12d81b305893d962c982449ec700ec037414f829e047c0c54f6181f60a3a7afc13b0949279e4f389f69ebb35d413043c7878e115c34284e69eb70e141c184e49eb303141304f5784de17521e3c45709ca128c1e38ea49eab3cfc4fb4f538032048a3adc3bf1ea51b6e36d875a9ea719ec33f8f5189d23d3e0d687089e8b0bcc775867d0cfe3d127a6c26f134d01de01f80769e971bac3284f49807e02aa7a3c1ad09d13d0e101825d04b61a347a149e7897a279a7a2c20304c23d0e0d982c29e8315ac02e839a8f4703143d14f3f899622d279ec03b0f653bbe0538eee9e7706b407347b3892a3aa23bdc1d30f651da63b4877a9e73053c0a88e9e9e6f053c0a880228f37018c3cd4f358da61e32799c6190d2d3cc62da84088bef17dc34b4f2f80620262796c05300dd3cae32383209e53115c273868509453c9e27e869d0a55294e2c582408243055452940a9815204840c54f2587661022787c25b04c217041224f078dfe1d0277fc1330585102e059840a9dcf192427547af886e09dc3d946eb8dd61eba769c56104193ade2af84189d2f05542744a53877e13a24c0cedb0b4125be3cb85d48cdf0efc0af864909d1175e08781708ba3175c33785d086d71a941b548d98172393a42ac6a706d51ed62d58eb48f4b02e43d247b38d4e0dac3d8cee70a551ea62d8838f08151b6639a879881a71b6406947a58b7a393a3d1c5c71c9d1e7e2b08f168f37034c36c85d48f2b23642658a528f271aec39e478f83b23baa376c04d009e06f20cfc19f0dd91b6636c87988f0716f412e4781807e3b4a146c35d0519097e0f2825e8ef30d74787477786be3c1a3bac02d1d6d1db64b7898086d309d442a435386a60da23acc3771dfd1c5e2c187168b471acc2f14283834e168a0bfc03902fd078e0f1828283d707740f5436d86a60db211bc1e1046d08ee0f0823a8473078411c43bd86f60ef2295c5190a5508060ef820083fb077c0fe41ff83be07fa1dcc37b0771)) (q (ReplayFast.packedGroup 6 0x3e4c03f818703c607f411b829f05462d420fec555006e11bc5a38c0305562cda0f1c18700fe0d8c7c981fd08de078c2aa803708de2bfc2aa8037161a00920fec363030e01fc7c981fc846f11bc11941fd88de07ec0f1c555006e0e243a086ff048e078c5a341fb8aaa00dc2378aff06b60d741ac81f104260d2430182fc830f01fc23783631f2600941ad835d06b2301c58d8b5700660a8c0768187055e305c0fd81fd03e61bf4370811b02c20d2c30182fe83fb0d6c1ac85531f4231820fdcc07004a2d5c0c380ed054600cc61781fb03e614bc298855318c22bac5e583071f1a0a1c0fb871b0e1e08da0fdcc2f180e2d5c07682a3006611bc37b86fd0dde1b8408d811902d6316c076846f090a31542f588dc830f00945ae8033054603b4012825303f901fe1b1807f03f6061a140c1f1050a09fe07486f683fb09fc37b81f10a6214b4142870303f909fe38080e9172d094e5d48af8830f2c6c7c98c0716ae0a8c1af818714062ea45e58af10049061e5ab847f030e316a0fdc07f06c63e4c0fd8b0309023e4c58982a30aaa00dc0128aff18ce07c20fdc1fb08fa07ec240818716d507ee5d481fb16822ea45e282a3136108ce2aa8037166d07e6129802506b60d7c4e489a104fe08cc2aa803706ee077c0fb81f91f81094e1ae89be848f0a8c123425186b60d647d041fb8aaa00dc0fd8b4715fe078e2aa803706ba0d640f981ef0536084c0f18b4a83f7155401b8377048e0a8c0f981fb0ded091e2aa803706ba0d641c487410dfe07cc0f782a904262ffc0f1c62f05f9061e1ad8359030d058e335834a80ff0d8c7c9807f180630bc5a88b19006e155415181630dfa1cfc1238c430eb2078c5d48bc883c72d4401b855518060a8c0b186f70e1600940ef81e3186a3a9c38b41fb804a077c1ad835d06be28945188a03050207ea123cb51006e155460182a302c61bdc5758bc90e1600940ef8be104961c5c1f18c3483c7120c1f08c3e82c700940f8821517c101fe1b18f93034e06bc03f8b1303120a7c1ad8359135a26bc194891c80ff0d8c7c98a2116ae3e4c603829f004a0d6c1af807f17960c1c5788a0080ff2bac1238c610a8a182c3268033053e2afc2a981f30dee1bec37c870b01d21cb43c3807f17961d94123407f81da00941a883070b0208dc11d828706760cf40f1859b04a6094403f85e70bd21a940b182b3033d2cde57f81f294430d6c5108b9d168e0a7c5188307166d2e7615589b0944328842408b46944328842408b36971f0cac4d74b3797522d02510c29f060e0d6c4d643639f262e241b18bb91701287e01c8ec693ff1cd41b648b989aa291a383c5810b410d8e583870716fa22e45c28299004a0abc1ae835914420d8c5bc48b986b60d6423e8ba1030f061c1a3482b8a8a18123b2c57d0b411c1e5be8025055e2c1c3838551174e1d9414e88b9166d1d965758b7706b60d643b283071f422e123b2c35b06ba287a383cb7d004a0abc583835d0e0e2cdc45c8a2516fa1c1c5838b37117220ac01282af091a2e742f580f3050a1c7c3b288dd8972114245cc35b06b20a645d78b8490570094157835d11951c1e5be8b0713fe2c1c01282af1ec200e45bc87071da220aa383cf61004a2de410d8035008a014c5c7855904023eb4383482b86ba0d7c1ac88dd117209ac4154f61804a2de410d82c703ea0d74565822f1ec127fe5be8025055e0b1c0fa835d13fe036c5bc8acb045e086c7b0c13f11252e5e0fe8537050927fe5bc8b9716fa0a7401282af0d2a1a0c1ae89ff174e178c2e68a2a93ff2df414e8025055e0d741af8aeb16ee092c4ff4ed1827e01bc5654ea784962f82638c70103fd319e10a8b1098970e24768859c988b2bfc0f74b5d842a2f8a58fc5810b420cc4780423586b60d747b041fb83f608d429d4b0d83e2085410b8bdc848f0d6c1af824695ff3eb437e4af997962bc61258be295d70d6c1af858b048d2b9603e84d507752b6600e829683db07b4562cedb0b392b060a181188e270c1c75346c5961a3f2459245338d921d0c1dc428f8e261b445d64025804a3ef41ae835f04161584115822904260844007804518960a3c5c78acb17022cdc7e1813f1f3e3f7429986c50dbe04645608fdf17112b062378ea88a67019c1d183a71fb62e241f48b96851f312c012835d06be158410880450416084c114822b1f7a2bac57c8ad90aaa07ac37e828f16ae2b1458f8b4a851f0094625835d06be082c1148af915b22d742a985550a6608ac57581dd0ac2084400c804504263ef437b86fd188a0a3c5728aff09ae0fd41ed8ac100fa2bc25aec35d06be082c114822b1fd22b7257ccfcd15f22d2c1518bfe95f30aa47f04ad986ba00941af820b0456312c575821315b207c2575c0331f862b1256ccc4b004a0d741af85610422003c105822904563ef437e86e116ba2bac562803315f10a3e076828f15b12be65628add07422b94754846f09122be40a18fea96bb1bf439f86c7189600941ae835f0ac20844022820b04263ef47e18fe918ce0e241d18fe516ba04fc2418fd707da31c2633c02518961bf47f4835d06be082c7e18561042201141098fbd188b2c7c1d48c44963f1b1c633814907520fa458f80669fd703bc08c4fe986ba0d7c10582291f7a0ea460e4c6787520ec46334fe786b228b27dbc64f1f6d312e1ae802506be) (q (ReplayFast.packedGroup 6 0x12d454e4ffb806e0e227fcc42714dd3fde05281329feb109c21889da9fe722c426488b493570b7c16989aa9eff133c4eb4f3f9efe132479f4ff19fae22a27f7c9d31fdb09b44d14feb8992274a67ec3a119f93fa62ac83909fcb22a426589d2827704ec1614fe18862212a7efc03703e131c663886f6975f2ebc7aac01900dd3c567aa8f1511493f76386826f1fb7268c26588a29faf132c7bf433b8ab20cea7e6c435084e211a1a9c1c5066e0d4a78cc95d1f8609cc4e984cb1e31257e781895e9d9700bc3668fca9d7b00bc04b86cd8d9a07ba553cecb077529c64b08a711119257675e895c94e313344ae495392a6257c42682671349055e0ab8e9e82f301641074085810a05e2482c05d041912fe538842514fd12de25f8905096e2a9a7e4c051009e0b127e1c8b3099627d2793cf2713f53f061f480e682f305e4055495392a609a413a883c9f7b3e847d6c8a304d222327d0cfa104d2132c4d14fa189962572386c4c9109507fe38681fe92a720cc13789529f3f0e846f04f9d920a3dfa7c0c46f024d3dc64148f6184de228a7afc8a904da228a207c40f12b70174786495992b20e3c4ad4f27899227d278cc88d04e622a278ac4cd13653c3e454827710513c0e781826d04e6254a781c95704d2267a77cc1b301bd3bde0ed8eea9ddf09dc4274ee19dc209bc13688449dc3267c13b883c9da309dc4284ec78da203c204dc95d111a12d44ad40978136000c04b4ebf80a63c3275ec4cb11193abe0eb80a701bd2a1605c825a8efb1df43b585ce92272a1475782e105be244a757c79505da235a542ca85147a0b9c4774ea7909a3a8e13589a4939f3a8c19a8327139d3a8e4e3832f13b13a760d081ad01bd396e02983989947103c5b5411b8236002c04c4c9583ae037a5a5c03900a23b820f6c55303d907ce2f581f2850f00bc143428d8a960a320c3cf93030d289603d8a24897f12fc5a540af83a202ba642c02f03dd2bfe0198afe98cf00c41c44c5b8aa23aba3d4c4270f511ebe0e887ae925b121449642058d663baa09bc13704092cde21d8b3683f700dc0fd4c558a163dc238bc1c71e4d0486285812086ef0ddc78141e183c21c5a39bc6a70e6d312e2468f9c988b14847514c35834206b407247e98fd210943f74c0580f6160411c4c039e1e08fa095ceab02552f161e180bf08352ebe01d8128974f187c7af4b9d8ab6157434b42b78c1e0ada5cbc15509cd2196432843308522a42432c873084a2192434c64110d121de0d581a3031521a60aa84610a16139a433c86910ce10a421a8a9490cf21a4433842710ed21a62198431084a21a25b5c56307312d7602b81bc840b08141614b1b83ae02dc0de4187830e2c6a5abc0250432085456a4b518bee0a523e8c525017606f23e7c7cf0fa2153a25bc6211f0212da557c5190a3a2aba5a5ce5b121e396c2578aae968f16fc2a746d58d0e1c22057c26f015e10dc36a8ef6928f094c2bf8405128e167259bc1d71ddd2cbe3498681165710fc2f148db8932236a03bc18100ed2c962918521162b17c42364b0d8be6181a581c0331d7e07c257fc2a903e12be657c8b7f0556301257cc2a305422e1a17fc4d505fe2b924d8c5230a4a26c2578c0fb02552bae75e8aba94a310945284ac181de11d45604abf8c060d3a55dc03302312ae6291852515de0e745694aa3810e090a549ca9305360a946024a93982a0a7c6004a87950e13ec5494a8f891a119a518c0511ef9280e64284d5192925465018950944b05b404c4a21890a179a501cab909e62aea500c0fb024527261f28c6a830b061429084930a2926fe2c5824493632dd41ce8b928897135c225853a928f172c22046db95462a9c279894688131b6c204490b97820e7463a48dd8b1616b2469c5f301f60a5213fc5f304fd22e626589488977133425d488b8e9a1d62442c57f09aa0ed2440c4890bcd166e29185250b351d9629085250eaf02342ca83ce8a2b19ac28a472d8be60a5238dc52111a51c0e29087028bcb148c29085e48e1f00dc622435186a21c3c48484fd12151c3e27984f912211c0e47c88fb09e62202362c6c50e0517ee29285230bf517a62f4836c8e07148c2928a8d084e2ab2362c4310a4614942128a8e8bd33be439844678a46148423345e78be23c52233c0fd08cd17961c287568b37014c1cb438d8afe15446254351910a222c443433d89120dfa19dc04b03fd0bfe29c838c85fb1b7c36742879d7e3b62140c63d09c503c603e809480f30df4078807909ad09fe189829484a701f42bf83b8848f160474e41fb805e00ac65141f381e60a7c143827f03e5061e2aa80371626061c14f829b16322c540b18b2f08fa07ec62242378aaa00dc0f741fb86ba0d6410982fa83f308540f741878aaa00dc01281f9091a2cac2f580f3030e2c5415782170501061e0fc818703f62c620fcc1871632058c59782370d8a11f40fc4237965e1a2c0d783b309d23e7459584771171058e1ad8359030a058a0c3c233030e130c3178794830f00dc2aa81f30dee1c2c07486fd0e7e061c11982370d8a1d0c3808025162a0abc10b8253050a14e429b85e50bd608045958007048d094e012800b001203cc1008b2b0a6a17c4123cf1909a60eea11bc3071e022c9423e8473165e2cac2f884db1e3107f637e873f03c700dc2aa8388830f11bc1c4407f86c6) (ReplayFast.packedGroup 6 0x420603e83b6a0ff05a4281507d8a361474077844ea0f70edc3a18770a0f303f401150778bd60a1283ac6ad06e141ce23b8232877715fc1dd41f98aaa07e2838c07b1d96092c29782388a571a8c295473783a61cda837c5ff168d41b61ae86170d2d41ae2b6854e9d373a6c1084f658c3a129218cc3191ec9419e2de812d20ce0972664c3a1199102f600b80bd041e04b2834c5f90bea1a5a833c0bd048941962b0820ea0c717bc2f68696a0c318bc808445d8c82117282fc63f06453b7e3578ede8c27184c308854e8ba716c421785d2a0bb03c475d8252a0b71ac477b5049887e0ffa822c18b012201fa821c49d00b60e6a4bfc6150949259e0208ea8906b20d44b3883b04d625fa80bc589079d3fa62b3869692c72e742ba48379fd215ea41ac83704ee09b441a483792c609bc41b4ff990c6008c6ba805104c1098e0f2826286d7073c1b54b15962a125a7fbc53f0c1120ae41585ac9fd308bc2b0857493a3157c2ba48499092274413b89e49f8b14fc8214f5b8a7a16b2791c071009a014c20f4ea3872a0e6c02b8708971f273c4d68b8f136d37f62c385ac9b7b09cc2d884270ba904762aa847b01de2cf208bc11d000a045a65ec55f0aed32e6111905498ab05a40b68d6a94eb0e0453a4a8385d20b4447149059282227e54184f914f9225644f8894890f060c24344598c3211622dac2db1d45102e2da840a8a1b18f4286413b8c3e04ea225c56b12090d0e3228c54863f0d0c18f437d86fa112a204c51f08110f1e7ad83c68f3710d43cd4cb7842e256254ec5d9205d29d62b1854e8977004c00c807286ab12ec1aa4a1ba02e22b250bc015003601ca503c05316d523f647e8aa4927f29dc49f84f314e927fe0d584e692cb09941398a1691fb259447e89d58952240a4b2c4c11539227e503826504e6286a44ac96512f9223e44f889504da223a3ccc6a5039627fc3cc4961895e26423bec6a30efa14aa255c4ab097213144ef47c992ae223417689608db31f246ec86d9196d1f263e486d9042e32f23e4cceb043237f236cc225043e36f233cc67913a50dae1b586d90f911f8e0408fc48e4b1c944ea47bf8f7e1f8c25a87e494ff089465c45658aca0832243c03f090e3c8a506ca0d07620eac6634a0d99960ebc71748bb84d222ea503ca7f04d228324b2c99504da2592083c5fd020d07162a981f08383071482481c08e4b1c9449349cd8d1a158c09c904491ef074c0e587d2897f12fc2188ff88f931a942e9472b85da0b543e446798cf22492392c329139919e619489ca86ab23dc47d430f813e3fda070c1a3036603820e2d0490396071444342b786aa183c167827b0cf21c943958199856e066418745d789fe175a429ca0710a5250e196832f1285391e8098f9c94db0ce45364a099afa391c1518dca940f281c13b8a08820f041c2354a07940e297242ec04b1fd1216e01c806e90a7216c429885c940f09bc5034a0984d62822429c26d10a5416677581a30585415e7f782c4a00b1a1c3469004a0ab00bc80d5053887e0ff20adc431084e23d20abc15b02ad41460938108a09f17cc149504d8176106a825c45b094541260e981c7039a21fa823cba71f3941162b183949df3068c77c428d826e0a32809d01f202524f61938333066a24f27c3c1a31f0d070647681c11281410e02b8398a083022c0de48f7896623da79dc1a11e7540fe0d68322a04f141c2714fef83463fba7b3c1e703ca07a47b347c389961f0a7afc2cd137516e67af85b90b7616dc3469027207e22c43f8902105e540fe81388b1204e13144f150279ebe16e42dd85b7204d40f6334860a9ebf3d7c7e1502f8ab615da814c433201940060f2822e9fe7266c13588408b9314fc2a285c89f0f06cc073414f814e144407180e5186a053c0c5803b1f0d3fbe0d980e49347268c7ebd00110513eb670089d6934713344d1445988b2128a7d0c4cb11491bae27f86ea9ebf40a47d08f5f205240bc7d08ff31f0a3eb27d0d0291f42132c7f74fa1a0523f5c8178f851f41117622e83bf09c540ee01f8122a07316142d6503783ca07a415f50358ab615d248dc26d123526864d0826d13a140ce4d7903184da2662817d0291ee2132c7884b478b862d1a816c68d204112ae45684ab115d40ae19c891e93cf279c26784c3115940a62e085c50b8e1a3481487f1116212e426289ed2042278a814c5c10b8a171c813c68d099612f425888af0f86408445650258d920262811c9bb059a26ba810c4590273128c24f81390731407e1c28381093d3d160f483850bfa153a179c4b913d90a0e1798f4504060a0a3e1c7c10f86153a3f8c7ef0fe2153a80ec03900e5406e2a981eea017402c80cc4c5202f132c4f1501583ce079454250139d4a1292808c66b0c193806427826b134d268e4d1884a9bc3378410a8e00a01f1424274500d884a211a805c8ad097a22c2781c4a51e06127a804c0890485401e2678ab4a00b13ac0d584a6a00718cc0a686eb8ca21bac0b84e97866e2492286c50d1d2d4006451826b1151268e4e9826b13453f56265884a908b13343ca483d9faa40044228265107940064198fd59faa09c4133899e9e23212c13789a29e0704d42354ea3825e0ada3d8c4e909c6056478847378d4e1ec439b49a59dc2213475189d492bf257c78189d504ca26927ffc8a91ffb228c13688b2953b)))) (q (q (ReplayFast.packedGroup 6 0x2fe21bdc04715fa08e462f859b18ea0dec2a98c9b07ce0e94646437b966601f40238afd0472317c01781dd03de1bf42cd8c7506f20dec23086b500962f041c4c22b14610dee79e8b6e84732ccc017855503de1bf439f8389009311bc2f384731925011e599802f03ba2fe411180cb009231d41bc8239190201f42758c5f012a011c36484d708c23e945b742398eca2f5476585550aa6317c1ed8c9a8093088c023802f0a4614941ce8bc1009232043b28bd5049608e2024c04909d6317a024c07d06f61494291839d17820e040658223008e00bc0ee88811926025436486d10e16135c37e907108c203cc65c8bd516de304464d858b092a157c2f990bc808f148c29280470092242a275c5230a4a0e8c1c98c7489371494646839f075a31d475f8afc88c303bc0768c110bca324a11cc07b08c214bc29681ff83fe08e2230c1ef08ba1bdc29a870b0471117663881ee83330b3c13d860f0c6a1a640cc879d0c45066639087290331105e22580c512b5105630a849e882718042a743938abe0e521c2c5f1091218120aec15d2171043e1c2810f0726104c754800f1e19104e28c810f0a3e204c408851d151a146c548848f08ae0e2c1e283c70c3a06ac7b443938a3e1464087881310221474546851b15220e1485b837f067a123c2308f7a870b043c36a8ebf21610e0e6208c3109062d4a087c423021e0e141c1875b0cbe141c30543858a32146c1c28393211e24221e5c1db06dd0e4e1c28413021e146c0cb851907960e4c55943cb8d561acc55b83cb14f9104e33a86710c450f2e3d0873510e2293a1c9c51b0a32147455583850c42108c2e5843510e602ec8578574870b043c84a83830cfe146c28c84231042207c55a86af156610d443980bb215e428438443838706146c28c8909070a180480343858a36146485143838be2043c33f867b08460efc20c84150e11043e211810f082e0e0c2f885ed070a0e4c27584a28727146c28c8aa10c0242aa1c2c3830be2105c28b8423217e104c85643838846105c1c9838308ba043c28b851921360f2a1c1c38507060e0480243cb968e42ec85a90990a9e0f2c38481b909361a5a1c9c45d082e043c28d85170a32108c4108aa1103e12148568393168e153c31386850d2218544b185a71d65189e25181b3036a1c242c8869688bb105c28d85170a321174410881f0c4e1ec41c98413217e42823d8c41708461ec42f890ac8f63105c22e851b0a32189c40f882108462d1c20f81b3078242ca313c5190a36117440f8821082e108c313909f083217c45a3462788ba146c08785191542189c30090a88c4f117428c851b103e20845a3851908ba146c20b8393103e20842118709017621cc21a8ab30a9e169c75a445d882e043c28c8423077e42747a383850be2115c1c9881908ba42647a8445d8b7e29d220bc417021e146428e8a9b1036207428d8aab08461ec422e83bf168e3d3c31347b18a36146428e8aab077e146c28c851d1556108c2af8f468c4f42642a783cb09d1175e7c6803301da3bf220bc51d0a32043c54d851b0a0e2aaa090c5ef0be22e5a087c10f0c4211bc306851b0a32147420b8aab0846142428d85190a3a2aac31e846f077e1ec42f8909c821f105c28e85191202105c557851b0a321474555810f129229340888121156231147e78abd0c4d0486326851d0a32105c557810f1292146c555846f0c1617bc090410f8a3a1464526851d0a321ed453d8359021e058423786730336065c33881270c4e2ac419c85d68c4f147428c881b103a146c55585170c7a41bc836869714c6189c1668b4c8f6b043c0b0851d0a32206c40e851b155611bc33985170336065c33883610f6a2ac431e906f149a049c16f8abd169a189c34b47b58bae0ce419b8a3889bb157c7d9441788de42940d981b90176105c26e851b0a2e14644398ab5086a2acc2dd90630c2a128c23580131d5216ec21186d50ae63c8a26ec417214a11bc0dc85170a36146405d8873086a2acc2dd90630c421ed4302449b8d0a126c20a441788de279c20b8423077e10641c98381214a06e428b9063018602ec0d9846f0c2a1a5c32290bd094613741fd885b0da9105e85281b30d1a105c25245d789fe3d2c2eb50bd9d5200542a750af8b860e4c20f50a58a3614648528423217a42ba85fd0630be217b40da84a2a17b108c85f85f10d1a407c2df85c3217a153a85fc68d215a128c20984eaa17b14643f750bb8a7e150c1c990b4a173056401144618c3a0f1684c84610a9e0f1427150b7874a0ec45764619898a23d2230c4610c3204e2813c3c5204d42d65a38419083e0f2c0d990b39eca153a858c3a50756311a36ac3b107562b9a275c1ab03661b5427550af877e1c2220ac1ad082a13aa856c4a1093e06cc346841ea157146c28c90a9956a133c48450a78a32146c4f850a5898a2422261c4c31569428e2628aa0a1430f042a7509f8832106c34681b3094d3d1e20c841b0d0e3d1a84ec4e309ca1a1c7a74ee782be3b9a84dc507103140168028418a1331904322854ea12f02ec20f50958a36147428c8aaaa127147c28e8519077e2a32848d0350aea157c20f508f85ce293a846c55d0c32153a845c03d1e594226021848b1d51421e01d8f2ca10b1d7428145838a3e146c04085830779420628f851b2101420e0c18f48876b147c28d857f0769) (ReplayFast.packedGroup 6 0x41aa3ecc7d519f20e9467d47d587520ec41d78e8a808f011c69247cf866229023dacd391d1205a46c8464983d2079c324832286d30da441a45e98d4a17a2371c22b0aed0e4e10c83928d7b185c161416f8d7a1b8c0b747b18d5a3bda3cdc2e305de1e5234ec2750f35166e1988f1e8a9713cc0e3869d2005151e352826d0ba915062a387b10a81151e25885418a82166c2a384cb099e209a2a3c59b0faa13243ec4541903a152c2a3854109961f3a3d8c4b90fa91e860d886968f3f15547ef479d8c2e0afa39dc1530635115628e851b08a91c3e2aa870e8e6b1cec39a476f80561dba3c8c57f0edf154c56281ee8ed31ac41b84765892610023adc66b0c151c8626a8fb08dd707647c146d58f861fc2069c1d91dc9018e2e8806301a5166e30a901e8227044c375456b818a1e42229cd8f1b2a13546c9441785ea0dc21bac2f50c2e0b040d183748703114c39086b506be166c36a8ea10ace0e0434b86af1e7d0e0635a84170b261ad420b8863070215aa20bc783082e393a2b5c56b1ef23dbc122473b866e034239ac0d1127a28d2390c0750af6114c75f8f590f3e3c6436bc1db06e91b5622980531eb22dac13080b900e9114e22980748d8b3f1c200461f8586159e2b3861f1f6506664e581991381114e229855f0af1114e229843b1d7d1afe0298f7c8d3314e4226445380a6114c4af835903b6407461a8fef0fa23afa229c05307021abc35a85e30abe3afc7d980bb08a6162434c46b58b76281a34cc6af203a285c7f780e520d614ec0d385f909b10f1e28383c68ceb25a44cb826d130516162c285870d2d197e2f8860a8bf716142c588d88b6b16d42fd82d3059a28f231bc4c1155918d62f8846a8c4f185482543cd817e0f32311c5ff0a9d183e0a183508bf7235c16488ee8bcb275c77789fa8ba70ce453445b59456239416f8a5c8aaf185c162453b8c2a128a134c965141609a453c42678a76099c132885e8a77282c138885686d30da429d826704ca218229dc85904e2283a1e6c3cd0e1114d605c826088a702ec2dd843d0e110196319814d08a50186030883300ca20a2030c06300c22232147c28f048d136e24284da8a5b10344ad4399881a0e6208ac0090229136e2f884db08d5145e1018260825f04bc35f85b482e7052c198817288a7071c279852b0ed2114a275c24b18090346495893d128624e2058c7330e5e10bc2d880b11e4a02c421787330e621b5c3b580d10ba602442cc83fe89b3148c79944d78a7e15e222fcf9d08b2279a0acc15908be139224dceab025111b601d907888c30094565821d16f111263598370888f1acc77b4199865e0662203c23f0112410210cc2170432330a1c9ca7f1bd50dee079907681eb099407a42978ae2153a0c3c187160d098e0f3826284fb2e9c225813a84d7185c1604251881a3afa11dc0cb012908e62a98ac520a907de76386fc83db2f8c0f68c17047208ec34a868303ee09ac1288b2b17c607b460b823906ba09b44e182d3116509ae1af83591dc209ac2b98ea6847300941ad835d06be0d644cf89bb04720abc120823f180e151456c426b86ba0d7c70082d51fe507de34a868306be0d644af8b2b107907b611d8be306b60d7c1ac827d1e162ea40f6895f20a620f20f6c35b17c608ec630827d175209440fb826504d609b41af82410a8a0d7411f801d052e301c2be81b9034e08b45c480df03da210c13d884083ef09445f1827d175200940dc81a706ba0d7c1ac89bb03ee255c1bd8ee1045a037a1bdc3590476318413e802504a20d744dd81f706b6271c1af82410a8a08fc00e8297180e09ec2be81ed171109f65f1823904a30d741af899b06b626747c98c0704f6266211dcbe306b60d7c1ac823b16e608e44cf899d064e2662008c01d0022048a11dc251185d08e6012824b179503d616881f71bd5011e62a8d0302d63482022cba501ea01140238c5f07ba320429283e9191a04c463a840707ea326c5fc85cd13b904c62918525072503d60238c5f008a0fd40238c5f008a0fa4024c6930d02178a023c04709d62bf2023c555006e0114292849b07ae036c22085df1902172c5fc8c9b0afe16743c686ff03de07e41098b4b17810116599804518be01242aa802f0472084c02380f50aee04c411c40f5818e2ccc0dd81a90b9603d464d85df01c903d61bb838d0e82320436987651f962f52023c52501ea011c22040f58936317a023c5cb18be2ccc2ef8c9b08020ddc3b2873b17aa1e1c76a40458a4a011c57e82391d7e31d4109803d008a03d464683e7047641245fc8071042a01445e0423b8472084c2bb81318ac22fe410a8bc081eb2ccc64081bb0352108c20380f501ca149442340f5819e2fe2022c04715fa2ccc0178239007a149475f8c7506f2084c0ee852107661d941ed83d117aa326c646807b0aa616041bd8ed90892172c76a87850f161c2c368823b012a0264063814b0bf601c443280450c6e135c26c846104fa04c422380f50edd11263b28bd507b6326c2c08553166601ec0238afd005e08e41e88c8d0a4a3afc63a83790426077429185210aee219c29e853f0aae158406383cf1782025400e804b0d9211b436284d70a761124649437b80f6149437e86f90da21e1c04a8ed5018e3f3211ccb330472317c1bd8c8107b6326c82a86f90f0e1d945ea85810aa60f442ce8c8d0b9a)) (q (ReplayFast.packedGroup 6 0x14841a8835509962ac236dc3a9159d19b62b0862f1ee9031618380c4874726c456783a31719179e1d08b8c89f70e845c944f58c5e13be2918f9c88cf162c33485ac888b1114567821515a5111610e822316e910b61d483a515ed0da655884cb120d0d5629284b1071e2a5a1a2cffb1e0e1e7a134c36904cf219c5fa41fd83fa1e7a0c6c3450a4210b40c68681035209a4775893f04ce111427a85230a4a15c41aa839508ce0b7c60d84ad874230821a2c609085a13bc2ff8345085a063429086da84d318bc2f34267895a084c134866d087e13ec0fa81bb0d260984216818d0d0206a42908eeb127e099c5ef82dd06a909a625681f5042610b40c6869303761a040d485210af618bc1aa8eeb04c209a2344c62f0af509a649f826905ba2f7a256c213095a13ec34487038c462ec45ba822117551a2610984ad0cda10fc03a466d89de1a042d586930bc512b60c681270959179e29184b689f718bc304862f09ad13d67d1837f095b119c29184b70c5e11dc5a78149159111de0a0814315c1119e216818d0e051116216818d0a42245c4c684f3131510b623885e7031a10b462c8483024e2da2216c5e708fe3e8c5b44355831a14845248a4709e624ba1a2c52306a906360c6844508ee10b42f3847f16d1063623b8445031a119c2778345085a26cc4e984ad18560b7c45844ad8a4627b4256862f13ed13be22284ef09ea11dc4fc44ef8d1211de22284ef08ee148c29089ea88ef12a4222c9e30a46277c25a88ac831b148423b818d088a27a427889e0888b13ec27789f2831b0634216c5230a4227b44f8844513c50636216847709da06a40d8818d08ce063c61e8c890d120f5c1f78a030c9e27e2216c47709da06c47c5842d0d1219b44f146898a4227c2336c52509ea2a5c2148878885b149433684ef09e22a2c216886e8cdb1484292866d085a2a1a336c86b09f621d223bc4ed035206c40c68467031e3e2c34486810a4a19b41f783e30b560fd4433852118f6314c64484d508ee27823f8c5a70a9d153649984f9149d1336266854d0a92150c3f847f583ca18bc11746a38d461752266c7f5099a1f023fec1af034e411202dc05b16b91fe625e89908fb7075c05385110fb6062a121c08d0b2a090a3fbc0c300451fce225841d12b51f6602987d88fcf032c01581f7197118e60588b0d0be618e435587bb0cd90006000800902311b8e2b081e50c563ae483185930a9d188e2b086e28ac7158c7f445418a82188a3f2c5411eb911b62a0846c852f150414b44138a82104a1e2c54107891f862a090988fbf1504846415d8a8205723eec5411ff11f6e2a08f368c27150430947d78a823bfa3e9c54120dd1f2e2a0906a861f150418741578a82055a3e3c5411e711f162a08b46829f15040a740a98a8202a2263c541098d1ef62a08f048f77150471547b98a823c6a3bbc5410eed1ede2a08ef48c73150431c47af8a823ab2099c54102651e862a08ea48f07150474f40238a82008a2a7c5410a9d1cd62a08eb90b26104a395c1af0f41155e0f481e50aad151e2d985468e270d8439a4219842a0862308c523217d07e601b81f8851b153414642638c22098a20bc6b1082d11865ab84608d4b18f480743cd8b7e0f32350c10f16cd19260878bf2885f043c6284357821e2bd2193c10f19150c8e0878bbc863f043c607431d821e309218dc10f17310c360878b288617043c6474309821e31e215bc10f190d0ad60878c688567150412480ad1ae90a3630d828c84f714fc81642638a7e40820f9c3271285074605d8708839f1cac40082d305aa1f5a0e4c1e903ca0bdc3ce419f821e30ea0afc8f7101607343e6412f80622eb2062c5eb0e2607ca058c7ef0a9a15242a187c2815b19240f281e7150a192406280ad0f5e1102056c649025e02b480a831b039210b43d787bc815b192405690150f6d02b6217864903d207940f3886304b61a3434381ad1ece0c8c05687e10fbe02c43ee40ad8c9202b4431868d1ece079c0f2825b034a1a1c349867f0f060d7c0af87fb1f06258a0afc649025e02b40af84cb0f99057e0f488630d0e079c0f2825b035a0c8c0d28f8302be21143e3415f83d2057c058880882bf07a426687cb016309ec2dc8e14815b04bc0e880c70a32192406281e503ce1a9c0af81cf04ee098c18e88550162218c12d868d0b5e02b47b3819f0ff9098e324815f039e09dc0f481e71c2a0c1c70241cf8f5e1fca0afc649025e057c0f481e503ce218c3c1825b0d0e40fc40341c9818a07940f387831029057e35381d1018a07a413b81c90ef62154058880302be203c27984f10fb60c7c40b40b189da09dc05841c9864a098c3f3412f8c920314408842f0fca1ebc41185b10a3e07a40f281e7202a218c12d87bb06361a3433f8687015a06b40d28f6706461ffc4028357033e202c1b98f83064a1f4c41287f903921a8415b827b1c0e0c34097419f86ae07a40f281e704ee1a940e78e151c0a37b4184830b05660ad40cf47af83ca079c3c1442f8c9207940f38783085d171e82f8346885f150c109857686371924062842f06361eea217c649018a10dc2178810863b1ebc3bd831b88561ee2131c1e903ce0c6c18e81ad0d0e098a062c0c50b8e098a324c7f709961f120afc15f0c9120662b0822b1e2d1f6601e80708fab1f643ea83ab19f9204e2a086430c8e) (q (ReplayFast.packedGroup 6 0x6ee44c889b095222720dbc5cd10150616022858f0e6904c600580050129012602281e50ca619742d48f130a9d011610783ab041e0e841078131009201142928ebf18d606ec0db8b2307d631dc0c283768377083c024804508e606ea0c2c1310a4a3afc0c287410dfe3b645c942ff866e1cda153cedb1dad0a8625884cb11a1083e1078049008a288462c8131030a148c2928ebf1892126438d88d0841f012402281a9026106ee5108c6e836f01241f68044826306dc1078131037610b457741b7809201141d483b1036e04c44e442798b4e178a107c801036d06ee02483e5008906de0988aef075e31220d4c48f06fd061627a8184831b18bc1814185831a01240228525030a123c60d81a91d7e12b20d4c3af15c106160c68185180206a42f98049008a182c335820e835301240228523088906160c6818505420a7c5c1862f009201142918b3b092612da0c2c279030a2be40c282a3031a2e0c0c282a300920114335862f0c0e06dc17f8b0b0c5e06ec29181a9159e05045bd80df019620bc41684b3106106de024804520c2123c5c683ed07562e6a0c2c18d009201140db8185169e19ac830862f091e181c5ad82a705ff08b426b42a7875e2b2210fc00f1ea506160248185008906de5aa818d182a01240228523092618bc25b418d80920114510818d058e06dc291868f0a4a0e5c10f835505fe0a941538185187a0b0c24c839d18650bfe024804514420e5c0c6821f06aa0aa4291852505fe0e745b4849916c1087e292821f042e2e7c56784991d7e2e4a1cbc18d05ba0b8c16386810a4606a477588e886ab2e7c24c89b0831b0634024804514420b1c0db85230d1e0d5416082c30be60e5c08582a9041e2e7c4d8866b02861264305889b091e08ac1d143978092011429183971676111624984aa872f148c29282c70d1e06dc1aa82c3073a0b042f98049008a288429082a5072e1114305849316d22d8424c89911326263c2a585111231111602480451442148c335820f186630f424984990ff226221cbc2a50a461494163868f036e0d54161839d05820124022822b072e19ac57183a918650e5e2f98049008a182c249848f10022d821aac18d0a46149415382ff073a20641aa8b6107522b221aac18d054e0bfc40c82a90db626c217fcb3f05522dd20c6c2c7009201140db868f03ea0b0c17f820f0cd60d54154829b169217cc3058293091e00645ad818d07422d821aac2c70d1e06dc0fa82c305fe083c02480450cd62cec14e8b7f0be60a4c00c860b091e2e340c684fa85ff0b1c34781b703ea0b0c153c2c7009201143b1818515262dfc14c8b8684d31d0c37782fe84cf153427e84f11261083e1078267169e0a945aa426785520aac60a420f97062cec1538b8683630abc14d837a831b148c29283968093148c7ce8049036215b4403857300ea285c3f88b2e80930124277818d026206c42b68573100e180c1078beb08ee10b2107c1bb0d26098434081a909ea3bac29184450f7e1fc4597883c83631a040d484f51dd60124098818d0a46083c134821303622f7c133806b1f3a180c40280a706a9099e292844104cd06c6134820f009204c4277821309ea063430181b10bce30841d083a518360fa461345e78d0206a427a8eeb03761a4c130867500720d5627a868f036e0b0c0c6860f06aa12542f34675814e26921aac52106a9179e27a868f036e0b0c0c684ed092e1d8c2f3460f831a14845478b250042006403787db06a9179e30785e71725183e27a868f036e0b0c0c6846f101106c60c6868f09ea1a0410981a91dd606dc161846f0a4619d4307881503623f3c3b18809901e31244048c0c901f148c1d08bb718163164157829b0932289a0d8c18d0c0613b40d481b10a42203a1a2c55505520d1240ac18d09ea1a0430181a91dd613b40d88521092a203e0c5835586a2050c5b0852106a20d5426582df0e070b3452d460f831a180c27681a9036214845c983a1171a12540c5860f167519d627a8c21170613d458b81b10352063430184ed0a4214941d083a51836309c1f38495088230b40c58b4f018e154c1a88355021a3af2134c20f009206ec34982610d0206a427a8eeb02620634292857b0c0609a422080db100a19d4381821b042a2e0a33ac8950a46148433a84f10962263a402c4f50d1e06dc161818d08de2f7c5d58b7b042e201424a876317ce2f6c404c55505360d12402c4f517be13b40d481b10a42062c3078b4484d31a040d484f51dd6257c5f583a517e9083e02481bb0d26098434081a909ea3bac098818d0a4a08bc2bd8603041e039c134420f8d0206a427a8eeb12be11dc5f54049826213d40c681bb0a4214940fa8561009208ac402820f0aea11043018eaf06a211dc61081491571083e291806d8ae63e72024c56103ea0794098818d0aee3c742e58603100e104c3f8857d009210fc107806d08ee2022405c2230edd202627a8c21157231dc4d882250edd11de27a81a9031a13b40d88521100212541f4818b06a20ea423b8ac8841f13d40c684ed0d2606ec0db85230d1e148400780130716083c1068b150582393c11e88d2809315842bb81e51e3a201c3f88048900b04c40fa842d1009201e300818c900b31ac1d88ab8900700ec091480187520e84574471b899629321aac5210e360d54265854c8fff15842bb43558a46) (ReplayFast.packedGroup 6 0x34b46998d350aa6126426a81d503dd025603e8033012a3a0c74280ef02d209a4812409580fa00cc0ee85530afe415437b86fd0e861b441dd809902d239bc6fd8e81009615641be407986fe123c75f88171d7e01e41d28e6880f3000c1bf846f1d7e01e424483a51b9e39b47378d2d006603bc03e80cf012a09a4364407980063afc1fa83a51b9e39c401985cd0f21000e1bf8ebf071e084c116822b03ee000c0d48131092a01e20d4c3e907ca0f9c1e884951b06350c0d48d0483ab1fb437b4131892a3612066ce7d07a239da03cc3a51b01000e1bf84950005001604f8782800707dc1c7822b04260dfc2378ebf000a108c1f483e507ce0f440018d511a9234fc6a58d011aa615fc2448d4f0932135457287ed0fd61d543a986c90f0a1b0435d8ed70676113c1378130800707740018d9b1ab636a46d58d0d009615642a99055005e1bdc37d845d0e02093c126820105621adc5b184891b4e126403c83910812051c06681650a520d940ea400388de06a46858d131a2a12242a98d110932000a0d4c46f0352154c6da8da3091236cc24c87ea835301f401781ef0dee1bf437c87010e861b443c38731013214cc2bf8ed70776168413784f9035114ce377874308de36d46d184891b66126426a86988353368419d8d5e82b31b342978532800b07dc1c7822b04260dfc237833d02b21eec6ae8d4d1b5a012c2ac8499035236bc00283f507b6343c6d2802f09aa1fac0f786f70e861bbc34cc69915c91fae26a852f0a622b9438c844c800b36bc6d68db10aa61fac1ee8da5000713543f686f703de000c00283bb0e32113a3f6c7430dde0eec005844e8fd736c42a983ff1a1e00bc22e82490496203c6b247bb874a0562366c0cf005e1b343984533819e01f4299873082b30cf40ac838f007a3afc6ce88230a4f15cc4334159871e3afc034852702b20cf41bf8fef1b3a01a4115822d007a36b425084991fde35347ce8f850c061af43dd871b054a07a46c887db069d1eee51c88d105a6289a0acc3f3013e0f741bf803d067a36946d78d9d1b5a126426a87bb02b2139401181ab09421faa3ddc9eb0fda1e842504527871e08ac1168ebf06fe1224247882707ba1eec0d584e5074a36846cf8d9b0a4e13544f8482786fe12241c7822b045a3afc7f787bb894220847ce4355845608b416182bd0cfa1a14346855d0c362c342fb87bb06a920862b98f850d7a16d425f842705be056a398c02f01e107de75f837f03ee1cc4410481b813e008a398c4950e6107de1c7881b018e084c1bf83e907ce0f4424a8d411a0635dc6b8802f03ee4152412c6150271206e1bf838f0426206c41083d107ce0fa422085cb092a35046818d771ae215fc11c482380de3e7402784a0904312546b9481f8afe2a9a40ec12d009a01ba40dc38f10ce15cc21180b11d7e00f4766881b04f219f4723481b90ce02c42b986e31f39205e1d28e1a90270a34516438f80ea3df400d87b706fe053c10f8f7d1d7e013c39a8f9d06fe3afc3db8f7d00360144026838f009e1cd4317905b102e204c4af48179aaa35bc6a08cb71ad109e62db8278902715b439bc6af0e6e178c2d384128e6f18043dc4731874a35ba1b4c369097212c44438911066e23b21b4c7310e6e0cdc1b4473791d2132c53d47319172220a34fcdd31c3e08546fc438f825a40bc130435390263afc7be804f0e6a01d47be80510f6e3afc1a984b9096223d444e838f1bc238ca1a9cf7d1f3a014402687b70e6e24044c8894915622a343bd8a7b0d3e0ba41a987310ed636f4556812d143209943178e1e8e6f132c441889b120e13f439b88e90ef718bc82d47378e6e1dec40ac21b044236ea409cf7d00361edc1bf814f00e9203e7e38f890ead1d0625f889504ca09cc2128a12864b0c9438984bf1b921d02213c80f084e2942407ca450862290a405c90d09722ab2404c591079d201e1ff863d079d20166f48de70c9e376a17ec9ef096227e208bc07d02d200b404c82fd022d20063f084e88f6f1edc03a47f986b6204c1cb40f591da238c44e80f511851efe25c84cb1432298c4c880f514f51ede7be801b007a014400c843f205e1f941bf8ebf009e15ec4bf80dd07ca0fa402684950c5e180c82d895f0f5e0d2427a834e8f5f0644023878190f612e44904741947612c451c471b8e360aa414d8d7a8e3736141518e4a8b7734646eb81691a8501c62dd803d0e360f4421d8421018601c22ddc5bb205d1cd67b2897f0af1143e287837e8477009c11d443d887a3aca38dd0971e451bb63768431084e20e484b89848ddb265441d8425212e261a371c7df20251b6e22b90268d2f177c65e405580b201540de412b82561a4e0ba81bc8d1f124c49a439d80760e72045c08b0379016e246865e808b011402d4681808a1b8a2b1c0450ac519ae02287348b0b01142c2449b808a126a203c045080d183e0228b508bef01144b145e7808a41a22a6c04520c5152e0228e9a8a4b0114836412b808a04aa291c045163514860228b9c89f701142fb44f5808a3dca263c045098d0416022810489df011437644d7808a1e02259c0451de112b602287b688ef011475c4445808a3b12216c0451dc50e8e02287ae873b01147584397808a1a5a0dec04503790d5602285e312c5053e0eb814e841f23b425488e8837706ec107898d096a2622107c4c112c1))))) (q (q (q (ReplayFast.packedGroup 6 0x161c1aac6430a9d077e00781de86a7136430e854e8683083c192c8ad14e612d453b420f841e13042578a7a82bb1f840ae84e8864316441cb43178716008a189c58b0a9d0af618b81bc851b33741d78e5884f3069c0dc80e6847f050467542059b1211fc74241f783ea00940de81330a95077e00c87dc83bb021c0ee8f488237046c0ef8f5883d7177c31141df8456000c1c0807083bb021c26b817b00b2131a0ecc613095904b632e854c822f11241b886b10ae9006e029885a801b03ec0114003807a0dfc001810b0712003400d812d023601a408b8489091e076405887da83b315c441286031f0a15cc085834f0f5e050c0ec88a882af15c4058841306b6055c3238185064107662dc853503b20b7c7fe41d9a06226d20eac2df0592229a0adc4bf084e0b7c0ad88b2835340cc4da41178006006c096811b07e6027c05383dd07d23e142b88573022e084c00682c707120dfc237803d0912180c3128abf027202c43c181f70fae03ac0f581df05520ac44d589ae83433e844d9411b803604b42b98117042600341c4800306fe00f4766806f0a4e046c1f480ab02c21bac0d08019016219d42dc87e4834311bc7208dc50aa60aa413c8b0282370dfc00d812d0a4e00f4037804d0ae215cc08b8213001a0e240018441091e02c423781a107fe046c1ac85b90826164423b41a188de123c08d85b904c2269208dc11b026f0aa46e2412d822e00341638389035204b409b81a108920814766817e834300f416383e903a904de09683e90352006c00682c7088e28b41ae84cd061e0d52096c1a9022e0034163838903ba04b422482051d9a069409b81a118060d0430341a1801a0b1c00d8117035215bc058812d0d6604dc3dc85e307a2153c10281d90892165c31d8647069904de0d4800d058e04b410281a10712045c0ee8ecd0d660dfc1ac8545091e3ba41e783ff0bb61532096c389001a045c0d481dd007a20741c4800d0036045c0d481dd016215bc163803d025a0f941e885db1d9a01bc516804f026e0af414686850a9e165c11f83130c710ac65758f8c825b0e240068117035207741584099825a0262158c2c7007a075676681d514590776163843f088e3fbc51681dd058506a61c481a9001a0b1c516813b1f39046e7208dc51c7e348c82a816902361bf213cc0ef091238f211ccf210ae906a62ba81a91e41073e0ae84e68353003416383590a7a045c28786ad20ea3bdc775852108823b340bf8806822f045c2d581cf0aea15740d48ebf016200f47668e46839f045c301837e822f06a41ed83f107ea0f9c00d800d0712000c1bf846f039e08e481c8f5b0b5a15d42c5852704ba26946e28e3f1c72348c15481168473003400d81a9039e02c401e857304d20b1c7668812839f02c41ac81cf0bba17642a68268839f0d6481c8dfd1eb611dc2ba41a98036003416381a91f0a111c77b81db06de15d43328f5a83530fd41f38fef00360fc400682c70712000c0858ebf06fe08e40d4854303d215d415e85ab039d06a61fa83e71fde006c1f8800d058e0e24001810b1d7e0dfc0d481cf058604c42ae861b0fe106a61c4801b007a0dfc75f8003021600341f383f507e208e42d585a9035108e67f782c70d7a073c2d480b1047109360d381b901c908e651685710825073e11c85490b5a15cc0e7880d0f9a0b6c3fd42399fde30d40a7824d058e28b41a7897f0ae637f42d685450b160c8414883251b9208e2134c56f0fe109367f782c7104228b211cc7b51239025654182d105ba1094511401b849a00341638075049e3df475f804f0e6a006c3db8389000600f404a855d0ef208e2126c00d058e01d4126824fa0b6111c2bd424d801a0b1c1c4803d0f6e3df400d80950aba1de41bf814f1d7e013c39a876d0c060da41a942398eda15b40f541f78fc2138a0f5c14302b6240c258880a83bf20146f38de31bca376c26a816b129907560588133058607540eec67d0d1a178a08dc02d0dc21b4408d41178286045a0eac131009e01ba0d4c5751f3a150c3718f651fde3b320c6cfab03d504c635e82c30aba15d203cc7410dd90036006822d00f201d2096d0290852276a04cd00d109501e6006822d1efa01343db807901ca076c0c64079801a08b4344800d045a1edc1fa862f0af2156c2d18302801b003410987b71d7e0e2403c83a50d3d02561bf85790e6e15da03ccdcf1bea085470d400d8712000c085837f08de3afc01e800d07ba0f441ec848900f2025404c80cd025a04c431586030c4a149c3f48ef7082601a47f78c350fb60f242c8802305860d3c0848321052104c62ba87e90a9e09e43558606825b18042f6849f1f3903360f387570b2a297c7c484131dd23f1c2ba81ad025902661ed83d907a20f741d9810b1bf203346988e1f1cd6374c73f8e7b0096156401681690aa603bc143845d0e36092c2f98a5f1c1902561bf84891d7e157424f85711f3901e675f8f7d009e1cd404d400d80060dfc2378ebf00f2123c24480951bf239ac6e98e731cfa39ec0ef804b06f200cc26a849901de113c3b386ff001a01f469883f5203639fa04ac3e907ce025470e8e691ba237dc0668e751a5e39e4019804b0ab205a424c80ef0aa6415422e8ebd0dee09bc37782390a72114204ac10b012a373c6eb85bb1a3237646ea84d5005a01f424c87ed2049025601980951a6e) (ReplayFast.packedGroup 6 0x3d2149c30f0b920a4a104c07901ba0bd431682fb06b20dcc81e8467097e082454242c5895e0a441ae8a9d08ee18ac2a686530c150a4e4678a4b146e0c3c3cc85d0852312bc03a807905ea285c14882d10c5618942098cbd08760bcc7b281b505250a4625782f505a2180c2d64103a09e17cc08180ff0b420a42149c4151ef612142008321079d093e16588e6841f1e6c1668976812b25fc20a81ab0be210ac32f4079895201e417a80750b1a416c2bd407985ea01e4270809500ea3fbc16e82c7070212ec2bb846b0a7e15842a186bd05250256270838100f21644181852705f60d743148631064213841c08ba7012a0bd41278f79041d093e1c08f6d12bd0256270838100f21644293858905ea02c42bd861305f601d47f7835d1ef212ec54e80950aee12cc80b8561058901e6254858d049e0bd403a807909c20e048179096812b2a7465e909680f301d404a80791ef20e047f782f5095e25fc168820f8806083a03cc381018e0bd403c409580ea3fbc2c682f50c6e083404a895b0c3d18de2c683ab1c31187670c84811ad117266df8d69054638422c6c2f50d1112fe2e4854c8643163419042c59d860b12235c5770ac204c4051896c80f32a742bb85610a6a01e2215c6a508d5005e2dc801712bd025625f8095085504de09b8d728a4f12a41fe8075095e0bd430e81db0d62149c1b9461d8b4601d47f784af09c20e044bf82f5153a14d444a84b10996226c32d88e88b470bd43ff44e1841a0bd465e442b8b6a168c215861c89bf03f440144af85ea15ea13ac6b10c2e09d2254c6bf00e10b6616c88ca888f00dc34c440992fe0bca1a0c44706a50c967448d3d02ce36ba174c39708123bec27084df08010b5e16b864284bf00dc12f41bb83760c3a168c53d0aed083e1078324849f093c03a41bb868206ec54182e905a212a447042d78d6626ec16b88a8841f11bc10781bb04e612bc4ea890c895f12bc31b432591fa0c9413981ba85d700c41754699805e00cc684466580a6328a2d1c89712e20b4c4bc430f861e168c52c82d71159196e13288c08c4f1f1420f461b8f7a098212fc0311a2d08267c78051041202e412f42f5817a01d213ac2f520b1077639181dc80c709d40314269816209a22ddc0b10eed0d862dd83608bfb191436d407180e2000a19cc1350c4d018e21a806282270ce4089436b84ee0daa16ec2dd0f91100e1fe83cf0a0e100a160c2c1206e04ca2fdcce50446374a2f6d0370fad174e1d48e5c8b7b179c251436f86de16de2db88d50592238a2dbc2d305be28a22a4c103037903d63df85b7097a03d2187c30f1131150e2a485430536394c1d08e568a9315241d583a5053639422ddc025042e086c5bc45a385d2168a2dbc32503761efc2d1c2d111bd164673083a11cd50d861b080248abb01cc029855c8aaf23b425c8a7a89f71f3c51741f383e6174a21fc7a1094510f626584bd115902f605e8f3e872b256c2af813b0729102606e80d7037902f62b980bc86a70d4c1cb405583ea00940288f3b00a90e4e4db8699135d02f605e895c86670ccc81589d8843308646df8cb1043a36da10cc3930432088c1108cba86c32f7410a8b80841b16442dd40a38d3e20542d1409d813a028c01140bd9e7e10fc3578213017a083421e836112b6082a1b0c213017a083435785e30b6e10247c385570f9610f430b82c50bfa27341b04409842602f410686af0bc61ad41b0c20b0179083630b86af06ba177c2ec8585041a038c7c383f507c6155c3e584fb058a1fcc3ea420d8d5e185c1ae85850bb2177c2b68f79142e1f2c2f684fb137e3f243d2820d203a415a19ac1550669082e5d382f2817b082c109861b041602f47f8420b8d5e02f47f2862f1ded02f679f80bd029f180c80540bd9e7e10fc10980bd0cb6053c359836120161b3420483491be2385c10a8dca817b1abc0f2820b0f4a16f476f85fb0bda02f232dc21306c20bea204c40909961992179c65b05e622c20a7c14f20151b3635786cd0fde22c41798615085a15b420946cd8d5e196c30a842d0c0215b43e146b385d20b44453414f816210fc0a746ad8662271a34cc33712390bce32d82f28ccb3a5c4fc4409916e0cdc43d4335835e1cac0a9840886670cd419989288cb712c426588ae8b8f171c1a7465781c20b0a323cdb919bd190e4ab888d05a62552291c1ab011e04ca0c3c18700fd136629184d88c7323e447d84f111fd187644e897d05a625d2187c97b05a625ca070c30f01c1186e35983011ded0bae01a8d0085bb1e6c17582dd05ca23c2175c79505de0bac46645ed8c261fe22ddce33074238ba2d1cdc51bda085c70f45a186b606f22c8c3ab074a38b22aecf791c8d15261d283ab1bb9150e7cf8dde8a6738941d78cc48a5338a4712839f1c4d04e609c81b30e11091612183fa817b0914833856101790dc61b8822e8a4f0d6482d86b10c5216142d6865b0a4215da287c6570bed13a612b822e89b302d405444d792a213f4278894a820b11b403f81048933190c323829688a3157c7b2435586b60e5c2168354888f1a440da84a4880f050467442bd857a101a214c4b111d1109e2c285ac8813161432541df83be14921ffcfd10b590e3e7678f4087130f0c384437d834e06e406f437983ae062a1b8c5610a95077e34283150581005e00b81de86df28ec38188ec86d3)) (q (ReplayFast.packedGroup 6 0x4479f80051d7e3fbc2044011a016005c79f80a71f0a2afc06a80171e7e08ac30083610c06024411680a70c4a004403f80d9000a3afc7c280bd02ae03d45c785290352150c504401181b2035400b8f8500d201ac05e80112076049c1ce84df0bda0084301849306be1a2c07280d1039e30fc6098c3917c2099c17a82c8800b005c79f806900d602ec00f809101b21894002801d0042041421f84dd0176075c20f4005803e005c058800483af16e410640e5812201fc0c08f96803f02ec00b8f3f186a3fbc12680e503ae007c01086250c560b8c0e8854d06420a5a171c02105c61f1200fc01700d601a400f83c38162008a00fcfef1e7e007c1e68bc50786184c26e83fd07f624b425144d79c321c3c6df420984123c5225fc0bd09ae0b4c45988a3097e22aa26bc9c3137a266c25fc5470e8a3cc2025c559009506360b4818c896f07642ba43998abe0e6212ac573096d077612a81dc8977268c7d644b59e1a1022257cef91d3a075c26c8c94885702f4215810d03fd129e4e98fed13e911ae4d489d904da27f2225c6a51eb62002215c44b123d099e133842a83ff02f47ff404b8496012c0ff445d817a3c9a0c7c513031d116e2a9898120a9112e48d8926885b26844f2405d83ca0174011439386660e4a039c6850cf601ca164c42d05922412216ca67126e13e4532442b940a295c1368a4088533f0406f435392460d4a1cdc39b1c5d109600e845b087d106e2dc8517134906fe0df884e880716e44d2835f072d06fe7a689fa833306644fb418b837e062c0e042db8b0a0b6a0bbc17702450e6e2408d7284fb146428e851f1519089e13e82270bf50e26170897e825300fc094436986d2192a19ac129177e0cd20bac1750d790a6614d8e5884170a6410543618162186a0f4c493202105462c78150801b07a4006431383ce0c4a082c02102090d56330850e83ef07940fb412b807e04aa062c29f01890d4e4fc89f109f224921a1c9d91da227f21a0c9a910a209bc4fe42e1835606cc170418d805e0632192c5890b590b961728324866b03dc253432f8b7209744d24277909609664fa827713a5054612c9008811f0544047432d8e12106c2e1839a861f095c76940c3883a112c06142e585ca1ed2181c22d002d05f60be817709dd0bee0098f5485db012c17642f58862135a177c023017e0e22176c24b08b907ce0f98fba85d30ba41d78cc885d3331c1d48e2c85cf1e8c220404582f60112172c16b02da343a159c6530cba17da12dc2b304b50b7616e832d14d90b8e2f885f30c024142061c41b0832030c2b241f38f46256c2dd8fc504b503461ac835b05c6034438981f285c71c4c27d80d0817f02fc3fb42e1811e1e8216fc67d0d0a1a341a942dd929e0cbc49d42db8ac6153a104c209059a0b9c4e2429985320a945be42d9868621a42a742d5933e0b544cd408b8112022a15ed00905790b3e07d860e84172e0414f8bfe8413229c45a82cf114905d60d98522823f05d4104811f11d9082617382df150105d63ca8a3b05da235208fc2e1121d011608f8175008a008a04ac20b04120252168c22f00c10b2e2ab84cb08510a862db82a1099612c416488e0858b11442a787df0b79093e12785d319bd082e1058094844f08841138cb482f32e9c0bc42bf857e330a103c493040e11da10cc219147d0afe1d78e18852b12543b242938abe1082148c1e70cd6061213ecdc51996089470f4273814a206a132c5210a9d08660a481431949083e2c7859308ed05e60bc84a48417082c45082cf1125082e173820e830b18ac31284ad0a9a182a030c95d03420184179900b090a3b040c2820b0431081e2f786550c1501860308f3e830b3b04750849f094215a40bc4061840e18ac31282650b9602f42b680b100c232c46748add05e6402c0d08413067215f42168585030a0c843968ceb197e338c6688553054616746548785091a1d0c3908ce684cb081c2bb85610abe2574179900b082a1224323824f875e0e846704207816218ac31282f3201606841058601067209f4767813b040e1ef439683550aed082e10582e30596229a105c88d059a255207ac0f5052908263cd82e5049d06ee31c84b5153e13c454c407193ea10944ee4017895212bc03a877b00e201d406d80bd203a005c029820c81ff02f40dd895e812b1e5404a879512d60b6c4484079911e01e4462826511dd03d607f854880f309cc45d4071a0163cfc03c807501ae01c417a80f520b602c410486011032186c4af420980e20e0410540f59e7e01d403882f501ea1b5c40c82091f7a3f0a104c07500e206ee2dc853481eb01c41c080f4812b0bbc16c40738b0a194c2d640719ef206ec04a803b00e6013c02984bb0252200c50b807500f20bd4257897f00e20b4421d86010c0618ac2098625205e08245f4836112b1082606b80dd009e13d4277833505d106ee04a84bb100601e403a80dd007601cc50b81bb06b213bc0bb83730cfa1ac42ae41bb812a00ec039805301eb082c17d4095895201d403c8a170876025414884af05ea163482d80f51d7e0b44315902f0aee14fc305820908ee0d040dd8bdc8413195431e8809080103d625d82f506ba185c315902f08ee188c2a682bf0c1618fc14a40958b320a44257807500f2108c17a84bb07aa10ec162904f0412416c149861d153a1a5c40c80950a6a) (q (ReplayFast.packedGroup 6 0xd6c1af818b048e092c4ce80dd1f262c641838b1281bb0d6c1af8025049626741ac899f0aa200c411a812f170a0cac06e424783da2de411a8b10836b00440f681a7035e01fc048818900d604bc0b1c293168504be012835b06be0d6412584eb133e267438583290dee07e45c24011825e058c03f8091030e0d7c1ac89a500da06d4200835b06b20d241ad8359002106d61af8359134a1a5434181c106b60f4c3fe834682c704bc5a18f9303da2f645bc82a3054208ca097c16306be069c0da824717f609345e180c5162207b45bc8555031600c40f786fd0da204bc0b0835b06b20d1a123c1ed02c62de42aa818b018a2c4401881ef0df21e1c085835b06be0d6411a8bc31f8e2fb40178fa718b508d62aa803103de1bf439f83770df21e1c36886f70e163b2c123812e830f00141be4163846a03140f6802506b61a541af8163030e0acc5d081f90dee1bf438586d1057a325c27586c517a10af60da835b034e0d7c1ac824d0cd22f441a58161025d0ace0f6818b06ba0d64159870f16fa2ecc012835d06b22e0415782d7170200940fa835d06be0d64117800510a615cc51642b388fa07b2153c47d0e1d061e0c380c500fd091e0e18ed5180a091c097870709fe1a6c2cd86e71ead01be002806e854312040f6429382ce2f8213dc3e51b2909a679f861505e5099e2f9875a84cb0aa41128b3c8257031409540f5837203d2131c0431fc507a6009842482c7058c0f44255818a131a025c3870095046e002811a841702f410540ab807e02ac0bd80c50d25011601f8044840f157c75141e9840e07a20e0c06d0bc506ee0e0800307a206ea082c5f70a420412126c58b16e60af2105c8dd0cba194c2c581e716e614842a080ba80e33fd403841d7872a2e9a0adc0bd02b5073e2e18eb6839b084c00b41c18872000a023c191008d02660c8809905ca01aa050c03f003a028409141bba06a0a4c2ba41a99f021c3a0c5c213002e1182062c0c502ef3e6c1ae835905ae00940fa835f06b203fc5ee40c597722ea41ae8763004a1a2c1ad86830d220d640bb818b018a15cc2018bdd17862f645f08307055e26e2062c0c50d2a1a0c7fb86090aea184412a418b977200940fa8005045d0316048849506c607b42aa81b50d2212342518bb917520d743b1835902ee02c40c58571082615f406282a10595062e5d4835b06ba0d640bb8a2d17fe304c5e3820b060e26b20bbcba9035e0d640c085c6818b2f1c6098bff018a30a205dc0bb056505d634a867f0d1a17642134139891e182a07ac08901e903e607c817680db06a40ba818b0bbe17742ec80b104d2169c2f3806d05be04e424f406d80da05d20d4c175031617642ee80b10ade16242a6854e832b0b7c24f4175817a01d40c585dd0bb202c42d3806102ea0bcc5d382df093e179c3e583008317177c1af802503ea0d640ca80ff17e202f40d4818b07561f640f641a986be00940fa835901fe2fc41d28be8832b06d42b9845f04d1062e56a83b117e105d62af85790c5e018209cc55f1d4604e4162415f800a422a0aec553054e07e20abd0550aa615fc03e802f0dee116c3a18f7682a308ac00b4147907e20a41668840825b0b547d640ff81fe20f2017c02f1f6a321207ac31902a20e5a06ecbad1e6a1c1a023c04700d503664a983810ad5035e0ff80d58996129a068c03b175d02ee35586530b4a17640968264815315cc4d2408f802e0182035c87b09962492034c03b007e003c0ed83591df23a743e884b51e7d012e22382ea803f236c3c981e2800b005c03580691e7e0014001837f003e10ec05d83dd013e0cb419c83c2803f005c79f806b000a000c21d80bb06fe01a47f780b1003e13743008626803f0ce422c87c505dd00160258005003e005c79f8f85204622a2025c005002e3cfc7c2822b045a04ec16540118a260d1a002c2f3000a10ec79f8017045608b409d80110096007c00280db1f0a0dbc0478f85017a16d42118f8501aa1f0405481ff097e1a8c1d9879708021dfc276852a815314d43de827b2015023e00b8f8509960dba008c01f000a108c00b8f3f1f0a08ac11680bd032a10ec00880a903960d941b3890d11ea03542ea87970e5e1ea404789008153004400b8f3f1f0a007c0a388ec811f04ec1b74011800a005c79f8f850876057c0e087c70096036c03581d30596005c75f897f0ae22094080815f0c2a404c0e082d9011e10040c583c900220cd2047c5110c69012e00280db002e3cfc7c2857100d6023c0af81c10f8e10ec1f583d51d7e062c02581d3039a12c44748615066a098c1898388811f166400f80050846005c79f822b0096034406c80f501aa1df405884ed01ba035c06d80171e7e15c4034806b017a10ec1ea8ebf02ba04141a887c711ba0e2404784bd015206ea082c5a90a8103d600b8f8501cb02f42da40d98996012a06ac5af0b6616c429a843b1179012e02580d1802e08ac1168f3f0f3a072400280db0ae201ac1ea81750be60c4a025c01f002e3cfc7c2836e803f001421d8017045a08ac79f800501b6084c0638ebf003e03440f382130096307472e820f0e1e0a5c23985f11cd9012e2b883a103da38642dc8290803f034400f8e0b0742382200fc01f0a5e15546958df31cba386403d804a81a3373c1d08dcc803f3b2c68f8d2b1a3a34b401b855905d900461318296800b) (ReplayFast.packedGroup 6 0x1224596907d0ec21bcc1648b27061a0ed41f38b3485930f44186424785aa2c7401a82c9166211fc16c8241048d0b6616a8b1d075e2b0a120c30d04a22c9c58482a103c62cd42ef824085ab0b24598847f061a147428c837f15860ea40a08b2107a23aa459383e7001e2cd41da87530abe3c343a884391fb21342164c30d05920f9458e42c989020b2458e8035059f0c341e98b2707d60a8459a42c987ca0c32162c3b518990b061eb8c4c857b00dc58442b38a3e146421d89da8543222c1da42358eba1cf411a42938a3e146413e845715110a4628f851d10b909ee03e851f0a3641ec13d428987aa4204626427b8a36146483f427982861d4426842418e721cf43a1875d0b060904587864d11b9097e39e81692109095e1ab824d80fa420475d823a849742043a68c66848f0e8459042418a361464280423583c60c6a111c22303dd025682d8094843722fc2658a14817702c405d420f8c5e3cfa0b7c2a30bad04f62dc8e4f1349044e09e813f02dd041634d81128023004408240bb802202ea0bec01102f9022e008808a832b00440ca420b802212da0f6c011095d0766008837083a3004416d4045802201120e7c011059d06160088184838f004414841c18022083a0dec011084d01ce00880728373004419041b580220d520d7c01103b1069e0088680831f00442c2418b8022126a0c4c0110a99061e008854a82ef00442904173802213ba0b5c0110965059600884ac82c7004423b415d80220e8a0acc011072d04be00881bc825b3da422b89fe8237004403081e70c1a083c31582970a9a13a455141178022095c34040ff89fa071c38b86e502e5039e1548d7881bb13f417f40d980260a2416040cf8ae63cfa064c0110c5618942b885850a82109a054c0110cce123c1f583f7018602c4054862b0c4a18042c2854f052e157c03a87d4815301b41ff409981f61a3a048c09107520e8467640919d0e0ebc677405d9e820ce402e402f8122365c0178d8b1a8a02641f48d91015203246c7857f02a232ac0db8d6a819300bc6c583dd013102a66ac8d6b005e362c04c83e91b2202446cb8d450aa608542e680a9195600ac0f786f90f0e0f7476b8d8e815300bc6c5809907d236440488d970b9a35142a98003080a0fcc1ee8d951b1e3b5c3c2833d0e8622146c940999a8a00bc6c580911b2e341c0548cab000612a42028d6b042608ac08d90551ab21bdc385874309d6094c04c40a981520ec46c840a99a8a02a41118d6a815300bc6c5827b005e362c0488d971a8a055c1e88d8e805f00bc1d78151195500be1d78cab060600bc1d08d8c805f0ebc6558d591ad635f410d8d4503f21bdc38080c9005e02446cb84dd0abe04ec054824b1ac6045c770824302ba363a054c55f1afa045c6b583af19560e0401780a9025903266ac82491eb20cec75f8d8c805f00bc6c58005075e32aa04ccd630486363a017cd6b005e36440488d97000a0fa46558d0707a2363c3f38d44805f35ac01780bd0b72108c06183dd03a201c2024c3eb00910246024809107d63642048c0991b16024402483f71a0e02646c58d6b07be363c1cf8d8d1d7e033c1c040c3800a038a017c02f1b1502661f880498092030c0088d6b00920fd468380d9195602c421180e3013210141ed8d8f039e01f411d86c90e860ee41db857d08a6153c2fa85f9088a15dc10980c88133108c04c40d987ea341c6b583e707b612a40018d911b1e033e1098405019305646a240c387ce3642031c40502b101260368d6b0092018c6c880c307c6341c06780c59fc22132061c04900c6364443384051b1635ac6c783fb083a3dac6b187e30eaa1c5437f81e10496356406280c280c701246c58d951ad616641f783d50882341c0c88d8f080a01f4035816501b20edc27984f7109627d406480630e1e351206ccd8f00fa35ac3aa86d30dfe08ec65580d9018b084c11b8d44809300446c58d951ad6031c1058d63018a0fbc1ea8d070322363c0188fcb0d921c2c3a181e11f62092c26984531ab217c40248352818b362c0028d9101230eb4655402f875a001465540258c5e40d2008c011004a07d434a81b902ee00bc0488bb9045e422c00183d10841024600280c4805f06e40d3802f000a039a017c02f06b20d7c34a86830121031600881b9034e10a2048c1c1134901fe11684a8805f00bc5ee862f005e2eec5ee402f86ba0d6416b8b79005e0b1c008802503ea0d741ac822f06fe3e9424786031f7e2d0c5fb836f0552050c3d9402f86ba3f9a008c01100fe00bc1af835901222f2406e80bd000a09e40c380c50cea0fb45a0806b02d62f4206ec35f004a0d640f686950d0626947708b7700da178c0fc8bd70df205743c38bcf0b3e0f4c3278bd081230d7c01281f506b203fc5d48187015212ea017c07f002207b41ad835f17c22f0c7e38bed14a62ea41208bfb162215f42a8835b06b2062c5bc802f08b60cdc356407f831e0374008802506b6069c0d7835f06b201fc048818900d6058c125899d133e0ca4097418f81ba00440f6835b06b203140c5818f17c22de412f8b1117f601b42aa82371d9601ec37e86d1144a3cbc5fb81610e4a0fac21a8bf0831f0314012835b034e06bc1af8359049626744cf81b506520cac035818f135106d6062835f06b204be621818700da269206ec011036a031408581ed004a)))) (q (q (ReplayFast.packedGroup 6 0xa842e7405b80b60904028803116ca0a845b84073809202341f583d300b6090403d848100a10126024808d0a3e146421c89da80930124159808c809301a40468051070e147428c80f908820efc200806b13da01cc09084e3009217c422b86690c0a16b430a86b1031d012602d808d00a20e1c1208c3700920e0c13d8c408243016c120816702da2db207cc06900a20e1c08786770a3e14644ed89f513a6212c33783bf0cf210042cc836a80d302340348439016203e41ea83eb214e055422540f9811a0584028851b0a3203e41e9850b0a222a84088c4810203016c120805100620b3c5b240f9811a01a402d8051070e146c28c8877080210341df812112fe42a2034c0690a36146428f8a9104fa016c0468051070e0f4c07c8457092d03e628c851f00b601a404683d300a22a2407c847d16d903e628c851f151223d40888a4280d3146c28c851f1522055413e850d0a16139422b865e80b701a402d810080d304042f880f908d2429c0348051070e18f435285090356100432e85a901621f7c2a781d11ec9040603490a701f2040414084e30bde182a080d0a700d23b9c07c824100a200c428c850b02022514167805100d211cc63e4101a14e1424276810b0ce6066c0cb86710a3204040b886e90f5a19444fc4101a14e142c284851905ba28cc853850b0a32142416e833114a903e68538069011a124c24684e309ca1a140d58f6904fa10e40398294819b1c6407940698a32033428f80691512147c28c8618819b03341df8c4a819b023420680cd024201a428d8519093e105425086850356139c2618aa080d30334046851b0a3212340908069081a105424f84a10d0a06ac27390a880d3033424681210a3e146c28c8a91102217f40ca87df025a023424681010242147c28c8811152a146c5488ec114c214b44e68441024a29bc0ed837300d203e41e341258a3e146447a82d3024a09b429a8a10824b043c33b81970bd104060808121a1264252080c0b1091a0334046851f0a36146421c8a910bfa0f142af8194819b0f4c046c08d0d4201441d783a106ae0ad404bc005210d023612080510062146c28c809706160234193848304be1d62046c0510902023415b84850482014404b830b0aa217c428f851b04960c2426d84650042040423183c10fbe153c2af84a4812f023415b85f100a2090428e8519012e12141ef8fd3061218843179081063a1d4c2408278812f0904028851b0a320c9c2418169046a140a046c24100a211ec83e87610d761bcc37a873d06ee0c2c28d851921020c241ef907f064d01ee5b28b7105aa2ce2028c05100f60f6c7d2824107a20f643508649064e0c2c0b480cd024202342ba857b0abe158410982b506460a443a586c10da60cec13780968243146c28e85190c4218bc18e847f0286140c26886f10ee503361e8830b07b20c9c087851f0a32172c04686af0ae618bc75a84a9044e2612046c51b0a320234281850508de11e43268fa9056d02363b8875d0dde1e2416c859f056e19341c2407b80a2090403d808d06122fbc06683e7190503367d28b6506120f9463f8169019a2bcc06580970da21bf465c8b94819b3e945b2830907ca31fc0b4837f067a01fc2378c7d172a308c07782a9050d02367d280cd0d420f941f3808d16e1033628f80cd07ca0484237848904f6324483e87610de6094c2c18c9917a6177c233412187ca3e941bf83e7011a2c041268bfc819b1924066837f04ad0336237848f04f60c9a03dc0511f4a090403d86a1061203340cf407b80a20f941f380511f4a0644120807b16ca31fc0b4806a80f701447d2824100f62db462080cd805a059c167407b80a23e9412090810ea61d7403d8b71057a2d4a03dc07b0481023616a8b39174601ee23f827a80a30b24120807b00a22ed45f2842f07aa318c0668ae717162ed45f2821d019610bc1ea8c631972154c37b86fd1d961adc368808d179903362178251188e0a443a586ff1716085482a405180f62ed412082c900a21d745f28c5d085e3134840824d0e9e2b9c20086b90bbe0b7c0588291188e157c332857502c617bc2c387e106d101ee12082c917ca10bc03d8c4d049a2b9c0f5840080f71584217852d00f61ffc2bc84390c4a05e413e407b885e14b4623822b07522b9a028cbe50d9e1bec3a487532102313403d8bcd011a158452f85ef00a20a246314051885e01440668ae70456188c18782da80a3014457380cd99722e2a046c595011a2f9462e842f176a0a44623839904a2157c206800f00322b9c52f83cf019617c40908775019a04945ac407b8ea64204626871117ca10bc03d8bb509d6091a03dc07b0d9e2f940a8823b15cd04b633d812c85bf146c28c864d0cd214140b68c3085b311e483e4289851210ba164c42f05b20b2216dc5e102c605dc2bc42d984820b6c16c8b8a85b70f4c21742d9989a0b5628f82530e861e143aa86ff0da619dc0cb819d0ce2154c82a87310d3a3b5a167d0811d763eba164c3eb18c50af628d851902da193c282424787aa318a120c247160a09047d28b1c84830e8459082bd04822cc215ecb09057a00dc16742bd848e2c14237847d08e62cc45968c4b0a16049a120c47d075e2b0c15e824081e717ac0798454848f0b2458e8035048e11bc1678b3105922c7401a824708de0ebc1d08ac304822c82164c24708de) (q (ReplayFast.packedGroup 6 0x6cc0d5801d03ee04d4079822b019e15d47a0805112ce093a04ec0f30456033c02c82b90366068c0d5856103ca15d47c180f90b9216e40c28051013a061a07cc12904c63b7481d82550c061cec4e7828c813b018c2e4841b013a10aa079c01701e5014608b860100a2393a079c2b900c103ae29e80be81b73be44bf40cd9f76045c0f940c580660aac7db40bf8af2033c2ba408d816200f417d808c815b10643848207067202fa055d0351d6e15d2046c4a90006033c05f909080eb033c04c406380c602b46c2807507ca35fa03ac06300ea362405683eb1b0901d603180ad1b0a01d41f68d0480eb01d4018855100c602b46c2808d0b960f4c6c1807d1dae0e343c2878b08de1d0c36883bb1f5e134c0b08514811b02341d78ca8811b001400b822b1aae35a46a180ab03f101d603a8ca9039a01d46548005011a350c11b80ab8dee1d0c03180ad1b0a110420283d304a6360a046c0cf089202346b44075870e02aa031c0ad1b0a018c6c483e70199018e0318ca91ad2350c0628d05015a36143f380ab07a2360a031c00500ea036c6c080c51a0a361c0318d891a8602b46c2821302ae360c1e883a11afd036e0318d891ad2350c0628d051b0e02b46c2838104a2084c0ab8d82818b0314066cd7f1b0e11f46b48d4301561c3c654821502a2355a062c0ad07d23612056c0ad1afe0ec41d28ca902be3602056c3870159018e6b48063002e084c05680c480c7018c10984a8818b36141f58d431b0e0a9c6bf40ad875635fa031c3e707ea0f6c6c28d051b06000c0318d4281570ebc6bf40a18846008a04cc95d0107020c79f408d802e01843178a71011a3fac138870c811b213c13889d6810b18bc3b440838c5e084c047401b8c4a06e400d407b9dee1102021c495008617cc57885130271014e11082a91f19011e05381ec804b02f40128005008e1a1c33f8053045e16e420782e8808f156c33f868d000a02f481a902f07d23e1474e802507ca1fd47d28379087601ec0ae854f0be613a42e3804680f716e405e8025000a40bc81a87f50876156c1f48e9d07a20f944008fa506f2086403d8ea90c0612241a889cd1c6a0ea4666407b8a8a02f4002902f206a1fd421d855b07d23a741e883e510021a34007838b1e1a3c0c25540459d9a01147b1804d015501ce01b8b0c80d3050c11f405b80763d8c0be8122809f00e4766808502fe013a02bc4511f39011e2dc804680a705dc2bb4051849202b43de40098012044a027c17310b501260628433086a27d2022c04f1ec500fe2048f3e806f053c79f4023814e030a00dc1890a9d002e1c781f28013002401f80990045002601f803715ae006c01b803f008a2b7c15481430012157c1ab80230902147c28d822102de3e3408e82b115b61bdc57d800b1e8a1d0c2be83bd15e614b416840458012157c00d8023090218bc0298578807f012401c80051e5a002600d80230902002401f8c1f17220aa4119403f801200dc1818aec806f0ebc011c0090092008c0248037085e00fc50f8ae6807f00dc5c5801b007e18bc60c8225055210bc03d8f8c807f157c21789d11f7215e42e585e10bb6318c10980b10312153c2be876e806f006c02483e900920fcc193851f07ea0f74028830b0612221438c82d88037012400d805b003600dc024817b007d00de00d8049014200dc01fcfa5085e012401f8f951402315c60480cd00d100de01b8049007e147c28c8183016201147ca818b1f4a315c2178c5d082211c4544403780120124011cc4707d20ad200dc0370036012424680fd004601cc0bd8e988047012405880fd189600fc0048083017e008c149805708fa0ad41f68c7280e701242468073035604aa039c049091a17c423480090a3204bc24e848718e611f44f1401b80921a84046807300122d7c00d8048806f0024024803716be036c00d803700e5036e01b86a10092023606d8073875e2b1a01bc08d009200fc00483af00e600dc15a80f306ad00de01b80f880a7084c387403780a600dc02483d707de2bcc1508b0080a702c4024803f1d920024024851f0a3614741eb81e30e721d0c377844f001603ac1db802300a6319207cc049007e00246368afb01e70014796408d8636023404cc3af15990236004804901b6421c5c84073809211cc23e82b707da3242004c009011a0e84034874f0d7201ca046c009074210ba03dc6f70e8601a602483ef07ae0b14631400980120146024896707d2122415b400987420124004847108ea01a403d80f300a20fa41f68c5c8013002403dc7610de61d7c35c83a10092147c03983f507d20fcc185832707ba2214184407385222ed41d4815115cd00261d080490a3e146c28e907d089e113400580090a7214dc1c887470de60ef40348fa5058210ba034c04900b72d641f486a080a3012418f8099064d012628c851b13e2023412086730a3e066c3388519009213b41e983eb0a0e142403d8ee700a201cc5448aa900b629ac21d843902ce21b455286510f4e1eac394876b062208c43d18f570435014603d80490a0e02341e98069048201440188519128a0404167847b18f901ee0248507011a0f4c03480510a3201ec088894480f701242848507011a0fac1e984ed04820144018810f0cee19cc0cb819d0ce214640398293155210ec21c886d154a1a74387805b02ce19443d5876b172a) (ReplayFast.packedGroup 6 0x79401f8e9100a60c9474683fb1f62134c03780a706a501be7e1834109e23c42029c099019e16e42d4820a807f00447078001013200346ef822b19f6006c37e86d107be0fdc7468d3b010208ea008c00f0132033c01f88dd0022022a01fc00f04860fe4007800104860ff45518087001a02646ef8e8d045633ec74987e70452398401f8149013203e47c280ea807f13b40078001013200341148e61019e3f0c115908302063c4445180af1051006e037855301763a4a007c0010b72003c0d28e4f001a02641018035045633ec1148e610036040c0ee8d3b0196051a00dc0010b7206947278035001a02641158cfb045239846ef8829019634ec0ee8d9905522292007c00d0132080c1158cfb045239840678149000202640218f830411003600080990b72006c12e8261034a06cc0608089041e3d6412480b11bbe37fc10980011cc208bc75f8e8b06761c14380871d0dee014c6cc800f001a11b472981b11d1d006e0008099022e02c40678fc30b722694076822f1e22006c26481be80373e0c35885710346069401f801b0e12396a076c0010132033c08b89a505f203b208bc005023103ee218800081cb045c07240ab817a02aa06bc03501ad022e7b58244801b03ec006808b04b50466107822e822f10c41b7410f841e043a089c57103ce070420941118fa60592087c0c90282018a085c0eb0c76058a081ccfb027e3662064c10302160f941e88ce90192338a085c08f19d602640678ce5198604262e68fc2820732c466f8cc3013216e4109822f20021c3c2b0846f01aa02fa064c3e907ce327c67580610426055c65840ab81f2028c235408f8156032405d808e819301b42d681750b0e05ac07540bb819e02ec11c86250c5606f205dc0cf017602c406441018b82171420940fd8c82191414b405b85f6016a06cc0cf00c1010e07c8042809703e47eb402d809600b2037c02b0445007600e80d8807b00f403740f9806a07fa010c02103d103de2d981cb0bd103be01b834880771204031401f8882007a00ac38f0f39003e04c80ef01ee033c0078043002a028c3018342802b03bc04c80cf001e17942678042801f026406780ef006a00ec0ff85b9002a003c051820f045e1584108846b01f23dfc01a845d04da269c26484a681f3185c0b240f781de026406780f7006a07fc21684c1094d03de04c80ef019e09dc25e884881df16e40778f3f0d62105c1ba8525062a073a077c03b013203bc11785610b72003c1088f3f1f0606940d38e4e81df025c04c40ed837e3f7479340e98782108206ac571030900b62238d1b005a351a056c6010f8a058a051cf3f0132028c37580a9899602a442580bd006a129a054c0ad0131028e04c80a30152132c056c0cf04b102a605880990b72193417c86b10ed20d34134849902b1028e7ea8099017a00d47c280d4812f0be479f407f8086132c13b40439e1e22ca01acf3f0b7214d40d388d880673c8405f40298ef63cfa00fc86700010066124833a800300d400f8d7300fe387c0a180970426033c0148ccb007a000c1bf822b067a11bc6e28137016237b471e800101de17cc59e87c50aa602b400c4029812e033c03f805f106e00cc71e801f1ae6025c03f8e1f00be00a401a8489020e134c2f99001045e15842a78dc504261894315818f0372259c021403380be025c03f822f0ac2387c00f8dc5200235cc067814308ea03bc0198264812f007c6b98035095201fc70f8143026e089c448407f806a01fc665862f075202a201ac01f1ae6283401a8143002e08b470f40359b8a283400f8d731c5e00d41cd80fd1c3e04dc04b86df02322b040768e3d1c2a064c106856709ba12740a882c2812f1bec3cf82130b46028a021ce391c82348c82a807d103d007e0808e3d003e11bc23980f6803f37140808e3d008638540818e2f003e38cc1d780971995010e6e280f91c7e042470f810b008603a4717410b85360a9470a8e290926099a084c303141a040e07c8e3f09223e8a07ccfa501f2040a054c0a91c65040e7d28a0d1c3e3e940808dc502060a6c70a87631d82137410641039f4a38bc0808e3d20e63712080d089141a00145069087041903f67178303075e332a07cc303141903de7d18e2e81d307f41098017044d02b61ed8e408153157c05f4029858e00046f68561019e332c0f28e1500520ab41d48e33019a20da019c5531c8203242ba4029819e371409f8029053a03b4109803303e207142988e41050a02a438f8e3f0dc211fc55d4033819e084c37d87271fb20bc2000c2c703ea08bc70a82af053a084c6e2803300020dfc2448e3d06f61b745604001855e0a74076810b1c5e1e7c37b86fd0e0203a437082850a6e08041cd8143000102a633380c9015220aa055c65d0ca616a405880ab02ee153a055c5ff017502761108225198900462d580b10cc619640084019815a02aa009c0f70032158440c801d0026079405f8625019a404c04e40f780b2006483285610422004c0f280bf1d5218ac3128601022e12242098051031e06e43de81ad0b2e042424c8f9080b301640d040f38ac202fa04ecad1049d016602c81a303660aec081405981e6068c067856103660ae4115809d00b215d47c180df01f2172407b8263049d03e62dc81a70279016607980cf00b215842ba8ad120863b04066409d8572027400985610346))) (q (ReplayFast.packedGroup 6 0x10e03a8130804f01d4013401f80ea007a010c07500da028c02140178e1e11bc02e4001802e333c00080031c61000600b8ccf000200842398f991c85008603a820f1c46371c00b8ccf0042085c3118dee80431c3c6e3401780020ebc7d28e308003083c03a8017199e35dc71183af07620ea471880011c6e0f441f483e5197a38ec6938e45042601f40108dc6802f35dc00b8213045a000c7118dc71c6212041a2403b80760062010c2a90319006601e807f0032002404c80cf011e014a00cc019011e399a00ccdcd008a386404c822b1be6084c695855320aa1bdc37c870b0e021d0c3c384eb1c1200640108e5e8033094472e801904850116022806307ae397c1f78e6707da399402780c51cb101fe001803c80cf16fc2cb404d841e0b4201ec20f0191000e254800306fe057c01e8067009a15c430086d5004a03a2033c03d009a06ec03340799ec2003203bc0b102010016002807e80b7001402d4071816203f200fc005003d01be05880ac80db00141a14069800a0cba033c00501190116002804480cb001403b404f800a013a02ec00501a10126002804880af02c424c4055800a0d02023c00505f501060588296806b02c4209402581621f12011c0051d990076058813280370014425400d90520016107802300ce0094002801b006a076c3d88ef701c640040508117001a015433e8273003a0d3201ac041008e01040338f8500ae00d40338f8500d900d6002801b00ce07240708f8500462cdc13581c9069e0d1c354828b03be16fc14b40238046017401a83cb008201a402386170162019c2b8811080bb01041e58056806b0f2c020803500af0394012403580ca01041e58047000a00a401283ad074e185c01a80b10036015c0718e271c4a029404f805d12cd01b6020806982b60092032c3cb072501060328067000a006c071822f01e60104012801b017a0f744b38071013e0174826406580ca02ec0334065804a02f40298025006a00140324067800a0182032c3ad1985015e002801b0cad00fe0028f62805332cc014805719da020c01f4057998a015c03a80850052006c0328fc305ce3b82032c065070e015c058820f038202442af85410826046a032cca1013202ec6598099042608dc37b870b0052006c02b808500ea3f0c77082490ae216e467b8c05038e330202bc07500ae083c66e4057858e20da014ccb3005233b41d58cf2805333cc02b806519ee030c014406599e6083c66280d90211015e1fa8cf719e633142e6855307ba33c476b878d0dfe083c66e809d1f4a2bfc017403f87d20f9c1f283d1194233dc01f8cf480a7399c0848e188047006c0114047803600d405e811f01f6244a012c01b004900fe0ab8cf0806300c42a8807d07763ebc0788ed718b618cc0e1814d020900a60368048804b00d40004021928e006e107800500c2008400d843b005200fc3018024803700d400d8005057d0096058802501a900d605e802901ad009e25384cb008500860148021006a02aa010c1a100520014058802700420cca013c0290162001400d8533069e0086023900a8037083c1f4843b000a02f400d81db00f6416c06f867d1f3a279c26680b5016e008418b401ba0160bcc79f801b07d20f441c580b105c2122429d401b80ce006c26582cb1fe2019c0f384bd115a180c479838b017a23bc1f4800508463a7477c8047078e14ec43f88eb0886019200dc06703ce001403480572016011c03786a703a6014c00d83e907a2001421180c70992009c463887d0c060374464402784da009a037c053084602f422e88890c06037448a402786da347c70e8cc30e66009c1d4872f0816417202bc43d0172001475783e91df23a7402983e500ad01a626580679162406402988b100ce01a403c83e9000a108c05e8ef901520864037848b0a7501e6211845d099e287413680f680df12e450c80f7155901a645881e700a63fc42628a770c060b2c1f283e9000a3a7477c80471e5214ec4a0848b113e101c0314067800a0fa405c8ef91d3a3abc458805307ca131450d8057806a0bcc79f8e211e52180c1a9405380a600141f4843b022e019c179405380a6025416b40538876075c179403f945a0e54823401b807e0b1c0128053000a400402b806f0876006c034406f8ae2042c0d7406980ae00141f48ef912fe0f9401f82c700a640041e88e9d0ae2200403483e700de33fc1d48e9480df1e0417e835109fa13e425c8aaa80af00141f48ef900ae02fa034ce9d008e3e8c1bc406792b6036c079405380a602f42bd8cbd07d2001406d4053813600fc16383e7000a02f410987ff0db100fe029803f1f4a0f9c00280bd004a00a43ff810f0a6a01e47114053807e02f4344403f87ca0fa41e883e7000a083c7d28213018e33ac73c8d371d0a018c03e802702d2024c36786cb0dbe1b0c1028069022a019a00dc95b022d001e0338007047500467d28008801f158403a8576801b3cec77681d88013000404c80cf1f860024007800d045239841158f71029233ea004c00d000202646ef803f1d26154c1148e61045633ec00d86f90f0e004470787070dfa1b4437b87430e1600ac62780c70186029c7e5806b00a60f8474687e303c22c7c78080b3029603fc45881450011014e74884fd029222c201fc0111c1e003c0008099001a377c1158cfb00361bdc3a18561019e) (q (ReplayFast.packedGroup 5 0x1447ed401780ee3f6a00ac2831fb5004e11e8fda800300046e0401180023502005c001195d00260008dbe800f00046e140039c9e3f6a000c001041e005a000c1a1041e003c0008015075e000c14f82988007000c72682a51c910006000820f045e068410980bb0012001c032818103520684003800f00060004008800b00ea00f2008c0031cce0a6c72a400b8342003c009802b0aa607bc37b874300160a6c7048581036e00441f683d71cca397c7d884d309aa312c731400b801e000c1d4800b1ca1001e00780030002006414d8007046e1bdc37e86f90e861b443c383af193a336c1d5870f0062335c23e8cd507a63362003c00103f6000c0098cd31caa34a482a80070df90066007800300020164079824f04d60332003c6d10d8e392469481490196001a009c0031c260a6c70c4009841e003c0d08013075e002400180e71c9100560008029054a00f2009c0090006000401e82a9194d002614d82a300c5000e007820f0002018400481a10006000411782030ec6413c00a80128007083c00b81a10032002401b8f09000617cc30388d30c1601040a981131e55006600b800900321da403940198012084c0d08003004e049c23784d7054a1c3c71240038002005400c80028013083c004401780020182001c0010006012c6b682a91c3100260008061002e17cc01b82130c0e182c35880d308de01241a6870f00120c540378052802f005c04c4019875e00f200bc08f006e17cc303860b0082044c312862b03720084077801f062a019a001cef3007a050c65640018002000c1078019039a3e9400b802e8033000c7cc87631d820bca001c20f0002068400a80248003000c181800100b607344ae80190b72054400e86250c56058c01b80550f1e015c1a6401d808a00ca00cc1a10b920a6c1548d668003011c0e6895d209e000417b8f3e8003011c8278023000200e400e8151008500060e6895d008e413c13f8f430e5a0c1401b805b011e00b4000803b0c1a11bc387804f003100ee0e6895d045609d2000c1cd12ba3d0c1a780270002058401d8e03051e347a01dc1a1055235841478d028033068402f8019055235b2017c1a100be0064152829b1c9900960e6805f003200ec3874015854a00ba007c00f00060132007c0791e82256c00780f30cda033400a8ec10be61224012810700e2058a03cc0f305e6402c244841480eb0a6c669404f80ba013c05180788003009c000406d9ebe22a2017c2a9005d01a613785b312dd015603480f500a901a6130802680a318040288360800b01d4002405d80ea3f0a02ac07500d1014e03a807a809301d4024404f80ea0152022c0750369) (ReplayFast.packedGroup 3 0x1001a132c00d400181323cfc02e80011f0606942b880050b7209bc0e38002800b00140038037116d001e00082f9000e0682002c001012e3cfc000805d000a10dc34d86eb00d61c5c3bf80690c9a1da41a680011f0606942b8900b002e000c0098034800b000437581a11f0606940048015000a0064093400980ba22c40d0826f000f0004375806b021a00240088149043e007a002c001116227041668063021a01ac0698f09067e0662000c099000a0004007822d0039000600481a10042003c00083a1075e001c00584dd045604ea010c1d500d9007e01f800a803b00041d7800a8033))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21319 : (runProg 6 (evenMask 217) (s21319,get4 s21319 0) p21319).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6137 := (m.poolC false [9, 36] [30] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  intro h22 h36 h44 h76 h82 h86 h88 h90 h100 h102 h112 h116 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u122 (R u116 (R u113 Z2569 113) 116) 122)
  have u52 := (R u116 Z2647 116)
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s21319 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4462,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z941,(R Z5419 u90 90),Z941,Z941⟩,⟨(R u102 Z1975 102),Z6404,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u122 Z2994 122),Z7363,(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4914 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1248,(R Z5748 u112 112),Z1248,Z1248⟩,⟨(R u44 Z2151 44),Z6616,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3251 127),Z7674,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5043 u76 76) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1444 u76 76) u90 90),Z6023,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R Z2369 u38 38),(R Z6884 u82 82),(R Z2369 u38 38),(R Z2369 u38 38)⟩,Z3498⟩,⟨⟨Z714,Z5266,Z714,Z714⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6186 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2707 49),Z7109,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4696 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z981,(R Z5510 u90 90),Z981,Z981⟩,⟨Z2029,Z6460,Z2029,Z2029⟩,⟨Z3071,(R Z7508 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u102 Z282 102),(R Z4935 u76 76),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1294,(R Z5843 u112 112),Z1294,Z1294⟩,⟨(R Z2237 u108 108),Z6720,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u63 Z3269 63)⟩,⟨⟨Z503,(R (R Z5082 u22 22) u86 86),Z503,Z503⟩,⟨Z1497,Z6067,Z1497,Z1497⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6948 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3572⟩,⟨⟨(R u79 Z742 79),(R (R Z5320 u22 22) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u44 (R u36 Z1820 36) 44),(R Z6218 u82 82),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R (R Z2778 u22 22) u38 38),Z7141,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4786 u22 22) u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1071 u86 86),(R Z5541 u90 90),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R Z2081 u100 100) u112 112),Z6519,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u127 Z3162 127),(R Z7550 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4960 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1390,Z5954,Z1390,Z1390⟩,⟨(R u44 Z2255 44),Z6782,(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3328⟩,⟨⟨(R u44 Z580 44),(R Z5144 u112 112),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1530,Z6110,Z1530,Z1530⟩,⟨(R u113 Z2532 113),(R (R Z7039 u82 82) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3641⟩,⟨⟨(R u15 Z759 15),(R (R (R Z5348 u22 22) u86 86) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1900 102),Z6280,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2847 127),(R (R Z7205 u82 82) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,(R (R (R Z4058 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4856,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R Z1180 u88 88),(R Z5628 u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2121,Z6562,Z2121,Z2121⟩,⟨(R u122 Z3216 122),Z7645,(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨Z401,(R Z4985 u76 76),Z401,Z401⟩,⟨Z1407,Z5984,Z1407,Z1407⟩,⟨Z2341,Z6820,Z2341,Z2341⟩,Z3418⟩,⟨⟨Z671,(R (R Z5206 u22 22) u86 86),Z671,Z671⟩,⟨Z1606,Z6136,Z1606,Z1606⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z7068 u88 88),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3701⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5398 u22 22) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1959 102),(R Z6358 u88 88),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u116 Z2902 116),(R Z7258 u82 82),(R u116 Z2902 116),(R u116 Z2902 116)⟩,Z4206⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4506,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z964,Z5440,Z964,Z964⟩,⟨Z2001,Z6411,Z2001,Z2001⟩,⟨(R u122 (R (R Z3015 u90 90) u114 114) 122),Z7424,(R u122 (R (R Z3015 u90 90) u114 114) 122),(R u122 (R (R Z3015 u90 90) u114 114) 122)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4918 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1273,(R Z5819 u112 112),Z1273,Z1273⟩,⟨(R u122 Z2170 122),Z6632,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u127 Z3255 127),Z7714,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z455,(R (R Z5047 u76 76) u112 112),Z455,Z455⟩,⟨Z1464,(R Z6035 u82 82),Z1464,Z1464⟩,⟨(R u102 Z2382 102),Z6891,(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3506⟩,⟨⟨Z718,Z5292,Z718,Z718⟩,⟨(R Z1737 u38 38),(R Z6194 u82 82),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2732 113),Z7116,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3814⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4735 u22 22) u76 76) u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u116 Z1005 116),(R (R Z5517 u90 90) u112 112),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨(R u36 Z2037 36),Z6470,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u116 Z3106 116),(R Z7515 u88 88),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u102 Z291 102),(R (R (R Z4941 u22 22) u76 76) u86 86),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1302,(R Z5849 u112 112),Z1302,Z1302⟩,⟨(R u44 Z2243 44),Z6736,(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R u127 Z3291 127)⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5087 u22 22) u86 86),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1503,Z6075,Z1503,Z1503⟩,⟨(R u44 Z2467 44),Z6961,(R u44 Z2467 44),(R u44 Z2467 44)⟩,Z3589⟩,⟨⟨(R u79 Z746 79),(R (R Z5326 u22 22) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u44 (R u36 Z1827 36) 44),(R Z6238 u88 88),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u102 Z2787 102),Z7148,(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4792 u22 22) u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1129,(R (R Z5568 u90 90) u112 112),Z1129,Z1129⟩,⟨Z2099,Z6536,Z2099,Z2099⟩,⟨(R u127 Z3166 127),Z7568,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z356,(R Z4965 u76 76),Z356,Z356⟩,⟨Z1395,Z5960,Z1395,Z1395⟩,⟨(R u44 (R u36 Z2259 36) 44),(R Z6797 u88 88),(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,Z3372⟩,⟨⟨(R u44 Z585 44),(R Z5179 u112 112),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R (R Z1548 u86 86) u90 90),Z6120,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2536 113),(R Z7044 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3647⟩,⟨⟨(R u15 Z763 15),(R (R Z5356 u22 22) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1907 102),Z6306,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2855,(R Z7220 u82 82),Z2855,Z2855⟩,(R Z4070 u76 76)⟩⟩,⟨⟨⟨Z173,Z4880,Z173,Z173⟩,⟨Z1189,Z5662,Z1189,Z1189⟩,⟨Z2133,Z6575,Z2133,Z2133⟩,⟨(R u122 Z3221 122),Z7652,(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩,⟨⟨(R Z405 u88 88),(R Z5006 u76 76),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1411,Z5992,Z1411,Z1411⟩,⟨Z2345,Z6825,Z2345,Z2345⟩,Z3456⟩,⟨⟨Z689,Z5221,Z689,Z689⟩,⟨Z1629,Z6148,Z1629,Z1629⟩,⟨(R u113 Z2635 113),(R Z7083 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3726⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5402 u22 22) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1963 102),(R Z6366 u88 88),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u49 Z2930 49),(R Z7276 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩,(R (R Z4282 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4634 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z969,(R Z5484 u112 112),Z969,Z969⟩,⟨Z2010,Z6436,Z2010,Z2010⟩,⟨(R u127 Z3045 127),(R Z7489 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z247,(R (R Z4923 u76 76) u90 90),Z247,Z247⟩,⟨(R Z1283 u90 90),(R Z5828 u112 112),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2180,Z6659,Z2180,Z2180⟩,⟨(R u127 Z3259 127),Z7750,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z475,(R (R Z5053 u76 76) u112 112),Z475,Z475⟩,⟨Z1471,(R Z6046 u88 88),Z1471,Z1471⟩,⟨(R u102 Z2392 102),Z6895,(R u102 Z2392 102),(R u102 Z2392 102)⟩,Z3522⟩,⟨⟨Z722,(R Z5299 u112 112),Z722,Z722⟩,⟨Z1791,(R Z6199 u82 82),Z1791,Z1791⟩,⟨(R u113 Z2743 113),Z7121,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4749 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1023,(R Z5525 u90 90),Z1023,Z1023⟩,⟨(R u36 Z2047 36),Z6495,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u116 Z3115 116),(R Z7529 u88 88),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R (R Z4948 u22 22) u76 76) u86 86) u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1349,(R Z5859 u112 112),Z1349,Z1349⟩,⟨(R u44 (R u36 Z2247 36) 44),(R Z6752 u82 82),(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u15 Z525 15),(R Z5110 u90 90),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1510,Z6087,Z1510,Z1510⟩,⟨(R u49 Z2511 49),Z6975,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3617⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5333 u22 22) u86 86) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u44 (R u36 Z1836 36) 44),Z6248,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u63 Z2814 63),Z7156,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4798 u22 22) u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1141,(R (R Z5581 u90 90) u112 112),Z1141,Z1141⟩,⟨Z2107,Z6543,Z2107,Z2107⟩,⟨(R Z3200 u58 58),Z7588,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨Z377,(R (R Z4973 u76 76) u90 90),Z377,Z377⟩,⟨Z1399,Z5966,Z1399,Z1399⟩,⟨(R u44 Z2265 44),Z6806,(R u44 Z2265 44),(R u44 Z2265 44)⟩,Z3378⟩,⟨⟨(R u79 Z646 79),Z5191,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1553,Z6126,Z1553,Z1553⟩,⟨(R u49 Z2547 49),(R Z7049 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3665⟩,⟨⟨(R u15 Z767 15),(R (R Z5366 u22 22) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1951 102),Z6334,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R Z2882 u52 52),(R Z7230 u82 82),(R Z2882 u52 52),(R Z2882 u52 52)⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4890 u112 112),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1199,Z5729,Z1199,Z1199⟩,⟨(R u44 Z2137 44),Z6586,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u63 Z3235 63),Z7658,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u1 Z424 1),(R Z5010 u76 76),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1418,Z5998,Z1418,Z1418⟩,⟨Z2351,Z6831,Z2351,Z2351⟩,Z3465⟩,⟨⟨Z694,Z5239,Z694,Z694⟩,⟨(R Z1654 u88 88),Z6163,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u116 Z2682 116),(R Z7087 u88 88),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3742⟩,⟨⟨Z888,(R (R (R Z5408 u22 22) u86 86) u112 112),Z888,Z888⟩,⟨(R u102 Z1967 102),(R Z6374 u88 88),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u122 (R u113 Z2946 113) 122),Z7332,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩,(R (R (R Z4300 u22 22) u86 86) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4658 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z973,(R Z5495 u112 112),Z973,Z973⟩,⟨Z2024,Z6455,Z2024,Z2024⟩,⟨(R u127 Z3056 127),(R Z7502 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4930 u76 76),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1289,Z5838,Z1289,Z1289⟩,⟨(R u44 Z2191 44),Z6695,(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u63 Z3265 63)⟩,⟨⟨Z483,Z5067,Z483,Z483⟩,⟨Z1482,Z6058,Z1482,Z1482⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6905 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3555⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5313 u22 22) u86 86) u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1814 u100 100),(R Z6207 u82 82),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2753,Z7130,Z2753,Z2753⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4780 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1046 u22 22),(R Z5536 u90 90),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u102 Z2059 102),Z6506,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u127 Z3151 127),(R Z7539 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4953 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1375,Z5867,Z1375,Z1375⟩,⟨(R u44 (R u36 Z2251 36) 44),(R Z6765 u88 88),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,Z3320⟩,⟨⟨(R u79 Z556 79),Z5127,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1519,(R Z6103 u82 82),Z1519,Z1519⟩,⟨(R u49 Z2518 49),Z6985,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3632⟩,⟨⟨(R u79 Z754 79),(R (R Z5340 u22 22) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1894 u38 38),Z6258,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2837 127),(R Z7178 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z4018⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4810,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1171,Z5601,Z1171,Z1171⟩,⟨Z2112,Z6548,Z2112,Z2112⟩,⟨Z3211,Z7633,Z3211,Z3211⟩⟩,⟨⟨Z390,(R (R Z4977 u76 76) u90 90),Z390,Z390⟩,⟨Z1403,Z5978,Z1403,Z1403⟩,⟨Z2319,Z6814,Z2319,Z2319⟩,Z3399⟩,⟨⟨(R u79 Z657 79),(R (R Z5200 u22 22) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6131,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2610 49),Z7057,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3686⟩,⟨⟨(R u79 Z787 79),(R (R Z5372 u22 22) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1955 102),(R Z6350 u88 88),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u116 Z2886 116),(R Z7236 u82 82),(R u116 Z2886 116),(R u116 Z2886 116)⟩,(R Z4116 u76 76)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4900 u112 112),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1235,Z5735,Z1235,Z1235⟩,⟨Z2143,Z6603,Z2143,Z2143⟩,⟨(R u63 Z3247 63),Z7665,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z5037 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1438,Z6006,Z1438,Z1438⟩,⟨Z2358,Z6839,Z2358,Z2358⟩,Z3491⟩,⟨⟨Z705,Z5260,Z705,Z705⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6178 u82 82) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u116 (R (R Z2697 u100 100) u114 114) 116),Z7097,(R u116 (R (R Z2697 u100 100) u114 114) 116),(R u116 (R (R Z2697 u100 100) u114 114) 116)⟩,Z3756⟩,⟨⟨Z934,(R (R (R Z5414 u22 22) u86 86) u112 112),Z934,Z934⟩,⟨(R u102 Z1971 102),(R Z6388 u88 88),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u113 Z2955 113),Z7336,(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R (R Z4406 u90 90) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4482,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z948,(R Z5424 u90 90),Z948,Z948⟩,⟨(R u102 Z1976 102),Z6406,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u122 Z3003 122),(R Z7399 u88 88),(R u122 Z3003 122),(R u122 Z3003 122)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4915 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1256,(R Z5749 u112 112),Z1256,Z1256⟩,⟨Z2154,Z6623,Z2154,Z2154⟩,⟨(R u127 Z3252 127),Z7676,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z5044 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1446 u76 76) u90 90),Z6030,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R Z2370 u38 38),(R Z6887 u88 88),(R Z2370 u38 38),(R Z2370 u38 38)⟩,Z3500⟩,⟨⟨Z715,Z5267,Z715,Z715⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6188 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2719 49),Z7110,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4710 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z982,(R Z5513 u90 90),Z982,Z982⟩,⟨Z2030,Z6463,Z2030,Z2030⟩,⟨(R (R Z3093 u52 52) u58 58),(R Z7510 u88 88),(R (R Z3093 u52 52) u58 58),(R (R Z3093 u52 52) u58 58)⟩⟩,⟨⟨Z284,(R (R (R Z4937 u22 22) u76 76) u86 86),Z284,Z284⟩,⟨Z1296,Z5845,Z1296,Z1296⟩,⟨(R Z2238 u108 108),Z6721,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u63 Z3272 63)⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5083 u22 22) u86 86),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1499,Z6068,Z1499,Z1499⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6952 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3575⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5323 u22 22) u86 86) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u36 Z1822 36),(R Z6219 u82 82),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2779 u22 22) u38 38),Z7143,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4787 u22 22) u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1072 u86 86),(R (R Z5562 u90 90) u112 112),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2083,Z6526,Z2083,Z2083⟩,⟨(R u127 Z3163 127),(R Z7555 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4962 u76 76) u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1392,Z5955,Z1392,Z1392⟩,⟨(R u44 (R u36 Z2256 36) 44),(R Z6794 u88 88),(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,Z3352⟩,⟨⟨(R u44 Z581 44),Z5147,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1536,(R Z6114 u88 88),Z1536,Z1536⟩,⟨(R u113 Z2533 113),(R Z7041 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3642⟩,⟨⟨(R u15 Z760 15),(R (R Z5349 u22 22) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1901 102),(R Z6294 u88 88),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2849 127),(R (R Z7206 u82 82) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,(R (R (R Z4060 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4877,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1181,(R Z5639 u112 112),Z1181,Z1181⟩,⟨Z2122,Z6563,Z2122,Z2122⟩,⟨Z3217,Z7646,Z3217,Z3217⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4987 u76 76) u112 112),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1408,Z5988,Z1408,Z1408⟩,⟨Z2342,Z6821,Z2342,Z2342⟩,Z3451⟩,⟨⟨Z683,Z5211,Z683,Z683⟩,⟨Z1617,Z6137,Z1617,Z1617⟩,⟨(R u113 Z2632 113),Z7071,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3703⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5399 u22 22) u86 86) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1960 102),(R Z6362 u88 88),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2909 u88 88),(R Z7265 u82 82),(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z4230⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4538 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z965,Z5457,Z965,Z965⟩,⟨Z2002,Z6412,Z2002,Z2002⟩,⟨(R u122 (R (R Z3016 u90 90) u114 114) 122),Z7425,(R u122 (R (R Z3016 u90 90) u114 114) 122),(R u122 (R (R Z3016 u90 90) u114 114) 122)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4920 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1274,Z5822,Z1274,Z1274⟩,⟨Z2171,Z6639,Z2171,Z2171⟩,⟨(R u127 Z3256 127),Z7734,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z459,(R Z5050 u76 76),Z459,Z459⟩,⟨Z1465,(R Z6036 u82 82),Z1465,Z1465⟩,⟨(R u102 Z2383 102),Z6892,(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3517⟩,⟨⟨Z719,Z5293,Z719,Z719⟩,⟨(R u102 Z1756 102),(R Z6195 u82 82),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2733 113),Z7118,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4738 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u116 Z1006 116),(R Z5518 u90 90),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2038,Z6472,Z2038,Z2038⟩,⟨(R u122 (R u116 Z3108 116) 122),(R Z7518 u88 88),(R u122 (R u116 Z3108 116) 122),(R u122 (R u116 Z3108 116) 122)⟩⟩,⟨⟨(R Z294 u86 86),(R (R (R Z4944 u22 22) u76 76) u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1305,(R Z5853 u112 112),Z1305,Z1305⟩,⟨(R u44 (R u36 Z2244 36) 44),Z6737,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,(R u127 Z3292 127)⟩,⟨⟨(R Z510 u90 90),(R Z5103 u90 90),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1504,Z6078,Z1504,Z1504⟩,⟨Z2478,Z6972,Z2478,Z2478⟩,Z3596⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5327 u22 22) u86 86) u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u44 (R u36 Z1829 36) 44),(R Z6240 u88 88),(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u102 Z2793 102),Z7150,(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4795 u22 22) u86 86) u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1130,(R Z5569 u90 90),Z1130,Z1130⟩,⟨Z2102,Z6538,Z2102,Z2102⟩,⟨Z3175,Z7571,Z3175,Z3175⟩⟩,⟨⟨Z365,(R (R Z4966 u76 76) u90 90),Z365,Z365⟩,⟨Z1396,(R Z5962 u82 82),Z1396,Z1396⟩,⟨(R u44 (R u36 Z2260 36) 44),(R Z6799 u88 88),(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,Z3373⟩,⟨⟨(R u15 Z621 15),Z5184,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1549 u90 90),Z6122,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2537 113),(R Z7045 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3651⟩,⟨⟨(R u15 Z764 15),(R (R (R Z5359 u22 22) u86 86) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1911,Z6310,Z1911,Z1911⟩,⟨Z2859,(R Z7227 u82 82),Z2859,Z2859⟩,(R Z4074 u76 76)⟩⟩,⟨⟨⟨Z179,Z4884,Z179,Z179⟩,⟨Z1190,(R Z5689 u112 112),Z1190,Z1190⟩,⟨Z2134,Z6576,Z2134,Z2134⟩,⟨(R u122 Z3222 122),Z7653,(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨Z406,(R Z5007 u76 76),Z406,Z406⟩,⟨Z1412,Z5994,Z1412,Z1412⟩,⟨Z2347,Z6827,Z2347,Z2347⟩,Z3458⟩,⟨⟨Z690,(R Z5222 u90 90),Z690,Z690⟩,⟨Z1630,Z6154,Z1630,Z1630⟩,⟨(R u113 Z2636 113),(R Z7084 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3729⟩,⟨⟨(R Z885 u22 22),(R (R Z5403 u22 22) u86 86),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u102 Z1964 102),(R Z6368 u88 88),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u49 Z2932 49),(R Z7308 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R (R Z4290 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4636 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z970,Z5485,Z970,Z970⟩,⟨Z2015,Z6450,Z2015,Z2015⟩,⟨(R u127 Z3049 127),(R Z7491 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4924 u76 76),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1285 u90 90),Z5831,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u122 Z2181 122),Z6660,(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u127 Z3260 127),Z7752,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z478,(R Z5054 u76 76),Z478,Z478⟩,⟨Z1478,Z6050,Z1478,Z1478⟩,⟨(R u102 Z2394 102),Z6897,(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3524⟩,⟨⟨Z723,Z5302,Z723,Z723⟩,⟨Z1808,(R Z6200 u82 82),Z1808,Z1808⟩,⟨(R u113 Z2744 113),Z7122,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4768 u22 22) u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1037,(R (R Z5528 u90 90) u112 112),Z1037,Z1037⟩,⟨(R u36 Z2048 36),Z6500,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u63 Z3127 63),(R Z7532 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R Z4949 u22 22) u76 76) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1355,(R Z5863 u112 112),Z1355,Z1355⟩,⟨(R u44 Z2248 44),(R Z6753 u82 82),(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u79 Z550 79),(R (R Z5111 u90 90) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1512,Z6088,Z1512,Z1512⟩,⟨(R u49 Z2512 49),Z6976,(R u49 Z2512 49),(R u49 Z2512 49)⟩,Z3618⟩,⟨⟨(R u79 Z751 79),(R (R (R (R Z5336 u22 22) u86 86) u90 90) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1871,Z6254,Z1871,Z1871⟩,⟨(R u63 Z2815 63),Z7161,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4800,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1142,(R (R Z5582 u90 90) u112 112),Z1142,Z1142⟩,⟨Z2108,Z6544,Z2108,Z2108⟩,⟨(R u122 Z3208 122),Z7590,(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨Z378,(R (R Z4974 u76 76) u90 90),Z378,Z378⟩,⟨Z1400,Z5968,Z1400,Z1400⟩,⟨Z2295,Z6808,Z2295,Z2295⟩,Z3380⟩,⟨⟨(R u79 Z647 79),(R (R Z5193 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6127,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2548 49),(R Z7051 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3666⟩,⟨⟨(R u15 Z768 15),(R (R (R Z5369 u22 22) u86 86) u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1952 102),Z6335,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2883,(R Z7231 u82 82),Z2883,Z2883⟩,(R (R Z4106 u76 76) u112 112)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4894 u112 112),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1200,Z5732,Z1200,Z1200⟩,⟨(R u44 Z2138 44),Z6587,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u63 Z3239 63),Z7660,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z5011 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1425,Z5999,Z1425,Z1425⟩,⟨Z2352,Z6832,Z2352,Z2352⟩,Z3467⟩,⟨⟨Z695,Z5240,Z695,Z695⟩,⟨(R Z1656 u88 88),(R Z6170 u82 82),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u116 Z2691 116),(R Z7088 u88 88),(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3743⟩,⟨⟨(R Z889 u22 22),(R (R Z5411 u22 22) u86 86),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u102 Z1968 102),(R Z6375 u88 88),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u122 (R u113 Z2947 113) 122),Z7333,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩,(R (R Z4302 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4678 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z975,(R Z5503 u112 112),Z975,Z975⟩,⟨Z2025,Z6456,Z2025,Z2025⟩,⟨(R u127 Z3057 127),(R Z7503 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4931 u76 76),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1290,(R Z5839 u112 112),Z1290,Z1290⟩,⟨Z2229,Z6696,Z2229,Z2229⟩,(R u63 Z3266 63)⟩,⟨⟨Z484,(R (R Z5073 u22 22) u86 86),Z484,Z484⟩,⟨Z1494,Z6062,Z1494,Z1494⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6907 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3557⟩,⟨⟨(R u15 Z734 15),(R (R Z5314 u22 22) u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1815 u100 100),(R Z6208 u82 82),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2775 u22 22),Z7137,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4781,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1048 u22 22),(R (R Z5538 u90 90) u112 112),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u102 Z2060 102),Z6507,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u127 Z3152 127),(R Z7544 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4955 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1381,(R Z5870 u112 112),Z1381,Z1381⟩,⟨(R u44 Z2252 44),Z6767,(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3324⟩,⟨⟨(R u79 Z557 79),(R Z5134 u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1522 u22 22),(R Z6104 u82 82),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u49 Z2524 49),Z6994,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3635⟩,⟨⟨(R u79 Z755 79),(R (R Z5341 u22 22) u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1896 u38 38),Z6266,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2840 127),(R Z7181 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,(R Z4034 u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4827,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1176 u88 88),(R Z5604 u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2113,Z6554,Z2113,Z2113⟩,⟨Z3212,Z7636,Z3212,Z3212⟩⟩,⟨⟨Z392,(R (R Z4978 u76 76) u90 90),Z392,Z392⟩,⟨Z1404,Z5979,Z1404,Z1404⟩,⟨Z2326,Z6816,Z2326,Z2326⟩,Z3405⟩,⟨⟨(R u79 Z658 79),(R (R Z5202 u22 22) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6132,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z7060,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3688⟩,⟨⟨(R u79 Z792 79),(R (R (R Z5393 u22 22) u86 86) u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1956 102),(R Z6352 u88 88),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u116 Z2891 116),(R Z7241 u82 82),(R u116 Z2891 116),(R u116 Z2891 116)⟩,Z4158⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z4905 u22 22) u76 76) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1236,(R Z5739 u112 112),Z1236,Z1236⟩,⟨Z2145,Z6604,Z2145,Z2145⟩,⟨(R u127 Z3248 127),Z7667,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5038 u76 76) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1441 u76 76) u90 90),Z6007,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2360,Z6841,Z2360,Z2360⟩,Z3493⟩,⟨⟨Z708,Z5261,Z708,Z708⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6180 u82 82) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u116 (R (R Z2699 u100 100) u114 114) 116),Z7100,(R u116 (R (R Z2699 u100 100) u114 114) 116),(R u116 (R (R Z2699 u100 100) u114 114) 116)⟩,Z3759⟩,⟨⟨Z935,(R (R Z5415 u22 22) u86 86),Z935,Z935⟩,⟨(R u102 Z1972 102),(R Z6394 u88 88),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u113 Z2956 113),Z7339,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4426⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4498 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z951,(R Z5430 u90 90),Z951,Z951⟩,⟨Z1977,Z6408,Z1977,Z1977⟩,⟨(R u122 (R Z3012 u114 114) 122),(R Z7404 u88 88),(R u122 (R Z3012 u114 114) 122),(R u122 (R Z3012 u114 114) 122)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4916 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1259,Z5750,Z1259,Z1259⟩,⟨(R u122 Z2168 122),Z6624,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u127 Z3253 127),Z7683,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z5045 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1447,Z6031,Z1447,Z1447⟩,⟨(R Z2372 u38 38),Z6889,(R Z2372 u38 38),(R Z2372 u38 38)⟩,Z3503⟩,⟨⟨Z716,(R Z5288 u112 112),Z716,Z716⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6190 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2727 113),Z7111,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3810⟩⟩,⟨⟨⟨Z35,(R Z4714 u112 112),Z35,Z35⟩,⟨Z984,(R Z5514 u90 90),Z984,Z984⟩,⟨(R u36 Z2035 36),Z6467,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u122 (R u116 Z3099 116) 122),(R Z7512 u88 88),(R u122 (R u116 Z3099 116) 122),(R u122 (R u116 Z3099 116) 122)⟩⟩,⟨⟨(R u102 Z286 102),(R (R (R (R Z4938 u22 22) u76 76) u86 86) u90 90),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1299,(R Z5847 u112 112),Z1299,Z1299⟩,⟨(R Z2240 u108 108),(R Z6734 u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u63 Z3273 63)⟩,⟨⟨(R Z507 u76 76),(R (R (R Z5084 u22 22) u86 86) u112 112),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1500,Z6070,Z1500,Z1500⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6955 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3579⟩,⟨⟨(R u79 Z744 79),(R (R Z5324 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u44 (R u36 Z1823 36) 44),(R Z6220 u82 82),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨Z2781,Z7145,Z2781,Z2781⟩,Z3868⟩⟩,⟨⟨⟨Z88,(R (R Z4788 u22 22) u86 86),Z88,Z88⟩,⟨(R Z1074 u86 86),(R Z5563 u90 90),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2084,Z6534,Z2084,Z2084⟩,⟨(R u127 Z3164 127),(R Z7562 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4963 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1393,Z5958,Z1393,Z1393⟩,⟨(R u44 (R u36 Z2257 36) 44),(R Z6795 u88 88),(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,Z3355⟩,⟨⟨Z582,(R Z5174 u112 112),Z582,Z582⟩,⟨Z1542,(R Z6116 u88 88),Z1542,Z1542⟩,⟨(R u113 Z2534 113),(R Z7042 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3644⟩,⟨⟨(R u15 Z761 15),(R (R Z5350 u22 22) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1905 102),Z6298,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2850 127),(R (R Z7208 u82 82) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,(R Z4062 u76 76)⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4878,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1187,(R Z5643 u112 112),Z1187,Z1187⟩,⟨Z2130,Z6571,Z2130,Z2130⟩,⟨Z3218,Z7648,Z3218,Z3218⟩⟩,⟨⟨(R Z403 u88 88),(R Z4988 u76 76),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1409,Z5990,Z1409,Z1409⟩,⟨Z2343,Z6822,Z2343,Z2343⟩,Z3452⟩,⟨⟨Z686,(R Z5218 u112 112),Z686,Z686⟩,⟨Z1623,Z6139,Z1623,Z1623⟩,⟨(R u113 Z2633 113),Z7075,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3704⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5400 u22 22) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1961 102),(R Z6363 u88 88),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2912,(R Z7272 u82 82),Z2912,Z2912⟩,(R Z4238 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4546,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z966,(R Z5460 u112 112),Z966,Z966⟩,⟨Z2004,Z6416,Z2004,Z2004⟩,⟨(R u122 (R (R Z3017 u90 90) u114 114) 122),Z7427,(R u122 (R (R Z3017 u90 90) u114 114) 122),(R u122 (R (R Z3017 u90 90) u114 114) 122)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4921 u22 22) u76 76) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1277,(R Z5824 u112 112),Z1277,Z1277⟩,⟨(R u122 Z2172 122),Z6640,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u127 Z3257 127),Z7741,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z471,(R (R Z5051 u76 76) u112 112),Z471,Z471⟩,⟨Z1467,Z6042,Z1467,Z1467⟩,⟨Z2384,Z6893,Z2384,Z2384⟩,Z3519⟩,⟨⟨Z720,(R Z5294 u112 112),Z720,Z720⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z6196 u82 82),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u113 Z2738 113),Z7119,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4745 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u116 Z1016 116),(R Z5519 u90 90),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z2039,Z6488,Z2039,Z2039⟩,⟨(R u122 Z3110 122),(R Z7522 u88 88),(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨Z300,(R (R (R Z4945 u22 22) u76 76) u86 86),Z300,Z300⟩,⟨Z1341,(R Z5857 u112 112),Z1341,Z1341⟩,⟨(R u44 Z2245 44),Z6738,(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R u127 Z3294 127)⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z5104 u90 90),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1506,Z6079,Z1506,Z1506⟩,⟨(R u49 Z2509 49),Z6973,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3602⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5328 u22 22) u86 86) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1831 36),Z6242,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R Z2801 u86 86) u114 114),Z7152,(R (R Z2801 u86 86) u114 114),(R (R Z2801 u86 86) u114 114)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4796 u22 22) u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1135,(R (R Z5573 u90 90) u112 112),Z1135,Z1135⟩,⟨Z2104,Z6539,Z2104,Z2104⟩,⟨Z3177,Z7578,Z3177,Z3177⟩⟩,⟨⟨Z367,(R (R Z4968 u76 76) u90 90),Z367,Z367⟩,⟨Z1397,(R Z5963 u82 82),Z1397,Z1397⟩,⟨(R u44 Z2261 44),(R Z6802 u88 88),(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3375⟩,⟨⟨(R u15 Z622 15),Z5186,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1551 u86 86) u90 90),Z6123,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2538 113),(R Z7046 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3661⟩,⟨⟨(R u15 Z765 15),(R (R Z5360 u22 22) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1913,Z6311,Z1913,Z1913⟩,⟨Z2875,(R Z7228 u82 82),Z2875,Z2875⟩,(R Z4078 u76 76)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4885 u112 112),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1191,(R Z5704 u112 112),Z1191,Z1191⟩,⟨Z2135,Z6579,Z2135,Z2135⟩,⟨Z3227,Z7654,Z3227,Z3227⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z5008 u76 76) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1413,Z5995,Z1413,Z1413⟩,⟨Z2348,Z6829,Z2348,Z2348⟩,Z3460⟩,⟨⟨Z691,(R Z5224 u90 90),Z691,Z691⟩,⟨Z1631,Z6155,Z1631,Z1631⟩,⟨(R u116 Z2678 116),(R Z7085 u88 88),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3735⟩,⟨⟨(R Z886 u22 22),(R (R (R Z5404 u22 22) u86 86) u112 112),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R u102 Z1965 102),(R Z6370 u88 88),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u122 (R u113 Z2940 113) 122),(R Z7313 u88 88),(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩,(R (R Z4294 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4638,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z971,(R Z5490 u112 112),Z971,Z971⟩,⟨Z2016,Z6452,Z2016,Z2016⟩,⟨(R u127 Z3050 127),(R Z7494 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4926 u76 76),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1286 u90 90),(R Z5832 u112 112),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u122 Z2182 122),Z6668,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u127 Z3261 127),Z7792,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z481,(R Z5055 u76 76),Z481,Z481⟩,⟨Z1480,Z6054,Z1480,Z1480⟩,⟨(R Z2397 u112 112),Z6899,(R Z2397 u112 112),(R Z2397 u112 112)⟩,Z3525⟩,⟨⟨(R u15 Z728 15),(R Z5307 u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1812 u100 100),(R Z6203 u82 82),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2745 113),Z7124,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4769,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1038,(R Z5531 u90 90),Z1038,Z1038⟩,⟨(R u36 Z2049 36),Z6502,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u63 Z3128 63),(R Z7535 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z328 79),(R (R (R Z4950 u22 22) u76 76) u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1356,(R Z5864 u112 112),Z1356,Z1356⟩,⟨(R u44 Z2249 44),(R Z6757 u82 82),(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3317⟩,⟨⟨(R u79 Z551 79),(R Z5114 u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1513,Z6095,Z1513,Z1513⟩,⟨(R u49 Z2514 49),Z6978,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3619⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5337 u22 22) u86 86) u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1892 u38 38),Z6255,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2826 63),Z7168,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4802,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1167,(R (R Z5583 u90 90) u112 112),Z1167,Z1167⟩,⟨Z2109,Z6546,Z2109,Z2109⟩,⟨(R u122 Z3209 122),Z7595,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨Z380,(R (R (R Z4975 u76 76) u90 90) u112 112),Z380,Z380⟩,⟨Z1401,(R Z5974 u88 88),Z1401,Z1401⟩,⟨Z2300,Z6810,Z2300,Z2300⟩,Z3395⟩,⟨⟨(R u79 Z648 79),(R (R Z5195 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6128,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2551 49),(R Z7054 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3670⟩,⟨⟨Z784,(R (R Z5370 u22 22) u86 86),Z784,Z784⟩,⟨(R u102 Z1953 102),Z6336,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R Z2884 u52 52),(R Z7232 u82 82),(R Z2884 u52 52),(R Z2884 u52 52)⟩,(R (R Z4108 u76 76) u112 112)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4897,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1201,Z5733,Z1201,Z1201⟩,⟨(R u44 Z2140 44),Z6588,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u63 Z3242 63),Z7661,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z429,(R (R Z5032 u76 76) u112 112),Z429,Z429⟩,⟨Z1427,Z6003,Z1427,Z1427⟩,⟨Z2354,Z6835,Z2354,Z2354⟩,Z3472⟩,⟨⟨Z702,(R Z5243 u112 112),Z702,Z702⟩,⟨(R Z1657 u88 88),(R Z6172 u82 82),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u116 (R (R Z2694 u100 100) u114 114) 116),(R Z7091 u88 88),(R u116 (R (R Z2694 u100 100) u114 114) 116),(R u116 (R (R Z2694 u100 100) u114 114) 116)⟩,Z3745⟩,⟨⟨Z917,(R (R (R Z5412 u22 22) u86 86) u112 112),Z917,Z917⟩,⟨(R u102 Z1969 102),(R Z6376 u88 88),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2952 113),Z7334,(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R (R Z4306 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4680 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z976,(R Z5504 u112 112),Z976,Z976⟩,⟨Z2027,Z6458,Z2027,Z2027⟩,⟨(R u127 Z3061 127),(R Z7504 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z275,(R (R Z4933 u76 76) u112 112),Z275,Z275⟩,⟨Z1291,Z5840,Z1291,Z1291⟩,⟨Z2230,Z6718,Z2230,Z2230⟩,(R u63 Z3267 63)⟩,⟨⟨Z485,(R (R (R Z5074 u22 22) u86 86) u90 90),Z485,Z485⟩,⟨Z1495,Z6063,Z1495,Z1495⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6920,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3559⟩,⟨⟨(R u15 Z739 15),(R (R Z5315 u22 22) u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1817,(R Z6210 u82 82),Z1817,Z1817⟩,⟨(R (R Z2776 u22 22) u38 38),Z7138,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4784 u22 22) u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1064,(R Z5539 u90 90),Z1064,Z1064⟩,⟨Z2066,Z6512,Z2066,Z2066⟩,⟨(R u127 Z3153 127),(R Z7546 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4958 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1388,Z5883,Z1388,Z1388⟩,⟨(R u44 (R u36 Z2253 36) 44),Z6777,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,Z3325⟩,⟨⟨Z573,Z5137,Z573,Z573⟩,⟨(R Z1525 u22 22),Z6106,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2530 113),Z7018,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3637⟩,⟨⟨(R u79 Z757 79),(R (R Z5344 u22 22) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1897,Z6267,Z1897,Z1897⟩,⟨(R u127 Z2841 127),(R Z7186 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z4038⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4835,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1177 u88 88),Z5605,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2115,Z6555,Z2115,Z2115⟩,⟨(R u122 Z3214 122),Z7643,(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨Z397,(R Z4980 u76 76),Z397,Z397⟩,⟨Z1405,Z5982,Z1405,Z1405⟩,⟨Z2327,Z6818,Z2327,Z2327⟩,Z3412⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5204 u22 22) u86 86) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6134,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z7061,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3697⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5394 u22 22) u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1957 102),(R Z6354 u88 88),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u116 Z2896 116),(R Z7248 u82 82),(R u116 Z2896 116),(R u116 Z2896 116)⟩,(R Z4198 u90 90)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4906 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1241,(R Z5743 u112 112),Z1241,Z1241⟩,⟨(R u44 Z2147 44),Z6607,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3249 127),Z7669,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z5039 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1442 u90 90),Z6016,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2364,Z6849,Z2364,Z2364⟩,Z3495⟩,⟨⟨Z709,(R Z5264 u112 112),Z709,Z709⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6182 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2700,Z7107,Z2700,Z2700⟩,Z3761⟩,⟨⟨Z939,(R (R Z5416 u22 22) u86 86),Z939,Z939⟩,⟨(R u102 Z1973 102),(R Z6395 u88 88),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u113 Z2958 113),Z7341,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4438⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4502,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z961,Z5432,Z961,Z961⟩,⟨Z1978,Z6410,Z1978,Z1978⟩,⟨(R u122 (R (R Z3013 u90 90) u114 114) 122),Z7416,(R u122 (R (R Z3013 u90 90) u114 114) 122),(R u122 (R (R Z3013 u90 90) u114 114) 122)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4917 u76 76) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1260,Z5818,Z1260,Z1260⟩,⟨Z2169,Z6631,Z2169,Z2169⟩,⟨(R u127 Z3254 127),Z7688,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z5046 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1452,(R Z6034 u82 82),Z1452,Z1452⟩,⟨(R u102 Z2379 102),Z6890,(R u102 Z2379 102),(R u102 Z2379 102)⟩,Z3505⟩,⟨⟨Z717,Z5289,Z717,Z717⟩,⟨Z1712,(R Z6192 u82 82),Z1712,Z1712⟩,⟨(R u113 Z2731 113),Z7114,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4716 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z987,(R Z5515 u90 90),Z987,Z987⟩,⟨(R u36 Z2036 36),Z6468,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u122 Z3101 122),(R Z7513 u88 88),(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨(R u102 Z288 102),(R (R (R Z4939 u22 22) u76 76) u86 86),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1300,(R Z5848 u112 112),Z1300,Z1300⟩,⟨Z2241,Z6735,Z2241,Z2241⟩,(R u63 Z3274 63)⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z5085 u22 22) u86 86),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1501,Z6071,Z1501,Z1501⟩,⟨(R u44 Z2465 44),(R Z6957 u88 88),(R u44 Z2465 44),(R u44 Z2465 44)⟩,Z3585⟩,⟨⟨(R u79 Z745 79),(R (R Z5325 u22 22) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u36 Z1825 36),(R Z6226 u82 82),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u102 Z2782 102),Z7146,(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4791 u22 22) u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1075,(R Z5567 u90 90),Z1075,Z1075⟩,⟨Z2096,Z6535,Z2096,Z2096⟩,⟨(R u127 Z3165 127),Z7567,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z353,(R Z4964 u76 76),Z353,Z353⟩,⟨Z1394,Z5959,Z1394,Z1394⟩,⟨(R u44 Z2258 44),(R Z6796 u88 88),(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3357⟩,⟨⟨(R u44 Z584 44),Z5176,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R (R Z1547 u86 86) u90 90),Z6118,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2535 113),(R Z7043 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3645⟩,⟨⟨(R u15 Z762 15),(R (R Z5352 u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1906 102),Z6302,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2852 127),(R (R Z7213 u82 82) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,(R (R Z4066 u76 76) u90 90)⟩⟩,⟨⟨⟨Z162,(R Z4879 u112 112),Z162,Z162⟩,⟨Z1188,(R Z5649 u112 112),Z1188,Z1188⟩,⟨Z2131,Z6574,Z2131,Z2131⟩,⟨(R u122 Z3220 122),Z7650,(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4989 u76 76),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1410,Z5991,Z1410,Z1410⟩,⟨Z2344,Z6823,Z2344,Z2344⟩,Z3455⟩,⟨⟨Z688,Z5219,Z688,Z688⟩,⟨Z1625,Z6143,Z1625,Z1625⟩,⟨(R u113 Z2634 113),(R Z7082 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3706⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5401 u22 22) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1962 102),(R Z6364 u88 88),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u49 Z2927 49),(R Z7274 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩,(R (R Z4266 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4630,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z967,Z5461,Z967,Z967⟩,⟨Z2009,Z6423,Z2009,Z2009⟩,⟨(R u63 Z3025 63),Z7446,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z244,(R Z4922 u76 76),Z244,Z244⟩,⟨(R Z1282 u90 90),Z5825,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u122 Z2179 122),Z6647,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u127 Z3258 127),Z7748,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z472,(R (R Z5052 u76 76) u112 112),Z472,Z472⟩,⟨Z1470,Z6043,Z1470,Z1470⟩,⟨(R u102 Z2391 102),Z6894,(R u102 Z2391 102),(R u102 Z2391 102)⟩,Z3521⟩,⟨⟨Z721,Z5298,Z721,Z721⟩,⟨(R u36 Z1770 36),(R Z6198 u82 82),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2739 113),Z7120,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4747 u76 76) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z5521 u90 90),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2040,Z6494,Z2040,Z2040⟩,⟨(R u122 (R u116 Z3112 116) 122),(R Z7524 u88 88),(R u122 (R u116 Z3112 116) 122),(R u122 (R u116 Z3112 116) 122)⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4946 u22 22) u76 76) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1343,(R Z5858 u112 112),Z1343,Z1343⟩,⟨(R u44 Z2246 44),(R (R Z6750 u82 82) u88 88),(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u15 Z518 15),(R Z5108 u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1507,Z6086,Z1507,Z1507⟩,⟨(R u49 Z2510 49),Z6974,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3613⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5329 u22 22) u86 86) u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u44 (R u36 Z1833 36) 44),Z6246,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨Z2806,Z7154,Z2806,Z2806⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4797 u22 22) u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1136,(R (R Z5577 u90 90) u112 112),Z1136,Z1136⟩,⟨Z2105,Z6541,Z2105,Z2105⟩,⟨Z3197,Z7581,Z3197,Z3197⟩⟩,⟨⟨Z369,(R (R Z4972 u76 76) u90 90),Z369,Z369⟩,⟨Z1398,(R Z5964 u82 82),Z1398,Z1398⟩,⟨(R u44 (R u36 Z2262 36) 44),(R Z6804 u88 88),(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,Z3376⟩,⟨⟨(R u79 Z645 79),(R Z5189 u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1552 u86 86) u90 90),Z6124,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R (R u113 Z2540 113) u114 114),(R Z7047 u82 82),(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,Z3663⟩,⟨⟨(R u15 Z766 15),(R (R Z5362 u22 22) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1923,Z6318,Z1923,Z1923⟩,⟨(R Z2880 u52 52),(R Z7229 u82 82),(R Z2880 u52 52),(R Z2880 u52 52)⟩,(R Z4098 u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4888,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1192,(R Z5728 u112 112),Z1192,Z1192⟩,⟨Z2136,Z6580,Z2136,Z2136⟩,⟨(R u63 Z3234 63),Z7656,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z5009 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1414,Z5996,Z1414,Z1414⟩,⟨Z2349,Z6830,Z2349,Z2349⟩,Z3463⟩,⟨⟨Z692,Z5236,Z692,Z692⟩,⟨(R Z1653 u88 88),Z6156,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u116 Z2680 116),(R Z7086 u88 88),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3737⟩,⟨⟨(R Z887 u22 22),(R (R Z5407 u22 22) u86 86),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u102 Z1966 102),(R Z6371 u88 88),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u122 (R u113 Z2943 113) 122),(R Z7318 u88 88),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩,(R (R (R Z4298 u22 22) u86 86) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4646,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z972,Z5491,Z972,Z972⟩,⟨Z2022,Z6454,Z2022,Z2022⟩,⟨(R u127 Z3051 127),(R Z7501 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4929 u76 76),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1287,(R Z5834 u112 112),Z1287,Z1287⟩,⟨(R Z2184 u108 108),Z6694,(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u127 Z3263 127)⟩,⟨⟨Z482,Z5066,Z482,Z482⟩,⟨Z1481,Z6056,Z1481,Z1481⟩,⟨Z2401,(R (R Z6903 u82 82) u88 88),Z2401,Z2401⟩,Z3553⟩,⟨⟨(R u15 Z730 15),Z5311,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1813 u100 100),(R Z6206 u82 82),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2750,Z7126,Z2750,Z2750⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4773,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1045 u22 22),(R Z5535 u90 90),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2050,Z6503,Z2050,Z2050⟩,⟨(R u63 Z3140 63),(R Z7537 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z4951 u22 22) u76 76) u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1364,(R Z5865 u112 112),Z1364,Z1364⟩,⟨(R u44 (R u36 Z2250 36) 44),(R Z6762 u82 82),(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,Z3318⟩,⟨⟨(R u79 Z555 79),(R Z5123 u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1516,(R Z6102 u82 82),Z1516,Z1516⟩,⟨(R u49 Z2515 49),Z6980,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3620⟩,⟨⟨(R u79 Z753 79),(R (R (R Z5339 u22 22) u86 86) u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1893 u38 38),Z6256,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2834 127),(R Z7176 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,(R (R Z3986 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4806,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1168,(R Z5585 u90 90),Z1168,Z1168⟩,⟨Z2110,Z6547,Z2110,Z2110⟩,⟨(R u122 Z3210 122),Z7598,(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨Z386,(R (R Z4976 u76 76) u90 90),Z386,Z386⟩,⟨Z1402,(R Z5975 u88 88),Z1402,Z1402⟩,⟨Z2318,Z6811,Z2318,Z2318⟩,Z3397⟩,⟨⟨(R u79 Z656 79),(R (R Z5197 u22 22) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6130,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2594,Z7056,Z2594,Z2594⟩,Z3680⟩,⟨⟨(R u79 Z786 79),(R (R Z5371 u22 22) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1954 102),Z6342,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R Z2885 u52 52),(R Z7234 u82 82),(R Z2885 u52 52),(R Z2885 u52 52)⟩,(R Z4114 u76 76)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z4898 u112 112),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1202,(R Z5734 u112 112),Z1202,Z1202⟩,⟨Z2141,Z6596,Z2141,Z2141⟩,⟨(R u63 Z3244 63),Z7663,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z5036 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1429,Z6004,Z1429,Z1429⟩,⟨Z2355,Z6837,Z2355,Z2355⟩,Z3488⟩,⟨⟨Z703,Z5245,Z703,Z703⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6174 u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u116 (R (R Z2696 u100 100) u114 114) 116),(R Z7093 u88 88),(R u116 (R (R Z2696 u100 100) u114 114) 116),(R u116 (R (R Z2696 u100 100) u114 114) 116)⟩,Z3746⟩,⟨⟨Z922,(R (R (R Z5413 u22 22) u86 86) u112 112),Z922,Z922⟩,⟨(R u102 Z1970 102),(R Z6386 u88 88),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2953 113),Z7335,(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4354 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4694 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z978,(R Z5509 u90 90),Z978,Z978⟩,⟨Z2028,Z6459,Z2028,Z2028⟩,⟨(R u127 Z3063 127),(R Z7505 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4934 u76 76),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1293,Z5842,Z1293,Z1293⟩,⟨(R Z2236 u108 108),Z6719,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u63 Z3268 63)⟩,⟨⟨Z492,(R (R Z5077 u22 22) u86 86),Z492,Z492⟩,⟨Z1496,Z6066,Z1496,Z1496⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6947 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3560⟩,⟨⟨(R u15 Z741 15),(R (R Z5316 u22 22) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u36 Z1819 36),(R Z6212 u82 82),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R Z2777 u22 22) u38 38),Z7139,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4785 u22 22) u86 86) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1070 u86 86),(R Z5540 u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u102 Z2072 102),Z6518,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u127 Z3154 127),(R Z7548 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4959 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1389,Z5915,Z1389,Z1389⟩,⟨(R u44 Z2254 44),Z6781,(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3327⟩,⟨⟨Z579,Z5141,Z579,Z579⟩,⟨Z1529,Z6108,Z1529,Z1529⟩,⟨(R u113 Z2531 113),(R Z7037 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3639⟩,⟨⟨Z758,(R (R Z5345 u22 22) u86 86),Z758,Z758⟩,⟨(R u102 Z1899 102),Z6278,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2846 127),(R (R Z7203 u82 82) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,(R Z4054 u76 76)⟩⟩,⟨⟨⟨Z141,Z4852,Z141,Z141⟩,⟨(R Z1179 u88 88),Z5606,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2116,Z6556,Z2116,Z2116⟩,⟨(R u122 Z3215 122),Z7644,(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4984 u76 76),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1406,Z5983,Z1406,Z1406⟩,⟨Z2331,Z6819,Z2331,Z2331⟩,Z3417⟩,⟨⟨(R u79 Z660 79),(R (R Z5205 u22 22) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6135,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z7064,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3699⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5397 u22 22) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1958 102),(R Z6356 u88 88),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u116 Z2897 116),(R Z7250 u82 82),(R u116 Z2897 116),(R u116 Z2897 116)⟩,Z4202⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4910 u76 76),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1247,(R Z5747 u112 112),Z1247,Z1247⟩,⟨(R u44 Z2149 44),Z6615,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3250 127),Z7671,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z5041 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1443 u76 76) u90 90),Z6022,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2367,Z6879,Z2367,Z2367⟩,Z3496⟩,⟨⟨Z711,Z5265,Z711,Z711⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6184 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2706 49),Z7108,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3762⟩,⟨⟨Z940,(R Z5418 u90 90),Z940,Z940⟩,⟨(R u102 Z1974 102),Z6402,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u122 Z2992 122),Z7355,(R u122 Z2992 122),(R u122 Z2992 122)⟩,(R Z4454 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21319 ok21319)
