import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s34625 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309863) (lf 972888576092618788) (lf 57349)) (node (lf 127005338427527) (lf 10469507100) (lf 127005338427527) (lf 127005338427527)) (node (lf 14832672909) (lf 1135043453861691476) (lf 14832672909) (lf 14832672909)) (node (lf 132507057823917) (lf 1099005865245966440) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 2885787659) (lf 3391829) (lf 8707691962986127622194) (lf 2885787659)) (node (lf 92487031301390908245950482) (lf 102266258800686) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 103367511432038939215052822) (lf 12818087956) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727329415253) (lf 134149546344456) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1204243) (lf 3539325) (lf 120959567364166) (lf 1204243)) (node (lf 136901614297269) (lf 136353804124246) (lf 136901614297269) (lf 136901614297269)) (node (lf 68725718556701) (lf 909818390569893926) (lf 68725718556701) (lf 68725718556701)) (node (lf 141303956185273) (lf 8560172032700990390284) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10477894764999764770828) (lf 102265520914490) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 8486430125394151096454) (lf 1135006070466150452) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047274535) (lf 16375513183) (lf 7047274535) (lf 7047274535)) (node (lf 2023647) (lf 990907372917112852) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1335435) (lf 3473719) (lf 1099008059235991588) (lf 1335435)) (node (lf 102815948431499) (lf 810733700471226396) (lf 102815948431499) (lf 102815948431499)) (node (lf 16174932113) (lf 860280996443275272) (lf 16174932113) (lf 16174932113)) (node (lf 16175194319) (lf 882780298318872584) (lf 16175194319) (lf 16175194319))) (node (node (lf 9887652990688889487364) (lf 3293533) (lf 9002983983354093436978) (lf 9887652990688889487364)) (node (lf 31339638579221) (lf 138550545711156) (lf 31339638579221) (lf 31339638579221)) (node (lf 48934106603593) (lf 111063492804628) (lf 48934106603593) (lf 48934106603593)) (node (lf 139104664461493) (lf 8560235080896750436360) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10182836931262867980292) (lf 89619862028304) (lf 129757136912476) (lf 10182836931262867980292)) (node (lf 1126004372998078618) (lf 7379535393577343860780) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 12987084341976450695256) (lf 882803389875388466) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 16980599019) (lf 115454224138260) (lf 16980599019) (lf 16980599019))) (node (node (lf 188431) (lf 1135039058432458864) (lf 188431) (lf 188431)) (node (lf 12101532535098123534344) (lf 113255335444544) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 66528037642313) (lf 1062972120760156228) (lf 66528037642313) (lf 66528037642313)) (node (lf 17249050873) (lf 972868784883023908) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 107761535877253) (lf 3473729) (lf 129753513033766) (lf 107761535877253)) (node (lf 15906218155) (lf 8855337961075482624028) (lf 15906218155) (lf 15906218155)) (node (lf 1089990970954113218) (lf 1044940126038065160) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 132507192107241) (lf 945830694041714696) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1140973575) (lf 3211625) (lf 8560172056890246201400) (lf 1140973575)) (node (lf 134152768102578) (lf 12483035194) (lf 134152768102578) (lf 134152768102578)) (node (lf 16711885015) (lf 105015306240036) (lf 16711885015) (lf 16711885015)) (node (lf 16712130743) (lf 972854491231846412) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429642887) (lf 11678277678) (lf 8117540277710028996676) (lf 14429642887)) (node (lf 614467) (lf 9150566939844758159404) (lf 614467) (lf 614467)) (node (lf 1990885) (lf 909828286174543928) (lf 1990885) (lf 1990885)) (node (lf 14020102025498824900700) (lf 972875381952888852) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 1318945) (lf 138548129792016) (lf 1318945) (lf 1318945)) (node (lf 128106595131529) (lf 981894675970031688) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080992019110461640) (lf 972888576562495562) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3293449) (lf 1062947375842476068) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355901063) (lf 3424585) (lf 127554758180906) (lf 13355901063)) (node (lf 11745468561) (lf 1134992876326617116) (lf 11745468561) (lf 11745468561)) (node (lf 64327672078421) (lf 882810539720867852) (lf 64327672078421) (lf 64327672078421)) (node (lf 7852679251) (lf 9002812823478508863496) (lf 7852679251) (lf 7852679251))) (node (node (lf 9346855575561) (lf 3195253) (lf 8560262128882793775160) (lf 9346855575561)) (node (lf 100617327796375) (lf 13422559304) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003407790235) (lf 122609640030244) (lf 138003407790235) (lf 138003407790235)) (node (lf 113643491687329514818043960) (lf 7305739392490930634764) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 3959660571) (lf 14362894422) (lf 9003056051943247773766) (lf 3959660571)) (node (lf 1026930679425286276) (lf 8043681235024925491252) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047258149) (lf 13556768842) (lf 7047258149) (lf 7047258149)) (node (lf 1007735) (lf 14496235540) (lf 1007735) (lf 1007735))) (node (node (lf 1400995) (lf 900799096754339856) (lf 1400995) (lf 1400995)) (node (lf 8634058124478159274122) (lf 1135020364117213262) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9224444023324234301610) (lf 1062964973599031378) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3391773) (lf 15570108452) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 90119) (lf 3309867) (lf 990907372917112868) (lf 90119)) (node (lf 1035923583015338118) (lf 117658213859356) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12322920488879339945998) (lf 1080983764853325914) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16980484325) (lf 630578717038575624) (lf 16980484325) (lf 16980484325))) (node (node (lf 10403029131) (lf 3424599) (lf 127555295051826) (lf 10403029131)) (node (lf 102816485367955) (lf 11677630510) (lf 102816485367955) (lf 102816485367955)) (node (lf 135804250415303) (lf 105014769303572) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727329169461) (lf 8117450172732132589576) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5570207763) (lf 3473791) (lf 118760812511306) (lf 5570207763)) (node (lf 1531963) (lf 136354072559706) (lf 1531963) (lf 1531963)) (node (lf 16980353243) (lf 1062940778773078054) (lf 16980353243) (lf 16980353243)) (node (lf 9445854497302812360888) (lf 8707754992490189996044) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 121506840682637) (lf 5637693504) (lf 121506840682637) (lf 121506840682637)) (node (lf 48933166964805) (lf 981884780365381686) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257863) (lf 1004411581708681284) (lf 15638257863) (lf 15638257863)) (node (lf 9445859000902036996286) (lf 990910671452045332) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1409359877) (lf 3277113) (lf 8117369124431514189862) (lf 1409359877)) (node (lf 129204361715851) (lf 9297969746852769595420) (lf 129204361715851) (lf 129204361715851)) (node (lf 131955221397648) (lf 14966390792) (lf 131955221397648) (lf 131955221397648)) (node (lf 16040911055) (lf 972852292208459784) (lf 16040911055) (lf 16040911055))) (node (node (lf 10537246859) (lf 3408225) (lf 107764488110136) (lf 10537246859)) (node (lf 64324987412501) (lf 113261912113206) (lf 64324987412501) (lf 64324987412501)) (node (lf 66526426882121) (lf 118760074313748) (lf 66526426882121) (lf 66526426882121)) (node (lf 1117027414004498612) (lf 8707836055084459556872) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 83418980840616371454885892) (lf 10940022812) (lf 134156257230956) (lf 83418980840616371454885892)) (node (lf 516155) (lf 1135001672419377196) (lf 516155) (lf 516155)) (node (lf 12987084341976450662432) (lf 972875382422962226) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 16846315707) (lf 129749620129812) (lf 16846315707) (lf 16846315707))) (node (node (lf 1319063) (lf 702640713149677584) (lf 1319063) (lf 1319063)) (node (lf 110514274869385) (lf 6443139136) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282196222757368004680) (lf 1004418178912763974) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3162371) (lf 11408850980) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617319431) (lf 3178821) (lf 7969876236634862157862) (lf 2617319431)) (node (lf 25841409253391) (lf 927827291588378652) (lf 25841409253391) (lf 25841409253391)) (node (lf 8929206034056095482002) (lf 105012755857420) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1974511) (lf 1062924286098178056) (lf 1974511) (lf 1974511))) (node (node (lf 3154239495) (lf 3195245) (lf 7969885253729721565240) (lf 3154239495)) (node (lf 31339772796967) (lf 13825065024) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398278219) (lf 778276) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577781943) (lf 91268860657676) (lf 16577781943) (lf 16577781943))) (node (node (lf 14564139159) (lf 524323) (lf 8560280149878373056580) (lf 14564139159)) (node (lf 1663171) (lf 95663954591790) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 990893079265796152) (lf 1990887) (lf 1990887)) (node (lf 141304224719069) (lf 882806686598234132) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 4362346513) (lf 7896017190651223769104) (lf 4362346513) (lf 4362346513)) (node (lf 128107668906121) (lf 8043744296414825070664) (lf 128107668906121) (lf 128107668906121)) (node (lf 1925227) (lf 1044946177043005514) (lf 1925227) (lf 1925227)) (node (lf 3260685) (lf 909828284765110308) (lf 3260685) (lf 3260685)))) (node (node (node (lf 40133315338247) (lf 3260747) (lf 8560172049193664806954) (lf 40133315338247)) (node (lf 11678351504) (lf 102266124582956) (lf 11678351504) (lf 11678351504)) (node (lf 64327403610133) (lf 909832137485139980) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577896691) (lf 8117396129536604045320) (lf 16577896691) (lf 16577896691))) (node (node (lf 1224996691971784716) (lf 3252619) (lf 8707908139066776682552) (lf 1224996691971784716)) (node (lf 9076653869361651925142) (lf 13825114190) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029609626) (lf 120952655151140) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905775554777) (lf 8707691942095406694412) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10537361547) (lf 16107462768) (lf 9002984000946279481426) (lf 10537361547)) (node (lf 98531217821735768226848834) (lf 7896134304032744914996) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852564549) (lf 14497079384) (lf 7852564549) (lf 7852564549)) (node (lf 909407) (lf 16375513108) (lf 909407) (lf 909407))) (node (node (lf 10773348923200854310916) (lf 79171280338960) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1663117) (lf 1135020364117311566) (lf 1663117) (lf 1663117)) (node (lf 68727060930605) (lf 990910671653404760) (lf 68727060930605) (lf 68727060930605)) (node (lf 3440927) (lf 945863679390810148) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1106053) (lf 3506479) (lf 1044953867785797668) (lf 1106053)) (node (lf 32438747504683) (lf 136349911810076) (lf 32438747504683) (lf 32438747504683)) (node (lf 13893197967) (lf 1135039055815114848) (lf 13893197967) (lf 13893197967)) (node (lf 9298240007368016167084) (lf 7231754255613330292744) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13624369291) (lf 3277145) (lf 8707746006181656166450) (lf 13624369291)) (node (lf 133603213598867) (lf 109963242962996) (lf 133603213598867) (lf 133603213598867)) (node (lf 135804116164759) (lf 101161445556244) (lf 135804116164759) (lf 135804116164759)) (node (lf 112434676543674628493180980) (lf 7748524298456525225992) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12013756563) (lf 1335363) (lf 120960372670546) (lf 12013756563)) (node (lf 11585104751532957909018) (lf 136355548954736) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 138553297944732) (lf 882810541734133802) (lf 138553297944732) (lf 138553297944732)) (node (lf 9445854496202495295672) (lf 8707836057283482812428) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 990879889489084556) (lf 927851485340483656) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 48933166964745) (lf 102260219052090) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781959) (lf 1004418178778546244) (lf 16577781959) (lf 16577781959)) (node (lf 8658067553) (lf 1044956066809085972) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 2483134469) (lf 3440955) (lf 8117396146029278461990) (lf 2483134469)) (node (lf 8633913990596238000266) (lf 85767544635420) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 102158438020456222141603906) (lf 891817738707189768) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1974385) (lf 1098953083653881864) (lf 1974385) (lf 1974385))) (node (node (lf 10537279629) (lf 3514795) (lf 120958627840056) (lf 10537279629)) (node (lf 64324987297813) (lf 131953610063926) (lf 64324987297813) (lf 64324987297813)) (node (lf 66526963769417) (lf 120952655151124) (lf 66526963769417) (lf 66526963769417)) (node (lf 8121147479) (lf 9003056017858387312648) (lf 8121147479) (lf 8121147479))) (node (node (lf 5838921751) (lf 85767544397852) (lf 8707755023276515573828) (lf 5838921751)) (node (lf 1564855) (lf 9150485875051465343020) (lf 1564855) (lf 1564855)) (node (lf 876647) (lf 1044932977064927282) (lf 876647) (lf 876647)) (node (lf 9298289549712696230074) (lf 882796790993436692) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1269911) (lf 100065222246416) (lf 1269911) (lf 1269911)) (node (lf 128107668906183) (lf 131948912312384) (lf 128107668906183) (lf 128107668906183)) (node (lf 132506789404873) (lf 990900776048754758) (lf 132506789404873) (lf 132506789404873)) (node (lf 3227907) (lf 1062942977795899428) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4765048839) (lf 3293509) (lf 8707836071577133973542) (lf 4765048839)) (node (lf 11745452199) (lf 1116978477548601372) (lf 11745452199) (lf 11745452199)) (node (lf 48933972369429) (lf 76972189581324) (lf 48933972369429) (lf 48933972369429)) (node (lf 1974509) (lf 93467615510536) (lf 1974509) (lf 1974509))) (node (node (lf 11745239183) (lf 3285391) (lf 9002902921859335503928) (lf 11745239183)) (node (lf 65424633258007) (lf 786496) (lf 65424633258007) (lf 65424633258007)) (node (lf 104576584825608357357895706) (lf 122608700391460) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 66528306077785) (lf 93467883945996) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14564139145) (lf 13423108168) (lf 9003074065242245660740) (lf 14564139145)) (node (lf 11953940565910847266882) (lf 837768492375031860) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1925315) (lf 1098983324787834936) (lf 1925315) (lf 1925315)) (node (lf 1153060609606975708) (lf 990893079265738772) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10805813393) (lf 9150404794865009737744) (lf 10805813393) (lf 10805813393)) (node (lf 12175328519692063694914) (lf 1080973869248675912) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040960235) (lf 1098989372571549770) (lf 16040960235) (lf 16040960235)) (node (lf 3408145) (lf 1062950674377408548) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1188989884648439812) (lf 3440975) (lf 8707836073776157229098) (lf 1188989884648439812)) (node (lf 16107552912) (lf 11543412780) (lf 16107552912) (lf 16107552912)) (node (lf 64327135043605) (lf 1004421473555382284) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880275) (lf 107761266884616) (lf 16577880275) (lf 16577880275))) (node (node (lf 1187983) (lf 3506553) (lf 111063828348996) (lf 1187983)) (node (lf 35737953558581) (lf 14630469716) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725987057755) (lf 129749620613156) (lf 68725987057755) (lf 68725987057755)) (node (lf 136905775325369) (lf 115458116829196) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14698111123) (lf 927836092177694764) (lf 8560280160873489334360) (lf 14698111123)) (node (lf 98531217821735768159698950) (lf 98962489638964) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443580645) (lf 14764728412) (lf 16443580645) (lf 16443580645)) (node (lf 2105583) (lf 990899676335603732) (lf 2105583) (lf 2105583))) (node (node (lf 56628540203047) (lf 981863890047156240) (lf 56628540203047) (lf 56628540203047)) (node (lf 15906463885) (lf 1117010363385823316) (lf 15906463885) (lf 15906463885)) (node (lf 13429788191944845590572) (lf 1099000919121363032) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3195173) (lf 1062957271447273508) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138823) (lf 3309875) (lf 1062970465587003428) (lf 1138823)) (node (lf 90068884532266470469812234) (lf 9150359765465805717532) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1695945) (lf 74773166194696) (lf 1695945) (lf 1695945)) (node (lf 7449927727) (lf 8707493781512778776584) (lf 7449927727) (lf 7449927727))) (node (node (lf 15944059559947) (lf 3490139) (lf 7969939293626715226162) (lf 15944059559947)) (node (lf 8929061900174174208146) (lf 119858847760436) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9076798002144061472918) (lf 1826836) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664576181) (lf 8707754990291166740488) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 46731190509587) (lf 837759150552727568) (lf 127557845188696) (lf 46731190509587)) (node (lf 138001260109979) (lf 7379508371979579588652) (lf 138001260109979) (lf 138001260109979)) (node (lf 778319) (lf 1062954526829281322) (lf 778319) (lf 778319)) (node (lf 8255332411) (lf 101158828146708) (lf 8255332411) (lf 8255332411))) (node (node (lf 270351) (lf 117658683703382) (lf 270351) (lf 270351)) (node (lf 57729259970569) (lf 109956800512064) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 1044942878508122180) (lf 1908841) (lf 1908841)) (node (lf 8658034753) (lf 828753594659684388) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4630814725) (lf 3350935) (lf 115459861659686) (lf 4630814725)) (node (lf 59926403964965) (lf 900805693018800156) (lf 59926403964965) (lf 59926403964965)) (node (lf 102158438020456222074355730) (lf 945860934235734024) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1657386792662171752) (lf 9127100424) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 11610988677) (lf 3260771) (lf 7305793459875714990136) (lf 11610988677)) (node (lf 134702591025331) (lf 109963645616186) (lf 134702591025331) (lf 134702591025331)) (node (lf 12691900403601495457864) (lf 129749620613140) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 7986667575) (lf 828739301008506892) (lf 7986667575) (lf 7986667575))) (node (node (lf 1761431) (lf 1080953531236483100) (lf 8117513256112264724548) (lf 1761431)) (node (lf 11806492703664705568800) (lf 1116987273641623596) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 942115) (lf 14966784056) (lf 942115) (lf 942115)) (node (lf 68727329366109) (lf 11945787412) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1237135) (lf 117657408552976) (lf 1237135) (lf 1237135)) (node (lf 15638012101) (lf 7896134315027861192776) (lf 15638012101) (lf 15638012101)) (node (lf 136904835899593) (lf 1062958370959122502) (lf 136904835899593) (lf 136904835899593)) (node (lf 3318163) (lf 945853783786012708) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355786375) (lf 3227975) (lf 107763548586026) (lf 13355786375)) (node (lf 16040452263) (lf 981870487116922908) (lf 16040452263) (lf 16040452263)) (node (lf 64327135158341) (lf 1004400582834143244) (lf 64327135158341) (lf 64327135158341)) (node (lf 2105585) (lf 8707628889501600137224) (lf 2105585) (lf 2105585))) (node (node (lf 13892706439) (lf 3457393) (lf 7969939296925250109496) (lf 13892706439)) (node (lf 101717107957911) (lf 113263120072776) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003542139035) (lf 111063492804644) (lf 138003542139035) (lf 138003542139035)) (node (lf 66527500640313) (lf 6789203536828359393292) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 118759605059720) (lf 1335380) (lf 8707836089169320017990) (lf 118759605059720)) (node (lf 11953940565910645915652) (lf 98962489475124) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1876069) (lf 14966882372) (lf 1876069) (lf 1876069)) (node (lf 1056891) (lf 13153894420) (lf 1056891) (lf 1056891))) (node (node (lf 319523) (lf 79171280175120) (lf 319523) (lf 319523)) (node (lf 99740291233317385788735498) (lf 963883575726997582) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943787) (lf 1004421478253002834) (lf 16040943787) (lf 16040943787)) (node (lf 3178773) (lf 13556596772) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13490004101) (lf 3162451) (lf 7453313365971596410930) (lf 13490004101)) (node (lf 63225610018867) (lf 131952938975276) (lf 63225610018867) (lf 63225610018867)) (node (lf 1761367) (lf 1062954524816015372) (lf 1761367) (lf 1761367)) (node (lf 16309182643) (lf 118756383326216) (lf 16309182643) (lf 16309182643))) (node (node (lf 1187981) (lf 3375485) (lf 127556503011396) (lf 1187981)) (node (lf 1405158271937331252) (lf 16912449620) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 68725718605853) (lf 12819152934) (lf 68725718605853) (lf 68725718605853)) (node (lf 136905641238745) (lf 129751768203276) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 8043618171440365453450) (lf 98966985769012) (lf 8707908158857985982556) (lf 8043618171440365453450)) (node (lf 127008023109831) (lf 8855401024664405458996) (lf 127008023109831) (lf 127008023109831)) (node (lf 16443547845) (lf 15571083368) (lf 16443547845) (lf 16443547845)) (node (lf 2056431) (lf 972886377069330452) (lf 2056431) (lf 2056431))) (node (node (lf 10847144912192639614982) (lf 1134986279256850448) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1941725) (lf 136347495694420) (lf 1941725) (lf 1941725)) (node (lf 16980484331) (lf 1098999268176199772) (lf 16980484331) (lf 16980484331)) (node (lf 3326245) (lf 990900775847247908) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 90117) (lf 3326247) (lf 990902974870536228) (lf 90117)) (node (lf 127005875298439) (lf 109961632350236) (lf 127005875298439) (lf 127005875298439)) (node (lf 15906414733) (lf 981902372954128470) (lf 15906414733) (lf 15906414733)) (node (lf 16980517101) (lf 1099008064269221996) (lf 16980517101) (lf 16980517101))) (node (node (lf 5033271307) (lf 3424597) (lf 107764085456946) (lf 5033271307)) (node (lf 102816619602099) (lf 11677466670) (lf 102816619602099) (lf 102816619602099)) (node (lf 119311441748167) (lf 6375637012) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727597867093) (lf 7305793433487435923464) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1543675923) (lf 3359103) (lf 127556637229126) (lf 1543675923)) (node (lf 16711622839) (lf 138552827412566) (lf 16711622839) (lf 16711622839)) (node (lf 12839492374438441861204) (lf 972868785353195558) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141303956054201) (lf 8707745985290935238668) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10478164982626875818004) (lf 1080966176089964602) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 8486466154191170060422) (lf 100061195796534) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6912794663) (lf 16376389748) (lf 6912794663) (lf 6912794663)) (node (lf 2023615) (lf 1044950569250865172) (lf 2023615) (lf 2023615)))) (node (node (node (lf 7158066364012550996100) (lf 3506487) (lf 7231889380094826070054) (lf 7158066364012550996100)) (node (lf 129205167038635) (lf 7896017197248293535772) (lf 129205167038635) (lf 129205167038635)) (node (lf 1974473) (lf 828737104602660872) (lf 1974473) (lf 1974473)) (node (lf 16175194287) (lf 891787497707831304) (lf 16175194287) (lf 16175194287))) (node (node (lf 9887652997285959254020) (lf 3342685) (lf 8560280139982768406578) (lf 9887652997285959254020)) (node (lf 64325255864371) (lf 102266795671606) (lf 64325255864371) (lf 64325255864371)) (node (lf 66526426882133) (lf 111057050353684) (lf 66526426882133) (lf 66526426882133)) (node (lf 1135043461982863588) (lf 9002956938666584981512) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10182981046450943836164) (lf 981874338628845584) (lf 134155183489116) (lf 10182981046450943836164)) (node (lf 1126004372998013082) (lf 900814488306450476) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 12986944728738600517664) (lf 1004410480989077554) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 16980599003) (lf 118753161674772) (lf 16980599003) (lf 16980599003))) (node (node (lf 778255) (lf 85771570872336) (lf 778255) (lf 778255)) (node (lf 13490512069) (lf 113256140750912) (lf 13490512069) (lf 13490512069)) (node (lf 108807751488355205487820872) (lf 1099000917779185732) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 17249050865) (lf 990883183660941348) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1105927) (lf 3506497) (lf 134151559610406) (lf 1105927)) (node (lf 15906218125) (lf 9150485866255372320796) (lf 15906218125) (lf 15906218125)) (node (lf 981902380672499858) (lf 1044909887320743944) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16175194349) (lf 972852292208590856) (lf 16175194349) (lf 16175194349))) (node (node (lf 3154255887) (lf 3309929) (lf 8707746009480191049784) (lf 3154255887)) (node (lf 16376045746) (lf 131953878499386) (lf 16376045746) (lf 16376045746)) (node (lf 16711885001) (lf 122607492284452) (lf 16711885001) (lf 16711885001)) (node (lf 16577880279) (lf 1062926485121433612) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429905047) (lf 12080144436) (lf 8560262135479863541828) (lf 14429905047)) (node (lf 680003) (lf 1116987273641721900) (lf 680003) (lf 680003)) (node (lf 1876163) (lf 945860937456959544) (lf 1876163) (lf 1876163)) (node (lf 139105067245805) (lf 1044932977064558612) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 2214830097) (lf 6715425569931664982032) (lf 2214830097) (lf 2214830097)) (node (lf 15638143177) (lf 109957605916744) (lf 15638143177) (lf 15638143177)) (node (lf 1117020816129425608) (lf 1004421477716131914) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3326217) (lf 12348489764) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13356032135) (lf 3162443) (lf 129753781469226) (lf 13356032135)) (node (lf 16174669997) (lf 9298239962830412316700) (lf 16174669997) (lf 16174669997)) (node (lf 51133264076821) (lf 882782499154460684) (lf 51133264076821) (lf 51133264076821)) (node (lf 7852679219) (lf 101164197019656) (lf 7852679219) (lf 7852679219))) (node (node (lf 18143082815497) (lf 3277173) (lf 8560280143281303289912) (lf 18143082815497)) (node (lf 135801968418983) (lf 131954818023496) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029675210) (lf 118753631862820) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 113643749955258445145505848) (lf 7748461250260765179916) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 6107144219) (lf 14631067738) (lf 8707854105766852788298) (lf 6107144219)) (node (lf 1630279) (lf 900818887963639860) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 14094426194) (lf 7852630117) (lf 7852630117)) (node (lf 1007727) (lf 14764703764) (lf 1007727) (lf 1007727))) (node (node (lf 1466531) (lf 9150485859658302554128) (lf 1466531) (lf 1466531)) (node (lf 1663173) (lf 963883576398102606) (lf 1663173) (lf 1663173)) (node (lf 1941613) (lf 1062964968028889170) (lf 1941613) (lf 1941613)) (node (lf 3490077) (lf 15838576676) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 155655) (lf 3326251) (lf 1044950569250865188) (lf 155655)) (node (lf 1035927981061849222) (lf 119857237147676) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12322920488879339913230) (lf 1135026961187078234) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104127590573) (lf 6272523563778688778248) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11476770955) (lf 3473751) (lf 129754318340146) (lf 11476770955)) (node (lf 133603213615283) (lf 11677728814) (lf 133603213615283) (lf 133603213615283)) (node (lf 119311441649815) (lf 97862910623764) (lf 119311441649815) (lf 119311441649815)) (node (lf 112434676557187077582389332) (lf 8560172030501967134728) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5570453523) (lf 3506559) (lf 127556905664586) (lf 5570453523)) (node (lf 32439015923739) (lf 16107044960) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832853149) (lf 1099000915765919782) (lf 14832853149) (lf 14832853149)) (node (lf 9445854497302812229816) (lf 9002902897670079692812) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 87971467575436) (lf 10939531328) (lf 87971467575436) (lf 87971467575436)) (node (lf 57729259987013) (lf 100062001266742) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257831) (lf 909834883244310596) (lf 15638257831) (lf 15638257831)) (node (lf 2105473) (lf 1044953867785797652) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2483101701) (lf 3326265) (lf 101166210285606) (lf 2483101701)) (node (lf 6862972516324592599178) (lf 819740899725983772) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1728595) (lf 882810539452432392) (lf 1728595) (lf 1728595)) (node (lf 16040911023) (lf 990866690986377224) (lf 16040911023) (lf 16040911023))) (node (node (lf 11610988683) (lf 3440993) (lf 108863999754296) (lf 11610988683)) (node (lf 31339638464533) (lf 12214501430) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332287332425) (lf 118753631862804) (lf 53332287332425) (lf 53332287332425)) (node (lf 1135041812513980596) (lf 8560280116893024223240) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10182981059645553156100) (lf 837759151358033948) (lf 7969885260326791331908) (lf 10182981059645553156100)) (node (lf 516151) (lf 900814489111822380) (lf 516151) (lf 516151)) (node (lf 843877) (lf 1004421476105519154) (lf 843877) (lf 843877)) (node (lf 16846250203) (lf 134148203511828) (lf 16846250203) (lf 16846250203))) (node (node (lf 1319055) (lf 8855139796094808195088) (lf 1319055) (lf 1319055)) (node (lf 14564270279) (lf 136347495596096) (lf 14564270279) (lf 14564270279)) (node (lf 13282196226605860044872) (lf 972886377539240006) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3187075) (lf 882798990016725028) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764803079) (lf 3195205) (lf 9002893904764476096550) (lf 4764803079)) (node (lf 61026049810471) (lf 963856087936303132) (lf 61026049810471) (lf 61026049810471)) (node (lf 51133264076883) (lf 76972189450252) (lf 51133264076883) (lf 51133264076883)) (node (lf 16175177961) (lf 1098953083654012936) (lf 16175177961) (lf 16175177961))) (node (node (lf 5301985295) (lf 3244397) (lf 8117459206319666413624) (lf 5301985295)) (node (lf 31339772796951) (lf 688192) (lf 31339772796951) (lf 31339772796951)) (node (lf 67626206978123) (lf 1826852) (lf 67626206978123) (lf 67626206978123)) (node (lf 16577650871) (lf 7231871351402665394188) (lf 16577650871) (lf 16577650871))) (node (node (lf 12416458889) (lf 1335360) (lf 9003002007648207601732) (lf 12416458889)) (node (lf 1728707) (lf 9150485876150976970798) (lf 1728707) (lf 1728707)) (node (lf 1892547) (lf 990893079467360312) (lf 1892547) (lf 1892547)) (node (lf 139104664527069) (lf 909828284765110292) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 6509830161) (lf 819734301314039824) (lf 6509830161) (lf 6509830161)) (node (lf 8560262138234951729288) (lf 981894676372734024) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315742795) (lf 1044946171204460618) (lf 7315742795) (lf 7315742795)) (node (lf 3293453) (lf 945857082320945188) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1188959098322862084) (lf 3293515) (lf 8707746001783609655338) (lf 1188959098322862084)) (node (lf 16107552940) (lf 11543248940) (lf 16107552940) (lf 16107552940)) (node (lf 64327672045637) (lf 909804096918732812) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846332147) (lf 8560117987306438590472) (lf 16846332147) (lf 16846332147))) (node (node (lf 1224996691971784712) (lf 3375481) (lf 9003056044246666379320) (lf 1224996691971784712)) (node (lf 9076653869361651826838) (lf 13825212494) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956382669815962) (lf 127556167467044) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905775554745) (lf 107761535320076) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12550643867) (lf 16644333688) (lf 9003002015344788996178) (lf 12550643867)) (node (lf 98530627489893313900199942) (lf 927840485727911988) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7852564517) (lf 14496292952) (lf 7852564517) (lf 7852564517)) (node (lf 115457138689183988937637950) (lf 891820483057057812) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10773348927598900822020) (lf 1116971880478834704) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14832722117) (lf 981902372551442516) (lf 14832722117) (lf 14832722117)) (node (lf 13429788193594314408036) (lf 1004423677678944344) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3473695) (lf 972885277557686308) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1138821) (lf 3522863) (lf 1062968266563715108) (lf 1138821)) (node (lf 32438747488267) (lf 138548935098396) (lf 32438747488267) (lf 32438747488267)) (node (lf 16040714439) (lf 9298276037806919712880) (lf 16040714439) (lf 16040714439)) (node (lf 1957999) (lf 7305541231908302716936) (lf 1957999) (lf 1957999))) (node (node (lf 13624500363) (lf 3342681) (lf 9002893911361545863218) (lf 13624500363)) (node (lf 6863008549520194945170) (lf 113261777895476) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076798002144061571270) (lf 122607894986772) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 112434676557187076642734132) (lf 7969885227341442498568) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 14161240211) (lf 734172510832263184) (lf 127557442535506) (lf 14161240211)) (node (lf 11585104751532957843482) (lf 138554572243056) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 794719) (lf 1004410480452206634) (lf 794719) (lf 794719)) (node (lf 2056315) (lf 9003001976861882023948) (lf 2056315) (lf 2056315))) (node (node (lf 120956816408716) (lf 109962102308936) (lf 120956816408716) (lf 120956816408716)) (node (lf 57729259986953) (lf 900822186498523194) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 972885278027612228) (lf 16577781927) (lf 16577781927)) (node (lf 8658067521) (lf 1098999263142838292) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4630618117) (lf 3473723) (lf 107763280150566) (lf 4630618117)) (node (lf 8633913991695749628042) (lf 981870486714056732) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102157552558725185994768402) (lf 891787499385962504) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 62129856946281) (lf 765686706262540296) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11611021453) (lf 3539297) (lf 127555697705016) (lf 11611021453)) (node (lf 11363716797751741530148) (lf 136351656640566) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 103972048137830297584173128) (lf 127556167467028) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 8121147447) (lf 76968230027276) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237139) (lf 89620667334684) (lf 9002902928456405270596) (lf 1237139)) (node (lf 1564847) (lf 9298059827641410191404) (lf 1564847) (lf 1564847)) (node (lf 942183) (lf 1062954527366152242) (lf 942183) (lf 942183)) (node (lf 2072701) (lf 945847186716147732) (lf 2072701) (lf 2072701))) (node (node (lf 1269903) (lf 9664200720) (lf 1269903) (lf 1269903)) (node (lf 119310502125705) (lf 136347495694400) (lf 119310502125705) (lf 119310502125705)) (node (lf 136904835915977) (lf 1044943978019749958) (lf 136904835915977) (lf 136904835915977)) (node (lf 3260675) (lf 11945787428) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9597689991) (lf 3342661) (lf 97867943788586) (lf 9597689991)) (node (lf 11745452175) (lf 1134992876326518812) (lf 11745452175) (lf 11745452175)) (node (lf 51132995625029) (lf 122604942032908) (lf 51132995625029) (lf 51132995625029)) (node (lf 17248952553) (lf 7231889363602151653384) (lf 17248952553) (lf 17248952553))) (node (node (lf 11745222795) (lf 3375473) (lf 8117477220718175928376) (lf 11745222795)) (node (lf 93696104730989123407855638) (lf 16107044928) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733439179) (lf 108864469516324) (lf 121510733439179) (lf 121510733439179)) (node (lf 66528306077753) (lf 7231889365801174908940) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 101165808402568) (lf 13422362691) (lf 8560235114981610897478) (lf 101165808402568)) (node (lf 11953868501719538221060) (lf 900818886352961588) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1925283) (lf 1099000916973879352) (lf 1925283) (lf 1925283)) (node (lf 1153060609606910172) (lf 1044936275599491092) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1319057) (lf 900799095143661584) (lf 1319057) (lf 1319057)) (node (lf 12175256455500754599946) (lf 1117002666804510792) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846266603) (lf 1099000918181838922) (lf 16846266603) (lf 16846266603)) (node (lf 3457297) (lf 1098979471933243428) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1188989885118226438) (lf 3457359) (lf 9003001993354556440618) (lf 1188989885118226438)) (node (lf 16107536528) (lf 117659287601196) (lf 16107536528) (lf 16107536528)) (node (lf 102762974726248130400632900) (lf 990896930777956364) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880243) (lf 108860778528776) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731940489) (lf 3539321) (lf 115461874925636) (lf 9731940489)) (node (lf 66524279136309) (lf 786516) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555816989) (lf 129757338239012) (lf 53332555816989) (lf 53332555816989)) (node (lf 141303956283625) (lf 118756651761676) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12550627467) (lf 981879287706239020) (lf 8707854113463434182744) (lf 12550627467)) (node (lf 118211393167559) (lf 1080962874132299828) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638241477) (lf 14967079004) (lf 15638241477) (lf 15638241477)) (node (lf 2105567) (lf 1044942872669356052) (lf 2105567) (lf 2105567))) (node (node (lf 10846928735012479320070) (lf 9298140877041540218896) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1810629) (lf 119853210615892) (lf 1810629) (lf 1810629)) (node (lf 13429788193594314358828) (lf 1044956072647655516) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3227941) (lf 1098986069003108388) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204359) (lf 3424565) (lf 1098999263142838308) (lf 1204359)) (node (lf 102816082665643) (lf 9297933718055750565916) (lf 102816082665643) (lf 102816082665643)) (node (lf 1974479) (lf 105012487553032) (lf 1974479) (lf 1974479)) (node (lf 7449731119) (lf 74769206771720) (lf 7449731119) (lf 7449731119))) (node (node (lf 24740152582155) (lf 3178845) (lf 8117513246216660074546) (lf 24740152582155)) (node (lf 8929061901273685835922) (lf 12080382004) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798001593970114710) (lf 107758515421204) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104933028069) (lf 9002902895471056437256) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 29139004465157) (lf 89619861864464) (lf 129756868477016) (lf 29139004465157)) (node (lf 138001260044443) (lf 810742496564248620) (lf 138001260044443) (lf 138001260044443)) (node (lf 1827035) (lf 1098983323848310826) (lf 1827035) (lf 1827035)) (node (lf 8255266875) (lf 294932) (lf 8255266875) (lf 8255266875))) (node (node (lf 778273) (lf 119857706958938) (lf 778273) (lf 778273)) (node (lf 57730333745161) (lf 109957605818432) (lf 57730333745161) (lf 57730333745161)) (node (lf 66528037642343) (lf 1044942872669577284) (lf 66528037642343) (lf 66528037642343)) (node (lf 8657969249) (lf 11140382756) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 9463472261) (lf 3375425) (lf 118758396592166) (lf 9463472261)) (node (lf 59926403964941) (lf 7896107269240841109532) (lf 59926403964941) (lf 59926403964941)) (node (lf 120410953375891) (lf 972852292678778888) (lf 120410953375891) (lf 120410953375891)) (node (lf 1657395039200723052) (lf 882780298319003656) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 11611119757) (lf 3309923) (lf 7748515317645549535288) (lf 11611119757)) (node (lf 12349513906) (lf 113262180548666) (lf 12349513906) (lf 12349513906)) (node (lf 12691900407449987481672) (lf 134153237331988) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 16712130803) (lf 9395535884) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282159251) (lf 11543085091) (lf 8560235113882099269700) (lf 12282159251)) (node (lf 1441222253865320480) (lf 1135001672419541036) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 106994141370981130044981282) (lf 882806688410271800) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14020102025499227619436) (lf 882803388063301652) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1564823) (lf 9664462864) (lf 1564823) (lf 1564823)) (node (lf 13490495625) (lf 8043708267617806041160) (lf 13490495625) (lf 13490495625)) (node (lf 136905372803273) (lf 1099000917913403462) (lf 136905372803273) (lf 136905372803273)) (node (lf 3350935) (lf 972875381952888868) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208351879) (lf 3260743) (lf 108863060230186) (lf 11208351879)) (node (lf 131403384971431) (lf 8855419025868775440412) (lf 131403384971431) (lf 131403384971431)) (node (lf 46734814781461) (lf 860288693293219852) (lf 46734814781461) (lf 46734814781461)) (node (lf 1990771) (lf 97865662087176) (lf 1990771) (lf 1990771))) (node (node (lf 13892968591) (lf 3482023) (lf 8117513249515194957880) (lf 13892968591)) (node (lf 135802102669491) (lf 13422461000) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003407855819) (lf 111057050353700) (lf 138003407855819) (lf 138003407855819)) (node (lf 113643749955258445950943320) (lf 97865930522636) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 972878685320429704) (lf 688195) (lf 8560280150977884684358) (lf 972878685320429704)) (node (lf 15369576645) (lf 1135006070465888308) (lf 15369576645) (lf 15369576645)) (node (lf 7315726437) (lf 13288333382) (lf 7315726437) (lf 7315726437)) (node (lf 1056887) (lf 13288128532) (lf 1056887) (lf 1056887))) (node (node (lf 352291) (lf 1116971880478670864) (lf 352291) (lf 352291)) (node (lf 14698537163) (lf 981897974504915022) (lf 14698537163) (lf 14698537163)) (node (lf 16846250187) (lf 1004423677276291154) (lf 16846250187) (lf 16846250187)) (node (lf 3277077) (lf 14093533220) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13490069641) (lf 3227987) (lf 7969822200036403380274) (lf 13490069641)) (node (lf 32439284424723) (lf 136350985551916) (lf 32439284424723) (lf 32439284424723)) (node (lf 48934106587207) (lf 1062926485121916940) (lf 48934106587207) (lf 48934106587207)) (node (lf 9224480056519836713138) (lf 120955406614536) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10805715081) (lf 3391869) (lf 129755526299716) (lf 10805715081)) (node (lf 1405189058262908980) (lf 119861129461846) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 68725987057749) (lf 14966636582) (lf 68725987057749) (lf 68725987057749)) (node (lf 136905641238713) (lf 134149814779916) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1286173) (lf 102265520652346) (lf 9003056064037875679324) (lf 1286173)) (node (lf 127007486173319) (lf 9298122882434240004148) (lf 127007486173319) (lf 127007486173319)) (node (lf 1099008067021611204) (lf 15839256684) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 2056415) (lf 1044943972181000212) (lf 2056415) (lf 2056415))) (node (node (lf 88859811120685952352403462) (lf 94568469331996) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1810573) (lf 138546787385428) (lf 1810573) (lf 1810573)) (node (lf 139104127639725) (lf 1099000919389798492) (lf 139104127639725) (lf 139104127639725)) (node (lf 3162407) (lf 1044943972181000228) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 155653) (lf 3162411) (lf 1098989367538040868) (lf 155653)) (node (lf 819750800901554310) (lf 113260167282716) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1062970471896088716) (lf 9150566962934502342742) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 139104396091565) (lf 1099008066416705644) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5033517067) (lf 3359063) (lf 118759201898546) (lf 5033517067)) (node (lf 100617462112403) (lf 109962840309806) (lf 100617462112403) (lf 100617462112403)) (node (lf 135804250415315) (lf 14965571604) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727597867061) (lf 7748515291257270468616) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1812111379) (lf 3383707) (lf 129755660517446) (lf 1812111379)) (node (lf 16711622837) (lf 14630518874) (lf 16711622837) (lf 16711622837)) (node (lf 12839366271999406669852) (lf 990883183862710310) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 136904835801273) (lf 7969885229540465754124) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10478164982626875817996) (lf 113260637044800) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 8486466157489704943750) (lf 100062001102902) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040927463) (lf 891820491177246788) (lf 16040927463) (lf 16040927463)) (node (lf 1958111) (lf 1062964968028782612) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1089541) (lf 3211577) (lf 8707628905994274553894) (lf 1089541)) (node (lf 102816082649227) (lf 8043591149838238384156) (lf 102816082649227) (lf 102816082649227)) (node (lf 1646737) (lf 12818907144) (lf 1646737) (lf 1646737)) (node (lf 16040943823) (lf 909801896485748744) (lf 16040943823) (lf 16040943823))) (node (node (lf 86321394720907) (lf 3318163) (lf 8707908135768241799218) (lf 86321394720907)) (node (lf 29140480991253) (lf 12214337590) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332287348809) (lf 115461539381268) (lf 53332287348809) (lf 53332287348809)) (node (lf 9298276040563618513076) (lf 8117540244724680163336) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10182981059645553156114) (lf 89619862126608) (lf 129757942218856) (lf 10182981059645553156114)) (node (lf 9224227823600260169882) (lf 94563637657644) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106390194929471084095537184) (lf 909832140035276850) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 16980598971) (lf 120952453365780) (lf 16980598971) (lf 16980598971))) (node (node (lf 86441664369572614215221262) (lf 7379400270195359711248) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 119310502125765) (lf 117653516222528) (lf 119310502125765) (lf 119310502125765)) (node (lf 13282196226605860044900) (lf 909835989198389318) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 17249018097) (lf 1062940778772611108) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1006706695) (lf 3522881) (lf 7305793449980110340134) (lf 1006706695)) (node (lf 129753983303820) (lf 9298059818845317169180) (lf 129753983303820) (lf 129753983303820)) (node (lf 1089988771729391762) (lf 1062954524547579912) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16175194345) (lf 990866690986508296) (lf 16175194345) (lf 16175194345))) (node (node (lf 5301739535) (lf 3342697) (lf 9002893914660080746552) (lf 5301739535)) (node (lf 16376070325) (lf 136351925076026) (lf 16376070325) (lf 16376070325)) (node (lf 136354006221000) (lf 122607894986788) (lf 136354006221000) (lf 136354006221000)) (node (lf 16577880247) (lf 1098955282677268492) (lf 16577880247) (lf 16577880247))) (node (node (lf 12416376969) (lf 12215148598) (lf 8707836088069808390212) (lf 12416376969)) (node (lf 1614019) (lf 1135001672419639340) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 945857083193573432) (lf 1876131) (lf 1876131)) (node (lf 139105067245789) (lf 1062947375842476052) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 4362346525) (lf 810727102059282448) (lf 4362346525) (lf 4362346525)) (node (lf 14564270217) (lf 1117002666804412488) (lf 14564270217) (lf 14564270217)) (node (lf 1117024664621465800) (lf 990902981514461258) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3178765) (lf 882806686598234148) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7305658333200028598407) (lf 3195211) (lf 7305793452179133595690) (lf 7305658333200028598407)) (node (lf 16174669969) (lf 98967589650476) (lf 16174669969) (lf 16174669969)) (node (lf 64327403610181) (lf 1004410478438940684) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986896947) (lf 7231952413996934955016) (lf 7986896947) (lf 7986896947))) (node (node (lf 10035172900632860393480) (lf 3309941) (lf 8707854095871248138296) (lf 10035172900632860393480)) (node (lf 7010591510958326464662) (lf 136352864600136) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8191345281055680184474) (lf 122610042732580) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 113643749955257345633878072) (lf 8117396131735627300876) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 6107389979) (lf 1335392) (lf 8117540285406610391122) (lf 6107389979)) (node (lf 47834058006599) (lf 9298059832039456702516) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315693637) (lf 14093639762) (lf 7315693637) (lf 7315693637)) (node (lf 1007711) (lf 15570108436) (lf 1007711) (lf 1007711))) (node (node (lf 10773132750418740527108) (lf 963849490866536464) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1810635) (lf 9150548944137946316878) (lf 1810635) (lf 1810635)) (node (lf 62129722712109) (lf 1098993770618060882) (lf 62129722712109) (lf 62129722712109)) (node (lf 3522845) (lf 16375513124) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 155659) (lf 3359023) (lf 1098993765584617508) (lf 155659)) (node (lf 8486322024707295297670) (lf 10469769244) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893198023) (lf 9298239996915272777818) (lf 13893198023) (lf 13893198023)) (node (lf 15906676909) (lf 6789032397843495747592) (lf 15906676909) (lf 15906676909))) (node (node (lf 11476787339) (lf 3178841) (lf 134152364916786) (lf 11476787339)) (node (lf 102816619585683) (lf 100067638165556) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804116164807) (lf 122607492284436) (lf 135804116164807) (lf 135804116164807)) (node (lf 112434676557187077582258228) (lf 8707745983091911983112) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 12013723795) (lf 89619861889040) (lf 134153975529546) (lf 12013723795)) (node (lf 67623924949035) (lf 16643981408) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103053766813) (lf 860285396771553322) (lf 139103053766813) (lf 139103053766813)) (node (lf 9187586568371679461560) (lf 8117513225325939146764) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 990879889489084556) (lf 131952334995520) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 40136939708425) (lf 963870382258569270) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 1004413780731969604) (lf 16040911047) (lf 16040911047)) (node (lf 8658067577) (lf 1062968266563715092) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4630585349) (lf 3359035) (lf 7453313359374526644262) (lf 4630585349)) (node (lf 8633913991695816810658) (lf 837755298235498524) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 50033618231379) (lf 882780300131205128) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040714415) (lf 1044909887320129544) (lf 16040714415) (lf 16040714415))) (node (node (lf 86321394720901) (lf 3473761) (lf 111063023042616) (lf 86321394720901)) (node (lf 64325255864357) (lf 117659958689846) (lf 64325255864357) (lf 64325255864357)) (node (lf 66526963769429) (lf 122610042732564) (lf 66526963769429) (lf 66526963769429)) (node (lf 1135043461982748852) (lf 8707854069482969071624) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1237015) (lf 89620667170844) (lf 8117459212916736180292) (lf 1237015)) (node (lf 516143) (lf 7896107278036934131756) (lf 516143) (lf 516143)) (node (lf 876645) (lf 990896933328093234) (lf 876645) (lf 876645)) (node (lf 16846250171) (lf 828753594659684372) (lf 16846250171) (lf 16846250171))) (node (node (lf 1564833) (lf 94567664025616) (lf 1564833) (lf 1564833)) (node (lf 15638012103) (lf 138546787287104) (lf 15638012103) (lf 15638012103)) (node (lf 13282196226605860028488) (lf 1004421477447696454) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3195139) (lf 891806189405683748) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617368583) (lf 3227973) (lf 8560181054193896308774) (lf 2617368583)) (node (lf 11142328850567594852366) (lf 981870486714220572) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48933972369477) (lf 122604941901836) (lf 48933972369477) (lf 48933972369477)) (node (lf 16175177961) (lf 91268592222216) (lf 16175177961) (lf 16175177961))) (node (node (lf 9731956875) (lf 3309933) (lf 8560181064089500958776) (lf 9731956875)) (node (lf 30239992635415) (lf 14362001472) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398212635) (lf 107764957872164) (lf 51133398212635) (lf 51133398212635)) (node (lf 9150697582724241866934) (lf 8707610877302113878028) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14563942537) (lf 548928) (lf 8707908145663846449220) (lf 14563942537)) (node (lf 1613893) (lf 819754093865517108) (lf 1613893) (lf 1613893)) (node (lf 1892515) (lf 1044936275599810616) (lf 1892515) (lf 1892515)) (node (lf 9445872513900345131228) (lf 945857082320945172) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6510092321) (lf 819734302656217104) (lf 6510092321) (lf 6510092321)) (node (lf 1663051) (lf 9150566955237920948296) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 1062960575552520266) (lf 7315742763) (lf 7315742763)) (node (lf 3326221) (lf 990893079265738788) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9740205138888510980100) (lf 3342667) (lf 8560181056392919564330) (lf 9740205138888510980100)) (node (lf 131953073684624) (lf 109962706092076) (lf 131953073684624) (lf 131953073684624)) (node (lf 51132995510293) (lf 945860934504169484) (lf 51132995510293) (lf 51132995510293)) (node (lf 16443662547) (lf 8707691939896383438856) (lf 16443662547) (lf 16443662547))) (node (node (lf 1224996691971768328) (lf 3424633) (lf 9003074058645175894072) (lf 1224996691971768328)) (node (lf 9076653868811560468630) (lf 138552290541646) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 127550328922148) (lf 1810525) (lf 1810525)) (node (lf 136905775456473) (lf 108861046964236) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14698127515) (lf 16912769148) (lf 8707908153360427843666) (lf 14698127515)) (node (lf 98531217785703672605851654) (lf 963869282075836468) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6778560549) (lf 14967046232) (lf 6778560549) (lf 6778560549)) (node (lf 2105595) (lf 945863679390810132) (lf 2105595) (lf 2105595))) (node (node (lf 88255274414894044026257412) (lf 1134986279256752144) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13624713357) (lf 117654187327572) (lf 13624713357) (lf 13624713357)) (node (lf 13429734148749317144620) (lf 1044953867785855064) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3490079) (lf 990899676335603748) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204357) (lf 3162419) (lf 1098997064119549988) (lf 1204357)) (node (lf 58827831894059) (lf 6641602571436743295004) (lf 58827831894059) (lf 58827831894059)) (node (lf 13893165199) (lf 860264503768612872) (lf 13893165199) (lf 13893165199)) (node (lf 7584211023) (lf 7969624018563054534664) (lf 7584211023) (lf 7584211023))) (node (node (lf 7453250302387237781643) (lf 3359067) (lf 8117459203021131530290) (lf 7453250302387237781643)) (node (lf 8929061901273753084066) (lf 12080283700) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8191327264458147414166) (lf 1564692) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104933028083) (lf 8117459179931387346952) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14161436819) (lf 10939924496) (lf 134154512400466) (lf 14161436819)) (node (lf 102816351084699) (lf 138555109113976) (lf 102816351084699) (lf 102816351084699)) (node (lf 778331) (lf 909832139498405930) (lf 778331) (lf 778331)) (node (lf 8389615707) (lf 8707908114877520871436) (lf 8389615707) (lf 8389615707))) (node (node (lf 120957017759884) (lf 119857706909780) (lf 120957017759884) (lf 120957017759884)) (node (lf 57730333745221) (lf 981886979388637242) (lf 57730333745221) (lf 57730333745221)) (node (lf 15503777959) (lf 1004421477313478724) (lf 15503777959) (lf 15503777959)) (node (lf 8658034801) (lf 1099005860212703252) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2483200005) (lf 3506491) (lf 108862791794726) (lf 2483200005)) (node (lf 1417261) (lf 85768349941788) (lf 1417261) (lf 1417261)) (node (lf 102158438002440724053245970) (lf 909832137216704520) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 70926084186217) (lf 801715503818375176) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 95118293049477) (lf 3162467) (lf 129754720993336) (lf 95118293049477)) (node (lf 11363716797751741530132) (lf 138550679928886) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12691792317210438565960) (lf 127550328922132) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 7986896951) (lf 9395404812) (lf 7986896951) (lf 7986896951))) (node (node (lf 1237127) (lf 981874339434151964) (lf 7969903274725300846660) (lf 1237127)) (node (lf 1441187619047669792) (lf 963864884029325356) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 843811) (lf 1099000916571226162) (lf 843811) (lf 843811)) (node (lf 68727732084845) (lf 1098969576328445972) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1564827) (lf 109960827043856) (lf 1564827) (lf 1564827)) (node (lf 128106595147913) (lf 138546787385408) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803301) (lf 1044943972181205062) (lf 136905372803301) (lf 136905372803301)) (node (lf 3285391) (lf 882803388063301668) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10134560903) (lf 3162439) (lf 101166478721066) (lf 10134560903)) (node (lf 16040452267) (lf 963856088607408156) (lf 16040452267) (lf 16040452267)) (node (lf 64327672045651) (lf 860280996711710732) (lf 64327672045651) (lf 64327672045651)) (node (lf 17248952553) (lf 7305676339897124077576) (lf 17248952553) (lf 17248952553))) (node (node (lf 13892706443) (lf 3408241) (lf 8560199078488010473528) (lf 13892706443)) (node (lf 93696104730989123407757334) (lf 16643981376) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139091) (lf 108858027065380) (lf 138003542139091) (lf 138003542139091)) (node (lf 66528305946681) (lf 7305676342096147333132) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 118757994446984) (lf 13825761358) (lf 8117540278809540624454) (lf 118757994446984)) (node (lf 11953940559313576148996) (lf 98961684168756) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1990819) (lf 13154902084) (lf 1990819) (lf 1990819)) (node (lf 1139548161054703836) (lf 1062950674377408532) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1335331) (lf 79170474868752) (lf 1335331) (lf 1335331)) (node (lf 12175328513094792527882) (lf 1135017065582428232) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15906726059) (lf 972892981051457618) (lf 15906726059) (lf 15906726059)) (node (lf 3490065) (lf 13153894436) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1188989885118226436) (lf 3490127) (lf 8707908131370195288106) (lf 1188989885118226436)) (node (lf 1466419) (lf 119858310889516) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632852) (lf 990868890211549196) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846315731) (lf 111059801817096) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731940489) (lf 3187075) (lf 118760409858116) (lf 9731940489)) (node (lf 66524816023607) (lf 16107044948) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718605909) (lf 134153237332004) (lf 68725718605909) (lf 68725718605909)) (node (lf 141303956283609) (lf 120955675049996) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14698111115) (lf 94568939520044) (lf 9003002018643323879512) (lf 14698111115)) (node (lf 127007486189767) (lf 1135006070466052148) (lf 127007486189767) (lf 127007486189767)) (node (lf 16443613413) (lf 15570108479) (lf 16443613413) (lf 16443613413)) (node (lf 2105535) (lf 1062957271447273492) (lf 2105535) (lf 2105535))) (node (node (lf 10847144912193109418018) (lf 1080943082923098128) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1941701) (lf 1135026961187029076) (lf 1941701) (lf 1941701)) (node (lf 139104396091627) (lf 1044956066809110620) (lf 139104396091627) (lf 139104396091627)) (node (lf 3260709) (lf 945864778902454308) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335431) (lf 3359031) (lf 1062977062656868388) (lf 1335431)) (node (lf 96218878664843) (lf 7379481341585722294300) (lf 96218878664843) (lf 96218878664843)) (node (lf 1695889) (lf 74773166325768) (lf 1695889) (lf 1695889)) (node (lf 16175194347) (lf 801715503818244104) (lf 16175194347) (lf 16175194347))) (node (node (lf 15944059559941) (lf 3244381) (lf 8560235103986494619698) (lf 15944059559941)) (node (lf 1482805) (lf 131953475846196) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 122608700391444) (lf 1777753) (lf 1777753)) (node (lf 139104933028021) (lf 8117477194329896861704) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 46731190509573) (lf 900809545336029200) (lf 134154915053656) (lf 46731190509573)) (node (lf 855786745484361882) (lf 810742497369554988) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1827031) (lf 12819251250) (lf 1827031) (lf 1827031)) (node (lf 8255135803) (lf 107756703219732) (lf 8255135803) (lf 8255135803))) (node (node (lf 221199) (lf 131952334995552) (lf 221199) (lf 221199)) (node (lf 12101532535098123534404) (lf 1117002666804314176) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 66527500755017) (lf 1062957277017636932) (lf 66527500755017) (lf 66527500755017)) (node (lf 8657969217) (lf 891803990382395428) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13221568645) (lf 3408193) (lf 120957419880486) (lf 13221568645)) (node (lf 59926403915789) (lf 8043681221830785957916) (lf 59926403915789) (lf 59926403915789)) (node (lf 133605092909203) (lf 990896930509520904) (lf 133605092909203) (lf 133605092909203)) (node (lf 1657395039200723048) (lf 891787497707962376) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 6346382602072256233604) (lf 3342691) (lf 7969876246530466807864) (lf 6346382602072256233604)) (node (lf 134152768102578) (lf 12482936890) (lf 134152768102578) (lf 134152768102578)) (node (lf 136903762043081) (lf 134155384815636) (lf 136903762043081) (lf 136903762043081)) (node (lf 16712130791) (lf 882782497342259212) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429642899) (lf 11544059948) (lf 8707809066472044118084) (lf 14429642899)) (node (lf 565315) (lf 963864884700430380) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 1004410481391730744) (lf 1892581) (lf 1892581)) (node (lf 14020102025499227619420) (lf 891810587452260372) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1826967) (lf 131951059927056) (lf 1826967) (lf 1826967)) (node (lf 128107668906181) (lf 927851480844189768) (lf 128107668906181) (lf 128107668906181)) (node (lf 9150666052579048063176) (lf 945866985240674378) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3178761) (lf 990889780730806308) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355835527) (lf 3293511) (lf 118758665027626) (lf 13355835527)) (node (lf 131403384938639) (lf 9298140883638609985564) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135158293) (lf 12818939916) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986913395) (lf 7748434226463977652232) (lf 7986913395) (lf 7986913395))) (node (node (lf 7600842263877932630150) (lf 3506545) (lf 8707809059874974351416) (lf 7600842263877932630150)) (node (lf 101717107859607) (lf 117661166649416) (lf 101717107859607) (lf 101717107859607)) (node (lf 120410684874907) (lf 115461539381284) (lf 120410684874907) (lf 120410684874907)) (node (lf 113643749955258445950943288) (lf 101164465455116) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 118759605141640) (lf 1597524) (lf 8707854103567829532742) (lf 118759605141640)) (node (lf 13490495621) (lf 900818887158333492) (lf 13490495621) (lf 13490495621)) (node (lf 7852597349) (lf 14966898758) (lf 7852597349) (lf 7852597349)) (node (lf 1056879) (lf 13556596756) (lf 1056879) (lf 1056879))) (node (node (lf 417827) (lf 900799095949033488) (lf 417827) (lf 417827)) (node (lf 13893197963) (lf 113256140800078) (lf 13893197963) (lf 13893197963)) (node (lf 16846250155) (lf 1044950575089516626) (lf 16846250155) (lf 16846250155)) (node (lf 3293461) (lf 14496235556) (lf 3293461) (lf 3293461)))) (node (node (node (lf 900799099506311300) (lf 3277139) (lf 8117396152626348228658) (lf 900799099506311300)) (node (lf 63225878470707) (lf 138550008840236) (lf 63225878470707) (lf 63225878470707)) (node (lf 48934106587159) (lf 1098983321835044876) (lf 48934106587159) (lf 48934106587159)) (node (lf 2007157) (lf 127552476479496) (lf 2007157) (lf 2007157))) (node (node (lf 1187977) (lf 3416479) (lf 134153572876356) (lf 1187977)) (node (lf 1405189058732695604) (lf 14362083414) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 53332555767837) (lf 882796792805621798) (lf 53332555767837) (lf 53332555767837)) (node (lf 136905641107641) (lf 7305793435686459179020) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 18143888187405) (lf 927843788759089210) (lf 9003074078436385194076) (lf 18143888187405)) (node (lf 8486466157489772093634) (lf 981883681256456244) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1892455) (lf 15838576735) (lf 1892455) (lf 1892455)) (node (lf 2056383) (lf 1098987168514752532) (lf 2056383) (lf 2056383))) (node (node (lf 100617059360903) (lf 98966515908636) (lf 100617059360903) (lf 100617059360903)) (node (lf 1941645) (lf 1117024657037197396) (lf 1941645) (lf 1941645)) (node (lf 15906726061) (lf 1062977068226936936) (lf 15906726061) (lf 15906726061)) (node (lf 3211559) (lf 1062958370958917668) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 548869) (lf 3244331) (lf 972892974139195428) (lf 548869)) (node (lf 1035927981531652258) (lf 10469670940) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1695823) (lf 1117010363385905238) (lf 1695823) (lf 1695823)) (node (lf 16175177901) (lf 630578715964833800) (lf 16175177901) (lf 16175177901))) (node (node (lf 9597722763) (lf 3408215) (lf 120958225186866) (lf 9597722763)) (node (lf 133602945179827) (lf 113261375242286) (lf 133602945179827) (lf 133602945179827)) (node (lf 119311441748119) (lf 91265840758804) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528305913909) (lf 7969876220142187741192) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 3422724115) (lf 3408255) (lf 134153707094086) (lf 3422724115)) (node (lf 136351858475188) (lf 131956025983066) (lf 136351858475188) (lf 136351858475188)) (node (lf 12839492374438441861148) (lf 1044926379995160614) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9445854497302812360920) (lf 8560181039900245147660) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 121506572230797) (lf 5637668899) (lf 121506572230797) (lf 121506572230797)) (node (lf 1646665) (lf 900819987475267638) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 891820484734795844) (lf 16577798375) (lf 16577798375)) (node (lf 1958079) (lf 1098993765584617492) (lf 1958079) (lf 1958079)))) (node (node (node (lf 872488965) (lf 3227961) (lf 97867675353126) (lf 872488965)) (node (lf 129205167055019) (lf 810733701276532764) (lf 129205167055019) (lf 129205167055019)) (node (lf 1974417) (lf 9127583752) (lf 1974417) (lf 1974417)) (node (lf 16040943791) (lf 945830694041583624) (lf 16040943791) (lf 16040943791))) (node (node (lf 95118293049483) (lf 3375457) (lf 9003056040948131495986) (lf 95118293049483)) (node (lf 64324987412517) (lf 109963377180726) (lf 64324987412517) (lf 64324987412517)) (node (lf 66526963769431) (lf 122609640030228) (lf 66526963769431) (lf 66526963769431)) (node (lf 1135043461982863540) (lf 8560262102494514708488) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 10182981059645083369476) (lf 1134996725959720976) (lf 134155988795496) (lf 10182981059645083369476)) (node (lf 532543) (lf 1116987273641459756) (lf 532543) (lf 532543)) (node (lf 12987084341976450695200) (lf 1004418177570586674) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 16846315739) (lf 127550328438804) (lf 16846315739) (lf 16846315739))) (node (node (lf 1319067) (lf 702640712344371216) (lf 1319067) (lf 1319067)) (node (lf 128106595147973) (lf 119852807913536) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282160193960349040712) (lf 909835982755938374) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 141304157634800) (lf 828755793682972708) (lf 141304157634800) (lf 141304157634800)))) (node (node (node (lf 1543577607) (lf 3547567) (lf 7748515307749944885286) (lf 1543577607)) (node (lf 1433647) (lf 927827290783072284) (lf 1433647) (lf 1433647)) (node (lf 1089990970752647314) (lf 1062924286098661384) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16175194345) (lf 1044909887320260616) (lf 16175194345) (lf 16175194345))) (node (node (lf 3154239499) (lf 3178861) (lf 7453376419664914595896) (lf 3154239499)) (node (lf 1499191) (lf 13422362688) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 1564708) (lf 1794139) (lf 1794139)) (node (lf 16577781975) (lf 6789149493632830849036) (lf 16577781975) (lf 16577781975))) (node (node (lf 14563860617) (lf 12483584058) (lf 9002983993249698086980) (lf 14563860617)) (node (lf 1630403) (lf 810743596075876398) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 972878680957845560) (lf 1925351) (lf 1925351)) (node (lf 141304224719085) (lf 12348489748) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6509830173) (lf 810727103401459728) (lf 6509830173) (lf 6509830173)) (node (lf 15638012041) (lf 1135017065582329928) (lf 15638012041) (lf 15638012041)) (node (lf 1117024664621449416) (lf 990902975072010314) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3244301) (lf 891813885987192868) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1122313) (lf 3244363) (lf 7969876238833885413418) (lf 1122313)) (node (lf 16174653585) (lf 100067101294636) (lf 16174653585) (lf 16174653585)) (node (lf 48933972254741) (lf 891817738975625228) (lf 48933972254741) (lf 48933972254741)) (node (lf 7718199347) (lf 7305739390291907379208) (lf 7718199347) (lf 7718199347))) (node (node (lf 1224988445433233416) (lf 3342709) (lf 9003002001051137835064) (lf 1224988445433233416)) (node (lf 9076653869361651925158) (lf 138551887888456) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675162) (lf 120959097602084) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905775554793) (lf 8560117989505461846028) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10537361555) (lf 1597536) (lf 8707836095766389784658) (lf 10537361555)) (node (lf 56630687948871) (lf 927840484922605620) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315693605) (lf 14966997074) (lf 7315693605) (lf 7315693605)) (node (lf 974959) (lf 15838576660) (lf 974959) (lf 974959))) (node (node (lf 10773348927599370608674) (lf 981863889644453904) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1941707) (lf 981897974907617358) (lf 1941707) (lf 1941707)) (node (lf 68727060930661) (lf 1099000918718709842) (lf 68727060930661) (lf 68727060930661)) (node (lf 3359007) (lf 891820483057057828) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457327) (lf 990910671452045348) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 131951865233436) (lf 1400875) (lf 1400875)) (node (lf 16040714443) (lf 1117024657037197408) (lf 16040714443) (lf 16040714443)) (node (lf 16980484269) (lf 76974940848136) (lf 16980484269) (lf 16980484269))) (node (node (lf 11476885643) (lf 3211609) (lf 7969876243231931924530) (lf 11476885643)) (node (lf 133603213631667) (lf 12080119860) (lf 133603213631667) (lf 133603213631667)) (node (lf 118211661586583) (lf 105015708942356) (lf 118211661586583) (lf 118211661586583)) (node (lf 112434528969722038816768052) (lf 9002893888271801679880) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14161207443) (lf 89620667195420) (lf 118761349382226) (lf 14161207443)) (node (lf 67623924883483) (lf 16912449632) (lf 67623924883483) (lf 67623924883483)) (node (lf 16980353181) (lf 12819185706) (lf 16980353181) (lf 16980353181)) (node (lf 9445854497302006923448) (lf 8560262104693537964044) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 120957017759898) (lf 136350381572160) (lf 120957017759898) (lf 120957017759898)) (node (lf 57730333745223) (lf 1116992771199860790) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911015) (lf 945863680263340100) (lf 16040911015) (lf 16040911015)) (node (lf 8658067569) (lf 1098997064119549972) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1409392645) (lf 3391803) (lf 7748461264554416341030) (lf 1409392645)) (node (lf 8633859947400709554314) (lf 900805692213428252) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 63227757748243) (lf 1004410478170505224) (lf 63227757748243) (lf 63227757748243)) (node (lf 8855513644349823500462) (lf 1062924286098046984) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 95118293082253) (lf 3490145) (lf 118759604551736) (lf 95118293082253)) (node (lf 64325255864341) (lf 12214599734) (lf 64325255864341) (lf 64325255864341)) (node (lf 66526426865737) (lf 120959097602068) (lf 66526426865737) (lf 66526426865737)) (node (lf 2023543) (lf 8707908112678497615880) (lf 2023543) (lf 2023543))) (node (node (lf 3691175955) (lf 927831143905607708) (lf 8560181070686570725444) (lf 3691175955)) (node (lf 1564859) (lf 900814489917128748) (lf 1564859) (lf 1564859)) (node (lf 942181) (lf 1044940128856637490) (lf 942181) (lf 942181)) (node (lf 16846119099) (lf 11140382740) (lf 16846119099) (lf 16846119099))) (node (node (lf 1826977) (lf 98965710602256) (lf 1826977) (lf 1826977)) (node (lf 13490512009) (lf 117654187327552) (lf 13490512009) (lf 13490512009)) (node (lf 136905372803303) (lf 990900782491205702) (lf 136905372803303) (lf 136905372803303)) (node (lf 3219847) (lf 972870983906312228) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764852231) (lf 3260741) (lf 9002956955159259398182) (lf 4764852231)) (node (lf 11142328850567594819598) (lf 85768350105628) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327403610195) (lf 105012755988492) (lf 64327403610195) (lf 64327403610195)) (node (lf 17248952557) (lf 8707610875103090622472) (lf 17248952557) (lf 17248952557))) (node (node (lf 9731956871) (lf 3342701) (lf 8707755016679445807160) (lf 9731956871)) (node (lf 65424633258023) (lf 14630469696) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357961242) (lf 107758515421220) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2039929) (lf 6789167508031340363788) (lf 2039929) (lf 2039929))) (node (node (lf 14564139169) (lf 1597504) (lf 9003056050843736145988) (lf 14564139169)) (node (lf 55531042054213) (lf 819754094670823476) (lf 55531042054213) (lf 55531042054213)) (node (lf 1990891) (lf 1062950674377728056) (lf 1990891) (lf 1990891)) (node (lf 1153060609606975724) (lf 972878680487821332) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1319069) (lf 819734303461523472) (lf 1319069) (lf 1319069)) (node (lf 58829174300683) (lf 9298140907827865796680) (lf 58829174300683) (lf 58829174300683)) (node (lf 7181262891) (lf 1062960569982378058) (lf 7181262891) (lf 7181262891)) (node (lf 3375377) (lf 1044936275599491108) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9740205138888510980100) (lf 3359055) (lf 8707755008982864412714) (lf 9740205138888510980100)) (node (lf 131953073684624) (lf 113261241024556) (lf 131953073684624) (lf 131953073684624)) (node (lf 64327672045589) (lf 1004418175020449804) (lf 64327672045589) (lf 64327672045589)) (node (lf 16443662515) (lf 9002839845076273135624) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731956877) (lf 3449251) (lf 108864805060676) (lf 9731956877)) (node (lf 1515577) (lf 14362001492) (lf 1515577) (lf 1515577)) (node (lf 53332555817045) (lf 129755190755364) (lf 53332555817045) (lf 53332555817045)) (node (lf 136905775456441) (lf 111060070252556) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12550627475) (lf 819749701120606252) (lf 9003056058540317540434) (lf 12550627475)) (node (lf 98531217821732469624815622) (lf 981883680853753908) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906709733) (lf 14765514844) (lf 15906709733) (lf 15906709733)) (node (lf 2105591) (lf 972885277557686292) (lf 2105591) (lf 2105591))) (node (node (lf 1368103) (lf 963849491537641488) (lf 1368103) (lf 1368103)) (node (lf 14832722061) (lf 1080981565829988436) (lf 14832722061) (lf 14832722061)) (node (lf 13429788193594314407980) (lf 1062968266563772504) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3178789) (lf 1044942872669356068) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335429) (lf 3277107) (lf 1044956066809085988) (lf 1335429)) (node (lf 90068884478223274941366282) (lf 774704904257503260) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8781650092016033906830) (lf 105012487421960) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584210991) (lf 8559919828922833928200) (lf 7584210991) (lf 7584210991))) (node (node (lf 1155085) (lf 3391835) (lf 9002902918560800620594) (lf 1155085)) (node (lf 8929043885775664726162) (lf 117659824472116) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798002144061571222) (lf 778260) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905641320629) (lf 8560181037701221892104) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 945853788618670227) (lf 774708755769425936) (lf 120960775323736) (lf 945853788618670227)) (node (lf 138001260109995) (lf 810742495222071340) (lf 138001260109995) (lf 138001260109995)) (node (lf 778327) (lf 1044940128319766570) (lf 778327) (lf 778327)) (node (lf 8389615675) (lf 9003056020057410568204) (lf 8389615675) (lf 8389615675))) (node (node (lf 270359) (lf 10939531348) (lf 270359) (lf 270359)) (node (lf 48933166948361) (lf 102261024522298) (lf 48933166948361) (lf 48933166948361)) (node (lf 9076870068535266164902) (lf 990899676537126980) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 8658034785) (lf 801731996492808228) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4630683653) (lf 3522875) (lf 111061815083046) (lf 4630683653)) (node (lf 24741897609229) (lf 1080949679992602652) (lf 24741897609229) (lf 24741897609229)) (node (lf 102158438020455122562727954) (lf 909801897895477256) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13577380161132323242088) (lf 828737101985251336) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10537246853) (lf 3228003) (lf 134152767569976) (lf 10537246853)) (node (lf 11363716797751741415444) (lf 12482773050) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 12691900407449987498068) (lf 129755190755348) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 7986798647) (lf 882782497342128140) (lf 7986798647) (lf 7986798647))) (node (node (lf 1499287) (lf 89620667432988) (lf 7969939303522319876164) (lf 1499287)) (node (lf 1441222253865320504) (lf 94564443127852) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 942187) (lf 12819300408) (lf 942187) (lf 942187)) (node (lf 70926889492573) (lf 11408850964) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1826971) (lf 9664364560) (lf 1826971) (lf 1826971)) (node (lf 14564270277) (lf 1135039055815114816) (lf 14564270277) (lf 14564270277)) (node (lf 132506789388489) (lf 1062958376529264710) (lf 132506789388489) (lf 132506789388489)) (node (lf 3293443) (lf 891810587452260388) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208302727) (lf 3211591) (lf 8707691958588081111082) (lf 11208302727)) (node (lf 11745419407) (lf 9150548916650155622428) (lf 11745419407) (lf 11745419407)) (node (lf 51132995624981) (lf 860285394758287372) (lf 51132995624981) (lf 51132995624981)) (node (lf 1974505) (lf 8560054936911655288840) (lf 1974505) (lf 1974505))) (node (node (lf 11745222791) (lf 3441009) (lf 8707773031077955321912) (lf 11745222791)) (node (lf 101717107957927) (lf 16912449600) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733439131) (lf 122608834625572) (lf 121510733439131) (lf 121510733439131)) (node (lf 70926621024345) (lf 7969759128750899150860) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 118759605141654) (lf 688163) (lf 8560262136579375169606) (lf 118759605141654)) (node (lf 97926681115941660810297348) (lf 981883680853590068) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8929278100447367282850) (lf 13154115652) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1153060609204256988) (lf 1098979471933243412) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 303139) (lf 963849490866372624) (lf 303139) (lf 303139)) (node (lf 12175328519691862294538) (lf 9298276015816687157320) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040943819) (lf 972892974609006674) (lf 16040943819) (lf 16040943819)) (node (lf 3522833) (lf 13288128548) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13490004103) (lf 3539279) (lf 101167015591986) (lf 13490004103)) (node (lf 32439284441139) (lf 11543511084) (lf 32439284441139) (lf 32439284441139)) (node (lf 102762974726248130400518164) (lf 1044940126306500620) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16846315699) (lf 115457848393736) (lf 16846315699) (lf 16846315699))) (node (node (lf 10805715085) (lf 3219847) (lf 120959433146436) (lf 10805715085)) (node (lf 66524816023605) (lf 16643981396) (lf 66524816023605) (lf 66524816023605)) (node (lf 51133398294557) (lf 134155384815652) (lf 51133398294557) (lf 51133398294557)) (node (lf 141303956283577) (lf 127552744914956) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14698373275) (lf 1080958479508570156) (lf 8707908156658962727000) (lf 14698373275)) (node (lf 127008023060679) (lf 963869282746941492) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676933) (lf 15570821224) (lf 15906676933) (lf 15906676933)) (node (lf 2056439) (lf 1098986069003108372) (lf 2056439) (lf 2056439))) (node (node (lf 10847144907794593103878) (lf 1116971880478933008) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1613965) (lf 131948912312404) (lf 1613965) (lf 1613965)) (node (lf 132507057873069) (lf 1062970465587028060) (lf 132507057873069) (lf 132507057873069)) (node (lf 3309861) (lf 972886377069330468) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204363) (lf 3424567) (lf 1099005860212703268) (lf 1204363)) (node (lf 129204361732267) (lf 7379508363183486566428) (lf 129204361732267) (lf 129204361732267)) (node (lf 13893181585) (lf 122604673597448) (lf 13893181585) (lf 13893181585)) (node (lf 16175194343) (lf 9126969352) (lf 16175194343) (lf 16175194343))) (node (node (lf 24740957921293) (lf 3277149) (lf 8117540267814424346674) (lf 24740957921293)) (node (lf 31339638579237) (lf 136351522422836) (lf 31339638579237) (lf 31339638579237)) (node (lf 53332287348821) (lf 108858027065364) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905641205941) (lf 8707773004689676255240) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 46732801187861) (lf 927831143100301328) (lf 127558113624156) (lf 46732801187861)) (node (lf 1126004372998078634) (lf 9297969755648862617644) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1827023) (lf 14966734898) (lf 1827023) (lf 1827023)) (node (lf 16980599027) (lf 108856349065236) (lf 16980599027) (lf 16980599027))) (node (node (lf 778267) (lf 136350381572192) (lf 778267) (lf 778267)) (node (lf 12101460469257547055112) (lf 1135017065582231616) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 66527500738633) (lf 1062957271447494724) (lf 66527500738633) (lf 66527500738633)) (node (lf 8657838145) (lf 945847186716147748) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 13221601413) (lf 3440961) (lf 127554489745446) (lf 13221601413)) (node (lf 11611234445) (lf 900805693824106524) (lf 11611234445) (lf 11611234445)) (node (lf 133605361344659) (lf 990866691188293640) (lf 133605361344659) (lf 133605361344659)) (node (lf 1657395039200706664) (lf 909801896485879816) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1171471) (lf 3178857) (lf 8117450199120411656248) (lf 1171471)) (node (lf 134152768102578) (lf 117660227125306) (lf 134152768102578) (lf 134152768102578)) (node (lf 14564384969) (lf 105014769303588) (lf 14564384969) (lf 14564384969)) (node (lf 16712130775) (lf 891789696731217932) (lf 16712130775) (lf 16712130775))) (node (node (lf 12282159239) (lf 11543273516) (lf 9002956971651933814852) (lf 12282159239)) (node (lf 581699) (lf 9150548925446248644652) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 891813887665029176) (lf 1925349) (lf 1925349)) (node (lf 14020102025499227553884) (lf 945853783786012692) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 8191210140627507527822) (lf 136349106503696) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 119310502109321) (lf 9150512912042392404040) (lf 119310502109321) (lf 119310502109321)) (node (lf 1117024664621465828) (lf 945866978798223434) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3211529) (lf 1044932977064558628) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208417415) (lf 3342663) (lf 120957688315946) (lf 11208417415)) (node (lf 8781505959233624260750) (lf 1080949679992864796) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51133264076869) (lf 9396019212) (lf 51133264076869) (lf 51133264076869)) (node (lf 8255348851) (lf 8117369107938839773192) (lf 8255348851) (lf 8255348851))) (node (node (lf 1187857) (lf 3539313) (lf 9002956965054864048184) (lf 1187857)) (node (lf 135802102669479) (lf 119860189937736) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003407855771) (lf 115455096930340) (lf 138003407855771) (lf 138003407855771)) (node (lf 113643749955258445950812216) (lf 7231952416195958210572) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1269787) (lf 14362632278) (lf 8707908146763358076998) (lf 1269787)) (node (lf 15369543813) (lf 7896107282434980642868) (lf 15369543813) (lf 15369543813)) (node (lf 7047258181) (lf 13557555274) (lf 7047258181) (lf 7047258181)) (node (lf 1056863) (lf 14093533204) (lf 1056863) (lf 1056863))) (node (node (lf 1368227) (lf 7896107262643771342864) (lf 1368227) (lf 1368227)) (node (lf 14698504331) (lf 1117005965339295822) (lf 14698504331) (lf 14698504331)) (node (lf 15772246187) (lf 1044950569250971730) (lf 15772246187) (lf 15772246187)) (node (lf 3326229) (lf 14764703780) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1138699) (lf 3375445) (lf 8560118010396182773810) (lf 1138699)) (node (lf 63225878437907) (lf 98967723868206) (lf 63225878437907) (lf 63225878437907)) (node (lf 103367511432038939215151126) (lf 1099000914021089292) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528306159701) (lf 129751499767816) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1319057) (lf 3473789) (lf 118760544075846) (lf 1319057)) (node (lf 12416639157) (lf 131955757547606) (lf 12416639157) (lf 12416639157)) (node (lf 68725987057693) (lf 1004410480183771174) (lf 68725987057693) (lf 68725987057693)) (node (lf 141303956185305) (lf 7969876222341210996748) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 51129237020685) (lf 981886984287633466) (lf 9003074085033454960744) (lf 51129237020685)) (node (lf 7896134315035445444742) (lf 1080962874132398132) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7047274567) (lf 16376127604) (lf 7047274567) (lf 7047274567)) (node (lf 2023663) (lf 972892974139195412) (lf 2023663) (lf 2023663))) (node (node (lf 127005875364007) (lf 100066027552796) (lf 127005875364007) (lf 127005875364007)) (node (lf 15906611397) (lf 1135039055815114836) (lf 15906611397) (lf 15906611397)) (node (lf 139104396091621) (lf 1062977062656868447) (lf 139104396091621) (lf 139104396091621)) (node (lf 3227943) (lf 1098987168514752548) (lf 3227943) (lf 3227943)))))))
set_option maxRecDepth 524288 in
private def p34625 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11947b65047a08e117422c8f6ea08f3dfc23891369e671c8c2868750888b0d2c2224f319e623ccc23890469e63117422c8f30a56313f493f504b8272412a957c45d227144ee238845d2275033606681be832f1e5c28b92a9085a225444b890511fa229c44387d3032e11fa956c56f0b854aae0e388b303061f9642387e4a4ff073493f52a982ca1c7421684cea54f074c0a952a58e4a0c7a7f6d0091fd23c7422b8fec8a53144c29452a3895a128c57e4361807a0d82950c51d09894a7e2c585c2a53b450c7c5846d22e14a6e30f861d0aad4a66198813705c94a5e45588ed91de23b294ac513038e13f429252938b1616fa948c2590c8e09aa947cf77228e114489f528d9f26452c22d916aa5171dbc3bb874ca5130cf401b812724620d5a222c67908894a1e0b480a70315413e3d186050e9d412e28e86c706ee126279acf35209e116c8255285997a379c22d8da2a5073da488a845b21f9111608a8444a5033bc475a845b1dd549fe289879f0a4a480c8c7527d8692177c2ab527b847e46ea190c32f064149e60d381b102a5202e41c880aa4ef06bc0de8152a4eb4994939c1cf0362063a938d26724d549be937845308963faa937d00708be3fa2936c29b004608940b98322a4d7015c10552698a36147422052678b26163c3c4428183ba0a02932c1cf02a5498e22d9110a4c31c941905009a0123c842298f24a01311b422d9008a3fb1e8c8fe525f8696111292ec57f009616a403888c391861f0645287c082b7074c0ad525b826e0baa8d8c1df0b16081a406c63d2362203292cc0c3049d0c8e1978322a4af0cbc3928322a4ab177c0498230a4a7157c2d452518c56189c2ab4353867a0d4a8abd15722860e4c895515787320e348ab524f8732157c1ab524d881e0f82925d1af0f8949263bb876d0e1d491e3c7873ca48b04e424b5243806648ea920c1a70362055291fc32f0cd619bc18f523d83b6021410c523b8aca0d62428c8a510a148e60d381b102b548de0848035056211748e39235a37e049a3eec8a50fb948ce32a86470f1148c642987df90721f7a8c8c5470a921cc2403c59523211ffe08f818284031df43bc820104bd1f4e25685248613072c3cd85130c2e0cb40618309114e22b448288db0fce203448187d311b248bc12780e901d618ec31e820f0b02012404080270b9a156c10c8809100e229447487b7116e1ffc007853b03f204bc35a81a50ed6057c3898322a45f185c19680c30499235647d88fd11a90cee3c88327039a0cea916c793067148ae289879b0a4d48a62b385cd03b602048f08217244f46bc3f75225a41e1e843c446ef8dde1c043c4522388d2049a8a8c085042d205647a881482bb05742b5856722a105767f885631fe505660ac81a902b9488608a844885a70cac169406d805a0d5403687bf109546061939180a43f00b41aa420983be018c12c8208a43b0b5c8c8521b8a3a46540118167037d486641d9217920a203290ac8a9242723f43f052118272056a907c7210e3e155a906c1df041146460ef9190a41715c437d85bea4131c8c2868752a40f058c26852058a2607348c085272407210c457c8b1115d480638e8165062147fe197872d23fb18743c451fb8a360cbc3978788a3f319e408a8296832b19a42ab86bd0d51064e0c981a70329478e29d91e30be147de2b081eaa3eb160c028836ea3e707a48f8c06f23df1fc43dfc8f70f7d47b607a83c700f947ae0258070917f075c3f78849117e07ac1ab86870b511c4639287888e1b1c443b7870ca3d3232c3f951e78e7217c28f2c7ab1091478e46388f5116947860eb8031047a07b28efc5cb0bd947762e6823b0bd9476e0e78156a3b32134465c8e91195474e318826c900b474c40247b990a21ee43fb81e88f6b1ed44718690a3af1b2c0a182e8a3ab03f403e486390c6474e47a8848a3a30064009807ca39f218c47a87eea39b15a401b847106b1472e33b872f0531472622e81090251471e2b582b103d947163658143092d470e0e381a50a4a1f9c48288a68fa303ac47d88fd0fa1470609491bf8fea1f6e46887daa37b218c47a87c491d71b9c3798788903b207448288eaa377022c05e46ed8dda1bfc3c445f38b160b7402f820a8bdf17cc29685eea373172c2f851b78aae18bc3358788a36b022c128822e8eaf147c31684168eab1d543b687569007106450247bb8f76200a42ec8a510b946ce3b5863d120646c648288d290ab23d443147ab8f5621528d7c8f5100946b642b8864a35704e40df482b8f7620aa43ec7b510f923062bf836c8f5f1ebc46048178f6a205a42bc7af10ad46a643388e910f5469e1a2836090d721ac40451a58be2468e43188f5118d46863c7863c8ffb23dc3fe519f8cae1702435c7b910d51fee47a87faa33b16042d4519b81da4666456919791b61f4a8cac13d0282008a09fc13f0276008a8c9c1350266008a8c8c0630415463e193833a8d5b023412982328d4f1ab42a086a693d727ac17b82f1156527ae56a82f3154927964f589e9094e27928c6c38308320e128c4c1a903620642749c38b07320e5474941e983ae07a28c3d18723123f948c5c29f2119462615182ad1f65461e7e19077054e42da8c2c44d08be3e028c1c33d08ce0d4a703d1831c0e009c0158eb29c0f460c70d80311c0d460e014802f006a38228c0c1cd0671) (ReplayFast.packedGroup 6 0x71427f926ca64b1cbc2755323838e027c91e92eb115a06748cb80e8a643129498fc365263b1ae40988480a40f1c5c0b0832909fe1e440e38513114e22a4416921311c60c4c1888183030a1cfc39e92070102173433181070bda231c8d78815116a085c14086b70c3222e298dc13705d14b9e30a92e6a633030c98bd18f25de03a298ac61726274bd446f863a8fcb1f944804ed79dae08f4838531182ca1342987c1ab03720552986c58b2617015c90652bda57a149a984c58b24194c1e3c9918ea60b05b427453038c2a1022980c59507054bfe38a84d0a5fb0f6c27452fb8ace08f48f092f9a3d217c2975c1c725d54bde0bb872f09d118fe3bf84988c7318fc3ae8638a5eb0714979c79d231d4bc6062918f01d64bbe3ea8842a5db1e7c8c752eba47a48540c2526d8f3e49b2974c159026e0c1a973c0c508114b962b885c2a5c7236431e52e18e4613a296fc61506ca102a46fc84511bd4b7696a8528a5b7497403e52d982c61c5421684cea5af149c96ac8af11b94b4e43787cea5a3186c12752cf8b1649aa966c87d109d4b2e38a84ce91ab235439f52c18a4a4af639f92a991c622a2947d23d24e34664075526da31e210c4578526a4bb014c02a81bea4b7003c3f552598ade16fa8cdd19b2479493e0d288baa49b1f5c46f523b8ad24b0291bc56f252548b61b98498a453031407552238f2213fc2924837906e22ca90fc1150cf20a62903c73d0ac61cfa184c32f06110d562ad8354a40b078c93648bf8ad222fa12ec33304b90d261a4924ca387144c8e141978d62065a8fec33124b547de1c9925ca3e7077c938406d867a01b28f6c02b23e5479e823928ea38f00a491147d38f2e1f4a8dac56323cd46361939204a30714549545151805a493a485c72123f924261969258920f0c9c916490583ae48da481c33d247523f611e922891f70cf490f48f78b9e454247ac515240d230619f88c091df00d48e348e983ae47da46dc03b23d922c60f091b483cb075c0f2424d865a093210cc1db0431085e0ed821687b30d041ec45278a26149a1b4c33f06d10dbe19f836e85ab0cac16a41f983b207e20fac1d903e907de0ec81f683e707640f941fb83b207ea127c32d049d0f561a083d483d7075c0f541e783ae079a0f6c1d703d90ce61938338866f0c9c19b4335864e0cd2452c3472319226619e8354908f00dc8c14351867a0d421acc33d06b110d61a1843486d70cfc1b5436d867e0db21b8c33f06e110c61a1843088730d0c21c4433868610ca268c51509a1102628c8408908b211c4224837908e20da409c84710251f5e42387d6834b22c40d247e391621f8a43ac8b110e920e645888988fab22c43ea47f990721fe23e6c8390f991f0e41c87c2801f229400748a1914a22823e5c8a50f95236646d88d890e7236c439480f91b6203a441c8ef1105206e477881a911323bc444486191de2182471c8fd11f5225e47e8896910323f4440482f91fa20ba45cc90511711ede48287b6912b241444a4885920a2212437c90510dd20b6482882c91a32344471489f91a2227a448c8d1112120a64688828913b23a444e486791d2219a3e3c8e90f8d223e47b888e904b23dc41248b591ea22d23d4c8f50f5121e647a88788ed724243b548bd920e1daa45dc90b0ed522e6481876a8a7722e429d48b7916e14ea45ac8b50a751fb645e853a8fd722ec29d41a58fda06923f4c7eb03491f9e3f481a48f6f1f9c0d2400f8f6e003a3d9c7b3001d1ec63d8800e8f5b1eb400747a98f52003a3f0c1c70a26149c45488fd0fc205840c188fb0e2e1cf44538905105a0aa4188c32906210c4e1948312899f1454267447f8a2e11fa240c5170901102e28c840a87a70d041e943d786820f5a1e8c34107a110de1a184368a4b144c29245218a261482291c5130a4546162339184a567078495e52a5839a4aca1b0c32f25490d161a28360a4d7077c93552458a3a491293ec1e124f949861979260a43b165490e523d839648aa8c0c79f230108062e7923c81af035c10052218cf248828e6c33d239947862b391e0a397078c8e55201865248028fac33f23e9097e199825e882f147c20b422b83c208aa117c1e1045d08b60f0822c89c7146c27143e186920f82173c33105cd0bae19882ea85db0cc4176444186961102192c32f06490c7e197831e863b0cbc18e420b83be082a103c1df040d08360ef820c8463078411846ad83c21ab2149c1e305250a5e0f1829688930d2c22444438696110a102c1df04090e0e1a383828937147424d44998a3a126224bc51d092d0b9619882e485d30cc4174429b83c60a6a14ac1e305290a660f18298846707841194385868e0e121c0c34707010df61a3837c86ff0d1c1bf44478696111a249c51d0925125628e849489d7146c27544e78a36139a272c51b09c913a628d84e8a56f0d1c95b52b586064ad2825c4bf209549a61a59268a4ab078492a51c58a3a47128fcc1e323f1475e19891d68be7077c2f942098b2a0822964c03706ad4b1e9188356a58b0ff40c9481f91de207a961c16b03154b0634792bf86ae239642888e49e6b041c9444f319e623cd295ec253011a08ba95dc7dd11c94ae62fa85ff0aad09763c4825d037d4ade03185950709034e06b80d300450d5e19e8356a56b0cc4360813705d14ace289879f0a49411e823844f08d2)) (q (ReplayFast.packedGroup 6 0x32fe2bf85a684ff51cc66683f5065e0ccc67c8331040e151c1028019046651cc65f8043236233aca2d8cd3199a502c60d839307ee313c040948b1982077419f857d19de156c2e6823b04fe18c421185ed297652e213fc1dd066609c4a4284250f8a09fca5c4c2b98560e4c6c254bd8022469aa5dc8c704ff1ea413f88b4a9730cbc55c5473a36233ac1998cf906620814021855f28b6502c618889928e6306aa42c33304d609c411a80df0166521462754b7a36233e4a2d8399071a36caa5ac0352576305aa59c66d24bd52c615682b1191d52be0f59335113152b601c802d183552ae2a78232a9530424a53c32f066250f414d866f1bc952960838109198250f466e54a3855a07aa15fc67d057d52860169472a8b300b4a3e4805900a2262618c38b073230c2116c32f06620ccc11694590455527ea4f85610abe3332a4fcd990ada33aaa4ec7af0b49526ea058cf8a93315d43a586a29e6b11c479a54978da62a7aa4ac03527f91a962a786a4a913331c14e9489054a3252a49d40b18495226a448d1ca6fb1fdc3f887c10f5e01bc9be85a6a923079ca47d3570b4952369bd81eaa9170cbc1988333040a006c14d8549040d522619783310666083614a82930a92006c1065487811608caa42c0810141520ea058c2aa903502c610547f81f209c2a3ed473113151eea399150a8f3012ca335477865e0ccca3ac5df012608caa39c8530f8601c2a38d46703d151be3e08070a8db4d5c2d351b1a36233e2a35c5cf07a94aee01580291901471e08382a928864aec8e354438aba0aa4a2154698ac24d644745467a3de01c2a32d1ef03d1518e28c80cb0349518642b87aca887198ca21545f8ad63802a2ec00f0fed516e19883330b2a018c10651b186620ccc8d854598a8e006410653cd81064f340515457846a09a2a2ac3330ca2090c07c826ea8a715c48cf545181061fdc3e580a2a89f15fc1b4544d8906512e02c8382a89302142e783d6a88f020c05154458af20eec1a254438da211a434754418cda1a8aa1fc035024d50f619783312877045433c829a8f8f1f1c050543984824d0aa1bc333282150d6197833328554d0e1978333268550ce3378294a8634d8c051542f8102028a3e3c7c70fe550b6336874b0d5550ae045822aa8530e4c2bf942780960dbaa12c5790689508e01a91bf824e46fc0f55253871615fc92954218b120e0a21ac667021610d2a0fc579077f0efc1a2541d83da506e34788d10fe950663ee8126a82712740aa43c18782504aa0bc6630d1d50560dd81ad02a94df606f937ca82715cc1a254118cae09c2a07d19927d5503617a8a8ea8170cc4199940980ae0812a03c6170c754eae0d581b3275550163ce931783924c5a21ec549070210f424d535d8cee4d7239fc7170e7d500e01a81e491171ac425486da8813032c204488582720552439c0b103a206423aec0c51116221443988a708161d749f55401872a494a9ffc02b0ad60ab49fec07127f747bc0f553f982ee1cbc27353a18f224e829fbd2ef06714fd60b093f38e2e0c429f8c6c905d94fbe3c884f10a4d4fb63cf93eaa6ff072c9bf53eb839614a29f4c21126894f9e27f8184a7cb207c41853e38ff21fb29f0c4ff15f14aa62b683568e834aa43a053df827e008c14282e8a7bb185431d53db89f213dc5fd53d98d660b529ebc14309354f5635886dea7a7059c0c553d18226043c0df53cf878e17129e6c4f907ad4f2e38a84f5248d4f26197816b037d4f1e0b5832291cb2394345539b82624e6a9e2c313278720bc41e5393a7262262976c1cd25d94c4638e931093a305ac93047ff85e227422e3c16309ee1ffa2e2c5c50a7a171a9e0c0c503864d1e9a393bfa33203a29bbc16b26ed4ef610d8322a6df4dbc07453bb807602f29dad3b502e20a4a9dcc04903f14ed68fc93b505294ede0e39346a76b19dc27353b38eee472c17453b182760b929d7c87311594eb617286c505314eae05d818aa75309dc90053a784ee0c429d2c14309314e8e09c8498a74314949cfd2a90e794af63c892bca73b05ac0c7539b8d720b4a438c689023e3e4a240c48110e14e660b881bea5a74b4c075525b8092160492d47e189fe1f829cbc7cd10a54e5643387b0a72716a49c8c7af10954e3e88e8f6108e243d29c6c72325f94e2e9098184a71304dc0ab53878a7e153c35453858ae21aa29c1c89711514e068c781850fc6210a9bfc0c501d14df63188270a6f74cd41ab53798272126a9bbc21b24ad4dd640b87b2a6e7059c0b48022a6e305b40c8536fa32e1fa29b6c16b24ad4dae2bc86a8a6b7185c061887710de1f5c40988d326b54da630b80c3114e22b490b919711b24d6e917935b01d14d9e3b787770ea54d962f893638f9a233a9b0c721046609129afc6c30f11102630d8408a6bb19cc3c4424d8c3609329adc23b0c754d662d493578f5e1fc29aac843115e14a29a9c03301454d462ee8232a69f1cb4191534d8f521fbc0f643a1915621841d0534b8386481c9a353498efe097a9a3c4ff0f22149a9a2c1610e2e0c4a9a1c5d504594d062bc91a6a35714748d5533f8f264cf68c7933b8e7e4ce6471883c890322242405337839a49b296ed2dd0c7523263d788c8a6271e7498953358ff2214a999d1990a514cc690b87cea65f06e40a9532d843e1782995c13f05d54ca6065840aa64f) (q (ReplayFast.packedGroup 6 0x12526d7c7770ede319e350874e968f1b2c9eb4ab3807207b245fc0830b9646941ea4173844205cc18e47fda59a0d623f6c7fd0fe10fc601c856d06b10fbe0e2938086ab042c33384368403331c45f8d1d1aaa325462e80390ada0a9408381eb0fee1f7409382011b5e343a100cc9508e235fc22d8d630cda119c6b483f11af600e42b68d1d054a07ac3f988cb0fee21443f791af0ff20cf411681d9066208e42e685f10e662d1c15d86fd0d4615c41f78d771abe160410087ed06aa17b413e85a115652d1e2388d7f08ce35a401c856d054a07ac3fa8829045a1a9c36786fd26fa34da45dd46311750fc601c856d1a3a325415281eb0fde0cf46338d0f07e22d1c22d846d08e2358c6b78e011afd32963a58b4d8aea1aaa5a3c22d03b20cbc1988333169a2d445a3827d19490fc664a80390ada347408382a503d61fbc3fb83f1184a0aeca0c81511ad10fc66338d0f067a08b40ec80490f5202141f88d5e87df11b41f78d6ea833119ca0c53cd820e04829bec2c905f546fe2b68c8f8072323a688cd1103d946c62e685f0a3531fdc3ee81209c0315d4a1648f3908a23ca6f2c7990dbe37564798845067137263cc83389b6f14fc6d2c54f0d45367626484369b0b1eec42948bf917e331a67cc7db024d32ee264843723520f5a62dc3ad0b7930e63fd81f6917f22fc2b68d54917f355445f8c39007250f411681d90666316ca1b8ddd19f20ac465d8d8499f350f46ee845b021200e47008d1919f246fa6c2d45711dd35462e685ec9a8715242a085c299f30cbc198829d05560a543378d5099530d648ec85ec98b750dc6594c39987203e46244c39845a316c06f8d55007250f415581eb0fee1f743e08ca919f2350c6c2845b01e630e26c2cd8500720aac8df4d85820252a26a1d43d08e203cc6e48c3899f300e415581eb0fee1f74a1e8db698b7355401c943d01f231b46248c5b19f2346463e4cf9856233e268cc32f066219bc15c829499f307ac65dc45d021248d2654c04900d532960f882151169239e47387f903d5323e68881ea9913012403848bf9aaa00e4a1e832f066234646528c49117e116465d866f05360a5400a801b053a0ae447487f710a232246d28c16991306ec0d6806702a522fe01c833d045a22fc60b8049073251ea45fc039065e0cc401d88bf197619bc14d829500360a7447487f710a236741ab48bfa87a329401c833d045a16040ec832f06620ccc3308c8f053a52c41498295003e153c1198c8919520d5c45f884b116a1ebc2e685a719f232da654c39502a232a2647c03911d21fdc3fa885111a20d5c34783950da632a40a88c8e9a33355401c833d287a0cbc1988d1911d21fdc3fa87dd10a223446c2847122a20d5c1ca8dc9187237540a881271a860404369829b0cb61a3a6e4c109024d361601c88e90fee1f74a1e8d851b6f31b4084845b024d36be11f94349b0b00e411688e9287a3614a538015003636bc61c8049073252526d7c7f710a2369644c8d9d870e366607a807c9b0b1fdc4288d1b88b60d6268ccd55007250f4197833106660a741588293052a007c2a7866f046631f468d8de508b634440f4823928aa380a688c7f710a20d6267cc631066603cc121826e98cf0cbc19985d5290d31861998270986308f40f44c2b8b9a46d2406c4c907ad100e0f3827fa3d217b2116c80d07ee30ac116880d1b3209fc201856119f2516c1f183f303d230c43f787f70fe6319c6d28daf10aa1f2c4658c60986333e4a058c2b045a366413f84030ac207a46188c150fe6232c3fb87cb0fde215440683f307c608b46cc827f0806158461e8c3518c346e42e593cc986308b413f8d9928fe100a615cc2b045a366413f84030ac233e4a2d83331b6e15fca058c450726012c9be81e898570fd4406422d901a09fc67c8235045a30ac6188237047a0fd468c4c3199f208d4116827f18aa08e41fa8c7898570fdc406ccf9186230ac630880d19f208d4116827f046e5202630c27f186230ac67c8235045a3184201856123623722630cc61046e3442615cd9904fe100c2b08cf928b6367403381e90fee1f044288dc91b0a30ac8f54c319b3233e461894732906100c67c945b1b0a09fca3fc561072651e40f454739862366413f84030ac236743dc8dc89b3b524c67c4c3199f2502c6cc8d9d19f209fc201856128b630c444c91b190a61fe467c8d9904fe100ca4488e89b3b33e411a822d04fe344411c83fd1b39366667c940b296a09fa406d40b1829100e67c940b2362203420183fd1bf9100e13f91b119f2100c11a82392915100e8d88c41101a100ca398d991b9221344658ccd066617b4318947ea8e70fdc406440384fe46c4a4f8567080637f2406d1b1101a37f4a4291b118ee51cc13f91b119f208d411b948b845a345aa42d1b107ea527aa39d1b1101a37f413f8c41005607a48d887f710a237241fa8d989b9309fc0159484901b46c463b827f188200ac2b3823d199a20346e4808328e61fbc3fb87f310aa1f2c42888cb07ae028c2f884f91be60fcc6cc9485a96e2262a39c27f047a334e2b3802b03d120368d88c7728ee345c8d8827f188200ac11e8567199a07a404087ef0fee1fcc8d787cb1196085c05085ed0be2185c3c7880d121133362e685cb1a2e51dc6e4427f99f2502c666827f1836009c6274ccda93609fca5683f71999) (ReplayFast.packedGroup 6 0x173c6b6404f99f6376c0338d59079e173ca9295150abe00dc1ab884f1122214c3ef88490f5603f4027847b0dae205ca5a8ce11a4e041c15292888daf06f40d78156809f0f3ca9295290a3a146c1b784b9096a002c02786d70db2048c0e389d709e62bea4ebc51d231a149c456919701d6275a6fdcaef094e2bca6edc5cf2a5934e6a5a8d90998b12b48fb45cf8b9e539c6ac4c53a912293a2e7c5cf193254941c5855f079e00dc1ab88530ff2393c66545cf9a72314c01c95250716157c67d8c99079e0d5c42987f903d63314614829d0b9e4a12662cc530072157ca92838b244e3262629cddb18a63314a92838b0abe326401783cf06ae214c3e181511bf549a6a5a8d669c9f0aac0f54ddb9bb632649348e4e902f0ae440b52859a3e0a946655269aa4a00dc1c5855f244f0f3ca5b8356902f1dec0db866f05ae0a5c14a801b102d393e0a88c289bb754941c5855f2a52147c6ed8c99006e0d5c42987c30ff2489c07c8e4f078a37ea913c1eb24430aac69c4dfba3d6307a6edc3cf193133e62648cf9101933fe00083569033075c477922711ed173e3bd81b700ae0b5ca2a82050a92173c14a4817840a173e1288322879f376c1e78d59296a116c6b343cf9bf600d42b081d71bb6549419f95290a3a146c28f881919fe368c158845d1b220d2c910844324d2348c080801f0036152432d854f07c236341e78c2f24d60b1c9068281102e14ec12885cf1a2520666fd80350ac2376ca92851d0a3611c41c592851a160d2c910844324d234d4080801b0a92196c152881905020b1c10543cf8ac2075c19f804b03d61fbc3d587a9116a0f3ca394819a96220626fdcddb1bf633442388cf6a927006ca494dfb9bf652d46704dfb9bb6116c6684ddb9bf61504934857907e6376a6fdc3f32a76538ca738ddbaa7a37ec22e8ddaaa7b11bc22b8de6a9c754ec28e851b29c6110aa9dd53b296a54f46fd84691bd554f623784631be154eea9d846308ae3762a9dcddb08a237aaa9cc74f0a2154de00f83e0aa6b0b5c1834d5d9aba504e0d781bd2825547e1d184289abb547c6ae55338f722262a98c3c502ad46a68d481ecaa3f0ebca8f552f88ba1a3a6ccc03b1b3154b60de81af02a954ae16b829700365152a94c57f0b025492a93c84d119617aaa46c039072a5232a92cd5d0a3a147c95b8cfaa8cf00aca3347bd8ff61ef2a91c03929195486045822eaa3f147428f94a6a7fb01249fe551d8aea1aa2a8dc0391131546601f91a6aa2f329ca568c8caa2b0e3c1c58d94aa27172c45a519b87e63192606c1cb2335298e6068a62aa2313e427f8bf28d171ce43455391a7222262a87c097048947b602491ec981b30342798c10aa1b17bc8f491e0a72f0d649cb80a2aa172154a315509873223eaa83c17b29ad54160bd8510aa07160402481f6aa0315840f454ff855a2a7aa50c399294153f62ea8230a9f707343cf833924064a92a7cd397113153de0c58510a9eb290c2798bd2a9c70054a7154cf8a3a147ca6754f3873201c2999c0c503964ccc07554f181fa10a2a77c5d50c21539ea0f94e686ab13241aa54ed8ca21842559c56d15650db6028858306d953ae94b86e2a9d3218c481487b8b9621ec43e8867109e0f5c0018902a9cf49dc37e94e5876e4a82a71c3b7234d1ed63da884ea9c3025c0d781b70a3605fc0c684c908ae2932615c23b18554f5e9eb8852a9bf146c5298bf509e62feaa6ec51b0a3e536e04985df07c153663378298a9af1ccc28854d5803202f2a69c51d0a3652b2a68c0390f720d62126c0cb0499533e1d994a6a99b2e9499b8beca99748c409154c9896a223e447884aa98f1e7430a81c9298b4b8c19c54c38f3648f496ad2d50c7953063ce8336a5c74b8c42054bf839a1e7c38a84f1120e52ee99c873ca8cb519403a54b9895212c42578beca96f214c3e191eaa96b19b493454b190a22262a56c34b244152a615881eaa94f01641bf549b80f609caa44ca53267b13c452653018e5e05dc19152358f261c5499e51c18b9632a62b28ca8a36b018c9804e9f8a2613ec34187d3252e1b7a72cc7a50e1d1c463d187109c9f157c214863106a238fe9c885a69c6b4f4492f4e2f80a207da406c083101938ae11e88ee9c4b08dc72c4e1d9c3a0a9c1548e1a9c3b38741588e3499f314dc21b4cbb8b120e023d9c7db0f910d9e01e83671d010f668e091e086cf0fd41b3803d07b238e422e8109004a0ac49c082b103ae042401e8025068632ec67c8eaf0b1616247278e9900a21ecc04183e31d3d0f661b3835d06be00f401283d91c9232ec8cf8eae99f311740848cf899770ac422e8109246a52221ecce2506ce0f641f9836708ba1984084803d1c8a0f8c71f8083197538961b3803d07b2172c1f18e3e87b31174084802505624e021b3c3f3007a38c4715845507ea38bc01e8e1b047a19842b581d700220d0c1f183f31c4a38ac04185cb0e7246d426491e3118e15f41a1885510f222d41ec8431080e0d9c23c83851c45525639184e2a9271524105548b8da2168aa44c2b111d1521e11794858a8e4832a41c2512419520604180a0a8ff053c0a481bea8f7073c0c554638106518aa39c57f0726012c1b654638b960f52a2bc39322b1515616b820aa86f16049dc542d8afe0e4c2d4541985ae0a5a9ebc7df024d4e0691a91e0a34b08f44824e018272)))) (q (q (ReplayFast.packedGroup 6 0x1e645d840cf819e0192afac1070f5157ceaf98395073639c2af9d0f9072e39f2af8d11921ea0e6473c55ef8bb208caaf6c4f309fa2f02af5c58d06f92e3629e8b8cabd345548b883931d4956de34c904e8dcb56dc3724a57894a295a5c6c53f0c5d15463598b8c80db1594036454b8a961542af3d15b071a4522af2c089010e06faaf1c03f01795786008801301b9577e02e8380abbb176411755db84ee4e6aaeccb0d094a2c02aebc4bf27454f9e13a92009c2b0e6470a51c389e6058c8e150a789fe429c9f355d583963a9a46bc8d70dc1559e1459566aba71a6433d55d18d321d42ae7c8751085572e1b295cb0a5157362c285c0ab974ebc99455c9803a0e02ad9c2ff2b65571e27d94fa920f071448388f32b7956262a4854f0c5d1f9eac487e6830714040c145518aa218baae2c1df03c60b9aae1c7790ee21d3aae0c5850b7d538631494e0ab7f0a2c19055bd8f1a1a0c36f4f859f0a11347ba55b1ab622cb459884a3165556ee2888404ab73125c2498141070156de1a58347092556d60f1834b0cf2155a143c28705d1056e09b830302b556ce143931a8e3b0aa47dd44cf8e3a059426755b1ab6212a42508b38ab632cd42578b3e94f33fec1c68fee8eb7168453c46e5a32a1262370c6e50eb61b82ad7c16d088d56b628484e8ab571a2408f8474ab531a1c3428af89f1712647c5849296cb497c27547e597ae2f1c3438b648817032c098840a83071cf43f28182ab4f1a2454f55a58d0a1a0c54a440b86ca1ae420553058a1a4c12ad1c7970a51568600f801b01b9560e14191d68287050c17652ab9e4e3c7c1c98e1c88ff04c423f474189fe1d049db5215a556149a853d2150a493c9e8538f272b42407a70ece1d2b05568615482b11f7d20064008e2e89031e4427d852488171204205559f89fe53ea7c5c13d088d3de67b78f7907163e2a3d6c7bf0f59567627484e302e2497a8abc79b0a513df63cd85209e4f429c7934f1f9efa3c7a749d1571d25566e1cc83931fcd51961cc8e50a7f74fec0354deb8056519239ac7351171150e2a285431bd50dc62c18370ab3305dc0b784468fdb1fb40f5559782860baaacac57f0b4930e661c87eea2b345141c59158ab273c54781838b1e11564601580311c31457e757914d071a457aa99c0392a6538be2c18e2eab1f4f44223558d87c60fcc274558bab1644c41c89144ab170e341cb91589cc31c142e24e1d9c3a38c41528e60a39f473c1eb4c678ef21dc463349cb8562272aac4c81f05a5272e2388d108fc31e443f049c593960bcc4e24ab195a60bd455850c380be082a71bcfc51c6e0e647e74e6da1d239b41cc90c29e3f3ffc78f82a91f6d561e02a849aaadb1e5cab6558580c64832ac1ce1d1c953a9e3598e9e9d273a9c7498e869d373a6c758838b1d1d122e030848b070555de585957715a545f6344917cab033dcc7c88f94a9ab0044a6a485da03a3ff41c58ff09003200442e91f4aaff0734abb557d9c960e347ff557b805238eaabcc393073244c2abbc79f2aeb4d548c05573878a10a2ab8c01f017955be9e88448aadb12c4a75d4eb0a5155ae35986e2aad30ed402c8cbaaacf05ac19048d791da235a12dc25b0c5d559616c9563821a0a5aab0c02d07320124a8187bd00dd557e02c83809c7f38fc44c555d82520034051548d803208ba201c56708050f6601883d8a70300c49c04e35a96a38d21a4c5d70691370e2778dc28d17158c3454d1b806e346aa05c55f29193a7e3c68e9ea7cf071c9f353158f3a4c5298cc1c9263121c62808870832f129c0cb51f3a81647caaa0c5852a8154ee088953a9a2315b46884d9d89e63672618c0311861393e01a8e4e93af115c4eb45cf8abe173a388c32f0e2138ae0eb8e2aaab700cc1ac55598aca46e29edc4f327b549b60e5926ca5b313dc96c47d38a261f4aa8dc56d2a35555611d9554a71b00aca805307838a4c1a921c5092719454619e924291ef0cf48a841db83b623da477c1d711dd22c611f88b0aa13157ca8455578ada11b468855558102173410b5553872e119c1ab55518abe553e01c81eaa74b1b2c9d2554d8ae21be41e4929eaa9716142c38788aa9319bc15c86a8a6fb0a7c9be54838b16520a74fc4ad1d3d0b4e35982d2aa8f086c98055458a4e4ebc205554380c20dfa21ec01b027a10f2aa0c5d10ade155aa9fc58d0701425e02e81be9f2311ac2388f909efb425c15382a51ef9425e79e82b1212d429ea9f90a705623d0aa9fc2a7054a3e52826c399071a4132a9eca9b152212ac54a553b836e06d4a73d35d0531538e0ef83470b2a483a67dc4a719f50ad613b82b4a9c318942ab518d8f3e4632a58c5e90f1e18eaa44c0c50c2a102aa39c66f0d45344601c8d10a8ab022c11853998ee21de43a652c98f421c1a934c51b2731489e30a94c29bd7464c0a94ddb860a055a69cc45108d2119c69c8da29b3b058c6ce4dc3893e460c9c185229b3b071c0c24cfb8f2e4f52638c66305012fae15882a91985173e1c592c8809f173c02794b519f62fac6388dd907e632646f594e107c6370a5f5c04f07e635cca928cfb24d2112c23d84ed0a3a06bc0db8beb031a292a5f5c44b08f614745f584f317d9349e2b091f697d7147428d847b08962faa67dc3f7009d275e0848d9c809f013c64c43cfa66e2c32027c04f079d205e15c8296879f) (ReplayFast.packedGroup 6 0x3b3602b8e8e9c670d64281889d913a2132705c09109ba05e200ec0fd0039319e2b68039295d18ee8b7845b1f2918be2b4803708e24afc349401d8c9200722a5ced71e21107e17a8aaa8813163c10341738f364b5c31d40ff95061024564401d8ef21dc400e8e330e9e1a7476540cd958e2b9417a8aa6803b007407c87790ee21dfc17780cd1c66319c3a78753048a573434c869d09da176413091f101e203fcb2583f30a12563c9bc849329723a4a066c01d0ef21dc4066858524161d3c2e88261083e18ba066c01d01f21de43b88e3318ce1d3c3a982450d320ae40f085d904c2152cb1c855704b6163406683f3079503360f080f903a6052406680cf02e649840b78e0b004538ce307801c9c170edc020425b8b1e096a00ed0750ef21dc4719801c8f0b49fc570401d9d9641d43bc87711c660072036cb23231a2cba00ec4250f0a41d407c80df1c1609ac76680ff01e21714b1d84ed05de41c470483f30a1247c400e8ed7110a52e200ec733053a1dfc703801d209a4de4035958f0f7e1a643f8963f1f3a01b48f6401d8c5a0d1ca9f801d268947c6563918d15c11e1683a87790ee21e14719c69d0e9d1e1683a963b09da0bbc21280f9053a037c30985c51c1609ac76680ff01e2091c313862b0c5a0fcc287850920e238647198785093a4c4a3c2d58b2c7a58a43c295b506c11e16a9f80190f09415e5358a7b05ea299a7d7c4ed0ea53b3612a826a9d873f44774823720ad38ce7198ea31d8608dc7664fa584763ea2719d01d1f4a55847f84e099c66382276bced71f5e08ec760507194d6463453b4e33847608f47194f11a0e23c4411b9012a0eb47c4b0c877f084a5924abb907507ea574474980ff242252e2ae8c5d10ef21dc41a3858d082654fc00e860907f257442ab51f1ac321dfc21296492aee41d48f881d3242259028f8c77f084a5924abb90750bc6184c8f8561981f25864b31c3f90325592e2c684130c5d57c6af995f0ac330fd417784252c92178c309964b2be6184c9895577884a5924abb96190141237e46f92f2acc338341cc8edeabb32b4455782f51619574e0e695d2a6274c4caec8ad1038a2832aecd57f2ba7071c5005577884a174407c87790ee21dfc304826b0c5618b41fc87510d321a7415c95d303264de41a595d924a14c4e9899576aba70d1ca9f837d003a120cae98556acbf384c1c58e16acbb0e641c69160a09b012c024904d2089596e3fc81ec91bf237cb11546b810a51aa8b5c45108c645aa7c0c46908c2113c7c0561f9de63f7411b905ca6274c4cb0f8a0ca627587c9898ad0acb313bc50552a7a3264a9a8f7d1ef03c94dee559856d00724dea750c9051d41595e2b4901eacab3d247ab84591e99594e084845b25114cd655993352a35594616282d7058558562b0917ea1bf15942af901c9d4715842b3856d22993a3e2c7920c9d0b00b491d47858f0e1e1400d80612c2938c6718847108b6437a718d0c508ba42ea713ce851c42389c22c8e309d0b3a14238845b1d453a16747845d1d091a463318690ac9f1984348564d8d3a170ab25cac715c64c4c50156498b0a591e2b785c0a6f34de426256438d42590ab22c7790ee21d3c63396438d324a6a588cac715b62b849588a0295632ac458855d992b225944b584ad12b225944a592b1125152e6a5c95d8ac832b949518adaa5bb2b1cabf8ae0a3e32b945638ae315c21e640e692dca0eb1a74964502595b62b8427e8a029f632b9456d84ad15c1382e12c826a9c13382c11c8e089c4b08dc83a4e199c3238947244ecd9f6247c48124ec39d863b348f8c04923e13b5e11c8ed6a3e300ac8f881eaa6cb00dc238923a8143074cb1a406d80da00cc0138e3a80db02847d68e331f560e3403652f9847a4be28f6cebd071a3afa4e1c6791385408e01a8e209f3b159c0f54ecb83a61094b1a406d80da3b2c05090231f5608f48f64ecb9da63b2c7ce8ebc8143173411d808126ca0282b1fc56502b93e7611c91ec80db159401688fb00da214c02580490ff207ac7ce563d8d4215eab1cc7790ee21d3c6339638ac771de43b88752ac731a64a70454b883e152a971c79d25c64bd2b1bc16107dd48e62629238ac6b054c0ac8139098958ce77b823d1fc158c677c9063046e3f8ab17d3d1088558b68ab85a125a958ae2d0863cac531dfc2c695b92bd5563e3c387852b1d589e7c084591ee1574e3bc877f2ba51ac63ce83388aa31ac42a856258ada54cab11c79d0c7558861c68f06ac3f1e6c96e561d839a586e3cf852924064bb2b0cc7710efe585e34e8708ac2b05e40df540b88ca502ab09c21b05160d82b08c29b058553ae31593450d3253aa9a2c7790ee21d3c633869924a120de9db883726890ad640d82b4856f047c15b560f836206e404a9192abfb1e1c3c285d9046657f404681beac1b1a0c25684fb274120be41793f4ac17487c5a3560980a207e2b03c69905852ed63cc8bb49043203c41053d591e64f52b02cf4720ee0a947e156038702126aa75c5d10c16155a4edc7792b6e1814633929a938b1e5c35884a729d5270e08a84468fff1ffc4e289da8fff1ffc17b82f513851ffe3ff8a9eac03577c24d437180a20dc2affc7912a8943860e5956c976b1e345da50c9a19243841c590bc819b1e1c3c295ef019a57f604795eeabf700e401a8f6eabf319bc14b55f78f2e)) (q (ReplayFast.packedGroup 6 0xdc9eb572d84ee41da9afc51d26bd5cae9ae829aad0f095c90654858ada556a076c251290a22c2073c0e7033203b2371c795107e210447688d92d0e1b8a440c52508ee220445457298f26058c27c83eea80b0314a0252d3818a4b4ca4444d18a4e4e0c26853c5a5ea05849e255bf8e5256faaffc0c50c3657fab93c53d0a921aaaa46c207040a151ca4657258a1e1d52b91c7230ea5595630b92d58f364b546ea53698f364da46ea4e319c625952ad2d5a515415c864e18b46ae3f15840f356578efe3b3417550d983c20912849cfb521260a947bb50bd8abe595a7a7d0bd21b2116c7a7566f83c259bab8ed3a523da4c4ab8dc6c105d141ae2b98589074e170a781d37303153af675e906b1fe208dc781571984d6109c1345717881a55a2972c56704fe30c289ec6f925c93e167c28f8d228a116c8b34f859f0a119c228913cae2b04dc19886cb26261e2417682ff063254ea205c61b08155c4e28f80f52e230f1cb86570f875e529ab86c6570851239e2b588e72c9d54ce084845d086f198421b53578ada0e5ca994c398ac24e349ab942c906330e40f442b5856a20c29d0c4ff038e4e82b85cdd524061ac244bc6bf0925221e44b8886ae130ccc3158788ae0f16241be56ef8cda49120bac1752ddd5c1609c9703839e055264bcd711aae11b464b57018f560da2b7fc5790d45241e17a8906adf705dc99284452df55bf60bb96fb8e5e0c82b7ccde308b6367ab7bc589289548b635f84bd245915562a285550d455bd62bc91a7002e155ab79c5710d455bc66cf941f188d5bbe0b88022addb0c140ac56eb860a1c2ab74c6212b994cee99d8338a64b05dc99256e78a2a144c5f956e58e4e1cac2ab56e38ff230c2b70c5870d86155ab6fc5190a262f72b6ec25123d9000e28c851500055b6eb60817f10d2227c28248938ff2224ab6cc0332d82218c44c56d78906369ab6ac6430f1151361d9944ca347172cb6291a30bd5226eb62889b2d8d5b4e3d286bf0e0d5b4628a85130a162f2ab67c2b12a7d5b362418440800721643d5886710920f4c0018898ad83146428a96c0ad8f145428996c68863145428b866108615b2e0458022ad93006c92f56c78e72140ab62c5190a2a172c1e8544f8a32145ca2756c3912212d2b60c08307a54b3696696bcad7f05fc28256bd8a2a145c0848432ad770f4c44dc85511355ae6025836aaba3143cae856b78b960f5a037c02700dd528602494a0ad6b130421f47e7820a040c08387e6ad671a5434d94e0ad630cc43608788ab37018cb5950698b6a16bc2ab50658d7e1c227dacfb505620a9c79d4e53a0ca41a41c98e529e0b3bfc782838b1e1d29e6b58959b14f14aae0a892aaad6716541c056b19c8e38ec1c58e3cad5f1b1c24c4f1f87223c7a7dacf1d05523ed2b56c5470a7e170a5e2d35d05291f963f295a716ba1a145e2541d8ad65072ad3c6832b4d5aae33a86710f115aa636187890cea126ab53c46b08e23c9240ec81d2b795a962c5820aad4719ac3348788a7ab07243cc93d506715a860e1809f03095a7e3928324a73f1e4427d86890e2e4e7c29052d181964b42b4ec56f0b795a6e909883d066955d63ce81cd2ae95a6635e86bb0aad4ae63d292b90d761a54384568f83925a3ab4bc3050b895a5618191fcad2716ec72c5691a90246f4a31568fa7ee03aab46c5b32d193e2e391871f0eee12f4964869b1f160ddc9074dd58f364faa67dc79705ee375467d568d8b72483ab45c7a10e995a261d796188db71e549f588ab115a23b446c86db2d0f1d9c31e56858d2a4b22b41c48f00c20e0a21fc6bf093101d621f84ea80e701d40008072ad0300fcb3fc573234d59e62a3854f2cf159f605b8192acf714f42a095b91f1659e6223801b070157deafb8adaacef0df4af596738b221e22ad4d5a92ce559d6920818c8aef15dc8d35673953e2bdc3448b14ace3168454e566f83be097ab15d25504bd235e2d088d72c554d269a482ecacdb14f48d3566b80ba0dfab34c1c9231d58ae3ca962aaccf4fdc0745665826e054ab2cd0f322260e6473b4da58aea3694308564d8cda1102b25c5490b7918ee31d914eab931534ae456498c2a237ab1fc66f053558e629e85470c2158c605d80b104e558b60d9818eac33016403e55f795ee168457a55d18c1e1d52adbc7952c594d563cc81cd230212c49aa55b38b6a16bc907412b809e35e2092c56d08b60424a1140058256001409255978b120ed42e0558b8ade151c2e986ef0b7d5176a2e81e49f4f0d1c7d34bb78f361e445db4a3389fa13bc5195587960a2c3c27c8a0cab0b13f4b2c55538052554a0cbc4ef032d096e2ec825aa1bf15b486f55778bc658fa5dac7971769559e3ca95f6aac31c7cadb42878d8a0a1a994c61b265110f6361843caa7f00ac4744c318ace30c2a57c6c52b654d163949566a60b1c8c98253138d96565a8f6c5952b093eae3bc87710b0a3eac8f6874ea5af3b9c770838b1dbd4afe02c9586a42318b4310826aa3db1a84b26516fa972590283ac4132a7d3eae32096489f4f16342ab4fa5847a3e9a78aced12c613b4e2c285730b813af675e823d04763eaa75eced304723af2712d01d1c4a3c52768cfa51d7608e47684fa5847a3e92838c08f062a04440bc504da1ea319c7ee4f95a3ce411c233844d1f0d3c465d48a3109e62e9a76bc5770689) (q (ReplayFast.packedGroup 6 0x4e4b5a4921860a263a48fcf2905423f0221fc79f266e10fc139891f012e02ec49c894123064c5c0628954923f10fc4b482731282073448f80bf2cde184c86c88de923f10fc4b4894123064bb44218875266e256448f9303079a248427d84ef09fa249c491930512252566976884111b2210c43a87d50f3e073498b80eb004e03ac4a0918312aa1854a4493dd0c7a156c6628958887f12744a0918303be0784311825f0372257c21195c912a210fc258896a92bf257c252842312a124e649c8912859f0c3416682cf249d1e760e4879c92ef0314b47493989fa2482499c98d0f3e26844c189770a8a154c30881e112723c5427f981289ef24cc4cd84f7126d24ce4ca893509de24ca4cac4f309fa265227bc4f7132d601e0629806b02f07243585649839259228c1c0db0c5a59ba443c8872305588e30a9622b02b0a940c050d98bc64362c09c0972c6d604605d860721b10d2e27c834ab01f02ec122580d8cae16fabcfc78f2f3d5fbe0bb97eeb0170c1435558098c4e097ac03c7992d1d60164df89b9094e26eac01c483236954862ee9520b003073430a879cafff094413557fd8dd21bd43c455278a62549a951d1e5113137ee9518dfa97972f5451f84f917955feebc191fcaff311b422d90daacaf188cb2b45a98b0215842d44f95806e3e52a65c77f0ee21c1a8f3c6bd0b2d411e01b81091f2b532c1ab4f8fa08e479c7ca8f8eac5b06acb1657f7a31a2d4abfac03d00f952ee3c994bb066d5fce27f918ca0d30d1c394872d20d15fc627b850109fa302a4ecc1c7038a070c4ec57ef83c607843978324ab3f194412254c595e6281c565959f15f11e763ce94c4afdb5fb4738839321f15fb61c6838b1cf95fae2b48356afd303f41394e6b872642e2733cee707163b824b3ce67071639aa4a7c38d0732433223fc6b908fd0d1e4b3894f068e5872bf3c4170851585e3d096169c33382470c4825904a1fc2bf2c7790ea141b61cc906cafc71b0417557e182d6073cbefc3fb03155f7642491cca09f1c9482757db8d660bd436f57d38f461c94be957d982d65e62bebc13724c95f563bb8750afa719443a748bb8a3222ea3d6c7ad00e111fe216847e9d133a2474a838b1d5533ee0e68cfaa6d3072c9b45271839649c2901c79124055f4614182baab97186cae5513985ea4d5245dc61b1175257605d8192868f12741a3895c92c3114489c495d92c2257424f8966af9f112c7b657cd839e062cbe5c1b102ad5f2625d97c7911e0d4abe2c45108ce43ca3acc8af10721d621a5c7150f261cf21a3c347069638029e1d3c327e95f0e04f83eeaf8306dc3c457bf847a3f72bdec0f527755eee3288272aa9f15b4aa742e78d820b9abdcd0ff07164462bdbcff70716404221cc5170a2a10e217cc32b064e0be2bdac6cf26f94d360eb803101064d329f1c1d70ace172c9f181eca9a315b4a6857b3a26e115c7b757b18c62101c21457af878e1702bd6c02b0ace09fc0f450a78f22429abd5c56511f55ea62b681e8af4f47941ab57a58eee1db438556098b0658227c7cf8f08b645a2bd1c7770e9d23d630a95b68eb323d43ac97589f2b12747ca573f839603a29dfc1cb277e149a9c1c4ff038e1e4424f92d92706149279ccf392e7d5e76bce818aaf430b7c105579f8bd21cfabcec16b05350a8e80d8fbd05463f32903d3b70fc2481a0c1c11f0d12060abcdd113223e114c87c55b7896256da990c139097e12523aec365264212943ae53eda1c60e647345203a7da480cb34512d872644b2998d37f266209323abc0db0ead5e660e7818e8ceb19d4220579786064e22bcac1cf27914dc60e793709f633ec4bc9d793161a12bc5795793896212ac57b5791827213046ed578f8e46111abc6d75b243e4ad2ac3cf671fc60ac48945585ab0a561abc5c78909b65d22bc4c4b116e15e1e8e08cd8af0b14b41ea57838b221b2ca25578194061f8455c52bd89fe071c95e577f8b221afca25509390de2a0c9948ac89f6b3ed484945d38ba2174c3c4577dab3e268a3dcc56d0f715dee2ba97798cda1aaabbbcf8f1e460a9c7a05775855a4472bb9c60d0bfa155abb8c7a10e1d5dbe34f857a8d4b14fc352576d828604548e2576b919617babb4cfeb200e116c7915763827a5d8a86fc66d088d3fc63bf87710e1d3a8e75190df1fe2156c7f757678d2a1a6c2ab47b980721ee41ab538fa71e5d9c7ac84651ed15d9e233846921f92c06256849f16015d967bb84611ee15b2e0f08059068e00ecb6544d182c61c5426857638d7e125aa39d47305755d8601b8898aebf157c2c08e3e936326cc17a89b0aebb2b4417a8aae90d751ac43581daaa4715b4a91575b82721afc2608496a75f086c12f52df818a129496f93af1ba95d660e384f30a4d0e861d09156ab47072cad15757826e430a963d2c70009050e3658142a127424c7f9575589a6270aba9c2230e5a0c929f2c27727524f949cd442f80960d0c3d587a9085e50a2ba8c55b23ed5d3e37484c4ae9b1034acd574b8b6a5a62ba4d6ab088d5b0eb61885aae8f195c2e257458b16467aba1c5790d555d0633684d3088d3ce615382b11e715cfe7b482a5211956a614e95a8ae7b448c23890f6ad2b1b04b4a573b89fa4632b9cd2ef01cd5cde14192b4ac17582c8eb57358a7e153c355419181760642b99c0df04e15cc6235955aae5f) (ReplayFast.packedGroup 6 0xb2e39c85ee84fb15142a6919e84d7078c0ef830105cd09a63bb832484cf06d4be0424b838e429a124c4f30eb108560e6970a84271294205421180725ea20f8c7232b5907562b49730833315b485e41718ac2393a03ac17100e9064635d9684830b1e7c5db40d3868e091c13280d28303071c90a4165894a572a0b1c7910e8104b63368e34819311a48b540c7838a171a010c4f125fd005e2b285ea800f0784132831d000e08440b186570ca2418478a809701f2108c20d83f72b92416482d838b123a264c9988990800f058c18e80070322099419681e303be143cc0886030192031c9b3851502ca060448b80c30396005c04b802112e2186c9bf936f0f9e04b490b882d05da242490082cd12dd008620d8162802f064400381630f46180c90480210aa6005c20d83e0802f058c0c886030846005a0c0c42702c70994123833b04d5005e00381910a1e151400b91a7080903260c887a3000e6044301920912e5031e003981112e9001e063894503c607840c88361128e09a411a826703221ccc13281e303aa077c10a8185204e3e6c13e82770192185c30c89690c0a41042b385f123c6233c003965a8193078c0ef8185204e09dc133830d0616099410a896502c6144c19680c90302093c4088199034a1e5c165902b124225e20ccc811101e0694168876a830309a40c8860f03be099413380cb1f3609a411a81910e66078412290410ace17c446388cf10aa1fe4a358ab3206e0fb481940c983c6077c0c2902704fa099c186830b04ca084c10a89650a2609a4196879f25da0664421883b018603243f188b90d6e07c482081df1f36159c134896502c608d413381910e6607548f18181121d07c6307819083334bb490c824e830b099c132821504d225940b18513046a0644399832d03c6075412581f1030a3ecc4a5879f25da20ec0cc8161061e183c48788b921161ad42b391e283334bb441d882d04ca07c40c883110e32183c0f18fb3046a064439981d52116159c48891e2830b0994124824b0a260cb418582cf0f3e252a0b1c1cd038e24b2063c0c704d2262c49b81e303be050c4cc8517038a07840c8836113020584132860f048a025c05989250186058c4219669066a1e6417782e7133d058e0c88265065a078c0ef87e3034a06140968312818f09a40f181e103220d84063815f0332183c122809701664bb442187d502c624ac489816526fe24d4921892e82c7057c0f181e103220d840b08163123225fc9bf924312f906664bd81611259031e134826507de030c06388331235031e13283ef018609a406388331225031e132826707de4bb442187e30492031c06480c3033209a40c0c1df1f36078c813823503221ccc0ea81e10c1e09148208097016617342b38181121a17c4083803511961ec21f7c26903c607840c88361084224ac4bd879f0c1e091404b895107de1e8c27b4421884209a227bc19109da1d4c39184f688430644210894b0f3e574c494851303220994196824703c6077c0f0827125da18144218245034a025c096963706270bb4276936684d324f4133826504220c72133c2690626262c19d819104ca078413386051236091404b933108362612189c269063a0c4c4b281cd25da210c3f1887306770cec0c8487383c23ea40f1905303221ccc3188605048a418c04b85670bde233c3fc892903ce0584c0a483383221086133833b8c1e256218ec1e303c206441b08946862708d4134c265048e09ac4a5896525da20ec90b824d124d06461348421063a25b40c88265106621cc1088313067521ce49584ff130120ce49684ff13150c4e4b68269063a0c4c0c8433b84d20c744b68191046a15142a981e10c22418c2f4893313390c4e13289551076485c416824d083625f49f4892e84d31084276896d0322099441982110e2e09a4439815f062620b44b2894b10760cea134c265032208d412382688843064411a8265048e078421088f91da202c413448f983220c7447c897b084225b411a85450aa62504a7691209283142c4c0897f039a48d247cc421032209940f0821120be23e41fc906291f309940c88235048e09a40f0819101623b42210c929063a25b40c8826511f225ec1088161084123e60c8826512da4c1c41d882d27d220ce18e894688434fa441a8833105a1f8c40788f92d425e7c48d898d084209344c2431d83c6078418e816b2fde25b44b1895f09fe25024b1c1e303c20c740b58963012e252c4b6879302be0fbc49449638322078411a85450aa653b478a495f926a13c449b494189f2266a39fc2f12e5906464a082650e7e252c4b6893d128e099c4a8871712d2178c98a896d129625940c881cd267d2566132824712a209aa39fc94104ca091c13482713022252c4b6894712521cfc27f896483a304dc176419184ca091c494896503220744c08827092ab4bb44b2495184ca091c0f08939848a02cc138473fa60e20f4471879302c2078439f893907dd25064b6893d03c6078418e816b063e1c4cbf7894b12c624a40e284f92e5224e499f419189da13c44b1816d032124e62f1950e924f106c4aa491582da5e6246fc65704d910fe12391d284cb25944a0843f01a259bc30981e101f203f4130826512d224f44a5879b039a586c97688df1082382446c863d084a0e6c4a8443f922a072c21f961b129510fe21f894a9247))))) (q (q (q (ReplayFast.packedGroup 6 0xd0c3d487ef02e233423bdd52d1852265c66894e5185249dca96899719a22edc7c586fd0ef5265e6148c1f2a5a49dc2d489970d9e1c1437e8d79193233dc1cc8afb08e23a124cbcc29183e54b464289971af1323e3a594f6990b32141a68cc2985354b493b8c29191e331479a8d78998b265c01585a90d9e1c146bc9529073251a2647cc99176e30a464787511ae6466c3a88d73198a0fcc6d04cc5805616a48f0823d0fee1f743e58cc502f6028c0068120998b1d446b983f30ea235cc28d94d70b5247843f988cb0ace331497d8d130b9653746c64f8b8ea20ffc6b94cc38b5233442af83992ca63384a5a94d319ee0aa46614f35873216a46334cbf8fe21ebc65f4e0984a209126b6c5410b7d359e28e851b2a2d356669c8cbd1a72119464e4cf3805651a266bc5a90a3a2d741829640999700ac9fe42a98ad20aa2647c75107f235ca5dbc75107f635ca1a9c10706a52d6e1e185c48ef706bc0db818b0ea235cc3bd87730a3654e25a4c5490d51262e1c38395176d261611e96248b53332c79a812b1af22d242b08c8f130a05444c5851d1ace32646b6803508a2348c6ac839506ae212c3d78dfb0b512d266478ccb130a3824661866f053a3cd464c898b02561d446b98ca51a4633840a88ce508a2147428f970f19c2335c6798cd107122d242b280372f4d26166148f352826332c0958d79130a3264665898b191e382414e8d671ada1bf49508b5b070e15e46448f8b1ab126166bc8ccb130a262c6478e091986338464c8ce500521bf49509549070e15e40388cd11f171f0c22d885311ed3cd66658571191e1bec704829d16b5332e6658d829e0f0e5c3dc4ccb99960ac464c4c89805632224c5c42b296a262a68dc55f1a353c0e00f82309c6b0e2cb124e0984ea4a1464c4d238ea20fcc6b94d1f8df615c49c2854930192c065808b0c96b71aa43378d1e96af2d5c5ac84f116b50aa61548f3499f30b24b044a2590aa21e467c496992d213fc2788a24998b08e48d84c8f9996488464c4c8d8ada0aac6474c2f8b161702600d52929152fae3269258976f545428e851f1b2a36241cd94a7185d2ebea7a8bcc96fb00dc9634353806e04a49188352969311ec8fa498d806250724c5c51b0a3a262ca56898d194d10deb5b800d086d1a462b582a70d212c0e6c694dd1a252bee330866319c2534c6614a518ff2553a525c5a1142127ce6c194171a3d279e2af803706b1276eb9791cc933f195c28f83c729e1264632b92928ea31d444c8851b133d268652584a714a1267e5038af309e62bc23a8c77b133e1dcc27687530ea252d44ed89a10ea252d44ed846d194d276e1fa84531ab11d463b9877b09da267c3a8874c933f26444ed899f29bd276e28d97f113b613bc27a8a6093b7146cbf88a5d09f629623a8c75113b611bc64c49db997a11b41fa8da293430fd46c84751932213b43bd8773133e1d44a6f499f9322146c4cf933d149d267e28d95108f5b011c3d6499d8a3a5904258899b89522fb24ccc6f9132f0f0c95049959bf630024c9c8ad232e5cfa4c8c4ed035e06dc0c7498f93ce13ec4f9498d9bce0ac4670498b931632f464282a71919262e5f58d35054a33da4c2c049009654924c1c969170126065878685161925fe33086631b22534c691497d895a4a524bdc3030d825a54387858b261605624bcc4470cda1c7c3a8497585d60bb417f829892e725bc385464f8c9e5b524b8c5f90c1218624b7c69f0d2e0b3a4b6c03706a51ed62b4846b0e721ed44814925a6020a6a09ec925027a12524b5d1f9264925a651384f916f923363c9931890ef027c9a34813a8ce4e323ebcf89230a3dc231ec79b0c79185e061892681d3072c061879b0c2e21dc437935b10261f5c45388d3245e093c07580e91baa501c31e8049004e17342ad839b0be251bc4664965a4265a824b1c3891e0d257e173815492b315c4355495596be2d8c24f8b5c92a315bc308406180c2425a4a5c5b90b660b3a39dc78f0d0a0bdc39d93392981251e0bb872f27f21114190479d85ee1e724a2c4c32d25250604f9316925b13f427d8a09125a2c0a49ec0930bbe08ba496c50d15f62b3457e892d266d24de2879798926b143c4ae4933839e49e40c542b5856a4ea2497cfe505523eca06cc0d9004524b62778aee92570bfc9c4450d82da1434bcc49298a361424475928b0f1102b60e5960c814b073c0d8818b014a02b4173492783964a3a492c493274a1b0c14b41278002002c0934921a4aa098ca3a491d836e5c5248dd1c120012466391874e922f2e8c5a48b8508162eba489d60b2b364c4a488c77f0ee21c22487c1d728b9243624f961c8b5b162cbd745ab8b5a14ac2d54887805201c22c6c58d2ce511fe443847e868f0d1cbb34909868e5dca47cc34729d522e61a3974a91170d1cb7a4873868e5b92419c3472dc105d61a3817490230d1c781476b868e4dca3acc3472d191d061a38f8a8d6f0d1cad946b5868e4ae230cc3472d3117ae1a3932a8b8f0d1cb594557868e4a9a2a9c3472c8515361a396448a8b0d1cb0744f7868e276a210c34729c10fbe1a3954087db0d1c9ef433b868e4942192c34725350c761a3920486270d1c912430f868e486a0cac34703290c361a3920e86170d1c8db413f868e04fa173c34723250b461a3919480470d1c01142cf868e155a166c5a11115) (ReplayFast.packedGroup 6 0xc6c11948b7865e41a428d453b821205fc0178a250fb204a2254c0830f8d10de2b185cb0682132433088b70a76219c43e843687bf12c42548b76812b05d41ef80949a175ddc15882a5214133de75c8fcd02fe3c62672c2a5055641ea670cebf1ffa08ec7d64cd789fe13c451e4cd182de008a662ce79071a43fa661ca9b152a57545464cbd83564cba4bdc331026e06fa2dcc3030d82130c3d097710e1616cc2dc83470626189c4bd4cada602270a068c1d301a206fa497cf39125e3c6a653c2ff24c932761d298028c97192c2b795969933123426a84d70a36013c83a4c9381a6097a49ec2511279323e1d59802990b017c02d81be98ff045433c941898df0e64a9147bf9ece441473f8c650f7e1fc40b88fe298cb012c1c9888698b315748ce4c4da6261112614c6bf09821c2a60fcc1f18523e1c2358f6c9853114c22a8f76983f589c7c94c01811e06fa5f8c71727412f963518bc50cd219ac3bd4bc5ac961a8a5dbc56703cd01864f58a8d281a2a7a027c04f00c11636027858c8c9f013c3274b79809e5ff25b4c04f1789174e02785d296c3013cbc54b5f809e5d22581c04f2f291bb602786ec9603013ca3f4afb809e5caa4f9c04f2e112796027962e9393013cb54499f809e539a4cec04f2bc9266602796aa9317013cb51490b809e59da475c04f25b52386027958a8f13013cb584781809e552a3bdc04f24651c4602787108ee7013c9ae4751809e4f22377c04f27a11b5e027925c84bb013c12e465f809e242a317c04f24cd17e602791f28b53013c3774313809e0c4a28fc04f11d5147602791fe8617013c185451b809e1e220dfc04f037d140e5808af6818f0714b4d80c688f7073c8c481568687013cb55956e855350ec1f192f68503186438541bd809e01841c041af809e077c3a187470bf2499c167412b806200bc78c41278b12513203dc89f0a05013e093804f0a3e14743bd807b070e529c09585a90ee61e0464c8d79006e0e2c95081510e1252d46d4845b02124f5c68d412780f60e1c3bd851f0cae53c2027c04f00f60e1c095834d0a3e14743bd94a71b5a54544cf8d7880f7013c095877b0b5201ec0d783c71af2157c0938dd92ca63262093c04f035e049c65641af80f60f143bd407b80f606bc28e84c50dad06be02781bd035e32b20dec1510ef506be0958037009e1dec0a881af037a37c423897eb10a6213c3ef88d10502049c6ec4281825611c401b85a90ea235cc28d91c92a0e593a0dec1af025616a4a5a96531bb106be095856d19c9049e09594b529a637c41548d2a80f7013c2d4875100f60bbc1828b6329f62d4a03dc6cf025616a43a88d73024e06bc03d96530aca15a41fc8e0480f704ac2d48cbd08b219845db807a835f1dec3c08773024e1c24367851f0a3a06f428d81af29a6110c22082e90202007c32d854f259e0f8464c851f0a3a1deca53812b067a16a401b93651b76354c69a8d0b1ba62edc0ee82c900a231fc140808326e906be09585a90ea235cc28d8de7194e15a4317803708e21ccca8292c6824f1b3c027812b024e35e4a94855f193200dc9c94127a96a16a428e851b0df237640d78b5f16c210b45ae407b989a00cc91d404f80f61dec3c0849d0ee61d440958d5d0712013c23d8343296a049c32f870b05de1b3c1e385a9035e5fdc470465f82560d34a5a8d590ef60f1c2d4851d0a364f3c6a1864b0892040494485650ad23812093c12b069a0d0ca5a8d59024e1dec1e385a9189a32f46b380330cc648ec25386d516c6324c25dc6572d2d0d0e653877b078e04ac1a68d3906850d9632b93ce868712742d4851d2c8206bc5ae4127ae261dea03dcbb7193204ac6ae8389009e11ec1a1807b1af2173c42788d1024e0d94a698d83025635742e7884f11a2157c2d486d113e50d960958d791aba173c427889110a61fe401b8389009e11ec03d855f0b52379c67086d126ca18bc32f91e109764af4963407ba96a01ec670412798de52d4a698c7f2886316203dc12b0b52548a027c04f093a16a428e851f16d206bc28e851f17c62f942568bd8809f01ec09583890a3a590409583890ef616a41e38d792a52157c1a183511092214c42787ab0fbe22448fa836f0972013c09386d119790d0e095834d1a72326203dc12b071212743bd85a90a3a06bc5af8b7700f627241b2842316f106be0de81af1bb504ae6918cd1068636545db8c650ef60f140958da30b521d446b9851f0ad6262c21483e507f218c46c68da123c208f48f491de931703f43bd47c7a3c200c43e3497f8a9215042e048e18b521dcc3c08bd32dd62d8a1b2c77b00ce1d441b243438256356424e8da312fe1dec03385a90ea21dcc28e87810a3e0d0c6bc87070aba1b444c5868f17f22f7cb2088e100f61ebc4f28c0106cb03144934343825635643bd85a90a3a147cab48d89078e0d0c57d899906ca0c145b643658a3e12941b28bdc933314744ce899895f704ac6ac849d1b461dcc28e87811a7a1c2c36a899997f2265e2528bf0868712743b9851d0f02335c3859640836f160c45a412b9a4604ac5db8c648257348c64e8d230ea235cc04b81af036e146c0958c8f1b4104ae691812b1b2a34e4a5a8d91021216a49c08cd08257348c1a18c99005e04aa1a1c08301022c0a095d4b51a463644084877b299e36244cc812b00a2054469e8d7903b2)) (q (ReplayFast.packedGroup 6 0x25bc48854698d961312a33c1ef040e18be116862e968312b459ac4a7166928665938a191672031c5a0545d96562ce42588b36a83b550ca0e5443964655fc597541da3da4fc41be53e386824f8aa0ccae715c213fc5014f1182ea1392728c2371ca128ce5198f10a82f3d8488b9085221e3bcc8848fdd054a14ee22b853aa7c34f845035343846a4d0c62e5413888a3e3aa06c31902220a6aa03cedd1f8608dc82a4b658e5e2d92687c331027e008c0df811105d931766638c5d046e343a9c8d79d05854b063c892c08b47157c9c885a2a7fb523c47453fb8e1205449645219850648629f4c4fd09f6284a9efc98b0d4527264e496af059d457e71f915f27af00e475c4eb3806e3aca9e8c6c70b2d0dde363837695532aa417a8ac8a7930cbc0df53a1800e0d1c3a753898982130caf553819fc208e4830537580564fea9b9c6831595335e50889ff05ea28025e5cbcb19ae57b45224a5d89de29729b7d0551f8608e485a536580725d7a9aece39047239429adc23d1fad4d1e29e85490d454d1623282ad2a454cfe025804920694cf62ee851aa6732e64b0e8bc2a6632b1cb0e8ae0a65f2a4456382f1154d3e963d287070f063e92921c32f062a490a995c23d20212a3654b8a8d14fe2a6c1098a929c4b3b44712531995ba2b6c24f8ae0a62f2c3cb0e8ad6921740dc832890a9f4b1e9438396d31f494c5687d8e7f0732449226fc13706621b2c5a389c90a36044c26f4fa58eee242a767c1432b364e9226fc1b10936137c2234ab5956a2b5c17a8b149d873b0c767823b1f493b3e75c82391d9d0af618b82bca60b29e472a823d1df94c0e3d1874ea5ff262c3b982c2a5b72a7cbc48b5c9f6b1c747da83971c394b1e8db931aa57b06e40d58cbd0792055a661ccc315414ae62f98154a54f06ac0dc815693b711c44ed52a18bc20b3a94dc1ad0376054a94ac08f04614a3e396872912954a162b79250a4171e049054c1195821c5c587478d8f2e1e3460852778ad215b4abb902094c7262c3544a5b94c613fc2788a5aa4cf1dfc3b8870aa4bb1624b575091865e146c28ec51d2121493e3bb924ea4b318643835159a2b245da928c5d30c21493e2f091b6a48706fc0868d52a477165c16752358aea1a9430852339332497a027c04f0705140e6fd8502920f1acc4835231ab3a1102917d1b70a354896180896f0e11488602d820aa43712fcb824efd9dfa597c1cc9620a103152492f4f559fa242047aa521985fe4c6a90ac62f04153bf677e8f010726384216fc2df0a3504f68fc813ca0e711b42389072a03711b4238901aa41f11b460f5205983e11c494650918e520b3a5d9d35f0d8e0b3a5c2cb8517653dd674f97b69a1742441528f748e3b5ddc685871d20293f9e2a7823092c7258c77e838f1e01258e1ca89629d3f3a7c7f3838f1fdd3a7e1ca83891ff50dde1bb85968ec3072c05687611d3d1ef63de8070931f263c27784f113d947fe4cc91f38dde497a8e9d1d308da11bc86251d3a17e11c487351cf88d63d428a5c46708d2118c8a54e238b1a0e02710ce211ee638b41c68f7a9c4338841cc838b1c45388671083931ed546de36486c5059d46c6439817509d1467e118854f0535176e2ed851aa1030a94840519d92de0b028cdc6eb0dee146a7e2cfc51f9e0e2c7e35195a0223fac1c58ff6a327390c80883991fd53c9e7da8e1d07323c9a791cfeb1e4611b480751838de21c0c28d4f399dee3ce4775516b8c4e0cec9a28230918b23148b591270daa44628b5c6d30db244728afc0331c7d41b683690f9071e43ba836c389072a440a82dcd55184a0e646bb4e99a30a445c2368f609caf418482c838b20b539568af95791d1a0e2c74c4e539ca6395c8368e549caf0e2c1c68e56a1ff120c1bf50d98cda5b323dfc7bf216942f61c590cea14f2f0caf68a38a1431e944b790978c321c227c9c09f145d3bfebf68f9321dd38567878e151dfd422eb308ee6918b42dc85986d1215d169e46285a6a0f7165c186505fa0be1ddcb0b506f811202f2834c5932f4137666ec8ef69e333c64308506383de08b43b982e30ba60b3a3dfc7bf224901ce3e18072a0bf1a74829c7a10e9d40de3bb876d0e1106260c48187037d3f0623395531f2a214c00587c3110d3eb62c090349f27440c1cc8e729f1711c415895229f0f073c8d54f77a16e3db61588f469e730e647074f358afe38fa148c291059d3c6630c83129e131d1c4c54e3f8abe38fa76acfe1073238e275fc14b028a2672742c14b028a06fa702c2b11df537c60a3814d037d379e1578fe49bb31b4c77d4dd39cb21c342ba86189b771dac0df40f795062b240b28acc81df03dc07781be9b5b15e4bbc4d8d836606e408b413ba9b20a5409d8d8c96ff1e84186874c96d72dac5138b7f0c2a4b8a6d4c2e723b52e161798b849b4736443fb4da1844617826cac87309c5364601787dd0f9655726c6d7e305d6161c2de4d89a1b605fc7714d838ad600d4a5444b3912212ca3e3c23d0f8d35e635f95b89ae708f42e592e49acf172c8e74d5d862a09126acc2b12239354e3b982969a7b47f4b4a85870b8513862708d3499c3338469e8f09046e41ba69ec239047a3b5269cc6472b9934d62ed83e09a57137c1334d23863608c268dca9715262a345488a9b0eba26ba3d9c08302fe00bc05187b30009344e43984e896ef) (q (ReplayFast.packedGroup 6 0xe648a256b1884e535420d8380a0bb3f7488d823920b9515e8bb94571d515aae06d825ead53280c4da8ae115ce4f0456c56a793c2027c51f56a384a25c62a46c25129191b3628d858d0d995a862af856521d15a6e23284671ead5a662ec85dd0a3d4fbe086829a8d270c540bc468d84e65c64078825e8967213c36884b28a5f1a4c297868ca59713c49f78927114e067444a92caad27022c12a95dcad0b1bcc3739684a18719ac3a28958892746d48e28807092612542c990c2ad1b1afc72c56858626262c4ac567786665c62b3ac6c11cb10506b8e820523da081c0a096aeace7027c6ce56718b121702b37ca9b2cc35874547565f8f4a09cab2dd7751fb93dde7bb8fc2ac87043414c56218cae09ca668cedd1f8608f485a431f852e47e4bb14225863e0c841128cd0981f1ac419c9567181d2976bf884fb14b94caeb218bc2a287041c0849098a26f0a94841508faed24cacafd933507f20f948959143228a44dc89a908f0afe199c9f1435386a64cd440451858d8258824b0c7fb03e91f5e8c287d708c65f3a3ebd18512c21f5a99dc6f713164cea7b7cf6f1efe114c7c44e999d3243d2b27c7d5245154e64bb89eca65754e4bb493352f653c3e787932b22ed592eb199124ac430cecb105645978646345cc5643a9f62e62b20cbcb2a712f3e27784fb179d0a2e1458178ac6f446cbdf8ef2ac5f3fb499a90f71eb243ce22b90f2a4770cec12f821f236e48ea9ccc60f0c0609ca83dd39920f5589e592918d166d45fe2b5917eac43572c189533b8e62466a5a8cb5516a22dd45b88a210e2e13fc99d52598bf649624c6c66313190c76086831ca1e33c6c2338fd4903343f47ac9059103243c21a9cebb1f663c6c7ea83531fbd20268788f5921ee416477581db02fe3644404561b9d6e07b2a82c1b12a09583e4908244ac1b1e0c3ba8706a9032b2cabf8af2a49f1dfc9275205853256244cf410d821a52028cac61f0b2d44fe3c187750e1d307e9028c1f08de44fa74fce9f2329582e3c187750e1157962d09142a19342e4864507f9ea63f3c152907e8c2315d42e987430c210d4e0bf8352ab9707fc8f353598ac24d640f455c9951e55fc54d55c596c655fc5a955bf8e8a1c8c69acd35080934ae69594ceab6b57e433793c9822204349e48294ab672a7cb388a9083f716040fd558188be119c7924b6796ce25dc4e351498f421c227c8d5811f224522ad6c3470a21176eac4898a8baf175c2ed55ab96e253ec5aa558baa223f82abcc7451ad948d63c49214a19b17742ec919a93931d2c91a463f8c7e272285cd0b921820e2486650b9871e0e5485c4eb780723adaa92c5dd1a4545eea928ad29f2356047c8846d22f5425e3d09096a45f0cc491752598c164962abbd25f1f1d52ae18a94ab053555be2ee8b78aabb1b24985554b8a8e14fc2e04eb380663aca75bc031006a3adaaa0c16b255d35b63bb876d0e0d2afe55f94748cf71dfc3bc867b08412afeb7e94da957715246b64a81957e2aec0b28a80a28f43d499a8fdc9e57451c99a96a720363caa92cc7a124b154e68a09335201d292e5258a0eaa5b42ac859838b215154a63bb87790b2d54962d08ad4a293453c2379148aa2f46443174287850e2422a8ad11d1ec211bc88b5511a1120a947b255058352062a7bac34d1ee93f061cb8fc0916f1e9445b45b9866216e20d7c609035d53de28095aa92eb04dc4ba504788b6411aa78c71f2f1d2046003881092db1e64bed49258cde249247cc46d12d9029600380a4859b1e541664741800e23e2394c7590e810a2e394828a8f1b1e543c65223838e488a40bc66f102d034619980d0994f04dc653497d8f2e25f2954c0392551503633b940c9daf0ed4b7b472787763b5a03ac72700e94d362ff85f51177001c167462f83de18ba29cc34126990cb619688ba885f14e421747e786561f9a972c23d25c953b60e7967491c3174447043edab8a0fb22a6c0070a99452e8eb81ff2b691dae3b593ba852303740df416f82de0a428a3d14722965d928a3d141228e11bc7b74f4d9e9a3d2422890baa9d750ec11195b4a543001c9504f4d889a119c7a6520f93662a94566875d159104fe17495c5027d44fe22b920f227d539eaf89362a9cb19e4acc921e8bd757142f554e19332125a20fcaf7083e2b2a148c00705220c8aa40c111037d4d8ea0c91f085170a2c18f4973a9024d8c8ef48b98b5e1e9445c897284272bbc5748aab04262a224cdc99b17f1537e3d28708a9bb04e49d1878313912b1655b8aa305ea2b1299dc1c50f264cea842cf611fba0a94842429184460a441904c39987239ea93ed4752b7e49f2950c3252541535e35b9302a55f023c119528d959a2b245528213150548169469205255e307aa69d641132f12ac25889969873447c7ef8c392201533e3778b5ea96b0c9428d54ad8716438a5d9cbb30a3552a63d18752a4b3186492c87430a35522e14e830696732ce40ab547f990a4832a37c66d058516de2db82cea8bb0d8c9944b4393164e12598d45d16622cbc2578b42966312ac2568b30a0bf1c949814b41aafe2d0a59fd46f20bd2cf690b92d096731be41624b3588e211748794b2d8f320cda251cb2d166a2d0c2518b3c966b2d0424f8b3e965b2ce459a8b36965739f41c78e72921b2c8c5978b2d121a2caaa37c6b50d7a585a30ec61d0c3e) (ReplayFast.packedGroup 6 0x2eb4a9c8be0863b090c408833300ce35b44978bed103249ac12b854906392066003860d0bfa1864383878b2996091c1208243046a097c05f8e3f170a348c40c4e3f94625a3c4d34d23ac4a2e12656ccad28752fb6a09892e970b3f7c78d817f1d752cfe4e1946f088d2a165c58bed172e4f945f94917a1ea58947ee46b99fbe0aac7b1463ba3b217b2196c63b22763e0c22c8f728497092c1968a85084e106c0ac84c309821274b4a932f1c7e5baa196cd231d36109c003977d0cae092c59f969502b2098c24e84c109862e1420d93171c7e2bf45608aaf1376304448b8aeb151628340b086b9026207243c9832c9d37001c12586572d2a348c0ac84c3093a2cfc5c284c10c3a0b143d2841b093a0cbc21386e916f247ec33a8e3f2cb22bf4582842d15e538feb0e920e9c6f3a6cb2e91330726453a70ad46520c1348e32b824b000e18743d281592d2a59dcab882c516f2256c15d4abd811e348a4adc5dd062e3c0c57d4957884e18c4503895b136e255c5798af926962af25c2c0072efa1e124f5c87309d52336003977c8c0b56a4ad28a9e89ef00b4024947c849713dc499824a89ef092c00397888497195c466824b24465a9c27b841b1c6e18140ac849d0f46098c1c384270ea64d9c3aa87232b7e47f400f841f12f24de41b18cd7170a13f4aec44f7a44605641c38e1504965a9c3028657244608d439988cd0c6238dc4f584f71caa3bf42f788cf0ff2478453c44f78cae092cb5388cd244638dc03094e109ed2e16aec89b12c3a574c5418ac915aa030c30d87972a8913de12596a7000e195c46692230c0a05641c38e3700c213dc71f8b849c6f422c3028e6d0c621ccc11a85ef119e1fe46188e36ad4f194412587a3119a106cb5384050ea61c8ca6d9570ad4f195c1258159119a2a149118387098a4c4c0309057260a59dc2a68159170a53863a282c4a447488c21194e0abff13140ac54e182b23854066522382b2127421192dc9c1b1404506424b8cae092c7068a850836098c0ac849d084e0e1c98b8eff2fda5ad4aec89b119ae574cb0e84ff150657fc5645139a60e2b22706c159093a108c3c2424b8846106c89c8e0d0cae5d3c1255139884e488a43bc1cb10ed3e4e7c993372d4d092e1c3842702b2335c4d89139156a127404f824aa447424cb544e0d82b212744668657084e18c47068f570846106c99889672d6a44e404f8a012afe2832849d70914d938368458e0c919b194446697650cae056424e83fb150a1e8c1318097084e001c3a993670ef247f466b8061136258f4186841f0b2e0d8c20d95d929c24ac484987ce919b025c32b9765150a098c211841b084e23340ac849d2e9e2ad466b89b12bb253848cc9222950b195c3189748919b2b1c57389b5119a2a12bb2ccbd2f3a056424e86572eca108c998929b1dfe109c20d84230f465354b588e230a8e1c94a2a579dae32192412f5765884e056424e84230836480c04b86570c625d9498b974904965d3eb5a8efe8497335c4d895d913b221dc0ce824aa4072b1c5738ae1240626d2ab8d7190c9255c25c2c7a32606146c244974e969f2e1454f8b5905ea2d3aa10c01b28415df6bbe8932af2b29ac53d82f714c92e3e186874e970b2e1417882f7171d5e3e1738064af1746dc8fe531da63a2b323c2cac728321e12bc4ce1724c95df605a80a705ce4992600c08d180155c665e825ea3d317bc8f48bb69ccb0054ab84e17816e02a41734e15a626131221ec43d037a0e0400c81789c2338547328e17072a3842732c39707363c024b3ce65129e259a00bc46b0e72005a5b0c48516c15de672a8e53047229e2bbbd7df031d38fe6aa822d1aee416c71f4f939f26274a7d6c57f1f592ca6594957f16895dd618b96ee8d771af435d5749a16642a473183992e915dce9ae8e7ea943173413f4017802e240aa1ac9bb29f626ca8e9c9b3239f55fc4dd4f57936626ecbbe89c09e93474c7a491cf1ead39aea1a933d28a938367068ee69ccb43047358e64a3b3476444c4e3fa9423092706ce0d1dbe00b476385811dce38fc76f5767961e55fc56b576594ee26b453789fb278229f2bafd059047643ea848c59721215d2e3bb8596ae9342cc73190a9205600b4baf573194d6587453b55279132549c71f572f959653ec5794017a3b2005ab96d0bf18ce3f32b95c26323d95c762118aeeae2b148c8cc94e1ae7e4dfc543c0c3150d4c665708ac714062b7c279918c90674974167883329c109fe2b3827f03d92bbe5779318ae27088c1674cc5998a43d2572cac715220bdc572570fa15258947e1570b8af25462b84c9b5013e280ab77c5dd0e6151fe317947e892312448f956b5ab365ad27d3cf371d6a08ec7b3463f82722ecc31f877f2dde3e9a9a6d34d04e524b624f89b9159a24b493656f794d6299c532873f14d1596eb2d90aeadeb13f499b56eb955e2b441788a9a95572aac56582f115293a0e1cd8e82a27329dc53d8a6b14ce44e453656998af25102b42c139274a5abc10547c780fe1f1a950c1e12d3225bcb424aef95de2bf42508af295df12942558aee8d771ddc35d92a0936326c44df56e5952e2a7c2538a9aadc31624027569b94ee55fc535562b8c5a1d5c06d962aa18b5a6c7a4846921895b563c082cead9b46dc17556b5a6260df4aa1859105d552862af94a111f55aae31696aaad67)))) (q (q (ReplayFast.packedGroup 6 0x498c8584bf5866609643b98bf493e3461c96389f100c25cb25fac007121207fc0308f772b912f6e4c78c5327b6027c5ed8bf527822fca10bc4ff166d0206040942f2496085aad2cb1f142a13fc58e55859e8e42c40bf8edcaae302e4020553992b6146aa94cbab2afe2fe2a8bc33304dd538658d8b17163a5cec50a492d8c5a036c4965465852e0a540889256816b519494380b51b51534e7ef82ad22453dde7bb8de7a83a379c78d547d80f251be03b8022a8cb5df41e297cc8f071dbc3c1541d85560ab47b4416f852e05bc14a5413821a0a4a9f4c81f27353c7e1fa816296f70054b08496992d22dea70ecf631fbe0ac48914d599ec235647ee471d9c3a3c7c38e53e580ae5fd28b2ca0d1422129c5044409900e1d5c204511588a211a488a49939f1245d422e9164931f263c4c94c1198220c1a9f0c3312c1a0c1a836d06d2f7243d29e4d529059d4e46afe841697c311bc5f0534ba202447c1c590f6a257339c0bf8c80a09344ac7179048a1fb3d6415890fca4df0cbc149507580b20ebc83a50839faa420c1528f58a4c7561489d523f88d646fa905c143283925ae4b5829480bb017406e51338e861d1c9054f07af1e008a781cae72f022b8274cc17f1ec9289e9f4913a93e3289c74c499393d227e427a89f08a43264c29041fd83fa0c1a70dc02d006e386a6cad133178d029e05380b50045321605380b5039e257a609d26321ed30468db81d0980f130c18342dd96aa55fc5b84291990a0b741484be188d63d62578c1b30356062a4f6caf915e62b2c9938a0693430b6416d892d8632099c0df478d9fc23f743688fe4881347b4102840900b6105a3c5d18d151d1cee9e9939081b31e343c8879b1825035606a80d886a71dc4bf2430b821a2bea104c76f2fa907460e8830682c726842ba824102c60d4c39d860f2ef62d341f397272e6a1bf437586f706165cd437b800708523c1c33582090eae09c2185c00704c2107418595b915de35a239dc3531342058c37e86eb0aea19f412082350bc6183cb93977b169a0fe421283e7083248fc0038d95070e0bbc922878b125a1cec4f68acb297e2bc2496c92d15a22c3c6088f0329751e2ea40878b2c4a43d23c5d26f201d12865f08b7086a70c140b1c9a102c62f020ccc78b29a612bc2508c0682c726841a983870aea058c12082ff0c1e17f41f3934b04e20664214534b800e1e9c3518669268e0e1c2e28261083a416c185435393420d4c5e0c60f0d4d0d4e9a589a106a60a742ba8007048608d43079441268e0fe41f38d9503262f043eb9640a6970d4c24e82ef25b9488e1bc93d086a7268414e85752a92090412182352446091c307944107f20f9cb178352a4471094138407580ea0a4a472d7eb0ad22392907c56f2ce126861fc89a0a29f0b0c6568f8e9063091c4184209900e08249174bff8b0220c25f0d14f1f052eb633b93c6863306fc18c96428ceb1c8c33a49ed975a2ffc5f0964913d94766a8b920c9e0f5aac1384bc19e0e2f1c51c84f9178146c673d90f70732447a783cfdf0f7243da5c0cf071701453e5ba84f116dd1cee1778ba917ee2dc45fd8b9717e6530438b883b0e7620b45fc93a906062e2a74ccb71144213fc3078b7496cf097c13849a196ce090c0c98e990c1e44ea4cac99509fe26825b3ce9916ce3c1a89dd3e115e544ce2788bc09e0f3c1c22f846121f93c1e88e846b21e93a665b38163046a3a6488b8e7b1fbe3c1c87b508faeb64714183508b9756129c5d24f8396aa46345b84f2baa7a572274ccb671703445c891846521ed2d9e12082431d32064c60f8e0b16ce24bc7958a27944e13f427d860f1451289e51385010c1e2e02795cf2b1d31382e17f8e0b05853caeb9e8f629e0713d44f88be72c92302252cca6109ea296274dc3e72fcd3a66121860f0326127417794c48e772ea439d8bfa9c7f1c945b44e0b995a307a691c297026605525b3cb6713852fb61e18e6096fb0e64b124b67a602487a5a8d30127692a160898e0a948f1f5c74c49979386551c90f4449ab124bfa145c28b089120664cb881893373adc7598fd4932f0a94b12908290333c6cb128f5882c703f40b1881902a2052c138830306620e1c00382410c1e18342fe87a7236e10a41f3862d01b65aac3ab897b236a34ac8e2481981fa20623c1c7770efe1e0c5d94917a7920a5a40cc27102c60e1c120842910130f9c0cc47e5900e5aaa3c5c9971335058e00382410486058c19882ff0f160c0c07e842904e2183c30683f90bfa18b4b5587a7032646dc28d81ff10e61f943538bcb0a22448a3c5c16305fe090c11a82ef078a0ebc9d280790606052c03b88110c1e0fe4353878b2dca3caca62478b8c1e1a9c1218811274a0bbc5f685032989058e120816301fa10a41f3831d84e20666b5588070ead058e1208243046a0f141d780fd078e09c412393990c1a0fe41f38163053a0c140cc82b928821e2c1a94199853a091c11a8f2b10124cd40cc8b8516fa3c6a0b1c3af00f2052c03b82ef060e248c1218811078e03f41d783c500ce001c12082350bc64e6430683f907ce10642fe861902c60c74bbd8b4d247e19bc5a8878b8fae423a18ec7071e561e2c5b38b5482c718349cc8243102209c40338007048208d42f1831d0cfa5decb938b4d236248fc48b87d7150a061440c81631462269c4bb8a469033) (q (ReplayFast.packedGroup 6 0x37c1128a368eb7127421386e31c2612747f7848318091bc6047810d062a467a362d25502ee1074a6d4609821a0c5457d4525893a5cba00ec01d07f20bbc0d7c49d1e2a5a6a00ec0c70a4a0c14b3b84270c120ae46d2801d2c0e06bc3464609884a0bfc1618cad060a0bbc24e83f51c165314213801d04121a3440393788a4b0524063971901a2138407882ff060a0a74177849d1e2a182415c86c5100e109478a849d084e037c3ad852526ce0d849bc8a85146d1b1612f801d0a49182624e8f150eaa149648394c485bf4b74112ce130dc505d678a8a64818f0524b8c80d109c20bbc0ba80c70606130c16f92112712089216fc6fd2cee0bbc24e9183281a2ec2112c4ed07e62f32063c1752e32091c132814901a2074c078967705de127418386090d4e1d243a282df018e09540478693123a262c26286a9076e0eac29f8041019e089411840c7884e272478a80c685bf096416f40c789da589ca70867d03a6109c12f93490c260434a6c930114321094ab3875b28861b8446b88f1018e22bc292460982ea0524b8c80d103a603c4b3b82ef093a18245d88693811e0c547f396428c131384078971905de1824a9a892f29c20fe478a4609884e097c3b88779084a12741fc8f150e9e2ca20bac1492e3203440e980f1084e05d437e86a7060e1824bff869303a21b14a8e93668c1310940ba86fd060e1a9cb8c814909c203c4b3b82ef084e1824a9a82590de23c5478493fa8de31d6cac594e08c13097c9a487710ef25524304875286a70fd420e8ffa82eb0524b8c80d12cee0d4c0ba8255011e54948c1417586a6130c18187030de213040a4971901a2074c27080f12cee0bbc24e90bb008205d412c91831a56503460f892f05b905d6716824704ca03440e980cf02ea279477f8c1f15b542ee24e83f51e2a5cc21a9c1492e3203440e980f105de127418383530d262ec649795c88d27023c34994e514b50d4e21382ef09c20524b8c80d1060e2ec40788425060e5c64177849d098a0d4ca9a892f2b663e4416e43538286097ca728353183e53125d8d719093a0edc26283f50eaa1e9c5948f1504aa5ffc48e4b298eb642ec59495a7224d031e52f8bb1018e3022871c78309353fee2bc86a7234e1aa49b380110a9219b4b014fef9dfe4b727a9d3e911553c0e89b8fd49d6310747bb83209d4333842a583891d793a4615794969c6f259c53c82ad1c6d39a60318595084a10741c04e3b9c760e6c7f74e2da36a097cb5595ea8817102c96e4e13aafe45ea602cf6521f2449c84491130216276a548cf0315212f3677f91f0979304346ae94d896d7438c7a9817f1dcd1a4e198897b021a1a4a5acc6d923ed2d5e7128e1916570e4c6704a8da1c639a41c990ca90bf2c0c0c781b502ce590c17f829a80e701cc42f4a7b8ae630bcae6868c8d27023c3494a5ba7f24954118872b09c5295e5b58b588dc72c345688b0b165a1684371440b86ce55fc946436795162bf4557840b15d50c865468a9084434c3c920897b060e35b4a658235000e055409a888505de0884190924305ce348c8fc87a10a920e0c9b183671ab257223adca7b0eb629b20f5c1eb1f3a45fa1b3c36714ae0e447588e2d1d42391a1b3c38f07363a441b38e1294af45848a98f7b120a3fea51dc00706425d4c9e4498396560e6c1c8910292d3260c5e5896916ae296c2529574946f442c8928fe109523bda39aca370962129c39a4a37946e53d42798a56946f2f342528c048e6b28ec2798bc88a4b4a9429281c7146d18ce3198734ab7306e408b80d4ab532a3caced3371535534e64997188f231e442945059847241625c7c74f2e962e3aa55c1cb2e2951ce8b58244827b4e9409e53fb866206ba937c68327a9354e9378d52a7ef59dc928490794d6299c4fd8a7d120e29ea9d0c08701b94af64ea957f13d148de2c297baa1772c94abf8b369c1b115c85d4be38a26145c28c8be2944f289c7068b0e92bf01dc4af49f3868e18644f94f21889a3c82101c20307d927ae9a3944113d503960e493f701c944760a882c49b1b314c96349f18c32537a2c2c58512df181c78f45b3a23a443c22e8f608b0b36344f8860d0c1e161414e8235070e16cc35194410cd249141fa8503228d16ce4f885fd000e16146c6896f0b66492482586970c1e0a741218235070e0fd41fc83e703265674b2691470fae27b26c6c2c50b0927c62c2860d0c1e130c303947313e12faea3982c49783139493145858c0e09041388d8d178227c49d08beb246e161495e825ea7433ddc4628a9e9b1b181c13893a10986056403b80790c1e09045a6977b2e4e19bc95a820b1b1a0f1c7f84d8d84be363464953db9fbe421c14f90b0a743130c386924b878e05626e9c64d1ba54896a6990b0a4473f7c1529086a213445c8878ef3221214ec7b0514b801601c232dc65b088109ae135914aa0c7078483147d7893a1f5a8b5c08f295518ae31595ca895308f42544bed8c52488a270c65717d9024604884e0827719bc09d4b39860a2ce2494c7a11251242eb05890aa2971b049125063a2d6577221bc455086d314e0f1906297cb15c45f24bf5a2964c4a5b2c7a127412d460bb8b6494bb1e849fd49f187ea27c252ccc5314ba29624f8c27302c60fe44ae82c504e6058c9cc87a704e2090430685fd273212741c3800713e22fd4bc5806116a2) (ReplayFast.packedGroup 6 0x2bc4177849d084e0c1c3d386cb0aae098416f8fef2b36120c4e4832d15b6089411d4557803a10740b5816d03a6109c90281431cd2137c5a395892b1d071e13081c6887b02940aa42219e9a3d3a0ccc2e52aba4c6a0add29504bd03c62b392f91861007607e80f1003a5052078c0fd01e103de38697710d5503c6078801d02b103c600e81d3084e0bbc07b80f107820fcc2b983b912fe552c8d385c52d2e22149879241083a0f8c009801502b61bec8f9829709ca066453d823124c224bc4b495a8833300740e9888504c224bc19040f181fa03dc078842507ee0fd400e81d3110a06645779636833300740e9888505de2bbcb4d40f1803a490411081d301e246ac130842505fe0c141778557083a0662110c01d248203dc00e81d3084e098407c80f1235606fc4bd8133026a0c1c1028425087a091411087850af21bdc86691a7083a004caa185db147608ca3c2c2ef125e3caa110d4132bf2088207bc0fd01ed1d3e5978b23166255fa07bc01d084a1e14213874f01e217140ad969703a625fc69186fb05de22147da91f31f1e03da3a7c4250e9d1e162128784942f16341c149f3872e0e547234785803a57c43a7c2ef0aad1b8eafb874f023e56ca2abd02523e106660cc840a84cf2d7407bcb5516e22db4252957e819f2bbc205401d884a0072050c8a715922cf4541401d803a03f40e980cf2cc9007605084c1003a107406780f704cd03460688ada81ef127413082c50d3a1e14213836701ee0342133c01d04c210742608427093a102c9978aab06ce03deae985572c3a1e6c07b40a181fa033c050408f811e099c2ee8b76819f033c18182ef093a130400e8261083a102a1a9c37f06fa096e008966c819f007421e801d0166074c122814905de127407880cf12f606fc1839477142d033e0da801d0166098420e80cf084e09141a9825b0d4e1e9c15c85db157e1a8c202853f0a2205dc957425b86a60074059824501e213140e98261083a033c21382ef093a096c14e82b9157e1b8a12dc245060e1b2c50d8abf0286101412d89f2943706d45e44353898a007405980cf02920bbc1f983e306a6127450bc29d0dc7109c2e280df0dc628da3a7ca4b1405033e00e843d003a02cc06781d3048a03c4580897b0eea1df4a3b83070e9e0b0ca1e84eb0a22498c6b740cf803a10f406746e3abee4b742ab917b2aea1b8a3adc4270b8a12743ad92dc887b109c78f41c7a55e0912067c1b303a606d4067810d003a02cc13081c705fe51ca0e3c1b303a600740598261098a033c6ae841d036a0434213830729ca0a649028b470a921e9c21e8509292a0f8c60f81c6819f00742138f1f003a02cc13084c5019e0b0c183814323da48345a385470a920914acc92ae819f054424e80cf142e109c2e28a1985de3fba067c01102a2007413084c5083a109c0a483f3234e14f45c68a17019e081c26f87550f4d285e2628e6909120b0c0e84a158a7e4f7a00ec0fd003923d6b9091d6838f2bcc56d8ae915ee281c57a81c711e9241e48384fd09f6286a00ec0f900390c6e18d826693e71d243a2826693931a4c0e8431b863639aa0aed27702b9247623690f2920f2d142808a168f8f2a3c93f8a9a8aaf2c2c56992b1141d151650f8b5316c64ac45ae407396362c7450a92b1162d007603983c3003a12740e996350df210742cc8427058a3ddcb308a56812b14fc351407380e65c6412a801d03a6054c09c9665291a151421385d507ea59dc0f080f1093a107421283f92a8658d48f380951e3215048f98c1f29020b1455545458a8a074c2ab801d2cca054c20e8073291a130c26095430dea59dc24e9719266209545bc898b23ce17744458efe8aaf151400e84c3098201cc24e81d302a61074aa1927903c2037c9988907008229e472a8efd1c6e1f1c2ab4907a06e0f8c1f9968b09d2498c1628f772b51184685f97f91ea1151600e8eca818f0aecb934073884e031c03983c308ff1be42e24073818e007421380731d9602562ba96770dea1ba430892510ba6001c4f9971880e7109421380c7003a074cb328153093a03c448e8007083a01cc020855703a658d43678e071d4615140a98139026a025423f8906923b04e4403954308261a32039c1d302a604e409994b324f2037c1f983e3083a1394aa1847f00e6241e53e8a7114ee27ec539938314e901ce5ab807315ce2b6c5708a0327062b7a23fc1d302a604e4aa1963524f2599406f869d2b6a5a7c23f96652b6a5bda23fcb5700e62a9c55c8adb15c2280c56f95ed08fd23c63d0870907f2082213ec3f30ea9084e98996950989031e21280c681a3084c57940c7803a0b1400e81d302a6127406888f104fa0fd41f380c691e3074cb1a8153084e244447887a10d1a58e4bab48f183a658d481b891102a604e409a96652cee03c491a825f1d6103460e99635084e054c09a813324f25994478905306460a4c8c38f1501a123c63bc90372d4a1a3246bc53d169115167128e1923ee338211dcb372c3a2c92112d3151e7208ec70a975e80e7389470c8ce116ae01cca1440d1963a569493f8b16818f01042a2401dacee05240e98427018e0c1417f971901e2091c0688265003a095404786f1044a53f42ea831b058636943a385751766109426246c5a14e4caa112c0c702925c64068801d0d8a1384182829d05de12742129331084e))) (q (ReplayFast.packedGroup 6 0x3f5246ad4b10bd21e3c46a54b58a9252bc105535f807a4d7a52dc23514b5528e1df853d28995276167830d0ba61d4aa4bc2d7102d34ae0da8d2aa92b11b44f34d678ace359a784c1e11e1151de2b291de9cd3036c73443198efa0c624adc76d12b512460d484909fd303f47f453e9875e4fa2a39c05b2d0d2dde1a68b76a2d704448b55471800e07bc11687a329690a2e089828a85230cc414851818ab6549a607d181181d48ee003923aa30b0cc48c2413b8ae204ea5b0cb61246518ee2b2863a94c715e45314d2b834e34aaa37c7432b7d24a63918928863319dc18c495b8ef2256a248c1b909213dbe3eb8f6ea54315c495049ad803a26b2a30ceb92c4a3b7a87bcf632222116cb8590f6a8b70d1cb455459ad6a4e92926ceff26612cee24b84950b220e02483c6fd125d085e4fd8907042e2cea31ec0eb249a18f2959c23f25655146a2887970f322e6aa28cbd30f3e2e72a07d40f2e7d50c626281569fe303244c945e1a4923fc42f05415805e2e3644c88530fbe2e349fdc00d02454fe60248565073251626c2c38d1c5e361447d53f1847a53429f4c40d2abd3d467a88c2ea7a313048da53c981fa16126b3c0831862359c2e5823d1c0a13e407853c390da1fe4a8053b580765a229cbc03b2c314d7e02b91d4a64b5b8c436496b87ca1d5a03ad1f912d64c9403a534980965184a14489786f2225a996c549000e46dc9f8871105314b0638a84f125814cae8eb8c53262548860c989fa80c715d40318595070612241c0945b03be1bd42e982cf0cd64d7c31691eca1c706e417492209c5b46d4b55966b1c590b4616890e28cf719ec20b4f398c4e3ce298eceff1521493e927931aa5f74d9cb1d8312a5f3344411a9676999b33346fe4b5d8df22d72942d79d04e51e1e28581928eff00cc9cb46418f0e1dc43bf8641250903eea67844701f601f2952c13d08894a36a2a9295031532160038c84a4ef00741385261978e073c2619287017649560e7800728f64f4ca3e9240a4a3073c003818f032649040448167007651ba05ac01d016a09ca921cbcd2ed102d600381cf098602d2908c16b065e23ac01d92c29e7f2f34155829f1e76113479f520b800e385a902c23f04a65c624f4c9e9266e27528cfd1df010650c28ccd4df04e545febf097d8a2c309d495a515387b64c924d0c773134144eea6c8f769b5f36bc8db5137803a111c220807d110943f658d8683163d43ce330952e93bf08fcb5143d7a3c21fdc3e587ef10aa00c42e5808307ae4bec05184c72a0d129e4f189df094e278285dd5d7300941ee1558124a0f315ac01594a2a0870eacacd502581fa0ed4b0c406f80960e340374ffb80ae36627f7c5852c8d32fe2b0938d072632fa7f4c3bb2fe93f9e2b0839300962d0246fc24511bd3d461e181589e9f30c497287f10a6252727a6c307168e050e90f8142832b146c5bc938703293d2eb9c98169e731c849964f2b956e55fc5604f21849609c278ccf4b20f20a947e44f09867657ba5b3c23f16cd1dbe3b797a28eb3001c3ac4ecb803a161275bc7490e8a1a743c085be9d671d243a2898b2da91b763cc86dc9d6301245a04e97878a23aa734ce2d0ead39462b98c2e9c7f00ec07a88ea9c6f2ddc1ac489d913a0d6270ac2310456151c2ec83330625384e81b874c9c175ad45a34e05806251445a24da58dfa55226b6d0431f360a9c8134d23803a5eea670c01d04d93136b228d951785056e0d9816b02b526864d08916980b150429e952a97cb064c4b489fa979b2f342338f20979b3fa42288f1c979347e49fc93b483f31d440fc4bc7803a09ca5e2c4a72b4525462c084368eb31d6482942198b9a0862470c8e112a12e3601994f926a52dde75b8eb296db2c3c5608a0d16c74f0c9834b5d8ae22f12513ca272275039e8cc80e686cf0d9c57043f188a60fc25a9c46d237d2d2628d82db16d12d1601881e8968300aca384b3d83c20b9c59bc231045e034c5814b298df20f0c5f24b278cae2d6a542cc4d195929ee287819294eb1944a8b407d802a006c03e40dd80a60372539c48327a1295e1cb8a5694e306ccadc4a5787123a5a525ce0f1ca238e251dc65102c528de98e8aa494372b4ca7d8b0a942b495420249c9a3da482a4b8ceb51c0a3aea4b4cf611de605fc88b47858ece55b23adc007259235b44b890528bb71e84ae18e3f20a5155e87e8fd4895f1ce45e3448796822c9a224d01707263fe20fcd64305d9074e24391f281631dccbba851a815f1d34945907a814b16040fc40958df2112200ec095036a0ccc00e947b015e5c6204ac01d016203f404a81d3014a055204ac427012a10942e2801d0e0a24ca224cabb27090296052801c812b03f404a41fd83fa5c6204ac0f9012910f699792dc838f12bc54f4095803a074c21e8095003a074c24e893328f62bc41778303060a1bf40b59413176106be4978f82812b00740e9843d084a074cb1a801d03a6109c17785572586064ca3d8969083a143c1fc87a7012a5c640e381af04aa285494a41c7812a109c212849d05de007416f819309da2bc4a3d81d32586329c14e8785084a1d6c2624095803a51ec0e992c3084e098422485db012a071a224c01d04c2329c0e9842708921cea4b4c01d07e6064a3c2d43b0de20cb478a96268aaf00740c9850f0d4e0fe41f9841d084a1314a3d81d327a6) (q (ReplayFast.packedGroup 6 0x3d8a197cf1b0ada13dc70f416380d6387c91b8f590c9a058c90788e11cc23d6c899938f071a2b6a165ceb51d760aac76e4237883a106c137422d9df63f9411e912884030fbc48841bba1ea446c4c28fdc836b0ee476941ad8c5a09c20c7c1cf1bb501ae65781ad036a063c035412982e21fd446882ab0da611bc39c852e80d706ec3ba877d040228ec6b7806b007a15dc094406b80d64a6a0ddc06b147608040dd81ad284a054a094c74d144d038e3fa88d121e501ae51d820100d634640718cc1284a080409483f519dd04a60948c4f040228ec60d92bb19025294a088ceb0af208b40ec877d036a156c1f983e3234e336427480150682020c2e590df24b6199c66e4129840228ecb8540e381c601ac1008a3b284a3092071c20100d615e451d91a72a32038c5ed934281c701ac68c820107e63254100857914765464071938d0fee1f2c2b0802b065e0ccc0948d2d18ae05fca178e051a1a51d46924129a71a1fbc43c820102520f8c10085791476546463991a7002a1df40da8c6909d2437c636845706a904a608382a5271a1fdc3ee8561040228ec2bc91a7002a00ac11680490efa06d429c8cc71b8a13a40bf90df0252115c6de40e3805650446598d2f18ee0a9408381e50fee1f746578df302fe0482035c331086e01ac52c8e030aba31f407182011ace0fcc6fc40e384020f8c6e8406b886e31e4198941100d6038c620802b14b237f466682cb046e07a2165d411065e0ccc11a823d047231dca158d16846f31e43f988cb282208042f8873907e637ca071d411040208b40ec83332e32007465982350752318448288ef1b66181c6ee87ef067e160c666943d116a198c697406b886e31e4a08822d066616040359719003a054411a93e118c235a414e86310da25242035c43704020cbc199855d00d6305460b8d830fee1fcc3e588cb01c600c4100943918420ffc11b942f02fe30f2071c3f3188a30f46b38c2b186a51d4610406b8aba10dc19880e300d6296465b820107e60f8c6508c4880d700ac11680490b0231e4b6787f70fe21f043d785a500d618c4199973281c715742d38437005608b40248c7905de168467382b12d9e4dd43f787f30ff6215446594372a06030ca898c5501c60ac411685810402076462e83e3284631a433f94fc81c700ac62a82b1045a012463c80e319ea08f428c87e70a720b2a67acc55047a518c165c20107e6331c1658dc499cf157421b802b19ea080400e951718923c7c1f18ce7196d33d621b8201189231541f18ce787e632822d3c43718f2169a665c0990f51169e015822d009216044098235003a01c4a8b87c30c62169a2aec3f7040110de10083f7189e33d4a088ceb0aba08b42c083310402076452c8cef195e339c39c83e319b20d042e5843719ba50f466086631af6478a657c3f30401296651d857704010cc6a898a5906622964a898201007a00fc0128c5498f350442b0945e98ab080411681d90ca231e46228cb71c0601246c187ef07c637341a080830f52041c0848d33287a378252cca592a252f6e100803f00260cbc1998235047a08e41158c5494b3178c2138631040200f401f80130efa0cbc3ba81b50666106c1f983e30e9a13a452c8bdb0b92172c2e682331a292f6e3ba877d0bc61d340d681b5031a4b9460a8c7318fa31242378bdb2f592966100803f035a06d40c68c4f225629646734ca1995e359c6504cc787c6080262ec1070212315ca1e8c6c94eb159c6654a3b866600742118270904b157c9c943318ca233ba100c20100ce0cc400e8d1c8663357c32881632ced08066af9439040259dc51d8d36840350446bb82ef1abe331c06f8d1d04020bbc1988a75104a0aec030482585de0cc40308585065e0cc482d82c48403331c17780df1a3a50446aa832f0662582c89f84c3040200cc62e905b1049331e6bf941105de3554198801d136250f419783312c1650cc14e8cc7192a04946b14d7f840231746aa803305de0cc46bf82bb0ffe209636788249a3b08b40f783331e4120961168cc71a3a5404412937c9aff03f46124c5d812e31726afcd5f2ced35ee11e8cc69abf50446bb8d5f046a355461283992c4a331a6afcd7f046a50446aa822d065e0ccca4f8201012e00cc12294751abe03f40a88d1918c235a43188d7b072a22649b2884d19de336446594769af733ac6fe8ccd2a2209fa6afc23504020ccc1978097048a51d46bd8d37198e357c64a8d6705560f5c6b7505b8cde01f414d4d7f840208d4a088d7f1aaa331c82d96249aff3554199832f2a1e51d401982352822541c6bf80fd02a231849f0863105860a74a1e8f8f25f25e1a6bfd4111aee3ddca08960b058a2a7c69b86d31afd541e11a950719dd5046199801d28214d0e9a18d7aaa27007463055079c06272c65b4343836605b41a154f98e8a1d243174dd38aea374c1928b78a1f7120ca595059a0b243ea8b9cf591ebf3d8c7af845329a131667569179073645ca461d4f91ecd221e02488870da2230a443c39b110d230e4618c58a9fb0d04a8954f99df205fc8905169a23e05fc77b4ff1880a106ca6d4b35966a4a0a064cff1019211bc22b9168a9eb07146e454e5aa2a11a42319122a9c303f41c3961920d9526e211949a900311e44005237884a48daa65c07d088d0ea602c83a923a906de19f81b69f4f178c7d35059a0b2) (ReplayFast.packedGroup 6 0x2b8499b8ae709f62b6a2dcc29f05563d0a2c7d455142909ae0dc9600840301ac6008232831f063c18186c10bca452434d92b50cde001c2dc96952ee213048da91852e31063e04092b50d0a19bc4ac806b0d0a4ad40c7808129b20054088801b003e19bcbc68275026e5a5418186c1003a001c5e389451cb246d4b938b4d2e6a222c11894731be2169c3df8eff1cca3b4459089fb16462d8c599418f84020c0c360801d23325a54360801d000e4a440c74201a56a0a3c04086ab0a7a15c41358201010204dcb4a92b506061b0400e827326161e9472c82570f1208ee0a68318840309ac2b885790a7e14f4100808122fe5a5495a83030d82007400386cf04e61e944a28e590f1247ec24e84c1062e56b48da823b1dfe4dbc2a28bcb0d7109aeb4a82592e31080695a828f2d2a0c0c003826b0b1e08042e88575059d09ae1818081256a0a3c1358641003a597c3c44641969a40da135c6c1003a001c320818f916e09ca040c06b0d820c0c5e389450f4a52bc09b9695003a001cb28869d0d3e0c943c480811cb2056432688b9031e015c9f28d990bae1cacadd4081ad2a02040ff9718810301ac95a84c1088a1b041818bc7128a5a548da96510df212743d28007295e1a7c19287890d3a0a1490c86cf04d6314c43985c90bae1774a3986d100260094040851102f237c43df823b27024d74768855b007e47dc77f8bcb220108ee10b8c38810300948da801d02f6329c05b930b27ca3c54123823b121a4a040408e568da346d409b8007234e1b4465380570b4d1b460358511093a0074202906f1be23bfc99c8bcb21ed1a163608303003a09cc32b94de8407164c101467fa2f62b1a28ec7770a39179600e96208b9b56dc2d087848b5b15845ff45ab8d321a8416745a780d6073c6dd4583826e476a2aec06b090604b229cc06b00fa23ac18a8298875300f41d4452f80d600740a68e9687ff51d49c843ef858e47e21eac1cf10210db60bf9414867b0904a77432f80d64cec3534279998a09e41c883891ce109e687783971ce5058e32b8e5081db3c6c03f8f5900de3d9c1fb83e307e63ad47ae8d671ec501fe1f78e1f00fe015c0378f671e36058c11e82391d6a03b479b41639e36058c7b282791c6a3d6a179c565100a076a13cc3ef1c3e01fc00e806f1ece16548f683af27d25a24acd96dd048e3d7401d84071e6e3e9c435416387de387c03f806f02c60e1c7fd80572906195c12297e882c70fbc70f807f261a091c02b806f1ece236c75a8f1b2a3621248d79555065d01fe797806f1ece3c6c03f81631eb60db47b280518b06014401c81d90aca0cf4a8d9365104a589463388490bca08e43d587fb116a23041b78e2f2c120934179827902622084169436d9e5e058c7ad807f1e360fbc70f83d510921eac1b68407003a5c421eac03900de3d9c199c5651131058e1f78e1f075e01fc78d806f1ece0074b0c803b130a3ad203fc38700fe3d941998f5b02c601ac1f78e1f003a586401d8eb52ad2101c2c48ed7069a01bc7b3971720ea5d1c7ae92a10982518c9c7885510924542199c3ef1c3e01fc7b2834d07123d840a88147029a2c9c37c8b391eee0ccc3e3416380de0fbc70f807f1eca0e1c00e95692c325aac01d88de80ff0e1c78d8f2f03b20fbc70f806f1ece15941a6833d0b3216041c5839502c63d6c7b0807f1e6e173411c821129a21fbc3f988b5119635442f886310e661a041ff8f691ebe513454280c680ff0fbc70f838b1eb60e1c1ca8f6100720074297863107fe3d8c214806b00b200740378f67000e101c20684151eba01fc6b383d48a5f01ac1c58f5b072a3d841f78e1f00b216641c38039003a01bc7b380070a5e101c20684151eba172c03f92e507ab4f0c75a82350076022c29c407f80d601bc7b385cb003a001ca3183d51d6a01fc01d823f0a731dac6f8452f87de387c83a801d00de3d9caaf94a714e614bc7ae85cb25ca4e5c75a452f87ca024ca6d8a5b1ebd0fbe78d83ef1eca542442587af0732319c14e806f1ece14bc11c8f37046a261475a802d003a4fe47978251116209b431891810b561ccc36786850d4a3da2297c3ef16fa3d921f7c65707de2f1a27bc06b168510de3888e6a87ff00740378f6707f610a475a840707ca30c47ae950b0fdd0fbe11a834d07de0844b1287f5070e0e344148f5b0b12138432b8b5b227a3d1c1998f77058a1b3cace82fc87df08d49ab8f6086ab15cc2c483a70b8101be00e865100de09ca199cf591e363da47bb8be1237d0cbe1288f3682c73d647b2839502a23d82037c06f1eca08d478d81631c3e4e343fb885107ea54247ac416380de3d9478d856104863ad401882350e4e03f47ac858500fa07a43fb885102c63d841ca951a82c73c6c1218eb5006208d40378f650ac207a43fb88511eb20fe47b181d52c4a45cc7b4838b0cda497c2418f5a80df15bc32683f51eb2058c11a824316ee3c6c2b6806f01fa192c2d68fef1eb63cbc2be827100a220c2037c3f51eb2058c78d856d04862ddc75a864d046a15bc70f81e90fee1f04197858b185e3fbc1d680df00de3d6a197c32f1eb1058e32697e91c3e15bc1fa8f5919c2091c0b18f5102b23cbc1e18b5b241e1be47ad8f690ad23612198c6f902b10cbe70f8f2f1e360cbc1c3838d072e19347ad8f610b125a7437c87051ed23ddc8df83f908d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31e42188c531b02049c6318d9f1b2e11ac259c89b07d2362a235c12718f2365c6c0846f1935049e63c8d81189e11ac63c8c53024e37dc674803919322272093c46b18a6360465b80370ad2311c01d84b31bfe049c6f787fd1941049e6298d81006e15a42598dff078e3fec684803b024e36e41b887ab2fb9049e0038c790a2a144cb8b812700b23c445f944b38076360401b8569000e314c2598c571bde36e402c814702a205343f38d4f00460abc08089da996f320c6298d81007215a465c4c51855a46fa235cd8118f210c463a846b18da00e4628489d87d2371a2b4c569113931b66c085690862314c63d8c75113b2274b6348918a32145c2898389096a223444887ab109e31b2650d0251b713266a7496c498f30fec2188c5e914738ac1588da2886331e44518d810862158c62e8c9919420f946514cb38a262f0a657c0fd2c313286019856306b2213c44f96c71ae132666c0843118f2228c019856306b2214c3fc8e2b109e227cb638c9907ca33a264cc56318ba3582451cc790862360464c8ca107c60fcc66d8dc719465b1c4518e2a994332646c58c792dce0f6cb6f4c9998f236042188d5707e61464a318869113e5b1c674851928c621b43fc8e2b196131e663c8d57192b3604238807e86e3146428b837098f332542188d8119321a241f9851919d247843f7885528c631e264cc4311b02158c64a851907e60f8c6748c7d1b8d32566c0846b08de10c46c087390ac6326c1f185191906328c63ec23d117d10c66298d810862367c63e83f31bee11bc65c4c698106146428a96bb18d1320628c85170a260e4402596c306d531f662984311b3e0f8c6e7808318a610c46cf85190a2a0f4c434889f197231a41f98df68ffb360423285170a260e24a6497ea89a7120c2068be2886300cc6c0856918a6134c6f184590ffa10c2269cc531b0215a463e8df709a611c465c44d38a2a144c62e8bf309a6373a63ecc531b02145428981d508d6213c44f850502fe32e263cc3e31b8d31de11e938c8667315419944b388ca12ca639cd9b072630b2636ccff06d512ce28b8513096531a628a85132d7d318628a8513186e5b6c61f4c5dad82218caad4c5787165fac62ad1e5289d12ce1ca84b32fd5314e1fe8c531b01228e3fc88a298a70fe41f383f518be355c6b881d510922154b608d60989f11ac2388cb098930e2ca274c4580660cca620c5190a2e012c1c6836a987b1464992946286331ddc18c82e896875ab46a180072de615c49c28fab168530e62b886f90b7d30d63a889e4985754d412c85a8984b55f47f945b381da44542d94c21a9ca03b260dd2e92e05257e008801912bd305ec0b95cf2911305601a91a897970724b3340d3800e034c10e8bca98030c1405a4bffa8f605a492a432fae6a0cba1ffc75707fd061e01d81870f012f867b5838f1ee5088611092431e7e0a7c6728f4097b7295c7494bcb85ce06fa52bcbcb072a295a5e5cbcb07220e3c7454bcb9d0644ba373d241039e32140c546c3892a126436191368cd71b9c4ac85710de619acb74851a976704e48ed4b7d87ee0f2a57cca0715e62b2cbf98af896f30ee45bb44a3abae128a5bbc6570df617124c9c7850d510d0e9b3859716c503261a180c91f023da20f5c8e903d511568178ec71e5a40b429d9030868703244c98f6908aa3dfa044d53f005651e2043c087011223ba035c06b06852da60358ebe96c701aca4e4b6180d6374a5afc06b1d092d6e03593ee81f701ac07d4b4d80d64bea5a4c06b180106560358194968701ac7594b2980d638fa0fcc06b03f12c860358eb6960301ac59445db80d6176a57dc06b1691285e0358a16934301ac4d0460980d61822378c06b0de11a4e035869283a701ac0e940b180d602c2542c06b282524b6035892c861701ac1854a7380d62d82531c06b24b120ce0358832831301ac0c4495b80d6256a248c06b0921296e0358a6294b301aca3f463f80d618fa366c06b0d9928ee035933a942b01ac91949e580d6590a4cfc06b2dc10436035810c933b01ac866499980d647ca2ebc06b0bad262e0359234930b01aca67492980d62eca486c06b27bd241603592fe809f01ac02748ef80d637c2475c06b1c452386035921491bf01ac8cd48c180d6460a45cc06b1f0d22de0358c9881df01ac07741bd80d606f245ac06b12511636035858c8c9f01ac32748b180d62de2435c06b16d1174e03585d2909701ac5af46ed80d61bb2418c06b160120860358afa902301ac4f2480580d6267a3f3c06b13391efe03589988f0b01ac4c5478180d623aa3bec06b24d11dee03591aa8eeb01ac3c0477380d61dea096c06b02591dae03587728ddf01ac37746d780d61b5a32fc06b0cbd16a603585a8862701ac189430f80d60c3a28fc06b0a3d146e035851a837f01ac0df474d8e8a1a9a368c2591d991ae603591fe8d2f0f6c3ab468580d61e8c39187808bcb01646cc42899a865bca040c23f05121a140408db728aa4d1c00e808b27765354af182bb05061792144c685010236dca2a808b016e2cf414482ba810301ac04581e10d3e02040e78e1722fe418c0ab956f04610206040801d01164eecb7686f50dd201ac34b85d926791a5e035869f0d2e022c0f0822f067654e415d4685803a022c35397272e6a063ca2a917f2bc653549dd85e58416092c13945d1958e) (ReplayFast.packedGroup 6 0x1fec43c8433021604046458817058e0b5c2f4407b8ae2162462d40038a2e144ca6492a8800300041998cb5034631241b58389034601ec037834f07f60fa400143718db250021b5c1a3000201ec6f6838b18921eac67188492a350cce0d1800100f601bc1998ded08620da6236841c8667068c28c85170a260e2423384b50cce22420d1c00100f618dc6cd8d93071e1da4a27400180f618dc03783fb0002364c6cb846b10ca215c1b88cfd193622740d18c2c800301bc1f483fb069e01ec000885910ce000c1c48def2d8a3702001c7ab1092000c1998dc08007216443385190a2a000c29683d08667373c6e3856508be0d42000c06f07d2166403d85190a2a145c620837106660e241b58369001200042958899109221541e98c370346340203dc7d1024e0edc5808733069e01bc28a851307f612cc3fe8df72a9a342465c837108da01ec42d44b380de0fec25987d1071a049c1db8b010e661d7c1c385650b7a226c1b8885910ce5b146e385cf1945226e68285cf190d16f609386f90ae255342c58c370b7a18c48d147d1824e0edc37c84b3070e15c431b846b10ca215c1b8929f19f90ede259806f076e0ff431b87d0876f12cc44d8637076e227e6cd81511a76333c64d81710fde215423543b780de12cc44d875f070e0e2c6e596c510ca215c1b883b69137226c1c5838d1885226e31b8c728ffb18dc3fe834f1b3d1ff6259838d069e311a3e8c89f1b3d1d963af8dbf0f0e1d9466f478780de0ff46f14765ad8a218ca8d473d8df22c9a259c6370e7a1d9461684b30ed32164433846b80de0ff41f4846b1b3d1d9639e863700de049c1fe83e91b3e362cb62886510ae0dc4a278cfd2a9a366a39ec73d10b21eac43388492a360d3c67896c52a36336c3afc3e900dd1cf603785190a2e0dac021873d078a366239ec5190a2e0da42be81270ffa0f0c89e463787ee01ba2f4d437190d10761fd8de8876f3fec683434f87fa01ba199c06f1876340c6f681a3878e3fea0cfc46708be32c20cdc483294e10542ae418388b65af2037c06f0a2a144c582406f8a262bcc03783f907ca317c4508183076e116c6b2418380de14241fc83e50f0e0edc09385190a2e144c2158be303062954524889b149e2984494841b14be313c2338c4b16ba17a20c1c12700de14241f284ed18be0edc019867d0ed21d943af851303065b7c5fd841b17ee1cf447f88d91ac2326462e855f0c6d060e03783f907ca317c450812700de1424276867d0eca14643af851303062fa439e8901108a4c1c5d14183876e119c08f8c5f03060d3c5f1806f0a120fe41f284ed0ed21d94289841d0836066c04f89f911aa27d20cdc4ed0336135c1db834d18be049cb0d8c550fde2d7442a96c11b9e372c19983991b4e30dc20a88ee8337317c1db8033024e19f43b285190336068c3af8cdb19c633c4b488b5d117e33b439e83990fa1060e5f1806f0a1213b41db87690eca14640cf819b0ebe144c5de8bd50836060c5e888d5266a33225f1c06f07f20f941db85190a260e1c20c8bdd17c6300c2338d6a98070edc62f8ca319721594b6c4be3897e2f8a037c3b7069a01bcb6f83b7069a325a037c3db080a0edc1a68c5f1ac201bc64b8c691ae11e1eb318787083610640bd83b7069a049c28a85170a2630f41f2850b0a1e5b446018c0918162fcc627846708b6312c58085e91bfe5be41c584831b7117a662f83b7006617a461f8dcb1b7e0cccb6b4c4b98be0edc0198def18963702627cc5f076e00cc6518cb9189717a461f4c3d8f0e0edc1a685150a2610141ed8b0492b3196428d4929876e0d340938cb92df2119c21d8def21f62c046dc889f871637fa283c7a32e4514160038928868f1bcc4ac90c30eea0d1a199cc5f076e00cc1c58332876f317c1db8d570a0e049c1f183f5113e511428288a1994632e461e8c828a0b0fcc6258c61114214146748c6919b522866fb8c691b9d141628a8513187a31dc6e387f702fe22842824c4b824e15e41c391a7002a312c6e38ce9187a37da625c12708c6115c6258c530cda497c62a8483189e0e4cb788c3d186d31566e08c3d1bdd314e6df8c3d1bc5313e6dc8c3d1b4d312e0938c1d19c6337c1c9866d24be120c66a489f9b9637fc61e8cec8a0f355c1f185071afa0fd46ab45079aae317c1f98d61024e146428a851328c630f44348c8319d2227c0bf8c690a0e118c3998b0119c5194e2b886530a3e2f9e3ba85c28f0f146428a85130f0e2f9a1dbcd5707e6064c1db4c3fad82276e8de9446876f317c1f983b7113605fc6b8489b8a32144c44d841914910ede1db83f307c60fd428c8cb11972328cb60886510ae12cc64f83a3113632cc2808c830ace31f21dbc127076e511460c43b787e60f8c0939445187e31840bf846311360edc61d489d88c6320244dc513147d22362068ad88ffb513c2598c428ccf14acb80888c887316241d69453024d042e333810b08710d5e1ca855f06ad173e28a851308da00dc2b28e328ad3157c1ca94c906ad10c61c58c550b9d049e21881270ad21ff41f98c748ffb10c42b48c4b18a631ec0938d8108de226c1f18c6a8ad30fdc09344b38a32145cb5c4127824e355a235d6c51b15049e64a8c7908d6049c0168c6d18a60fa42598df71932371a259cd8118a615a46be446b98f210c46298d8118c6367c2598d96824f)) (q (ReplayFast.packedGroup 6 0xfb6aa683c902a2109c37c8571227a350c03e82890c3e161c46b8d3d0e220a6c15d436b846a33449b7833b81164eea136d62b04d90a3600f828d04650cc6b1b8be485d7122436642e98ae21dd42e042658cde099435082e90532059c49b42e982d64db413286a10a7e073ca3d92b312f656d2132c50f032603e433786a90cde0ae417541958e964b1207cc69b01f21d0c00381950bea18643274195803a1e8434e80f90e8609941b580070d360654531827284cb03e434a869b02d20074307826c8403001c1924169848e099419d40f9a2fe1e8434a869b0d3a080407c81932a0a1d145788007003a073ca3d89332f9a27940b486e9032a0ba478485f9048a4a1207cc3ed01f2015c6cc92610b76015207cc201119a03e419843ed87da080400386950d3610cc4668331084e5c6419d868c86630cc402a827288670fb405d80f30a1e58b494243ed800e1a6c11f94550a8e143c5a6420187da02ec1f681cf003a1baca82843304e2197c100824488671bac3d080070d2a1a6c19d843287db1bac00386950d361e841f68bc7064a10ce28d874503250fb637d8055178d0bae0e7936724e658b49ce92750fce2d6c01d83ed00ae0baa000c0010c6510c600091b2883b00043f441a5800206921f8c0010f6d0f4e00088bc85231f9c14843b7839e2d2459e436b8a3e13da178d79514ca063c53582f114cd097612e8a5886d34b3c95c42a7a1ce3f34153907c866740dc4c541a393b23e4c99b8b9f13a64edc43b88a9033a4e2a093cbd513c228fc5cd8b2f0f2625040ce97c280ab1a6c0038695064a015437587110f4a068c73588df0e460c4c37e957905de5c6409384232a320ccc5ed9319069f385cb8143338b2a4c3c12f41278ca21e942138007064a108c09341a38d36109c0038695064a015446f86fd2af219443d282630606068c01d968928120d0a0d1c4230e460bbca8c8c852be24c62085d0852b91015634d86510f4a109c0038695064a042c92483f700aa1ddc24e8745128a049c125972b2499049e003803b2d12366402b834280ab042c3a287250e42109c003869b061a49243bb87a50d2a0c947358127010e4eecb16818f250a0154a044127831e1a7434d87a5000e1a54192810b0e8a0fdc39287771cd60c34125859528ca49d4093419fa6de510a093d249093a1c8c3d284271cca108c4bc8eff0a8a4f6c076891d214d042e34d86950f4a001c192851b0ca20fec9b340f58e862d8202ac4c3007636648e8807d00aa035c59b94d480f73a1c752846d1c5101be24e82ef058624bcae2402d934224ba001c5891af25c1a000c0010872000a000c0011ab5000e0008d5b01ea000c037807b024e042c6f6841d00de0fa4016410b824e01ec085819f0346377c6a6907b1969068e1a783ab024e01ec07a806f0a320e64446802d1b8e0ccc1fe8df6805b0e6401685150a2e068c22988f71092214c43c87c3229610ca0d1cdbf06661e1a0cfc12700f603d46768cdf033e320a093c07b01ea000c28b812719c6068c676412780f6042c07a80030a2e049c6a38d4d03470eac241839915b9049e0018127034643ec6b541a380f603d400181150346553c63387f5073220a46f68d31191e0da4bda8d0683470aac14f8c8a80f7042c093851700f6068c1a78d3b1b2e0dac6c7848321f6323c2228cfd276234841648aac86d701ec0d18d9b199e15840858d3b06d601ec0d18c9a86d70aac08484572845042e085843086d30d3c1d581270cda120c87d84d30882006c08992e1268e0e0a0d1c06f024e00fc0c1c3a52681042e07a8003021637b467181830006375c0cf8caa8307000c655800300de0da400188f718de212414e82a50ff634a48fc8c7f058e50dc681410b824e146428b834f021637d465a846d0306377c24190fb17b2044c20a8830830733b40c1887d109e0fc2085c127069e1bf407a81a306d6067c658845302150dae07a83990ec9068e1d58483098903d60d18c2701ea000c00081511b55068e1b58003000201bc09385150346351c6118d3f069e0fa46a58d41029a32441fe819b08da353c6a2887b2d79068e613800101ea327c1db800106d603d466a806f02e21fdc42883d308da068a1e9c36b13ce0eda07ac0f500dd066e1e2819a876f000c000806f1bda36d462183ab0bc90dae093807b06d6507c44f436b800201bc0938c3307a630b203dc003024e364c2bc807a833f116c96688f680f7000c000806f1b560edc6c9400386d6067c01b846700060e5c22f4003800612cc60e40038a5612cc235819f06d6119c09385170a2615b40018c43096a308c32b807b0d9e393c44984b6896b12d4001c19f06d6119c1cb8002896b14ac259846b024e310c1d68b76896712d42598ced0a57067c1b58467006e145c2898568896b01bc1f484b300de067c1b58467006e000c1ca8dcb19320ff46ff44b388d601bc01d902488d70004235838706d60e546da85170a265d1c4918afc88d7067c1b58467006e117e28b85132f8e12d21b5c00100de10c41b540f581ea4ed2218cd5700de0f4c093419f800201bc093819f1936327c1e9c579076f0e8ca8c436b87ee361a1a7c3fb00dd068e1fd8db0833f01bc07c81a300de10640cf96de8347068c60c839700de144c5e1819f87f6067a199d7ab10c65b120d1c001193e4ed4037410b824e145428b88f71092) (q (ReplayFast.packedGroup 6 0x19761cd88868c9b15ac15686d5283641e2321c03912050a2637c913d0512437c34285c48c7b301494943b18b120ec231bd4f9268d15a63a185688c6b10940734633826e558a30fc0072756169a308cf1f04e517feb5595de87b3574c4ec8a3485470bbc1ec82a286130c246ea45f9a10e05fc76d45f58c225fe470645e98d2e10a21d8c3b10915173e1f183ca8b7b00e470d45bb806e00d4abd45b5a35a5ada2c3d18924c9026e3768be6805f00bc04d81210132027c487409b83ae00bc3ec87db0f521fd404d94028b0b00bc08c8cca8a77044cad7452985262eb414b402d853a00b47bb42d9858a0b0c08682d9053512a61f1910c88bb08e4a50445381b214a21ecc2ad23150aa62c3877283d7072c31e417d84e6087c13840f18982497a000c00101e20fdc75c40f187e60fdc0788f4700023b94771845708a6511485b40f19e8e00041dd80fd27ca0f043939425216e03c40be87f511a20fdc772846f0e721a4476c89c3088a4c4c154417d856200d40f540f18e4e0fdc7744001877603f49f283c10e4e019c7a38097284a42dc1f983d90ad60f8c00090e521ae05fc6688e0480033d1c158802f047a38ac3fb87cb00023644a23846f21a500067a38e2b0fe6232c3f78855047a0ac42b5802f012e05fc0be8b6b1a9240c486985810b9612a49f1946323be03c432e92290c6a00043e743d987e60eeca1290b7012e3d1c7e68cf708de0eec1a2854107b2025c07e8a0726e2532a1ecd44507b111562b3823d1c090f6629d83bb01fa4f941e090b707e60f8c7a383d921b611bc2c243d99e8e00bc04b81090cc211742da823d05620f6422a817f16d616049f190d28b6b3f347e78f991f9207644a84585812e36247e5823d114514ee7a39445216e1c9c86e83f307c6439486b853b05623f4222fc02f02fe117a21fd1dd087e55522b4c7470a3515161238ce08a5b566c5ed452b82b20ef412540f5800e14ac8a480f50edd14ae003864d29ad147607c87548a33190c2a64209a6ce065410445158e8a1d2428d45138f463ccc0ca920889f346d44b340f58d6a17d42ff854901ea425a250c21b04e50ede3cc80c517950c2e0d397ca8357111498991f88217090469140e78b0a0912057c96b085102061f1841680d7039cad1405580aa01aa037d05d288501ae03783f7015d015608583f70846195c035806f0dfa2f6c37e86eb00aa109c177800724064d8c05b80a90dca2bba037c4231ff6192401d806b0102108c213806f00fa534a037c7a5084e0cec045803b000e01f4173917f076e39ac4ce86e91b5101ae040842307f60fdc08586510f4a109c003864900de00ec8e88d99017a0b9c491818f00a61d548bf81cf037e0c2c035816d0586307c55584a080df0fdc03780af8a26092a037c30502160fdc1fd83e90846020432b97190c9213e48f386510f4a109c003857b015e01bc28a86bb250a42440d981ab2eee4c7228ac0070ed60b3c28a822715f501be32887a50af65c6428c82530d761c1c77f806e8a3319443d28427000e15ec05791e7250a145446096d317b6480c49789548a2b001c3bb851d1cd513e63d286570ca20fdc040857b07d2042c211971904a21aec383849d1431128649784a08103195c04086c109f20c0c72c44f9810202e405586c10cae108c1fb810b093a13e437e85eb1ff6493227cc0810d82195c3d2870906060206131823f0cae108c1f4841b07ee042c32887a5010215ec35d87090e0e127417789230815020632b842307ee042c27c85150dd21bf40404515924641b4577933089f319243d287850cae01541fb82630846042c103853d301613e202dc05b2741144e211865702160fdc27ccffb01a3056424e924c8103195c32c870900aa020432487850a36130408583f7049647f401d84f904c614bca0682bb07ee092c213807d29660fec20d83e90176144c5a8926321ee0342289ca91144e4d2a27cc4271b32014c94244b78f322f2a259c797281d0d3e89a81db20cd0c9641082c28363006c402410b8f4a0fdc1fd841b084606c427c82ef096e006c08586fd09824e2450a8c1f2901042e1a783f707f6106c21181b109f212dc00d85e52b3619443d280070c6212cc289810b0d3e0c9446f85190afa0df46bc8873167d042e1fb83fb08360fa421181b109f212dc00d86eb2b36144c02a87a509661aacb93837d2cf64bdca6c82ef021512de2f286510f4a18c425b8cbb070215f428a870700aa5c9c28cc2ef0d9e0a7475192dd2902464c03d929d291e54fa28ac4c106fd13e6211841b2b360fdc1259569294e130428a41b18846106cacd83f7093a06c412595690a2906c621185e503610d3e211841b09f106c61778519093a108c20d959b07ee001c0d8851300aa0d3c9b14519893a108c20d959b07ee109c0d88513272e57ca28bc6490a35145672c977f0495144e37d9569049506c6211841b2b361e940038fa50b5e16d432295692e0e06c46bc824b106616a4395967889f3195c7d244f789ee0e5c1ca8eae89ef45341cd8e8c89a727cc71d44b78eee1afc50b44b5a84a1c32259c7850cda1884b14449b80a6105a0e3d01329a245120dec1c725b506c60d881a9083606f2244c02b204511ae6b98e9c88a700d4229445f944a1f14a2344539b061fdc3ee87ef10f20ac4473953309f2472221cc49b082a09aa219c5cb2269) (ReplayFast.packedGroup 6 0xf3e2898a1115ee13f41e78ad48a272b542bb85130a71167612a82310e42146a2bbc01d137e2b5449a8b1515ee13ec93645398a722c52289c51316122b541e784ef15ed144e00e851304e514e657b8b0d09f64cda283c6030a12141a15fc275057d14ae4e8826520bd14060b48e8e89a3022caf144bd9c1e38e411e8e7e8137051c0a6825311de1d4494a853f0bba026a257c00708c1126e1e4852a892b15e46d2447f8f7211ee85784671e8d01fe155807e88df0abc1568f2888c302a46d4445592c63c12208c6450ca5103e12280e725590d1e9a88244854717642ee85a885035ad48da83792655099e2d885b68443086c122413b81fa04ec3b886ff0e02195c21482a306161e843b6828104424bf493142218276195c1e086ff0de60a045c080fd0e0210a411083470b164b3cb23818f080a08d4206826712462bba140c0fd02761dc437f87010cae10a415192a704421bcc3d083c109da0fe41f28511082e3b5c2c4938f05010fbe86290ae85031c043798281068e4b3c9859547031d0d1eb4a8aab1eee3e0a140c65712fe03f403e86cf05325e34555828085470c2c953847b11720f9476b841685033ddc22a83ee84cf3e248ba900f13964502110c13b0e021bcc162413b81fa04ec18284610cae01f4110869f2b9a30bcb4a92a704e209cc12f82bb04362082110c13b060a0b1209dc65701fa10a4230897f2a9601f41e0800705021bec2b882e90cd60d1cae68c2f2b2e1d0c39280f9116a5a5409d892312f25fa411a82670fae3e141108fed1ede25a42b391431829099e555958504ce28b4515873f14610a0632b80fd12fe01f41e0846f05020bbc181814b052e0a8c4978f8304ce13b4491920f08090a8e1778429081a103c2088923005a099a140c46f0cae03f421484612a9601f400392a705025e94933870b0a7a15bc3c48d532efe105c1e683e507b611eca2d92630546271c5b88b7316de28845ba81c30f361342237c0fd0cae11844bf807d078255dc7c78b81124630a4223814b116d118624e86f90e0a0b147bb966e88ab42dc7e1907719a226321d3c6bd0b5e4652001c3a70005100e23084ae825714f42a486bd01ed00d67a3812b006a3ae2153c0fd00f90206003808108510a8e15182a6870b0e0425e838487d71b042f543d18c461884ad043718df25bca18acb33165e5fcc59142cb82c24e9a164c51b120a0baa13ec4ed02fe48820cdc23d1de904a62b38f4e823b2fac353402f877600ba071c7852e8500be07e80e3005e00f48d385410aee50940a2814b02a20ea48ea878100a6047414e82c305fe2d6cacc849507e60c541f183f72212357478a95b0823b0ea4017815101c650941f98c21152a24bc6ac813d22dd038e1f9802f007a469c1819425060a150403e8297125e0c140a88c21152900be01e8577284a00bc1f983f7059500be1f980ed284a3ddc16283c1005e40dc01e91a70a7e14f42bb8b65023a04a488f90b101c63f7a094c73908de2dd2071c0ed006a509401e8577234e156401786cf023a0b147bb88e90252038c3f7911127ca40f40d582c9210d04768948fe507e60f8c1fb9123221a359c77d402f87ee50941e082c51eee2a7c46280ed007a469c2a0857704fa47549f28043029a250c08e89af033609141b885391fca4234083802e86e3509416280ed007a15dc1e08371224a3a4485a4371a84a0f041628f77153e231407683711d2200021b8d425058a03b41e08fe1216640fc8d28c3122261fbca5181ab0ff6440c67c908884fb08b466886d32c9504761628f7701da2c6458d827d21fa2c7c77d91291fca047422a89fb221a0fac0c9411d823a14048949123224e3f941f5859d0b42100c886853727c50b2e890912901da064c461846f140d038e0718d82833708d423f8ef71d763be4122864b0cc6126c165847f1dee3bac76e82110fee21443f887af06e23bcc3f7885507a237640768eeb029a0494778819b1c6a3bb21e8ceeb00723be42b092530b4a3bb431880fd01da2d4c77a83e52ae63bbc20389030b9647341e892811df6131c86c449b88fe3bdc76e8ebb0ac2126c779941f1df60ab45db87f311960fcc77a873923720f8c77746638afa160476482512615126e23f8ebb284a3bdc76e86d9093a3bec386849b29fd192e1dd83872c4a3baa23fc3c707df03f476e866308fe3bcc32b85c504e609c41f7864b00ae162ca4196470489192eb4a932e87df3aec1e08eeb07123bb43259597048a15c412883ee88ff0f04775866301da0b2c1f68efb08e22a521f6c3ed08fd198e331814d028e0b1459c83ed0b89198e162857101da3bcc14e83c11dd6119c75d952307823bac1c48eed0cae565a326c6f50e92510224dc29d1dee3aeca058eeb09363b7433e849d0e1a376457b449b88c20fcc77a42c9902a1fec1648c7100160292227c70d078205621f7cefb1dba1b5476482ad0936383c83c80490fea4ffc414839726fa0bec7758edb058e0fbc8fc83f308c2113c786449b893a3bec76e86d5055a2a7c386856b0cc61fd4468849b0d1e1194326449b9df6198424d8ef08cc7553c326c3c11dd5126e77d86631db65a548fc43efa0f219343f785330cc21fec9dc83ef1de10a86076960505560a847d943dd80b2126a06ac42907ba105a040c0d501011a160ac80072f9a00ec6d4466781da562c84283951e05)))) (q (q (ReplayFast.packedGroup 6 0x1fe4aa780f107920d340d68ea3006e1f7c090810101fa43eca59847900161c2c0828ff9202e15fc1c58714820b1f7c01b8121020203c407e83c921be019c0828103001620ac26b801d0d2e05340a888ef0dae02fc6cc872b05f251ec4d18a0d0396107207ec0f10fbe001422d84670ff23f6c88783c92aa2444a078c0370fbe0484080800b001a0014238870b0ff21f341a68747250611c439f81ad22521d2407891e10d2e03f211cc4d50ee503f623881ad225208e411a89c30cf200dc07e872d09ae14ec789833b20e51cb62228483035a44a4297803b0daa1cb2078c9c3098e1114241867908e206b4894834d02ba406c7ff9755200a5adc42a88492ec20e2c80f80f106c91d264e1873f08e22acc9a9901b1d8a135c01d852e8e8f1fe43ef80050e7e00dc22d84710f860d345288e4b201a11142418fff184a47aa39fc46708e2553c80a472d888a11e42b28f0b1e2e0e2c2bf92a306dd1caea59847921f60d347e78fc71f8a1caa393ce410732402a2afc03700e2391c720855f296643ec23c87271c791cae2af87278afe1c561b787ab10925d82385c46d00091a160e792870d0907ae062861503d51c261e386528e0f0fa420b43d18ca23c521d9c3d110d5065e57a8b0b0e122c1c00e89bd032e2c4c38a83b3015a0f3a1d9c19716262b4c3848b070e0e283c5858af5076602d460082ef153a1a24a5f43b38e0e283c8bf8ac30e122c1c00e89bd1616072c0e78af515c612ac6e1939f15fe5e4454e4197803a1c1c5078273032e0f3c07c95d0832f1c1c507801d04e609c49bb8ac3039e4a1c57a8b0b0e122c1c27786cf095a065c50d8aff05de2ac447a88cd0d0a0ecc2f28a7a8e131c1c507816d0a165e62383cb0b15ea13f499b8ad28a2713fc2894701893a056220ec0eb232e107237fd27f16d91ad6b8f8ab328063dca04ac571012a2c8435a43d185260f44542428f8a9e0a3c11946e18dc24a5c3e946f396d24eea378c14b23a201f40bc8b288ddb177455e46e58986492a36fc19928110f4e38b91fd25321abc13a882f07a51b5632b86528d77159cb0a46b58df24d1c61c46ab86fa0dfc2a496c88d53501cb4d440f8b1609c41398251081d1a5e25f84448d271c5ca5d462fa43e3b3a310c62f0c4227145fe8bab30022f7a348caed22722812347ca7709da4cdc535468d883629ba335c21d0fce039a0f8c00703e2344c2749727268e151c182894b249114665be84288317062c0e78157000e1184a82450d8db20f3a0c5c079039e49040c58079039e482c0aa431b9b6e0b0a169c00712bd09ee00e82d313660b4c0e7831b2586025c0b5827b05fe0c1417783cf15a21e5cad184b300d622ac05f888911da1dec552956b072628da169c1cf06364e74276827b05fe0c14177801d29f626ec1e781cf273a13b4a7d92c3012e2abc0e48dc9107e23b440f879912da19f4161827505a606845e5431b84f60bbc00e831b239e0c6c335827b05fe0bbc0e48dc9107620b441f88ed2afe1464359896d0cfa3cac57995bd161e143416193e716091466abf8aae863719ac13d82ff060a0bbc552801d0d1a26ca104c01d04e61e8c28c9799041258b40c9831b25091a363598387039e2b443cb93eb21c2072c45582df11da1b7c33e8acb1d4e2b5c28687a30a3224141618acf0e762d6c2778097017e1482338c41b159119ae18283ce84f70c14bc9412f84f604bc16946638ea22a12329c13b0b89192e1f9824a8c8b4eb48fe406f97b601ba320cbc907c118be5fb8bdd298e2ea2310cba517b2531c5f741bb83763bca21bc7a3086d182639283fb2951181e21196b08b5f15042d7427d812e09f22d2c72d1b4104ee1e3813a836f07640db41a78366069a1f6c1b31a55043e08785a487930f241f64195832a0992244c039091117ee07e9688836b19140da43198bf63ce2172c1b30631074e0d982e4837306e40e943d1884e0f42248c6710921180e0178601923a304a07dc7bf01f517de29e932c8bd7062442f45d9800e2e3a2e9c049102516de5b382728b630cfc9a445a9869a38da0f0c1e11c2915562aa89ea8b2f072c9654569800e36ba280c7a11c25066609b8198834f069c30444d389a6464a18cc1a70de10b960d3869283a706a40e941df85060b920d6c65100c75fa400e800702a24f2403181ad0982077c21483e7021639a413841df8bee18040ef41ad835a054418c8f4700c63ddc39393c9046a181c9e795b31f9e43044e590ea863318340a3814d02a200740d680610c0e183c2fe87a7000e5b3413882570da20c6491741df8cae27c20d6c0632239047645886a280c705442ba80630dea1d1c08e4063878a03f400383ed028e054403185750ca2077c37497e30ba610a428081ad0f0a146c16786ab0b2e1054477940d057514063078bc683bf03f40a8857527320472031c575003a018c2d881df0dea1ba432893f683bf018c00e85b100ae15d42d440638b6e15d402b815103be553428088b10dd215a4320801d279201f407880630dea181c21483f91d360f9c0d980db08121394be891d88b6f015c2ba860f0b51077e0ef85490b5e082a0b8d46d02e1168e7ea85a31fc116c602b87430e8e238431780070aea05449a685af8a9e19bc96345a98d4e52d435145a5891e4204b414577a89614e68da824a879f0f3c586451390ee4edc0ce89651151) (ReplayFast.packedGroup 6 0x741f984c30852130422283f70d1604341ee813501aa45fc8c49265060a0c0c542413589ca138c93c8305239503561f1801d098610a434580d5060620c4838831c81ab1a2c00e84c308520f741f184c102a649e406a899f036a105a06ac01d085204d44888417114a15241628632809f0074261842907ba49e4260853d0ae60d7c027891101aa150a1eec3e3098205441df83c1122214f420b83dd11491a2e00e868b098610a406d92768ad715ac35d468b803a06cc98783bb007a1e0233cc78b153509ce00f80131926087413944b582b20f0425a4669a06e48c2327c1ff1b1919368b784c5215d188600e94632f62477a1ebc23d07ad184659a80ec876b195c1da8610890b195c7304239942a212c24282388c231794384460b858a06aa25cc68327950c5618a89fa872f0e5caa9888f097117fe4b395c48beb182cb1e45c395e64cdc56545c18cc21a2a2d0c5a1079d16fe00e93988b7715cc2e145b5848a00649a8428f851e5c4c14c411da32204722c7cb2d107e23b44b6458ba1d639bc7e98cbf21a115d666886d92c9515c6a1d9763052515bea5690ca8abf247c7e843a585560a7c7a2425d874a0972044c393011114769578263252905e603e878123a205e2151c48903d908c6151823089b7177cc044497a8821a8c33484968627171c18941c1803a01ec39e85710382136c0ac92a71ff634e432b85b689b7070439e807b0daa0562250c02b23de3222226d03b2066113481c41c180f61cf492541178d2a05a4189407b8ae21bec32b807b09b6347a03dc6fb0cae171439e811700f60f1c9874117878e490203dc657003a1bec55d938504e609c42b892932b82097c10e85b7046a1cf42df9251053a55248258589070e04f4177859916be10645bc81171332070403d980522ca1884461851d266a560203dce0712d2157c03d8f23266a12848a2455f8c42269a08bd241261e55c40038f0705ce045a29dc6dd11e6372228ece711faa29d48194513847e163a26dcabb16421a8a250cf9d0fee1f0453a91eb208912462fa8f46891f07240e289aa891b16ec78e445f97a62e749588a42884b0b8c15d441da6ce197a208c73d02b1103e084845e816702cc21442618ade098429f840f2612006432b82331271103e2b78251048a0fec3aa42618b161c942b7853f16ca413c2e2875507f61094207410584c20412192c325060d0f262c484272e3217fc942438d800e1adc28f428d851a25d21b8c275256a2e2a1b7c4a527d50cf609c922c85f3144c9034289878a1a12133c01d13a9097624186aa83c71c0c3d341b98b0220920d1ca0315be2b1c57390932e51062637e890c827b25bc6914127934626ec27f89c0824329cc26d9536820b4e6482987552f4a127427682c51eee1f1a031c00701e603f408282732efa018c342410581fa03cc30840fd8a1e1472079c0f90ca25c92078c4a12d55025603b807907a902360468093082d01b6a0c812700da068c8c68a2e80e304cc08b400d83665dda005d1ed100e46d45fa91c4800b1f7c0028037279a0034233800b0ff203c2005c00b0fbe00142388037279a003484681210202116c38587f90792025403883c9035a52cc87d8479006e553c1a68ea31f7e3e5c7db838b254647d204ac3c90202025433694b321be06e424280f31f7a554485140f389aa135c0a6815111de0974871853d0c9902561e48071a13a55447dc400b8fbe00142388037279a003484681210202002c22d84670e161fe43e18071012a426472e94f3213a1be41e18b42812b1f0c3fc80370fbe4f34385800508ce116c090800b02020034238908d00e219b4a5980f121f61214082809506e20a2432f800704cd03c6aa78fba80e3427c72f909b0cda52cc86f90fb090a42541c68fbd2a7e3224851902906e215c437c92930e4651c2006c0370fbe048408080f1001a1fe4002845b01e601c407e90fb00161f0c0828697051103f6aa7900880e30034078866f006e1f7c090810100e252cc86f848509aa03f409e809506e215c4a38413d8f861fe43ef800508b600dc090800b020203c4079800d00e243ec08240fd8f861fe43ef800508b600dc090800b020203c4079800d00e243ec1a680fd020b0d34aa78a790abd01c600680f301e200dc3ef81210202002c002845b0ff21f0c41587bb00e2205c082954f100e19bc7208fcb1fea319480583710df2065466b4105869a03f4aa787270abd01c61a682c700e203f4aa78e411f3e50dc80540fd812a15c46d2824a80e30b1c16b954f1c823f2c03882fb070e0e643678b43201500363ef800508b6119c3fc800d2a9e401a006c0f301e200dc3ef81210202003400287f921be131ca59846701fa5d0426a954f2002041415c8158820b390c337834d254a329424790130aca5adc42a884911f60e1c26984110ae249742e040fd869a553c79140f381e200dc3ef81210202002c006800508ce1c2c3fc87cd01fa041488b90df296619bc26a80f3031204f4b1b86bf2931062655993531d8104f6b1b961f0aea1d2c327833c81e752cc01d80f300ae17ecb4240f3a96603cc01d974121be131c33781e32a9e40047d090110b0204f49d180592d96008c4928b69262504f623c86bf091a52647fb8f75202616d41b740f381e600ec2b89025027a4e949d182b9195a1b1c24892a7011653ac0c493ba820b)) (q (ReplayFast.packedGroup 6 0x73c01e817b0ca2109c3188423004a01f405e811d0122143c28581870836029c3d2865722fe113c1f983e502e2536401a8ea31eaa3c648cf8edf25ae031a0b8c07d230e051e4888804814f051c213807d039e00f4353864d230e270c70582970cc61524339826a8123108c08e80bd084e01f48e881cf007a0244594816b014d024620d8001039e00f4328818d26e210140b5809106920f842a78299230e22c49c3411d817a127401e8171023a00047a482dc823b00f401280bd093a0b7428584ed02e2047449a81cf01764b0c213807d0002106c71884430982244c54f8cc3286905c601e8025017a127408e8935039e02ec9618147084e01f4a6c86a709825c6c131841b0641047658e957f162d02f68578bb315dd029e89d82a0807b047405e80a701fa05c482b80bd039e00f498984c5125505c605e80a7023a059e598831f090d055eb509760823b00941e2818b004902f605e80fd878a062a05ed17f0f4a109c03e80a7031e001c32b861d10420aea01ec0a7000e194402b86d12e32095ca5a80bd028e23bc2d38b0302da00f40ab87a5031e195c07e976f066604741054157800e015c053971904ae02f40a385a700f2009424e969b000e015c053971904ae02f40a385a700f2009447794b520ae05b40b384c5088e106c70540bd839e029c0ab85830cae5d5c2c98e5902e2415c0c580bc82e3073c05381570cae5d5c2c98e592d46160c4038bb302e2062c7fd4171a15e194476184a32b61029e0b880a7039e194421382631ff64844985824528f6151c95740a782e2015c00382632616502429e8547258e0a1403c80a707a905c61448685084e073c90882c50576084c213905a829b033496e409b908a1a42012c00d017a195c04d8025026e5f8cbfd80cd005e1944109830e804b003405e8657013608d4328822d004a00f478a97190c92196412983a9089e248c0b8814d11de1ae437682e511620b0c3088aaa82e31b3c3288ea32c9618c40b843a9801a19441168f15046a5c641298659007a004432b809b019a01841d488ef07a20c3a116c22d001a19443248f15005e02f432b809b046a0f74200830b0dda22c2200c6cf084e58644cd86511d46592c318852f02e30c3c0b843dd884e5864328800d1e2a00bc32b809b046a03341d4852f061d0f4615d895b083623aa0b8c0ed1f5a05c42d1430fac6e592c1ca838f08aa4d6c898422d801a194432c86572c96026c213822d0da60b147bb8a9f20ca106c68d400d87ee003405e8657013604dcbf180cd2ff6084c836400d846a109c0068265a3a24eea006c1cf07a2109c04b809b00ce003413282a100aa03345a787ff153e12c403542658a52059cbbb400d839e0f4415d82c50cde09943bb93c7001a2d6a132c09b0cae015416982c5057619441e890590ca209940e7803b000e107c9a38cad07ba0e5482e8147010e131495f8439061d0f76076938108b645b21e8c2350076109c8dd808b013602f4003846100aa100410983a980c20b9415d40bd80ae366411a842707a2015c12891d1290d026e11a8651085a02f47fd809b26dd02f611a842d084e00ec328806723a236642f280bd26de014c1ee96930e0e14fca8c842700aa54b41d4444faefe106c72c84c1294d10b63288cd08803001c2978da887bb109c03e8b3c877f180c07643b19d7a0e5471243a9879e2b64563980713690d7e155845c8137022cb498427000e1954b8c809b084e092c93c84012f32134204dc03b067636a424d809a86bb001c173431f94da29ac9aa8a76862326cc99b89ba85a73ec499841c3895a2a22066c0cd15ca070c0e781e51255070ea2882ef1406070c0ac81e5893a4cc20e1cac7019a2b9417781b52b062ae48eb827502c2109c4da9669107620b418887130d9604dcb2b8958836b45bc9984155a36a0e0c2c891fc82a75224971809d0bce47da09ad4dd22dd04ce0e181c9145d043e977922881cf3a24af383992259035610881e52e3e00c478040d38ac24ff2063cee71e6a3b82058c13d02b1020614b831f2841013e063801d24ee013c1d4803d00fa10a43168080809f013c18282ef0162034c24e86fd1761034e00e9277018e02c41f98155110a10a41f183f70eae043c064caef282d031e5e384c3003a0eec920815502660fdc073827106ba034a027c04f098605641698fe8809f12d400e83e3085202c4064804f283e0f72027c4c1009e0fcc05883e3093a0fdc1fa815324f246241d8810f0916139406a80c70d3a04b6150966e81ab0b048c3850101a9013e058801d07e610a41f180c9098212741fb83f5069a001c20b87790c4a18a4a2d919d009e19f4a0f812d02a649e4273918924c6065c06a85c3026a21fc441889511563df45068afd161e4b64582413588ee04d408f8a08826b11dc239811f085a282a06aca9913fa2a6c54b8a9527062a82027c3f3003a0f8c21480b10192105c3bc84c1000e013c1ee867b24f213a440840c989820fcc0038cbd007a0efca0f83c114e2150433440b184ea0fcc003868b01625e5c06a844f05de04f41828917150a2f248fc85490a8245fcbad80c916fe065c5799263266e574c91594cd1ea62e0a06ad797021a205ca22815881631a2c08683f3003a001c26084c3088a10a41f180d50e7a125437486f50af219bca2281532cca18cc21081352c2e02c418e40d587c6) (q (ReplayFast.packedGroup 6 0x5fcc03384fb2e0628e209dc1390392248c1b1813b05de0ce44bb97f31086019c43a97032652287209dc6bf00aa1e94387813b02b103ce07986570d7e4b2472c864905de237c8c687232bda429c2778a3c831707240668339108621d499481c31695061e5df8bbd178a2ee20bfc49d0d89051e2b0855b1fc5048e25690a6823b109c036410983962e6a083c7670a75032e49a8bc681630bbc93a40a3803a00fc12c8257003a3b2c09e80070c1a17f40488595100e002c24582868123194474d404b8ca200746918ecb048200fcb558428807f1944138400f979e3652001c00307ea3f8a001c00f1fba00bc71c803f1fb6012c1c8839b07ee3f5c0428ebb20d60f8c1f986cf00063f647ef84070896518c43481c111a217047f2404b87e600fc7ed804b012203b4084800f1fba11440178e39005215e47ef95191d762e1409183e30fb228947ec409187e6012c00780911fb900fe01f80ec81233f942f1811d1fbd00fe0078fdd009600fc0488fe508d20fcc1fb8fdf03262e1405140918cda032c2bc95191d76003c7ee802f1c7213b4231817f0326024451c888b07361624042403f809603b4083803f26823f5c0588085001e3f742ad802f1c7203b40148b591f860fcc7ef83910096178c7f2878d0eaa471c39c865d17ae3ecc7cd96ed18fd04763aa8402820f3aec7eb83f31fbe003c7ee802f1c720e44025846302fe064c51c40b18096003c7ee802f1c723f5c1c881c11fca03b41fb8ebb0162032e1f98fde8163178c276873902fe1d540c98a4480970fcc1d1802f1c723f5c025833f1fbe0fdc75d835b004e0ee40078fdd000e03b40c98b850122118c2e789311fb249042e5811d1fb6028c7f2866d059e07c482584408147178c33e87390eaa294a007c00f07ee3aea007c3f51fc60f8c7ec83f31fbe00bc71c8027012e03b45c2800f01463f6c3ec810908ae048a007cfe31fb23aec0589463001e101c04283bd003a5c32058c0cb1d763f640418fe3004e21b4432885510ce202c42b88c70162041c7d9844508f2120c7eb9429010a0ef42b9873d2cfe3f940088563028e138430541479fc63aeca418c2f1f520914213843e819701240258f9b193a3f5a058cfd906821ec40ec81dd0a6a3e6c7d98c9d088a3f5c23c942728520e1c0b18084801f172c04183410ab6009ca3196b7080e131c12e89c31fae3ecc025857f03ba041c00785b10fd611e432d40a38b96020c1a0802710aa2034a3196b71fb6101c263825d13863f5c7d9804b03ba57d2048c0ed1d763f7c033849d012202c478a824504f902460768fdf08c612742a785c9170a064c75d802700ce17742ea85df1fb210141a0809101463e6c0ec8049023a3f6c06582470452089c0a38fd7074628e41cd808520d608c40ac41478722200491840cb9d76009c7ef8193170a17542ef840501da3f64231809101963f5c1c88a3908463382065c5470746032c11b8380819714fca5e40a381da3aec01384630bbe3f64b518091810608d411180a3081e1ecc3e48fdb053a1f6c90f8123020e3eca045cd671ce902160638e7d010a025c0a390b3027a4494b198fe10116447c04890f919a61fe41f281712215031e0428147216604f48928fe1012243e407681512232119c9f8408b81da13b40a390b3027a4494042809121f200cc2b2809722d211b48a888530fbe58cc9fd877e810b3bdc1f4808507ee43e2042cfe101da031c0a390b3027a4494042808b07f6447c5a98fe0810b0fec076911f20c2051c859813d224a442c6ba803708da240c424884d10aa232ca359449099a132c9c091af010a15942e591c12ab208640ed86150e6e032c8d0843111ba234c43a9217105a4ca412793f30cca06da0b8c56510a621b44678c45070e18820a3c1711dee051c04890f901da3f84b1982ab2aae447c1f283d7221505c61fd911f01da024487c846d030d051e04890f901da051c88c8467224a0fe41fe8ef722d205c40028853290a3f820b8c09121f201fc7f04147a24a1944076809121f200dc00e849d07f20f9c1fe911f22163bdc8b4819308da051c0b88429080e06b477f818b0fbe001409182af0202042489390fb2225062e041885310da5e14aad4187812243e40768c8d1fc105c652089a50c7223744578dd5147d051e1fc80ed223e024487c8037070e0f141d588f91cfa52dc881409181220fdc1f9911f1dee0f8c8858d671fc104760418109272a2032077c25304362792048c3f52249022e14e96331fc208d4076958b05560ac40e990b3224e19bc045956501dd022e11a82ab2166024481f82b1224e0a741fb808b21f1024616b948c8117178c1fd911f08da190c42487fb10f2022c12383e92216024473e804903ee07cc29982c713ae47e4889408bad26022ca90822f04de237ca5486a4818f0fdc87c83fb223e029e23694d0812308fc00e833b223e11b48df829d2b16074cbcc403d95c22b1ca0c9336806b00f401a80a700c2024405ec0550129029e04881cf026e54c2048c091004a00d401e895d05e1024601a81cf007a02440538061026e475ca1840a7839e109c0c392c3084e01f40128035007a0a4c14c81370c8a152402b920d04c60bc2048c42700fa00f43d2865722fe0244a6c8146812300f432b841b089e248c04892b5084e346a048c42700fa195c3d2917f007a05c4a6c82a0806b) (ReplayFast.packedGroup 6 0x158401c8009113221243fd813f053a0494076807f05620a947318e811cb604ec06f95f8801338e41fb8e7100720ff473f83e91cea172c1fd8e7b027e0a740c380171d020024076962d24e60a940ad400987fa39fc1f48e750b9638e41fb8e7100720fec73d8187002e3a0404595f1024604fc14e8085003a3994076807f21f60a9423694951cc639dc72d8ca91092044c26495f90ff6215472696b7058e0024052418781160fdc73883fb1cf604fc14e8e39010a007431881791cca03b403f82b1054a52547318e811cb621243fd813a82f30fec09f829d1c7203b4b16927305620a94740815b9cb619bc0e78c34827f38e41fd83f71cf639c45a980ec824b108c1c3808b010a38e42b0801d07ee39c4a8d88490ff6049414e807f01da398c15882a51d02396c09d81151cca39dc0bd90468277022c04294972bf2393416385810a8a07d2092cc671c7102e61fb95f0811702e404583b91ce201ec74083871c723e2c07640b981160f0c1dc83ad1c72398c09d80b8811738e4092808b1ce10496ba386571c7200e42b681c11d0204fc707815b0e0a398c156954f0fde1fdc3f9885510a2232c0ea8e7b07f239fc25e812482b704fc0e08e811c7239e4232815b18a2398a0adce0f1c7204f49f88e7e827f07047408e390cae04fc73c8465178e08d468882b101d904fe0e08e812e8e38e438283fb1cc639ec156923e824b049429b83590d0217c209dce711cf209e49a24125803a1ed473d83fb0852383c20383e528c639d2091ce7307ee5fb2089c13d097a277c9ae40fb84a209c206bc561271a2d14707408b87ee0fd41f983e31c1e39fc0458e7a8173070474040b1889e14e203ec651084e02c42bb91b50a92092c8b784c50c9a451403e901324be3e34155812522cd02c606b865122de13148ac40a988365ad2037c2f7079d016e1fd805a80bb15ec2ec405b8ca21d5402d8427084601bc03e805d00be3fec8e8803b000e0b9c3228d9900a6179402a8061084e01f43d186512c7652a49b3872301f619340c38e0080df017402d80a900de108c3288427295210749b387250382106c02a80b10496566c08980b90156048c5ed81410369048e24e824b2b36048c1068eff01bd048e09f82a100c217fa089c00729aa3994102920d29b214f496340b188465c2a02ec0b107ee0172058c0a908461e8c32884270076052c02f972302f1017e32887252951017602d865700aa0c1c3d1841b00de108c328805d0a7a58eca548725084e037c02f83810362272202fcbdb098a05240a78f4d09be0a4202ec05b00aa1e8c328963b1325016e054806f08461e8c3998427000e194414e869d0aa61a8434c951900be0bbc32b841b295210749b397190e461c9411a80ab0de2016c1a1805d263202c4269405d884e0174177849d029e157498c80b11fda5202058c6511d4618c415187f3119617bc98a405baa32001cacd805b0162061c418811326f102c65ed8135228d017e21186a12a32001c34e806f0ca25c6405c80ab29524d9c391830d0cae106c058824b2b36080c102801b00be061cb578bdb01af033432640b18bca3fec8ca40a980de02ecb8c406f88461944213862300aa098c091806f016e02a40e78c1b0f023fec20e815a815301bc05b80070ca202a4173852b0f46188c1fb87850d4252a420e93672c5a2d8c28980d680df048c32881c104c602c4177862307ee015420d8423084e3994379813b0c1252a420e93670e46144c59f930f248a097c8b791b500dd04ee21386f31cca53543d18307026e037c5ed959b11d6181c39085f6824702c4311826300aa106c211842702465354732818d2b3641a40c5813a831b048c05886510382054424e87a304c60bbc31183f700aa1e142118007031a182435084c5295210741a184830e46144cb4d948120b25dccbcd839926310636328826300aa188c2138307031a4a149b38436831b19443d18263084e39943118785036648149b3925712e9048e058826300aa108c0ca812304120c1ca3481d08247015405b80b1000e194405482e704c6095c12894a9083a048c2d580d781ae169a091c1fd0b4d02c60e082630c460fdc02a841b0846048c0ac824b093a566c0c6819501620a8415d85fe831b048c0ac824b084e5354732813b0eee062e3918187a1be4de209dc7a30a3651a44704123884e00d413240df958e037c57040f3826e03ca06fc0df026e03cc09140df860604ecabf918d09da037c328801d030e062c17f963b093a1e8c388851b0e461cd48e2841b0c5d062e3d186510a56192428d871f093a04dc0e7970300fa25d47fd916f031a0fb48e241878276463427680df0ca24d9a091c13b2afe463427680df0ca24d9c24e818709da1e8c328963b0a361c8c0918bae830f195cb3a413b85de033432b86c11cb2047624e961c81bf00f409b80df05de03ce01a926481bf04dc01e801d0f3e073419c957f001e210c24e88af2e06019c06f84a712ee106c0c340df807a04dcabf849d2e062b9c8c684f109da003c9d280df0bca4dc420d8bba801f01548c684ed01e6003c8c640f3a6e2506206fc139003a101c214879f093a033407980df12ee019cb818263023903ce00e89e3095a277206fc0df080e10a424e813b01e603348c684ed0ca212740c5836326ce4e8a09dc0df080e10a424e8ae7027204ec0668977231a))))) (q (q (q (ReplayFast.packedGroup 6 0xe1c065c1f9024a0bbc0b680cb037e0f3c0cb810703fa1742083c3cf15a20e8c0ad8a9b0f3a072408341fd896217340e582368197049406541bf832e168406585d082db04945e3806303f20bbc05d81fd093a04940e681cf22fe0c0c0fc953d15de5d6c49181390ae25c1420a81bf054e05b486f892e83fb45fcbb395c91e561c5ca408689273e2b44a5d84ed09ea4dc458241f9824a0bbc04881cf053a5a5c17f8305039a07f411a895d017624d4276850b07ca0fcc9d593d32586541412287a7167e05f41ff8413120a1cc428d82eb03f2065c8f883cf1f6257920fcc1f9010907f60928bc683f30b7cafb8395266a2f320fbca8926522e820d7c41b167504960e781f7060645fc3d2830507660154a3d81252482127437e892f2cdd04960fb805528f605b457881cf060645fc18287a5076604941f9806309da054432482ef130a0cbc7c781ae83ef07dc17f81250122143c0fe947b03f207dc092850b039e07f49e98b3f05de09ec961850b0a1e02441f9874f189a3c543088db7251907f61fd812483f30914131916b063655020fbc12503ee03ee32b83f301f641b40a88efe83ef04941fd8307024a143c35381cf28f64f4c9618af107e6049428584ed05de07e43088525026e490402c978303ed07e690f84430906106c76741f7839e423c24983830a9207e20d6c6590a2d049632b812504f60c1414e82ef035a127496e41adaf3205b49398193039e5c0c01d802f195e4134361916e824b064c0928151007600bca7081ac824b064c042979902d603b41778009248204940d6c05501f5049624e839907ee1964324953b1e065722048c5bf0121012e328804b178d03660fe95d3024a0b72048d237002f026c69180170ca204f43d3824124ee0364306862d01220a0440440179a46026c06c801701224f4405140d98ca249dc12096aa801704f40e7800b2c69031e00f94d8813748dc04d40a38ca2028c09e800b02b1026e32881cc8017348c32892770016090432888090399002e04d80c7038218342fe81ad027a5a541878017001618ac0fb409b827a183c30685fd0ca21e9c04d82310da20d2400b409b835a04f4342860f0482019c12190af0ca249dcaec824f1012072c06c84532666026c4594243a2de06b430780c70c1a04e424b40c7827a0b1409e8f77048619443848651035a04f438695b3018d09ce9388dd481473b2c5e3404b8146012a048c62d01b60242115c0031fa906462ce822a817b0bd42c740b5816a02f40ac41178f421d4a014c02908320ebc1d58159060604f41d68423051250ec08b80ed010a00240a38a2713da56a408f90851f823c0a08bc3ab075e056420c83a5261e0eb42118289022d00a620c83af07560e940ac930f075a108c1448029022f064493b875b0f421bac34d811702d21634138827328dd00a620c83af07560e941d6842305120e1c36780ed0012021401489ed089a5f140dc90f4874b201cbc692b68747260454d438985fe03ca14ac14f009d0616285895c82770a4ca498294804f065c8c79337108621043ea887511b20614013813b09f605e20c2caed09f62ba2013d61d093a4cdc27680670c2a4dfc9739623012e009c0c294ed1425061604184f12962276cb5b410f832e043c0da8a0d140a28040c292f0821f0e2456b813b15da043c97a4389871206cc5648ad1018a13fc4934389a5ea4c9c4218aeb2c9e056a1b5d445080901fe03f8fdf055642c203fcf711e4a01fc7a3412583920492157d63b055d0d662de8489091903ee06f8306803b007407d4007800e51f2048c01d01210d26003864e862300741884343803a346a09ac007026909ce00e8272822f001c08b433f803a123a147c007051d0c4e003831281e3007407841a3803a068a036c01d00d90cee00e92bc824f00740934063803a018a199c01d24210c7600e866a861f001c2d7430d803a146217bc0070b550b9e00e927a85bb00741ec417d803a05f2057c01d015d0b4600e85e8859f00741b5426d803a09b2157c00706850ab60038b628523001c9274289803a547a143c01d13d10a1600e928484fb001c1684271803a16da137c01d2175037600e80dc84d700744c74265800e3042130c0070f05097e00e831c84bb00747ab4259800e20ca127c01d136108de00e91d28463001cbc5422f803a480a116c0070c7d08a600395ac844f00748e84219800e343a106c007251d082600391b68407001c85041fd803a27620fbc007121107d6003872883e7001c35b41f1800e18620eec0070b8d075600e95e083a7001c21041d1800e0c320e6c01d0851070e00e89c68047001c01141b7803a26e20dac01d134506ce00e89b2836300744fb4195803a27720c6c01d1369062e00e89ee830f00744d34179803a26da0b8c01d1399056e00e89ba827f00744e7413b803a2702092c01d1351048e00e89f88227289c37f410b83821c3a06bc1c104c102967aa83a50abd022e7bc8be107120e547bd403f883e520201cc02f20d9005e00e803e8013005c738800907ea39fa004c0171ce20f8c73a80091c1e00e473d8d671c7100e600b83f31ce1005e71c8009002e12f40858a4a802f0024707808b010a035c3fc94d1002e39ec1fc83e51cfe05c473a401788da03b2004ce39001208d41fd83f71cf639c405380ec801300740bc8e6507ee39c404580851c72) (ReplayFast.packedGroup 6 0x28e91494c71fce305a04dc0290e19025604a94ec811b08f427b8ea92d663c3a041c6a711ae016c4cd873308460334041852d0495020e3288ea30c62557c0128e9f01160aac0f681bd0fe65dac8ac4073805223c42804071839a0f8c3ab402d805200b407a8bc7020a49da016c305005a00a491b82890ede130c964402d805216fc3aa84ed20a60fcc038849d098219d401680f505de0c0c2ed8611125e56aa016c5bf0052414c03887550f4213b4ae18bc724ee01cc81b82ef029e073406d802d0cf101ce0148705020901c62df80290eaa414cbd283030bb60bbc276892f0cf100a60e0807100e60734041809101d2026c34a869b0d3a03e43d087530e4a00a4157830d178e382493b408380e603dc038c09101361a5434d869d0f42077403886e90dfa22c416c87250106028c157808d04a24d42051c725093a0dd41bd837902aa21ac096408380e20774458809100e61a6c5e3824524ee036cb5594e30e0d01c6048809b0f421d4c0ee809100e603a404d86950d361a743d087250e460744038808301464d0400a8805088e225c34d869501364d0400a84472a320f8c06440a383a21c941ba82af16fa2f1c70481fc8107004c20c934080e302449248073178e0c0c93b807108120fa4704407183ba1e84392869d24920c0c43580e924821a6c0e88bed0cea01c404d80830f42028c08b875280e7026c32887a10ea6106c039805b0106046ca37801f022d046e04d865126ce1e8434d8695055a15f43a987250402108c039838d00b603a4041869d0d9e4d040098015100a046c0768331010a0024001846324460e6c679411b813619443d087530e4a016c13181fc80e71a5434d82010dd21c44458869d01f2130c37e849d00b619443d0811b234e004c00a880500e64d4413181e082371e8434a869b0402106c45887230dd21c4437e849d00b6194404d869d01f20654a37801f100a01ce78a8245054201ca074c0e9023622c404d8083098219d41df411b8d361a540e9820101d203de26181cc81d3028c04d963b01d1013e0a5804e81d351140e080e911be026c04180f7054e045ea788a468217065412240f78136020c0fa8675148d03a634e80a301361a5434d936701ed026e34a869b0f421d2c3a2809b00b608041c6851b11be22c435f8159005e03a4b8e81ba8137026c26186950d36042c0b4927682171a6c3a287a10a3607c446f851f0e960f940be85e081371d140e681dd1162237c0ac8745039a0774458869b0f42146c0f886bd11be1e2404d926b254e105c26d927681d3045c83680592be1026e3d0858d2abe5dfc16c408381d21a6c04187a10136146c34e88b101461af446f878902161a5407c8aab09da056415082cf02de589a08bc387142e41b2074c083013622c4051811681371a6c34a81d30136020c3d08faf0d2a1a6c0b48201032e2a240e9861301f21b3c399811b01b22bcc99b828701d2185ca61817326462e8497394890ab6172ca1688c90be1046e07c8187146249b4527410b8d3a2d540e180830f4202445b88faf24d9020e34e808316e21a740418b5501f228843918b6f038613cc936408381da03e406c810b105a20ec41a88af0e46020c0cb8af325e6099c519923c810703e4392810b106a21d441c87e30d3607442be87230e861d14399863100b607cc042811d130e26241338b9117522e9c5198a31049259cc6ce9121099e046c1e685cb01062c942ad85ef06d6098c8f1841b118e002421781f6823b042c416883b25da2bca085c7230e4a08b439187250e2603e4095811d021504ae5c88ba7025648048b08b82845b2fcc5cb93a906e2480208ec0f901b21c8c39287130d3a0bbc181811d032e2bcc3cd86b1108620ec457882d045a2884bac8b6e845b03643cd85270f3608b40958b8909e628aa116ca2d2eb22e52095c2cb2752293208ec7250d3a0c0ca1982ef0e8a1c8c07c867d00b604745c58b7117e62e5c52782770bf20ad208ec07b0e4a1a7418194330dfa0bbc39180f92c3a463409580850846429c1cd8009288a199a085c7770f420474085412b85ea1a6c34e80f90f421274255849f061204e411687790e4207440fa82590256287c177973a86135bd4511422d893a1a6c3d086bf045a146c32f862724ed0bd634e80f901221e84510933709da13ccb918b6e80a30e2c02842eb800643c216eced504550b6634d8312816f02dc2574289a46e1d62084c1c902110a06328841c84f70f1c36a426b8ca252a2121c6512605090611f9692846f4da418441a983520b620fec74326c107e6175851a837f11b41b641bd870e06f20d8c4b1096506563288ff0831706545e182151731048e09186e7178e108c0fc412385fe02440e781bf0586048c295805b0f4615349e9882082470c1417f82ef03fa048c09fcad1079e2a940d995d515ad048e0fe8123027e07e424e921b060a0bbca7d83cf15fa49bc587413f83fa07e4161869709da064c1fb8c1e824707e41618275093a486c18282ff05de048ca7d84ed122a09aa091c18b0362048c09f8551103a4e6a0fec1bf02921274161830505fe0bbc0e786590c9254a419d876b176a1cec2f58097017e58b425b84ed0a422b420dfc1f905860c1417f8bc724ee58c4a3d863504aa069cae887a682db05b40df8657178e0f0c37341bf878e05b60928e61178e1b9c05d8652820f)) (q (ReplayFast.packedGroup 6 0x212069c65700e6113c01a80670ca243a401690cf00020e2c01e4073816e195c20d865101a61c04039824b2b36395406f843c80e7034c32b864907e601cc38080b708361e94328812d007a4c5cb3780e3033e537c3608aab144e45f2069c00f01a6070e177802d0c925d9c05b95c9001e106c3d281250606036412e80d515a22b245008aa525821d743f08acf159a3cac35f91fa81ab0bbc016812504ba0c0cbb3841b2afe1e4c19b8aeb155e283441f8843018a250444488752d364c7c1318afd15165174491400f85de00b4563800f15c1034e24e802d016e195c32884f707c60fcc62c80d31b5a04949208bc081a7127432b96d315dd02de18280d5016e195c0dd802d01a6070c328901d1c923ff41c9822e8387195c3d2841b2b36242c125934107e659f2069c02d01aa02dc20d86510386566c069824a8387195c016803d01aa02dc3288e5507e6194451384491c91035605b86570ca200d4182844f005a00f442e80d3944e0fcc80c40b7853a195c32880d300ce00d4182844f004a06ec491802d007a03543fa8829037e02dc00040d580aa1944b8f81e701aa45dca0f856a837f106c36782fb05fa0b1cb0e973104c60d9a069c65701a606fc17781bb005a4c5a0dfc02d037e5d9a069c41b0cae1ccc0df80d3045e0bbc0ac865100aa564436784c10386289c0e383f306a645e47568d2722b9071e32880b11ca9070e3289265025a550c1f98e54837f195c0dec30503771274b468aee81a7194402a9591053a195c20d86cf0c624b740dd81bd0dfa00248748e6d0726034c9a090cf0afa00441c241bd8ca20154ac8863128ae45dcacd80d30b0241420ddc65725ba194420d87a5060a067e485800921d20e4c867419582e6065457583b715a106563cb918d277e0314564412b893a52e41e793a509625d7207bc12b01ee456a0bdc22b1fb6594c0764173836646340ad416b80aa194498240c180aa567a036c0550ca20ec42a5406b818203aa02dc05502d6248202ac42300da016c0a88ffb042601b4033805b02a2003424e8055012e093c03595d880b7016c0368423006b049401a405b80da108c02a83650bca016c01c803c80db195c036414382864712064c17322e1022681a80891f3501b621180c907ee01b409282ef00b6539a064c06d093a0bbc96e83fb07ee46c4036812500b6289a036c055084605ec1fb824b0cae01b4328971904a20324066819f032a5de20cfc0f320ad06561fb824b032a01b2064c17b02b20fdc125971904a2195c036849d0192259c0cad7d7100d0326328819e80db05ec0ac805b032a0fdc32b8423083601b4064824a832b05ec32886312e320fdc32b84230836092c1ac80cd2b3609447298e551c420d7c53c417b87ee05ec0ca842301990656125972b030f195c77f417b87ee098c11a824b2e560654323865503824c240c3817b003638c411c83ee832b092cb95823500b619440dd857b032906ee125972b12ce098c02d9347040e108c06f41958c62162c5f58604830f3d240bdc0091eee3f0c854937b0cae253a0b9d1551d4a32fc807416f8ca218c40e3816f1a2210cc13f416f92363faa0b5c17707ca06520abc7852dfd055625e839b2c6d05360e580c52a8a0e4c1c79332825b049408e920b0b0d04ae1cd838f1d29047609292648237004c9a041178b96159c8ef97ad119e1fe41088000820b13540d640f79d560e448b840f5a4ee2f1c128980e80eb24bc7bb80f505b60a7403a921f13861cbc0d680aa80eb24bc07a91c500e903d67bb829d23f2423c03a40ab978e551c93b4075925e3ddc14e80ab01ea02ac2d98f7706063874016809100ea03b44978f77053a0fcc0ae80f70aad01d6497829d00e903de0bd917f020e3e54080829281eb00b427680f524e658b418181cf0cc503d6276926306062f2203ac51107ca01d2055c5b31ab2379c048916f015603d48c6908a81eb13b43aa9251132902ae2d98bf91bf63562019c3e707d2334400083e5006600041f183e71d460fa4a3081bf1e8d00ceb128fcc800b03d40068001069a19447518009054e00cc2d48853000a534467b40339e8e0d3423d8f49092211b487d856e800b3d1c00482a70002003401980f5000a0a7405593e9089e5ad42a4829711ae461a055c7cd0fbe15bc733846d27f64d4a02cc41b0ca20034000834d080a01647a3403380664f5a02cc651001a03d40008037020a01640558157109a232c07b96251fa103de1a686511d4618c431d91df0a62457c86a40598002002402c9075089e03da082c6510c6253447e891c11f9103de1c08591069a11ec87f8e310a2a4d1a055c037069a194475186311cce3f14a6880ab016e467c08f83d6816f42f487440aba1aa0e2c86340a7a3be25cc8cf8585118d003607a8001069a002401d85fb015600d402a805b08460fec00680b7093a3d1c0a68fc5014e15ba05bc34d219200f2055c009007617ec05580bb016e0f142978ffb039a05ac13640ab87d2002401d85fb015607343ab927681570fa400480f5078a02acbde80f9047e03da07cc47b000103de8568001069a024475180ab00125ef411a838700020d4442491af24ee091c0ed9054815702ac5e340f5801209ec00483c71ff6236c2f280530cae07342e283e90e0e5a54120825e800342a4000800881d30a74afc406b80d60f3a064d04312cd) (q (ReplayFast.packedGroup 6 0x7e09280cf003e015432885110215007e20d80b7013600e402a86510f46570cab082432fa61dbc32b824504c617749a8808f01261ab400c801f00ba20c40d4837f088e06ba068c3cf06223ec457c97671e561d84341869315a1033e32880b700aa00e432c864904c6195c2bd82450836026c17780d101a6035406740dd803e0c9206ac0550ca2101432c86490072003c04d80d50bba037427581a70585037621d832481ab1474356850504c220c426a924481a71cbc11185052df50346324865900b60f94490927d128e1b1c8fd40c7a31a2c3c3c98339107a238c582834b141902de02a86510072003c04d812501b2098c12282b900f619f4177841b0cb2192405b8905080a031c28487450a2a1abc068849d02a207e477f817f08be379456340d180aa194401c82b9001e049420d80b7080a19241228263018e1454357850909da03644cd867d046a0bbc14e83cf263205cc7d8816f1bca2b445418ac90dc21e5c30d814c818f01ec9a38db70a225bf411992af0d5a0064113883107022f6c01e409b85fe00e2019d41d08de4082002c06700020d3402a86510836101400280328107003c1e78a6d135a29dc258879726661a32030c2a90b7500e620d80c70cae018402a865101be020c0688f152c965c64129809b0d921b2c1be80d300720092069c061018e037c04180d100aa194432b964b2e323c54129809b0d96003c26281548137194402a8f15035a1bb48fe883116be0552041c06101be031c32b800f00aa1944122826301060bbc04d80d30d921b2c16d837d016e03549c382090af203ec20240d5a55601d2069c137035a0bb433b85dd062e0a3204dc00f153e2a3c9aa8a9a8107003c03080c70136036413180df2626020c54f8a8f0f3229fc54b8a9302ca2a6a041c0c700c247f404d86490cb21944041824b07e64d9c0718a272449020e03080c72626003c8b791fd0d924a6413180550ca2091432486590cae089c15380dd100a0a3c6ae88ef2cb642bc2bc808281a3003c1788166813700d404d40c780c2003c20d80d101a60b8c0d680d50d4e015439280c728dd034e07b80d300c2037c0078a9f23ae0f7cb3740f78836566c03080df0cae03540c3803982a200e206ac00f0c92196452d80d081a7192432c80d10f0a106cacd806101be195c00780d500c2195c06f80d305424d7c0a8866681a7192432c80d10f0a106cacd806101be195c00782d705c60b840d6874d01a603569b58efe81a701543288227054e4d7c9d98d3481a30184068892f05ae3dda068c6510cae034c1f9857b07ca106cacd806101a203dc06a86df04a20a4207bc00f01f5034620d959b01a6192432c806105c6035415380d10e22201206ac3f300c2061c06f40d180c20b8c0d682e105ae00d415393b301a1034e20d959b00c2037c32c865700aa194406a82d705c60b840d68f7701a6101477f85d7044e0a9c9d983e081ab24bc20d80550ca2034c20280b7127a05d205bc0550ca202da069c41b26be566c03080df0cae260cb3740d1a4c656a205bc263157e091204dc0552a0a0472030c65700c1024e3d180550ca2519c10297190e4a16d2030c09b001e0c1c030823500aa19441228263083601543288631216a3b747e1811725ca42b42e483e50126190455f409b801e0c1c02a8651079e026c0308575063d026e007830700aa19440308cd12e6101ce07b95e8801f003c01686570135006e01a812c801f003c37e80b6801f003c00d80730cae1b3c02a8631005e000c0048085073604a477940b7816e003c177802d00360fcc24e95c9262e049406a94c510e2280205bc02d0cae0c1404dc09b00360fcc03986cf144e01543188003010a04a477a40a580aa5cc40cd80028137015401a8932811701540c9803c8037195c00d802d037a006c182809b0cae022c20d824b2b36233477f803c8137022c131801b0c921e9402a8651044e026ca0487892e6e0d1a04dc65700360c1422789230ca25dbc751841b0116098c11a829d00e618c41d396950406102c2e481bf0bda232c413408b8036195c0458305004a06ecb98408b80360c1432b9719048e006c14e8073083601540dd802d049608bcacd96a31dfa394c47e8a788037195c02a801b014a5c6404d808b0e02092c12886a905e205ac0e3408b8136022a058ca5702d65a6a04dc01b0cae026c007815120d9026e00d8923083602940c78343054e1e943248d53006a195c012809b2e620bc485c8314814b006c32b86490836098c05282271246037405880d301a20c8204dc09b005202dc52e40d38f4a1b040cc8789026e08ec72c40d1814a02c415387a50c92354c15040b78dd2461a058c2630836006c49182ef0606033a052c01b0cae0344045c01b0cae3bfc007401b8836566c32b87a50c925a5404594a701620d0c1bf800f0036354c79386fd2be1022e32b84c12eb65a348fc800f024a1304b698029144e199cad440738cae106c05b8073014a0544016808b2abe5c9c7d2408b81a601cc15387a5016e192405283031aa605440e1800f0cae106c328892310ba022c1a182a51a160e5485240d3805e01ca052c073054e02dc32b86490f4a106c328844f1246034c0e3819f26be5a541a18d530149071e06f932e833f194432b8073089e441403986510cae113c02a95931d46009442e8b450fe21ebc36786312b2a) (ReplayFast.packedGroup 6 0x2ca041c00503c501f600280f080e700140cb406d800a05f2034c005015d018600282d080bf0014174405d800a0d5202dc00524c10166002827080af001416f4055800a19fa01cc005181d00d6002897e804b001455d401f800a073200dc0050f4d00660028bc68027001431e4011800a49da007c2d702750016211865700ae004c00780050022019c012801b20ae006200dc011006a019c00284ed00ae098c06c801b001e3ec4aec824f0a46106c456919701d648a4543401b802600440128067000a006600983e500b100460028057002600441318cbd0d1e0064a46864a8033098c02b8013001e015432882851d86389470c880716560332008c03900265c640028057001e0304008865907e6092c10394670c6e0af2008d71900ae001427680c1041e003c7d88013046a1944318892100225cbc46680d900322b8416e90ad022e42d200cc00f079e1f4ca7d88a71506485c12686708023004c00788cd003e0fcc049824a800b003c00980110032056400d849d000a015c1699057083e57641278cd72562027c20d83cf159203140d840198022001402b800f046a098c066841f1f62576400d8cd709fa00644038207040a096c073401980ae003c127801b19ae576406684fd0836004ca558099013a0f3c0e58523114e21bc01c829d0ca218c4125834d07c60064034805b22c6400c07f932723d1016e3cb84fd0ca218c41a0805b202e3e8c80c86d30b3e0764053888080b70d043cb84fd0ca218c46b9890f22f204643698880803319443188e4508d63ab2008c00500ae003c03380350022098c06c841f1f62576466b824f09fa148c1e788ad08361e5c8cb9333150e03aa008c013004a001402b800f20ad00160098061002600140ac849d2d36015421640058026003c326805700aa194411a8263000a004402d805d0489004632486590836004c02a8651080a092cba68207040a0504a33853d0a8e004400c812104f9016e3248659002608d4002800f00360f3c5138fb12902022cbb3868327da439c0ab90be80af004c02d800f042601b4b95803900be015c11a80050c9a23d43658389035a037c3918a27151901b602f803900b6003c1c4801300ae1934365821300aa5a8c03988f5035a501c06f8005151a1c8c10b405f8026015c0548013001e017c3264061804a001202dc0570026003c326841b28b1015e007805b098a015c00780cd0026106cb5a805b00c200940368137007252bc1538733053a19448b7807d26be50940ef928b12e901f602a86510c623a7c22a950d22b101b6399801300720a7400780550c620fcc262807d1d3e543422a4061811a016e02b841b00265ad436581ad0e4623d202bc01301e6023c09b8013004a019c01c841b00ae077c030808280af004c01c842500b6023c009806d07ca0fcc32c8039295e009403381ad2432015c131808280af00e402b8013004a0a9c14e800f2616476429e84d90aaa1314abb8956811f01b4046c013001e57fa036c05b002602a4009805f8d9623d40828b4680b7004c02d8067004a020c01c805b0026098c0cc828300be4d7c20d806080bf016c13180390026066414180550ca2583c202405b8026016c931805f00da4c4cb9588f480db003c066806d00e7004c054406d898a01ca02fc0130072003c02f82832b064a6491c931b2d4609a202fc01302b2015432880df00be106cb5a8b572d46084a02dc013001e106cb5a80df1dfe016c98991fd24721ddcac64061801e004c989916f01be0f3c318826301b22ed498b80612c3a2a0450081b31292253417c406195d62b045068a8b0652186c1e9405b8836004cb5a80df1dfe0f8c97b800f079e015432881ef00b62d5c02f826301b22ed4095931700c22bac5688a8b25a2203c0ad88412cd101863c8961d0141017e31889fb14fa29a453b893f1276481a02dc41b00265ad406f8eff07c6192432c800f079e00e412882bb05c6023c004808509ca1b4c1c99699220d007e66b95d9156a20dc5624013802600bc00f401380b608d4092801f0072015432884bd00be004c0368061058601ecb2581a324c60e6c052912080c3004c02f805b046a5c6432880551e2a094c04d8125003e256c17280611062592c0aa81a280db004c02f81250a21004e02d865100aa3c5411a801f07e61e8c328875504d64d9c9a087250026064202fc50700da003c09282ef00bd01b600f81770e5e5632030c00f00c1017e51380d080b7007c02d826300aa194412283f300ba192432b83e30cb2106c007809b02ae017c29f806d01ba08ca036c00f003e0154328824507e601741f1809b024a0bbc97b926301b20f3c7d88af92ece1a0c063813e80bf003c00f805500721944122805d02ae026c0928631234e0d14161890500222dec0ea81a7062e034c2d2883111d6498c09a80c880bb194402f87550502046c119405b801e0bbc0b3401f803e003ca28812501b20bbc1e78ac714062b8419c8843115e25f456d401f803e003c17783cf00ba016c32b808d063d016e02e809b003e015432880670296020c02d806d1d420da41e4405b803e019c041800f079e5c6409282ef04a62d7c02a86510836016c20284ed02e6065404f8a0d231a2802046c0550ca2134c0468e1080bb0154007809b00720544177801f093a5a6cb8c86230ca2138432c80b1044a094c41886ed0591)))) (q (q (ReplayFast.packedGroup 6 0x344153801100fa01c405840d1812201a2029c3c700a5017e18286e480a712ec13d801f1b32014c2f287070ee21de402f82c480e35a5403840c3818603b2062c0111c120062061c2a5204d023619a94c1011902c604c82d2815f0f3c010815b036a05e425692b0815b025449791f90c2101761dc8019038202d405780ad078202c404a80c300ba1c72061c0b1027a15cc00880352d02469c00a8221053102c6ba38573016102beba38573016a02bc058c3f7060200d409e82450022086c5bd91a6815f02d409e823502c60f041a6809500ba00241159587267e159c5a040ad890a029639e80b4813f0f3c010806f2afe520434380a681330e1c1e780a501a101c604c80b4801700641778685004201bc04a80ad05de002c04f8071013502b6010806f012a0bbc07e809f85de02a465388cd20ad027606b89908137073c4668685054e0ccc88e8099ac7e0322038c21300d33fec06a406180324ebc008402180422b4202ac5f5117607fc91d402180e606cc00c80550022018455b821b013e2b3c034923d1152484c0108a011b3a025c31a402180e606cc034923d1152238c00c8061156e027c567801100424ddc56b84b9159501a600c8061156e027c567801109e613c4500937715ad01860348a0100c201cc0108795036601a450081610652072c02a83871292253491e818125d6229c456809d0132465c03880e107e2040c3d64069803201a449a8ad680d300840d98717015a2b2a030c4fd1595015601086cf036601cc563805515a212c436d8061012a00843438aca80c301cc01086cf00aa2b1c56884b1036602a453581cb00c2173436d82ef0cfa1a1488e88cc80c328040348acd00e600843678055158e026c56b8ad1096206ccb2a8a83015229acad188a7112a22ac43080912e8e007c030836306f21034565839d063213f41a682f70bea1d5445d85092c262b3c55b84cf08b21b6a034c07300421b3c02a8ac701362b5c56884b10366595454195a3115623b444481cb012211e44e282cd05de19f43aa80690ede0d8c8da91fd146d026e568807300421b3c02a8ac7096206cc9b986da80e348a40584021879e06cc04d8ac7005a2b5c5688071159a12940548a6b0042019c0578a0100e61e6c1b788a7105a22ac44192df15922b2c9c18acf0186025418280c5156e4fd415f8bf0818b25244a681b300e6551c11b8a8281871f84a7b8ab70856454a057c1071199026e5688071159a0f3c0d980730986009c1778303060a2a9404a809b140245fc55b95db104622bc6ea849f1595026e0588071159a0f3c261802706062a94098832b15a2024403981b303961e6c06280af15ae1e8404d8acf1596127c8e1407195a20f3c4918363098204e40d980730f36072c03883731592031430a92d32a8a019cb81802d144d01c60388ac709562b2a038cad1079e248c1b184c1027206cc0398dd5114e21bca448ac9067a0084016806715ae5c0c51383cf0982248c56580db00e21a240618095076a5bb206dc1b300e6220c4558dd515a101c656583cf2eb610ac0d9807308e601c45688dd525aa22a43b188e3248d01c656883cf12460d8c0d980731baa229c437948915920cf4563839900432b1c0d983cf005a2b5c0548a6b00e6072c010892309825d6c1b1842b159612ac27d8481074222ac2cc88611106030c1cf807108e9030e33e86890e1a0c1404a4021958e06cc1e7802d15ae01cc3cd8acd094a0dbc96f82731156229c564819d0186222444a8a8300420d8c8da9695146d01c61a681b3005a2b5c03981cb0122248cbad836308564b4c2cb8ac9159e2b2c25584fb08e2185c60683db1506025c202850b09ae13545008bf1277a2ada030c07112460f3a010c75700c20f340108ace80e3037c56381b30d9e12c405297471baa59544538a83112a036c3ab8061079a01c40348acf01ba2b2c2779171262223bc55b8f912f3619b4acc40dd81ba3aaa06fcac70366019c49183cf2e8e01542589655150601840388069159e039c06ec4ef15950356704801081a7006c48640d1ae8e0212052c6cf0149033e15580ec806700cc7e88f6d21d90336b55801e81930aec1508094818f0b048c3809481830b0c04a40b78c5a036c383407f805a02d4980934f0452498c03f40b59eee0b1404aca95151e567400c966f153612b454f84ab093a13ec27680b5005a28a405d8a29012a2b9a05aca9b09fa56a204dc029123100360068008802f3b2c00b4049aa0601243de40898006002404284a101110146042809b01d9003600692372169003600683c7010900367e1838700ce00041e2847f075e003481580512155003611a80672d460034a0340b3806e0e1c2b28b8c81571e540f586d9266502a611a8018804f00b405a8a27004e2b5c99b802d161d009e05a80730f1e1ccc0558a010152101c5008a0d01b2009c04740ab816a036403986cf01564c9c0d980af0163106456440afa76e22b446c919709fe1e3c30a80c52782489caa2922927ba0274ba840ab816a036439986cf00e6056c56892f50152210c2038615280a592443a8153011d02a6401932708322baa053cad115fa4f540ad40a58b4201ca050c2a72bf1001600280f4813f0014055409b800a1b8a049c0050529013e002804e811f00140874027800a009a038c00500e10076002801c811b001419f408b800a) (q (ReplayFast.packedGroup 6 0x2a8c0b089fe801f002c064801b001e08d411f82ef00e60c1417f8099004200440c6981710861f5400a80178fca02da007c01b017608fc007802d003e008400b8a0315ce4c9c57040178022000405c805d002e09e2007c095046a02641fb800e8037006c015c00b0191006e122801b001a0c1411a829d003a083cba3801104360084039800103ae254c1e780cb1572280c0048085278a1c6c38c84a10ac2166c38b91e3208100360068095003608d4007c00b1031003602e800f012a003400d8245046a002c0088e09043e09942ac85791d6235b200dc099060a02640058001012a006c00f802b00f63ed2015c01f000257c200fc0950016241a00dc09900ba003e04980111c12003a00bc00b256a201c066401580e600840c68ad90212028a007c09500164214a88800d0736003c05485d2801f002c061400d80020022005c00b07ee0034007866f00165d0c014936a801f003405a813d012a002c07689712b0e0ac41f98e1d1ace12a2006c00d07ee002a006c0190022003409e824504360bfca1d800105720c1411a8e07053a002c02e856b03da1fdc3ee825505de003c00a876f0eaa491427685030b665cba00ad43b05720a7400d8325020203b42d9943e801f0c1400082b902460bfc008825504a604f44189071034e006c2848754801b002c16285790cde004411a829d00ba09d40008091048a3824036821b02b224cc118849d0536022c00a802d03060264044400b8152007c005800d0382026404a80b509c2155c9c787b8801b007c005801100560034602800f18560834ba2400d803e002c015830323f20704382802d1f1e00040048019002e0574006838700610036005801f00560c0c38281c1000200d40408279001900ae04a81c11eed007e054829d001607040088001003e04f40ae82ff060a006404c802509c24904987802b04364ef4122914f0eee1de402c87b9243a17cc24c805a805750ec14d8f8f0202508c076401f80160704162400b8152002c00c400d812a02b4029400b801a002c09e8ea30002007c019830723f21b3c00480852be200ac7588b4126b2010c2be820b089a0152019c01f001a002c09e8ea305ae0c0c04c8095002201544cb8032803f003400582ef093a007c18391f9180e00b437e86110196531200fc00b093a003404a82ef0606026496e84bf013d003600c800d0022002c09e82b91d46000417f83050132007c7c78adb0796487402a400d8002002c09e8ea3053a0a8c3f787fb0019007e08a8b3f2a8e50ea006c01100420c1404c800d0572000424e813d05de091c96e869700d6307c1fd80d4801b01cc24e82ef02f20854579400b80320034000815900161274162867d0042012c751801f007e079434b84c3079e000400480ed017a24746f5926d155d00fe24e8adb098600fa00fc001119a004465e804b093a19bc13a8387013200b4260869f011605a410d801f048a38b4383400b85061274162829d002209d4000804b0d6a23343fa882900fe021c58886970116002c3a0851507ca0c642b4408b82260082043c2c7070e026410986cf09820bec27c407f893a0084b0e8af280d73cc419695031c4d016e28190f480ab000400480318f7200c2029c7b90aad00ce07697c5023e43d4823910e80633ac4819400d800202540678009215202141cc970e80171804076400180020eec0058095001a0004018803321060e1c0549624806719f4337803300e60f3c3ca801100ee01e40a2814b05de0f1404a8067003200841839535063a03bc16d8007043218d4bb680bf012e03940db8cfb02b500ce33781450296019c008802900b61bdc375892d011d00c600083c500650036000800b012a019c067800c8003006401780011ff608fc00896ab0115000615382350016024400080992c4a00c412280950022086ca6c90828063002c2ab8094800300c4153899b000208d40058091012a0c0c02981c1102e3a8c0f487f710a2421433380ed108e3c0a029c0010067002c03a80948063002c0008235012a033c02940018062054411a800b00ce0264b128ae5000100c60a8800b012a00c401d823f1ff6021c1f580b5019200b4b9395f9286604448bf807e806309ec06882351336002c0488ea303d21fdc42884c102a2019c109803100525c9ca258033000254b4b1240338982002c0149727289608d44cd80911d4607a43f887af0d9e054404a829f055602840198f3b24a63cf2029c067000203e4a6840338b7241fa018c00b012a019c063941d006606ac0008e311205002e00c800b01520a74029803107761ad43f791af075e0c14008824700ee01e41c38021079e01cc0a28151027a0bbc03384190c3e319c02a8097047e0fec1f48f4b032a0d3c1379367024d0156018800b029605141828011063a001c1c3829d18ce014c09e83bb1d460ebc12381511c1218d402a82530dde4c84281403180160c1417f8053019600841e78799015201cc1778067002202641238aa71406063409986b329ea20fc421881f0faa5a3c7a5806b034200c416a85ad1d3247c2005c00b2936035a02ad5fb0fda4122005c0d70776035c1e28027079e0044033800d001601cc11a829d00a61ad43f988cb070e319c91b8419075e015412795d901562aa202ad2a71d4608d4a5793a5011e1ccc02a85030b9217c48a2408f81b2023a06bc019003e) (ReplayFast.packedGroup 5 0xbbc14e80151835001e003800b80020b72003c00500060bbc010800b005a001a00ac49d00ae0212005c29d00a1001e000808d107e206c57394192c8a463434482b7147d00160038005078a006405d8bfe800f00141c3801100f2091c00382e7077602a41f48014800f000400281450296004400c83c51c120c74122800b000e094c377802f248500560008fd501da00dc00a400b800200140a280190296004418e8007078a000c03a8247048a01b4129825504362d7c08686ef0efa057c842958b005e266c7ea835710921fec43c800b005a28ea005c0012b160f148428021064e02a414e82ef060e0b1c7d98ebb01da3e6c7f18fdb011a02cc0fd843508fa210c0e2804d0349001600283870015005e00c801104360c8c3bc8060802b00047f18fa905e63f62002c011048e03144ef800101520e1c1fb83591faa00047f18fa905e60fa47ec40038006054404a8305000a0264005c011048e00541fb8359001500561238e0700150016001809505de006400e8011060a05240a78257013220c470483f70fce0d64002849d25ba091c05484bf000202541158fe31f52003c179828b09ba3f62001c0011fba02540018305079e0264008802100e6006417f806705de005c0348aa7031a0724c0b883f1086207c3ea922915b201f455c812f0029005e04a8003028a052c18280990022006403c8077063a008c0808015800202140a3822b01da0bac944400f800202140a3817a8007006404a82ff060a01cc01080110132003c04b823f00060634a02801715b1000e04a830501320bfc008824700060d641e588070015000e0008002801f025400883050132381c1238e0900170004042800900923e6a000c001027a00aa000c0190016032411a800f000200541fb8387001658941828030802b009c0078387046a002cb1280330036003c000823f004e08d41c39625002200cc17f83cf05de02ec04b800b002a201c05b8195144e0d8400f401580e6008406c86b1107e207c41d8ea3079e025c11a800b2d5606545138361015e00547a54033801600c68418094804f0fdc000c00b00020322006c4c3004d00060068305001a002c000801b80f60b0a000c00d0002006c0208245002208741ae825504a6086c17f801d046a003c1c382ef003e1b9c091819307aa486c287818501061e1403296ef0d99007e75180210002036401c883f1076207c00a80088037003c1ad800d048a0074000801100da095400d86e7024624d4041818880370f3c039802106b60174177801b0cfa034c06c82f71b920ddc4218503115e455c053401b80160b0a00aceb1064e0f3c5a08deb008a011c0e493d907e2))) (q (ReplayFast.packedGroup 4 0x1d40174001800a0f1c0008005082202d2000c005078e00140b6800500f6004c382800d004201747658387125e09d46ac938f06b2057436782ef060600ac03980012982002407680150036001c330883f072e239440f939b0e7205c493697c88027003400283c3261e490403d892f1ab2004ca458017006a140a006c00d006e0012006c00509c2001403d805d271e0094765815d070e009c98792410182003400b829b020203b49448006801b02744f64005800a3b2c001800c800b3b2c002403f81d20a8201cc09b012900de02f8094806b0a740a14013853a004a008c169002100ce71680108063324c008402f89760252015c29d23f1009e17f809480471a7c04a401f84360042000c0011fb5006e0008fe4802b00047f14007800208aa002c003002a001c002838701921a5c0074015800e0004042850d1fb9001e00080031f85001603780208007000c14e8005000e054415380150132013c18180752bf2199a00ac001000e006400280150d9e01a4042822b1f3603b401b81b8802b00040028003053a001c00882470032054418382c700d202141158fdd1f3603b4423858112c22122003c001000e001400182ef020e01cc00a8063060645fc010801915ce1b9ca60849d107e062c40d86892b8e0acc5c98277170d005600380050006) (q (ReplayFast.packedGroup 2 0x9d40028029000e1274004801f003a5a5401c808a8013000c05a80c90cde00140118011012200041228009054e01a401d80308013001c048824507ee001426080010066000c05a80c9088a070477f800e800f000c002809100024a9c0ac830b054e01a400b8070800b00040584003827a000c0e08001090a) (ReplayFast.packedGroup 1 0xc8009000e00140018001119a00b401e40078006002400380a50015002600280010012024400182a700d25a5401f80b48013000c00080b50192)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34625 : (runProg 6 (evenMask 217) (s34625,get4 s34625 0) p34625).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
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
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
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
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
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
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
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
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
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
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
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
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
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
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h30 h74 h76 h82 h84 h88 h94 h96 h102 h104 h106 h112
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34625 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3505,(R Z7267 u82 82),(R u1 Z3 1)⟩,⟨Z962,(R (R (R Z5062 u20 20) u84 84) u96 96),Z962,Z962⟩,⟨(R u102 Z1968 102),(R Z5852 u106 106),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2792,Z6706,Z2792,Z2792⟩⟩,⟨⟨(R u1 Z200 1),Z3708,Z7576,(R u1 Z200 1)⟩,⟨Z1259,(R (R Z5210 u20 20) u84 84),Z1259,Z1259⟩,⟨Z2214,(R (R Z6102 u74 74) u82 82),Z2214,Z2214⟩,⟨Z2971,(R (R Z6838 u30 30) u94 94),Z2971,Z2971⟩⟩,⟨⟨Z406,Z3879,(R (R Z7701 u30 30) u94 94),Z406⟩,⟨Z1424,(R (R Z5301 u20 20) u84 84),Z1424,Z1424⟩,⟨Z2367,Z6263,Z2367,Z2367⟩,⟨Z3115,Z6998,Z3115,Z3115⟩⟩,⟨⟨(R Z692 u30 30),(R Z4498 u112 112),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1814,(R Z5583 u112 112),Z1814,Z1814⟩,⟨(R u49 Z2598 49),(R (R Z6531 u30 30) u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3258 127),(R Z7159 u74 74),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3577,(R Z7292 u82 82),(R u65 Z29 65)⟩,⟨Z1057,(R Z5108 u106 106),Z1057,Z1057⟩,⟨(R u104 Z2066 104),Z5970,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z2840 127),(R Z6738 u74 74),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z270 u38 38),Z3747,Z7626,(R Z270 u38 38)⟩,⟨Z1291,(R (R Z5234 u20 20) u84 84),Z1291,Z1291⟩,⟨Z2244,(R Z6138 u74 74),Z2244,Z2244⟩,⟨Z3009,Z6871,Z3009,Z3009⟩⟩,⟨⟨(R Z480 u12 12),(R Z4022 u106 106),(R (R Z7728 u30 30) u94 94),(R Z480 u12 12)⟩,⟨(R Z1496 u94 94),Z5353,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2475 u40 40),Z6411,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3152 127),(R (R Z7047 u74 74) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4726,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1843 u40 40),(R (R Z5725 u96 96) u106 106),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2664,Z6564,Z2664,Z2664⟩,⟨(R u127 Z3291 127),(R Z7183 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3617,(R (R Z7351 u30 30) u94 94),(R (R Z87 u74 74) u82 82)⟩,⟨(R u88 Z1106 88),Z5154,(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R Z2130 u106 106),Z6018,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2886,(R Z6758 u82 82),Z2886,Z2886⟩⟩,⟨⟨(R u15 Z305 15),Z3794,Z7649,(R u15 Z305 15)⟩,⟨(R (R Z1338 u74 74) u82 82),(R (R (R Z5254 u20 20) u84 84) u112 112),(R (R Z1338 u74 74) u82 82),(R (R Z1338 u74 74) u82 82)⟩,⟨(R u76 Z2278 76),(R Z6182 u82 82),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3051 127),(R Z6912 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4194 u20 20) u84 84),Z7759,(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5410,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2527 113),Z6463,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R Z3203 u30 30),(R Z7102 u74 74),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z758,(R (R Z4783 u20 20) u84 84),Z758,Z758⟩,⟨Z1860,(R Z5769 u106 106),Z1860,Z1860⟩,⟨(R Z2696 u84 84),Z6611,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3357,(R Z7225 u82 82),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3654,(R (R Z7441 u30 30) u94 94),(R u65 Z129 65)⟩,⟨(R u88 Z1211 88),(R Z5189 u112 112),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨Z2148,Z6062,Z2148,Z2148⟩,⟨(R u49 Z2920 49),Z6817,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z354,Z3843,Z7679,Z354⟩,⟨Z1381,(R (R (R Z5273 u20 20) u84 84) u112 112),Z1381,Z1381⟩,⟨Z2341,(R Z6212 u82 82),Z2341,Z2341⟩,⟨Z3095,Z6973,Z3095,Z3095⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4232 u20 20) u84 84),Z7795,(R u15 Z621 15)⟩,⟨(R Z1762 u106 106),Z5546,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2545 49),(R (R Z6503 u30 30) u94 94),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3237 63),(R (R (R Z7123 u30 30) u74 74) u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4864 u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1923,(R Z5822 u106 106),Z1923,Z1923⟩,⟨Z2750,Z6666,Z2750,Z2750⟩,⟨Z3452,(R (R (R Z7245 u30 30) u82 82) u94 94),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3524,(R Z7279 u82 82),(R u1 Z8 1)⟩,⟨(R Z966 u84 84),(R (R Z5067 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2001 u40 40),(R Z5863 u112 112),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u102 Z2796 102),(R Z6714 u82 82),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u65 Z225 65),Z3719,(R (R Z7585 u30 30) u94 94),(R u65 Z225 65)⟩,⟨Z1267,(R (R (R Z5215 u20 20) u84 84) u106 106),Z1267,Z1267⟩,⟨Z2223,(R Z6110 u74 74),Z2223,Z2223⟩,⟨Z2984,Z6844,Z2984,Z2984⟩⟩,⟨⟨(R u1 Z415 1),Z3884,(R (R Z7707 u30 30) u94 94),(R u1 Z415 1)⟩,⟨Z1447,(R (R Z5305 u20 20) u84 84),Z1447,Z1447⟩,⟨(R u102 Z2382 102),Z6287,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3119,Z7007,Z3119,Z3119⟩⟩,⟨⟨Z712,(R (R Z4527 u96 96) u106 106),Z712,Z712⟩,⟨Z1820,(R Z5633 u106 106),Z1820,Z1820⟩,⟨(R u113 Z2623 113),Z6536,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3263 127),(R Z7163 u74 74),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3585,Z7328,(R u1 Z37 1)⟩,⟨Z1065,Z5114,Z1065,Z1065⟩,⟨(R (R u104 Z2081 104) u112 112),(R (R Z5988 u30 30) u94 94),(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R u127 Z2849 127),(R Z6743 u74 74),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u102 Z282 102),Z3759,(R (R Z7633 u30 30) u94 94),(R u102 Z282 102)⟩,⟨Z1298,(R (R Z5239 u20 20) u84 84),Z1298,Z1298⟩,⟨Z2250,(R Z6150 u74 74),Z2250,Z2250⟩,⟨(R Z3015 u106 106),Z6876,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z484,(R (R Z4122 u20 20) u84 84),(R (R Z7732 u30 30) u94 94),Z484⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5372 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2479 u40 40),Z6431,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3163 127),(R (R Z7051 u74 74) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4764 u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1848,(R (R (R Z5734 u96 96) u106 106) u112 112),Z1848,Z1848⟩,⟨(R Z2671 u20 20),Z6580,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3317,(R (R (R Z7191 u30 30) u82 82) u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3632,Z7357,(R u1 Z91 1)⟩,⟨Z1141,(R Z5168 u112 112),Z1141,Z1141⟩,⟨Z2135,(R Z6030 u74 74),Z2135,Z2135⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6762 u82 82),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u15 Z317 15),Z3811,Z7655,(R u15 Z317 15)⟩,⟨Z1343,(R (R (R Z5260 u20 20) u84 84) u96 96),Z1343,Z1343⟩,⟨Z2300,(R (R (R Z6191 u30 30) u82 82) u94 94),Z2300,Z2300⟩,⟨(R u127 Z3062 127),(R (R Z6921 u30 30) u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u76 Z601 76),(R (R (R Z4209 u20 20) u84 84) u96 96),Z7763,(R u76 Z601 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5460 u96 96) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2531 113),Z6477,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3215,(R Z7108 u74 74),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z766 15),Z4820,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1864,Z5774,Z1864,Z1864⟩,⟨Z2700,Z6618,Z2700,Z2700⟩,⟨Z3376,(R Z7230 u82 82),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z148,Z3666,Z7450,Z148⟩,⟨(R (R u88 (R Z1229 u84 84) 88) u96 96),(R (R Z5196 u20 20) u84 84),(R (R u88 (R Z1229 u84 84) 88) u96 96),(R (R u88 (R Z1229 u84 84) 88) u96 96)⟩,⟨Z2152,Z6070,Z2152,Z2152⟩,⟨(R u113 Z2940 113),Z6825,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3854,Z7685,(R (R Z377 u24 24) u40 40)⟩,⟨Z1390,(R (R (R Z5285 u20 20) u84 84) u106 106),Z1390,Z1390⟩,⟨Z2345,(R Z6219 u82 82),Z2345,Z2345⟩,⟨Z3100,Z6980,Z3100,Z3100⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4242 u20 20) u84 84),Z7836,(R u79 Z646 79)⟩,⟨Z1786,Z5560,Z1786,Z1786⟩,⟨(R u49 Z2549 49),(R (R Z6514 u30 30) u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3244 63),(R (R (R Z7127 u30 30) u74 74) u94 94),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z4885 u106 106) u112 112),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5834 u112 112),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2768,Z6675,Z2768,Z2768⟩,⟨Z3463,(R Z7251 u82 82),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3542,(R Z7284 u82 82),(R u65 Z19 65)⟩,⟨Z1025,(R (R Z5071 u20 20) u84 84),Z1025,Z1025⟩,⟨(R u104 Z2007 104),(R Z5870 u112 112),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2801,Z6721,Z2801,Z2801⟩⟩,⟨⟨(R u65 Z238 65),Z3729,Z7595,(R u65 Z238 65)⟩,⟨Z1280,(R (R Z5225 u20 20) u84 84),Z1280,Z1280⟩,⟨Z2231,(R Z6123 u74 74),Z2231,Z2231⟩,⟨Z2990,Z6850,Z2990,Z2990⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z3907 u20 20) u84 84),(R (R Z7719 u30 30) u94 94),(R u65 Z449 65)⟩,⟨(R Z1470 u30 30),(R (R Z5310 u20 20) u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6310,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3123,Z7029,Z3123,Z3123⟩⟩,⟨⟨(R Z721 u94 94),Z4558,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1827,(R (R Z5656 u96 96) u106 106),Z1827,Z1827⟩,⟨(R u113 Z2634 113),Z6548,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u63 Z3267 63),(R Z7167 u74 74),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3593,Z7339,(R u1 Z41 1)⟩,⟨Z1074,(R (R Z5141 u96 96) u106 106),Z1074,Z1074⟩,⟨Z2104,Z5994,Z2104,Z2104⟩,⟨Z2859,(R Z6747 u74 74),Z2859,Z2859⟩⟩,⟨⟨(R u102 Z288 102),Z3763,(R (R Z7639 u30 30) u94 94),(R u102 Z288 102)⟩,⟨Z1308,(R (R Z5244 u20 20) u84 84),Z1308,Z1308⟩,⟨Z2259,(R Z6155 u74 74),Z2259,Z2259⟩,⟨(R u63 Z3024 63),Z6882,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4161 u106 106),Z7739,(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5380,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2514 49),Z6439,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3175,(R Z7058 u74 74),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4771 u20 20) u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1852,(R (R Z5747 u96 96) u112 112),Z1852,Z1852⟩,⟨Z2679,Z6587,Z2679,Z2679⟩,⟨Z3321,(R Z7200 u82 82),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3639,Z7390,(R u1 Z104 1)⟩,⟨(R u88 Z1156 88),(R Z5176 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2140,(R Z6035 u82 82),Z2140,Z2140⟩,⟨(R u104 (R u88 Z2901 88) 104),(R (R Z6782 u30 30) u94 94),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u79 Z334 79),Z3823,Z7659,(R u79 Z334 79)⟩,⟨Z1357,(R (R (R (R Z5264 u20 20) u84 84) u96 96) u112 112),Z1357,Z1357⟩,⟨Z2319,(R Z6196 u82 82),Z2319,Z2319⟩,⟨Z3085,(R (R Z6935 u30 30) u94 94),Z3085,Z3085⟩⟩,⟨⟨(R u76 Z611 76),(R (R Z4214 u20 20) u84 84),Z7768,(R u76 Z611 76)⟩,⟨(R Z1733 u38 38),(R Z5525 u106 106),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2535 113),Z6490,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R Z3226 u94 94),(R Z7114 u74 74),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z786 79),Z4836,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1892 u38 38),(R Z5783 u112 112),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2727 113),Z6626,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3393,(R Z7236 u82 82),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3683,Z7481,(R (R Z165 u12 12) u20 20)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R (R Z5201 u20 20) u84 84) u106 106),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2156,Z6084,Z2156,Z2156⟩,⟨(R u113 Z2952 113),(R (R Z6829 u30 30) u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3863,(R (R Z7689 u30 30) u94 94),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1395,(R (R (R Z5293 u20 20) u84 84) u106 106),Z1395,Z1395⟩,⟨Z2351,(R Z6227 u82 82),Z2351,Z2351⟩,⟨Z3107,(R (R Z6986 u30 30) u94 94),Z3107,Z3107⟩⟩,⟨⟨(R u79 Z657 79),Z4282,Z7843,(R u79 Z657 79)⟩,⟨Z1791,(R (R Z5568 u106 106) u112 112),Z1791,Z1791⟩,⟨(R u113 Z2569 113),(R (R Z6519 u30 30) u94 94),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3250 127),(R Z7133 u74 74),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z935,(R Z4894 u112 112),Z935,Z935⟩,⟨(R u102 Z1960 102),(R Z5841 u106 106),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2778 u38 38),Z6688,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3489,(R Z7255 u82 82),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3560,(R Z7288 u82 82),(R u65 Z24 65)⟩,⟨Z1048,Z5086,Z1048,Z1048⟩,⟨(R u104 (R u102 Z2057 102) 104),(R Z5959 u74 74),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u63 Z2824 63),Z6729,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z249,Z3739,Z7618,Z249⟩,⟨Z1286,(R (R Z5230 u20 20) u84 84),Z1286,Z1286⟩,⟨Z2240,(R (R (R Z6128 u30 30) u74 74) u94 94),Z2240,Z2240⟩,⟨Z2998,Z6854,Z2998,Z2998⟩⟩,⟨⟨Z466,Z4002,(R (R Z7724 u30 30) u94 94),Z466⟩,⟨Z1492,Z5330,Z1492,Z1492⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6342,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3137 63),(R (R Z7041 u74 74) u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4678 u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1834,(R (R Z5710 u96 96) u106 106),Z1834,Z1834⟩,⟨Z2647,Z6558,Z2647,Z2647⟩,⟨(R u63 Z3271 63),(R Z7176 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3613,(R (R Z7347 u30 30) u94 94),(R u1 Z45 1)⟩,⟨Z1083,(R Z5150 u106 106),Z1083,Z1083⟩,⟨Z2109,Z6006,Z2109,Z2109⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R (R Z6753 u30 30) u82 82) u94 94),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u102 Z292 102),Z3771,Z7643,(R u102 Z292 102)⟩,⟨Z1318,(R (R Z5248 u20 20) u84 84),Z1318,Z1318⟩,⟨(R Z2266 u12 12),(R Z6163 u74 74),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u63 Z3037 63),(R Z6905 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4178,Z7755,(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1629 u30 30),(R Z5401 u106 106),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2522 49),(R (R Z6452 u30 30) u94 94),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3194,(R (R (R Z7096 u30 30) u74 74) u94 94),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4778 u20 20) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z1856 104),Z5762,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2687,Z6595,Z2687,Z2687⟩,⟨Z3326,(R Z7221 u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3645,(R (R Z7434 u30 30) u94 94),(R u65 Z118 65)⟩,⟨(R u88 Z1162 88),(R Z5183 u112 112),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2144,Z6052,Z2144,Z2144⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6791,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u79 Z344 79),Z3829,Z7673,(R u79 Z344 79)⟩,⟨Z1370,(R (R Z5269 u20 20) u84 84),Z1370,Z1370⟩,⟨Z2331,(R Z6202 u82 82),Z2331,Z2331⟩,⟨Z3091,Z6959,Z3091,Z3091⟩⟩,⟨⟨(R u76 (R Z615 u74 74) 76),(R (R (R Z4226 u20 20) u84 84) u106 106),Z7789,(R u76 (R Z615 u74 74) 76)⟩,⟨(R Z1737 u38 38),(R (R Z5538 u96 96) u112 112),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2541,(R (R Z6496 u30 30) u94 94),Z2541,Z2541⟩,⟨(R u63 Z3232 63),(R (R (R Z7118 u30 30) u74 74) u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4855 u96 96) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1897,(R Z5817 u106 106),Z1897,Z1897⟩,⟨(R u113 Z2739 113),Z6656,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3412,(R (R (R Z7240 u30 30) u82 82) u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3697,Z7570,(R u76 Z182 76)⟩,⟨Z1239,(R (R Z5205 u20 20) u84 84),Z1239,Z1239⟩,⟨Z2189,Z6094,Z2189,Z2189⟩,⟨(R u113 Z2958 113),(R (R Z6834 u30 30) u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3873,(R (R Z7694 u30 30) u94 94),(R u104 (R u88 Z395 88) 104)⟩,⟨(R (R Z1415 u12 12) u20 20),(R (R (R Z5297 u20 20) u84 84) u106 106),(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨Z2358,(R (R Z6250 u30 30) u94 94),Z2358,Z2358⟩,⟨Z3111,(R (R Z6990 u30 30) u94 94),Z3111,Z3111⟩⟩,⟨⟨Z669,(R Z4378 u96 96),Z7849,Z669⟩,⟨Z1808,Z5574,Z1808,Z1808⟩,⟨(R u113 Z2575 113),(R (R Z6524 u30 30) u94 94),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3254 127),(R Z7140 u74 74),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z941 u20 20),(R Z4900 u112 112),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R (R Z5848 u106 106) u112 112),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u102 Z2787 102),Z6698,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3496,(R Z7261 u82 82),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3506,(R Z7268 u82 82),(R u1 Z4 1)⟩,⟨Z963,(R (R Z5063 u20 20) u84 84),Z963,Z963⟩,⟨(R u102 Z1969 102),(R Z5853 u112 112),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u102 Z2793 102),Z6710,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u1 Z201 1),Z3710,(R (R Z7578 u30 30) u94 94),(R u1 Z201 1)⟩,⟨Z1262,(R (R (R Z5211 u20 20) u84 84) u96 96),Z1262,Z1262⟩,⟨Z2217,(R (R Z6103 u74 74) u82 82),Z2217,Z2217⟩,⟨Z2977,Z6839,Z2977,Z2977⟩⟩,⟨⟨(R u1 Z408 1),Z3880,(R (R Z7702 u30 30) u94 94),(R u1 Z408 1)⟩,⟨(R u76 Z1430 76),(R (R Z5302 u20 20) u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2369 u38 38),Z6275,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3116,Z6999,Z3116,Z3116⟩⟩,⟨⟨(R Z694 u30 30),Z4502,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1815,(R (R Z5601 u96 96) u106 106),Z1815,Z1815⟩,⟨(R u49 Z2610 49),(R (R Z6532 u30 30) u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3259 127),(R Z7160 u74 74),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3578,Z7297,(R u65 Z34 65)⟩,⟨Z1058,Z5109,Z1058,Z1058⟩,⟨(R u104 (R u102 Z2068 102) 104),Z5983,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u127 Z2841 127),(R Z6739 u74 74),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z272 u38 38),Z3749,Z7627,(R Z272 u38 38)⟩,⟨Z1292,(R (R Z5235 u20 20) u84 84),Z1292,Z1292⟩,⟨Z2245,(R Z6139 u74 74),Z2245,Z2245⟩,⟨(R Z3012 u106 106),Z6873,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z481 u12 12),Z4030,(R (R Z7729 u30 30) u94 94),(R Z481 u12 12)⟩,⟨(R Z1497 u94 94),(R Z5363 u96 96),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2476 u40 40),Z6412,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3153 127),(R (R Z7048 u74 74) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4751 u20 20) u84 84),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u104 Z1845 104),(R (R Z5728 u96 96) u112 112),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2668,Z6568,Z2668,Z2668⟩,⟨(R u127 Z3292 127),(R Z7184 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z88,Z3618,(R (R Z7352 u30 30) u94 94),Z88⟩,⟨(R u88 Z1118 88),Z5155,(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨(R Z2131 u106 106),Z6019,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u88 Z2889 88),(R Z6759 u82 82),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u15 Z308 15),Z3799,Z7650,(R u15 Z308 15)⟩,⟨(R (R (R Z1339 u74 74) u82 82) u94 94),(R (R Z5255 u20 20) u84 84),(R (R (R Z1339 u74 74) u82 82) u94 94),(R (R (R Z1339 u74 74) u82 82) u94 94)⟩,⟨(R u76 Z2288 76),(R Z6184 u82 82),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u127 Z3056 127),(R Z6915 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4199 u20 20) u84 84),Z7760,(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5413 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2528 113),Z6470,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3208,(R Z7104 u74 74),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z760 15),Z4813,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 Z1861 104),(R (R Z5770 u106 106) u112 112),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R Z2697 u84 84),Z6612,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3359,(R (R (R Z7227 u30 30) u82 82) u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3661,(R (R Z7442 u30 30) u94 94),(R u65 Z130 65)⟩,⟨(R u88 Z1212 88),Z5191,(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2149,Z6063,Z2149,Z2149⟩,⟨(R u49 Z2921 49),(R (R Z6818 u30 30) u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z364,Z3847,Z7682,Z364⟩,⟨Z1382,(R (R Z5274 u20 20) u84 84),Z1382,Z1382⟩,⟨Z2342,(R Z6215 u82 82),Z2342,Z2342⟩,⟨Z3096,Z6976,Z3096,Z3096⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4234 u20 20) u84 84),Z7813,(R u15 Z622 15)⟩,⟨Z1765,(R Z5547 u112 112),Z1765,Z1765⟩,⟨(R u49 Z2546 49),(R (R Z6510 u30 30) u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3238 63),(R (R (R Z7124 u30 30) u74 74) u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4866,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5824 u112 112),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2753,Z6667,Z2753,Z2753⟩,⟨Z3456,(R (R (R Z7246 u30 30) u82 82) u94 94),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3525,(R Z7280 u82 82),(R u1 Z9 1)⟩,⟨(R Z967 u84 84),(R (R Z5068 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2002 u40 40),(R Z5865 u112 112),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2797,Z6716,Z2797,Z2797⟩⟩,⟨⟨(R u65 Z226 65),Z3721,(R (R Z7586 u30 30) u94 94),(R u65 Z226 65)⟩,⟨Z1268,(R (R (R Z5218 u20 20) u84 84) u112 112),Z1268,Z1268⟩,⟨Z2224,(R Z6119 u74 74),Z2224,Z2224⟩,⟨Z2986,Z6845,Z2986,Z2986⟩⟩,⟨⟨(R u1 Z426 1),Z3885,(R (R Z7709 u30 30) u94 94),(R u1 Z426 1)⟩,⟨Z1464,(R (R (R Z5307 u20 20) u84 84) u112 112),Z1464,Z1464⟩,⟨(R u102 Z2383 102),Z6292,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3120,Z7008,Z3120,Z3120⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),(R (R Z4538 u96 96) u112 112),(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨Z1821,(R (R Z5634 u106 106) u112 112),Z1821,Z1821⟩,⟨(R u113 Z2624 113),Z6539,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3264,(R Z7164 u74 74),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3587,(R (R Z7332 u30 30) u94 94),(R u1 Z38 1)⟩,⟨Z1070,(R Z5120 u106 106),Z1070,Z1070⟩,⟨Z2083,Z5990,Z2083,Z2083⟩,⟨(R u127 Z2850 127),(R Z6744 u74 74),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u102 Z283 102),Z3760,(R (R Z7634 u30 30) u94 94),(R u102 Z283 102)⟩,⟨Z1302,(R (R (R Z5240 u20 20) u84 84) u106 106),Z1302,Z1302⟩,⟨Z2253,(R Z6151 u74 74),Z2253,Z2253⟩,⟨(R Z3016 u106 106),Z6878,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R Z485 u12 12),Z4142,Z7736,(R Z485 u12 12)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5375 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2509 49),Z6432,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3164 127),(R (R Z7052 u74 74) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4765,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 Z1849 104),(R (R Z5736 u96 96) u106 106),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R Z2672 u20 20),Z6583,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3318,(R Z7192 u82 82),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3633,Z7361,(R u1 Z92 1)⟩,⟨Z1142,(R Z5172 u106 106),Z1142,Z1142⟩,⟨Z2137,(R Z6031 u74 74),Z2137,Z2137⟩,⟨(R u104 Z2897 104),(R Z6763 u82 82),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u15 Z320 15),Z3813,Z7656,(R u15 Z320 15)⟩,⟨Z1344,(R (R (R (R Z5261 u20 20) u84 84) u96 96) u106 106),Z1344,Z1344⟩,⟨Z2303,(R (R (R Z6192 u30 30) u82 82) u94 94),Z2303,Z2303⟩,⟨(R u127 Z3063 127),Z6922,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u76 Z608 76),(R (R (R Z4210 u20 20) u84 84) u96 96),Z7765,(R u76 Z608 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5471,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2532 113),Z6479,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3220,(R Z7110 u74 74),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z767 15),(R Z4827 u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1868,(R Z5779 u112 112),Z1868,Z1868⟩,⟨(R u49 Z2706 49),Z6619,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3378,(R Z7232 u82 82),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3668,Z7451,(R (R Z162 u12 12) u20 20)⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u96 96),(R (R (R Z5197 u20 20) u84 84) u96 96),(R (R u88 (R Z1230 u84 84) 88) u96 96),(R (R u88 (R Z1230 u84 84) 88) u96 96)⟩,⟨Z2153,Z6071,Z2153,Z2153⟩,⟨(R u113 Z2943 113),Z6826,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3858,Z7686,(R (R Z378 u24 24) u40 40)⟩,⟨Z1392,(R (R (R Z5288 u20 20) u84 84) u112 112),Z1392,Z1392⟩,⟨Z2347,(R Z6222 u82 82),Z2347,Z2347⟩,⟨Z3101,(R (R Z6982 u30 30) u94 94),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4246 u20 20) u84 84),Z7839,(R u79 Z647 79)⟩,⟨Z1787,(R Z5562 u112 112),Z1787,Z1787⟩,⟨(R u49 Z2550 49),(R (R Z6515 u30 30) u94 94),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3247 63),(R Z7128 u74 74),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z888 u20 20),(R Z4887 u106 106),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u102 Z1955 102),(R Z5838 u106 106),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z2774 u38 38),Z6676,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3464,(R Z7252 u82 82),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3543,(R Z7285 u82 82),(R u65 Z20 65)⟩,⟨Z1037,(R (R Z5072 u20 20) u84 84),Z1037,Z1037⟩,⟨(R u104 Z2009 104),Z5872,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2806,Z6722,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z239 65),Z3732,Z7596,(R u65 Z239 65)⟩,⟨Z1282,(R (R Z5227 u20 20) u84 84),Z1282,Z1282⟩,⟨Z2236,(R Z6124 u74 74),Z2236,Z2236⟩,⟨Z2991,Z6851,Z2991,Z2991⟩⟩,⟨⟨(R u65 Z450 65),Z3978,(R (R Z7720 u30 30) u94 94),(R u65 Z450 65)⟩,⟨(R Z1471 u30 30),(R (R Z5311 u20 20) u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6312,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3124,Z7033,Z3124,Z3124⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),(R Z4574 u112 112),(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨Z1828,(R Z5668 u112 112),Z1828,Z1828⟩,⟨(R u113 Z2635 113),Z6551,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u63 Z3268 63),(R Z7169 u74 74),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3594,(R (R Z7343 u30 30) u94 94),(R u1 Z42 1)⟩,⟨Z1075,(R Z5143 u96 96),Z1075,Z1075⟩,⟨Z2105,Z5995,Z2105,Z2105⟩,⟨Z2860,(R Z6749 u82 82),Z2860,Z2860⟩⟩,⟨⟨(R u102 Z289 102),Z3764,(R (R Z7640 u30 30) u94 94),(R u102 Z289 102)⟩,⟨(R Z1310 u30 30),(R (R Z5245 u20 20) u84 84),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2263,(R Z6158 u74 74),Z2263,Z2263⟩,⟨(R u63 Z3025 63),(R (R Z6884 u74 74) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4162 u106 106),Z7740,(R u79 (R u76 Z539 76) 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5381,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2515 49),Z6442,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3177,(R Z7062 u74 74),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4773 u20 20) u84 84) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1853,(R (R Z5748 u96 96) u112 112),Z1853,Z1853⟩,⟨Z2681,Z6590,Z2681,Z2681⟩,⟨Z3323,(R (R (R Z7216 u30 30) u82 82) u94 94),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3641,(R (R Z7412 u30 30) u94 94),(R u65 Z115 65)⟩,⟨(R u88 Z1158 88),(R Z5177 u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2141,(R Z6036 u82 82),Z2141,Z2141⟩,⟨(R u104 Z2902 104),Z6783,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u79 Z340 79),Z3826,Z7663,(R u79 Z340 79)⟩,⟨Z1364,(R (R (R Z5265 u20 20) u84 84) u96 96),Z1364,Z1364⟩,⟨Z2326,(R Z6198 u82 82),Z2326,Z2326⟩,⟨Z3086,Z6936,Z3086,Z3086⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),(R (R Z4215 u20 20) u84 84),Z7784,(R u76 (R Z612 u74 74) 76)⟩,⟨(R Z1734 u38 38),(R Z5532 u96 96),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2536 113),Z6492,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R Z3227 u94 94),(R Z7115 u74 74),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4849 u96 96),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1893 u38 38),(R Z5784 u112 112),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2731 113),Z6628,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3395,(R Z7237 u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3684,Z7485,(R (R Z166 u12 12) u20 20)⟩,⟨(R (R u88 (R Z1234 u84 84) 88) u96 96),(R (R Z5202 u20 20) u84 84),(R (R u88 (R Z1234 u84 84) 88) u96 96),(R (R u88 (R Z1234 u84 84) 88) u96 96)⟩,⟨Z2157,Z6086,Z2157,Z2157⟩,⟨(R u113 Z2953 113),(R (R Z6830 u30 30) u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u88 Z391 88),Z3864,(R (R Z7691 u30 30) u94 94),(R u88 Z391 88)⟩,⟨Z1398,(R (R (R (R Z5294 u20 20) u84 84) u106 106) u112 112),Z1398,Z1398⟩,⟨Z2352,(R Z6228 u82 82),Z2352,Z2352⟩,⟨Z3108,(R (R Z6987 u30 30) u94 94),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z658 79),Z4294,Z7844,(R u79 Z658 79)⟩,⟨Z1796,(R Z5569 u106 106),Z1796,Z1796⟩,⟨(R u113 Z2570 113),(R (R Z6520 u30 30) u94 94),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3251 127),(R Z7134 u74 74),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z938 u20 20),Z4897,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R (R Z5843 u106 106) u112 112),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R Z2779 u38 38),Z6690,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3491,(R Z7256 u82 82),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3566,(R Z7289 u82 82),(R u65 Z25 65)⟩,⟨Z1051,Z5087,Z1051,Z1051⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z5962 u82 82),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u63 Z2826 63),(R (R Z6731 u74 74) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z250,Z3742,Z7619,Z250⟩,⟨Z1287,(R (R (R Z5231 u20 20) u84 84) u112 112),Z1287,Z1287⟩,⟨Z2241,(R Z6131 u74 74),Z2241,Z2241⟩,⟨Z3002,Z6855,Z3002,Z3002⟩⟩,⟨⟨Z476,(R Z4006 u96 96),(R (R Z7725 u30 30) u94 94),Z476⟩,⟨Z1493,(R Z5333 u106 106),Z1493,Z1493⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6346,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3139 63),(R (R (R (R Z7042 u30 30) u74 74) u82 82) u94 94),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4694 u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1838,(R (R Z5713 u96 96) u112 112),Z1838,Z1838⟩,⟨Z2652,Z6559,Z2652,Z2652⟩,⟨(R u63 Z3272 63),(R (R (R Z7177 u30 30) u82 82) u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3614,(R (R Z7348 u30 30) u94 94),(R u65 Z62 65)⟩,⟨Z1086,Z5151,Z1086,Z1086⟩,⟨Z2122,Z6011,Z2122,Z2122⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6754 u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u102 Z293 102),Z3773,Z7646,(R u102 Z293 102)⟩,⟨(R (R (R Z1335 u74 74) u82 82) u94 94),(R (R Z5250 u20 20) u84 84),(R (R (R Z1335 u74 74) u82 82) u94 94),(R (R (R Z1335 u74 74) u82 82) u94 94)⟩,⟨(R Z2268 u12 12),(R Z6166 u74 74),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u127 Z3045 127),(R (R (R Z6906 u30 30) u82 82) u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4189 u20 20) u84 84),Z7756,(R u79 Z550 79)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5402 u106 106),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2524 49),Z6455,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3199 u30 30),(R Z7097 u74 74),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z4780 u20 20) u84 84) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 Z1857 104),Z5763,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2690,Z6600,Z2690,Z2690⟩,⟨Z3328,(R Z7222 u82 82),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3647,(R (R Z7435 u30 30) u94 94),(R u65 Z126 65)⟩,⟨Z1168,Z5184,Z1168,Z1168⟩,⟨Z2145,Z6054,Z2145,Z2145⟩,⟨Z2912,(R (R Z6807 u30 30) u94 94),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z346 79),Z3830,Z7674,(R u79 Z346 79)⟩,⟨Z1371,(R (R (R Z5270 u20 20) u84 84) u106 106),Z1371,Z1371⟩,⟨Z2338,(R Z6203 u82 82),Z2338,Z2338⟩,⟨Z3092,(R (R Z6960 u30 30) u94 94),Z3092,Z3092⟩⟩,⟨⟨(R u76 Z616 76),(R (R (R Z4227 u20 20) u84 84) u106 106),Z7791,(R u76 Z616 76)⟩,⟨(R u102 Z1750 102),(R Z5541 u96 96),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u49 Z2542 49),(R (R Z6499 u30 30) u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3233 63),(R (R (R Z7119 u30 30) u74 74) u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4857 u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1899 102),(R Z5818 u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2743 113),Z6660,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3417,(R (R (R Z7242 u30 30) u82 82) u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3701,Z7573,(R u76 Z185 76)⟩,⟨Z1247,(R (R Z5206 u20 20) u84 84),Z1247,Z1247⟩,⟨Z2191,Z6095,Z2191,Z2191⟩,⟨Z2961,(R (R Z6835 u30 30) u94 94),Z2961,Z2961⟩⟩,⟨⟨(R u88 Z396 88),Z3874,(R (R Z7695 u30 30) u94 94),(R u88 Z396 88)⟩,⟨(R (R Z1418 u12 12) u20 20),(R (R Z5298 u20 20) u84 84),(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨Z2360,(R (R Z6252 u30 30) u94 94),Z2360,Z2360⟩,⟨Z3112,(R (R Z6991 u30 30) u94 94),Z3112,Z3112⟩⟩,⟨⟨Z671,(R Z4470 u96 96),Z7850,Z671⟩,⟨Z1810,Z5576,Z1810,Z1810⟩,⟨(R Z2593 u82 82),(R (R Z6526 u30 30) u94 94),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u127 Z3255 127),(R Z7142 u74 74),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z943,(R (R Z5057 u20 20) u84 84),Z943,Z943⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R Z5849 u106 106) u112 112),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z2788,Z6700,Z2788,Z2788⟩,⟨Z3498,(R Z7262 u82 82),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3517,(R Z7271 u82 82),(R u1 Z5 1)⟩,⟨(R Z964 u84 84),(R (R Z5065 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u102 Z1975 102),Z5855,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2794,Z6712,Z2794,Z2794⟩⟩,⟨⟨(R u1 Z213 1),Z3716,(R (R Z7583 u30 30) u94 94),(R u1 Z213 1)⟩,⟨Z1264,(R (R Z5212 u20 20) u84 84),Z1264,Z1264⟩,⟨Z2218,(R (R Z6104 u74 74) u82 82),Z2218,Z2218⟩,⟨Z2978,Z6842,Z2978,Z2978⟩⟩,⟨⟨(R u1 Z411 1),Z3881,(R (R Z7703 u30 30) u94 94),(R u1 Z411 1)⟩,⟨(R u76 Z1436 76),(R (R (R Z5303 u20 20) u84 84) u112 112),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R Z2370 u38 38),Z6279,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3117,Z7004,Z3117,Z3117⟩⟩,⟨⟨(R Z695 u30 30),(R Z4522 u96 96),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1817,(R (R Z5604 u96 96) u112 112),Z1817,Z1817⟩,⟨(R u113 Z2621 113),Z6534,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3260 127),(R Z7161 u74 74),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z35,Z3582,Z7305,Z35⟩,⟨Z1063,Z5110,Z1063,Z1063⟩,⟨(R u104 (R u102 Z2069 102) 104),(R (R Z5986 u30 30) u94 94),(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u127 Z2846 127),(R Z6740 u74 74),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z275,Z3756,Z7630,Z275⟩,⟨Z1296,(R (R (R Z5236 u20 20) u84 84) u96 96),Z1296,Z1296⟩,⟨Z2247,(R Z6146 u74 74),Z2247,Z2247⟩,⟨Z3013,Z6874,Z3013,Z3013⟩⟩,⟨⟨(R Z482 u12 12),(R Z4034 u112 112),(R (R Z7730 u30 30) u94 94),(R Z482 u12 12)⟩,⟨Z1499,(R (R Z5366 u96 96) u106 106),Z1499,Z1499⟩,⟨Z2477,Z6418,Z2477,Z2477⟩,⟨(R u127 Z3154 127),(R (R Z7049 u74 74) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4758,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1846,(R (R Z5732 u96 96) u106 106),Z1846,Z1846⟩,⟨(R Z2669 u20 20),Z6570,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨(R u127 Z3295 127),(R Z7186 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3619,Z7353,(R u1 Z89 1)⟩,⟨(R (R Z1127 u82 82) u94 94),Z5156,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R Z2133 u106 106),Z6022,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u104 Z2891 104),(R Z6760 u82 82),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u15 Z309 15),Z3800,Z7651,(R u15 Z309 15)⟩,⟨(R (R (R Z1340 u74 74) u82 82) u94 94),(R (R Z5256 u20 20) u84 84),(R (R (R Z1340 u74 74) u82 82) u94 94),(R (R (R Z1340 u74 74) u82 82) u94 94)⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z6188 u82 82),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u127 Z3057 127),(R Z6916 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4202 u20 20) u84 84),Z7761,(R u76 Z599 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5414 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2529 113),Z6471,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3209,(R Z7105 u74 74),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z761 15),(R Z4815 u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 Z1862 104),(R Z5772 u106 106),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R Z2698 u84 84),Z6614,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3372,(R Z7228 u82 82),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z139,Z3663,Z7444,Z139⟩,⟨(R u88 Z1218 88),(R (R Z5194 u20 20) u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2150,Z6064,Z2150,Z2150⟩,⟨(R u49 Z2927 49),Z6819,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z374 u24 24),Z3848,Z7683,(R Z374 u24 24)⟩,⟨Z1388,(R (R Z5275 u20 20) u84 84),Z1388,Z1388⟩,⟨Z2343,(R Z6216 u82 82),Z2343,Z2343⟩,⟨Z3097,Z6978,Z3097,Z3097⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4238 u20 20) u84 84) u112 112),Z7833,(R u15 Z634 15)⟩,⟨Z1770,Z5550,Z1770,Z1770⟩,⟨(R u49 Z2547 49),(R (R Z6511 u30 30) u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3239 63),(R (R (R Z7125 u30 30) u74 74) u94 94),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z885 u20 20),(R Z4883 u106 106),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5826,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2757,Z6670,Z2757,Z2757⟩,⟨Z3458,(R (R (R Z7247 u30 30) u82 82) u94 94),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3536,(R Z7282 u82 82),(R u1 Z12 1)⟩,⟨Z969,(R (R (R Z5069 u20 20) u84 84) u112 112),Z969,Z969⟩,⟨(R u104 Z2004 104),Z5867,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u102 Z2798 102),Z6719,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u65 Z232 65),Z3725,(R (R Z7587 u30 30) u94 94),(R u65 Z232 65)⟩,⟨Z1273,(R (R Z5222 u20 20) u84 84),Z1273,Z1273⟩,⟨Z2229,(R Z6120 u74 74),Z2229,Z2229⟩,⟨Z2988,Z6846,Z2988,Z2988⟩⟩,⟨⟨(R u65 Z446 65),Z3895,(R (R Z7711 u30 30) u94 94),(R u65 Z446 65)⟩,⟨Z1465,(R (R (R Z5308 u20 20) u84 84) u112 112),Z1465,Z1465⟩,⟨Z2384,Z6298,Z2384,Z2384⟩,⟨Z3121,Z7023,Z3121,Z3121⟩⟩,⟨⟨(R Z719 u74 74),(R Z4542 u96 96),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1822,(R Z5639 u112 112),Z1822,Z1822⟩,⟨(R u113 Z2632 113),Z6540,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u63 Z3265 63),(R Z7165 u74 74),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3589,Z7335,(R u1 Z39 1)⟩,⟨Z1071,(R Z5131 u106 106),Z1071,Z1071⟩,⟨Z2084,Z5991,Z2084,Z2084⟩,⟨(R u127 Z2852 127),(R Z6745 u74 74),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z284,Z3761,(R (R Z7635 u30 30) u94 94),Z284⟩,⟨Z1303,(R (R Z5241 u20 20) u84 84),Z1303,Z1303⟩,⟨Z2254,(R Z6152 u74 74),Z2254,Z2254⟩,⟨(R Z3017 u106 106),Z6879,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z512,(R Z4146 u96 96),Z7737,Z512⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5376,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2510 49),Z6434,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3165 127),(R Z7056 u74 74),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4768 u20 20) u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 Z1850 104),(R (R Z5737 u96 96) u106 106),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2673 u20 20),Z6584,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3319,(R Z7193 u82 82),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3635,Z7367,(R u1 Z100 1)⟩,⟨(R Z1153 u24 24),(R Z5173 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2138,(R Z6032 u74 74),Z2138,Z2138⟩,⟨(R u88 Z2898 88),(R (R Z6768 u30 30) u94 94),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u79 Z328 79),Z3816,Z7657,(R u79 Z328 79)⟩,⟨Z1355,(R (R (R Z5262 u20 20) u84 84) u96 96),Z1355,Z1355⟩,⟨Z2304,(R Z6194 u82 82),Z2304,Z2304⟩,⟨Z3068,Z6930,Z3068,Z3068⟩⟩,⟨⟨(R u76 Z609 76),(R (R (R Z4211 u20 20) u84 84) u96 96),Z7766,(R u76 Z609 76)⟩,⟨Z1712,(R Z5514 u106 106),Z1712,Z1712⟩,⟨(R u113 Z2533 113),Z6483,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3224,(R Z7112 u74 74),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z768 15),(R Z4831 u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1871,Z5781,Z1871,Z1871⟩,⟨(R u49 Z2707 49),Z6622,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3380,(R Z7234 u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3670,Z7458,(R Z163 u12 12)⟩,⟨(R u88 (R Z1231 u84 84) 88),(R (R Z5198 u20 20) u84 84),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2154,Z6078,Z2154,Z2154⟩,⟨(R u113 Z2946 113),Z6827,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3860,Z7687,(R (R Z379 u24 24) u40 40)⟩,⟨Z1393,(R (R Z5291 u20 20) u84 84),Z1393,Z1393⟩,⟨Z2348,(R Z6223 u82 82),Z2348,Z2348⟩,⟨Z3105,(R (R Z6983 u30 30) u94 94),Z3105,Z3105⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4250 u20 20) u84 84),Z7840,(R u79 Z648 79)⟩,⟨Z1788,(R Z5566 u106 106),Z1788,Z1788⟩,⟨(R u49 Z2551 49),(R (R Z6516 u30 30) u94 94),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3248 127),(R Z7131 u74 74),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z889,(R Z4888 u106 106),Z889,Z889⟩,⟨(R u102 Z1957 102),(R (R Z5839 u106 106) u112 112),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2776 u38 38),Z6679,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3465,(R Z7253 u82 82),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3553,(R Z7286 u82 82),(R u65 Z21 65)⟩,⟨Z1038,Z5074,Z1038,Z1038⟩,⟨(R u104 Z2010 104),Z5954,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z2814 63),Z6726,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z244,Z3733,Z7601,Z244⟩,⟨Z1283,(R (R (R Z5228 u20 20) u84 84) u106 106),Z1283,Z1283⟩,⟨Z2237,(R (R (R Z6126 u30 30) u74 74) u94 94),Z2237,Z2237⟩,⟨Z2992,Z6852,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z3982 u20 20) u84 84),(R (R Z7722 u30 30) u94 94),(R u65 Z452 65)⟩,⟨Z1490,(R (R Z5312 u20 20) u84 84),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6318,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3127 63),Z7034,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),(R Z4654 u106 106),(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨Z1832,(R Z5688 u106 106),Z1832,Z1832⟩,⟨(R u113 Z2636 113),Z6552,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u63 Z3269 63),(R Z7171 u74 74),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3595,(R (R Z7344 u30 30) u94 94),(R u1 Z43 1)⟩,⟨Z1076,(R (R Z5144 u96 96) u112 112),Z1076,Z1076⟩,⟨Z2107,Z5998,Z2107,Z2107⟩,⟨Z2870,(R Z6751 u82 82),Z2870,Z2870⟩⟩,⟨⟨Z290,Z3765,(R (R Z7641 u30 30) u94 94),Z290⟩,⟨(R Z1311 u30 30),(R (R Z5246 u20 20) u84 84),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2264 u12 12),(R Z6159 u74 74),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u63 Z3031 63),(R (R (R Z6890 u30 30) u74 74) u94 94),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4170,Z7743,(R u79 (R u76 Z543 76) 79)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5397 u106 106),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2517 49),Z6448,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3182,(R Z7067 u74 74),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4774 u20 20) u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1854,(R (R Z5749 u96 96) u112 112),Z1854,Z1854⟩,⟨Z2684,Z6591,Z2684,Z2684⟩,⟨Z3324,(R Z7217 u82 82),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3642,(R (R Z7423 u30 30) u94 94),(R u65 Z116 65)⟩,⟨(R u88 Z1159 88),(R Z5179 u112 112),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2142,Z6042,Z2142,Z2142⟩,⟨(R u88 Z2903 88),Z6784,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u79 Z341 79),Z3827,Z7664,(R u79 Z341 79)⟩,⟨Z1366,(R (R (R Z5266 u20 20) u84 84) u96 96),Z1366,Z1366⟩,⟨Z2327,(R Z6199 u82 82),Z2327,Z2327⟩,⟨Z3087,Z6937,Z3087,Z3087⟩⟩,⟨⟨(R u76 (R Z613 u74 74) 76),(R (R Z4222 u20 20) u84 84),Z7787,(R u76 (R Z613 u74 74) 76)⟩,⟨(R Z1735 u38 38),(R (R Z5535 u96 96) u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2538 113),(R (R Z6494 u30 30) u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R Z3228 u94 94),(R Z7116 u74 74),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z811,(R (R Z4852 u96 96) u106 106),Z811,Z811⟩,⟨(R Z1894 u38 38),(R Z5785 u112 112),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2733 113),Z6654,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3397,(R (R (R Z7238 u30 30) u82 82) u94 94),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z3686,Z7486,(R (R Z167 u12 12) u20 20)⟩,⟨Z1235,(R (R Z5203 u20 20) u84 84),Z1235,Z1235⟩,⟨Z2159,Z6087,Z2159,Z2159⟩,⟨(R u113 Z2955 113),(R (R Z6831 u30 30) u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u104 Z392 104),Z3866,(R (R Z7692 u30 30) u94 94),(R u104 Z392 104)⟩,⟨Z1401,(R (R (R Z5295 u20 20) u84 84) u106 106),Z1401,Z1401⟩,⟨Z2354,(R Z6230 u82 82),Z2354,Z2354⟩,⟨Z3109,(R (R Z6988 u30 30) u94 94),Z3109,Z3109⟩⟩,⟨⟨(R u79 Z659 79),(R Z4298 u112 112),Z7845,(R u79 Z659 79)⟩,⟨Z1797,(R Z5571 u106 106),Z1797,Z1797⟩,⟨(R u113 Z2572 113),(R (R Z6521 u30 30) u94 94),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3252 127),(R Z7135 u74 74),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z939 u20 20),(R Z4898 u112 112),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5846 u106 106),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z2781,Z6691,Z2781,Z2781⟩,⟨Z3493,(R Z7259 u82 82),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3572,(R Z7290 u82 82),(R u65 Z26 65)⟩,⟨Z1052,Z5092,Z1052,Z1052⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z5963 u82 82),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u127 Z2834 127),(R Z6735 u74 74),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z258,Z3745,Z7620,Z258⟩,⟨Z1288,(R (R Z5232 u20 20) u84 84),Z1288,Z1288⟩,⟨Z2242,(R Z6132 u74 74),Z2242,Z2242⟩,⟨Z3004,Z6859,Z3004,Z3004⟩⟩,⟨⟨Z477,Z4010,(R (R Z7726 u30 30) u94 94),Z477⟩,⟨(R Z1494 u94 94),(R Z5336 u112 112),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6406 u30 30) u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3140 63),(R (R Z7043 u74 74) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4710 u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1839 u40 40),(R Z5715 u96 96),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2655,Z6562,Z2655,Z2655⟩,⟨(R u63 Z3273 63),(R Z7179 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3615,(R (R Z7349 u30 30) u94 94),(R u65 Z65 65)⟩,⟨Z1095,Z5152,Z1095,Z1095⟩,⟨Z2125,Z6014,Z2125,Z2125⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6755 u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z294,Z3774,Z7647,Z294⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R (R Z5251 u20 20) u84 84) u106 106),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2276,(R Z6168 u74 74),Z2276,Z2276⟩,⟨(R u127 Z3049 127),(R Z6907 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4190 u20 20) u84 84),Z7757,(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5404 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2525 113),Z6456,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R Z3200 u30 30),(R Z7098 u74 74),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4781 u20 20) u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1858,(R Z5764 u112 112),Z1858,Z1858⟩,⟨Z2694,Z6606,Z2694,Z2694⟩,⟨Z3351,(R Z7223 u82 82),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3649,(R (R Z7439 u30 30) u94 94),(R u65 Z127 65)⟩,⟨Z1174,Z5186,Z1174,Z1174⟩,⟨Z2146,(R (R Z6058 u30 30) u94 94),Z2146,Z2146⟩,⟨(R u49 Z2914 49),Z6812,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z349,Z3831,Z7676,Z349⟩,⟨Z1375,(R (R Z5271 u20 20) u84 84),Z1375,Z1375⟩,⟨Z2339,(R Z6210 u82 82),Z2339,Z2339⟩,⟨Z3093,(R (R Z6971 u30 30) u94 94),Z3093,Z3093⟩⟩,⟨⟨(R u76 (R Z617 u74 74) 76),(R (R (R Z4228 u20 20) u84 84) u106 106),Z7792,(R u76 (R Z617 u74 74) 76)⟩,⟨(R u102 Z1751 102),(R Z5544 u106 106),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2543 49),(R (R Z6500 u30 30) u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3234 63),(R (R (R Z7120 u30 30) u74 74) u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4861 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1901 102),(R (R Z5819 u106 106) u112 112),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2744 113),Z6662,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3418,(R (R (R Z7243 u30 30) u82 82) u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3703,Z7574,(R Z190 u84 84)⟩,⟨Z1248,(R (R Z5207 u20 20) u84 84),Z1248,Z1248⟩,⟨Z2193,Z6098,Z2193,Z2193⟩,⟨Z2965,(R (R Z6836 u30 30) u94 94),Z2965,Z2965⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3875,(R (R Z7696 u30 30) u94 94),(R u104 (R u88 Z398 88) 104)⟩,⟨(R (R Z1420 u12 12) u20 20),(R (R (R Z5299 u20 20) u84 84) u112 112),(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨Z2361,Z6255,Z2361,Z2361⟩,⟨Z3113,Z6992,Z3113,Z3113⟩⟩,⟨⟨Z682,Z4482,Z7851,Z682⟩,⟨Z1812,(R Z5577 u112 112),Z1812,Z1812⟩,⟨Z2594,(R (R Z6527 u30 30) u94 94),Z2594,Z2594⟩,⟨(R u127 Z3256 127),(R Z7144 u74 74),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z960,(R (R Z5059 u20 20) u84 84),Z960,Z960⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5850 u106 106),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u102 Z2789 102),Z6702,(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3500,(R Z7263 u82 82),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3521,(R Z7278 u82 82),(R u1 Z7 1)⟩,⟨(R Z965 u84 84),(R (R (R Z5066 u20 20) u84 84) u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1977,(R Z5858 u112 112),Z1977,Z1977⟩,⟨(R u102 Z2795 102),(R Z6713 u74 74),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u65 Z221 65),Z3718,(R (R Z7584 u30 30) u94 94),(R u65 Z221 65)⟩,⟨Z1265,(R (R Z5214 u20 20) u84 84),Z1265,Z1265⟩,⟨Z2219,(R Z6107 u74 74),Z2219,Z2219⟩,⟨Z2981,Z6843,Z2981,Z2981⟩⟩,⟨⟨(R u1 Z414 1),Z3882,(R (R Z7704 u30 30) u94 94),(R u1 Z414 1)⟩,⟨(R (R Z1442 u84 84) u96 96),(R (R Z5304 u20 20) u84 84),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R Z2372 u38 38),Z6283,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3118,Z7006,Z3118,Z3118⟩⟩,⟨⟨Z706,(R (R Z4525 u96 96) u106 106),Z706,Z706⟩,⟨Z1818,(R Z5613 u112 112),Z1818,Z1818⟩,⟨(R u113 Z2622 113),Z6535,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3261 127),(R Z7162 u74 74),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3583,(R (R Z7321 u30 30) u94 94),(R u1 Z36 1)⟩,⟨Z1064,(R Z5111 u112 112),Z1064,Z1064⟩,⟨(R u104 (R u102 Z2072 102) 104),(R (R Z5987 u30 30) u94 94),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u127 Z2847 127),(R Z6742 u74 74),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z281,Z3758,Z7631,Z281⟩,⟨Z1297,(R (R Z5237 u20 20) u84 84),Z1297,Z1297⟩,⟨Z2248,(R Z6148 u74 74),Z2248,Z2248⟩,⟨(R Z3014 u106 106),Z6875,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R Z483 u12 12),Z4046,(R (R Z7731 u30 30) u94 94),(R Z483 u12 12)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5371 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2478 u40 40),Z6428,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3162 127),(R (R Z7050 u74 74) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4761 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1847,(R (R Z5733 u96 96) u106 106),Z1847,Z1847⟩,⟨(R Z2670 u20 20),Z6571,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨(R (R Z3316 u96 96) u112 112),(R Z7190 u82 82),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3620,Z7356,(R u1 Z90 1)⟩,⟨Z1129,(R Z5165 u106 106),Z1129,Z1129⟩,⟨(R Z2134 u106 106),Z6023,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u88 Z2892 88),(R Z6761 u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u15 Z314 15),Z3810,Z7652,(R u15 Z314 15)⟩,⟨Z1341,(R (R (R Z5258 u20 20) u84 84) u96 96),Z1341,Z1341⟩,⟨Z2295,(R (R (R Z6190 u30 30) u82 82) u94 94),Z2295,Z2295⟩,⟨(R u127 Z3061 127),Z6920,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u76 Z600 76),(R (R Z4206 u20 20) u84 84),Z7762,(R u76 Z600 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5424 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2530 113),Z6475,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3214,(R (R (R Z7107 u30 30) u74 74) u94 94),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z762 15),(R Z4819 u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 Z1863 104),(R Z5773 u106 106),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R Z2699 u84 84),Z6615,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3375,(R Z7229 u82 82),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z141,Z3665,Z7448,Z141⟩,⟨(R u88 Z1224 88),(R (R Z5195 u20 20) u84 84),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2151,Z6066,Z2151,Z2151⟩,⟨(R u49 Z2932 49),Z6820,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3849,Z7684,(R (R Z376 u24 24) u40 40)⟩,⟨Z1389,(R (R Z5276 u20 20) u84 84),Z1389,Z1389⟩,⟨Z2344,(R Z6218 u82 82),Z2344,Z2344⟩,⟨Z3099,Z6979,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4240 u20 20) u84 84) u112 112),Z7835,(R u79 Z645 79)⟩,⟨Z1782,(R Z5559 u106 106),Z1782,Z1782⟩,⟨(R u49 Z2548 49),(R (R Z6512 u30 30) u94 94),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3241 63),(R (R (R Z7126 u30 30) u74 74) u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z886 u20 20),(R Z4884 u106 106),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5828 u112 112),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2764,Z6672,Z2764,Z2764⟩,⟨Z3460,(R Z7248 u82 82),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3540,(R Z7283 u82 82),(R u1 Z18 1)⟩,⟨Z1023,(R (R Z5070 u20 20) u84 84),Z1023,Z1023⟩,⟨(R u104 Z2006 104),(R Z5869 u112 112),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u102 Z2799 102),(R (R Z6720 u30 30) u94 94),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u65 Z237 65),Z3726,Z7592,(R u65 Z237 65)⟩,⟨Z1274,(R (R (R Z5224 u20 20) u84 84) u96 96),Z1274,Z1274⟩,⟨Z2230,(R Z6122 u74 74),Z2230,Z2230⟩,⟨Z2989,Z6847,Z2989,Z2989⟩⟩,⟨⟨(R u65 Z447 65),Z3903,(R (R Z7718 u30 30) u94 94),(R u65 Z447 65)⟩,⟨Z1467,(R (R (R Z5309 u20 20) u84 84) u112 112),Z1467,Z1467⟩,⟨(R u102 Z2394 102),(R (R Z6306 u30 30) u94 94),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3122,Z7028,Z3122,Z3122⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),(R Z4546 u96 96),(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨Z1826,(R Z5648 u112 112),Z1826,Z1826⟩,⟨(R u113 Z2633 113),Z6547,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u63 Z3266 63),(R Z7166 u74 74),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3591,Z7337,(R u1 Z40 1)⟩,⟨Z1072,(R Z5138 u96 96),Z1072,Z1072⟩,⟨Z2099,Z5992,Z2099,Z2099⟩,⟨Z2855,(R Z6746 u74 74),Z2855,Z2855⟩⟩,⟨⟨Z287,Z3762,(R (R Z7638 u30 30) u94 94),Z287⟩,⟨Z1304,(R (R (R Z5243 u20 20) u84 84) u112 112),Z1304,Z1304⟩,⟨Z2256,(R Z6154 u74 74),Z2256,Z2256⟩,⟨Z3018,Z6881,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z524 15),Z4158,Z7738,(R u15 Z524 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5378 u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2511 49),Z6438,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3166 127),(R (R (R Z7057 u30 30) u74 74) u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4770 u20 20) u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 Z1851 104),(R (R Z5739 u96 96) u112 112),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2678,Z6586,Z2678,Z2678⟩,⟨Z3320,(R Z7197 u82 82),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3637,Z7387,(R u1 Z101 1)⟩,⟨(R Z1154 u24 24),(R (R Z5174 u106 106) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2139,(R Z6034 u82 82),Z2139,Z2139⟩,⟨(R u88 Z2900 88),Z6777,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u79 Z331 79),Z3817,Z7658,(R u79 Z331 79)⟩,⟨Z1356,(R (R (R Z5263 u20 20) u84 84) u96 96),Z1356,Z1356⟩,⟨Z2318,(R Z6195 u82 82),Z2318,Z2318⟩,⟨Z3071,Z6934,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z610 76),(R (R (R Z4212 u20 20) u84 84) u96 96),Z7767,(R u76 Z610 76)⟩,⟨Z1726,(R Z5517 u112 112),Z1726,Z1726⟩,⟨(R u113 Z2534 113),Z6487,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R Z3225 u94 94),(R Z7113 u74 74),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4834 u112 112),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1887,Z5782,Z1887,Z1887⟩,⟨(R u49 Z2719 49),Z6623,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3392,(R Z7235 u82 82),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3680,Z7459,(R Z164 u20 20)⟩,⟨(R (R u88 Z1232 88) u96 96),(R (R Z5200 u20 20) u84 84),(R (R u88 Z1232 88) u96 96),(R (R u88 Z1232 88) u96 96)⟩,⟨Z2155,Z6080,Z2155,Z2155⟩,⟨(R u113 Z2947 113),Z6828,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u88 Z382 88),Z3861,(R (R Z7688 u30 30) u94 94),(R u88 Z382 88)⟩,⟨Z1394,(R (R (R Z5292 u20 20) u84 84) u106 106),Z1394,Z1394⟩,⟨Z2349,(R Z6226 u82 82),Z2349,Z2349⟩,⟨Z3106,(R (R Z6984 u30 30) u94 94),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z656 79),Z4262,Z7841,(R u79 Z656 79)⟩,⟨Z1789,(R Z5567 u106 106),Z1789,Z1789⟩,⟨(R u113 Z2568 113),(R (R Z6518 u30 30) u94 94),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3249 127),(R Z7132 u74 74),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z917,(R Z4890 u112 112),Z917,Z917⟩,⟨(R u102 Z1959 102),(R Z5840 u106 106),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2777 u38 38),Z6683,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3488,(R Z7254 u82 82),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3559,(R Z7287 u82 82),(R u65 Z22 65)⟩,⟨Z1046,(R Z5084 u112 112),Z1046,Z1046⟩,⟨Z2029,(R Z5958 u74 74),Z2029,Z2029⟩,⟨(R u63 Z2815 63),Z6728,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z247,Z3735,Z7604,Z247⟩,⟨Z1285,(R (R Z5229 u20 20) u84 84),Z1285,Z1285⟩,⟨Z2238,(R (R (R Z6127 u30 30) u74 74) u94 94),Z2238,Z2238⟩,⟨Z2995,Z6853,Z2995,Z2995⟩⟩,⟨⟨(R Z455 u74 74),Z3986,(R (R Z7723 u30 30) u94 94),(R Z455 u74 74)⟩,⟨Z1491,(R Z5329 u96 96),Z1491,Z1491⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6338,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3128 63),Z7035,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4658 u106 106) u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1833,(R (R Z5689 u106 106) u112 112),Z1833,Z1833⟩,⟨Z2645,Z6555,Z2645,Z2645⟩,⟨(R u63 Z3270 63),(R Z7175 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3596,(R (R Z7345 u30 30) u94 94),(R u1 Z44 1)⟩,⟨Z1082,(R Z5145 u96 96),Z1082,Z1082⟩,⟨Z2108,Z5999,Z2108,Z2108⟩,⟨(R Z2880 u40 40),(R Z6752 u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u102 Z291 102),Z3769,(R (R Z7642 u30 30) u94 94),(R u102 Z291 102)⟩,⟨(R Z1314 u30 30),(R (R (R Z5247 u20 20) u84 84) u96 96),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R Z2265 u12 12),(R Z6162 u74 74),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R u63 Z3036 63),(R Z6891 u74 74),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4174 u112 112),Z7754,(R u79 (R u76 Z544 76) 79)⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R Z5399 u106 106) u112 112),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u49 Z2518 49),(R (R Z6450 u30 30) u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3191,(R (R (R Z7071 u30 30) u74 74) u94 94),Z3191,Z3191⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z4777 u20 20) u84 84) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 Z1855 104),(R Z5751 u96 96),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2685,Z6594,Z2685,Z2685⟩,⟨Z3325,(R Z7218 u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3644,Z7432,(R u65 Z117 65)⟩,⟨(R u88 Z1161 88),Z5181,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2143,Z6050,Z2143,Z2143⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6790,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u79 Z343 79),Z3828,Z7665,(R u79 Z343 79)⟩,⟨Z1369,(R (R (R Z5267 u20 20) u84 84) u96 96),Z1369,Z1369⟩,⟨Z2328,(R Z6200 u82 82),Z2328,Z2328⟩,⟨Z3088,Z6941,Z3088,Z3088⟩⟩,⟨⟨(R u76 (R Z614 u74 74) 76),(R (R (R Z4225 u20 20) u84 84) u106 106),Z7788,(R u76 (R Z614 u74 74) 76)⟩,⟨Z1736,(R Z5537 u96 96),Z1736,Z1736⟩,⟨(R u113 Z2540 113),(R (R Z6495 u30 30) u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R Z3229 u94 94),(R Z7117 u74 74),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4853 u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1896 u38 38),Z5788,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2738 113),Z6655,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3399,(R (R (R Z7239 u30 30) u82 82) u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3688,(R (R Z7567 u30 30) u94 94),(R u76 Z176 76)⟩,⟨Z1236,(R (R (R Z5204 u20 20) u84 84) u112 112),Z1236,Z1236⟩,⟨Z2162,Z6090,Z2162,Z2162⟩,⟨(R u113 Z2956 113),(R (R Z6833 u30 30) u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u88 Z393 88),Z3868,(R (R Z7693 u30 30) u94 94),(R u88 Z393 88)⟩,⟨Z1407,(R (R (R Z5296 u20 20) u84 84) u106 106),Z1407,Z1407⟩,⟨Z2355,(R Z6232 u82 82),Z2355,Z2355⟩,⟨Z3110,(R (R Z6989 u30 30) u94 94),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z660 79),Z4302,Z7846,(R u79 Z660 79)⟩,⟨Z1799,(R Z5573 u112 112),Z1799,Z1799⟩,⟨(R u113 Z2573 113),(R (R Z6522 u30 30) u94 94),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3253 127),(R Z7136 u74 74),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z940 u20 20),(R Z4899 u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R Z5847 u106 106) u112 112),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2783,Z6695,Z2783,Z2783⟩,⟨Z3495,(R Z7260 u82 82),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3575,(R Z7291 u82 82),(R u65 Z28 65)⟩,⟨Z1053,Z5105,Z1053,Z1053⟩,⟨(R u104 Z2063 104),(R Z5964 u82 82),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u127 Z2837 127),(R (R (R Z6737 u30 30) u74 74) u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z261,Z3746,Z7623,Z261⟩,⟨Z1290,(R (R Z5233 u20 20) u84 84),Z1290,Z1290⟩,⟨Z2243,(R Z6135 u74 74),Z2243,Z2243⟩,⟨Z3006,Z6861,Z3006,Z3006⟩⟩,⟨⟨Z478,Z4018,(R (R Z7727 u30 30) u94 94),Z478⟩,⟨(R Z1495 u94 94),Z5339,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6408 u30 30) u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3151 127),(R (R Z7044 u74 74) u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4714 u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1840 u40 40),(R Z5716 u96 96),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨Z2661,Z6563,Z2661,Z2661⟩,⟨(R u63 Z3274 63),(R Z7182 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3616,(R (R Z7350 u30 30) u94 94),(R u65 Z68 65)⟩,⟨(R u88 Z1105 88),(R Z5153 u112 112),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2128,Z6015,Z2128,Z2128⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6756 u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z300,Z3793,Z7648,Z300⟩,⟨(R (R Z1337 u74 74) u94 94),(R (R Z5252 u20 20) u84 84),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨(R u76 Z2277 76),(R Z6174 u82 82),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u127 Z3050 127),(R Z6908 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4191 u20 20) u84 84),Z7758,(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5406,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2526 113),Z6459,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R Z3201 u30 30),(R Z7101 u74 74),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4782 u20 20) u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1859,Z5766,Z1859,Z1859⟩,⟨(R Z2695 u84 84),Z6607,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3352,(R Z7224 u82 82),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3651,(R (R Z7440 u30 30) u94 94),(R u65 Z128 65)⟩,⟨Z1181,(R Z5187 u112 112),Z1181,Z1181⟩,⟨Z2147,(R (R Z6059 u30 30) u94 94),Z2147,Z2147⟩,⟨(R u49 Z2917 49),Z6814,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z353,Z3832,Z7677,Z353⟩,⟨Z1376,(R (R Z5272 u20 20) u84 84),Z1376,Z1376⟩,⟨Z2340,(R Z6211 u82 82),Z2340,Z2340⟩,⟨Z3094,Z6972,Z3094,Z3094⟩⟩,⟨⟨Z618,(R (R Z4230 u20 20) u84 84),Z7794,Z618⟩,⟨(R u102 Z1757 102),Z5545,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u49 Z2544 49),(R (R Z6502 u30 30) u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3235 63),(R (R (R Z7122 u30 30) u74 74) u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4862,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1906 102),(R Z5821 u106 106),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2745 113),Z6663,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3420,(R (R (R Z7244 u30 30) u82 82) u94 94),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z194,Z3707,Z7575,Z194⟩,⟨Z1254,(R (R Z5208 u20 20) u84 84),Z1254,Z1254⟩,⟨Z2212,Z6100,Z2212,Z2212⟩,⟨Z2968,(R (R Z6837 u30 30) u94 94),Z2968,Z2968⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3877,(R (R Z7700 u30 30) u94 94),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u76 Z1423 76),(R (R Z5300 u20 20) u84 84),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2364,Z6256,Z2364,Z2364⟩,⟨Z3114,Z6996,Z3114,Z3114⟩⟩,⟨⟨Z689,Z4494,Z7852,Z689⟩,⟨Z1813,(R Z5581 u112 112),Z1813,Z1813⟩,⟨(R u49 Z2597 49),(R (R Z6530 u30 30) u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3257 127),(R Z7158 u74 74),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z961,(R (R Z5060 u20 20) u84 84),Z961,Z961⟩,⟨(R u102 Z1967 102),(R Z5851 u106 106),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2790,Z6703,Z2790,Z2790⟩,⟨Z3501,(R Z7264 u82 82),Z3501,Z3501⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34625 ok34625)
