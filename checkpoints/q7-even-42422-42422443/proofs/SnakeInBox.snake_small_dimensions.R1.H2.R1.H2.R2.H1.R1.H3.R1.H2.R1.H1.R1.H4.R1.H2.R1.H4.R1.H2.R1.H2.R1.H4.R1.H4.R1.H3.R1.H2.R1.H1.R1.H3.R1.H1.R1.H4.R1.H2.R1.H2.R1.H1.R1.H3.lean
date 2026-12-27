import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s24013 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8053588003) (lf 8560226102284798001212) (lf 57349)) (node (lf 8486322024707362447522) (lf 94566322110508) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1053955576127045770) (lf 105015306240036) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13872528070710125199416) (lf 9003001974662858768392) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1138699) (lf 1080959575597105168) (lf 1138699) (lf 1138699)) (node (lf 103365704237196) (lf 102260353269818) (lf 103365704237196) (lf 103365704237196)) (node (lf 16309248211) (lf 1004413779524010034) (lf 16309248211) (lf 16309248211)) (node (lf 3178761) (lf 9003001976861882023948) (lf 3178761) (lf 3178761))) (node (node (lf 12013707411) (lf 774704902915325980) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 113257751363660) (lf 1499191) (lf 1499191)) (node (lf 106390194929471084095471648) (lf 1004418178912763974) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3244363) (lf 828755793682972708) (lf 3244363) (lf 3244363))) (node (node (lf 88521223348365) (lf 837761897721184296) (lf 88521223348365) (lf 88521223348365)) (node (lf 12685099164) (lf 76972189581324) (lf 12685099164) (lf 12685099164)) (node (lf 15772246187) (lf 9002677715489687502856) (lf 15772246187) (lf 15772246187)) (node (lf 107212852920336) (lf 9002839863767970807850) (lf 107212852920336) (lf 107212852920336)))) (node (node (node (lf 1597587) (lf 113262784675918) (lf 8560280149878373056580) (lf 1597587)) (node (lf 2751766537) (lf 927837185984954414) (lf 2751766537) (lf 2751766537)) (node (lf 1695823) (lf 114362027737124) (lf 1695823) (lf 1695823)) (node (lf 14020102025499227619420) (lf 882782497342259212) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 42333143932939) (lf 5100797968) (lf 42333143932939) (lf 42333143932939)) (node (lf 7583686697) (lf 5100863552) (lf 7583686697) (lf 7583686697)) (node (lf 2007189) (lf 909832140437930040) (lf 2007189) (lf 2007189)) (node (lf 3490077) (lf 7453250299084138692628) (lf 3490077) (lf 3490077))) (node (node (lf 1237139) (lf 837755300919853084) (lf 1237139) (lf 1237139)) (node (lf 9076653869361651826838) (lf 8053850198) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1089999768120737954) (lf 1098989372571549770) (lf 1089999768120737954) (lf 1089999768120737954)) (node (lf 3342675) (lf 990893079265738788) (lf 3342675) (lf 3342675))) (node (node (lf 221207) (lf 92367030386728) (lf 221207) (lf 221207)) (node (lf 565315) (lf 1004417075508805644) (lf 565315) (lf 565315)) (node (lf 16040943823) (lf 7305658325498614562824) (lf 16040943823) (lf 16040943823)) (node (lf 131954482479120) (lf 6936804531906789441586) (lf 131954482479120) (lf 131954482479120)))) (node (node (node (lf 10000375941) (lf 85768349646864) (lf 8560280153176907939914) (lf 10000375941)) (node (lf 1044936279962468488) (lf 95665833738286) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1712209) (lf 860288695038050342) (lf 1712209) (lf 1712209)) (node (lf 2105567) (lf 7305676342096147333132) (lf 2105567) (lf 2105567))) (node (node (lf 85771370446980) (lf 113254932774928) (lf 85771370446980) (lf 85771370446980)) (node (lf 11216124835160998084624) (lf 113257751363648) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 138003407855819) (lf 936852082962071612) (lf 138003407855819) (lf 138003407855819)) (node (lf 3326251) (lf 9002839851673342902292) (lf 3326251) (lf 3326251))) (node (node (lf 1319049) (lf 85769960652828) (lf 1319049) (lf 1319049)) (node (lf 94902964506261946789871642) (lf 105012487553032) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 15638257863) (lf 1098993765584724050) (lf 15638257863) (lf 15638257863)) (node (lf 3342691) (lf 1044943972181000228) (lf 3342691) (lf 3342691))) (node (node (lf 1564815) (lf 92367299215400) (lf 1564815) (lf 1564815)) (node (lf 43435608825863) (lf 1004396185324437524) (lf 43435608825863) (lf 43435608825863)) (node (lf 7852679251) (lf 7674674271766769500168) (lf 7852679251) (lf 7852679251)) (node (lf 783720904101576748) (lf 7453331383668640809016) (lf 783720904101576748) (lf 783720904101576748)))) (node (node (node (lf 11208417415) (lf 783720896249823248) (lf 11208417415) (lf 11208417415)) (node (lf 8633913990596238000266) (lf 100061330014262) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62128917192777) (lf 860290894329774122) (lf 62128917192777) (lf 62128917192777)) (node (lf 8658034801) (lf 9002857861673805905932) (lf 8658034801) (lf 8658034801))) (node (node (lf 9346855575561) (lf 131948912312336) (lf 9346855575561) (lf 9346855575561)) (node (lf 4094058533) (lf 119852807848008) (lf 4094058533) (lf 4094058533)) (node (lf 68725987057693) (lf 945863686705791044) (lf 68725987057693) (lf 68725987057693)) (node (lf 3506497) (lf 7748542319452104507412) (lf 3506497) (lf 3506497))) (node (node (lf 14698111115) (lf 783718698971414568) (lf 14698111115) (lf 14698111115)) (node (lf 1548349) (lf 936853734980976648) (lf 1548349) (lf 1548349)) (node (lf 16108036326) (lf 7674476113383164837896) (lf 16108036326) (lf 16108036326)) (node (lf 3506553) (lf 6936804525309719674918) (lf 3506553) (lf 3506553))) (node (node (lf 1466531) (lf 94563771875372) (lf 1466531) (lf 1466531)) (node (lf 44535120453641) (lf 936853735786283028) (lf 44535120453641) (lf 44535120453641)) (node (lf 2007282) (lf 8560172030501967134728) (lf 2007282) (lf 2007282)) (node (lf 107214061666350) (lf 8560226100085774745656) (lf 107214061666350) (lf 107214061666350))))) (node (node (node (node (lf 155655) (lf 10939760704) (lf 9003002003250161090620) (lf 155655)) (node (lf 1384489) (lf 981879285088993324) (lf 1384489) (lf 1384489)) (node (lf 51132727140427) (lf 122607894986788) (lf 51132727140427) (lf 51132727140427)) (node (lf 8389615675) (lf 6789068428839538032652) (lf 8389615675) (lf 8389615675))) (node (node (lf 9597722763) (lf 100060390408208) (lf 9597722763) (lf 9597722763)) (node (lf 131403384938639) (lf 102262634971194) (lf 131403384938639) (lf 131403384938639)) (node (lf 1810643) (lf 1004423675128807474) (lf 1810643) (lf 1810643)) (node (lf 3293449) (lf 846758097832935444) (lf 3293449) (lf 3293449))) (node (node (lf 7748434236364146507923) (lf 774704906136551452) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407757334) (lf 119854821228620) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 942181) (lf 1044943972181205062) (lf 942181) (lf 942181)) (node (lf 3375437) (lf 936842186350477348) (lf 3375437) (lf 3375437))) (node (node (lf 103914386137229) (lf 927833887450071080) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564735) (lf 860285394758287372) (lf 1564735) (lf 1564735)) (node (lf 16108044460) (lf 828737101985251336) (lf 16108044460) (lf 16108044460)) (node (lf 107214061027344) (lf 7674692304856976687146) (lf 107214061027344) (lf 107214061027344)))) (node (node (node (lf 1409359877) (lf 13087244374) (lf 8117477228414757322822) (lf 1409359877)) (node (lf 57727112224777) (lf 95665833639982) (lf 57727112224777) (lf 57727112224777)) (node (lf 100949364644900102929432590) (lf 122609640030244) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 14020102025498824769596) (lf 945832893064970252) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 42333143965709) (lf 6442975248) (lf 42333143965709) (lf 42333143965709)) (node (lf 4362444841) (lf 6443040832) (lf 4362444841) (lf 4362444841)) (node (lf 47834326425623) (lf 945857083193573432) (lf 47834326425623) (lf 47834326425623)) (node (lf 3522847) (lf 7231925398996240449556) (lf 3522847) (lf 3522847))) (node (node (lf 12282159239) (lf 85768349941788) (lf 12282159239) (lf 12282159239)) (node (lf 3825655849) (lf 122606687084582) (lf 3825655849) (lf 3825655849)) (node (lf 7852564549) (lf 1004418179583852624) (lf 7852564549) (lf 7852564549)) (node (lf 3391835) (lf 891816085010481188) (lf 3391835) (lf 3391835))) (node (node (lf 1319067) (lf 1080956277062467624) (lf 1319067) (lf 1319067)) (node (lf 1614019) (lf 1004423672578670604) (lf 1614019) (lf 1614019)) (node (lf 16040714415) (lf 9002758780282980319240) (lf 16040714415) (lf 16040714415)) (node (lf 783715955829489692) (lf 8560136024794692288562) (lf 783715955829489692) (lf 783715955829489692)))) (node (node (node (lf 1105927) (lf 774711497837576208) (lf 9003002014245277368400) (lf 1105927)) (node (lf 58827026554891) (lf 95665565384750) (lf 58827026554891) (lf 58827026554891)) (node (lf 44535523155985) (lf 1004413778718703654) (lf 44535523155985) (lf 44535523155985)) (node (lf 2056415) (lf 9002812825677532119052) (lf 2056415) (lf 2056415))) (node (node (lf 94568470126724) (lf 131948912148496) (lf 94568470126724) (lf 94568470126724)) (node (lf 133603213631667) (lf 8322203712) (lf 133603213631667) (lf 133603213631667)) (node (lf 9224371956933029675162) (lf 1098983325056270396) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3359031) (lf 7674692292762348781588) (lf 3359031) (lf 3359031))) (node (node (lf 1946378251) (lf 85770229252124) (lf 1946378251) (lf 1946378251)) (node (lf 103916399648939) (lf 860285394489851912) (lf 103916399648939) (lf 103916399648939)) (node (lf 16577781959) (lf 1044957723861254236) (lf 16577781959) (lf 16577781959)) (node (lf 3285391) (lf 1098989367538040868) (lf 3285391) (lf 3285391))) (node (node (lf 4362346525) (lf 783720897994670124) (lf 4362346525) (lf 4362346525)) (node (lf 98531217785703672605851654) (lf 860288693830090772) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846332147) (lf 9002839845076273135624) (lf 16846332147) (lf 16846332147)) (node (lf 95668450885678) (lf 7305793459875714990136) (lf 95668450885678) (lf 95668450885678)))) (node (node (node (lf 40133315338247) (lf 94563771711504) (lf 40133315338247) (lf 40133315338247)) (node (lf 4094009387) (lf 100063611715638) (lf 4094009387) (lf 4094009387)) (node (lf 16107839694) (lf 945849386612178986) (lf 16107839694) (lf 16107839694)) (node (lf 8657969217) (lf 8560172032700990390284) (lf 8657969217) (lf 8657969217))) (node (node (lf 44531361882121) (lf 131949717749776) (lf 44531361882121) (lf 44531361882121)) (node (lf 7852154917) (lf 8322121800) (lf 7852154917) (lf 7852154917)) (node (lf 14832844956) (lf 1004423676336767044) (lf 14832844956) (lf 14832844956)) (node (lf 3195205) (lf 8117504222524730900500) (lf 3195205) (lf 3195205))) (node (node (lf 51129237069837) (lf 8855220874082240544808) (lf 51129237069837) (lf 51129237069837)) (node (lf 4094124061) (lf 1004418174752014344) (lf 4094124061) (lf 4094124061)) (node (lf 1925227) (lf 666607514057605128) (lf 1925227) (lf 1925227)) (node (lf 3375485) (lf 9002839861568947552294) (lf 3375485) (lf 3375485))) (node (node (lf 56628003266567) (lf 94566322012204) (lf 56628003266567) (lf 56628003266567)) (node (lf 57729259970569) (lf 1004418175557320724) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986667575) (lf 8117459179931387346952) (lf 7986667575) (lf 7986667575)) (node (lf 107214598537270) (lf 9003056044246666379320) (lf 107214598537270) (lf 107214598537270))))) (node (node (node (node (lf 1138821) (lf 13086933064) (lf 8560181070686570725444) (lf 1138821)) (node (lf 57727112241189) (lf 819750797746552878) (lf 57727112241189) (lf 57727112241189)) (node (lf 51132458688525) (lf 107758515421220) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846315707) (lf 7748299120674179547148) (lf 16846315707) (lf 16846315707))) (node (node (lf 11476787339) (lf 100063611633680) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664227982) (lf 102262635036730) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14832787653) (lf 860290895269298232) (lf 14832787653) (lf 14832787653)) (node (lf 3260685) (lf 936830091722522644) (lf 3260685) (lf 3260685))) (node (node (lf 1243008891726479364) (lf 8855220867485170778140) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 135802102669491) (lf 8322285644) (lf 135802102669491) (lf 135802102669491)) (node (lf 106994141370981130044981282) (lf 936859785985917002) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440975) (lf 882803388063301668) (lf 3440975) (lf 3440975))) (node (node (lf 6936696433977169445004) (lf 1080956277062369320) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 516143) (lf 1004403881369075724) (lf 516143) (lf 516143)) (node (lf 7584211023) (lf 909801896485879816) (lf 7584211023) (lf 7584211023)) (node (lf 13086752784) (lf 7674728333653995716650) (lf 13086752784) (lf 13086752784)))) (node (node (node (lf 2483134469) (lf 131954482577520) (lf 9002947965552190685254) (lf 2483134469)) (node (lf 57728185999369) (lf 1080959575597318190) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912858300559) (lf 127556167467044) (lf 114912858300559) (lf 114912858300559)) (node (lf 1007735) (lf 6789149493632830849036) (lf 1007735) (lf 1007735))) (node (node (lf 81000833945388945089052676) (lf 5100863504) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7583834157) (lf 113254932774976) (lf 7583834157) (lf 7583834157)) (node (lf 51133398278219) (lf 1044940129259290680) (lf 51133398278219) (lf 51133398278219)) (node (lf 3260709) (lf 9002812830075578630164) (lf 3260709) (lf 3260709))) (node (node (lf 1237129) (lf 85768350007324) (lf 1237129) (lf 1237129)) (node (lf 66524279136297) (lf 122609640030271) (lf 66524279136297) (lf 66524279136297)) (node (lf 7449944167) (lf 1044949469739343952) (lf 7449944167) (lf 7449944167)) (node (lf 3408225) (lf 1044938474622779428) (lf 3408225) (lf 3408225))) (node (node (lf 1826977) (lf 927833890268758056) (lf 1826977) (lf 1826977)) (node (lf 1613893) (lf 1099000914021089292) (lf 1613893) (lf 1613893)) (node (lf 13577380161132323209296) (lf 7674611221371986198536) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 107212853706780) (lf 9002920932959310135346) (lf 107212853706780) (lf 107212853706780)))) (node (node (node (lf 4764803079) (lf 92363808899088) (lf 4764803079) (lf 4764803079)) (node (lf 102816082665643) (lf 1080959576134516782) (lf 102816082665643) (lf 102816082665643)) (node (lf 53331750412305) (lf 990883183862710310) (lf 53331750412305) (lf 53331750412305)) (node (lf 2023615) (lf 7453313345080875483148) (lf 2023615) (lf 2023615))) (node (node (lf 5301723147) (lf 113257751363600) (lf 5301723147) (lf 5301723147)) (node (lf 1089973376620322978) (lf 131948912312384) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 53332555817037) (lf 891820484734795844) (lf 53332555817037) (lf 53332555817037)) (node (lf 3359035) (lf 7305793440084505690132) (lf 3359035) (lf 3359035))) (node (node (lf 6107389979) (lf 774711499716657192) (lf 6107389979) (lf 6107389979)) (node (lf 138001394393259) (lf 882810539452432392) (lf 138001394393259) (lf 138001394393259)) (node (lf 1908841) (lf 1099005860212703327) (lf 1908841) (lf 1908841)) (node (lf 3506545) (lf 1098992666072973348) (lf 3506545) (lf 3506545))) (node (node (lf 6510092321) (lf 783720901215895596) (lf 6510092321) (lf 6510092321)) (node (lf 113263053914246) (lf 882810540257738772) (lf 113263053914246) (lf 113263053914246)) (node (lf 16577880243) (lf 7674692286165279014920) (lf 16577880243) (lf 16577880243)) (node (lf 107214061355054) (lf 8560172056890246201400) (lf 107214061355054) (lf 107214061355054)))) (node (node (node (lf 9740205138888510980100) (lf 94566321848336) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4094009381) (lf 100063611781174) (lf 4094009381) (lf 4094009381)) (node (lf 16107839694) (lf 860288695843356722) (lf 16107839694) (lf 16107839694)) (node (lf 3187075) (lf 7674755338759085572108) (lf 3187075) (lf 3187075))) (node (node (lf 1204243) (lf 756690503600504860) (lf 1204243) (lf 1204243)) (node (lf 7852236857) (lf 119854821228616) (lf 7852236857) (lf 7852236857)) (node (lf 778327) (lf 1098986074036666436) (lf 778327) (lf 778327)) (node (lf 3162439) (lf 9003001981259928535060) (lf 3162439) (lf 3162439))) (node (node (lf 51131384569877) (lf 819747495990444072) (lf 51131384569877) (lf 51131384569877)) (node (lf 4362575901) (lf 1044909887320743944) (lf 4362575901) (lf 4362575901)) (node (lf 7181262891) (lf 6789068426640514777096) (lf 7181262891) (lf 7181262891)) (node (lf 3539325) (lf 7674755353052736733222) (lf 3539325) (lf 3539325))) (node (node (lf 100617059377319) (lf 94564443029548) (lf 100617059377319) (lf 100617059377319)) (node (lf 50033081294923) (lf 1044916484390510612) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528440393833) (lf 9002920909869565952008) (lf 66528440393833) (lf 66528440393833)) (node (lf 10939334720) (lf 7748515319844572790844) (lf 10939334720) (lf 10939334720))))) (node (node (node (node (lf 1138823) (lf 13087211592) (lf 8560199085085080240196) (lf 1138823)) (node (lf 31338833174537) (lf 837765196256067630) (lf 31338833174537) (lf 31338833174537)) (node (lf 51132458639373) (lf 122608834625572) (lf 51132458639373) (lf 51132458639373)) (node (lf 1130536563082215610) (lf 765688905285795852) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 13624500363) (lf 102261024309264) (lf 13624500363) (lf 13624500363)) (node (lf 3154485265) (lf 102262635069498) (lf 3154485265) (lf 3154485265)) (node (lf 2007261) (lf 1004410481391730744) (lf 2007261) (lf 2007261)) (node (lf 3490065) (lf 6936723450620822208532) (lf 3490065) (lf 3490065))) (node (node (lf 1286293) (lf 819740899189112860) (lf 1286293) (lf 1286293)) (node (lf 135801968320663) (lf 981897976518230094) (lf 135801968320663) (lf 135801968320663)) (node (lf 1925315) (lf 990902975072010314) (lf 1925315) (lf 1925315)) (node (lf 3162451) (lf 1098976173398310948) (lf 3162451) (lf 3162451))) (node (node (lf 8117414157133615890572) (lf 927833887450136616) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4362575929) (lf 891789698409218060) (lf 4362575929) (lf 4362575929)) (node (lf 16175194347) (lf 1044909887320260616) (lf 16175194347) (lf 16175194347)) (node (lf 119859854393360) (lf 7674755355251759988778) (lf 119859854393360) (lf 119859854393360)))) (node (node (node (lf 4630814725) (lf 783712100156669968) (lf 9003056051943247773766) (lf 4630814725)) (node (lf 128105521160329) (lf 95663283601454) (lf 128105521160329) (lf 128105521160329)) (node (lf 8781650092566125297862) (lf 134148203995172) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 115457138689183988937637950) (lf 9002758782482003574796) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 81000834017453136398098436) (lf 6443040784) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 7583637521) (lf 131948912148544) (lf 7583637521) (lf 7583637521)) (node (lf 138003542139091) (lf 1099000916973879352) (lf 138003542139091) (lf 138003542139091)) (node (lf 3211559) (lf 7453313349478921994260) (lf 3211559) (lf 3211559))) (node (node (lf 12416360585) (lf 927827290380402716) (lf 12416360585) (lf 12416360585)) (node (lf 66524816023593) (lf 666607515869544456) (lf 66524816023593) (lf 66524816023593)) (node (lf 7449927751) (lf 1044950575089516626) (lf 7449927751) (lf 7449927751)) (node (lf 3514795) (lf 936856480001851428) (lf 3514795) (lf 3514795))) (node (node (lf 1826971) (lf 92367030583336) (lf 1826971) (lf 1826971)) (node (lf 11953940561512599404548) (lf 860278798225293332) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16175145169) (lf 9002812823478508863496) (lf 16175145169) (lf 16175145169)) (node (lf 92369916002344) (lf 9003001997752602951730) (lf 92369916002344) (lf 92369916002344)))) (node (node (node (lf 11208302727) (lf 92365419511824) (lf 11208302727) (lf 11208302727)) (node (lf 129205167055019) (lf 837769591349788726) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535388905489) (lf 1098969576328912934) (lf 44535388905489) (lf 44535388905489)) (node (lf 2105473) (lf 9002839847275296391180) (lf 2105473) (lf 2105473))) (node (node (lf 11745222791) (lf 8053768208) (lf 11745222791) (lf 11745222791)) (node (lf 4094107699) (lf 131949717749824) (lf 4094107699) (lf 4094107699)) (node (lf 51133398229021) (lf 1004413780731969604) (lf 51133398229021) (lf 51133398229021)) (node (lf 3350935) (lf 9002893894868871446548) (lf 3350935) (lf 3350935))) (node (node (lf 14698127515) (lf 774711502937882664) (lf 14698127515) (lf 14698127515)) (node (lf 9224227824150620029098) (lf 891787499385962504) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 108807751488355205487820840) (lf 6124949611188743929864) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3375481) (lf 1099005860212703268) (lf 3375481) (lf 3375481))) (node (node (lf 352291) (lf 837764092986343468) (lf 352291) (lf 352291)) (node (lf 44535120453701) (lf 891794096455729172) (lf 44535120453701) (lf 44535120453701)) (node (lf 9224480056519836713138) (lf 9002857859474782650376) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 1080971124630487086) (lf 8560181064089500958776) (lf 1080971124630487086) (lf 1080971124630487086)))) (node (node (node (lf 9740205152083120300036) (lf 95662343831568) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 103915460059277) (lf 100063611977782) (lf 103915460059277) (lf 103915460059277)) (node (lf 12470404365078690807826) (lf 1004410480989077554) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 3285391) (lf 8560226075896518934540) (lf 3285391) (lf 3285391))) (node (node (lf 5570224147) (lf 756690507358601244) (lf 5570224147) (lf 5570224147)) (node (lf 4093943829) (lf 131949449314376) (lf 4093943829) (lf 4093943829)) (node (lf 53332555735073) (lf 936857580520210502) (lf 53332555735073) (lf 53332555735073)) (node (lf 3457353) (lf 882796790993436708) (lf 3457353) (lf 3457353))) (node (node (lf 86322065875085) (lf 837761893963087912) (lf 86322065875085) (lf 86322065875085)) (node (lf 8389107757) (lf 860268902083624972) (lf 8389107757) (lf 8389107757)) (node (lf 1925291) (lf 7453151213295266594824) (lf 1925291) (lf 1925291)) (node (lf 3441023) (lf 6936777505910978658346) (lf 3441023) (lf 3441023))) (node (node (lf 127005875314855) (lf 927836086473424940) (lf 127005875314855) (lf 127005875314855)) (node (lf 99740291233317385788735498) (lf 105014500835364) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13872528070710259515496) (lf 9002947931467330224136) (lf 13872528070710259515496) (lf 13872528070710259515496)) (node (lf 119859854393408) (lf 7674737350748855124028) (lf 119859854393408) (lf 119859854393408)))))) (node (node (node (node (node (lf 90117) (lf 10939727936) (lf 9002947960054632546364) (lf 90117)) (node (lf 8486285992611741450374) (lf 927836087681400876) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1053962173196812426) (lf 122607492284452) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2056315) (lf 9003056017858387312648) (lf 2056315) (lf 2056315))) (node (node (lf 2885787659) (lf 95665565057040) (lf 2885787659) (lf 2885787659)) (node (lf 1433647) (lf 981886979388473402) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 936853737799548978) (lf 14698569875) (lf 14698569875)) (node (lf 3211529) (lf 9003056020057410568204) (lf 3211529) (lf 3211529))) (node (node (lf 12013723795) (lf 8043555121041219354652) (lf 12013723795) (lf 12013723795)) (node (lf 31339772796967) (lf 119852807929932) (lf 31339772796967) (lf 31339772796967)) (node (lf 12987084341976450596896) (lf 990900782491205702) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3260747) (lf 846770192460890148) (lf 3260747) (lf 3260747))) (node (node (lf 103914654638221) (lf 837761897989619752) (lf 103914654638221) (lf 103914654638221)) (node (lf 103916332482716) (lf 122604942032908) (lf 103916332482716) (lf 103916332482716)) (node (lf 16175161517) (lf 747672307484622856) (lf 16175161517) (lf 16175161517)) (node (lf 92369915805712) (lf 7231970447087142141994) (lf 92369915805712) (lf 92369915805712)))) (node (node (node (lf 7158066364012550996100) (lf 113262784872526) (lf 9003002007648207601732) (lf 7158066364012550996100)) (node (lf 7046766629) (lf 95663954591790) (lf 7046766629) (lf 7046766629)) (node (lf 44535523139655) (lf 114355585286180) (lf 44535523139655) (lf 44535523139655)) (node (lf 14020102025499227619388) (lf 891789696731217932) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 42334217674763) (lf 113254932676624) (lf 42334217674763) (lf 42334217674763)) (node (lf 4362461201) (lf 113254932742208) (lf 4362461201) (lf 4362461201)) (node (lf 16443482261) (lf 909828286174543928) (lf 16443482261) (lf 16443482261)) (node (lf 3522845) (lf 9002776801278559600660) (lf 3522845) (lf 3522845))) (node (node (lf 1237127) (lf 85766739329052) (lf 1237127) (lf 1237127)) (node (lf 9076653868811560468630) (lf 8322285654) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7852597349) (lf 1098989367538212938) (lf 7852597349) (lf 7852597349)) (node (lf 3424599) (lf 1044936275599491108) (lf 3424599) (lf 3424599))) (node (node (lf 221199) (lf 92367298822184) (lf 221199) (lf 221199)) (node (lf 581699) (lf 945832893937762316) (lf 581699) (lf 581699)) (node (lf 16040943791) (lf 7674593206973476683784) (lf 16040943791) (lf 16040943791)) (node (lf 10939727888) (lf 7674674294856513683506) (lf 10939727888) (lf 10939727888)))) (node (node (node (lf 13221601413) (lf 1080949679992307728) (lf 8560235120479169036368) (lf 13221601413)) (node (lf 1044936279962468488) (lf 927837187193028654) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 44535523156041) (lf 1004403883113906214) (lf 44535523156041) (lf 44535523156041)) (node (lf 2105535) (lf 7674611223571009454092) (lf 2105535) (lf 2105535))) (node (node (lf 94567463469188) (lf 5771984912) (lf 94567463469188) (lf 94567463469188)) (node (lf 1466419) (lf 113258019799104) (lf 1466419) (lf 1466419)) (node (lf 138003407790235) (lf 1004418178241675324) (lf 138003407790235) (lf 138003407790235)) (node (lf 3244337) (lf 7231970434992514236436) (lf 3244337) (lf 3244337))) (node (node (lf 1515681) (lf 85770229088284) (lf 1515681) (lf 1515681)) (node (lf 94905178124558541550665770) (lf 74773166325768) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15638257831) (lf 1099000918718709842) (lf 15638257831) (lf 15638257831)) (node (lf 3178857) (lf 1098987168514752548) (lf 3178857) (lf 3178857))) (node (node (lf 1826959) (lf 6715398563727063498796) (lf 1826959) (lf 1826959)) (node (lf 56630687883271) (lf 860285395295158292) (lf 56630687883271) (lf 56630687883271)) (node (lf 7852679219) (lf 7748461248061741924360) (lf 7852679219) (lf 7852679219)) (node (lf 94568939257900) (lf 7674692312553558081592) (lf 94568939257900) (lf 94568939257900)))) (node (node (node (lf 13355901063) (lf 94562295316496) (lf 13355901063) (lf 13355901063)) (node (lf 8633913991695749628042) (lf 981884780365217846) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 53331750363153) (lf 882810541734133802) (lf 53331750363153) (lf 53331750363153)) (node (lf 8658034785) (lf 7453367388276404027404) (lf 8658034785) (lf 8658034785))) (node (node (lf 1140973577) (lf 8053850128) (lf 1140973577) (lf 1140973577)) (node (lf 4094058517) (lf 6443073608) (lf 4094058517) (lf 4094058517)) (node (lf 68725718491165) (lf 945863680263340100) (lf 68725718491165) (lf 68725718491165)) (node (lf 3522881) (lf 8560199058696801173524) (lf 3522881) (lf 3522881))) (node (node (lf 14698373275) (lf 783718699239850024) (lf 14698373275) (lf 14698373275)) (node (lf 4362575931) (lf 936823495659749384) (lf 4362575931) (lf 4362575931)) (node (lf 131957033582760) (lf 8117197971152999383048) (lf 131957033582760) (lf 131957033582760)) (node (lf 3539321) (lf 7674674288259443916838) (lf 3539321) (lf 3539321))) (node (node (lf 88255274378863047984037892) (lf 94564442964012) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729259986953) (lf 936830092729516052) (lf 57729259986953) (lf 57729259986953)) (node (lf 2023543) (lf 9002893888271801679880) (lf 2023543) (lf 2023543)) (node (lf 100066497396790) (lf 9002947957855609290808) (lf 100066497396790) (lf 100066497396790))))) (node (node (node (node (lf 155659) (lf 13087244352) (lf 9003056046445689634876) (lf 155659)) (node (lf 2751782949) (lf 819750793988456494) (lf 2751782949) (lf 2751782949)) (node (lf 44535388921869) (lf 105015977410596) (lf 44535388921869) (lf 44535388921869)) (node (lf 8255266907) (lf 6936642381429482881036) (lf 8255266907) (lf 8255266907))) (node (node (lf 10403029131) (lf 100060658843664) (lf 10403029131) (lf 10403029131)) (node (lf 855780147877691534) (lf 102262903406650) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1728709) (lf 1044940128856637490) (lf 1728709) (lf 1728709)) (node (lf 3326217) (lf 882786895388770324) (lf 3326217) (lf 3326217))) (node (node (lf 1220629) (lf 783712102170083356) (lf 1220629) (lf 1220629)) (node (lf 93696104730988573316399126) (lf 119855089664076) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 876647) (lf 1098987173548294214) (lf 876647) (lf 876647)) (node (lf 3391821) (lf 1044928579017981988) (lf 3391821) (lf 3391821))) (node (node (lf 121506572181645) (lf 92364748619816) (lf 121506572181645) (lf 121506572181645)) (node (lf 532543) (lf 1004400582834143244) (lf 532543) (lf 532543)) (node (lf 1917100) (lf 846751500763168776) (lf 1917100) (lf 1917100)) (node (lf 100066497314832) (lf 8560136020396645777450) (lf 100066497314832) (lf 100066497314832)))) (node (node (node (lf 2483101701) (lf 10939727968) (lf 7748569368537659473990) (lf 2483101701)) (node (lf 3825541129) (lf 95662612480046) (lf 3825541129) (lf 3825541129)) (node (lf 100949364644899552838074382) (lf 120959097602084) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1056887) (lf 990868890009763852) (lf 1056887) (lf 1056887))) (node (node (lf 42334217707533) (lf 131948912050192) (lf 42334217707533) (lf 42334217707533)) (node (lf 3020234769) (lf 131948912115776) (lf 3020234769) (lf 3020234769)) (node (lf 12618104422856248672278) (lf 1004418177973239864) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3178789) (lf 7305712375291212873748) (lf 3178789) (lf 3178789))) (node (node (lf 10134659209) (lf 85769960554524) (lf 10134659209) (lf 10134659209)) (node (lf 8120639543) (lf 122608700391487) (lf 8120639543) (lf 8120639543)) (node (lf 7852564517) (lf 990906280049344592) (lf 7852564517) (lf 7852564517)) (node (lf 3244381) (lf 909830483788398628) (lf 3244381) (lf 3244381))) (node (node (lf 1319063) (lf 92367030419496) (lf 1319063) (lf 1319063)) (node (lf 1630403) (lf 1044912086343999500) (lf 1630403) (lf 1630403)) (node (lf 8855513644349823500462) (lf 6936741458422261956616) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 89620667170844) (lf 9002857882564526833714) (lf 89620667170844) (lf 89620667170844)))) (node (node (node (lf 1006706695) (lf 783718697226534928) (lf 9003056057440805912656) (lf 1006706695)) (node (lf 90067113590792198824411146) (lf 1080959575597514798) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 53331750412361) (lf 936839988334166054) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056383) (lf 6936804511016068513804) (lf 2056383) (lf 2056383))) (node (node (lf 1171471) (lf 8053686288) (lf 1171471) (lf 1171471)) (node (lf 133602945163411) (lf 119853210615872) (lf 133602945163411) (lf 133602945163411)) (node (lf 9224371956933029609626) (lf 1098981670956818492) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3424567) (lf 8117414150532183326740) (lf 3424567) (lf 3424567))) (node (node (lf 3959660571) (lf 6420241649148895789096) (lf 3959660571) (lf 3959660571)) (node (lf 103916399648923) (lf 860288693024784392) (lf 103916399648923) (lf 103916399648923)) (node (lf 16577781927) (lf 1098999263142862940) (lf 16577781927) (lf 16577781927)) (node (lf 3441009) (lf 945870276460675108) (lf 3441009) (lf 3441009))) (node (node (lf 6509830173) (lf 783720898263105580) (lf 6509830173) (lf 6509830173)) (node (lf 98531217821732469624815622) (lf 1004403881905946644) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443662547) (lf 7231970428395444469768) (lf 16443662547) (lf 16443662547)) (node (lf 107214061174830) (lf 7453367412465659838520) (lf 107214061174830) (lf 107214061174830)))) (node (node (node (lf 40133315338245) (lf 94564442800144) (lf 40133315338245) (lf 40133315338245)) (node (lf 3020251149) (lf 100063880151094) (lf 3020251149) (lf 3020251149)) (node (lf 1712334) (lf 1004423674591936554) (lf 1712334) (lf 1712334)) (node (lf 8657838145) (lf 7453376395475658784780) (lf 8657838145) (lf 8657838145))) (node (node (lf 5435957261) (lf 8322482192) (lf 5435957261) (lf 5435957261)) (node (lf 7852154901) (lf 113256140750920) (lf 7852154901) (lf 7852154901)) (node (lf 1826911) (lf 1044942878508122180) (lf 1826911) (lf 1826911)) (node (lf 3260741) (lf 8560226080294565445652) (lf 3260741) (lf 3260741))) (node (node (lf 51129505521677) (lf 783718702192640040) (lf 51129505521677) (lf 51129505521677)) (node (lf 8389107771) (lf 990866691188293640) (lf 8389107771) (lf 8389107771)) (node (lf 7449960523) (lf 6124985639985762959368) (lf 7449960523) (lf 7449960523)) (node (lf 3391869) (lf 9002857875967457067046) (lf 3391869) (lf 3391869))) (node (node (lf 88858040197222780681601030) (lf 94563100852268) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729796874249) (lf 990873288258060308) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577880247) (lf 8560181037701221892104) (lf 16577880247) (lf 16577880247)) (node (lf 102265520652346) (lf 7305793462074738245692) (lf 102265520652346) (lf 102265520652346))))) (node (node (node (node (lf 1204357) (lf 13087014984) (lf 9002902928456405270596) (lf 1204357)) (node (lf 3825541159) (lf 819750798014988334) (lf 3825541159) (lf 3825541159)) (node (lf 51132727140421) (lf 122608700391460) (lf 51132727140421) (lf 51132727140421)) (node (lf 16846250203) (lf 8117234002149041668108) (lf 16846250203) (lf 16846250203))) (node (node (lf 13624270987) (lf 102258876825616) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 102262903472186) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443400389) (lf 1004406083345154104) (lf 16443400389) (lf 16443400389)) (node (lf 3293453) (lf 990873288056274964) (lf 3293453) (lf 3293453))) (node (node (lf 10537312403) (lf 783712105122873372) (lf 10537312403) (lf 10537312403)) (node (lf 101717107859607) (lf 131949449314380) (lf 101717107859607) (lf 101717107859607)) (node (lf 1925351) (lf 1004417079669555274) (lf 1925351) (lf 1925351)) (node (lf 3457359) (lf 891810587452260388) (lf 3457359) (lf 3457359))) (node (node (lf 8117288054694580748428) (lf 92367030321192) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1564859) (lf 882810539720867852) (lf 1564859) (lf 1564859)) (node (lf 7449960527) (lf 936823494652755976) (lf 7449960527) (lf 7449960527)) (node (lf 10939334672) (lf 8560172049193664806954) (lf 10939334672) (lf 10939334672)))) (node (node (node (lf 4630618117) (lf 13087244408) (lf 8560235114981610897478) (lf 4630618117)) (node (lf 101716168335497) (lf 95665565270062) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912858267791) (lf 127550328922148) (lf 114912858267791) (lf 114912858267791)) (node (lf 1007711) (lf 7231871351402665394188) (lf 1007711) (lf 1007711))) (node (node (lf 81000834017446539126980612) (lf 113254932742160) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7583670289) (lf 5771984960) (lf 7583670289) (lf 7583670289)) (node (lf 51133398278171) (lf 1044936275599810616) (lf 51133398278171) (lf 51133398278171)) (node (lf 3309861) (lf 6936804515414115024916) (lf 3309861) (lf 3309861))) (node (node (lf 1515671) (lf 1080949679992668188) (lf 1515671) (lf 1515671)) (node (lf 4362543145) (lf 860264503768612872) (lf 4362543145) (lf 4362543145)) (node (lf 7986815079) (lf 1098992666073096272) (lf 7986815079) (lf 7986815079)) (node (lf 3440993) (lf 1098981670956531748) (lf 3440993) (lf 3440993))) (node (node (lf 1269911) (lf 92365419888680) (lf 1269911) (lf 1269911)) (node (lf 11953832472922519257092) (lf 105013292859412) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16175194345) (lf 8560054936911655288840) (lf 16175194345) (lf 16175194345)) (node (lf 774711505823563816) (lf 8117504239017405317170) (lf 774711505823563816) (lf 774711505823563816)))) (node (node (node (lf 4765048839) (lf 92364077334544) (lf 4765048839) (lf 4765048839)) (node (lf 96218878664843) (lf 1080959576402952238) (lf 96218878664843) (lf 96218878664843)) (node (lf 62127843434513) (lf 1004423674323501094) (lf 62127843434513) (lf 62127843434513)) (node (lf 1958111) (lf 7674674273965792755724) (lf 1958111) (lf 1958111))) (node (node (lf 5301985295) (lf 113258019799056) (lf 5301985295) (lf 5301985295)) (node (lf 1089971177395601554) (lf 8053850176) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 68725987057755) (lf 1004411581708681284) (lf 68725987057755) (lf 68725987057755)) (node (lf 3391803) (lf 7674728321559367811092) (lf 3391803) (lf 3391803))) (node (node (lf 10537361555) (lf 774711499985092648) (lf 10537361555) (lf 10537361555)) (node (lf 102816351084699) (lf 882780300131205128) (lf 102816351084699) (lf 102816351084699)) (node (lf 66527500754985) (lf 1099005867393450088) (lf 66527500754985) (lf 66527500754985)) (node (lf 3195253) (lf 990907372917112868) (lf 3195253) (lf 3195253))) (node (node (lf 1319069) (lf 819749694476828716) (lf 1319069) (lf 1319069)) (node (lf 1035941177349128326) (lf 882786897200971796) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16846315731) (lf 7748479262460251439112) (lf 16846315731) (lf 16846315731)) (node (lf 981880387217866798) (lf 9002893914660080746552) (lf 981880387217866798) (lf 981880387217866798)))) (node (node (node (lf 79791760605864921497911300) (lf 819750793317302288) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3020201997) (lf 100062001201206) (lf 3020201997) (lf 3020201997)) (node (lf 1966289) (lf 860290894866645042) (lf 1966289) (lf 1966289)) (node (lf 3195139) (lf 8117477196528920117260) (lf 3195139) (lf 3195139))) (node (node (lf 1812111379) (lf 756690504137375772) (lf 1812111379) (lf 1812111379)) (node (lf 3825508373) (lf 131948912312392) (lf 3825508373) (lf 3825508373)) (node (lf 778319) (lf 1098986069003329604) (lf 778319) (lf 778319)) (node (lf 3211591) (lf 9003056024455457079316) (lf 3211591) (lf 3211591))) (node (node (lf 51131384569869) (lf 819747496258879528) (lf 51131384569869) (lf 51131384569869)) (node (lf 8389140541) (lf 1098983321566609416) (lf 8389140541) (lf 8389140541)) (node (lf 1958123) (lf 6936642379230459625480) (lf 1958123) (lf 1958123)) (node (lf 3359103) (lf 8560280133385698639910) (lf 3359103) (lf 3359103))) (node (node (lf 96218610196615) (lf 1080958476085690412) (lf 96218610196615) (lf 96218610196615)) (node (lf 99740291233317385855918146) (lf 1044957719029415956) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 66528440295481) (lf 7748569334452799012872) (lf 66528440295481) (lf 66528440295481)) (node (lf 13086851136) (lf 8117450201319434911804) (lf 13086851136) (lf 13086851136))))) (node (node (node (node (lf 1204359) (lf 13087244360) (lf 8117504248913009967172) (lf 1204359)) (node (lf 57728185999399) (lf 837765196524503086) (lf 57728185999399) (lf 57728185999399)) (node (lf 12249052440094493458500) (lf 111063492804644) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 68727732084829) (lf 801717702841630732) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1155085) (lf 1080966172666970128) (lf 1155085) (lf 1155085)) (node (lf 7583686701) (lf 102262903504954) (lf 7583686701) (lf 7583686701)) (node (lf 1810581) (lf 891817741928415288) (lf 1810581) (lf 1810581)) (node (lf 3277077) (lf 7453232284685629177876) (lf 3277077) (lf 3277077))) (node (node (lf 1220741) (lf 819740902141902876) (lf 1220741) (lf 1220741)) (node (lf 7010591510958326464662) (lf 113257751511118) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1925283) (lf 1004423676739420234) (lf 1925283) (lf 1925283)) (node (lf 3195219) (lf 846777889042399268) (lf 3195219) (lf 3195219))) (node (node (lf 270359) (lf 92364748685352) (lf 270359) (lf 270359)) (node (lf 8657575993) (lf 909804096918732812) (lf 8657575993) (lf 8657575993)) (node (lf 16175194343) (lf 1098953083654012936) (lf 16175194343) (lf 16175194343)) (node (lf 10939531280) (lf 9002920928561263624234) (lf 10939531280) (lf 10939531280)))) (node (node (node (lf 9463472261) (lf 85766202163216) (lf 8117504252211544850506) (lf 9463472261)) (node (lf 101166412513416) (lf 95663954690094) (lf 101166412513416) (lf 101166412513416)) (node (lf 8781650092566125297806) (lf 134155384815652) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2105595) (lf 6789167508031340363788) (lf 2105595) (lf 2105595))) (node (node (lf 95118293049483) (lf 131948912115728) (lf 95118293049483) (lf 95118293049483)) (node (lf 7583834129) (lf 8053686336) (lf 7583834129) (lf 7583834129)) (node (lf 138003542139083) (lf 882810542942093372) (lf 138003542139083) (lf 138003542139083)) (node (lf 3162411) (lf 7674674278363839266836) (lf 3162411) (lf 3162411))) (node (node (lf 1220745) (lf 85767678951452) (lf 1220745) (lf 1220745)) (node (lf 12416639145) (lf 860268901815189512) (lf 12416639145) (lf 12416639145)) (node (lf 6912794663) (lf 1044950569250971730) (lf 6912794663) (lf 6912794663)) (node (lf 3539297) (lf 1044942872669356068) (lf 3539297) (lf 3539297))) (node (node (lf 1237135) (lf 92367299018792) (lf 1237135) (lf 1237135)) (node (lf 13222035588) (lf 747678908379611156) (lf 13222035588) (lf 13222035588)) (node (lf 17248952529) (lf 7231952413996934955016) (lf 17248952529) (lf 17248952529)) (node (lf 92369916461096) (lf 9003056040948131495986) (lf 92369916461096) (lf 92369916461096)))) (node (node (node (lf 13355786375) (lf 1080956277062172688) (lf 13355786375) (lf 13355786375)) (node (lf 6862972516324592599178) (lf 100060390490166) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 62128917192781) (lf 1099000915765919782) (lf 62128917192781) (lf 62128917192781)) (node (lf 8658067577) (lf 7231970430594467725324) (lf 8658067577) (lf 8658067577))) (node (node (lf 13892706439) (lf 8322203664) (lf 13892706439) (lf 13892706439)) (node (lf 3825623077) (lf 8322482240) (lf 3825623077) (lf 3825623077)) (node (lf 68725718605853) (lf 936856487451033668) (lf 68725718605853) (lf 68725718605853)) (node (lf 3375425) (lf 7674737328758622568468) (lf 3375425) (lf 3375425))) (node (node (lf 12550627475) (lf 774711503206318120) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150620029082) (lf 1004411577682149384) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 108807456308923179341512744) (lf 6272523563778688778248) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3408249) (lf 6789203551122010554406) (lf 3408249) (lf 3408249))) (node (node (lf 417827) (lf 837764097012875308) (lf 417827) (lf 417827)) (node (lf 57729259987013) (lf 1004411578487455764) (lf 57729259987013) (lf 57729259987013)) (node (lf 2007157) (lf 7305793433487435923464) (lf 2007157) (lf 2007157)) (node (lf 95668451344430) (lf 7674755362948341383224) (lf 95668451344430) (lf 95668451344430)))) (node (node (node (lf 11342520455) (lf 95662612267024) (lf 11342520455) (lf 11342520455)) (node (lf 12684992683) (lf 102259413745722) (lf 12684992683) (lf 12684992683)) (node (lf 12470512451469747699730) (lf 891817741525762098) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 3293443) (lf 9002947933666353479692) (lf 3293443) (lf 3293443))) (node (node (lf 5570256915) (lf 756690507627036700) (lf 5570256915) (lf 5570256915)) (node (lf 7852236837) (lf 131949717749832) (lf 7852236837) (lf 7852236837)) (node (lf 12987084341976450695248) (lf 1004417079401119814) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3490121) (lf 936839987327189028) (lf 3490121) (lf 3490121))) (node (node (lf 103914386186381) (lf 837761894499958824) (lf 103914386186381) (lf 103914386186381)) (node (lf 8389107741) (lf 666609717040283660) (lf 8389107741) (lf 8389107741)) (node (lf 16040943819) (lf 7674512142180183867400) (lf 16040943819) (lf 16040943819)) (node (lf 3506559) (lf 9002812842170206535722) (lf 3506559) (lf 3506559))) (node (node (lf 100617059360903) (lf 981879282807177260) (lf 100617059360903) (lf 100617059360903)) (node (lf 129206509461643) (lf 122606686879780) (lf 129206509461643) (lf 129206509461643)) (node (lf 13872528070710259515448) (lf 8117513223126915891208) (lf 13872528070710259515448) (lf 13872528070710259515448)) (node (lf 10939531328) (lf 8560181066288524214332) (lf 10939531328) (lf 10939531328)))))) (node (node (node (node (node (lf 155653) (lf 8053612608) (lf 8560235109484052758588) (lf 155653)) (node (lf 8486322021408760414342) (lf 94564443144236) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8634058124478159274122) (lf 105015708942372) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8389615723) (lf 666609713080860684) (lf 8389615723) (lf 8389615723))) (node (node (lf 5033271307) (lf 95665833492496) (lf 5033271307) (lf 5033271307)) (node (lf 3154468903) (lf 102261024358458) (lf 3154468903) (lf 3154468903)) (node (lf 16309182611) (lf 945860937054306354) (lf 16309182611) (lf 16309182611)) (node (lf 3227913) (lf 801722100888141844) (lf 3227913) (lf 3227913))) (node (node (lf 12013756563) (lf 774704904257503260) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407855654) (lf 6443155532) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 843877) (lf 990900776048754758) (lf 843877) (lf 843877)) (node (lf 3293515) (lf 882798990016725028) (lf 3293515) (lf 3293515))) (node (node (lf 121506840682637) (lf 92363809095720) (lf 121506840682637) (lf 121506840682637)) (node (lf 103916332482716) (lf 747674510333100044) (lf 103916332482716) (lf 103916332482716)) (node (lf 1966314) (lf 765686706262540296) (lf 1966314) (lf 1966314)) (node (lf 94568939094032) (lf 7305757423382114566186) (lf 94568939094032) (lf 94568939094032)))) (node (node (node (lf 1089541) (lf 113262784905294) (lf 9003056050843736145988) (lf 1089541)) (node (lf 31338833158153) (lf 1080959575597252654) (lf 31338833158153) (lf 31338833158153)) (node (lf 100948774286038799349235726) (lf 122609505796132) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 114852675792889672658288700) (lf 909804095509135372) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 42332338626565) (lf 5771886608) (lf 42332338626565) (lf 42332338626565)) (node (lf 7583834159) (lf 5771952192) (lf 7583834159) (lf 7583834159)) (node (lf 16443285653) (lf 936853738202202168) (lf 16443285653) (lf 16443285653)) (node (lf 3440927) (lf 6789203541226405904404) (lf 3440927) (lf 3440927))) (node (node (lf 1499287) (lf 85767007764508) (lf 1499287) (lf 1499287)) (node (lf 1515577) (lf 119855089713242) (lf 1515577) (lf 1515577)) (node (lf 7047258181) (lf 1099000918181838922) (lf 7047258181) (lf 7047258181)) (node (lf 3490135) (lf 1098979471933243428) (lf 3490135) (lf 3490135))) (node (node (lf 778255) (lf 981877083783921704) (lf 778255) (lf 778255)) (node (lf 614467) (lf 1004418175020449804) (lf 614467) (lf 614467)) (node (lf 16040911055) (lf 8117315064743311228936) (lf 16040911055) (lf 16040911055)) (node (lf 13087211536) (lf 9002839868166017318962) (lf 13087211536) (lf 13087211536)))) (node (node (node (lf 13221666949) (lf 85769960259600) (lf 9002956978249003581520) (lf 13221666949)) (node (lf 127555698237576) (lf 927837188803641390) (lf 127555698237576) (lf 127555698237576)) (node (lf 53331750412365) (lf 1004410480183771174) (lf 53331750412365) (lf 53331750412365)) (node (lf 2056439) (lf 8560054939110678544396) (lf 2056439) (lf 2056439))) (node (node (lf 94568470126730) (lf 119852807847952) (lf 94568470126730) (lf 94568470126730)) (node (lf 3959873587) (lf 6443155520) (lf 3959873587) (lf 3959873587)) (node (lf 9224371956933029675210) (lf 1004423675799896124) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3309873) (lf 7305757411287486660628) (lf 3309873) (lf 3309873))) (node (node (lf 1515657) (lf 981870487116922908) (lf 1515657) (lf 1515657)) (node (lf 94905178124558541550665754) (lf 122604673597448) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16040911047) (lf 1044956072647655516) (lf 16040911047) (lf 16040911047)) (node (lf 3211625) (lf 936859778536783908) (lf 3211625) (lf 3211625))) (node (node (lf 8191210140627507527822) (lf 6862972516317008347180) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 98531217821735768226848834) (lf 801722103908155412) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7718199347) (lf 8117396129536604045320) (lf 7718199347) (lf 7718199347)) (node (lf 819750800632234030) (lf 8560136028093227171896) (lf 819750800632234030) (lf 819750800632234030)))) (node (node (node (lf 13356032135) (lf 94562832187408) (lf 13356032135) (lf 13356032135)) (node (lf 1417261) (lf 100062001102902) (lf 1417261) (lf 1417261)) (node (lf 62127843385361) (lf 1004410480452206634) (lf 62127843385361) (lf 62127843385361)) (node (lf 8658034753) (lf 7674728317161321299980) (lf 8658034753) (lf 8658034753))) (node (node (lf 18143082815497) (lf 8322285584) (lf 18143082815497) (lf 18143082815497)) (node (lf 7852236851) (lf 131948912148552) (lf 7852236851) (lf 7852236851)) (node (lf 12839366271999406604316) (lf 1004418178778546244) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 3547567) (lf 9002920916466635718676) (lf 3547567) (lf 3547567))) (node (node (lf 8043618171440365453450) (lf 8043564134837543878696) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723839311931) (lf 1004417075240370184) (lf 68723839311931) (lf 68723839311931)) (node (lf 15638249640) (lf 8559919828922833928200) (lf 15638249640) (lf 15638249640)) (node (lf 3187075) (lf 8117396146029278461990) (lf 3187075) (lf 3187075))) (node (node (lf 1368103) (lf 1080958476085624876) (lf 1368103) (lf 1368103)) (node (lf 57729796874309) (lf 1004417076045676564) (lf 57729796874309) (lf 57729796874309)) (node (lf 8121147479) (lf 7674737322161552801800) (lf 8121147479) (lf 8121147479)) (node (lf 100066497855542) (lf 8560280143281303289912) (lf 100066497855542) (lf 100066497855542))))) (node (node (node (node (lf 77978150488493595035746308) (lf 13086851144) (lf 7674737355146901635140) (lf 77978150488493595035746308)) (node (lf 31338833174565) (lf 819750796135940142) (lf 31338833174565) (lf 31338833174565)) (node (lf 51132458688581) (lf 122608163455012) (lf 51132458688581) (lf 51132458688581)) (node (lf 8255135803) (lf 7453151215494289850380) (lf 8255135803) (lf 8255135803))) (node (node (lf 11476770955) (lf 100062001020944) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664260774) (lf 102259682246714) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 2007251) (lf 1098983324385181746) (lf 2007251) (lf 2007251)) (node (lf 3178765) (lf 891794094777729044) (lf 3178765) (lf 3178765))) (node (node (lf 1946329107) (lf 7600842270470639566876) (lf 1946329107) (lf 1946329107)) (node (lf 101717107957927) (lf 131948912312396) (lf 101717107957927) (lf 101717107957927)) (node (lf 942183) (lf 1098987168514957382) (lf 942183) (lf 942183)) (node (lf 3457357) (lf 828760191729549348) (lf 3457357) (lf 3457357))) (node (node (lf 121508719730837) (lf 981877083783823400) (lf 121508719730837) (lf 121508719730837)) (node (lf 516155) (lf 860288693293219852) (lf 516155) (lf 516155)) (node (lf 1966252) (lf 882780298319003656) (lf 1966252) (lf 1966252)) (node (lf 102265520603152) (lf 9002857878166480322602) (lf 102265520603152) (lf 102265520603152)))) (node (node (node (lf 4630585349) (lf 13087211616) (lf 8117504250012521594950) (lf 4630585349)) (node (lf 7046897705) (lf 95663283568686) (lf 7046897705) (lf 7046897705)) (node (lf 114912858300615) (lf 120952655151140) (lf 114912858300615) (lf 114912858300615)) (node (lf 1056879) (lf 1044912086343516172) (lf 1056879) (lf 1056879))) (node (node (lf 42334217805837) (lf 8053587984) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583670313) (lf 8053653568) (lf 7583670313) (lf 7583670313)) (node (lf 12618104422856248573974) (lf 990896933730746424) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3195173) (lf 7674647256766074994708) (lf 3195173) (lf 3195173))) (node (node (lf 1237141) (lf 85770228989980) (lf 1237141) (lf 1237141)) (node (lf 35737953558569) (lf 122608834625599) (lf 35737953558569) (lf 35737953558569)) (node (lf 6778560549) (lf 990906273606893648) (lf 6778560549) (lf 6778560549)) (node (lf 3318163) (lf 936852081955274788) (lf 3318163) (lf 3318163))) (node (node (lf 1319055) (lf 92367298854952) (lf 1319055) (lf 1319055)) (node (lf 1663171) (lf 1098983321835044876) (lf 1663171) (lf 1663171)) (node (lf 1974385) (lf 7231889363602151653384) (lf 1974385) (lf 1974385)) (node (lf 107212853215260) (lf 9002893911361545863218) (lf 107212853215260) (lf 107212853215260)))) (node (node (node (lf 1543577607) (lf 837761893560287248) (lf 9003002015344788996178) (lf 1543577607)) (node (lf 90068884478223274941366282) (lf 95665565466670) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62127843434569) (lf 1004417077253636134) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023663) (lf 7231952416195958210572) (lf 2023663) (lf 2023663))) (node (node (lf 3154255887) (lf 8322121744) (lf 3154255887) (lf 3154255887)) (node (lf 133603213598867) (lf 119854821228608) (lf 133603213598867) (lf 133603213598867)) (node (lf 9224371956382669815962) (lf 1099000917242314812) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3506487) (lf 8560136008302017871892) (lf 3506487) (lf 3506487))) (node (node (lf 6107144219) (lf 6715389554328785485864) (lf 6107144219) (lf 6107144219)) (node (lf 138001394393267) (lf 828737104602660872) (lf 138001394393267) (lf 138001394393267)) (node (lf 15503777959) (lf 1099000919389798492) (lf 15503777959) (lf 15503777959)) (node (lf 3457393) (lf 990906273405468708) (lf 3457393) (lf 3457393))) (node (node (lf 4362346513) (lf 783720899605282860) (lf 4362346513) (lf 4362346513)) (node (lf 98531217821735768159698950) (lf 860290892853379092) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443662515) (lf 7305757404690416893960) (lf 16443662515) (lf 16443662515)) (node (lf 95668450983982) (lf 7674728341350577111096) (lf 95668450983982) (lf 95668450983982)))) (node (node (node (lf 40134926016521) (lf 1080958476085461008) (lf 40134926016521) (lf 40134926016521)) (node (lf 33538124898341) (lf 100060658991158) (lf 33538124898341) (lf 33538124898341)) (node (lf 16107839694) (lf 1098983323848310826) (lf 16107839694) (lf 16107839694)) (node (lf 2105584) (lf 7674737324360576057356) (lf 2105584) (lf 2105584))) (node (node (lf 5435957257) (lf 6420223628153316507676) (lf 5435957257) (lf 5435957257)) (node (lf 4094107685) (lf 6443155528) (lf 4094107685) (lf 4094107685)) (node (lf 794719) (lf 1044942872669577284) (lf 794719) (lf 794719)) (node (lf 3293509) (lf 9002947938064399990804) (lf 3293509) (lf 3293509))) (node (node (lf 33537050976269) (lf 783718702461075496) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860061) (lf 1004423672310235144) (lf 68723570860061) (lf 68723570860061)) (node (lf 8255266891) (lf 6272559592575707807752) (lf 8255266891) (lf 8255266891)) (node (lf 3416479) (lf 7453367402570055188518) (lf 3416479) (lf 3416479))) (node (node (lf 88859811084653856798556166) (lf 94563771940908) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12101532530700077023240) (lf 1004423673115541524) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16577781943) (lf 9002902895471056437256) (lf 16577781943) (lf 16577781943)) (node (lf 107214866481210) (lf 7453367414664683094076) (lf 107214866481210) (lf 107214866481210))))) (node (node (node (node (lf 1335429) (lf 131954482479176) (lf 7674755369545411149892) (lf 1335429)) (node (lf 2751782921) (lf 837765192497971246) (lf 2751782921) (lf 2751782921)) (node (lf 44535388872717) (lf 108864469516324) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846250171) (lf 8559955859918876213260) (lf 16846250171) (lf 16846250171))) (node (node (lf 11476885643) (lf 102259413696528) (lf 11476885643) (lf 11476885643)) (node (lf 3154485289) (lf 981886979388571706) (lf 3154485289) (lf 3154485289)) (node (lf 16443400341) (lf 882810542673657912) (lf 16443400341) (lf 16443400341)) (node (lf 3326221) (lf 1044916484390027284) (lf 3326221) (lf 3326221))) (node (node (lf 1220755) (lf 783712105391308828) (lf 1220755) (lf 1220755)) (node (lf 135802102669479) (lf 131949717749836) (lf 135802102669479) (lf 135802102669479)) (node (lf 1990887) (lf 945866978798223434) (lf 1990887) (lf 1990887)) (node (lf 3490127) (lf 936846584397053988) (lf 3490127) (lf 3490127))) (node (node (lf 8117414157133615939732) (lf 92367298756648) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1564855) (lf 882782499154460684) (lf 1564855) (lf 1564855)) (node (lf 7449960495) (lf 945830694041714696) (lf 7449960495) (lf 7449960495)) (node (lf 10939367440) (lf 7674737340853250474026) (lf 10939367440) (lf 10939367440)))) (node (node (node (lf 2483200005) (lf 756690501989793808) (lf 8560280150977884684358) (lf 2483200005)) (node (lf 128105521160359) (lf 95665833705518) (lf 128105521160359) (lf 128105521160359)) (node (lf 113813078204559) (lf 127558314950692) (lf 113813078204559) (lf 113813078204559)) (node (lf 974959) (lf 7674593209172499939340) (lf 974959) (lf 974959))) (node (node (lf 81000834017453136398098442) (lf 5771952144) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 4362412049) (lf 119852807848000) (lf 4362412049) (lf 4362412049)) (node (lf 104576584825608357357961290) (lf 1044957721445335096) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3326245) (lf 7231952420594004721684) (lf 3326245) (lf 3326245))) (node (node (lf 10805747849) (lf 85769960620060) (lf 10805747849) (lf 10805747849)) (node (lf 8120705081) (lf 630578720997998600) (lf 8120705081) (lf 8120705081)) (node (lf 7047274567) (lf 990907373118521426) (lf 7047274567) (lf 7047274567)) (node (lf 3473761) (lf 891820483057057828) (lf 3473761) (lf 3473761))) (node (node (lf 1269903) (lf 981877084186689576) (lf 1269903) (lf 1269903)) (node (lf 97926681079912863791333380) (lf 81370236092436) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16175194321) (lf 9002776794681489833992) (lf 16175194321) (lf 16175194321)) (node (lf 783718705078321192) (lf 9002947954557074407474) (lf 783718705078321192) (lf 783718705078321192)))) (node (node (node (lf 9597689991) (lf 927833887449874448) (lf 9597689991) (lf 9597689991)) (node (lf 129204361732267) (lf 95665834098734) (lf 129204361732267) (lf 129204361732267)) (node (lf 53331750395977) (lf 1044957720237375526) (lf 53331750395977) (lf 53331750395977)) (node (lf 1958079) (lf 8117396131735627300876) (lf 1958079) (lf 1958079))) (node (node (lf 11745222795) (lf 6443155472) (lf 11745222795) (lf 11745222795)) (node (lf 1089973376418857106) (lf 8322285632) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 53332555816989) (lf 909834889686761540) (lf 53332555816989) (lf 53332555816989)) (node (lf 3506491) (lf 8117450179329202356244) (lf 3506491) (lf 3506491))) (node (node (lf 10537361547) (lf 774711501327269928) (lf 10537361547) (lf 10537361547)) (node (lf 138001260109979) (lf 1004410478170505224) (lf 138001260109979) (lf 138001260109979)) (node (lf 66528037642313) (lf 5460866824533992112136) (lf 66528037642313) (lf 66528037642313)) (node (lf 3277173) (lf 1044956066809085988) (lf 3277173) (lf 3277173))) (node (node (lf 303139) (lf 819749695282135084) (lf 303139) (lf 303139)) (node (lf 126457193447558) (lf 1004410478975811604) (lf 126457193447558) (lf 126457193447558)) (node (lf 16846315699) (lf 8117414143935113560072) (lf 16846315699) (lf 16846315699)) (node (lf 95668451147822) (lf 7674737348549831868472) (lf 95668451147822) (lf 95668451147822)))) (node (node (node (lf 9740205152082650513412) (lf 837765192095219728) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 4094009357) (lf 100063611813942) (lf 4094009357) (lf 4094009357)) (node (lf 1728595) (lf 1004406082942500914) (lf 1728595) (lf 1728595)) (node (lf 3219847) (lf 8560199054298754662412) (lf 3219847) (lf 3219847))) (node (node (lf 3422724115) (lf 756690504405811228) (lf 3422724115) (lf 3422724115)) (node (lf 7852204069) (lf 8053850184) (lf 7852204069) (lf 7852204069)) (node (lf 1827035) (lf 1099000917779185732) (lf 1827035) (lf 1827035)) (node (lf 3293511) (lf 828753594659684388) (lf 3293511) (lf 3293511))) (node (node (lf 85837127663781805736280076) (lf 819747497601056808) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723839311901) (lf 1098953083654496264) (lf 68723839311901) (lf 68723839311901)) (node (lf 2056427) (lf 7231790284410349322248) (lf 2056427) (lf 2056427)) (node (lf 3383707) (lf 9003056034351061729318) (lf 3383707) (lf 3383707))) (node (node (lf 127005338443943) (lf 94566053642284) (lf 127005338443943) (lf 127005338443943)) (node (lf 99740291179273090748661770) (lf 1098983322371915796) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 70926621122665) (lf 8117504215927661133832) (lf 70926621122665) (lf 70926621122665)) (node (lf 113262784528448) (lf 8560172059089269456956) (lf 113262784528448) (lf 113262784528448))))) (node (node (node (node (lf 1204363) (lf 113262784528460) (lf 8560226106682844512324) (lf 1204363)) (node (lf 57727112241161) (lf 95662343979054) (lf 57727112241161) (lf 57727112241161)) (node (lf 12249052440094493458444) (lf 111057050353700) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 70926889558109) (lf 828739301008506892) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 24740152582155) (lf 102262903357456) (lf 24740152582155) (lf 24740152582155)) (node (lf 4362461225) (lf 102262635151418) (lf 4362461225) (lf 4362461225)) (node (lf 2007237) (lf 891813887665029176) (lf 2007237) (lf 2007237)) (node (lf 3326229) (lf 9002758786880050085908) (lf 3326229) (lf 3326229))) (node (node (lf 5838659603) (lf 837755296893321244) (lf 5838659603) (lf 5838659603)) (node (lf 9076653869361651925158) (lf 119854821228630) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990851) (lf 1044946171204460618) (lf 1990851) (lf 1990851)) (node (lf 3227987) (lf 882806686598234148) (lf 3227987) (lf 3227987))) (node (node (lf 270351) (lf 92365419773992) (lf 270351) (lf 270351)) (node (lf 96718788228421268288241696) (lf 1004413776973873164) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16175194319) (lf 6789149491433807593480) (lf 16175194319) (lf 16175194319)) (node (lf 13087014928) (lf 9002947950159027896362) (lf 13087014928) (lf 13087014928)))) (node (node (node (lf 10000343173) (lf 85766739034128) (lf 8560226109981379395658) (lf 10000343173)) (node (lf 127555698237606) (lf 1080959575597350958) (lf 127555698237606) (lf 127555698237606)) (node (lf 8781650092566125265038) (lf 860285396503117862) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2105591) (lf 6936741460621285212172) (lf 2105591) (lf 2105591))) (node (node (lf 95118293049477) (lf 8053653520) (lf 95118293049477) (lf 95118293049477)) (node (lf 11216124835161132335144) (lf 8322121792) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 121510733373595) (lf 1004410481660166204) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195179) (lf 8117396136133673811988) (lf 3195179) (lf 3195179))) (node (node (lf 1515669) (lf 981870486714155036) (lf 1515669) (lf 1515669)) (node (lf 12416630952) (lf 666607518017028104) (lf 12416630952) (lf 12416630952)) (node (lf 16040927463) (lf 1044957723190165586) (lf 16040927463) (lf 16040927463)) (node (lf 3162467) (lf 1098986069003108388) (lf 3162467) (lf 3162467))) (node (node (lf 1564823) (lf 1080956277599633448) (lf 1564823) (lf 1564823)) (node (lf 1630279) (lf 1004393986301149204) (lf 1630279) (lf 1630279)) (node (lf 1153054011731804368) (lf 7305739390291907379208) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 107213658980392) (lf 7231970454783723536440) (lf 107213658980392) (lf 107213658980392)))) (node (node (node (lf 11208351879) (lf 92367030124560) (lf 11208351879) (lf 11208351879)) (node (lf 8633913991695816810658) (lf 100060658925622) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 53331750395921) (lf 860285396771553322) (lf 53331750395921) (lf 53331750395921)) (node (lf 8658067553) (lf 7674692288364302270476) (lf 8658067553) (lf 8658067553))) (node (node (lf 13892968591) (lf 119853210615824) (lf 13892968591) (lf 13892968591)) (node (lf 3825623061) (lf 113254932774984) (lf 3825623061) (lf 3825623061)) (node (lf 68725987057741) (lf 936856481008582724) (lf 68725987057741) (lf 68725987057741)) (node (lf 3408193) (lf 8560181044298291658772) (lf 3408193) (lf 3408193))) (node (node (lf 14698111123) (lf 6862972514117985091624) (lf 14698111123) (lf 14698111123)) (node (lf 9224227824150619963546) (lf 909801897895477256) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 108807751456828358694338600) (lf 6789032397843495747592) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3424633) (lf 6936777503711955402790) (lf 3424633) (lf 3424633))) (node (node (lf 1368227) (lf 94562832351276) (lf 1368227) (lf 1368227)) (node (lf 40136939708425) (lf 909832138022010900) (lf 40136939708425) (lf 40136939708425)) (node (lf 8389599349) (lf 7674728314962298044424) (lf 8389599349) (lf 8389599349)) (node (lf 107214061633582) (lf 8117477220718175928376) (lf 107214061633582) (lf 107214061633582)))) (node (node (node (lf 11342520453) (lf 95663283355664) (lf 11342520453) (lf 11342520453)) (node (lf 11611234445) (lf 102259682181178) (lf 11611234445) (lf 11611234445)) (node (lf 12470512453668770955282) (lf 1004411580500721714) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 3318163) (lf 9002956940865608237068) (lf 3318163) (lf 3318163))) (node (node (lf 5570453523) (lf 774704902110019612) (lf 5570453523) (lf 5570453523)) (node (lf 7852236821) (lf 981897974504865868) (lf 7852236821) (lf 7852236821)) (node (lf 12986944728738600452128) (lf 945864786217418822) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3162443) (lf 990883183660941348) (lf 3162443) (lf 3162443))) (node (node (lf 121506572230797) (lf 837761894768394280) (lf 121506572230797) (lf 121506572230797)) (node (lf 103916399599773) (lf 1004384090159480844) (lf 103916399599773) (lf 103916399599773)) (node (lf 16846250187) (lf 8117233999950018412552) (lf 16846250187) (lf 16846250187)) (node (lf 3539327) (lf 6936804527508742930474) (lf 3539327) (lf 3539327))) (node (node (lf 127005875364007) (lf 94564443062316) (lf 127005875364007) (lf 127005875364007)) (node (lf 1053962173398212802) (lf 105014769303588) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13872496543863466164280) (lf 8560235080896750436360) (lf 13872496543863466164280) (lf 13872496543863466164280)) (node (lf 13087014976) (lf 9002920938456868274236) (lf 13087014976) (lf 13087014976)))))) (node (node (node (node (node (lf 90119) (lf 13087211584) (lf 8560280145480326545468) (lf 90119)) (node (lf 8486322024707295297670) (lf 981879283209945132) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921925) (lf 101161445556260) (lf 44535388921925) (lf 44535388921925)) (node (lf 8389615707) (lf 6272559594774731063308) (lf 8389615707) (lf 8389615707))) (node (node (lf 5033517067) (lf 100059853537296) (lf 5033517067) (lf 5033517067)) (node (lf 96218744414351) (lf 1080966172667019322) (lf 96218744414351) (lf 96218744414351)) (node (lf 1089990970752647314) (lf 1004418177570586674) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 3260681) (lf 828743699055018004) (lf 3260681) (lf 3260681))) (node (node (lf 14161436819) (lf 774704905868115996) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730989123407855638) (lf 119853210615884) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 876645) (lf 1004423676470984774) (lf 876645) (lf 876645)) (node (lf 3342667) (lf 891806189405683748) (lf 3342667) (lf 3342667))) (node (node (lf 121508719763613) (lf 92364077531176) (lf 121508719763613) (lf 121508719763613)) (node (lf 12684984476) (lf 860280996711710732) (lf 12684984476) (lf 12684984476)) (node (lf 16108044460) (lf 801715503818375176) (lf 16108044460) (lf 16108044460)) (node (lf 95668450738192) (lf 7453331375972059414570) (lf 95668450738192) (lf 95668450738192)))) (node (node (node (lf 872488965) (lf 13087014998) (lf 7674755370644922777670) (lf 872488965)) (node (lf 57728185999397) (lf 95665565204526) (lf 57728185999397) (lf 57728185999397)) (node (lf 100949364644900102929465358) (lf 115455096930340) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 14020102025499227422780) (lf 936825693676011532) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 24740957921293) (lf 119852807749648) (lf 24740957921293) (lf 24740957921293)) (node (lf 7583686673) (lf 119852807815232) (lf 7583686673) (lf 7583686673)) (node (lf 1098999269451923604) (lf 936849883938816056) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 3490079) (lf 6936777493816350752788) (lf 3490079) (lf 3490079))) (node (node (lf 12282159251) (lf 85767678853148) (lf 12282159251) (lf 12282159251)) (node (lf 4362543159) (lf 105013293342740) (lf 4362543159) (lf 4362543159)) (node (lf 7047258149) (lf 945870277333106768) (lf 7047258149) (lf 7047258149)) (node (lf 3359067) (lf 882808885621522468) (lf 3359067) (lf 3359067))) (node (node (lf 86441664369572614215221262) (lf 92365419806760) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 680003) (lf 990868890211549196) (lf 680003) (lf 680003)) (node (lf 16040911023) (lf 8560036922513145774088) (lf 16040911023) (lf 16040911023)) (node (lf 10939760656) (lf 7231970451485188653106) (lf 10939760656) (lf 10939760656)))) (node (node (node (lf 882786900221427845) (lf 85770228695056) (lf 8560280156475442823248) (lf 882786900221427845)) (node (lf 1400875) (lf 95663954772014) (lf 1400875) (lf 1400875)) (node (lf 62127843434573) (lf 1004411579695415334) (lf 62127843434573) (lf 62127843434573)) (node (lf 2056431) (lf 9002776796880513089548) (lf 2056431) (lf 2056431))) (node (node (lf 774704907278172292) (lf 6443073552) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 102816619585683) (lf 8053768256) (lf 102816619585683) (lf 102816619585683)) (node (lf 8191345281055680184474) (lf 1044940129527726140) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3326257) (lf 7453331363877431509012) (lf 3326257) (lf 3326257))) (node (node (lf 828750302433935496) (lf 981870488995971100) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 94905178124558541550600218) (lf 1004393985495842824) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16040911015) (lf 1044956066809110620) (lf 16040911015) (lf 16040911015)) (node (lf 3309929) (lf 945866977925742628) (lf 3309929) (lf 3309929))) (node (node (lf 2214830097) (lf 783720897457799212) (lf 2214830097) (lf 2214830097)) (node (lf 98530627489893313900199942) (lf 1004400583371014164) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16577896691) (lf 8560117987306438590472) (lf 16577896691) (lf 16577896691)) (node (lf 837765199141748782) (lf 9002857885863061717048) (lf 837765199141748782) (lf 837765199141748782)))) (node (node (node (lf 1122313) (lf 94563100622864) (lf 1122313) (lf 1122313)) (node (lf 3020251173) (lf 1080963973643763766) (lf 3020251173) (lf 3020251173)) (node (lf 62128917192721) (lf 936853737262678058) (lf 62128917192721) (lf 62128917192721)) (node (lf 8657969249) (lf 8117450174931155845132) (lf 8657969249) (lf 8657969249))) (node (node (lf 1140957193) (lf 131949449314320) (lf 1140957193) (lf 1140957193)) (node (lf 3422855189) (lf 8053686344) (lf 3422855189) (lf 3422855189)) (node (lf 14832853149) (lf 990899676537126980) (lf 14832853149) (lf 14832853149)) (node (lf 3178821) (lf 7748569341049868779540) (lf 3178821) (lf 3178821))) (node (node (lf 1286173) (lf 783718700582027304) (lf 1286173) (lf 1286173)) (node (lf 4094124077) (lf 945830694914506760) (lf 4094124077) (lf 4094124077)) (node (lf 16108036264) (lf 9002641686692668473352) (lf 16108036264) (lf 16108036264)) (node (lf 3219847) (lf 8560118003799113007142) (lf 3219847) (lf 3219847))) (node (node (lf 56627600613383) (lf 94566053576748) (lf 56627600613383) (lf 56627600613383)) (node (lf 44535120437257) (lf 945860935041040404) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121147447) (lf 7748524298456525225992) (lf 8121147447) (lf 8121147447)) (node (lf 107214598504502) (lf 9003002001051137835064) (lf 107214598504502) (lf 107214598504502))))) (node (node (node (node (lf 1106053) (lf 113262784528456) (lf 8117459212916736180292) (lf 1106053)) (node (lf 22542605918217) (lf 8855256906177794457646) (lf 22542605918217) (lf 22542605918217)) (node (lf 42336231399437) (lf 107764957872164) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846315739) (lf 7674512144379207122956) (lf 16846315739) (lf 16846315739))) (node (node (lf 13624254603) (lf 1080963973643681808) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176664260750) (lf 102261024423994) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1728661) (lf 1099000916571226162) (lf 1728661) (lf 1728661)) (node (lf 3244301) (lf 909808493555646484) (lf 3244301) (lf 3244301))) (node (node (lf 1946329093) (lf 783712103512260636) (lf 1946329093) (lf 1946329093)) (node (lf 101717107957911) (lf 8053850188) (lf 101717107957911) (lf 101717107957911)) (node (lf 942187) (lf 1099000917913403462) (lf 942187) (lf 942187)) (node (lf 3359055) (lf 846774590507466788) (lf 3359055) (lf 3359055))) (node (node (lf 121508719730829) (lf 92365419708456) (lf 121508719730829) (lf 121508719730829)) (node (lf 516151) (lf 828739303625916428) (lf 516151) (lf 516151)) (node (lf 1957999) (lf 891787497707962376) (lf 1957999) (lf 1957999)) (node (lf 10939269136) (lf 7305793452179133595690) (lf 10939269136) (lf 10939269136)))) (node (node (node (lf 1409392645) (lf 13087244384) (lf 8560226107782356140102) (lf 1409392645)) (node (lf 7046766601) (lf 95663954657326) (lf 7046766601) (lf 7046766601)) (node (lf 131405666967755) (lf 122610311200804) (lf 131405666967755) (lf 131405666967755)) (node (lf 1056863) (lf 1098955282677268492) (lf 1056863) (lf 1056863))) (node (node (lf 80999653353768227677749252) (lf 8322023440) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4362444817) (lf 8322089024) (lf 4362444817) (lf 4362444817)) (node (lf 1794139) (lf 1004423675531460664) (lf 1794139) (lf 1794139)) (node (lf 3227941) (lf 8560090972305744085012) (lf 3227941) (lf 3227941))) (node (node (lf 12416376969) (lf 85767007830044) (lf 12416376969) (lf 12416376969)) (node (lf 66524816023607) (lf 122609103093823) (lf 66524816023607) (lf 66524816023607)) (node (lf 1892455) (lf 1004423677142073424) (lf 1892455) (lf 1892455)) (node (lf 3375457) (lf 990895278289027108) (lf 3375457) (lf 3375457))) (node (node (lf 1564833) (lf 927833888658145320) (lf 1564833) (lf 1564833)) (node (lf 1728707) (lf 1098955282677751820) (lf 1728707) (lf 1728707)) (node (lf 7584161873) (lf 7305676339897124077576) (lf 7584161873) (lf 7584161873)) (node (lf 89620667629596) (lf 9002902918560800620594) (lf 89620667629596) (lf 89620667629596)))) (node (node (node (lf 2617319431) (lf 92363272028176) (lf 9003056064037875679324) (lf 2617319431)) (node (lf 90068884532266470469812234) (lf 95665833902126) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 44535523123217) (lf 1004418176765280294) (lf 44535523123217) (lf 44535523123217)) (node (lf 2023647) (lf 7305739392490930634764) (lf 2023647) (lf 2023647))) (node (node (lf 5301739535) (lf 113256140750864) (lf 5301739535) (lf 5301739535)) (node (lf 837769598262853778) (lf 119855089664064) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1810525) (lf 891820491177246788) (lf 1810525) (lf 1810525)) (node (lf 3522871) (lf 9002857866071852417044) (lf 3522871) (lf 3522871))) (node (node (lf 6107127827) (lf 774711499179786280) (lf 6107127827) (lf 6107127827)) (node (lf 103916399583387) (lf 1004403881100640264) (lf 103916399583387) (lf 103916399583387)) (node (lf 9076870068535266164902) (lf 1099005865245966440) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3482023) (lf 1044949469739221028) (lf 3482023) (lf 3482023))) (node (node (lf 6509830161) (lf 8855220876281263800364) (lf 6509830161) (lf 6509830161)) (node (lf 126457663250626) (lf 1004406080929234964) (lf 126457663250626) (lf 126457663250626)) (node (lf 16577880275) (lf 7453331357280361742344) (lf 16577880275) (lf 16577880275)) (node (lf 927848737299611694) (lf 8117450199120411656248) (lf 927848737299611694) (lf 927848737299611694)))) (node (node (node (lf 9740061023700435124228) (lf 94566053412880) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 24741897609229) (lf 100062001168438) (lf 24741897609229) (lf 24741897609229)) (node (lf 16107839694) (lf 1098971775352168490) (lf 16107839694) (lf 16107839694)) (node (lf 3162371) (lf 8117459182130410602508) (lf 3162371) (lf 3162371))) (node (node (lf 82209907356971112272592904) (lf 6715371533333206204444) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 4094107669) (lf 131948912230472) (lf 4094107669) (lf 4094107669)) (node (lf 778331) (lf 1044957722250641476) (lf 778331) (lf 778331)) (node (lf 3342661) (lf 8117513229723985657876) (lf 3342661) (lf 3342661))) (node (node (lf 51129237020685) (lf 819747495453573160) (lf 51129237020685) (lf 51129237020685)) (node (lf 4362575917) (lf 1044940126038065160) (lf 4362575917) (lf 4362575917)) (node (lf 8255266859) (lf 6567707497755597504520) (lf 8255266859) (lf 8255266859)) (node (lf 3441021) (lf 7674728331454972461094) (lf 3441021) (lf 3441021))) (node (node (lf 88859811120682653817520134) (lf 981879282807144492) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 1044940126843371540) (lf 1663051) (lf 1663051)) (node (lf 135805928259766) (lf 7674755336560062316552) (lf 135805928259766) (lf 135805928259766)) (node (lf 102265520750650) (lf 7674728343549600366652) (lf 102265520750650) (lf 102265520750650))))) (node (node (node (node (lf 1597573) (lf 10939727944) (lf 8117477227315245695044) (lf 1597573)) (node (lf 7046766631) (lf 837765194645454894) (lf 7046766631) (lf 7046766631)) (node (lf 51132727140365) (lf 108858027065380) (lf 51132727140365) (lf 51132727140365)) (node (lf 16846119099) (lf 9002677717688710758412) (lf 16846119099) (lf 16846119099))) (node (node (lf 13624369291) (lf 102259682131984) (lf 13624369291) (lf 13624369291)) (node (lf 4362461229) (lf 102261024456762) (lf 4362461229) (lf 4362461229)) (node (lf 1810629) (lf 882806688410271800) (lf 1810629) (lf 1810629)) (node (lf 3457297) (lf 1098959680723779604) (lf 3457297) (lf 3457297))) (node (node (lf 10537312389) (lf 819740898383806492) (lf 10537312389) (lf 10537312389)) (node (lf 135801968418983) (lf 8322482252) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990891) (lf 1004418179181199434) (lf 1990891) (lf 1990891)) (node (lf 3539279) (lf 1044932977064558628) (lf 3539279) (lf 3539279))) (node (node (lf 8117414155484147122316) (lf 92364077596712) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564847) (lf 891817738975625228) (lf 1564847) (lf 1564847)) (node (lf 7449731119) (lf 990866690986508296) (lf 7449731119) (lf 7449731119)) (node (lf 13086933008) (lf 8560181056392919564330) (lf 13086933008) (lf 13086933008)))) (node (node (node (lf 4630683653) (lf 774704900767711248) (lf 9003002008747719229510) (lf 4630683653)) (node (lf 128104447402121) (lf 927837185985052718) (lf 128104447402121) (lf 128104447402121)) (node (lf 131405532684431) (lf 134153237332004) (lf 131405532684431) (lf 131405532684431)) (node (lf 909407) (lf 8560036924712169029644) (lf 909407) (lf 909407))) (node (node (lf 81000834017453136196747268) (lf 119852807815184) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 7583834153) (lf 6443073600) (lf 7583834153) (lf 7583834153)) (node (lf 104576584825608357357895706) (lf 1098983324787834936) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3162407) (lf 7305739396888977145876) (lf 3162407) (lf 3162407))) (node (node (lf 1319061) (lf 85770229055516) (lf 1319061) (lf 1319061)) (node (lf 8120639529) (lf 1004379691844468744) (lf 8120639529) (lf 8120639529)) (node (lf 7047274535) (lf 1004423677276291154) (lf 7047274535) (lf 7047274535)) (node (lf 3490145) (lf 909834881834975268) (lf 3490145) (lf 3490145))) (node (node (lf 1564827) (lf 981877086065737768) (lf 1564827) (lf 1564827)) (node (lf 11953940559313576148996) (lf 122605478903828) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 17248952553) (lf 6936777487219280986120) (lf 17248952553) (lf 17248952553)) (node (lf 92363272028195) (lf 9002956961756329164850) (lf 92363272028195) (lf 92363272028195)))) (node (node (node (lf 10134560903) (lf 981877083783626768) (lf 10134560903) (lf 10134560903)) (node (lf 102815948431499) (lf 837769590544482358) (lf 102815948431499) (lf 102815948431499)) (node (lf 62127843418185) (lf 1098983323579875366) (lf 62127843418185) (lf 62127843418185)) (node (lf 9445859000902036996286) (lf 8560117989505461846028) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 13892706443) (lf 131948912230416) (lf 13892706443) (lf 13892706443)) (node (lf 8929061901273685835922) (lf 131949449314368) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725718605901) (lf 909834883244310596) (lf 68725718605901) (lf 68725718605901)) (node (lf 3522875) (lf 8560172037099036901396) (lf 3522875) (lf 3522875))) (node (node (lf 12550643867) (lf 8855211866882985787432) (lf 12550643867) (lf 12550643867)) (node (lf 7010609527555859234970) (lf 891817738707189768) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 66527500509225) (lf 630578717038575624) (lf 66527500509225) (lf 66527500509225)) (node (lf 3252619) (lf 1098999263142838308) (lf 3252619) (lf 3252619))) (node (node (lf 319523) (lf 819749698234925100) (lf 319523) (lf 319523)) (node (lf 1035941177349128326) (lf 891817739512496148) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16309182643) (lf 8560136001704948105224) (lf 16309182643) (lf 16309182643)) (node (lf 107214061436974) (lf 8117459206319666413624) (lf 107214061436974) (lf 107214061436974)))) (node (node (node (lf 9740205152083120300038) (lf 95661806960656) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 33538124849165) (lf 100063880249398) (lf 33538124849165) (lf 33538124849165)) (node (lf 12470512453668972421186) (lf 882810542271004722) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 3260675) (lf 8117504218126684389388) (lf 3260675) (lf 3260675))) (node (node (lf 5570207763) (lf 756690505747988508) (lf 5570207763) (lf 5570207763)) (node (lf 7852204053) (lf 8322285640) (lf 7852204053) (lf 7852204053)) (node (lf 1827023) (lf 1004413780866187334) (lf 1827023) (lf 1827023)) (node (lf 3342663) (lf 846767993437601828) (lf 3342663) (lf 3342663))) (node (node (lf 85837127663781805736230924) (lf 819747499211669544) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4094009373) (lf 1099000913752653832) (lf 4094009373) (lf 4094009373)) (node (lf 1925323) (lf 7305577260705321746440) (lf 1925323) (lf 1925323)) (node (lf 3408255) (lf 6789203553321033809962) (lf 3408255) (lf 3408255))) (node (node (lf 100616656707719) (lf 94566322077740) (lf 100616656707719) (lf 100616656707719)) (node (lf 99740291233316286277107722) (lf 1099000914557960212) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 66528306077753) (lf 8560226073697495678984) (lf 66528306077753) (lf 66528306077753)) (node (lf 13086933056) (lf 9002893916859104002108) (lf 13086933056) (lf 13086933056))))) (node (node (node (node (lf 1597579) (lf 13087014988) (lf 9002947964452679057476) (lf 1597579)) (node (lf 3825541157) (lf 95662612414510) (lf 3825541157) (lf 3825541157)) (node (lf 12249052440094493409292) (lf 122609103093796) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 68727329235005) (lf 846753699786424332) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 42332338626571) (lf 4832362512) (lf 42332338626571) (lf 42332338626571)) (node (lf 3154452497) (lf 102262903668794) (lf 3154452497) (lf 3154452497)) (node (lf 1613973) (lf 1004411580903374904) (lf 1613973) (lf 1613973)) (node (lf 3391773) (lf 6936741465019331723284) (lf 3391773) (lf 3391773))) (node (node (lf 5838921751) (lf 837755297698627612) (lf 5838921751) (lf 5838921751)) (node (lf 9076653869361651925142) (lf 131948912312406) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990819) (lf 1044957722653294666) (lf 1990819) (lf 1990819)) (node (lf 3277139) (lf 936849882931986468) (lf 3277139) (lf 3277139))) (node (node (lf 778273) (lf 1080956277062434856) (lf 778273) (lf 778273)) (node (lf 1597507) (lf 936825694683004940) (lf 1597507) (lf 1597507)) (node (lf 16175194287) (lf 7231871349203642138632) (lf 16175194287) (lf 16175194287)) (node (lf 131952334995472) (lf 9003056036550084984874) (lf 131952334995472) (lf 131952334995472)))) (node (node (node (lf 13221568645) (lf 85767007469584) (lf 9002956974950468698186) (lf 13221568645)) (node (lf 127554691580040) (lf 95665565302830) (lf 127554691580040) (lf 127554691580040)) (node (lf 8781650092016033906830) (lf 1004400584578973734) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2105583) (lf 7231889365801174908940) (lf 2105583) (lf 2105583))) (node (node (lf 774704907278172292) (lf 8322088976) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11216124825265393434640) (lf 113256140750912) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 138003542139035) (lf 1004413780195098684) (lf 138003542139035) (lf 138003542139035)) (node (lf 3309867) (lf 8560117993903508357140) (lf 3309867) (lf 3309867))) (node (node (lf 12416458889) (lf 85768350040092) (lf 12416458889) (lf 12416458889)) (node (lf 1531963) (lf 1004384089891045384) (lf 1531963) (lf 1531963)) (node (lf 16577798375) (lf 1098993770618060882) (lf 16577798375) (lf 16577798375)) (node (lf 3309923) (lf 936857579513495588) (lf 3309923) (lf 3309923))) (node (node (lf 1826967) (lf 1080956277868068904) (lf 1826967) (lf 1826967)) (node (lf 47834058006599) (lf 860280997248581652) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990771) (lf 7453313342881852227592) (lf 1990771) (lf 1990771)) (node (lf 107213659013160) (lf 7305757431078695960632) (lf 107213659013160) (lf 107213659013160)))) (node (node (node (lf 13355835527) (lf 92367298560016) (lf 13355835527) (lf 13355835527)) (node (lf 8633859947400709554314) (lf 927841584031465526) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62127843418129) (lf 860288695306485802) (lf 62127843418129) (lf 62127843418129)) (node (lf 8658067521) (lf 8560136003903971360780) (lf 8658067521) (lf 8658067521))) (node (node (lf 927837190347636870) (lf 119855089664016) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 7852204083) (lf 5771984968) (lf 7852204083) (lf 7852204083)) (node (lf 53332555702301) (lf 1004417079266902084) (lf 53332555702301) (lf 53332555702301)) (node (lf 3440961) (lf 9002902902068126203924) (lf 3440961) (lf 3440961))) (node (node (lf 12550627467) (lf 783718698434543656) (lf 12550627467) (lf 12550627467)) (node (lf 9224227823600260169882) (lf 1004413776705437704) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 132506789404841) (lf 6936606350433440595976) (lf 132506789404841) (lf 132506789404841)) (node (lf 3449251) (lf 9002812839971183280166) (lf 3449251) (lf 3449251))) (node (node (lf 1400995) (lf 94563100786732) (lf 1400995) (lf 1400995)) (node (lf 57729796874311) (lf 1004413777510744084) (lf 57729796874311) (lf 57729796874311)) (node (lf 13724936103172250681444) (lf 8117450172732132589576) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 95668451377198) (lf 8117504242315940200504) (lf 95668451377198) (lf 95668451377198)))) (node (node (node (lf 92368171745412) (lf 95663954444304) (lf 92368171745412) (lf 92368171745412)) (node (lf 12684992653) (lf 927843783054721082) (lf 12684992653) (lf 12684992653)) (node (lf 102158438020456222074355730) (lf 909832140035276850) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 3326211) (lf 8560280119092047478796) (lf 3326211) (lf 3326211))) (node (node (lf 10134659219) (lf 774704902646890524) (lf 10134659219) (lf 10134659219)) (node (lf 7852040213) (lf 113256140750924) (lf 7852040213) (lf 7852040213)) (node (lf 12987084341976450695200) (lf 945864779774967878) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3195211) (lf 1044926379994693668) (lf 3195211) (lf 3195211))) (node (node (lf 121508719730843) (lf 837761896110571560) (lf 121508719730843) (lf 121508719730843)) (node (lf 12685099180) (lf 105012755988492) (lf 12685099180) (lf 12685099180)) (node (lf 16846250155) (lf 8559955857719852957704) (lf 16846250155) (lf 16846250155)) (node (lf 13086752803) (lf 8117396148228301717546) (lf 13086752803) (lf 13086752803))) (node (node (lf 6715398561535624495238) (lf 94566053675052) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 981897982089117834) (lf 122606955348004) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13872528070710259417144) (lf 8560280116893024223240) (lf 13872528070710259417144) (lf 13872528070710259417144)) (node (lf 131954482479168) (lf 8117504244514963456060) (lf 131954482479168) (lf 131954482479168)))))))
set_option maxRecDepth 524288 in
private def p24013 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd0a125c1d904951b961c59050873b0e2c1ce43b587420ed21dcc3a1077111ee1d3847a878f0e8c1e343c987460f221e6c3a3079911de1d3847688ff0e9c23f4479874e11e225bc4ef096d109e2798426896b13bc25a46a58dca1a92371c6e50dc51b5e37286d68d9f1b9436741a78e72069a350c7390d411bee39c87148d331ce434c46d98e721bea006c6d900191b1e36c86c68d6b1b6435a46958db21a52345c6d90d1519ee396867a8d271cb4349474d8e9e1d32389c74f0e251be63a786f88e471d7c39147558eda1daa394c76d0e511c2e3b6870a8da71db4369473d8eea1cf2393c7750e4d1c3e3ba870e8da31dd436846c98eea1b223a4c7490ea91cae3ab872a8e031d5c38046c38eae1b0a347c7570d1d14463b285108cdf1d9433747198eca1c6231cc77d0c711dce3bb86388e831dec31c473f8ef218e239ec7730c71144639e85108d531d0428846a78e7e14420d3c6a7034d1a9635481a68cff1a940d3400d8cfe003233dc67b001919de33b800c8ce719cc006466f8cde00321a0c38d06810d161c68344868f0e341a344ab89e212aa256c4f1095910962798424885713cc215442989e610a21fbc3a507ed0fce1d283f288fb0e9c23e44ff89da13fa27dc4ed09f513f627684fca19b0744866509b8ae2426a846c3ad211942462eb9090a10f0eb4843505783c2415a840c38d210142261d69088a10b13d48424745872e1d12146c39705190a4e1cb8292887f13dc21f425b83be096a12fc1df04bd09760ef825c898b13d42624405875a10121ffc3ad07fd0ff61d683fc92ef07844bb443989ee10e221ec4f708790c761ca831c86430e541904323872a0c8a1afc39306bd0d661c9835886af0e4c1ab420583ba0812100c1dd0401081e0ee820684c3077c13042cf83c20b3a169c1e105a5121e1d7848683ff07740ff43d587560f5218dc39506350c7e1ca831e85af078416b42d183c20b4216ac1e105a9098e0ef826287a70eac1e943cf87560f3a1e8c3ab07a110061d6840088070eb420144cd89ea1332264c4f50991131e27a84c6899713d4265505d875a41721ebc3ab07ad06660f08198a1b7010c83350d98b3e16f286bc037076d435628a85e08e4b1ce439246cb8ebe1b2a869c05d038943460ab81908513195c14481c487af01942a683d6a19f036406a8022876f0e841db50cd89da19ac27f50cb85560ab445546a38dca1a8a281c4ed0a0543262a18564a18f166c2cc8520a18b0e54092831aa18717e4860c7330ebb1d7c3ae50bf82aa02ec0c8435b87260d6a85ec1a90366051a360c6d90d8142ee0d881bf028d42e685b8059040942de2a585470cad42d61288358a167074c0a350b1854e289a3a3c7470d131cb434450af824a0c82856c3ab0a820f4a855c1dd0a8608021aec39306b942a632d85dd0c490a461cb8290a14f14942ae50a5851a168e2d385a30a410ece1d083b2849f0764041824e814f22c449780a713d5428e1f48525076d428620b84150816405a519ca33155a0a8c45e509f81d603b46ae509d872617242e6835ea1370764043824e8ddb1cb4376469d8db21a7284cc5130a2a1862831c54d20c5425e32f839c81ff02ec07f805d004542561d584f707ad424e043824c85430a8415b88769df3088410a8ef8a123041c2434307871e0c1a847c6830dd10b2e01683b4824f008c09382cb063d423604783fea1171cc434fc76d0d3d032626a89fa818b031400880c8840707741015089811e1002831c1dd20c510ee27b80dd0875421e0478402a10b183c24084c8a1071b8439bc7390e6d42063068151068941fe1c986150b32195a83ec4f50726185c32b41998bae041c1694197832e06a40cc507b841e41e60f1907780e61d9e35686838ece1a0a83ac05100e941ce0c780c6a0e308a40f1506f8ce21b9a836c22304ce078a37ec6fd0eca1b9a835c5ad08d90eee00f80110775417e2db85b30cad415e2ea861705a91a6e3a4869a8e8b167c1484705875a160404c84008d6f1c1435b443b8b5210ea147c397051d060627b85a9087d03fe0bc81810176071407f81dd0182008c0bc818120ad1d0e0f0905e8e3f13dc21d46f58e5a1bd2378c7650df919c633886f08e1b1bc4382c7650e851bfe3a7870c8d771d9435d46f38d7a1bfa33cc6790e3d19d633a87448d7b19d4379428b872e0a2a33ec67d0e091ae635c87670d7941a63b286b6a0cf0ea41dd50658e6a1a5e3a78696824f04a409380228247048c0908022a0c70194102497782020b4a194c329066a0c9c19989768653418c53483291325418e195833712dd417e08085cd05a53f7682f8fcf081e3f7282fc41108323f2a82ec15502b2100a0f1c1d503c51f660ee85150592081a3d0c7d920ba1e8479982db1f551f6682f82f105b20bb478c46438c8618ec0ab835a8f430b7c17a8f0e8f131e243ff8791054e1f2a3c4c7890fb20a8c3d0505da0ba417e82f82e505f63c3282fcf2505c23e9243ac2a5057621d282ecf1b1f420ba47e34447a0ba111c82f906195c6119c458505f88c2113457f505da0ba2c34464846315c9417682d8af395e6117445d505b88aa116422188ce888f115c22d844715d51e2615282bb0f11416602e905780c2071282ac2a50576220a829d05320aa009c0158e04a0ab414c6b480311aa9414e014802f006a355a828c1d10739) (q (ReplayFast.packedGroup 6 0x2b7c3a74bd787260e5c5cbc5810132098a56fc6ef0d1601d23b3c76703c524ee88b855a8d9b003c83342d785ae127c833803f093a2cec5a082ff16e50fd62b883f48c970aec1538a1e890f228443d82a511910e6e289840085af24ec2788487177246cc1c9865503820e240d781b7072a0e5c24f90db20ce003c00880130916125c32582070326144c28a854308060b5c21f8c1b172e2b7c5508a8d145629b4570892f15ba17a408f81510c1a07242cb8be10d9a1d041cd8308972f06bc0db81931a0633f45cb84b112792b7e1df83e315fa34e42588d449277019c2438bb9236606f40d781b7093e436c0a384970c960c940c98b0315be2c14642893b172e13541f18d44972f2e5c5eb816f1a0532161ca83972156436c11a8b8d01ce230a243cbb922be121c83347678ece01d263fc76703c52f8627980d3034d121e8d98393072a0e5c007801100260094022803f008607fc10382090a261454297854305ae46dc2438bd7182a0b9c63d448787260e5c131848717de2f8459d8bb3177e149c1f1805104de078c35586ad0ce219d41e4855b084241aa243c393072a0b5c2438b4105ce2d22243c393072a0b5c32584031836104404291b9090e0f8c24b8d44890f075402883a307260e5416b8c7f0cde03dc07a8487190946e624b8c2aa36b020c07e91b503c531fe34086ab00e602ac0f182e70a4e322a60dcbdd18360b9c63f51b796f22e241738b7ea36b19ec359515f8882070432a91b3087a2bae8af905b15d6112445c464b8c9606dc2458497099146ce1ca8397236315340328206a35f144c00c8206a35b15dc84351ab803203028d4c42d0e090f1629a83c4a34f016c1ea410787260e5408385d705ad44262bb858497f30e4c1cb910897732ee45fc51a5837a06bc0a34c578b9a0b42620c083016d30f634786ae9773315c61e82e717720b6c62050a787b614d485351a38a820f528d0c1190701315e1c9839505a2451c2e68bb905fe315a8cfc03f20cd310609e8c40a33b0e541cb805903fd466e1b9872ca3330e34304873ca32f0dac1b98a7aa32b0d9408f85e9058a0c9c183872d0d921b6a87fd0ff03c5464e0ef81dd051944662ea9118a323179c162832b0609463e75d8fe305fe3c7a8c6c3350bba3f8a89bc023219e44da8c5c0a9038e05d28c4c28f052209540fa85208bf317942fc51878af2161288ec0d3223946160e780cf2296140a1d9c04f005a01d484783b2a307058c30b84c8a28b19748a240a1814205240ba51818cba134c1e5517f89a20fc4222903aa2fb073c2318502861317a408f8308a2f713840ba477189c61dc28bcc52d076d45de83d86288ee30db43b85175a2ea08bc1108f22a2eb371c1118d889207134c2708902a2e7181c87551718bca17ea8b7c48309d1251e26e84df09a2251a58dcb1b11c611144684b1b88ba112458d516d8726055c0e2516b82ae0d728b4c6110c2a14828b3c5a901ba10f2880c11f220145968a387a0a2c702348b0c57904bd457e222845d08aa22ca448c3271121457608f85e9034e1b34183515b81b207ec148411b822a046c0115159809e07ba8abc27f21c9455608c8194a27716a489d5153a14a11b22bfc57f04c1454613e90a4a29f181c313514d8c0e2b328a5c4270e271c4c39a5149863617ac16a514782020b3a8a2c4ff20f618928a1c3070d9e18e28a0c0cf019a2912875c65d21d544fe8678290a27b0ebc1d684c6a277037414851398b9a1782880c5e9060d1c5e88087108d4b1a9438b46d582ba0712351c6a302e91a8635086d48ee3052c304877102e902fe02080bea26f094c147513583e20a34145864d03760c82899c2d1059e0414842513184a2429606e90a4a25f1a54377512d8cea1ba288dc393223544ae83d84fea2531ca4398512783a60642892c64721d9442e0a5910aa247054c0aa8022a2170db488551218c120d94313511f87e244762cb8426a23718441ad91198ba2195a88bc6750d59445682e843ea22718541ae50f3838e443c1b690f2a22309f4062510f89c219741e5510d84a218ec31f835d036a43b2885c609068d44262bc825c9c8709cc72146f98df21cd2883c237028d441608b81130045440e39f91018e4612b287fc6b50ddd43f68328502a1f706ec0a350f98c1a0fc425b50f781a610a287ac617099943ce30484e10cba424a878c125063d43be02080c0859b18440ad82cd06bd43b6128828e8ee3189c351c6a30ee1032e06581c4a1d7424c1e5506da0da1b72874c5430405439e2a683d4a1cb074c08c8192a1c7058c30b84caa1c31b8439b8502a1bf420c1e550dd82ea422c1e550cb8b220efc21450b98c12189a85ac05700fd42be2cf828ea14b16a414750a38cf21baa84bc40f1e71424e313907b8eaa1cc2836c7550c4d1aa636086a8a0a31cf4397405780aa015c0e2477d834e1d023bdc59d08791de62cf828c8eef1b5c39d47758eaa18a207fc04101fd0a261cb8288824f0e54093476d872a42ba3b5c39721491d960ee90b88ebf00ac83d47578552432a3a7c02d21451ce61cb90b485430ae4150472d8716425a165c3a105951c562b890928a03149c836424d83b209321fcc3a507f10f2e2768500878b0e8c1e2438f87460f2a184c38f061107be0eb81ee83db075c0f641eb83ae07aa1fac3a507e90c2e1c7830a860b0e3c1824343871a) (ReplayFast.packedGroup 6 0x360407b8b7316ee009400a8013001e0ea41d386ab05ce0be46dc8dd92366415c8ae914717ba36d47018509010611f4390800d236a14842e8905f0ac10fde287847c83d300fc0428d9b03aa01146c080f7004a004c008800f074e0b9c17c82f31b7237646e491b307ee102c6fc915d1b6a15c467e8e030a4e451c35586bb049e0cfc16a82cf0b7e0c340f48da887ef004401f8d9b008a36041738db905f237648d98085004a004c00791bb17ba141c8dc868d0de20fdc25891b6a373009401f80451b02366c00882e71b720be46ec91b3010a46e28ddc0850d561acc35d8693016e059c8ae8db50ae2093c19f838097bb0b9c6dc8b7316ee451c0f18e030412159c2d985b722322f741058da8a37302dc0b791b7892e38028dac5430a8236a40298deca36709941378db50af2457a348c69b0d2107a62b886bb0cde14440f48714a35f0c3414851a187aa35da1c7c47b00120e3a360c571010609bc1fb87070d821a5435a824d01660a7c0f1515f869209828aec57904f6162a8acc5790b11451e29381e305ce0bcc10482111b7237246d4830d17ba1454102512f8aee1002843c5810805340e88b81e29993050c09981c498ef002403a4c738a6a0f8c02883c898af0c341024c018a6e45625f3c53507c615725eec2f305a60c346e44bd1861a0b4a5c4c20b03c52de61c9837e964f007406142bd98c60a1402440e3964e07ac07182bd17120b9c5bc4bcd81fa171423e4b2783d6038c5938c7305ce2f32593c1eb01c62c9a5e1c0e3177f0b8463b4bad8aee162a5bfc2a703d92c9e17c82e117850b66371876283d7038c60082d903d62ecc1718c0a83d7038c0f5813d18090b665bf82bd87260af20f5cc0103d62dfc5d9839305b2302c0c4838095bf15048d341eb85ba3002071c0e303d62dfa1c4c42d08d507ae1c98395228e0b442e681eb057b09fc1bf41eb986e2ecc17e8c0a83b741a40f640e38586038c296852b1a05038e0ed8c6d17a2038c5d68bd118da076c07182ff16f1038e07182ff07260e5417c82cf190a004c00e8cc904fe030a083c0190185038e1c9839517de0b440838be718ae32145fa85c10586145c56f8bbf0a2a2f2459380390092075c1c4820b050a099c0f186ab0d5e1aec83487190d861c545ee90870ac2159425785ad047211f423b82bd057e2cec00480fb039a038c8ae81ea98af315c1768bcc98af041c1c9839518ae09fc062818f094d2eb66428bac9a7f0f9c69c4c8587260e5462b4c6d87260e548a342bd850a0af256fc393072e32120edc393072a451c5e88c6d00720e84024821103b62cec02783e915bd076e1c9839503b6315c5fa41db828a076a690c013003a0302636cbd10072012429b810707260e541cb82ff059e0b44078801d0b7e145c2e68263175a31b469f8501074201240eb86ab0e32144423e8571095e46b46904bd185860e4c1ca91471a060bfc5e850ab89620fda229c3eb0a6a01442ad807308a60f22648c5351921342e5c9826f18c532461ef8c718b5e156a599cb33005a009c5c94b3396a200cc5994bb985320abc51242d78a6a156a0edc2f505fe2f22024cbb905ae076c63880491922342c2508c369a170b6c68584a1191901261ca8397215608d411b80492349426e83a908f076d0126638804905ea303a60ac083010a318c5eb8cd480930e541cb8543040e0064024800f2156082411a8237236614a484d8c151a7244bc17a80e716fd44be2ed8393072a03040c49164982b0f7417a8c14a1370bd45a04d39805a0edc847807299fb16e42394cf1850215e41314ce18b724422638c395072e42ac1048235046e46cc6028c951696326c296803907ba31c4663d1b703c532b62dc856098e309941338c7118bd32461ca8397215608d411b91a48d5315c4354909a98f7144c2c54c7187260e541cb825d235e096a0edc2d703b631c42938525181d31c6675852d1861076e16b81db177131761cb8c4192960a8c4a74b6f8a2616125abc5170b092d262d6855a892b15dc844426d8b0a145c2f041dba3660e4c68581db199e303c63b8d390746075417082e705b633c465d8b4917a2325463d838106fe2d4424a818904ca09ec015805119c22e4c8da8c6283b746cc1368c151a16300461883db16ae301463d8b4100a200b40ed83a1072604f45d980f505c6302c1c0837f02ce099413d827f17fa2dfc04180e70cde1a340574b5787260b7416c8bb318160e041bf8167031a0624132827b18562dfc5fe841900660ed48978c4084db0e4c1ca8397007231c413682e105ce0b6c5a48c5d19220dfc132827b04fe078c35986930dda32b45ab805921aa081a5abd1b316de2d5c1ed83b6995b0e4c1bf82650702059c663818d027a32b462f8b8d08323102663cb79177e039c04180ae9923324409e8bcc98f708cc8ce4c5d97ea04f465b4b498726088c66391a117dd09b668591b319fa322c1368209045246745a4426d84da00e463d81e284db0e4c1328bf918ba09b41bf8c7298f70f6c8db4c718072342c8d982e905ea31c463d8c8b07b63514104915f236f1acc37683b6a2bf078c280826517f231726a2c395067934e660782e918ed342e1c98395072e0b4416785150036081a67ec393072a33f2681c393072a33c462b8c7699fb31ec62b8d0a990b02341314c1b8a2614bc844842107912f8604180b295bf))) (q (ReplayFast.packedGroup 6 0x34041eb83b3189d038620c80331b0e1bf41dc40d1891e124a058ca09016e04542c0848f0a16034468b8d43010a15ac2b68493091e039c20c80e1006614941dc86ef0d2a03941f486e90cea2cc427580b102d230a4114867d1a7217c42fa804d0ef903861f485250096038469c8229185103462878a09016e045420c80330b02149427583b90dce1bbc38c86950a622cbc692813b16be0fa4068847d0016002407c80fb19de164c0ce80e502d6038469c8229183d05ae352842681cb1064019816b01ca02c20cec0e9116103461f48419006614941dc86e70ce213dc0688c7319ee0f5c624821d076503461f48b2f083213ac57185930966182c20c80330a4a0ee437587490dde1a5437387190ce2143c26985df0be217d439e87410e5e1bec068842b034e12a41c740d1833a034430d8502834f1bec0d384f9084d0e3e287850b071d186e20c803309aa11440584531941202dc08a84190066160429283b90dce1c6428784b108fa00242988c3b0c3604ec5bb461b8dde1a2c019861a8a63143c05b8a09022a106401985810a4a0ee43738719096211f400485310276187417a861e8cfb14941f482290ab9187e2c084f5027a2d3c1f48af08c3b14941dc86ef0d1617dc09e8b4f0c370fa411480748a6304ec05b8a09022a10642c084b109ea2d141f48ae0822b160466c8cf5022a17dc09e8c98823b13dc29b8535188a0f5c669411599ea123c67285c10b02148c59584eb022a2c6463c81011826075408e850b0ad215c463285310ea619d4111855c8a63194c0e185df0c3e0bd465e8c99069209ec16791af04b9047625885c10a460e946c387030cfa1d2433c86a70bbe11dc23e85310a6614d430d861d023a440a58cc2e91825045667a848f19ca12c427a84f716322c741df8115027a334c64c8d6d05be31e269ec4f718b60f5c6874a09816e346c2c08d4d1a7a127c674840f0a460ee43748675141217dc09e8cae9a9313dc835855a941316046748a09198a148c2ae813b045e2db2504c3e9141134f6019849f19d1331627b85370a6a2f7662983d71a0d282609d8b6c920711bc69746c1a2ba3312249c13b16d102de04d8581036206e42508bed17be064c20880851a921b042498bd50a4a00cc5ee86e70dde1a5435a80b702e62f3c69e827b178214045db46c197da026c0d881b90326104427a8be90962240c5db85270d822f3c0b9893c8d8300c413d86c11781240e27a8a07120628226a4c4a104e62eda69ec7190de20e142468be90962361c5e68571178e0d245e04d1f82020b52677c4f509ee2bf21e4c0530a760f2265ac4f708d519de33c8676986b43042ff467f8e4619fa5f9c05b212916fe27b856e8b0316042df849d19dd16fe2c085d51a3e128424c8bf31a9200dc20685bf077214b461a45bf8b02123469e85d51a3e12646a484b109422fcc07b86e70e3211f42df85e08b03354c65a858117e532d66a98c3505ea04f465a4d6d837e193c27b83d7079e0c8428a82d28b030bfc61a440589ea13dc04c8581080918b631683ca9ad71d742ff4d6989ea1afa63fc03921fe0ee25eec41907712dfe0cd850296e7009c0738273167731fc03c46cd8d9a0f4259cc28503d91afe1d790908d53156c5bf80728bab13d427b85958aee0ff22b7c05b07a1156632e8628878709fc062427783ba08f20f7c06521cd079e86085fa808b0cec1904025a25a156a00ac03f008a009400880150b82079c0f78d6901ee125c6cb816f0786364420184af04ee11f21e1c03f008a35a424b8d9702de03dc2e0802517ba09de390869d022107be00a82ff03dd093e02981ec83df005401f804503d2005401f804503de0bd46b841ef8022011401f81e7049e07bc00a852b0b820094009800f04ee078c355871908fa12bc2018d7909620f0a13bc2090ab2315c13b45598a2a0b4c1868277841635aa0f7c01503ce00fc02280250022003c07e80f71ade07bc355824f0a560bd46b882fb1ae6078c104915d1ada14041058d7f1ad6092e2a18c5683df03dc022803f002a079c17a82fb1ae6004407e8d6f049e03e4004800b008a00fc6b890690d762ce459e8b3f167635bc29581d50b8200940098011001e0e9c23a858b0b0a457412585ad1ada14542e885d520be35fc28082230d5a19d413b85110ab215c42b785f51af207bc20184971ad6460c186913284ef142c29b824d1ad60a0c1868206849f099413b826f1ae6457c6b6424b84ca457416a82d31ada0cfc186824b050a35aa0f7c1ed03de16542f3914283cf005401f8045004a004c2b4857703ce03f407b8d6f1ad235e412786ab0de2361c1e1c4971af9093e295851705f60bd416a82d31ae635c41a4830d1ada35ac1378b8883cf00542bb85170ad2170401f8045004a004c00783a716e635a46bc81d50a5602141e186ab03d20bec17a82d505a635cc6b8833f06920c346b68d6b04de093c0f186a90d7e079c33d43c38a2615a41d387190a2219bc23d83c323412dce00a82ff007e15dc2b485c11b222f7438e870116e6361e042841121552f7601f847d09622dce24b8d9683d307a417482eb1ad107a66b782ff1b0d005601f81e91be2366c0228d8101ee004c0088577080612bc00a86bb0e3211f45e6850f0b7e36e417c8dd922ba46cc6da824f067e0b5200ac011007e07a46f88577080612bc6cd81d5008a) (q (ReplayFast.packedGroup 6 0x234044828e8ea7056426447498e920fac1ef8de68e9340cc1f08dfc8e8706cc0d581928e8315141e9470380be0712232d05b08ca231c2278afe88cb118c22588c088af115c231846108aa232222bc46511c2115c463446588ca116458646fd83ee0c8237ac22b22e9187e55f844f1551109606784510849187615982bb13b9182e37a860b0c3e0f8c30e460b8dea182c6ee83df1bc11bd637e861f0dea187237ec60b1bb51bd630f83eb20191b567a783e11e81187630e901c8c3f0f9c30f46cd87b60f9479f46a58d4a0f6c1ec904a8d4b40e41f290308d3b14dc0f646958d2a0b9c17f8fb48d2b3bb41748eac8cff19fc17482e71dbd19fe75582ff1f5d19f633e8fbb05fe3aba33ec2e905ce3bca30fc3e907ba40ba30ec3eb07c24042305c60b1bee0f6c6f2460b87ca0f646f545f5837206dc2efd11905a9154e27684f1164114ce7748f4d05fe4122286c5a10a4112f604b84bd080509860468260896713d436a447b839e11448c044538cc645c21fbc2ff05d6300a0b5c3db21ad05a627a84df09aa2c0a05fc27d018502c63ae85fa805f15442fa849d005e304c173913918f100be017816b0aa205a422980b108f600bc1fb816b01ca0f6c292803701ee0edc377869d05e602fa23dc13b01c1114e01680e507b6149484d40b18aa22cdc5a282f3016105a6116802e817f044427a816709d205a2017c551017e04f4070803701ca0f6c29283b70dde1a741fb80f7005e04440b58499044605a65c1816f185d02fe6048223005f05ac07283db0a4a00bc01c80bf17220edc37786b50a6102fe017803902d603941ed8525023a154409e80e1076e1bbc35a82e702d214c45c580bf166d05a601780390a4a03941ed83b70dde1ad402586e90cea156c0f18051056634e2017c16b1706302407283db0a4a1544058802f076e1bbc345814502d10fde0b580e507b614942468551174a02c401783b70dde1ad42988c2882d70394246816b07ee00dc22983db0a4a0edc3748675009613dc116855b192216b42348d2888a703940b583f7006e12346558453028a2da2229c3db0a4a0edc37486750dde1a2c3738671009608bc2298d491a510fde2a885f482d715442fa80e507b605ac1fb8499185d0fde27a91ad07ee307a0b5c223006e03941ed8525076e1ba433a804b0ab616b423d913902d511ee2f0827f0a2e161a0b5c16b18060be463a416b85ce0b8c6064169a0ea2d1208ec551023a03845fd816918b60bd409e8c4282d306fc327813d18860c8416d8740823b0474629849918b60bfc5fd411d81ca05a462283db023a313c0b583f789ea12c42068ae0831312c41fb8d8682d332d408e8c4f092e314c0728c4d02d205ae2ea8c4882d313d427b84230962102457e411d89ea0ebc8488c3f091a0bac62d40bf846602fa085c6f50d65039607280f989ee05a2072c0e51a7a154417f82f50c161872072c5510bea44e417380e4817f0c3419e404d831202fa025c5510a5e14dc29a804b0c3e2fcc07c80e102160394026813d0c39042e2a8852f0a6e14d4025861f17e603e4070810b0c3a1d4c2508d3c82172fcc36640f98a6e14d4025861f0a5e311c0b582e705e60394352861c809b0b6c0b5404b8aa2042c30585350a6e013469e8703023a0fa401686fd0a66141428684eb09ea0bac1db86e70dde1bac38c869d0d161d240728d690cfa03dc23d811108fa059c0a6804b0aa6177c26d84e91989039627b8694809b14dc29a848d0cfa1264662850d021604f407c80f70e0604741f4802d0a0a0edc373871908fa12cc23d86ef0d161a7437e853309d604440b3804b0aa60392025c07900ea071c026804b0cfe12b2085c5350a6e154430e87531a7a042c2fa47418e8630fa085c06702151c0e29a85370e0618743a0875385ea05aa381c5510c1614d429b87030e83127469e470385fe05aa37ec4f7165a0f5c59446cd988e1a96119805918ad1a5663e83d7187d19f627b8c4f07ae3402085c10b2175187e27b8b5b07ae2d1a30ec4f7193e0f5c621461b8a2e162a305c13d01c105ae27b816a8beb1284070456d8d161bda070c0b10b022df45db852701c2436c5ea8039076e1ba433a86ef0d6a15b42808bc081c3038486d8bd48be3149c1118c708adb149c07c857904fa088c5a485888ad70b4c1af4115809e1d7a070c0e107b62f6a058c5d50162126c08a45318062149c139822303c5143e2348cde89f3108c1e444a9950e0a9c50a449387d20b2a215c537009e08740f643b38a4e41c21c7c52703c5069e2bc8260833b0fa41ed83e519f616fc5b2416b8a6e14d40b4cbfb07ae306208acbdf022a32d42c08be50816108c1ef84f715b904565ed811501a22f5208ac58117b603845ef840f0066149427b83d7177a03e41dc86e90cea085c2df8b3f009e34e46a480e917c9038627b83e907a2016c59f40b7839e43aa058c0b701622fb45ef80e117ee045423a84a6822b13d45f483af212203ee5e382e9176d03e627b85370a6a2ef41eb8bda81cb24d426a8af481c3104427a84f709162fa425880d117b62c0c57e83bf15c1034627b86cc8163127c50480b70b02123c08a83a10a4a00cc20c80b101a2345c69285c107721b9c070851103aa307a070c4f70a6e14d462483d719ed034620c80330b0214941d0848f09ee038406883e90e9e1bbc345822f20ea) (ReplayFast.packedGroup 6 0x43722edc4e70bb538ee16c86e4986b38ec2f28c349b47368c1108efaa1bf112c1df90df0a0514f629e8562a1bf1c4c87b471781a6112c38b50d78d2a07a41f0867e9397272c433509583920dc41ce4d79a12a2772352c6a51af12c860e784510a0516ae28a85170b551ca62798b210c1a1ca2865c5e10f4143061058e9ca177177422950ab8cb6072c624505b86ca2f0218ec1dd03c20c72624c37b09c2177427fd05b09fd1ca6394877290db14f42b045898ae61622286c5a50a1911d628184750e6518ae1bd88fc8bb712043a944758eba11d42ed91708c030c9c43645d783c20ebc2eb85208bb331240f444758bd2047c323864d0e461b2c23a44ab9e820f7479d44758956440423a82c30bb117f6300862b0bf9230637a88c0a0d7426c14b906aa137287414c889ea12b27241518864939b27344354f139e260a6451150658cba4192848c1590325423e06f81c4a117072c41d508386e62f0283bc363178141c626e837321be1cb2835ca1d055e21e2832c4dd09f5416e39987310eba1d542fd86312151097e048825e8e2f047c38b5057888a11545515033a25642e2817c75d0eaa37962ee8de48e2f0efc2f48716a02312242664f958446082c6d34f439fc23f541ed8fcc9e2f0dcc69e46a58d4a40941ef90129e2b08bc10a82211dfd05ee305817b047d3c4e4548eaf852e21fa4e5c9df0546272a4e6c9e30546273258dcb1b11953aae2ce846a9d1b3a3451d844914853a36228845d146d02c6058876e9c77198c28148ff815223fa4fcc44f08b227e2620c01d10c3006c06f4343850a0d0a14acc411c762184154829510ed2186431829d10c138ee620884910960a5c4274c4198820aac15a829f138d310662082af0532257a6f8c37b02ed156689585589bd7198c2ee8da89bcf137c0548e768cfb19f433f83e303d136a6270874f06f645da330c4610cc1316e0f8823c989308bc1108c488cfb19f4624cc5b1b523d6234ac6951ea23a441758f148adb15b403941e983d231226f2c6230c6217ea6f0c7550ab1376e73c85f71cf536d66da8e1d04ce38ea6dac27304d63c026d8c26b1c4119862aa86609b530bac17f8f169b370f6479d474d88c21d3238bc717085136463668f4e9b0f13841ba8bbc9af31a9480f46cd8d9a3ce26b7cd6f045e088c6c94d6f9e9e08846fb4d6d86de2f026b5c66b21be1b92256c3bf0bca12b26a9c6670a05316e33e8e948cff19fc62d486d86e22f022ffc29b0bfe21b26a4c3e907c63cd269fcd931e720fa47a7474d8aaa1d3269ec44b178134a601c83b89a2f01443a382d68e9b199c3a685029a0304140e247758eea1b7259dc02b1675279629d83cc939f00ac1d983e300a241da436c86d139e0a8c4f24cfb9ab639041f18e4499ef051411e4cef81da21920edc1db0d553396231866319a52c0e01c8b0299a7073c2818cc5a0ca03ba127c53b049d32f67e68dc107ba3f52655cf911f2a0f746d8434b820a0d2a64fc1c919330dd43964b03a1fe2c0a351c0310d462f82648c03100061a8e61e81e2829b0534351914e83d307a46c082e71b712df601a81e292af1da4311417789c21d3c84581768dd31d5c5be89570dd221b25dccc4f00ca16a43a042b38656221a158c22d04263bfa14dcbb905620acc14d887698fb01841024c7998ea371c10b8d9c98eb08bc10a8f6698e308ac1098d8298b73d0c74682eb1e25310e62182b10566227a5c1c08f01851d5e5c1875705620acc4274c4798b60ac414d8a1c855b311c158829b055a257a632c3e31c45316e5188297155531560b1835e989f01941014c4d9b06085c6cc431380c20c4a35bc53708561adc2ad4c4983d2366a600cd9318023ce20f3c5dd03ce140a623cc4710b60a544404c4785320aac4b44c4580c60f521a5c34b05a9310e45d82af15552ee65dc88ab052e22025c1cb830eae216a61fc65b0bba17ea37dce2701ce364a35cc6fb0ec107b635c81ec86270c4c102417b80ca0f4a063c08b02f6031a184c6cb061130061ee8f3e8df31be42814bfb81da34fa5f9c39d1ad61b7a5efce8301ce380a5e3c3bf09592f060e88ba4977b433484186e4974b19ac87086e48e8f1d1c03945ff8bfe0a9c15288628bff271c15d8860831f063c06240b9986a140a05ac5e70bfd000e05c800301690b2e01682ca9723058c2664b8b80b642b25c1c2af055626425becb7d10c60adc4244b7d85720aec4a742cb80e6423c165474ba182140a330c6610bce16c42ff875d0e951d3639a874d0b61276e2ee83351f8d27664ec837306c6276a4ecc9d906d627a25b9c08d01852da601d80c296cb10bc8444b5f92b60dcc4a74b5b80b60f4a5a7c02507691ba615a89e48d53013c37386ef0dd241a434586750d512d26153855a81ff077407f4b47a32644da59bc5a32311049e28e8126966308845b94b2f89a645ca596c45123092cae0e5917a8ecb46743b245f5820a17d20b5c52502d52ca6069911e9643054487c444d889a432a581c52d16051bf611b90c8825304a437e43b380560eca58ec21d1801011609280448e9f072c88743a187421d3a38ac1d90e291b9633586e4963309f48b1411d823a3152581c03907692bc613882671f152b8613882671f1128261ef83e51e6924d61c3815706bd124e2928492918345d410f822d1b311df629e853f0cad0c1e2f383068ebf)))) (q (q (ReplayFast.packedGroup 6 0x1d742cc859d108a42240e980bb06760c9432388af0ce628f43878159113a179c61f4a3d867616742cd86550ca62c0411f807b025e423a339ca290ce62442457c1cf0c8e2e9454388ae9417073c1518b7f17492116518863f007604fc097884492232af45618b29159d22be0e782a3174a466c1b18a1a913b29745058a5f1652298a422d10f0181037e065859d17e6037a402ceb31f420b9c78d40df900a032c2ce886d0b12211405e80bb03a609dc329864d048a200403d812521e2049c06f8d0122da0b52448c1d10a05211608680cb0b3a163c422833501a5211607f810c886f074487081d1086d2016065859d17e6032c436859d0b360c9423590db0aaa05140bd4555913e420c45f40ffa116198c07f88af189220ea21bcba523360d8c44e40ffa1622e92065c10d0cc621b404d85890caa194c3c4880504ee10dc2aa80bd0176074c07f8123147a019c03d802319a6054c0654555886e28f421b81cf100a0434331886d0136140c2aa87350d2e211419a8a25019a05260a480ee908b10dc43688050aaa073c08686630a061cd434b873b0dc6026c122806701de033451290951221155621b810d039e163c3a6881c886f21b440282770f1204342c486550ca6211405e80bb03a6048c07f807b11ae008c8828153038a037c21b845708e6235c2aa88ab066a07445d28f4306c2125c0ca455588e6235c44885551dd60bcc7a740ff817a09dc05d81230caa194c07f4845908a043458d833511552c6e086908b0b1e1d3446b4845908a422c08686630a061cec371919d021a21b4402889191ae11cc2aa8fe0900b0434192833b100a111405ac5e7039e198c51e85030e661d7405a8c3f1122294e56c82a314a5224615d82a70aaa2872402c805108b115c46b4805821a162444883250c8e211445581d1174a2014543c361141f09f48b54845867621cc19286630c8e21143b087590e6e1b246a9819b03a20c1c16182c51126055c1be835a908b0cec43983251089221644288ae91230434845833b10e60c9433185030e762244371919c91231ccc3ae8845816a155446b483986d62a1a402cba506c621d444d4801848a08f402c9036888b224415d8a0e821b21b42c48a510b361674403810d017a02ec0e9844504ee1a0c08740ff907242cc121801b01fd1a0e326812921e2037c6808022888b0c942c4810d14a216642ce80bb0802191c22281cf15b6229451f865d09ba0f2c397873b0e1e1b8c8cd8a2715822ca4566867382b2139c2654445915a23ac4658b1b03a219ac838410f848a08f403d8206821b21b4528859d01360434192810f039e450456d8913114a197427088d90293019c122410f8b3a22b442288eb0cd62c6c6f882f71b510436528859d013608242c78445039e450456d8913114a37c43a7865d06f61384086810f0e5e1cc439d88d90e1e1a7c3718b2b233605244008a27100a2b0487b80510ce61a0c83a83bf158d111645688eb088a0744335919b0dc21cdc58d83ca900f201c3d24b018caa194c88f90d3040d2b6e22e8451160128fe55d82a3147d244e49582a3122529561c882a30e7a29a42f48ac691b333141e548a594aa0a8c56d48838cc630d241cc0bb220a42ca391c2a51071034e456889f10ee228c45488a501a6112c33187228e2322f444188d111c623643358710a30b300417a917ba03e40c41ee8df894cf0a8c1938a10912345ec53342b391220acc4564891866a22425f9caeb08ca22c256ccad9054e28a24f2c5e7065e2fca447c05313c921ce4438873111d45ee1538a0a90db16cc4365175839e45d28bbc5e522eb198c23180b8a1630dcc1b88846900f201c15187dca0ab200c15187da941f0a8c5074873854a21ca51ec45d08ce23a651e82a31571221644282a511d120768ba881c949707248c248d7913e415445d487d91ae21f2470c8e114960aec8c448e1a2f6238246bc8a5054a235a517caa9054628ba526ca4d05462b4a525cad10546292a82ac2a510f129468bb905515ae0a8c5285055a0aa42c28bbd17711cd46764559095108546261538a22a1170744845518586e22fca8bdc87f054a22a28bbd055115945d615d82a7143944ce3268127063e44cc8635173945e0a8c45c4a31801e46aa40eca3105462aaa222c8e311d6138442244438886111440784551039458e1ed82d6a2bf196c56a514787b63ad28a1c40d083239d2819c4e12065340632a86530206340237cc6f907d944de332839ca267008416a512d89061332895c5cd05a52fce3328bf2a0f300ac83c511f80c240da873c545079d437e0328740824f04a409350ab900e1774405492186c60dc41b98920903f0cd453846698cca19a457c4177839605da406c923155e42ac5544445889611144064443903e20842218812a09f138c26d8b0693b70dcc4ed4b7f86e20dcc48a463f8caa191c329863f16fd40de32a86470ca618fc87350358af61002811d023209e0f6c81b4bc7a06a0f748104b7f848a08fc19d90e68e471794214471183a2437a214c3bf08521c4438787230e5e2dfc5e3510f8caa194c881c08b0112071242ac8590896215287fc05f07a543e604a81c4a1cf42dc1034df1839637c22c4d0e70b111c5e2c787171149439e2cc858a95c32b8479682691e11415e3fe90570fe52e461d783ad0ff22e443f644ff8bba198c27f50dd89be) (q (ReplayFast.packedGroup 6 0x37041f48fe0863b3b5c1f38d7e86170c2c6eb8dcb07ca3742185c30b07d60fa47f7430b9fea0f9c80043059e860f941ef8fc884ef14b458142578bce0c120bdc26f0d45047e128815706fa0d72069c74f0eee442a065c15d225902d60a2823e808b15cc32680b50b3616742d985b501a6047c19d90f1063a0b0c2eb817b060e01145178a5f0d06293486385cd0592049c0658e8d0546187a065c5dd231a2afc542860906d613344ab4045816a16cc08f833b060e05ec32680450b3a04942b9859b21e2175c1eb831d01a616d4065858f0cc619cc89c8257066a376c13b91330dae0e442ee919f0d4a407c5518aa1081e2cb2183c07d048909de19f82c908f6148212bce5301ce370409d918e82f702d42ce811f0c9a0cec878831d01a6163c4038a370e4628fc35c8adb2282431c0e784dd0cba0b2454390eb0c62182454884291539047e06980b50196162408f817b04ae0cac506425782f60cd4486865b0b3a073c339832b1bd6297448b84dd04ae0f2c52b873106d621b20bdc59d0b1e05ec5178a6314be1a0c50690c70bba179c13b8abf09e60c2c1838a848617167455f8ab7089216d412b8929038e22741bd80a90e52053473d827b1596058c84e42778d0616742c782a3039a466c5218a3b0db613cc07f9199121e095c50b417b8b3a163c2768663039e19cc0bd82770bba37ac1a1892704ae0c2a13bc1cf0b32202c40490c704ee2b220bdc2a30b3a19cc5e08a0b06e60d8c12b8a1a823f02d4069859d146e28fc35c8adb039e137432e83cb0e761b8c08f8a672335047e05a859d0e46034c2c48a3f2282163c51b8adb0d72197426e81cf07961cbc387842707e2415440390c7159a047c12b816309020e3207fc3730eea4252069c0b50b6a16742c7864d17e605ec07f833b008a43c486f913901a60cd48c68fd5117e236c1df88d281ff05ec2c480b50b3a2fcc2c782b301fe297c47288cf10fe22e42ee869711a903fe2ce8bf30cc603fc2aa8257086e21dc44387171145095e0e985b30c8e0df40ab916b04ae28f4400417b816a16742c78711115902d62c780b502f6210c52885dd11c2073c331881d22fa1d343998731088a1d743aa8de50c460cd430484a888eb103c7ed417b816a05ec44240b58f1215cc32680b50676011487882c9063a07e429042778cc611d205ac15314a209dc470832b016909de0a982b311c21e2452880cb0b12163c46b86610f3e22ac2d5827708ae18022f9ca3f11951336323858f0da21c3c8408427099a2b2a1c8c59d0c8e163c27681cf0cc61b3c36b85dd17be1b4c2f985030e5e1c3c8cc8a1514fe0e4488e88af099b0fbc26646d78cc6073c2ce86470b1e28a45618503165a1cbc1f7870f122213360b084cc8d9f0a8c19a86cf0bba1b4e6e480e71cb11b3e19a907714350c2e540830714c1047e1858a11158e047c534447b8c8e163c27686630d9e1fdc3fa8b9110161f2c2f2860708f60e4482846cf85461f8431f87d08c7320ec8cd45e98bce0cac0f3c66303cd114e26e83ca871b289c51b86b90cba13b42ce8adb0c8e163c48986390e9e0fbc39784cd229a2952183c36b060d0d0e331874b08a50c2e51b86b9150e154c508865d1512289c5638a69071a182416285e90e7e1dcc36586d306860c2a183c609060d18e651b8adb146e244c35c87232282452c3a74307871a179c19582c50c721b3c36b81a1860e06841a245ab8c8e194c32681d302ae0df48b5819106b6095c08b8113220a048c2d5916c9087294c15d8ad882f705ec4708a510196210c1b5860910ea21f43b490a9099e134c453815921c921f60bd866309da163c8cc85e510f921d62ee833503a2466c36f875d08a621f22d5c05d01b601142d582d2908729442ee88e10cc6422c13b84e106f6156213bc277108521160e7884482f705ec44d487386d629f2436c7552171211605490dc8eeb138c3ba42d985b217f234bc3bf0d2e45c241dc2d9187d20e672980e71b811ca605484491cb91c8e4688a4505462b0235cc8a511d51a5e35c90f68d072b541518a4e8b3329ac1518a12888b0dcc41c42778e4620ea0bdc8751125054e2228872819709dc0e98589017602f434b859d0b36032c43686470b1e28dc5178a630d0616d413f827d22d6200451e815302b2008c394807b02f509de43688450c9a0cec094859904ee1a5c2ce80cb145e1a0c0a082448d07049419d910f0d052116436884494330da41b5892c94230a8c0e688a5142228648ca8a48908b21144004a8786e60dac5444a638f361fec15187d4945f1e743eb82a30ff905ee86d817b145d1ca652f88a9119e2394463888d11ba22641c5872894bf19948af4a4d819e03345214a0d94ca0a8c5064a37949a238a510c03b0181227655b84e315a91ca62f384d70e511f3e15d82a708be287a34bc0cb11c118fe2ee865b039a0cd48cd82d922e1166603e863e82930be4776410d8eb230fa06fc4e3118d032e065859d021a198c436809b0b12037c0e786730b32052405e80bb03a643f413b82451002019c34180ef019e03343e7414990da032c2ce80df0ce616640e7810d0cc6026c28187350e761a5c371889d029124361958a6a915f1cf48cc8607150522762ce80cf019a28844868335212919ce22e8451146e0a8c558459981be032c086886d0b12073c33185030e761b8c397870f0e66) (ReplayFast.packedGroup 6 0x59c1268bf918c60af413489c706c62712126cc0f02ce0e4c1cb824d18c615e4131801d177e0e4c1ca82ce849b303c1b082470502026c5e14167809232ec2028c63057a059c5a8804f042a11bc132827f17262ccc2828c0e82cf32ec20282bd18c601241ca839702ce0934607820b04ce252c4e389c30472325419789d0849b101402486550382099413f8b93181e0f2460a8031049a014c6678b8b0a8232b438f41679976101415e8c63009233ac237826504fe2e4c6078c15006214c412686ab0d66014c35d8693199e1c5466a8b93182a0e4c1c08167015e03ac1c48cda88df2de465d440584f62fe21e4cbd70136303c6858031182a0124126805315be333a126cc6300920af4105824c864704941ca865706460d542fa41d983b2020c33740f581ea30ba0cec4f7079d03d607a819d21b633a20cec0f50d8214b40ce8b6d137a11bc2528405079216e469744a588de16b40ce8b6d137a14b436085811322012c49d83b288df03d427b846f0792240a237c19d16da26f429686c1080b088458143c989ea13dc20383c8833b14b401c80f50d8213d427b819d0b02264402581e30d661ab43768675080a0ed42ad85ad08de423469784071a3511be27b846e880b0f6c2df8d06833b13dc23584f701ea13d40ce83c9a11a346a0cec19d1a5e13dc5c58d070a5a00e4360840708460ed458186e7041219c41e48c5300b2150c10f8caf0272315c4cd8bec81eb03d465a8ce909ee34bc0ce888681eb03d48cf8b6c81eb2ea401886c1080a353429580f51a3608840f186b30dda129467489bd076d129627a84f707760ffa07ac4051a9a14ac5d48221010a0e944b980310d8207540f1858f0d5633a433780f5093e2fb2202cba900621b040ea84f70442039c2028d070746175468d80850b1e33a425280b3081611ac69744a592e61a3433780f5094a2fb22c7c6c10b1d1016110897300621b0427b83d718a6274c68d840518d6282e142850493a7088436080d119d2163e29689bd0b1d25ce27b804f00a22f72360c97304e21b024dec4f707d20f742c083cf1a0d067627b8d2f033a0f641f385811a0e2e2c5b6499b85ce32224b9c26718d503d607b80f512e52646111858092e732246b48d3692e3197c19a872d0dbe40bc36e45598cba1562283c0f708fb170423e4505810609364b885070a0a07b60f6824c92e3078c0d086ab0a161aec12641db8a4e08a41d9911717cd06860ed81e2821b0cac16285e70c12043436486d1034125a630f80dd07ad169e1cb85a70cad253686385bc879f15041e7416182c225324abc1630c2e0d6a4a6c15d004524a6836839c8c27058c87a460f8c1e184c2904927893e2dec17f8b80922713c42768b0515da116446a49118aee243e04b840288cb1194443490d8aea15dc262408789e613bc043857107f123fe00580ae91d710d487f45018d6a1402470c13b17e1236e27784f10b8211da452c03b1149235e09d8bd891a70224047871e878b13cc27883c491a3428c45748cf8a82419c00783d489cb05bc27248af89de13c407b8478914f01441e3418b8082062c452c08f018122762968b889137009c039489383a235aa443cbf315d62b8c2288adc90fb160c29048778af2162a43ac099210d21b60098b2690b74164103481d903a0bfc1748ea890973e3c7c983e31b5920ee05588fe895720ec6a484aa907736646c683db1b1d15fe1a8857e903b3a2c1758f10900f144c2b24801a2320b42350c14b22161a848c545cf8ba6173c32b47f784fe063a3f0d12f0e0a035414747cba15a150487f80650e8917262a182048b8f17242e386568f3f08d48644789888216f2333c667039e119c28147779c0a0bac70d4079994a2e3420a8c9480ef064c04d80e2800301e4000807682ab05544b4885b054626423bac5490cad1dce19581528e93465c3a442a5903a235a0aac15505760a94425415592be0a9c427411783de0a442d490e68227045c0898397219e07140aa91048e9f464c01190cf00b20a423a6c99310ba0aec4de474b8416087c7b346d38da6268a3a4caaf06c62a4a39fc125028d1ca67f8900507d2374a34bc6971dd51c8e28a85608c3b310c432861d13e51c5e28a90fe8e23144c2c346d780fe015402d843c8da7266c4d088510c7e261202fc3d500be1c7a367c05b00fd15f62be83fc8d730494191402f805e1602351c2350acd1a5e76983db1db51a0e478899506da25e2182cf43060a3f441ec8fd88ce7198c52f46618b2e43da2edc60f0bb5187e2a68c4e8af715ec5b244cd899a198430f8aba8cc30cb419c8a748c3f0cc452e45998b32187c198833914b5151e2a38bb88c3f29c41968aac8c0316cc29e45d78832104c7294353933e267422d899682cb02541a9810502c916ae2068e708b37389c2038e2488f71d24821902b07c637ca214c47b065a0ce453c43bf88520efc114820f1ee508062a382008b3326144d0832f12e1163e2078b028437359410d8d588aab253c4ac832f129913364d58987065e25ca254cd5d07d2393223dcad306622992222c98f12ea0cbc4dc443783a2072c47843f5810e0fd2214cda51b2e08446ff43bf9eaa087477e43919e2a3e54626438d86720cc44e9420d872208346cc8d8304363622106c38d044e08346d3438d871a371a1c8cc75046208641128efe871b08446ce433f9f9a))) (q (ReplayFast.packedGroup 6 0xf6c6eb44ad87c63f22230c2790afd110e6de83db1b8d0ebe1ee83e91fb10eae1f48f968753179c19785fa873f3f7472a419ba04239a42089018819f448483d90cc8173377c6f483db1bfd00862ab833122e9005e00b8833073e0cd433288290bca0ea41d5882f103607440108bc111220d0c05c83710e660bf417285570f621b2c88087bf02321fa419d91471d6d008628c84611061005e00b8021019e0ebc2f28811033612b439d86e3073e0eb61b983350dc9066e2318796819f008432e844303361d8439b84ad0882033c590866708c60eb440a40cf819e43341cf44ad8cba22441cf4443802e0ebe29487a480430084413419b8a7230fa010c82d0f3a18fc1cf4017896e008400b839f0bba196c1b9819b14d21f443eb8e3b22e1066e1d784fb104e204c4108c3f0ec21d8c39286e3095a066c8cd43af86e6110c5e040178fba20b440c8a69002e3c5c41140218a3a008419285390fba005c19983270f7a0ebc3f34539866a0e7a294c2a3073d0eb61d6880e8a33110422583ad1049141619c8d8689f7179441344b78a32162a25ac20b1b4112962078ffc88ff184c27444498372195a213c15706ad109627884ef08fd0036006870707f1106e2968c7e87e300c428243c18a5a078a1d7c1f1226a431412882d4819f133c27084d3019d0e7e40583af0ffe0e7c2209057075b0eac1d68a62873f1fcc3c887fd09ba19741cf81cf07961cc43aa90ab0c410ebe2d684a4873f0eb41d7860914d50b864e182e082eb0c54102414f8cc613ea067c78114c21e6200fce8101ce380200bc7fd0f2229a43fa87f308920eb41d781cf002e133c00f87f90c261fb4405865d07961cc434f80cf09ce1eb2067c0a902e9007e00b84cf0f22073c53487f50fe61124067877f073e0fc400f841d0836027c052880b0cba4604303872f0e6212dc38787270eaa053c2128427096a188429c85930b8214a435386ed0cf60f041db401f8e121bfc38787350c5a109a00bca690fea11ac3c887f30892007c00b83ad22fe1fe453087ad0182379a534c5a914d129ae3f686070c261fe2534c3ab075a037421f4a679fca0fa46e24a638b3a10e2530c1592279294e1f1900e830303740c046198c32269a527d0632275292652988589437253c19a8958942b074c8b649a990ca0ad44ee496992d20a3a4c6cabd056a23324b1c1d32121257e46382b5156d00f601e81ef227615ba476ca4913510d4e22b835290af215c17d82e090af215c74b82e51d09215e17182fd1e3100f601e861f10ae0ac237cc42d225d18a650d8a1f053e228201ec03d086f25ac42e82a3132500f614a8067077a00f45308a15131a258c4b084370df20e6431446f988ba198c4af4629854623b221bc4dd086e198c22e83cb0e761b8c39887550df218a24b0c9850546258237cc45d086e198c37c85f70dca257e4af88f1019a02a4669498d886e198c4288835109e214c1ba84e11b0e11542ac85f70df125964b1885292bb16f442bc5410ac900f602d807f007a00ec00881d313a633c41b08a1514c6064c0ac895d10b2215c2698a4e92bb297c4ae84d3131a0a8c4b24a63899e293c530c85914bf259c151898e949f25744278335177925760e7895d0c12293a52bc3351781293e2ee914492bb25e4151895c942b293c42f49d386fa43424c4c19102ae33c23a5cd8711e5186647a8d8713590ac60a2874b0562285225cc4b90c31130626084a68cc3257c3308988903b20744e94a5589c232641ba8de10db915ce2b985750cad294e157898e92c7261c1518962949f25b415189948f6b361c41a47838f721e0c15187b4949b440c84748ed9b0e23b2521c52d148529262d68a250576214a456c5a30a4215e4147486f915a2174154886e948b44ec81a8a4491930adc15a88c8944b22845128986948b1c1414643fb81ae0fea521c039198d239e3a688e705720adc45648e791ce0ad456b4a3fa2761c1251ec39701aa025c0e24a3786f62a2a474c8e9119100ce20a8033076928be06584e8945309ac0198a28812315e40484a2981d62f824e8c27b22c1021604280b2915709fc83948818a2e2742150c2a111562202512c2b91571286e15a829d10f522ae14f829d1155220644082b51449285e70e84151e3d28563a58ef5042e3c8a4a9c95313be0ad4433474b84461d2a509c59f0089284631e864d0b7902460d3825d01220a421fdc3fb0e3d1c4e2ce8740889b033c22687130ccd09862bc827d04c128360928c7c93a717d479e46158c2a0d7a4e8c2550ed520ee41d8864939f10b41eb43ff90ea42941ff457d897615f21e9c42d20ce003c008839b07a5271e21683d2938b108463949c385d20bec17f8ea685c30b8417382f91f550b8676782e11d6126f60f8829082eb052c1b68174829b136c0a6499b8452273a4c8c85f0576265248ec921143224724b9c5b90b09252e142842a805f00bc2e3493b8a2a15920aec15d0906131a25bc4d107e20f2c89484b6908b1174422410d86d6043212dc25b012243e2481c903212e3d12481c40b082a3cda443c57708051b0620a840f1a21146e28d858a88eb11d47268e53080e394223ac4751f9a102c7e54475882a11d22fac81d1f5a0b9c76c458f8a361612252c5190b0911be28985608793448c0c842bd885a2e2a037c02b00dd09364ea89df065e27fa0b3c393072e) (q (ReplayFast.packedGroup 6 0x30a46b48c028373149401b83b8836307442f2863882d305a40df83fd099e06c40dc84f522aa1e4a0dfc1bf02d31e540b484cf0372455a0dfc3fd156e070c54b8363037e13d458384f7198612c42ca8cbe83870ff40e1834794762adc15188c6838705a4324811f0f2906fe1fe8ab707fa35a43278a97160a0e2c0df8363161e179433281c30db61bfc1ce41c389ea2c1c0a8860d09ee2bfc0e184eb0da21cf41a385910b2e091c58690af1475193e0b4864903720d6c1be8794837f0ff40df864f064a0c7c1938a7282d305a4287c61b0bc105a627a84f70b2a133c0dc879502d21afc08c850f21c905a627a83fd02d22c1c3cd80fb091e1e8c2588d2505d232023d1cd4305d2321a3cdcc1f096230a46b4848f01f51e263cd8bb68dff07344634469919a134c462416982d211a426781b1037204640ca836109ee1bfc2328bc08dff0ff427a8ab509a62af2329c4f708ca11ac6124641935a134c4d244d5803201fa234c4f7023232d42328be505e630920b4c16907fa25042348335124911a60b483fd120224941b783fd08d234f449741698b1a0ff427a84d502d22ad458485e509ea27ec3298641066a1bfc6b685510f111e6e09e8c088f2b0ff427a879316222c1c26d893e8f2717544a184d31279175626a84e116150fde6a182ff185103ee1fb80fb17ed0fde1fb8c8f05ce30ea287d0db094d11a61fe84f509ee2bf457f84d512710ff62ea83fd09ee1e4c204840d0a1e17543c983fd09ee11a420884090f350ff61fe86530c8232d42de40e5809e014407243fd8f4613dc27a879507fa1f0c86d8cd9082616e468947c3973a16e420b8d128f471034208840909ee1e8c2358cde8f4713dc86d846b17411e5665a8795081210442068cdf0f37436c5d047958aee1e4e65a8d13082e2e7420990db19b1041e00781068f1f148c2938c3a898312ec260478b8f86157c3df470386ca2ef207fc5dd01fd19ee26e88928a3f0a8c15a8966836f035c06d811a829b19ec0db87030f1605340f081dd0a3e0a1477a8f6905d23d6a3c5c703084e0d843c588030f46205c415846317811e2e21383610f161e3c3c9879b14ae11543ca478b8fbe1e2c38181b703c21f8c09e814503d11f8e213836103ba019c11f85510fca1f8c3f847e58aa2179c8ba87fb0aa2109c1b087e3839a27923efc1e103ba0cec862478b8f16053415187e28e0707840ee8325218a1f7c38183350fc51f7e180832b0e051f7617f8ea48e071f9419388028a3f07840ef8f771e020ba47c041b78a3e178203bc1b7035e01da031c0630e051f6e3e081928faf074c85e81908fab3ccc1758f0e8fa7036c01147d1855e2142372c4e70dc91f3602d857e817f023405f47758a8608dc2b145458a8a1dd23e4c379215118e619a8638802f005c45647c7802e44fa3e2c0171101183e00b860e82c3005c0b043c9802e0f223e1c01712991d3e00b874e8f83005c8914113802e044a3dfc01710f9143600b850c8f7b005c5a347b9802e2cda3d8c0172209046e00b811a8b47005c2d147af802e45a23d6c017218d1dae00b876a8247005c0914023802e008a290c0170a411eae3d582671c851eae784826b1c4d1dde3bb8e2e8dab1b546cc46478c8e16f2224c1b70891033e32f80ce8e13072c38440218bce00823d4c36110ad1e9e20a8a28805f012401747a58072227237ac0670de9049e28f81268ccf056c33343c180720f022d0c59f13791186046846087f716841fd479d92262f8a3ccc91319b91e5e4898b628f23244c698478d922634b23c3c91318951e164898ca68f07244c611478192262e7a3bfc9131a4d1dc64898d328ec7244c67c4735802e0a0c0a690ce81ff197c07f4727839e2362384c65d20651bfe19a8a4a824f17ac09346cd94121b3228dc3631431109e21382650a35109e2138709029a0a8c3c244278e1219ec213851f03c2432a213c6ff06e61cd40a68727084e0b14151833b0f15109e213814d05461e3239ac32506e61cd439381df029a07743b182e91e060a1477b4763993e1b743aa865f01fe1d8c311473586e6053428f81dd03be178439a87ae8ec707840ef86030c120d643f747098e1220240a6851f03ba077c40185e10e6b17747b582851f191c9e0a681e103ba077c7bc82851eb91c964898cc08e13202438487c31012109c1bd87aa8e130dac3f546a782b2139c872467b829a1a9c33d87b88dff053415187a68dcb05640e991548d4f0534141829d0f0519ee14f878e8b1f1974281414d829a07740ef87790b1d05360a687c10f920abc3c3466b9c3e09ac781451984ce09cc71e414d8f92077c33587a9039219ec3ef865f06ea0a040a6809b0fa61f3428c87710f8d05360ef82810136053233dc66b0fbe1ea41c0867b0a321f4a335c7d50cd61f3426e87de8cd7109c3e387c90f0e07343ea866b0f9a11741e587310eaa44843ef467b8f92072433d86dd0eaa0dd426d860721521f6a33dc7c906e607840ee872d064a0c9c86287c4884f07840ef837d084d14660b185188ccf0b1c1af462d8b5240d2310c08f21dd17ee2da85bb0b8d164e0d681b50326065405e837e8aff00fc03f453986e6250a294ce5d1ffe05bc764451d839607240e388a88a3307840ef861706bd0a860e584df08ba02a446c41558542055227dca25119223b225bc4b71b960f8c7fa44b787ba) (ReplayFast.packedGroup 6 0x173e096813701c912de25b85cf1fd51f7e1f18ff8895312a472b47d99f7a3f042038fc28fab15cc2c54317862e39722a5c097225d0c5e07580e71ba105d62a581748533079402481c5062e15cc2904297852e0abc14c8a1e8f4713a4307901084e3006c3a7425d84e209743c987a28fa306d40d681948f474294235427184e21e5412e859f0ebe09940618c7b001e0f548b3846510ee2b823c4cd3f0f1236341f58f3a8f130f941f38d988efb06140be80e484eb1a74748427184e21e4c13a435d86ba0aa4155889e8b9f3fec1f48dcc8a333f1c17f8eb284e3099443b827087770fa46af435d8fa22612156c5cf200509c6133827104ba429428c84951f0e436c7c182ad0ef20f5c7c2835d15e216e457083d9084622cc1578aa286bb16b486d8f83007212547c382230a6a0f6c335840708d63e22156c27104ce146486d8f8304ba4294132846d15c20ab4578861d07ce0f646d58b8b1f090ab61f2861c8537010c0614269884e0d7212ec29b04d21df412e90db16321f8c1dd87a30fbe361214dc77d04ba436c58c87e307761e8c3ea425d85360eec3be826504ea09743c4829485370eec14d82ad0472311c3be87e704d21f6458c90db1b0a1f8c1ee87e51e0d1f9e1dd829b055a08e4623877d1b161f6458c90db0fc60f7479487e58a8215823ecc77d04ca456413a466b8a4a2d3a13ac66b04d209d470c43bba0d61df414d82650776026c58c90db03d61f8c3ec87e504d23c2c1f48d848fcb3cc41f48d8a8fb32da409f812f07f90eee3be82650fb21e8c1dd826904ea38646ab916107d200448338e2087771df41328e1f1b1609ac1f48f031e4e0eec8b047e39e4e09a478247d99e6209d471647a3828a0a6a14bc8a1052e21ea012c525004a00ca3bec77d04ce09c414d8265052a17fc11c82350f1214646d590db0fbe3e0a3c4c5b322c215e404880950f111df63be826704e22c6486d8f8b1f0641ac1f487a31b551df6138827304ca14648b0801120ce396c72f829b20d60fa43be47c3867646c23bec1451abd0d6e18691b085371e4c14d425d8a86109c8b085790032025412e85210fb218441ad46ff85ee3cca14dc7c305363c0c1358e1f21b63c9c3be86ff048a1f563ef8d8a8dff1f0c14d8f0304d6387c01d8c0b0dfd1f0e14d82670a32436c7c187c30faa36ac3efc2650bfe41ac2dc83e715c11f563e1829b04ce146486d8f8304ca17fc83585b30b722b843ea83d91f091f0e14d877d048a1e8e13385190076318437fc2650f450d763d7835c873305a4103429b853609d413482710f26386437f839904ca16243e185b91e12436c782909b07b23c1c3ea83e71b091f5601d8b8b11a6030a3e1c77d04ca09a4138879317fa09d470c824500761e8e0a081310f370ff4061479584ca16323c9c26510ed1e3e0a0813101c91e26213855f0b6e06fc290477d84ca0a5237fc6ff04e209a413a8f01163238723b2c7c101c91bfe78d826704e63df458c8e4a8d7f222445e832f113d1aa630784c48d3b0bcc17b8f508cdf0c8429f85608caf21fc14e88a88ca722d41518aa4810b00c4042464f9e3e082c7b146498426087c77d45fb90f2227c14e88508bbf3b8417f8f468b9f0bfc76445bf838a0b4a29ec76d0a7e1592227cf4d02de389a0adc15f02b6008a0bcc59d0a7904d642a844f08c626ba02bc041025604d41fe85bf018205e402b45c7835a43ea2e1c395024a03921acc93506b10b8617087d51d11170611082231c0516fe0a683fd00821ec406045a78a5a34a2030c06100ba0392031c54712d2187a025c04b00c5151602585448b2f012c2fd4591809620022c3c04b147916060258a4c8ae7012c2b945118096285227bc04b1991096e025825a89eb012c2d3432380960c8a275c04b0bbd044e025811287fb012c88143f78096173a16bc04b0b8d0a26025885a8493012c85a41d780961df20e2c04b223106fe025911a80af012c02b419d80960a220b4c04b216d0476025876481f7012c82f40f9809641fa07ac04b0cad039602581c481c3251c3c940d180b208dc874409d8d5a19d416b4075842e1702025c4eb027a194c02584eb013a14ac0a280d10b2e0fdc2c8805107ba0edc377868b044201d204ec16901ea125c04e40d182d2125c07a409d89ea2fdc01a80fb01ee075402583bd074e0ff4275816901ea164429681450b2e161c02883b70dce19bc1108a431a72099404e818f1761012e27a84f701ca170c1eb819d0b7e04742c080e10b2e083c025878f006a03442e0859081cb13d407d83a707fa05a407a8c3b037e306407c8bb7033a16fc07b8581168a1e3c10e80e50052075c37383a1092e304a0ebc1d70cde020402581d720d21444337869d04920a0c4e88bfe8b8713d45ed82ff1a1d165e27a8b7705fe2cfa2c8c4f519ea0bfc5ea43fd89ea164461d8ccd05f20ff45fb45918b2e1642125c0590495164660682ff0b21165e17d82fd0b2d092e11a824a8b830fa435483a089d713ac0b480f509ea32e460482ff09362f2a2cbc4eb0f1116465e784eb027a324a2c3cb7719ea0f7468744f582d2126407a44eb87fa05a407a849909d630ec17b8bb689d70bcc17a8bf687fb05a424d80f483131bc438c818887ef0fdc01b802d167d0fde5ea802916a90ee610a8bfa838715e413d858681f713d407d86bf07ee2fa20dfc5c10b86))))) (q (q (q (ReplayFast.packedGroup 6 0x3c72388c71110490cae3fe8ad4864f0cac193881e905f0d4441784171c99215e08280e490ab012410a8b4a90972aec2ee8abc8427084c024456b934e2f044c3415f803a057c2b5433192560cc448b4833865220a45e08831932625bc4bc810d132920be1a88fce905b133419f482b95ce2a34574810d14d920a64ba89bb137204344bf482786e6209632f89288eaf1d5c57b44bf897e13a228dc51b146d208e4908bbc8c33137430c4095812a098a341c9210d050a7626e882309be245414e88fa9047137426f892c8c331974849906484d71864850826a8e9f37d480d83e9208d0b662ee82d9075918ae3a7862b13d11c261b6870890430dcc4b8481b902e362410a8ef48b97172c084481989561fec17c84b6902f082c110821f1b391fa619b833313cd193e2eb878e8c931924327420380c2080a3d7c7af1b4a082c6cb47e786ea2f02191c5c30ff20c8a3f1c3df1bd91e4e00888868e9f0dcc1b889088d7f0f8479a438d871a279c19689d682d301240b4469d93ba2f044f8457f8a8a15fa30cd01b2142399a30bc3e31b25112e26e844a8c2313048d643778c2e0dda2f7ce1f1e5a105c79745d782c2243a1aec90306ba38822cdc4071ce9132e20b84090826398a230d14f0fd1112e27188f68787106420a8d2a86ef4044265435d9206166a1a8c5d71fbe105472a433f8c32261a18fc39301c90ace47c88ef065e23c2157c33f05570aac1f583e71fa10aae6dd83e51b8d0aa61f58d8e85370f7c1f08d98852f14fc2f7427586de0ddc1bc892c84cf15d42c5413598f6081a07cc2750d3a0bd4776404d87fa0132021c04304ca04d407c425d8abe16cc2dc814d0a4211942bb871e84b31fe418f41838ff243c209ac25d04b2060c02185b904ce0d748ae90a5026a1eaa133c2590306010c2dc82670ef21eac11a823703e236d430882b284cf099c09e826504ba0d3c1338259072e04ec2e782870475099e12c804304ba099414b826721921de214bc25900861e4c8578779035a06ec11a910684cf0d441cb81d78b6e075c2b24259808641ac0c185b904ba0a5c8ae87ab08aa0aba0c1c0430b6e09740c182590a7e150c1334259808609642b24267855213d212cc26504ba010c2d981830ebe013414d87f70b6e05342af8267036a06b40dd82ab028e08dc01d87ed0ef209643a742ab8abe0e5c2d985b7046a0cec3f68813018d099e1cb83f7002d060e04d8265052a436c0c1804903ca038c12dc13b0fcd060e132825d0306096c026812d07f9096e132825d0d7e010c2dc85b704ba1fdc1328b19052a060c15790db0abe41ac2d9814d04b61f8c133425b988a051c19d83f704b5060e0c183c2855311843bc4135855604d4231844b0552228a242c03b00fd09ce85e873f04e5096612c83490a42121408448158cc6430c8be48138bde0fde16b83f68fcf04f411d47e388aa0a5a3d7c221042a3bf2388c97f0c1226ea1d5c7af06bd0a8633f881d07ba07a2139c5430511099e60082671955096e2f780c706fd03e63888560818f0e4c07a80f90541010e1328043018e0a520f5c7e704b5031e13283ab03d600ec12e80c7008609ca35fc03b0786030c0c187e284e72da463d8089028205142e1810e83d7010c83583ab04ca0974021919f03d609cc35f83ab04ca204663d91a684e70d3c2bc825f0f1d07ae1328bf903d509ae2038e7283d709cc133826b03d509ce5fe8273170d1afe1d5919f0d7d1fa656790b915051e5630b8c548d7f1fa435f83db0f2a099c1398e408d9b1b346c88d9b1e811ffe16b85e08757010c13283ab05291afe3ff826704e638fa1d5c04320d6091411f83ab029a0974132837f18f61afc8ae87af06b60d623f4c7e904ce09cc72243ab847e010c83590db03de0eaa157cf13055e3aba3fec5dd15a51fce55787ef8bba2ab23abca8f0ffa29ba35fc25d22ba1afa323c63b0c8d15fe02583d48757010c255826716320eaa021c0430fde1d5c3c9859f04e201fc01d857f007a42941ae846b0fe51fbe02187ef0eaf010c3ab47ef86ba1e4c3bc90a507ae1fbc86d86bf8d7e09cc13587e90f2a0f8c6c2480f8ff203d2405c645069a0c7a155ca4905520aac454420580ba0812138c01904e120267928f0d05d63a1a401c4e90912184a3a5c98513461d2c4ce4801930a2f044ce41c78396071c42c47ff9b623c123cace2304d63c1a35fccfb04ce1fa46328d568c2303ac0768d5704ce356a021c7950f2642bc06a90a504ca010c03e80c308d611943d540438f26429423587950f261de40f890af01aa429413284650f561afc06180430fdd0a86308852084e3003c13841a383460a8235fc25d06c21afc1578aa9155e2ab452d81cf0bd11afe44f86bf178222e21a8c35106fd1ff60868af487ef0fdc25347fb8ff63b5c6bf83dd1db91fee3fd83e907b635da3fdcd7507c63b423fcc5ed0bd614823fac60f02c2132a3f9c7ab0fe6099c1398e4507ca38fa3f9c6cd0fd11fc601d80be8fdf42941eb84ab04ce0eaa3f6c09105191fae2bc85208fd33c2c1358e2c805f00bc2f0434f869e02540d347e7869e0392335c22f0cd50cae52d832b15590eee72f83bb1cb51f8e09883fc8fbf00b42928d168757212c3ef83ab1b5d1f7e1ed83dd1b6502b63ef8dd7015a37423efc7df1ff60f8480047df8fbe02b61ef83eb1b9902ae05680ab1079) (q (ReplayFast.packedGroup 6 0x104420c8fec855b0ab41b98363153d131e8108e7f081e410220fc159098d0e36385841e84d7382c2078ec6820b0414169414984d605247a882fd1d210ace08c90b2841b355c1188e2c83f707ec10642af8fd2286a106c125022642ca053c18502fa160203cc079041a090c15780a702320534053820d00f2090c0e9883b0b52274c39f87d7099e0d8463c883104332ef4414420d80f20834120821885570aac15942af8a920ca214ec8f10152213a053c0790486029c2a48329071a01e4053854904860a7463c82af09520ebc235882d0f6a10b441a438d80f2029c2a482430b320e322a4c14d0bda1db21c6c07904860a742d68c79132e23cc4c288510152395c7268d5d1c620a8c49c40a7814e0e3403c824308d644ec14a40a780f2090c0538219808625ba053c079053a029c10c438d80f2090c50882af0eda010c1c6433190a60cb64a68463134d0aae1988339065a246a14ec079029a090c06285830a9216b403c82ab018a09f410682430bd61de4314829d14be1ed22f5cfe51f9e37141f4893c8557126c03c814d0556031412185830a93063419442aba17a01e40a680c5048631e442682af05560ebc235842d0f46200c2a486830eda20ca03cc5b900f116a60e990bd1076064a29fc8a9066a238a18bc5dd1782265211dcdcb01ce396a10dc31701d603b46af4091808635e203cc8170476024429f8329043616a403c885310ba16cc2db87ff10be17741e7453f829a1db42f5853f0f7d086e048823b102e086c13f827d0ef218a408c90ef0c42022c04487d90d060e4c2e7421b812205348d2883b1a4216cc2db858304fe1ffc17085bf031b1fe43b640918476205c0a6892b118a06d42e38971104a0ca4862876d0bd618f4326853f1a3e024410d87f9070e15dc0c681b292e316a40218848918b08ec462492b847621b44b8804112560a524b8c23b0b8e23124b7c94f12b32564424895b039a20820dbc1b70b8d25ae0da843c907702f405d86bf824642ca256c45508b221aa10dc1bf0435097e12f86bf1b19097e1ec83e71b1d07ae12f81ea8157040427540a78156029a221c41914cd0f3e7f18e59082a3f4a1d7c4ad075e110a055c0ab1075084e1e783d50032036c443871e80f316a4109807910a525a602189ca92cf22c455082a3145519ae1f4866a92cb10c40724961931e0dcc4dd4937926e2d7a286c71f0a1a036c1ea490f87b237b2048c14d0af2243c048484d84fa1de42fd483581ce36ec2078dbe8e13216441a885f0e122132354c0990d5124f649e8f65050a3dfa4a9c84f178221623dac84f10b21ed442f44ad9fa212b46dd494d88b2115442c48f5934e26b447a870912f9251e04980e4927b3f3c7f28dc51eca24e629286b6926f0de41b789948907120c3a9493592f20dac4ca43fd87fa03022fdc5fb126921fe2cf887e926b2584428492f93260a8c4b5492d843e08ac6c9492b8b3e1f1a29ed0c90a790cce1998985066a268202fc05f079d15564dc8335131d0e361c68554925321444c282bb133d080e0b4820291ef23dc7d1433386660cdc55648399aba395c1148e1c8b93172440b481b887a036c87448179036205c63845a9a13e20e2190c7f906410a4e2d48292922f265c48ac85108ba2672487c7f9018d03a6074885085270374149421ba226148210cc90f043608c410c8e36806f00b401b8d70921f395c6ae821d1c61240e7f08dc104523c7a47bcfe305d23c7a28cc5191e3520be08182d486a320bc1a88fcc8a1b143421c487390e62af2477c36306e62a6a46cc8d9155e0dec49148ed86ca25ea46cc37306e224da459c8d907a9132e5578aa909a62a9a156ca8506d62b520a4c2fb029109ae1568f2c836709ac26581b311650b863d482e08a7314e455e837b124914e61b885388b3710542cd48d9a13215122d5c66d0ae506ce20c85aa835706cc0d548578aee12f2081c10310ad2316374874505290e7e7ee839f118a1034728431f8086088c5214105820a040c18f82d091a7010c10f827691673994208901489eb149c6814313a03a22cc81e419d89ea0c4c0ce48c9850a0fc2462cfdd1c9922d626f89368ac7158c2c2439b885a0e6c5ad480f872a203a0b6cfff1cee05b477446a9948a1aa2459c40f1cf122b652791668f5b1eb471a840f1ee1158e2898562913b0ae444e409582ae0252354c87512ae2e5a240c4810d51228e2938c90913b0adc45448918e1a429a440cfbf1f8a0f6c7de487fa2b61ef243ec30d038a153a43dc6450a9d1f7e02189528bdb17ac2f687be835706ac0c8402587ca0092315c3db0fbd0ee602783b8802f053400b43f184de0fc21e4c4270791044e0e9811284d71104135427584ea18aa2eac4df0ba90ea633283a88f8f464c3e346a189c61a8242ac04318b91ee60a687b88ed705343b542c180860b0215fc043057d084e10988548f4b00e48bc43a580861e921a7c27b069d05a60f28168801b0e9400641cb83962952350c36d0d411ade10e86b68f5b3dbc7b6840b1c65153e0a687bf0f5a153a314c62912c921e617c82fb1d8103e607c918e8bf717ec14f82b51439135600884d48b9b0ad455045cb8b9a172a42dc4270f62449a18dc25903ba0c6a265c26b207639dc207901a84d7132c1354825904a0cd419989aa904b261c19b8aba903f37041108f1e83fb07f43a247fd942e) (ReplayFast.packedGroup 6 0x436c7d647cf87d20f8c1f58fad1f5e0f4c7da409d8a4e08a41d983e301391ece293809d16f91d9e293822907c601443b3473b87c241e21bdd19f1f5906e60dc8eb0851f436c7244097812e1e3a0d3c37b06e623c2061c5890086212442a80c5052a1d7c0618b6900821cec3f681a7051e162c0da81ad037615cc47790b28e77010c2c48295018a1ecc0ab858b18f6186c2bc8205075607843b546e390ee42922c7c04f041e1d9a294c14d0026006c43687da861f14a40cb412b8256044a082c30f020912d602189ea84bf1f3c41983e707b212d412f43ad920a240448388fd106e073c484858f0e761b8c1d64901920a240422e883683db14ec0f646278cbe189a495c541138d24a621c843d03761cfa490c86713d627fc40a89fc923f43542b0491d8062078a3b3c02b0ecd246e08b81808fd346c43f482069217004c00d807e91e7242c41f82a31249194e3298a2c8d43265c4bd88f310a21a844d14109836a0422488cdfb002a358a481c90d01c123be0308174873337647fb83e920150c5607a831507311f8e47783eb0fc523be81c83e11c05237e6fc904b07c640c246ec3e31cd91d1e26f84d883db0a1402981ec8abb1d1c2ae48339066368a2a2c54507a9131e194835508e9066e26391430335231624e802e87e71bc41f946918d22044245dd1a3022e1ae23a5c3050e9521e624f814689b3281c26c89fc8fa727ac4f784d713ed0e361c68730821306ec08487d290e741f41888956908f23bc43947cf9df236341058d9e8f1303140c2879a8b530dfc2d445bf8f1216fa102d0af040a0a32389c7130b791c5e3e784868b371c5c21f43138b360c4a3e7c7cf11d120c684c82068cd719ac0c6481f925a207a0d1c1a3108908664188329043120ee14f8a2689c3138426f88cc9027210441f84dd108d1f166fc80e71cf50d8e1b98363130518263048607152900967e28fbd1f86392c7b08537004901d629280748aeb2b2c26b8ab688d3112c40988fa81c315d4070893f1292135c4a2423b88d2237411d88c688d31f14234423b89ae23920b9c23b081e05ca409c4df13751fae0738e0e8f8b137426888de8cd707840c145ed83f207822cdc59b0bd9175648185d51bee089c6c945d5846208947a743678baa0d9c3d08393038909ae1358ec283b740b46fa8f4d03b6411a139c0d104e501d6016807484bf097c60045d5a2ca0bc22bac5d5107505c60b889d8897315d425c448389ce120a222c14d0f89077e0ef87ea885318f44094273a34a09ca14cc27b0bfd07860f0829880eb14dc03a42d9866a0b621bcc42908890dde0b1837686df00b4335436785e225dc3d0417186de0d9c1bc8a8a82db05c40b644d989b2241239fc911128e221a37fc33b0e7d168e39a85a3051d146685f898885e3146445d82f10dfe3a22178c2f105de3a5a28cc51910f23c9417e8e8691770bcc17682f51d9d102e772840b1c2d040e08182ce9077413c41d488d9ac200546f945d987c640b22d5cecb1e5e0bfc804447f872a0c442b9446f919a2af415d8b1488b711fc1c040c18ebe0a3c3e880c086a700bc8cf846f111a0cf41ca856702aa0d4c188845a80bb418c0c0805c88df16ac0178585233e11bc11f45ab805e419c009800f067622340a685ab04f62dbc5ab82070f722f440da83ab092e164c1c045ab911a11cc22b81488a530d2c0c9445b8b56161222bc45708b505c60b8852886a71764170827b22a60d4c34a4899859a0e020f9c1f30f79223624f802e8c5b18b419e4885851a0a4413e819090870c441a680f48faf1f4c21e478987260b3a145c253051519b68d68280805f051401744478b0e46c21e8d01720820f6c814402f902e111c3c4827b08e6182c2c38155088e1e2413d84730c16161c11f804503ca0f44336802f04010f4652885dd07a11e2640b878884031f5c10083e507ce380a191c32306790f464218884822f045c06c80dd07a11e2622384730f120c2c22b813d05f221367698eeb07d235ea223c817088d20ee58884d9164920d609e8148906708541058d92902f11bc2c2417381ce373a0b8c17102e6383a3ecca3f172d117e1c8830d0bb10a2e39a828a88b71f64579845f08b622e21b5c81706d520be472888d021a2262416ca97021a2c42252cd7d01ce384a15cc4a51fed0ade49482b911760adc44f4829a14a21d40c047c391622b9415d8aa08f6b04f41704447a30e111a10dc68304361ed238bc0db040d11c605d80bd0045111e238827f08e609b409e882d088e052235cc7c3047d18b63fc86b885730ae415a8aaa8b0f42941eb876b0e2e0a2a238c26d027a2d5c23982810b0e0df44168471088e0cec16886948b0f0e041528143027a04cc8528471067620a440185870c5a1f82414c4a7033211cc414882da14a0a92414c4470d2906460da81ad032111c64948471088e35ba28dc735051d0d56049912e861f0c3c188835508920392100cde307d640920ffc91d1242146a02ec61f03fe080402e843e86d7250c1b5891e902f0dec1b48a9a8fa7035c3e947e980ba10f23ecc45720c22b923ebd04b203e0fa46fc47a3887a035c44346b98d720cf2326c4bd12c9188609e91268ba73ec42078e48894b129473044b98ba612e22f6d019081639a22f5c53703410d560728355105d16a616882e08b33072441045819baa3fcc1f490068a93))) (q (ReplayFast.packedGroup 6 0x16e43c590670202081c0f681670832096e10980e2840f16e40b6801100ee09948338209040e059c20d8c20840f16e40a685b70b66157c0b6801900ee160c00e80110f7a02043c581ed85ae071412d869481031e7c335820680ef05b40089067003a0064040855f0b7216dc2a8814d04ba040430d852103be168c2bb83fb0fea42b403b82bd0ae6178c0218a0113fe1774490407781c215dc2b4820900861f4c08c80770ae60b2c8068f9103da3dbc3cf8237040e0c6415942cb808608242068f99204e0f740f68def046e3dc215ec39712d10976133861b04b905b615e861b02d903261d684d90e8e03220b6c3a7057a03140a6855f04ce16e429081df0aee097408087ab01c20b2c1d690e3091e0e0c0b6425d84ba07041e143a78232074c2af82bd04ce0e9c1dc807701f616cc14b814d08521bfc03e807b0f361f6a14bc1310dfe0a5a1e1c14d0abe14842bb85b90b6e097423281b5035a15fc53143b9829a157c29090db093a0ee412e81b5035a064a1dcd067002616cc2dc85b701f21a5423f85be874f186c15ec55f0b6616e42db814d0b061e2c15e85db08060ee423283c3001e419c08c83a687871ec41d390db093a419c8cf819700260df434a81d30dfe0b3a1dcc5b30b720f0a169c1c50d290af62dc85b7029a1e2c2c185b304ca157c10482d307720af4201805f07bd0af6247860f057a13240da843d03de096a169c5b30b7216dc0a6848b20ce003c16986450ca215141ef82bd12d613221efc5830b7216cc0708403020210e423242d38b0616e42d985b7029a0b4c0708403020211941e1c05f14c50ee61fb865101c6059c16983c30836038461543a780ee0fda1bdc8750cd90b4e307844921090b2e2af814d12061482080cd2b0b6616dc3ff90490a660b2c6958f4d05d20bd417d8fb31fbe3ffc0808d1f10860b4a165cd2b05ae07148248fb305d23d3215ec515210a152c24040578426015a147c4870c9623a2109c213009207941cb825b02a9084e02481e50276127c09e80788423074c0a6837d13a642fc05e8122841f083c4dd84d7134d083e26886408417045c8b34105838a0412074c3eb01d1076631e83110b7d041e8928738814f041c05380c4838707bc8b387e88373084c3d18594834309ec44240738ee62942018c2211675000e2b390c900f1000678c80011ebe000c7da80731f76084429b80311b7200ac1f5818a806300040398fbb00063ed401883e507be3eb47d78cf70f9900c60d08f190062392401a8eb1191a015a0d0c0011ebe01cc7dd85371e3208440018fb50317010c27a85f080e700047af81a11b72013c78c820f00e6000c7da81b91f5a14b41f3818b01da0b2a0dcc49f00e5068609d80728317000c7da8413080e10547dc8fb103163922039c07300063ed40008f5f1e3206847d6852d07722b7c6dc41a1919e01ce78c8eb1006a000c7da80011ebe3ebc29d80530086082c0bd8fad233e36e407683e100e60b84340867120d213e459c8fb101323dea0bdc3d9148502ce02180ed0e75000e0008f5f000602cc141828516323dea059c0011ebe06e46dc804f02f616e478c80b31f5a00e4296820b008606842978560837305ec78c80011ebe02cc7d683a50d5641a435d80030416010c01d80bf1ef60a1412787151f5e0af47d8417b9e3200047af80b31f5a0e9435590690006082c7dd81151b7200ec0a280bf047a3dec01e8285049e3eba08ac537074a1ab433a86ab20d214b4105804307d210ac5a481148167436c001c00300023d7c78c820b01663eb429683a50ba61ab433a846b08e610b42d685b91f5e458c7dd40b380063c64724803100023d7c1058043233e125c8338db91f720044027848b08223ec444391830fb2282c7bd40998e0a026489d89d080073c64724803100023d7c10580430372000c7d6852d074a05ec3598f7b0d2602cc43680810d5229144e8400383723c6401880011ebe082c021919f093e125c6dc8eb11f72013c245816f1f6e228c00183a701ee3eec34681d90b723dec0e182e083733c640008f5f01ce36e48cf8fad041600ce021841a800300cc7dd80010b5e3ed42d6847280df09f42c6400180663eec78c8527044600047d6804307821ab433a916303de3eba02cc61f12a209f42c340018002467c6dc80e7051d00060008db906f601640008db900663eec78c822300860f0435986ed027606e202cc0011b7201640ee8c8d233e3eb43518fb9083210342098e491f623ed401d84950aee175c03746a3800236e464686a31c921b1404580890f1d1b160008db90076051445587a08d4700046dc919f1f5a323404d84150ba63ed442b846b00df10c43c7400180663eec0218f1907661acc349800107d21f3c7d68fb121b6392424b808508223ee2000c0331e323eec02183b30d661a24111800080671bf46dc88371c923c64110806f0d8a00cc7d680e720ce127c0078eb105e63e9411a86a321d216b414182be80df20dc72486fd1b72039c78c82210d1223bc7d7805100dd23be01988cf1f5900ce41b8e490dfa36e40738f190442010c29683c10d661a2434986ed10da00cc7da889b1f5e0194495489b80a20f7444d403387ce00ca436ce491e323ec42e98084906f21b40218f19044220dc86d8a431f5920de41b8faf00ca150c1ea483787ba20da436cdb9046e215602c8484906f) (q (ReplayFast.packedGroup 6 0x17ec314894d064a14542f0883506c209fc4a9892f14be0c5c3e240e982aa00f443c807881cb169421c85410a9a08f42a0854d0169017e1c8823f12a1016689d854d22cd00ce2168b5a806300c401984571dd900ce2398031806208240198d81042a08bc09f8e9c806300cc6c0805f1c2e010c0728031109203b477685bb018500c602f8e171d2e010c0198d8121b63b6401883c11dda1acc2dc80590dda124c77940e58086017c70b80331b0201dc77980e91d2e436c76c803107d2039413b40e980ee3bcc02180331b023a5c0748eed07d633ba074cef3008600cc6c083b30d661bb402f8e1700b2124c0d4405f8066017c074815f80ee08fa074c0331b02039c4288e9701d23bcc2db85b30b723bb44ae83e11dbd017e02f8e9701d204fe8648ef281d300cc6c080e710a6154407480e580b23bb202fc0331b02039c02f82650b5a01dc7798e97013a0ecc2938edf0d661a4c59883e907d63b6477683d300b20214772405f9d2e00cc6c0805f1de616b402180e70a62027442486af1dbe091436182bf05061ae202fc09b00be16e4776804301d62122039c15f119900ce072820700e600cc74b407380e63bcc1118e9681cb467c76c8239030a3b7c104805b0d9e039409f418580e63bcc74b852717ea0ec411c8edf00b6039470b803b030a3bc40c783e51dda11ac0a0813108661df41fe418f80b6063c70b80e5882a3bb42dd80e4831f3a5c01c80731de6016c2d68bf5030a3bc40c786ad0cea156c29783d4831f00ec1c782650f12063c09782f084733a5c76c80731de616b40ecc0390a4e010c111838f222e458a093c525045e31cc3869162811f023c0a6803b114a048c3be40e597ea10642078ef11dca10b42be854480b33bcc02185ad013a0ecc76f86b30dda01641e990db1dca385c20884971de1016677983a11db100c607280311c2e105407588b08063160c13280e5029a09f474b852d00b23604076803080b300e4072807300763bcc111818b04ee14bc29a8537080e148476f8e9d1dca0164223808f0466049a072c3e707ca36040398ef281a309c403f40739d2e467c76c80731dda2fd411c80d1082a104c2038e171de23b948d684bb03ae158a068c04301ca08e48cf8ed900e63bb401e8edf22ce0f6406890c104ed04fe01d8e1681cb08e48cf8ed90a5a00e40398eed17ea2e2c76f83d903b23b942038423076a1b9c33886f109f20fd474e8ea301a2150c14388d3141a3b04125813f05c20d3c07241d980e63bb48cf8ed917163b7c1ec824f043e0762127c04304ee105424a8e168473467c76c80731dda082411b8e9d074a1aac338906904722e2c76f83d900a614ec27c8b391dca1c147514239a33e3b6411b8e9d074a1aac35d8043227601dc11c8e1716323a8c142871522123b9211cc077046e44ec8cf8ed91d3a0e943598693047201cc77687a71d460a64178407380e6081e8cf8ed880e707a474b82371d3a0e94355906904723b0410485b9026232b433785411dbe093c141807283d316e42b341d9828a3b020dcc03b170506a686d8ed8830f149c1f4858e830b104c2068eed1dca05fe216849482fb358446e8e78820316e4080417b82f6138c26e893082f722d457b417198f6186c2c581df0aee111c852859a82db051403b84970c16043e0f7823e818b09d418540a7847a05a4087407780be01dc2dc85b7029a029c3c5849909361fdc2d9809b092e038c2db8206814f01dc02f809b092e126c07187f70b6616e42db87d5018a099c2c5861b030a05f42738579222615fc14b89290f36029c01d87ed0f3e051a02fc0770936017a0afca4105462af202fc5b30b6e05b402f825d029a16dc2af807700be14842bb81e9092e16e41ae85e103be1e2c2d9816d02be09a40b8826b05fe0ae20afc1a9036a0b8408282f080bf05342db85b90abe01dc8ae805f0f161484133817b02be18541bf415f8b6e01dc8ae85b302da126402f85b9029a1e2c2af852104ce15dc0bd81e9092e1f540bf81870afe10e41bf835d02be11d407c82f305ea102a0afc79f0622076427b828d02bd05fe2db805f0b7205343c5838682bf057c430417b869605fc1ac838480bf01dc28b805f097a05fc401838080bf01dc2d9816d0b6e071424c814d0b72157c24b81e9008606e42af805f02f507b66b08ddd081e37ba0bdc20906ba17d434a817b0cfd06e68ae81c5075606e4273838083d3010c0f4816d00ee125c2d985b703da0b5c0e2881c83d3010c0f441ed80ee16e42db814d0f1607b415e41e9859607a40b685b30b6e08240f682d7038a106c3bb42cb83d201dc2dc8e271c1e0bfc24c8e7a83d305b403b85b30b7216dc0a681e909320af4169878a857b010c24c886713fe28042ee80f9028a1f1212ec2d7040f071417041e9808605b42d985b703da0b5c0e280eb11620f641f381e915be19fa0f6c55f0b6616e42db814d0f16148443389eb0aee14344fc416d80ee010c24b85b90932038c0b38397041205b40a2808103da30845a083e712cd07b620d8166810301241c98397082a1b046108b61172e013c040416d82ce038c0b681ed082a03e20f6c20903da106c5d941ed85e60bdc61b416d9792301417f8cb681032324633407782da007400c80110abe16cc2dc814d00ee11941ea87d680ef05342db85b30abe05b400c80770b06007400887bd0102) (ReplayFast.packedGroup 6 0x1bfc18380670f8233942e1809b0322063c4e98361099e139c06140458092228409f88f3068e073c2f98663023218a402281bf0882054c07a80731566180c28185e50e621d543ff884b03ce00c41778622835f22842a8884b1029054e4b4862900e60d1c2f98045037e110445081cf029a160c3fc85e914b904fe2f9807301220d1c45084631bd503ae1518a38818718248a240c18b9a22c205bc1d3079102761588390810b16748b3881a8057127401840098056027476480c100123b342dc877508da44ec14740098092021404e8ec90182467c7618009099e00ac1ed8ec50932016c01884730b76151430180c31d6617dc5878b17016e232a061c145018335cc0618ecd01d6021604280c11d8503ae00483e9092e3b0a061c0eb013b021476180c101860272042c49700130214766800901d733f476440098012021476690db233e382c6b980e70056233c45883e11d890216004919f01d6436c705802b008635cc073813f07d63b241e98ec71d12021461e8530827f436c7058d7301ce00ac45840eba1b6382c0218ec5233e35cc073899b1d110306015804311622a8415a82771d11002600480c1005604fc76480c308ca22c4075809122a2382a09fc0090b5a3b0c2dc8ecd027e3b140ec8e88827f002423584210b723b342d68ec31d9600ac2168ec7027e35cc1f4849306de2b8c57486e70a16134c1f9413f9d8600f4104802b0086106c74440c180123b0c06080c31d9216e476683e907b635cc4088ec481873b0c1f3813f07b235cc03b803d1d89030601584b4813b3b0c015871709f61f0c1f3813f07b235cc11b8ec522762e2a004c02b008613ec10480091d1100ae0158d73233e3b0c04e8ecb083210342098e0b1d8e3b2401d80bf0aee05fc2bd80c112e63b1476683db01210276744802b1ae6126401882f5028a3aca015c02b04ea00ac86d80c30502461c2d685791d12382c021841708223b24763897307a63b3404e8ec4818700ac86d8e0b092e3b2c2088bad1d8d00ae015822b042a08bc7598e990f3e3b32015c02b1d86010c74483c10d661a240618e0b04d6039c20a889b1d920e2476240c38086030c76483e719dd030e2208067008616342dd85b901863b3412283e9064a1a72015cec302a609f40158ec907ce101c763849502cf4294048402b84fa3a7c0218e8907821aac338802b1d8a0f7402881671d8e125460d842118e632b476641678d76010c38a815b85060242015c27d0b0e11cc2dc8ecd005602420a9c0431d863a241e086b30d12382c140826b01ce105444d87051d9210b476240a98152137c1c684fc8223136c30386dd0eaa189a083c25106ae06d408340e380f601f40ad40b584da0d4a057ceab08e502064a68100809302bc02481e5010202d407140818102038e6a280ae810302048cf8393072a0e5c24f849d012201dc391856105a2150423990d6815f02040de81af10f2467c040c0e302a6044405780810aa201240f28393072e08f414a81550b0613541314153828a0204024855103ca0e540b340af8102154402481e5072a02bc0a98167847e0cf20a9c145015f02bc0408049042e15440f2823d0222317c5c68c05007a0a140a940af810201242a881e5064a08f4057415387e2014c64d41118102154402481e5072e090c03c815481c7026c12d4081822202041cb828f009207940e08077052d008e03d807d004502061098111072e020414a80770bfd02060718167081e01241ca839701020aa415e81530606442465042bd82ce01240f28655038201e403b85b9007a1354360843d225d02060b384150092079401785b9028a20cc04042a981c6059c20a82a919fa1b02154c2a919c2320a154cc850aee25cc07c4111822231b46458c31027a0b6c658411198622fbc0888d4f190a0b9c645411198620bfc5f740af872a0ca2038c04f005a149429b83e90ab9002620d8ec2800f0444038800700121a4405741118d0e1a1434d868f11fe0442152c0e7015d0a6e5e088f085330ad444b42978c521d1427d4035909a0c7442683eb006909d624b8eca80570fa486d8ec2805300ac74880291b25097602189a912a1093e28a848082730c4443e404d84260132048c139113e28cc4b38aaf0122248c55481f988ba37aa048ca33155e259c44f8aa90122073c22e85e914b506fe03b85bc827345cc5198139049e22fa09cc2a3049e28d2048c0910bf60a940a6889f15521fbc12e8361037e1d2432182c90b7601dc2f087bf12ce07e422e823f047a04e40a4425d9552227c0e7855909ba259a0dfca33054a17ec5098091029a097444f8aa90fe6073c14c829706c21d240ab81bf04e90a6612e8aa9064a04940e9889f143a03340e78a330cb617ec048814d02320acc033807b00fa1f044b3845d09ba0f2c393873101361d54872912713a6139c1b08460852f227c55481cf14660a5c26584fe852f227c55481cf146602442fd82a5029a176c13ac78b08820d0c329425d946645cc127c1b10ca5092e3f188de84731b5411c829b055108e630b8f3e834f069c4ca837111f507ae2bc827b080a07aa103c541035301dc2b2418f83a61f6a01acd7f07ca35d2015c02b006a35ea0c2caa908ce2aaa09fcec307ca3b32074c0e91e9e149479c40e98a4e14b480e40e598f6169438f81bb035a10e42a0854d0876039401e839101d2)))) (q (q (ReplayFast.packedGroup 6 0x10446a584911a8222bc17c871d19961c048ae823280a709340298adf1aa2090c691919f19e630e401c87f118de021c2808706849b2ebc1218d23233e33cc124c40f0041090e02983890ee1014e61c8d0d0ee2467c67984f309e2090c6a885b90eea3164029853b079a1bdc35a83a4848734348cf8cf307b60f1433886e70f4908d60858d0c8467021c637421789e613c402883dd078d078e021822103c506762458d40812f0e6c049c093012d042e021803909e613c4110805107ba078c08583c6818b0e1c06240b380a202ca0bac1750339085613f87d0842709fc1784203838206ca0fec14d00fa01ec06141f3829a10cc02d80c283e331cc028856c83cf203c2df41d79012075c01881db85ce00020ebc2e90fb9023e07291a714c50126024808e812f012404b41d18092075a0e4c049125107160248544820b012408241c380920c52081c04902050706024873e837b012432640ab809202aa0d7c0490405063e02488b28273012409c416580920fda0b0c0490ffd054e02485ce827f01243c7406180920182025c049009504ae0248596825301242c84121809213da08fc04909d504760248288820f012412440fb809212ca07ac049038903ae02480fa819b012407a40cb85ea00c2064c0431392219415389f2816f253c449895480bb0ad4438404585c60b940184021808600844ff80430042219c4ef81cd00ba0c94500919b0dbe1d7406489d50bba0ea2010c045004211142c280cd016d008605b8021046a017205bc0b7157602dc55e80cb0042011407585130a2e095422287b903e206d452e810d14fa0df413440eb8b0a02dc55e80cb004201140758a5d023a16ec0638106823b02dc55e80cb008a191c08f8107821a29f2075c1f10ef209442d081b50182167c8ad826104f6216a05bc0c900ba011406580b70b3e03ac3bc814d01821d1406c87b1034103ae02280b70b3e032c010814d03ea03ac0df87bf022e176c414846a81d7011401080eb03ea0c9405b859f019618ec08f8107178211040e18464820f2c3c4168a7281d7008402280b706c2211c88680c68183004406040e38a4e17aa069c37d020d032e05680b7816a0172056c045015a0944852846b0192008402e80ad008a0944065863b0b3e43b40da835f03321de411990a5221a033402191390fc2161c232861308b6038482481db0bba02da056c381019220ac022805d019614e40668117028a16ec05640cd80ee0082065c049004201142cf805d01921ffc06383810b221ed2063c5830b3e053412890ed0ef206d40fa8521018e17441d540b79286032c05b8539157a2a6c58b81c9226e1b7c365846f008a0944010814d0ef242bc0f281f103ea06d453b825705860eaa065c32500b902de58b8abd03920da40a58665066a0e7436f86db0d961b4405b8a770193008419d805c816f0114162919106820794123877908dd01ce06e87b880bb0084039805d013701dc122405d804201f403d8045029a026c3e0812b00e601dc11e81f518b6467c2cf80b700ba1efc09085cb0186037414390ff059a20ac23583050d9a0bd435240b7808600844f58867008a01ec0a6809b025601cc03b8c5b00fa27f423180b7008600844f5804500e601dc62d919f214a161c235824d0609026e0248021008a01cc03b823d03ea316c03e814d0086026c0d681bb01ba0a1c39a835507fa11ac2328647145e032c06680c9049a3f7a066c7bf11320a0204dc049008a05340108073215e01f403b8c5b00f6026c09d878f01c605840b2834f06d6201204dc0490af2091c010807d00f601140a68043049a094404d844108ca193c21d409b813603341978a7d124a2adc0698abc819b296448c8a7301a629da04dc8cb01362c3a061c04903a61d9205bc9df16e609344fe8a0117821f9c1b080b70759030600e828a80e711cc22b846f00e6030445088c706e6295c465407388de2ae41b9807281831f0c15d8ab7008a2acc08b844d22ce2ac2039cb0d15722c4c22b8a5680bb07cc3e3402189f601cc19e805d008a008406180c122764324460405d809201143ef802101860304852825300e644ec02e83ff01ba0474261878e8183119423590d921920304324407381860084022814d00e6119423590d9100e159486481fd03760c84060c145106501ce02287df214a094403980c30182257c0668325131a04a4450846301d504a62ab82d8819b030c02287df214a09444af807300420334220882501d7211c5e08128819b14f486c402181d620943ef8073004203344af81299142073c0608ab30aae45da066c95f0c76011419c82b5119a141441f811f019a1c0c267823b0906056443f80bd21c903ae02287df104a214c4d689870c760cfc08f897d06ca15ac1968996804318ec3ef8073008a13340108853130e269c4d6833f023e265c4be846320b500864af80eb00420ad446140eb8c7603ac010c8a114ba008406040eb808a074415a88cd1116141441f811f019a0d9489b89e50dbe085c18440cd853229f2061c853130e073403988211359026e4a08a9921e62c5a039c9ab11960ad455d4045851e01cc2f98045068e06c407588c2808b17cc1a38045012206bc2f28ab2808b0d1c450804508c60242022c04500e618f4450813f11e60d1c50f80cd0be625a40a68629109602440e7811903a617a452e833b0252) (q (ReplayFast.packedGroup 6 0x7f485e40758b3e06fa029c1451175014643582b512a901368338078808302245b4402d820a0b82002c02d000a00ce2a0802f83521582002c02d000a06743b1402d800a0144019802d21b63342016c005006600b4017813d17b100be00280331a12014c017808b091a33fa016c005006600bc01684991a0900b6017848d000a00cc684805307d2305c114805119fe00b40458bd9148601041328b828067014c0338051122600cc03a87830f2217543c280a50f320fa4043877f01161e7452182ed025a04dc132804d0e49021e24780f080eb00cc017808700ea32cc17984a117e101d6043809703aa01d4019805300ce014427983e9045203f40168d3501162fac02080bf048a018c08a8c50805b08a41f4802d09de13c404f83a10dce1bbc38c868b18ee11e204fc09f195103f621689cf0482266204fcd15081a234a043c1d500ea014c0178c33184e022c2508bb480eb02946088033192e0bcc01780a5034900ce0298033014a33b4608813d17a6075467188af0e421ad403a403380a600bc0198791027a1e740458186806700bc04b813d0066351c5f88087091a34ea043cc3300a222bc33c86eb0b4e10340bf8d1c806704f402981d5010e022c019408780a60fa418f8c2680a700bc0298087028a2d0c085813d167a169c3738719115e12345b34087800a014404f8b4d0f0a021c64e409f813e03f45a1410b8f2e00145ac809716d60144206817f16b903f601782f3033d027e04f8783027603c6179879c813f001404f88d7000a027c1798c16813f021c0284053805e027c24e8052813f014486d8b52810f0224043408b91a20e82043c14d0076048c51081f308d501d602183b2806700bc27784f107421b9c834871908f203f40788bc522560c041868032800b00bc246800480a704ec0a2809f17a500160298075014a001467183db033a34ea029c075014a001402881d519c6022c68a8053033a31a469d80870de6042a045c05109e2125402990a50ca50226044808b027d0756246802e80eb00bc0c3800580a2436c002802f00ea06962508bd280eb0014457871b0d7a13cc03a8ced18e62d4c0a2809f992e0bcc6084075833a1e62019cb1d1775001600286e70ce21c644578032800b00bc27784f100ea22bc23c8477000a14241db83db07ba027c0cfc4a11679027e09d879d033a2fc203ac71b0d7a027c019c10b006601d447086fd02762eea03ac217033e2dc41ed8074833f06743cb409f8e361af410b809f033e1e5c0ce8b70833f027c38d86bd0066067c3c386fd0f21067e04f819d028a30cc1798cb2833b00bc2dc891e80a3014401780ef88e604ac2f0405181de014401784a30f39014602883b1046a0082077c02f01de061e246877e81df00bc24c8051115e1c7439583b101de13bc276823509ca1e32028c02f093a0144676879919c203bc04b8ce719ae049e208802080a303bc09386b100a105ae02180270549049e33c802f094212345e988af19c501d61e2807516e103f62e280fd084903be01780ef09422dea077c02f01de19e4457848d174503be3588b81014a2e5429680ef173615dc3c0804316fa088c4b98baa81df00bc0778499174d03be0528b95081a0082052c49d005d027e1ed818702d5025e24c802e80eb13cc27888a6806713cc278888e805f00bc01940518a623042019c4f109da010c502402f80a2027c0178927233e419c245803301ce13c427688d4806700545b3402f80660144017878505ea1e0a019c09719fa01d40178021081e00cc6038ca319660c7c1ed8389193900ce04b80750042106467e826500a200cc6a38c33033a1aac38c88db091234ea019c09700ea00842078051045a17dc01982f5183a0e2460b4097805e0754028407580ea16e43f2809f00ea2e545cc85b90aa2244c31b819f034a18bc27884ed163e2bb42d883dd0ea21a6407788d480eb027c5d5802f171e01442fb855280670f6c44883c4805f099404f8051005e00842d68233046a16e40198b95174e2eac2068b9b00ea2cd45c081d9012e2e6203ac4f3024e01d45cc89cf170900ce010824319da339c291841119ae00cc0a28b5307c60e24668403399da16b412480e7014a2d4c6088223071e1aac35686710cea0f142ad8cd10a5e00ca124c4ed1171090e0108419081e351c68c8243063e30b2121c3db07d2341404b8b6a846b1e043c684190f31074603b81d08467133c1928633033e13c42768b23104e2b120eacc9705ea30420cec52b043e24720c3d06f0789042e1ed83c4813f014c04f846b214a13c427688d5148e0a8c562409f80a6014404f827f0f060bec39240a38a3e263c14f8a22813f010c27984ed140642944e6405384fa21da028c4ed0ee2014c5ba8051175e436c6798043014616e46a883e9013e09f44f840a380a22ebc037809f98de30e43b88051175e010c86d8cf300a62dd4296822102160f0468686ab02fe1bc40438d2280a3008461c82331a4615dc0298b750ee207540c38c6f235234340ce8cf300a2027c051899b12e635420cec2331a461dc40c38c6f235234340298b750a5a042a0c3c08304de07541198d2300a62dd40288cf30a5a08d40298b750ee2273c37c842d18b2006485681871aa101461198d2300a62dd40138771093e0f4c0188d0d074601440ce88af01ee19da119c24919e6127c0188c390042) (ReplayFast.packedGroup 6 0x2c833807708ca005c0bc843d06fa164a039c021092e002c039919f08ae01dc2328049010a1ebc0bd8459017d01ce24b848b001601cc22b80838c8e131426481b50ef6152a039c00b08ae01be23290670f26298a02ecdf50bb2411a029c20f134a042c4db40519dd23f7c17b9048809f03341a6811e805b00b4178401f87c60f84775400ba1b6125c019849f093a467c833800f00ba002c8ae801f00de161c02885bb009e14ca028c2090c3e0efa027c0210092014c122401f893a127c8cf9067001e0174005848b12220d84019806f009e16742de844103de07141df823f0c06007c429885f0c322162027c03308d61d042de400ba0ce003c02e919f0066122c1d8804f001601bc0f78713013a08fc22083d300a2460c20f88f50e12112c47d89bb038e02a2028c18f06fa0382005d067001e01748ae85870016467c245805100df2dbc1ea40518c7616ec06586fb00421164048404fa0ce003c63d83d48017127424f800b006201740379067233e414c019805122ba170407b804300e600540b7804f071e1aac35981890d2600840b5841701063e741e98f9a809f3dd47cf804f119101ce2e08d671d06391c71c804f050a038a028c3d700a209148ae90a506b6076a005c2ff001501468ae8062801701bc24f80730066467c02e80511c1a12c46aa852b20ce0044829802103c610243558e0f0de21c64235847d0842002c1fc81170ae2274470340519c2a3554833801107de15dc200805107d62eb413d816680e701bc83380130022003c24f848b00e602cc1e98577080612bc8c180210a62105c3558719179a3ab41ea851505a902ce037805d00e612748338015093e467c0198021082214c43559069016609ec750894b03de3a6a059c10f002d01ce019849f00e6049c771407387a63bac20b802080bb127c24e80b300ba01cc24e849f0166017400482ff1cc2008420b841102920f4c7fe405d816e017470f8021082217bc1e98f2a816f38bc010841708223d441e98f4880bb0bf47028021082e104402e83d31d1d02ce0598f2f1d260bf47ab40b38b5601ce17c82fb006101be245806f093e3bbc24e904d05fe3d4a037c49f091612740378e7d1c220bfc714406f893e122c24e8021082e10440378f4b208a0bfc773406f893e122c24e83d30bbe40fa02ece9105fa3cb2028ce0f07a63832024c94d122900e60bc8438806f1ae4122402b806e00ac24b8eb4805700ac75d80390b72017201ccebf00ba014470480491ae200ac75d85ad0042039c117840f0c5600e2028c04907623a1c0288ebf00ba16b403c8245002e076413e80631d6d01760248d7100a23afc1f48245056d01460158cfd1d7500e675b83891d7100de01b8e091d7a3a1c0288ebf0a621acc376805d1d6a1064249803880bb3a1c01b8e0900a23afc29886ab0ce23af483380210022104402e8eb880a300dc7048ebd00563aec2dc80210822014202ec0491ae200ac75d83d3225e271475b4037a1b63ad475e802b1d7601246b88021081a3ae40bf84951d6e10841ee80371d7e16e40378166806f01246b880370a4a31cc37b86b503c63a1a015c02b007301246b8402b9d0e00e475a805d0a5600aa02ec22100ba3afc01c8eb50166233c75b405d8882154405b4039809235c401c85ad07623a1c02e840700a3442475c40399d0e00e429680491ae20f9c076813703c61abc361815b057d01260248589002e014411b812d00ee456414680c880a30084024919f1d6a01cc0288eba80e73afc03985ad0092008400b919f1d6a3a1c11e81d91d6e273c75c840f00823822039c0490b19014620a84071c1206e475c404980e6467c0248eb50412180402885b9025a3aec0108091082a034401d8e08809305d475d8265233e3ad40248187046e008420380911d720304522418784ca05d475d919f0092245a0bac5b908da1dd489d8091025b467c0218175041201dc02484731d75012675a812d07b2101c20984151d6e3ae475e8e090a8223ac0244175a33e3ad401e8eb707b207a475d4073a33e3ad403981751d6e3afc2d681d91d0d05d68d38175030e3ada0bacebf1d0e467c75a81d90b5a01ce75f81750a2a14bc0ce8eb71d0e088c8cf8eb507b600e40c58ebb08da024403982b6833b05d40c3c54d047a00f20bac175234e3ada0bacebf1d0e467c75a83db063d04b675a841b1d0d02de75f8ebb07d603b41178067048a214202ec0431d6a088420d405188e6115c75d4017802e010c4ac8017008602dc02e82b510d2010c0d88050802f010c4f3825d0086218c4f181cf129e005c2208557055e220c4f0405d808601744f440b7808621bc15a89e6802f005c021825d095a0082044c5c7093e01e200bc1750042005c02182af1ade25544ad893709ba02da00bc61b18f61ba414a8589008616dc0ef801704ce1dac10281b5035a0364044812d055e058447b41758b120a541388c7b0dd2143c09d8695029203e41bf8c5706921de209bc22104563a1a078c0f107ce243a096c54303c10456051865710b1042e26e89b4820b0b1c238405580aa10fa07ec12100f103c680f901307c2378a023c0bd008d037e07687ea803f007c25282ff01ce38aa065c23b0ea602fe40984e101be2392052c2f30195027e03b809792761782045c92f056a20ea044c175035d0016002873c810f074c0c98743036a))) (q (q (ReplayFast.packedGroup 6 0xf422c84550a7d00f636682f30d2d00ce0a2860a805f0b3c0768102803b00bc03b833d06220c3403780770b7216dc2d98033227200ec01e801d10e60dec078883300a6052424d8100803b44e407580330b6616dc2dc80ab023e052400e805b01e21844678402f805e053403b90c90c5900f62dc859f00de0c9403b90c9007a0a3489d874508ca09f4128883300da086a037c077002d01b606c80d5036a216a024c20d044e08946b2400183ae000417a8048800b01b426e898f10b20734002863100dd001603684dd00fe25844c7865f071621640e680cf0aaa1cb436d80050bca26ca03fc63500da13744c78859039a01be31c80ce80db11a4029885f137611744c889bf1376265442f814d02321a9c3728361054625b42cf8bc1002e0c943af80bd04f21afc485851a80ab265402a81cf08ba04b4399875d00aa265419280cf2176262a02ac055131e2b4c03788a90232074c0a686ff14ca179c036808d0086278c05e82790d7e0c9456a810d187e2a143ac815704a21b240ca8a2309320a9c1708ad10586057c0f2825680db01b456a8055131e046403f85c703a61bfc0da832515a629942f38c3f0eb21b2404789e30eb61d54562910105860d643ca86030aea1f22047ca6506fa0d5c1619101158901fe08c806d0a22084404b406d95a6074c02a898f02321bfc5328a85021a2b5202ac209002e2adc454805508b22aa202ac0990412015408a859f029a01bc05d80bd02462b4c454811903a62aa4068855700da051c6fb809f21b61f2c3cf825e80ab026403780bd04122b4c45481d3155202bc235855700da027c083807f10aa0154047905c813f053403780bb017a048c08c81d3028e0c94569833d065617f43b086d907da0ef408a882901ba03ec43f4099913a2b42037c6a71596028c04f836115aa2aa40378a650676263c00b837d01322a12037c09f01462b543538acb0c0e0c941b0811903a603bc542815715a60cac0c985e7099e01ba077c10d15a502662ba80988147028c24c811903a6064c043803b2179028e08c81d30146021c4c78ad315520cdc2ab832b1fd224ec187800081472b1404f8361099e139c56a8acb0c0e025c1be8a8502a22b5408c8ad3065642a42f280310ede1da43ae86d1068a0b7461f409f8232449c0ac81ab03a643440cb8ab7055a126424b832b03820ae204ccad50c1a2b4c19586732152155c3b7875d0bf22b1204bc04313c5023e017809c808b01141758008811745243b6408580ee0212038c21d00e1013e22f88c0807f00fc488404d83ba07ea01dc03b002d012616f82f71d090006018800105ba075a01dc049007a242c0a6813b028a00ec23985bb0b6a160c17881d7009e19140f34049865200f4485814d0276051401d8473015e16ec2c187f90306013c178403da33e012409d803b007a01340aa82b7016e1dd405286cc809b00f402484d5028204ec0a2803b009a0bc4010827b04fe009410f835d225e4294008809104e61b32026c13b028a00ec07c40498276051401d8213233e04ec0a2802b007600843fe82ff079d00ee01d804d016e055201dc097091a05140a6809f0116013401d80490932093c262808f0c8a15bc2a74097828a022c026849d0932010401d80f68117013404584730b6a0514235801100a9022e00b8473028a013404b809d090a053409d849d0b06063401d804909320ddc4b1808b11ea0de41cf404d83de123424c88550262050437e849d01de0134033c083121a1612026c2030041012604e8025029a160c029818d0932178409583291fbd00ee26a8011225d009648b8049066100462bb80110b16100c01280790916125c24f800b007642f4842887b099100ee2ce85b90b8e10f2012c5770022100c8cf802503a2027c09d84c0804b15dc0088403047a0094218813f0e8a05640b1804c804b15dc2c5919f029a063409d8141047a16742d686d7007602740338099115a14640d383290049019e149859d002215dc2c58403233e05340c6813b028208f436b809d00760a04033816313a604fc19484350e95019e1b0809d027605340c6804d12c6133c10c404d813a1c2403380a280230044049804c811708f4033c0670b1605340c6809d011623d438486830cc6068c02482ab053504162a681690b7610f2067c9b9002e022e04588f9020a26040a589c106da1974067885c820b10dc4e0865d011623e43dd825113261d341ba885d214a42bc4d881ad0376036406a84510fce0c9408d81471356019c0d140cf908a26aa045c01711ce04dc4e087bb10ba264c4d5808b0b3e056c33d81d30652456c0928113019e2604069810513a5033e4d584dd019d056e4c98373138104de42e845d135504b632e8452824f175c09f410f8b7e19f200fc01f1db5042e10485c9118103de0d9802081cb036c21a80e507a903c6220845714c61192076c59f0b3a3102071c04313ea27dc4f889dd036227b2066c67b004102c624b819680df196c058862480b71104037405580b60152064c09f102d030645f883d1172227c45e85dd039502fe45e8af905762ab205bc145016e034401f803b002e0a44222913b029a0634010846b098d02de00b859f088a1612059c3ad02de00aa017c513005d02a6078917a80e722f445f88b9113e141441e406f88ae125c245800b00e6020c037407380e6127c24b90db032e) (ReplayFast.packedGroup 6 0x1e42da89cf01ce0ebc00787e10121003e6dd8fd1084210b47e483af045e07c2006c497001e467c86d800700b6004c67e9067091600fc00c800d002a37f46ca82271b85006667e801a8027003c8cf90db20ce122c446400f8026003c8cf849f0042001c24b801f1e421bd400c401f800e00a417b8f57003e3d62014c0071d2a3a4c00fc2310031003e8cf8007001e007c67e805b103d007e00386f5001d00760038244801f467c0108007001e0014122801380b6127c0038cfd01f1003e24b805b001e001c0098fe519fa3f7a009c49f0149003e24f8007003a125c0078012803b08a42a8919f003700840038019848a0012009cfe705e600c2007c2ff05ea00aa006c0491071002e1288794800f002c006833b0232003c00e80070016186c63d85e1001a16a40e98157023a05140af400f800e1b8c0094007802600740068077000e436c13e90a50122003c0198145006d003e00e80070b3a002c2dd816104fa42940488119003a16ec13f90db029a003403b82e101ea05143df815f0a9a2062003c007003a003c0058583050202543104007801e001c005814d001a037408c813301620062007c14504f64294005837d003a003c2dd859d000e00340af81c306761a9c418400f801a0cec00e800d0016003c00d91b102be039409781fc8037002c00e81d30b3a1a9c0e440198232030c0fe8046801f01640259166800f0064007801d001a001c0af80650036419c006801d00ee00cc071401b88d6001c006801d0032057c0fb859d02e1001e00c800b003a160c00d801d001a001c50980db007a048200dc01d001a0064032815e8033006c00c814d00460032009c0290039002e09e8013003a007c0068325015a00940a2800b08b2115445488e510821664471400b803e00740068325015a00940b68077001600cc0f7815e8017122c005808301c20172012c8d9012201d432c80c102f6009428e802d155a2aa40fc8aae805b0e743708737005a11741e5402d95ee03fc57a4025924624c422e8892802700742dd801f0b6a05840a6800d00ee0cec012846b0026129c0b2814503321efc0168091006e0a82016c1f52275004e00f801d0b7611ac006833b0b6a058403b919f20ce002c0a18013018e03741c0802c8027004c0878090804b125c006801d003e160c03b81450266050c2358489037a246c401845b012207fc01a401f828a0074006815f003e00942da817108d5009619d800c803f0074006801f028a01dc06280e2803f003400e919f093e419c30d815f00262f441c385e105c1007605a858c801b007400688c5002d00760068353002d003600b8145003a0094006813d0b7602bc0b0804f0679003609e83250072008401285bb0b0602bc19e816108d600740a2801f001a069c3d4805302710096012801d803a159a01cc01708ae00e400ec145003900e622b8441004900d6213830b096e00842dd846b086600e451881c5008a160407080350c1e153404e4045897e07bc07e4039861611ac25b842d0b6a16ec01085ad077615242c084e90932126c2448803095e07bc1cc80090e52027403c8507064a1c8436381730e120b0419d8045104604a44178fa91f4e3d740388db6806b11a4070815f0a9a183a014c145000d00960288055000e0084012820b0122045422a8d6f000a002c01a402580a201540038025013a082c30f8038804b014402a80070b3a008409e83250c8e009400f800d02860d8401481a7141e274a02ac14500a300ec02a849f0042230402d849d000a125c028405580be01e40a687bf0a9a00cc02a85bd0b5a0ccc010809122ce1f84232805708e9017e03c8583029a1454506805f0066187c8318063009a0964164827b03fe0c2a02fc8c10da5015603c859f0a8e00e60198090806b00cc24b805c80530d8c49a400d800a005c2108325001a26ec4c78859022a073406e90ed0e21003600283251126213c4ca80550cba001442781cf07961cc4385869f21d6181459787b711e20a7442281a3014205dc20e80f300d601a4006401f802e02444d18985133a037487688ed0cf50076003859d004216e403b81d12192081c01c801f2276050c0e480910976097c0028080800f11940108007003e01dc10385b92192074409e83251066001408084990afa0074419801700420d8413f880112a60d740f680a905fe037a00fc0770b72432424b805b020220cc002400788d6119409e85ad003e02442cf90d9000e038c04887e1050600846b780e9006a0d740f68b310052383a01ac091008600d402bc09104fe44343a490011fde3cb40ec8ff8806b0f5c2c3805f03424442014c0e900860c4c1ae86b70f662cc43d683d71cd9001e3238043027a436c833800b093a125c2458029006a223400390490f8a032a003c04305fe1bec713844f000d00d67488edb1dd61d9c6bd401f88d6119409e803521b6419c005849d091605f411c824b08f6005417f801e806b11ac232802100660f5c04e80350e9e057c002403588d600cc1eb809d022e0ef409e803508ca0c94267849902da080408a80cf029e1cbc387866105fa2ef2025c1d3087615dc82e804b07a9014e235843303a605340f78322807b06d488a402f805e04a2019c021007a182c3668033060a04ec02980a5091a12640d98067110d014e3058093036612640528304807b182c02b8145060a)) (q (ReplayFast.packedGroup 5 0x4ec03e80230012002c29482150fb5002e00a859d0026001421f814d000e00440db803b0b7606ec005804104fe058400f83668017002400a859d0026001421f80d7029a001c00885b9036e00ec011807d027616ec0d680db037606040c881eb0016007c4e980a7005e12e4084400b800e08f409a837f0016199a004c0150b3a004c002843f01ae053400380110b72003400081b70076008c09d80211442003c24c916f1006116c0ff800911020bdc15c400f802a00442ce8013000a10fc06b8007029a16e40068001036e288401d8023027600842dd8019001e05740b080e120460bdc76a4005802e001c04d8004802f001c00885b9002a05342bb8431000a0c1c03d8126800b00ec00a8011086215dc2dc8013000e003400080211182001400b84bd02a6004c00885b90002003400384ab075e0bcc3fd4011802a004c0038a6300360214008401b8002004c00680328033066c00c83db07a2103c73740198336106420683db1cd5005e05c8bc707d2294a00ac001001a005c2358007002632f400a860a802f11ac8cf8013000200cc03b803a802707bc00b803b00ee004a00bc01700ee007200bc007022e187c00680788017202c1bf4001800e002c0488025003202dc00580250032000404e801701221de412382510d421d140dd82b2800302440058025002e00643bc82510e8a03240dd8089121604ec04582cf0001006600580250666002c012803b0016009404886d30032013408c81d3217a0184085401980e60ad44068aac801702fc005802714b6227c5548185039e17a4557400b80160aec05f8afb0c7e2bba005c0bf066a19a430e8091003222fc1b9802901a6002c00d88b702224252014c007017e187400c88bf2272276c1be85990035006600c8027856e0244013881718b5009e19d82b6804b038c048800700ee316c1938025004200a40138756804b008404880c7221a16ec1be802480531194898801908ba1d5a013c3270e9200a4066802714f500a65e08aae804f296c0868aac803f001c2c1831b0bda0c8200cc889117a225408688be80130e040ff8008801b1274006401581924612009c0070479003e1a8839f0aee25cc00a8013001e110c2544015873e15dc2c280130136004c1cf8351002a003c15b85ad00f2273c00c40158b720ada009c39f00260d4400a8472803724cc41e82bb124500561a885b90b5a0e7c21680150033006420c8e1d1c9e076472b40199e423f5c0ec8fe4802b0d4409d839f0aee024c20185bb086210bc0a68015002205943df810502c2130200ac13b1c9a3f3c01d80870276010c0594013812644ba007c39f06a239346dd80272212) (ReplayFast.packedGroup 2 0x1847300020024003800d000a08f40f780328013000c2b380010012002c00681170065002e00184728013000c0aa4005902e000e003800d000a01dc01d8002800b0014220801a800b00542ce8013000a10fc06d80d7035a053400381b70076))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24013 : (runProg 6 (evenMask 217) (s24013,get4 s24013 0) p24013).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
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
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h26 h72 h76 h82 h88 h90 h96 h100 h102 h106 h108 h114 h118 h126
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u76 Z2272 76) 106) 108)
  have u112 := (R u108 (R u106 (R u76 Z2281 76) 106) 108)
  have u124 := (R u108 (R u106 (R u76 Z2284 76) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s24013 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4545 u96 96) u124 124),Z7715,(R u1 Z3 1)⟩,⟨Z965,(R (R Z5389 u102 102) u126 126),Z965,Z965⟩,⟨(R Z1920 u102 102),(R Z6182 u82 82),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z3097 u44 44),Z6880,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z194,(R Z4810 u72 72),Z194,Z194⟩,⟨(R (R Z1123 u82 82) u88 88),(R (R Z5657 u96 96) u107 107),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R u106 Z2115 106),Z6420,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3351,Z7033,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z440 65),(R Z5079 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1341,(R (R Z5794 u102 102) u124 124),Z1341,Z1341⟩,⟨Z2478,Z6580,Z2478,Z2478⟩,⟨Z3665,(R Z7190 u82 82),Z3665,Z3665⟩⟩,⟨⟨Z708,(R Z5256 u124 124),Z708,Z708⟩,⟨(R (R (R Z1549 u90 90) u96 96) u126 126),(R Z6035 u82 82),(R (R (R Z1549 u90 90) u96 96) u126 126),(R (R (R Z1549 u90 90) u96 96) u126 126)⟩,⟨(R u113 Z2745 113),Z6747,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨(R Z3980 u72 72),Z7433,(R Z3980 u72 72),(R Z3980 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4636 u112 112),Z7763,(R u65 Z32 65)⟩,⟨(R u24 Z982 24),(R Z5456 u96 96),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1977,(R Z6206 u82 82),Z1977,Z1977⟩,⟨(R Z3198 u54 54),(R Z6907 u82 82),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z256,(R (R (R Z4850 u72 72) u96 96) u102 102),Z256,Z256⟩,⟨(R u24 Z1189 24),(R (R (R Z5708 u96 96) u100 100) u102 102),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6462,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3456,Z7074,Z3456,Z3456⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z5137 u126 126),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1392,(R (R (R Z5858 u107 107) u112 112) u124 124),Z1392,Z1392⟩,⟨(R (R u113 Z2540 113) u114 114),Z6626,(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,⟨Z3706,(R Z7234 u82 82),Z3706,Z3706⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5275 u100 100) u124 124),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6076,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2846 127),Z6770,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨(R Z4040 u72 72),Z7567,(R Z4040 u72 72),(R Z4040 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4764 u72 72) u112 112),Z7812,(R u65 Z66 65)⟩,⟨(R Z1020 u82 82),(R (R Z5480 u102 102) u126 126),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2030,Z6246,Z2030,Z2030⟩,⟨(R u127 Z3251 127),Z6937,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z4868 u72 72) u102 102),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u24 Z1208 24),(R (R Z5730 u96 96) u124 124),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2338,Z6507,Z2338,Z2338⟩,⟨Z3525,Z7117,Z3525,Z3525⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R (R Z5163 u102 102) u124 124),(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨Z1468,(R Z5962 u82 82),Z1468,Z1468⟩,⟨(R u113 Z2623 113),Z6671,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3774,(R Z7262 u82 82),Z3774,Z3774⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5312 u124 124) u126 126),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1772,Z6112,Z1772,Z1772⟩,⟨(R u49 Z2920 49),Z6822,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z4254,Z7635,Z4254,Z4254⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4784 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1074,(R (R Z5602 u96 96) u107 107),Z1074,Z1074⟩,⟨Z2047,Z6306,Z2047,Z2047⟩,⟨(R u63 Z3269 63),Z6991,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z354,(R (R Z4898 u72 72) u112 112),Z354,Z354⟩,⟨(R u26 Z1293 26),(R (R Z5756 u100 100) u102 102),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2364,Z6546,Z2364,Z2364⟩,⟨Z3618,Z7146,Z3618,Z3618⟩⟩,⟨⟨(R u79 Z659 79),(R Z5212 u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1500,Z6002,Z1500,Z1500⟩,⟨(R (R (R Z2694 u100 100) u114 114) u124 124),Z6724,(R (R (R Z2694 u100 100) u114 114) u124 124),(R (R (R Z2694 u100 100) u114 114) u124 124)⟩,⟨Z3863,Z7332,Z3863,Z3863⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5367 u96 96) u107 107),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1825,Z6142,Z1825,Z1825⟩,⟨(R (R (R (R Z3013 u90 90) u114 114) u124 124) u126 126),Z6845,(R (R (R (R Z3013 u90 90) u114 114) u124 124) u126 126),(R (R (R (R Z3013 u90 90) u114 114) u124 124) u126 126)⟩,⟨(R Z4368 u126 126),Z7670,(R Z4368 u126 126),(R Z4368 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4550 u96 96) u126 126),Z7729,(R u1 Z9 1)⟩,⟨Z970,(R Z5411 u126 126),Z970,Z970⟩,⟨Z1926,(R Z6188 u82 82),Z1926,Z1926⟩,⟨(R u63 Z3128 63),Z6889,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4828 u72 72) u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1174,(R (R Z5661 u96 96) u124 124),Z1174,Z1174⟩,⟨(R u108 (R u106 Z2163 106) 108),Z6436,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨Z3357,(R Z7042 u82 82),Z3357,Z3357⟩⟩,⟨⟨Z455,(R Z5087 u126 126),Z455,Z455⟩,⟨Z1366,(R (R Z5809 u102 102) u124 124),Z1366,Z1366⟩,⟨(R u49 Z2511 49),Z6591,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3671,(R Z7195 u82 82),Z3671,Z3671⟩⟩,⟨⟨Z714,(R Z5260 u96 96),Z714,Z714⟩,⟨Z1553,Z6050,Z1553,Z1553⟩,⟨(R u118 (R (R Z2802 u102 102) u114 114) 118),(R Z6752 u82 82),(R u118 (R (R Z2802 u102 102) u114 114) 118),(R u118 (R (R Z2802 u102 102) u114 114) 118)⟩,⟨(R Z3992 u72 72),Z7437,(R Z3992 u72 72),(R Z3992 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4692 u107 107) u126 126),Z7772,(R u1 Z37 1)⟩,⟨Z986,(R (R Z5463 u96 96) u126 126),Z986,Z986⟩,⟨Z2002,(R Z6212 u82 82),Z2002,Z2002⟩,⟨(R Z3203 u54 54),(R Z6911 u82 82),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z262,(R (R (R Z4855 u72 72) u96 96) u112 112),Z262,Z262⟩,⟨(R u24 Z1193 24),(R (R (R Z5713 u96 96) u100 100) u112 112),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2204,Z6471,Z2204,Z2204⟩,⟨Z3467,Z7097,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5144 u96 96) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u26 Z1396 26),Z5890,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u49 Z2549 49),Z6632,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3735,(R Z7239 u82 82),Z3735,Z3735⟩⟩,⟨⟨(R u79 Z742 79),(R Z5282 u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6088,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 Z2852 127),Z6778,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z4130,Z7585,Z4130,Z4130⟩⟩⟩,⟨⟨⟨Z88,(R Z4768 u72 72),Z7829,Z88⟩,⟨Z1039,(R (R Z5497 u107 107) u124 124),Z1039,Z1039⟩,⟨Z2034,Z6264,Z2034,Z2034⟩,⟨(R u127 Z3255 127),Z6970,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R (R Z4873 u72 72) u102 102),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1274,(R (R (R Z5742 u96 96) u107 107) u126 126),Z1274,Z1274⟩,⟨Z2344,Z6530,Z2344,Z2344⟩,⟨Z3572,Z7121,Z3572,Z3572⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z5189 u112 112) u126 126),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1478,Z5978,Z1478,Z1478⟩,⟨(R u113 Z2634 113),Z6692,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3823,(R Z7271 u82 82),Z3823,Z3823⟩⟩,⟨⟨(R u15 Z761 15),(R Z5317 u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1788,Z6122,Z1788,Z1788⟩,⟨(R u113 Z2943 113),Z6828,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨(R Z4326 u96 96),Z7643,(R Z4326 u96 96),(R Z4326 u96 96)⟩⟩⟩,⟨⟨⟨Z148,(R (R Z4793 u72 72) u107 107),Z148,Z148⟩,⟨(R u24 Z1078 24),(R (R Z5606 u96 96) u124 124),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),Z6327,(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨(R u63 Z3273 63),Z6998,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z366,(R (R Z4902 u72 72) u126 126),Z366,Z366⟩,⟨(R u26 Z1297 26),(R (R (R Z5760 u100 100) u102 102) u126 126),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R (R (R Z2398 u102 102) u112 112) u126 126),Z6556,(R (R (R Z2398 u102 102) u112 112) u126 126),(R (R (R Z2398 u102 102) u112 112) u126 126)⟩,⟨Z3633,Z7154,Z3633,Z3633⟩⟩,⟨⟨Z680,Z5219,Z680,Z680⟩,⟨(R u26 Z1506 26),Z6008,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2700,(R Z6731 u82 82),Z2700,Z2700⟩,⟨Z3873,Z7342,Z3873,Z3873⟩⟩,⟨⟨Z936,(R (R Z5372 u96 96) u126 126),Z936,Z936⟩,⟨Z1834,Z6148,Z1834,Z1834⟩,⟨(R u63 Z3037 63),Z6852,(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨(R Z4468 u126 126),Z7686,(R Z4468 u126 126),(R Z4468 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4568 u100 100) u107 107),Z7738,(R u65 Z20 65)⟩,⟨Z974,(R Z5441 u124 124),Z974,Z974⟩,⟨Z1933,(R Z6195 u82 82),Z1933,Z1933⟩,⟨(R u127 Z3163 127),Z6895,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4836 u72 72) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1180 u88 88),(R (R Z5670 u100 100) u124 124),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u106 Z2167 106),Z6450,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3376,(R Z7046 u82 82),Z3376,Z3376⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z5099,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1371,(R (R (R Z5813 u102 102) u112 112) u126 126),Z1371,Z1371⟩,⟨(R u49 Z2524 49),Z6602,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3683,(R Z7217 u82 82),Z3683,Z3683⟩⟩,⟨⟨Z718,(R Z5265 u96 96),Z718,Z718⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6056,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 Z2814 63),(R Z6756 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨(R (R Z4008 u72 72) u96 96),Z7446,(R (R Z4008 u72 72) u96 96),(R (R Z4008 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4728 u126 126),Z7781,(R u1 Z41 1)⟩,⟨Z990,(R Z5470 u100 100),Z990,Z990⟩,⟨Z2007,(R Z6222 u82 82),Z2007,Z2007⟩,⟨(R u63 Z3237 63),Z6920,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z269,(R (R (R Z4859 u72 72) u100 100) u102 102),Z269,Z269⟩,⟨(R u24 Z1197 24),(R (R Z5717 u96 96) u102 102),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2300,Z6482,Z2300,Z2300⟩,⟨Z3493,Z7106,Z3493,Z3493⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R (R Z5153 u100 100) u112 112),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1403,Z5930,Z1403,Z1403⟩,⟨(R u49 Z2595 49),Z6643,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3759,(R Z7245 u82 82),Z3759,Z3759⟩⟩,⟨⟨(R u79 Z746 79),(R Z5290 u124 124),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1712,Z6100,Z1712,Z1712⟩,⟨(R Z2880 u54 54),Z6786,(R Z2880 u54 54),(R Z2880 u54 54)⟩,⟨(R Z4188 u126 126),Z7611,(R Z4188 u126 126),(R Z4188 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4774 u72 72) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1051,(R Z5506 u124 124),Z1051,Z1051⟩,⟨Z2039,Z6279,Z2039,Z2039⟩,⟨(R u127 Z3259 127),Z6974,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4881 u72 72) u124 124),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1283 u90 90),(R (R Z5747 u96 96) u112 112),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2350,Z6535,Z2350,Z2350⟩,⟨Z3589,Z7128,Z3589,Z3589⟩⟩,⟨⟨(R u15 Z634 15),(R Z5198 u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1482,Z5990,Z1482,Z1482⟩,⟨Z2647,Z6707,Z2647,Z2647⟩,⟨Z3831,(R Z7277 u82 82),Z3831,Z3831⟩⟩,⟨⟨(R u15 Z768 15),(R Z5325 u124 124),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6130,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u113 Z2953 113),Z6832,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨(R Z4348 u107 107),Z7649,(R Z4348 u107 107),(R Z4348 u107 107)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4798 u72 72) u126 126),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u24 Z1087 24),(R (R Z5615 u100 100) u124 124),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u112 112),Z6402,(R (R (R Z2081 u72 72) u100 100) u112 112),(R (R (R Z2081 u72 72) u100 100) u112 112)⟩,⟨Z3318,Z7009,Z3318,Z3318⟩⟩,⟨⟨Z406,(R Z5062 u96 96),Z406,Z406⟩,⟨(R u26 Z1301 26),(R (R Z5781 u100 100) u124 124),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6566,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3642,Z7169,Z3642,Z3642⟩⟩,⟨⟨Z690,(R Z5237 u100 100),Z690,Z690⟩,⟨(R u26 Z1512 26),Z6019,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2719 49),Z6736,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3879,Z7370,Z3879,Z3879⟩⟩,⟨⟨Z948,(R (R Z5378 u100 100) u112 112),Z948,Z948⟩,⟨Z1873,Z6159,Z1873,Z1873⟩,⟨Z3073,Z6862,Z3073,Z3073⟩,⟨(R (R Z4514 u96 96) u100 100),Z7691,(R (R Z4514 u96 96) u100 100),(R (R Z4514 u96 96) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4584 u100 100) u124 124),Z7745,(R u65 Z24 65)⟩,⟨Z978,(R Z5452 u124 124),Z978,Z978⟩,⟨Z1942,(R Z6200 u82 82),Z1942,Z1942⟩,⟨(R Z3175 u126 126),(R Z6902 u82 82),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4845 u72 72) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1185 24),(R (R Z5678 u102 102) u124 124),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R u108 (R u106 Z2174 106) 108),Z6456,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨Z3397,Z7057,Z3397,Z3397⟩⟩,⟨⟨(R u106 (R u76 Z498 76) 106),(R Z5118 u102 102),(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,⟨Z1387,(R Z5830 u124 124),Z1387,Z1387⟩,⟨(R u113 Z2535 113),Z6615,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3697,(R Z7226 u82 82),Z3697,Z3697⟩⟩,⟨⟨Z723,(R Z5269 u100 100),Z723,Z723⟩,⟨(R u24 Z1617 24),Z6067,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u127 Z2834 127),(R Z6761 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨(R Z4032 u72 72),Z7461,(R Z4032 u72 72),(R Z4032 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4753 u72 72),Z7795,(R u1 Z45 1)⟩,⟨Z1016,(R (R Z5475 u102 102) u107 107),Z1016,Z1016⟩,⟨Z2024,(R Z6231 u82 82),Z2024,Z2024⟩,⟨(R u63 Z3247 63),Z6931,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z273,(R (R (R Z4864 u72 72) u100 100) u112 112),Z273,Z273⟩,⟨(R u24 Z1201 24),(R (R Z5722 u96 96) u102 102),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2327,Z6492,Z2327,Z2327⟩,⟨Z3500,Z7110,Z3500,Z3500⟩⟩,⟨⟨(R u76 Z605 76),(R Z5157 u102 102),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1412,Z5957,Z1412,Z1412⟩,⟨(R u49 Z2606 49),Z6662,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3763,(R Z7250 u82 82),Z3763,Z3763⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5308 u112 112) u124 124),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1737 u42 42),Z6106,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u118 Z2897 118),Z6817,(R u118 Z2897 118),(R u118 Z2897 118)⟩,⟨(R Z4210 u96 96),Z7629,(R Z4210 u96 96),(R Z4210 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4780 u72 72) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1064,(R Z5589 u102 102),Z1064,Z1064⟩,⟨Z2043,Z6291,Z2043,Z2043⟩,⟨Z3264,Z6981,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R Z4892 u72 72) u107 107) u124 124),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1289 26),(R (R Z5751 u96 96) u126 126),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2357,Z6540,Z2357,Z2357⟩,⟨Z3613,Z7136,Z3613,Z3613⟩⟩,⟨⟨(R u79 Z648 79),(R Z5206 u124 124),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1495,Z5995,Z1495,Z1495⟩,⟨Z2669,Z6715,Z2669,Z2669⟩,⟨Z3858,(R Z7291 u82 82),Z3858,Z3858⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5352 u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1819,Z6135,Z1819,Z1819⟩,⟨Z2961,Z6838,Z2961,Z2961⟩,⟨Z4360,Z7657,Z4360,Z4360⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R Z4803 u72 72) u100 100),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1110,(R (R Z5648 u112 112) u124 124),Z1110,Z1110⟩,⟨(R Z2105 u42 42),Z6412,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3324,Z7019,Z3324,Z3324⟩⟩,⟨⟨(R u1 Z421 1),(R Z5071 u124 124),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u26 Z1305 26),(R (R Z5786 u100 100) u124 124),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2469,Z6575,Z2469,Z2469⟩,⟨Z3656,(R Z7178 u82 82),Z3656,Z3656⟩⟩,⟨⟨Z702,(R Z5247 u96 96),Z702,Z702⟩,⟨(R u26 Z1518 26),Z6030,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6740,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3883,Z7412,Z3883,Z3883⟩⟩,⟨⟨Z952,(R Z5382 u102 102),Z952,Z952⟩,⟨Z1897,(R Z6170 u82 82),Z1897,Z1897⟩,⟨(R Z3092 u44 44),Z6868,(R Z3092 u44 44),(R Z3092 u44 44)⟩,⟨(R Z4536 u96 96),Z7698,(R Z4536 u96 96),(R Z4536 u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4546 u96 96) u124 124),Z7717,(R u1 Z4 1)⟩,⟨Z966,(R Z5393 u112 112),Z966,Z966⟩,⟨(R Z1922 u102 102),(R Z6184 u82 82),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z3124,Z6882,Z3124,Z3124⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4811 u72 72) u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1129,(R Z5658 u96 96),Z1129,Z1129⟩,⟨(R u106 Z2116 106),Z6422,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3352,Z7035,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z446 65),Z5083,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1343,(R (R Z5802 u102 102) u107 107),Z1343,Z1343⟩,⟨(R Z2479 u44 44),Z6586,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3666,(R Z7191 u82 82),Z3666,Z3666⟩⟩,⟨⟨Z711,(R Z5257 u126 126),Z711,Z711⟩,⟨(R (R Z1550 u96 96) u126 126),(R Z6036 u82 82),(R (R Z1550 u96 96) u126 126),(R (R Z1550 u96 96) u126 126)⟩,⟨(R u118 Z2783 118),(R Z6748 u82 82),(R u118 Z2783 118),(R u118 Z2783 118)⟩,⟨(R Z3982 u72 72),Z7434,(R Z3982 u72 72),(R Z3982 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4644 u124 124),Z7765,(R u65 Z34 65)⟩,⟨(R u24 Z983 24),(R (R Z5460 u96 96) u112 112),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z1978,(R Z6207 u82 82),Z1978,Z1978⟩,⟨(R Z3199 u54 54),(R Z6908 u82 82),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z257,(R (R Z4851 u72 72) u96 96),Z257,Z257⟩,⟨(R u24 Z1190 24),(R (R Z5709 u96 96) u100 100),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u106 Z2181 106),Z6463,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3458,Z7081,Z3458,Z3458⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z5138 u96 96) u100 100),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1393,(R (R (R Z5859 u107 107) u112 112) u126 126),Z1393,Z1393⟩,⟨(R u49 Z2543 49),Z6627,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3719,(R Z7235 u82 82),Z3719,Z3719⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5276 u100 100) u126 126),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6079,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2847 127),Z6772,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨(R (R Z4042 u72 72) u124 124),Z7571,(R (R Z4042 u72 72) u124 124),(R (R Z4042 u72 72) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4765 u72 72),Z7820,(R u65 Z68 65)⟩,⟨(R Z1021 u88 88),(R Z5484 u112 112),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2031,Z6248,Z2031,Z2031⟩,⟨(R u127 Z3252 127),Z6939,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R (R Z4870 u72 72) u102 102) u107 107),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1235,(R (R Z5731 u96 96) u126 126),Z1235,Z1235⟩,⟨Z2341,Z6512,Z2341,Z2341⟩,⟨Z3547,Z7118,Z3547,Z3547⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R (R Z5164 u102 102) u126 126),(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨Z1469,(R Z5963 u82 82),Z1469,Z1469⟩,⟨(R u113 Z2624 113),Z6672,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3793,(R Z7264 u82 82),Z3793,Z3793⟩⟩,⟨⟨(R u79 Z755 79),Z5314,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1785,Z6118,Z1785,Z1785⟩,⟨(R u49 Z2921 49),Z6823,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨(R Z4270 u96 96),Z7636,(R Z4270 u96 96),(R Z4270 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4788 u72 72) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1075,(R Z5603 u96 96),Z1075,Z1075⟩,⟨Z2048,Z6310,Z2048,Z2048⟩,⟨(R u63 Z3270 63),Z6993,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u24 Z359 24),(R (R (R Z4899 u72 72) u112 112) u124 124),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u26 Z1294 26),(R (R (R Z5757 u100 100) u102 102) u112 112),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2368,Z6547,Z2368,Z2368⟩,⟨Z3619,Z7149,Z3619,Z3619⟩⟩,⟨⟨(R u79 Z660 79),(R Z5213 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u26 Z1501 26),Z6003,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R (R Z2696 u100 100) u114 114),Z6727,(R (R Z2696 u100 100) u114 114),(R (R Z2696 u100 100) u114 114)⟩,⟨Z3864,Z7336,Z3864,Z3864⟩⟩,⟨⟨Z887,(R (R Z5369 u96 96) u112 112),Z887,Z887⟩,⟨Z1828,Z6143,Z1828,Z1828⟩,⟨Z3018,Z6847,Z3018,Z3018⟩,⟨(R Z4426 u96 96),Z7672,(R Z4426 u96 96),(R Z4426 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4552 u96 96) u126 126),Z7731,(R u1 Z12 1)⟩,⟨(R u24 Z971 24),(R Z5432 u96 96),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1928,(R Z6190 u82 82),Z1928,Z1928⟩,⟨(R u63 Z3138 63),Z6890,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4829 u72 72) u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1176 u88 88),(R (R Z5662 u96 96) u126 126),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6438,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3359,(R Z7043 u82 82),Z3359,Z3359⟩⟩,⟨⟨Z459,(R Z5093 u102 102),Z459,Z459⟩,⟨Z1367,(R (R Z5810 u102 102) u126 126),Z1367,Z1367⟩,⟨(R u49 Z2514 49),Z6598,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3672,(R Z7199 u82 82),Z3672,Z3672⟩⟩,⟨⟨Z715,(R (R Z5262 u96 96) u107 107),Z715,Z715⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6052,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R u118 (R (R Z2804 u102 102) u114 114) 118) u126 126),(R Z6753 u82 82),(R (R u118 (R (R Z2804 u102 102) u114 114) 118) u126 126),(R (R u118 (R (R Z2804 u102 102) u114 114) 118) u126 126)⟩,⟨(R Z3998 u72 72),Z7441,(R Z3998 u72 72),(R Z3998 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4714 u112 112) u124 124),Z7776,(R u1 Z38 1)⟩,⟨(R u24 Z987 24),(R (R Z5464 u100 100) u102 102),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2003,(R Z6218 u82 82),Z2003,Z2003⟩,⟨(R u63 Z3233 63),(R Z6913 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z263,(R (R Z4856 u72 72) u96 96),Z263,Z263⟩,⟨(R u24 Z1194 24),(R (R Z5714 u96 96) u100 100),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R Z2212 u44 44),Z6472,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3488,Z7098,Z3488,Z3488⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z5146 u96 96) u124 124),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u26 Z1398 26),Z5914,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u49 Z2550 49),Z6638,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3745,(R Z7240 u82 82),Z3745,Z3745⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5283 u102 102) u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6091,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2855,Z6782,Z2855,Z2855⟩,⟨(R Z4146 u96 96),Z7587,(R Z4146 u96 96),(R Z4146 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4769 u72 72),Z7831,(R u1 Z89 1)⟩,⟨Z1044,(R Z5503 u112 112),Z1044,Z1044⟩,⟨Z2035,Z6267,Z2035,Z2035⟩,⟨(R u127 Z3256 127),Z6971,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z300,(R (R (R Z4874 u72 72) u102 102) u124 124),Z300,Z300⟩,⟨Z1277,(R (R Z5743 u96 96) u112 112),Z1277,Z1277⟩,⟨Z2345,Z6531,Z2345,Z2345⟩,⟨Z3575,Z7124,Z3575,Z3575⟩⟩,⟨⟨(R u15 Z621 15),Z5193,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1479,Z5982,Z1479,Z1479⟩,⟨(R u113 Z2635 113),Z6699,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3828,(R Z7272 u82 82),Z3828,Z3828⟩⟩,⟨⟨(R u15 Z762 15),(R Z5318 u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1789,Z6124,Z1789,Z1789⟩,⟨(R u113 Z2946 113),Z6829,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨(R Z4328 u96 96),Z7644,(R Z4328 u96 96),(R Z4328 u96 96)⟩⟩⟩,⟨⟨⟨Z154,(R (R Z4795 u72 72) u112 112),Z154,Z154⟩,⟨(R u24 Z1079 24),(R (R Z5607 u96 96) u126 126),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R (R (R (R Z2078 u72 72) u100 100) u102 102) u112 112),Z6336,(R (R (R (R Z2078 u72 72) u100 100) u102 102) u112 112),(R (R (R (R Z2078 u72 72) u100 100) u102 102) u112 112)⟩,⟨(R u63 Z3274 63),Z7001,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u24 Z369 24),(R (R (R Z4903 u72 72) u124 124) u126 126),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u26 Z1298 26),(R (R Z5764 u100 100) u112 112),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2401,Z6558,Z2401,Z2401⟩,⟨Z3637,Z7155,Z3637,Z3637⟩⟩,⟨⟨Z686,(R Z5220 u124 124),Z686,Z686⟩,⟨(R u26 Z1507 26),Z6015,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2712 49),Z6732,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3874,Z7352,Z3874,Z3874⟩⟩,⟨⟨Z938,(R (R Z5373 u100 100) u102 102),Z938,Z938⟩,⟨Z1837,Z6155,Z1837,Z1837⟩,⟨(R u127 Z3057 127),Z6853,(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨(R Z4470 u96 96),Z7688,(R Z4470 u96 96),(R Z4470 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4576 u100 100) u112 112),Z7740,(R u65 Z21 65)⟩,⟨(R u24 Z975 24),(R Z5442 u126 126),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1935,(R Z6196 u82 82),Z1935,Z1935⟩,⟨(R u127 Z3164 127),Z6897,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4838 u72 72) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1181,(R (R Z5671 u100 100) u126 126),Z1181,Z1181⟩,⟨(R u106 Z2170 106),Z6452,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3378,(R Z7049 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u76 Z486 76),(R Z5100 u124 124),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1375,(R (R Z5814 u102 102) u124 124),Z1375,Z1375⟩,⟨(R u113 Z2530 113),Z6604,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3684,(R Z7218 u82 82),Z3684,Z3684⟩⟩,⟨⟨Z719,(R (R Z5266 u96 96) u124 124),Z719,Z719⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6062,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 Z2820 63),(R Z6757 u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨(R (R Z4010 u72 72) u100 100),Z7450,(R (R Z4010 u72 72) u100 100),(R (R Z4010 u72 72) u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4732 u124 124) u126 126),Z7784,(R u1 Z42 1)⟩,⟨Z1004,(R (R Z5471 u100 100) u124 124),Z1004,Z1004⟩,⟨Z2010,(R Z6223 u82 82),Z2010,Z2010⟩,⟨(R u63 Z3239 63),Z6922,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z270,(R (R Z4860 u72 72) u100 100),Z270,Z270⟩,⟨(R u24 Z1198 24),(R (R (R Z5719 u96 96) u102 102) u107 107),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2302,Z6483,Z2302,Z2302⟩,⟨Z3495,Z7107,Z3495,Z3495⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R Z5154 u100 100),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨(R u26 Z1405 26),Z5954,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u49 Z2596 49),Z6651,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3760,(R Z7247 u82 82),Z3760,Z3760⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5299 u107 107) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1734 u42 42),(R Z6102 u82 82),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u118 Z2886 118),Z6790,(R u118 Z2886 118),(R u118 Z2886 118)⟩,⟨Z4190,Z7614,Z4190,Z4190⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4775 u72 72) u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1052,(R Z5507 u126 126),Z1052,Z1052⟩,⟨Z2040,Z6280,Z2040,Z2040⟩,⟨(R u127 Z3260 127),Z6975,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4882 u72 72) u126 126),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1285 u90 90),(R (R (R Z5748 u96 96) u112 112) u124 124),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2351,Z6536,Z2351,Z2351⟩,⟨Z3591,Z7130,Z3591,Z3591⟩⟩,⟨⟨(R u79 Z645 79),(R Z5199 u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1490,Z5991,Z1490,Z1490⟩,⟨Z2656,Z6708,Z2656,Z2656⟩,⟨Z3843,(R Z7279 u82 82),Z3843,Z3843⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5341 u96 96),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1814 u100 100),Z6131,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2955 113),Z6833,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z4350,Z7651,Z4350,Z4350⟩⟩⟩,⟨⟨⟨Z164,(R Z4800 u72 72),Z164,Z164⟩,⟨(R u24 Z1088 24),(R (R Z5621 u102 102) u112 112),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R (R (R (R Z2082 u72 72) u100 100) u102 102) u112 112),Z6406,(R (R (R (R Z2082 u72 72) u100 100) u102 102) u112 112),(R (R (R (R Z2082 u72 72) u100 100) u102 102) u112 112)⟩,⟨Z3319,Z7012,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z411 1),(R Z5063 u100 100),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u26 Z1302 26),(R (R Z5783 u100 100) u112 112),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6567,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3644,Z7171,Z3644,Z3644⟩⟩,⟨⟨Z691,(R Z5238 u102 102),Z691,Z691⟩,⟨(R u26 Z1513 26),Z6026,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6737,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3880,Z7392,Z3880,Z3880⟩⟩,⟨⟨Z949,(R Z5379 u100 100),Z949,Z949⟩,⟨Z1892,Z6160,Z1892,Z1892⟩,⟨Z3080,Z6863,Z3080,Z3080⟩,⟨(R (R Z4520 u96 96) u102 102),Z7693,(R (R Z4520 u96 96) u102 102),(R (R Z4520 u96 96) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4588 u100 100) u126 126),Z7750,(R u65 Z25 65)⟩,⟨Z979,(R Z5453 u126 126),Z979,Z979⟩,⟨(R Z1945 u54 54),(R Z6202 u82 82),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z3183,(R Z6904 u82 82),Z3183,Z3183⟩⟩,⟨⟨Z247,(R Z4846 u72 72),Z247,Z247⟩,⟨(R u24 Z1186 24),(R (R Z5679 u102 102) u126 126),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6458,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z3417,Z7060,Z3417,Z3417⟩⟩,⟨⟨(R u106 (R u76 Z500 76) 106),(R Z5125 u124 124),(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,⟨Z1388,(R (R Z5833 u112 112) u124 124),Z1388,Z1388⟩,⟨(R u113 Z2536 113),Z6616,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3699,(R Z7227 u82 82),Z3699,Z3699⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5271 u100 100) u107 107),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u24 Z1624 24),Z6071,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u127 Z2837 127),(R Z6763 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨(R (R Z4034 u72 72) u112 112),Z7467,(R (R Z4034 u72 72) u112 112),(R (R Z4034 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4757 u72 72) u96 96),Z7799,(R u65 Z62 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z5477 u102 102) u112 112),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2027,(R Z6232 u82 82),Z2027,Z2027⟩,⟨(R u127 Z3248 127),Z6934,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z281,(R (R Z4865 u72 72) u100 100),Z281,Z281⟩,⟨(R u24 Z1202 24),(R (R (R Z5723 u96 96) u102 102) u124 124),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2329,Z6494,Z2329,Z2329⟩,⟨Z3517,Z7111,Z3517,Z3517⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R (R Z5159 u102 102) u107 107),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨(R u76 Z1428 76),Z5958,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u49 Z2610 49),Z6663,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3764,(R Z7254 u82 82),Z3764,Z3764⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5309 u112 112) u126 126),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),Z6107,(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨(R u118 Z2899 118),Z6819,(R u118 Z2899 118),(R u118 Z2899 118)⟩,⟨(R Z4246 u124 124),Z7631,(R Z4246 u124 124),(R Z4246 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4781 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1070,(R (R Z5598 u96 96) u100 100),Z1070,Z1070⟩,⟨Z2044,Z6292,Z2044,Z2044⟩,⟨(R u63 Z3265 63),Z6982,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4893 u72 72) u107 107) u126 126),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1290 26),(R (R (R Z5752 u96 96) u124 124) u126 126),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2358,Z6542,Z2358,Z2358⟩,⟨Z3614,Z7138,Z3614,Z3614⟩⟩,⟨⟨(R u79 Z656 79),(R Z5207 u126 126),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1496,Z5996,Z1496,Z1496⟩,⟨Z2670,Z6716,Z2670,Z2670⟩,⟨Z3859,Z7320,Z3859,Z3859⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5362 u126 126),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1821,Z6136,Z1821,Z1821⟩,⟨Z2965,Z6839,Z2965,Z2965⟩,⟨(R Z4362 u124 124),Z7660,(R Z4362 u124 124),(R Z4362 u124 124)⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R Z4804 u72 72) u102 102),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u118 Z1111 118),(R (R Z5653 u96 96) u100 100),(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨(R Z2107 u42 42),Z6414,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3325,Z7021,Z3325,Z3325⟩⟩,⟨⟨(R u1 Z424 1),(R Z5072 u126 126),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u26 Z1306 26),(R (R Z5787 u100 100) u126 126),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R Z2475 u44 44),Z6576,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3658,(R Z7181 u82 82),Z3658,Z3658⟩⟩,⟨⟨Z705,(R Z5248 u100 100),Z705,Z705⟩,⟨(R u26 Z1519 26),Z6031,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2738 113),Z6741,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3885,Z7422,Z3885,Z3885⟩⟩,⟨⟨Z960,(R Z5385 u102 102),Z960,Z960⟩,⟨Z1913,(R Z6172 u82 82),Z1913,Z1913⟩,⟨(R Z3094 u44 44),Z6870,(R Z3094 u44 44),(R Z3094 u44 44)⟩,⟨(R (R Z4538 u96 96) u112 112),Z7702,(R (R Z4538 u96 96) u112 112),(R (R Z4538 u96 96) u112 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4547 u96 96) u124 124),Z7720,(R u1 Z5 1)⟩,⟨Z967,(R (R Z5404 u107 107) u112 112),Z967,Z967⟩,⟨Z1923,(R Z6186 u82 82),Z1923,Z1923⟩,⟨(R u63 Z3126 63),(R Z6884 u82 82),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4812 u72 72) u126 126),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1130 24),(R (R Z5659 u96 96) u112 112),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u106 Z2119 106),Z6426,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3353,(R Z7040 u82 82),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z449 65),(R Z5084 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1363,(R (R (R Z5803 u102 102) u107 107) u112 112),Z1363,Z1363⟩,⟨(R u49 Z2509 49),Z6587,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3668,(R Z7192 u82 82),Z3668,Z3668⟩⟩,⟨⟨Z712,(R (R Z5258 u96 96) u100 100),Z712,Z712⟩,⟨(R (R Z1551 u90 90) u126 126),Z6039,(R (R Z1551 u90 90) u126 126),(R (R Z1551 u90 90) u126 126)⟩,⟨(R (R u118 (R (R Z2800 u102 102) u114 114) 118) u126 126),(R Z6749 u82 82),(R (R u118 (R (R Z2800 u102 102) u114 114) 118) u126 126),(R (R u118 (R (R Z2800 u102 102) u114 114) 118) u126 126)⟩,⟨(R Z3986 u72 72),Z7435,(R Z3986 u72 72),(R Z3986 u72 72)⟩⟩⟩,⟨⟨⟨Z35,(R Z4648 u126 126),Z7767,Z35⟩,⟨Z984,(R Z5461 u96 96),Z984,Z984⟩,⟨Z1999,(R Z6208 u82 82),Z1999,Z1999⟩,⟨Z3200,(R Z6909 u82 82),Z3200,Z3200⟩⟩,⟨⟨Z260,(R (R (R Z4853 u72 72) u96 96) u107 107),Z260,Z260⟩,⟨(R u24 Z1191 24),(R (R (R Z5711 u96 96) u100 100) u107 107),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u106 Z2182 106),Z6466,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3463,Z7095,Z3463,Z3463⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z5139 u96 96) u102 102),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1394,(R (R Z5865 u112 112) u126 126),Z1394,Z1394⟩,⟨(R u49 Z2544 49),Z6628,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3722,(R Z7237 u82 82),Z3722,Z3722⟩⟩,⟨⟨(R u15 Z739 15),(R Z5280 u102 102),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6080,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2849 127),Z6775,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨(R (R Z4044 u72 72) u124 124),Z7577,(R (R Z4044 u72 72) u124 124),(R (R Z4044 u72 72) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4766 u72 72) u124 124),Z7822,(R u65 Z70 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z5486 u124 124),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2032,Z6256,Z2032,Z2032⟩,⟨(R u127 Z3253 127),Z6943,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R (R Z4871 u72 72) u102 102),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u26 Z1236 26),(R (R (R Z5739 u96 96) u107 107) u112 112),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2342,Z6520,Z2342,Z2342⟩,⟨Z3550,Z7119,Z3550,Z3550⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R Z5183 u112 112),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1470,(R Z5964 u82 82),Z1470,Z1470⟩,⟨(R u113 Z2632 113),Z6690,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3794,(R Z7265 u82 82),Z3794,Z3794⟩⟩,⟨⟨(R u79 Z757 79),Z5315,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1786,Z6119,Z1786,Z1786⟩,⟨(R u49 Z2932 49),Z6825,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z4318,Z7640,Z4318,Z4318⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4789 u72 72) u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1076,(R (R Z5604 u96 96) u112 112),Z1076,Z1076⟩,⟨Z2049,Z6312,Z2049,Z2049⟩,⟨(R u63 Z3271 63),Z6994,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z364,(R (R (R Z4900 u72 72) u112 112) u126 126),Z364,Z364⟩,⟨(R u26 Z1295 26),(R (R Z5758 u100 100) u102 102),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R Z2370 u42 42),Z6548,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3620,Z7151,Z3620,Z3620⟩⟩,⟨⟨Z669,Z5217,Z669,Z669⟩,⟨Z1504,Z6004,Z1504,Z1504⟩,⟨(R (R (R Z2697 u100 100) u114 114) u124 124),Z6728,(R (R (R Z2697 u100 100) u114 114) u124 124),(R (R (R Z2697 u100 100) u114 114) u124 124)⟩,⟨Z3866,Z7339,Z3866,Z3866⟩⟩,⟨⟨Z917,(R Z5370 u96 96),Z917,Z917⟩,⟨Z1830,Z6144,Z1830,Z1830⟩,⟨(R u63 Z3024 63),Z6849,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨(R Z4462 u124 124),Z7682,(R Z4462 u124 124),(R Z4462 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4556 u100 100) u102 102),Z7734,(R u1 Z18 1)⟩,⟨Z972,(R Z5439 u112 112),Z972,Z972⟩,⟨Z1929,(R Z6192 u82 82),Z1929,Z1929⟩,⟨(R u63 Z3140 63),Z6893,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4834 u72 72) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1177 u88 88),(R (R Z5663 u100 100) u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 (R u106 Z2165 106) 108),Z6446,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z3372,(R Z7044 u82 82),Z3372,Z3372⟩⟩,⟨⟨(R u26 Z465 26),Z5094,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1369,(R (R Z5811 u102 102) u112 112),Z1369,Z1369⟩,⟨(R u49 Z2515 49),Z6599,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3675,(R Z7215 u82 82),Z3675,Z3675⟩⟩,⟨⟨Z716,(R Z5263 u96 96),Z716,Z716⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6054,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R u118 (R (R Z2805 u102 102) u114 114) 118) u126 126),(R Z6754 u82 82),(R (R u118 (R (R Z2805 u102 102) u114 114) 118) u126 126),(R (R u118 (R (R Z2805 u102 102) u114 114) 118) u126 126)⟩,⟨(R Z4002 u72 72),Z7443,(R Z4002 u72 72),(R Z4002 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4716 u112 112) u124 124),Z7778,(R u1 Z39 1)⟩,⟨(R u24 Z988 24),(R (R Z5467 u100 100) u107 107),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2004,(R Z6219 u82 82),Z2004,Z2004⟩,⟨(R u63 Z3234 63),(R Z6914 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z267,(R (R (R Z4857 u72 72) u96 96) u124 124),Z267,Z267⟩,⟨(R u24 Z1195 24),(R (R (R Z5715 u96 96) u100 100) u124 124),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R Z2214 u44 44),Z6478,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3489,Z7100,Z3489,Z3489⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R (R Z5147 u96 96) u126 126),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1399,Z5918,Z1399,Z1399⟩,⟨(R u49 Z2551 49),Z6639,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3756,(R Z7241 u82 82),Z3756,Z3756⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5284 u102 102) u126 126),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6098,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2859,Z6783,Z2859,Z2859⟩,⟨(R Z4148 u96 96),Z7596,(R Z4148 u96 96),(R Z4148 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4772 u72 72),Z7839,(R u1 Z90 1)⟩,⟨Z1046,(R (R Z5504 u112 112) u124 124),Z1046,Z1046⟩,⟨Z2036,Z6268,Z2036,Z2036⟩,⟨(R u127 Z3257 127),Z6972,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4875 u72 72) u102 102) u126 126),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1280,(R (R Z5745 u96 96) u124 124),Z1280,Z1280⟩,⟨Z2347,Z6532,Z2347,Z2347⟩,⟨Z3578,Z7125,Z3578,Z3578⟩⟩,⟨⟨(R u15 Z622 15),Z5195,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1480,Z5983,Z1480,Z1480⟩,⟨(R u113 Z2636 113),Z6700,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3829,(R Z7274 u82 82),Z3829,Z3829⟩⟩,⟨⟨(R u15 Z766 15),(R Z5323 u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1791,Z6126,Z1791,Z1791⟩,⟨(R u113 Z2947 113),Z6830,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨(R Z4334 u102 102),Z7645,(R Z4334 u102 102),(R Z4334 u102 102)⟩⟩⟩,⟨⟨⟨Z160,(R Z4796 u72 72),Z160,Z160⟩,⟨Z1081,(R (R Z5608 u100 100) u102 102),Z1081,Z1081⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),Z6346,(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨(R (R (R (R Z3316 u96 96) u112 112) u124 124) u126 126),Z7002,(R (R (R (R Z3316 u96 96) u112 112) u124 124) u126 126),(R (R (R (R Z3316 u96 96) u112 112) u124 124) u126 126)⟩⟩,⟨⟨(R u24 Z372 24),Z5058,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u26 Z1299 26),(R (R (R Z5775 u100 100) u107 107) u112 112),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6559,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3639,Z7157,Z3639,Z3639⟩⟩,⟨⟨Z688,(R Z5221 u126 126),Z688,Z688⟩,⟨Z1510,Z6016,Z1510,Z1510⟩,⟨(R u49 Z2717 49),Z6733,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3875,Z7354,Z3875,Z3875⟩⟩,⟨⟨Z940,(R (R Z5376 u100 100) u107 107),Z940,Z940⟩,⟨(R Z1843 u44 44),Z6156,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u127 Z3062 127),Z6855,(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨(R Z4472 u96 96),Z7689,(R Z4472 u96 96),(R Z4472 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4580 u100 100),Z7741,(R u65 Z22 65)⟩,⟨(R u24 Z976 24),(R Z5443 u96 96),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1937,(R Z6198 u82 82),Z1937,Z1937⟩,⟨(R u127 Z3165 127),Z6898,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4839 u72 72) u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1183 24),(R Z5675 u102 102),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R u106 Z2172 106),Z6454,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3380,(R Z7050 u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u106 (R u76 Z489 76) 106),(R Z5101 u126 126),(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨Z1376,(R (R Z5815 u102 102) u126 126),Z1376,Z1376⟩,⟨(R u113 Z2531 113),Z6607,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3686,(R Z7220 u82 82),Z3686,Z3686⟩⟩,⟨⟨Z720,(R (R Z5267 u96 96) u126 126),Z720,Z720⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6063,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 Z2821 63),(R Z6758 u82 82),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨(R (R Z4014 u72 72) u102 102),Z7454,(R (R Z4014 u72 72) u102 102),(R (R Z4014 u72 72) u102 102)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4751 u72 72),Z7791,(R u1 Z43 1)⟩,⟨Z1005,(R (R Z5472 u100 100) u126 126),Z1005,Z1005⟩,⟨Z2016,(R Z6224 u82 82),Z2016,Z2016⟩,⟨(R u63 Z3241 63),Z6925,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z271,(R (R (R Z4862 u72 72) u100 100) u107 107),Z271,Z271⟩,⟨(R u24 Z1199 24),(R (R Z5720 u96 96) u102 102),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2316,Z6484,Z2316,Z2316⟩,⟨Z3496,Z7108,Z3496,Z3496⟩⟩,⟨⟨(R u76 Z602 76),(R (R Z5155 u100 100) u124 124),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u26 Z1407 26),Z5955,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u49 Z2597 49),Z6659,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3761,(R Z7248 u82 82),Z3761,Z3761⟩⟩,⟨⟨(R u79 Z748 79),(R Z5303 u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1735,(R Z6103 u82 82),Z1735,Z1735⟩,⟨(R u118 Z2888 118),Z6792,(R u118 Z2888 118),(R u118 Z2888 118)⟩,⟨Z4194,Z7617,Z4194,Z4194⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4776 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1053,(R (R Z5508 u124 124) u126 126),Z1053,Z1053⟩,⟨Z2041,Z6284,Z2041,Z2041⟩,⟨(R u127 Z3261 127),Z6978,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R Z4890 u72 72) u107 107) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1286 u90 90),(R (R (R Z5749 u96 96) u112 112) u126 126),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2352,Z6538,Z2352,Z2352⟩,⟨Z3595,Z7133,Z3595,Z3595⟩⟩,⟨⟨(R u79 Z646 79),(R Z5204 u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1492,Z5992,Z1492,Z1492⟩,⟨Z2664,Z6713,Z2664,Z2664⟩,⟨Z3847,(R Z7287 u82 82),Z3847,Z3847⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5343 u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6132,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u113 Z2956 113),Z6835,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨(R Z4354 u112 112),Z7653,(R Z4354 u112 112),(R Z4354 u112 112)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4801 u72 72),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u24 Z1090 24),(R (R Z5623 u102 102) u124 124),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2083,Z6408,Z2083,Z2083⟩,⟨Z3320,Z7013,Z3320,Z3320⟩⟩,⟨⟨(R u1 Z414 1),(R Z5064 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1303 26),(R (R (R Z5784 u100 100) u112 112) u124 124),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6568,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3649,(R Z7176 u82 82),Z3649,Z3649⟩⟩,⟨⟨Z695,(R Z5243 u112 112),Z695,Z695⟩,⟨Z1516,Z6027,Z1516,Z1516⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6738,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3881,Z7396,Z3881,Z3881⟩⟩,⟨⟨Z950,(R (R Z5380 u100 100) u124 124),Z950,Z950⟩,⟨Z1894,Z6166,Z1894,Z1894⟩,⟨Z3082,Z6865,Z3082,Z3082⟩,⟨(R Z4524 u96 96),Z7694,(R Z4524 u96 96),(R Z4524 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4592 u102 102),Z7751,(R u65 Z28 65)⟩,⟨Z980,(R (R Z5454 u96 96) u100 100),Z980,Z980⟩,⟨(R Z1948 u54 54),(R Z6203 u82 82),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z3189,(R Z6905 u82 82),Z3189,Z3189⟩⟩,⟨⟨Z250,(R (R Z4848 u72 72) u126 126),Z250,Z250⟩,⟨(R u24 Z1187 24),(R (R Z5696 u107 107) u124 124),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6459,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z3420,Z7067,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z525 15),(R Z5127 u96 96),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1389,(R (R Z5855 u107 107) u124 124),Z1389,Z1389⟩,⟨(R u113 Z2537 113),Z6619,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3701,(R Z7228 u82 82),Z3701,Z3701⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5273 u100 100) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1629,Z6072,Z1629,Z1629⟩,⟨(R u127 Z2840 127),Z6767,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨(R (R Z4036 u72 72) u112 112),Z7473,(R (R Z4036 u72 72) u112 112),(R (R Z4036 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4758 u72 72) u100 100),Z7800,(R u65 Z63 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z5478 u102 102),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2028,Z6242,Z2028,Z2028⟩,⟨(R u127 Z3249 127),Z6935,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z290,(R (R (R Z4866 u72 72) u100 100) u124 124),Z290,Z290⟩,⟨(R u24 Z1204 24),(R (R (R Z5724 u96 96) u102 102) u126 126),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2330,Z6496,Z2330,Z2330⟩,⟨Z3519,Z7114,Z3519,Z3519⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R Z5160 u102 102),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨(R (R (R Z1442 u90 90) u96 96) u124 124),Z5959,(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R (R Z1442 u90 90) u96 96) u124 124)⟩,⟨(R u113 Z2621 113),Z6664,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3765,(R Z7256 u82 82),Z3765,Z3765⟩⟩,⟨⟨(R u79 Z752 79),(R Z5310 u124 124),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1765,Z6108,Z1765,Z1765⟩,⟨(R Z2910 u88 88),Z6820,(R Z2910 u88 88),(R Z2910 u88 88)⟩,⟨(R Z4248 u124 124),Z7633,(R Z4248 u124 124),(R Z4248 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4782 u72 72) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1071,(R (R Z5599 u96 96) u102 102),Z1071,Z1071⟩,⟨Z2045,Z6298,Z2045,Z2045⟩,⟨(R u63 Z3267 63),Z6985,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4894 u72 72) u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1291 26),(R (R Z5753 u100 100) u102 102),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2362,Z6543,Z2362,Z2362⟩,⟨Z3615,Z7142,Z3615,Z3615⟩⟩,⟨⟨(R u79 Z657 79),Z5210,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1497,Z5999,Z1497,Z1497⟩,⟨Z2671,Z6719,Z2671,Z2671⟩,⟨Z3860,Z7321,Z3860,Z3860⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5363 u96 96) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1822,Z6138,Z1822,Z1822⟩,⟨(R u26 Z2978 26),Z6841,(R u26 Z2978 26),(R u26 Z2978 26)⟩,⟨(R Z4364 u124 124),Z7663,(R Z4364 u124 124),(R Z4364 u124 124)⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R Z4807 u72 72) u107 107),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u118 Z1112 118),(R (R Z5654 u96 96) u102 102),(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨(R Z2108 u42 42),Z6416,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3326,Z7026,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z426 1),(R Z5077 u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1307 26),(R Z5791 u102 102),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R Z2476 u44 44),Z6578,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3661,(R Z7184 u82 82),Z3661,Z3661⟩⟩,⟨⟨Z706,(R Z5249 u102 102),Z706,Z706⟩,⟨Z1534,Z6032,Z1534,Z1534⟩,⟨(R u113 Z2743 113),Z6744,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3886,Z7423,Z3886,Z3886⟩⟩,⟨⟨Z961,(R (R Z5386 u102 102) u112 112),Z961,Z961⟩,⟨(R Z1918 u102 102),(R Z6174 u82 82),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z3095 u44 44),Z6871,(R Z3095 u44 44),(R Z3095 u44 44)⟩,⟨(R (R Z4540 u96 96) u112 112),Z7711,(R (R Z4540 u96 96) u112 112),(R (R Z4540 u96 96) u112 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4548 u96 96) u124 124),Z7727,(R u1 Z8 1)⟩,⟨Z969,(R Z5408 u112 112),Z969,Z969⟩,⟨Z1925,(R Z6187 u82 82),Z1925,Z1925⟩,⟨(R u63 Z3127 63),Z6886,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4827 u72 72) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1167,(R Z5660 u96 96),Z1167,Z1167⟩,⟨(R Z2135 u107 107),Z6428,(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨Z3355,(R Z7041 u82 82),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z452 65),(R Z5086 u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1364,(R (R Z5807 u102 102) u112 112),Z1364,Z1364⟩,⟨(R u49 Z2510 49),Z6588,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3670,(R Z7193 u82 82),Z3670,Z3670⟩⟩,⟨⟨Z713,(R (R Z5259 u96 96) u102 102),Z713,Z713⟩,⟨(R (R (R Z1552 u90 90) u96 96) u126 126),Z6042,(R (R (R Z1552 u90 90) u96 96) u126 126),(R (R (R Z1552 u90 90) u96 96) u126 126)⟩,⟨(R (R u118 (R Z2801 u114 114) 118) u126 126),(R Z6751 u82 82),(R (R u118 (R Z2801 u114 114) 118) u126 126),(R (R u118 (R Z2801 u114 114) 118) u126 126)⟩,⟨(R Z3990 u72 72),Z7436,(R Z3990 u72 72),(R Z3990 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4680 u107 107) u112 112),Z7769,(R u1 Z36 1)⟩,⟨Z985,(R (R Z5462 u96 96) u124 124),Z985,Z985⟩,⟨Z2001,(R Z6211 u82 82),Z2001,Z2001⟩,⟨(R Z3201 u54 54),(R Z6910 u82 82),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z261,(R (R Z4854 u72 72) u96 96),Z261,Z261⟩,⟨(R u24 Z1192 24),(R (R Z5712 u96 96) u100 100),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u106 Z2187 106),Z6467,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3465,Z7096,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5142 u96 96) u107 107),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u26 Z1395 26),Z5883,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u49 Z2545 49),Z6631,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3733,(R Z7238 u82 82),Z3733,Z3733⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5281 u102 102) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6087,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2850 127),Z6776,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨(R (R Z4046 u72 72) u126 126),Z7578,(R (R Z4046 u72 72) u126 126),(R (R Z4046 u72 72) u126 126)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4767 u72 72) u126 126),Z7827,(R Z87 u82 82)⟩,⟨Z1023,(R (R Z5495 u107 107) u112 112),Z1023,Z1023⟩,⟨Z2033,Z6260,Z2033,Z2033⟩,⟨(R u127 Z3254 127),Z6945,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z298 u102 102),(R (R (R Z4872 u72 72) u102 102) u112 112),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1273,(R (R (R Z5741 u96 96) u107 107) u124 124),Z1273,Z1273⟩,⟨Z2343,Z6522,Z2343,Z2343⟩,⟨Z3551,Z7120,Z3551,Z3551⟩⟩,⟨⟨(R u76 Z612 76),(R Z5186 u126 126),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1471,Z5968,Z1471,Z1471⟩,⟨(R u113 Z2633 113),Z6691,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3799,(R Z7266 u82 82),Z3799,Z3799⟩⟩,⟨⟨(R u15 Z760 15),(R Z5316 u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1787,Z6120,Z1787,Z1787⟩,⟨(R u113 Z2940 113),Z6826,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z4322,Z7642,Z4322,Z4322⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4790 u72 72) u102 102),Z141,Z141⟩,⟨(R u24 Z1077 24),(R Z5605 u96 96),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2050,Z6322,Z2050,Z2050⟩,⟨(R u63 Z3272 63),Z6997,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4901 u72 72) u124 124),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u26 Z1296 26),(R (R (R Z5759 u100 100) u102 102) u124 124),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u106 Z2381 106),Z6555,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3632,Z7152,Z3632,Z3632⟩⟩,⟨⟨Z671,(R Z5218 u112 112),Z671,Z671⟩,⟨(R u26 Z1505 26),Z6007,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R (R (R Z2699 u100 100) u114 114) u124 124),Z6730,(R (R (R Z2699 u100 100) u114 114) u124 124),(R (R (R Z2699 u100 100) u114 114) u124 124)⟩,⟨Z3868,Z7340,Z3868,Z3868⟩⟩,⟨⟨Z927,(R (R Z5371 u96 96) u124 124),Z927,Z927⟩,⟨Z1831,Z6146,Z1831,Z1831⟩,⟨(R u63 Z3025 63),Z6850,(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨(R Z4464 u124 124),Z7684,(R Z4464 u124 124),(R Z4464 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4560 u100 100),Z7737,(R u65 Z19 65)⟩,⟨Z973,Z5440,Z973,Z973⟩,⟨Z1931,(R Z6194 u82 82),Z1931,Z1931⟩,⟨(R u127 Z3162 127),Z6894,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4835 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1179 u88 88),(R (R Z5668 u100 100) u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6448,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3375,(R Z7045 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u26 Z476 26),(R Z5098 u112 112),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1370,(R (R (R Z5812 u102 102) u112 112) u124 124),Z1370,Z1370⟩,⟨(R u49 Z2518 49),Z6600,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3680,(R Z7216 u82 82),Z3680,Z3680⟩⟩,⟨⟨Z717,(R (R Z5264 u96 96) u112 112),Z717,Z717⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6055,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2806,(R Z6755 u82 82),Z2806,Z2806⟩,⟨(R (R Z4006 u72 72) u96 96),Z7444,(R (R Z4006 u72 72) u96 96),(R (R Z4006 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4720 u112 112) u126 126),Z7779,(R u1 Z40 1)⟩,⟨(R u24 Z989 24),(R (R Z5469 u100 100) u112 112),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2006,(R Z6220 u82 82),Z2006,Z2006⟩,⟨(R u63 Z3235 63),(R Z6916 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z268,(R (R (R Z4858 u72 72) u96 96) u126 126),Z268,Z268⟩,⟨(R u24 Z1196 24),(R (R (R Z5716 u96 96) u100 100) u126 126),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2295,Z6480,Z2295,Z2295⟩,⟨Z3491,Z7104,Z3491,Z3491⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z5148 u100 100) u102 102),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1401,Z5922,Z1401,Z1401⟩,⟨Z2594,Z6640,Z2594,Z2594⟩,⟨Z3758,(R Z7244 u82 82),Z3758,Z3758⟩⟩,⟨⟨(R u79 Z745 79),(R Z5288 u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6099,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u24 Z2878 24),Z6784,(R u24 Z2878 24),(R u24 Z2878 24)⟩,⟨(R Z4182 u124 124),Z7604,(R Z4182 u124 124),(R Z4182 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4773 u72 72) u96 96),Z7850,(R u1 Z91 1)⟩,⟨Z1048,(R (R Z5505 u112 112) u126 126),Z1048,Z1048⟩,⟨Z2037,Z6272,Z2037,Z2037⟩,⟨(R u127 Z3258 127),Z6973,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4879 u72 72) u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1282 u90 90),(R (R Z5746 u96 96) u126 126),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2348,Z6534,Z2348,Z2348⟩,⟨Z3579,Z7127,Z3579,Z3579⟩⟩,⟨⟨(R u15 Z631 15),(R Z5197 u96 96),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1481,Z5984,Z1481,Z1481⟩,⟨Z2645,Z6706,Z2645,Z2645⟩,⟨Z3830,(R Z7275 u82 82),Z3830,Z3830⟩⟩,⟨⟨(R u15 Z767 15),Z5324,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1812 u100 100) u107 107),Z6128,(R (R Z1812 u100 100) u107 107),(R (R Z1812 u100 100) u107 107)⟩,⟨(R u113 Z2952 113),Z6831,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z4340,Z7648,Z4340,Z4340⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4797 u72 72) u124 124),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1082,(R (R Z5613 u100 100) u112 112),Z1082,Z1082⟩,⟨(R (R (R Z2080 u72 72) u102 102) u112 112),Z6347,(R (R (R Z2080 u72 72) u102 102) u112 112),(R (R (R Z2080 u72 72) u102 102) u112 112)⟩,⟨Z3317,Z7005,Z3317,Z3317⟩⟩,⟨⟨Z375,Z5060,Z375,Z375⟩,⟨(R u26 Z1300 26),(R (R Z5776 u100 100) u107 107),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6560,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3641,Z7159,Z3641,Z3641⟩⟩,⟨⟨Z689,(R Z5236 u96 96),Z689,Z689⟩,⟨(R u26 Z1511 26),Z6018,(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u49 Z2718 49),Z6735,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3876,Z7355,Z3876,Z3876⟩⟩,⟨⟨Z941,(R Z5377 u100 100),Z941,Z941⟩,⟨Z1871,Z6158,Z1871,Z1871⟩,⟨(R (R Z3068 u107 107) u124 124),Z6856,(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩,⟨(R Z4478 u102 102),Z7690,(R Z4478 u102 102),(R Z4478 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4582 u100 100) u124 124),Z7744,(R u65 Z23 65)⟩,⟨(R u24 Z977 24),(R Z5450 u112 112),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z1939,(R Z6199 u82 82),Z1939,Z1939⟩,⟨(R u127 Z3166 127),Z6900,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4840 u72 72) u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u24 Z1184 24),(R (R Z5676 u102 102) u112 112),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R u108 (R u106 Z2173 106) 108),Z6455,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨Z3395,(R Z7052 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u76 Z496 76),(R Z5116 u96 96),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1382,(R (R (R Z5816 u102 102) u124 124) u126 126),Z1382,Z1382⟩,⟨(R u113 Z2534 113),Z6608,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3688,(R Z7224 u82 82),Z3688,Z3688⟩⟩,⟨⟨Z722,(R (R Z5268 u100 100) u102 102),Z722,Z722⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6066,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 Z2826 63),(R Z6760 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨(R (R Z4028 u72 72) u107 107),Z7458,(R (R Z4028 u72 72) u107 107),(R (R Z4028 u72 72) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4752 u72 72),Z7793,(R u1 Z44 1)⟩,⟨Z1006,(R Z5473 u102 102),Z1006,Z1006⟩,⟨Z2022,(R Z6230 u82 82),Z2022,Z2022⟩,⟨(R u63 Z3244 63),Z6929,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z272,(R (R Z4863 u72 72) u100 100),Z272,Z272⟩,⟨(R u24 Z1200 24),(R (R (R Z5721 u96 96) u102 102) u112 112),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2319,Z6490,Z2319,Z2319⟩,⟨Z3498,Z7109,Z3498,Z3498⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R (R Z5156 u100 100) u126 126),(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨(R u26 Z1409 26),Z5956,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u49 Z2598 49),Z6660,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3762,(R Z7249 u82 82),Z3762,Z3762⟩⟩,⟨⟨(R u79 Z749 79),(R Z5306 u126 126),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1736 u42 42),(R Z6104 u82 82),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u118 Z2896 118),Z6807,(R u118 Z2896 118),(R u118 Z2896 118)⟩,⟨(R Z4209 u96 96),Z7622,(R Z4209 u96 96),(R Z4209 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4779 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1057,(R Z5587 u96 96),Z1057,Z1057⟩,⟨Z2042,Z6290,Z2042,Z2042⟩,⟨(R u127 Z3263 127),Z6979,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4891 u72 72) u107 107),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1287,(R (R Z5750 u96 96) u124 124),Z1287,Z1287⟩,⟨Z2356,Z6539,Z2356,Z2356⟩,⟨Z3596,Z7134,Z3596,Z3596⟩⟩,⟨⟨(R u79 Z647 79),Z5205,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1494,Z5994,Z1494,Z1494⟩,⟨Z2667,(R Z6714 u82 82),Z2667,Z2667⟩,⟨Z3854,(R Z7289 u82 82),Z3854,Z3854⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5350 u124 124),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1817 u107 107),Z6134,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u113 Z2958 113),Z6836,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨(R Z4356 u112 112),Z7656,(R Z4356 u112 112),(R Z4356 u112 112)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4802 u72 72) u96 96),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1093,(R (R Z5624 u102 102) u126 126),Z1093,Z1093⟩,⟨(R Z2104 u42 42),Z6410,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3323,Z7018,Z3323,Z3323⟩⟩,⟨⟨(R u1 Z415 1),(R Z5069 u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1304 26),(R (R (R Z5785 u100 100) u112 112) u126 126),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6572,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3651,(R Z7177 u82 82),Z3651,Z3651⟩⟩,⟨⟨Z697,(R Z5245 u124 124),Z697,Z697⟩,⟨(R u26 Z1517 26),Z6028,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6739,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3882,Z7411,Z3882,Z3882⟩⟩,⟨⟨Z951,(R (R Z5381 u100 100) u126 126),Z951,Z951⟩,⟨Z1896,Z6168,Z1896,Z1896⟩,⟨Z3086,Z6866,Z3086,Z3086⟩,⟨(R (R Z4532 u96 96) u107 107),Z7696,(R (R Z4532 u96 96) u107 107),(R (R Z4532 u96 96) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4608 u102 102) u112 112),Z7753,(R u65 Z30 65)⟩,⟨(R u24 Z981 24),(R (R Z5455 u96 96) u102 102),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R Z1950 u54 54),(R Z6204 u82 82),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z3196,(R Z6906 u82 82),Z3196,Z3196⟩⟩,⟨⟨Z251,(R (R (R Z4849 u72 72) u96 96) u100 100),Z251,Z251⟩,⟨(R u24 Z1188 24),(R (R Z5704 u112 112) u126 126),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6460,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3452,Z7071,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z531 15),(R Z5129 u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1390,(R (R Z5857 u107 107) u112 112),Z1390,Z1390⟩,⟨(R u113 Z2538 113),Z6620,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3703,(R Z7231 u82 82),Z3703,Z3703⟩⟩,⟨⟨(R u15 Z730 15),(R Z5274 u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1659,Z6075,Z1659,Z1659⟩,⟨(R u127 Z2841 127),Z6769,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨(R Z4038 u72 72),Z7487,(R Z4038 u72 72),(R Z4038 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4759 u72 72) u102 102),Z7807,(R u65 Z65 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z5479 u102 102) u124 124),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2029,Z6244,Z2029,Z2029⟩,⟨(R u127 Z3250 127),Z6936,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z294 u72 72),(R (R (R Z4867 u72 72) u100 100) u126 126),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u24 Z1205 24),(R (R Z5728 u96 96) u112 112),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2331,Z6504,Z2331,Z2331⟩,⟨Z3524,Z7115,Z3524,Z3524⟩⟩,⟨⟨(R u76 Z608 76),(R (R Z5161 u102 102) u112 112),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1447,Z5960,Z1447,Z1447⟩,⟨(R u113 Z2622 113),Z6670,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3773,(R Z7258 u82 82),Z3773,Z3773⟩⟩,⟨⟨(R u79 Z753 79),(R Z5311 u126 126),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1770,Z6110,Z1770,Z1770⟩,⟨Z2912,Z6821,Z2912,Z2912⟩,⟨(R Z4252 u126 126),Z7634,(R Z4252 u126 126),(R Z4252 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4783 u72 72) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1072,(R Z5600 u96 96),Z1072,Z1072⟩,⟨Z2046,Z6302,Z2046,Z2046⟩,⟨(R u63 Z3268 63),Z6989,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z4897 u72 72) u126 126),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u26 Z1292 26),(R (R (R Z5755 u100 100) u102 102) u107 107),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2363,Z6544,Z2363,Z2363⟩,⟨Z3616,Z7144,Z3616,Z3616⟩⟩,⟨⟨(R u79 Z658 79),(R Z5211 u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1499,Z6000,Z1499,Z1499⟩,⟨Z2680,Z6720,Z2680,Z2680⟩,⟨Z3861,Z7331,Z3861,Z3861⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5364 u96 96) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1824,Z6140,Z1824,Z1824⟩,⟨(R Z2986 u42 42),Z6844,(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨(R Z4366 u126 126),Z7669,(R Z4366 u126 126),(R Z4366 u126 126)⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R (R Z4809 u72 72) u112 112),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R u118 Z1122 118),(R Z5655 u96 96),(R u118 Z1122 118),(R u118 Z1122 118)⟩,⟨Z2109,Z6418,Z2109,Z2109⟩,⟨Z3327,Z7031,Z3327,Z3327⟩⟩,⟨⟨(R u65 Z434 65),(R Z5078 u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1308 26),(R (R Z5792 u102 102) u112 112),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R Z2477 u44 44),Z6579,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3663,(R Z7185 u82 82),Z3663,Z3663⟩⟩,⟨⟨Z707,(R Z5254 u112 112),Z707,Z707⟩,⟨(R (R (R Z1548 u90 90) u96 96) u126 126),(R Z6034 u82 82),(R (R (R Z1548 u90 90) u96 96) u126 126),(R (R (R Z1548 u90 90) u96 96) u126 126)⟩,⟨(R u113 Z2744 113),Z6745,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨(R Z3930 u96 96),Z7430,(R Z3930 u96 96),(R Z3930 u96 96)⟩⟩,⟨⟨Z964,(R (R Z5388 u102 102) u124 124),Z964,Z964⟩,⟨(R Z1919 u102 102),(R Z6176 u82 82),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z3096 u44 44),Z6878,(R Z3096 u44 44),(R Z3096 u44 44)⟩,⟨(R Z4544 u96 96),Z7714,(R Z4544 u96 96),(R Z4544 u96 96)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24013 ok24013)
