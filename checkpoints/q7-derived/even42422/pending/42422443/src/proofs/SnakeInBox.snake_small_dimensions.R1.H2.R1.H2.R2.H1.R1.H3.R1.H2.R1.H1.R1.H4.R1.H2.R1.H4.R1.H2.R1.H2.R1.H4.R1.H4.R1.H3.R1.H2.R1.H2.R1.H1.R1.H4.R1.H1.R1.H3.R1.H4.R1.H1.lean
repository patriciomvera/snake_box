import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1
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
private def s32260 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178861) (lf 90117) (lf 90117)) (node (lf 1026915284114751620) (lf 8855364989270316662824) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1810629) (lf 882810542942093372) (lf 1810629) (lf 1810629)) (node (lf 140753663541456) (lf 9002857885863061717048) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 1400971) (lf 11543273516) (lf 1400971) (lf 1400971)) (node (lf 4094009381) (lf 123156980039726) (lf 4094009381) (lf 4094009381)) (node (lf 51132995624981) (lf 90169080578056) (lf 51132995624981) (lf 51132995624981)) (node (lf 1693423836756607032) (lf 134153572876356) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 46731190509573) (lf 1135039058432458864) (lf 46731190509573) (lf 46731190509573)) (node (lf 64325524299813) (lf 123159932829786) (lf 64325524299813) (lf 64325524299813)) (node (lf 53332555816989) (lf 9002902902068126203924) (lf 53332555816989) (lf 53332555816989)) (lf 2023663)) (node (node (lf 14832345243) (lf 8855193845887406506012) (lf 14832345243) (lf 14832345243)) (node (lf 103916332482716) (lf 860277698713649172) (lf 103916332482716) (lf 103916332482716)) (node (lf 1925283) (lf 9002839861568947552294) (lf 1925283) (lf 1925283)) (lf 3506487))) (node (node (node (lf 1597579) (lf 3449251) (lf 1597579) (lf 1597579)) (node (lf 8486322021408760414342) (lf 819749693805723692) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8781650092566125265038) (lf 13154902084) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16309182643) (lf 120958627840056) (lf 16309182643) (lf 16309182643))) (node (node (lf 11611119749) (lf 981884785264377910) (lf 11611119749) (lf 11611119749)) (node (lf 855780147877691534) (lf 16107044916) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14832804037) (lf 8117414143935113560072) (lf 14832804037) (lf 14832804037)) (node (lf 16846315739) (lf 120959835799626) (lf 16846315739) (lf 16846315739))) (node (node (lf 1499287) (lf 8043555114444149587984) (lf 1499287) (lf 1499287)) (node (lf 7010591510958326464662) (lf 8855401038958056620110) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980353243) (lf 6789167521225479897124) (lf 16980353243) (lf 16980353243)) (lf 17249018097)) (node (node (lf 188431) (lf 119857237147676) (lf 188431) (lf 188431)) (node (lf 1614019) (lf 105013293449236) (lf 1614019) (lf 1614019)) (node (lf 7986798663) (lf 7453313361573549899818) (lf 7986798663) (lf 7986798663)) (lf 3211591))) (node (node (node (lf 1613957) (lf 3539327) (lf 1613957) (lf 1613957)) (node (lf 101716168319113) (lf 131952938975276) (lf 101716168319113) (lf 101716168319113)) (node (lf 132506252353743) (lf 1098989372571549770) (lf 132506252353743) (lf 132506252353743)) (node (lf 139104933028069) (lf 9002902924058358759484) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13892706439) (lf 14631067738) (lf 13892706439) (lf 13892706439)) (node (lf 1369155862459154472) (lf 116560447045686) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 14430134423) (lf 7305649324896429572116) (lf 14430134423) (lf 14430134423)) (node (lf 114852675792889672658288700) (lf 14764834908) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1220745) (lf 117657408552976) (lf 1220745) (lf 1220745)) (node (lf 1531963) (lf 9298167936022699835476) (lf 1531963) (lf 1531963)) (node (lf 778327) (lf 7674674287159932289060) (lf 778327) (lf 778327)) (lf 3326229)) (node (node (lf 8191210140627507527822) (lf 9298239962830412316700) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 127007486173319) (lf 11140849702) (lf 127007486173319) (lf 127007486173319)) (node (lf 16846250155) (lf 114360618450986) (lf 16846250155) (lf 16846250155)) (lf 3162451))) (node (node (node (lf 7305658333200028598407) (lf 1134996725959720976) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 102815948431499) (lf 8855446056262632734764) (lf 102815948431499) (lf 102815948431499)) (node (lf 118211795902611) (lf 884799) (lf 118211795902611) (lf 118211795902611)) (node (lf 16712130803) (lf 7674737355146901635140) (lf 16712130803) (lf 16712130803))) (node (node (lf 3422724115) (lf 1135020366734786638) (lf 3422724115) (lf 3422724115)) (node (lf 31339638579237) (lf 117661569302606) (lf 31339638579237) (lf 31339638579237)) (node (lf 51133398278219) (lf 6936804515414115024916) (lf 51133398278219) (lf 51133398278219)) (lf 1056891)) (node (node (lf 14698111123) (lf 8855401004873196158992) (lf 14698111123) (lf 14698111123)) (node (lf 33539064504365) (lf 105013293342740) (lf 33539064504365) (lf 33539064504365)) (node (lf 876645) (lf 9002920925262728740900) (lf 876645) (lf 876645)) (lf 3162411)) (node (node (lf 1400995) (lf 1134999473396023336) (lf 1400995) (lf 1400995)) (node (lf 12175328519691862294538) (lf 882810542271004722) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194319) (lf 107764085456946) (lf 16175194319) (lf 16175194319)) (lf 3539291)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342701) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 8265123222106065813544) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100949364644900102929465358) (lf 12819333180) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7852679251) (lf 107764488110136) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624369291) (lf 1135014320024813612) (lf 13624369291) (lf 13624369291)) (node (lf 103915460059301) (lf 9150512897748741242926) (lf 103915460059301) (lf 103915460059301)) (node (lf 64327672045637) (lf 93467615510536) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712114361) (lf 114362497499206) (lf 16712114361) (lf 16712114361))) (node (node (lf 10182981059645083369476) (lf 8043483056850111528976) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 93091568025198314593337364) (lf 131956428636256) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 68725987057749) (lf 114359142055956) (lf 68725987057749) (lf 68725987057749)) (lf 1958079)) (node (node (lf 12684861589) (lf 8043555121041219354652) (lf 12684861589) (lf 12684861589)) (node (lf 138551150084252) (lf 860290892853379092) (lf 138551150084252) (lf 138551150084252)) (node (lf 1876069) (lf 846767996659007526) (lf 1876069) (lf 1876069)) (lf 3391803))) (node (node (node (lf 1409359877) (lf 3219847) (lf 1409359877) (lf 1409359877)) (node (lf 31338833174565) (lf 963864884029063212) (lf 31338833174565) (lf 31338833174565)) (node (lf 7583965263) (lf 107759388057668) (lf 7583965263) (lf 7583965263)) (node (lf 68727329415221) (lf 134152767569976) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 774704907479498884) (lf 927843788759089210) (lf 774704907479498884) (lf 774704907479498884)) (node (lf 8781505959233624260750) (lf 1080977167783411764) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14295802005) (lf 108860778528776) (lf 14295802005) (lf 14295802005)) (node (lf 16846119099) (lf 115462680232016) (lf 16846119099) (lf 16846119099))) (node (node (lf 12282159239) (lf 95667175669776) (lf 12282159239) (lf 12282159239)) (node (lf 9076653868811560468630) (lf 8855446074954330406990) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103322218709) (lf 93469494558756) (lf 139103322218709) (lf 139103322218709)) (lf 3162371)) (node (node (lf 1319055) (lf 138548935098396) (lf 1319055) (lf 1319055)) (node (lf 1613893) (lf 860290893927120932) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 9002839863767970807850) (lf 16577781959) (lf 16577781959)) (lf 3490121))) (node (node (node (lf 1105927) (lf 119857706909763) (lf 1105927) (lf 1105927)) (node (lf 828755251310133384) (lf 8265069181109560524844) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 16174948497) (lf 13959422032) (lf 16174948497) (lf 16174948497)) (node (lf 9298276040563618513108) (lf 9002920938456868274236) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1140973577) (lf 16107462768) (lf 1140973577) (lf 1140973577)) (node (lf 63225878470707) (lf 136351656640566) (lf 63225878470707) (lf 63225878470707)) (node (lf 15101255893) (lf 90169885884436) (lf 15101255893) (lf 15101255893)) (lf 139105067245757)) (node (node (lf 1515681) (lf 136349106503696) (lf 1515681) (lf 1515681)) (node (lf 94905178124558541550600218) (lf 9150566962934502342742) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827031) (lf 9002839860469435924516) (lf 1827031) (lf 1827031)) (lf 3490077)) (node (node (lf 1319069) (lf 7895981175048344272936) (lf 1319069) (lf 1319069)) (node (lf 1035945575395639430) (lf 860288695306485802) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68727060930605) (lf 1098971775352274986) (lf 68727060930605) (lf 68727060930605)) (lf 3342675))) (node (node (node (lf 9731907719) (lf 13087506460) (lf 9731907719) (lf 9731907719)) (node (lf 129204361715851) (lf 9298276000423524368428) (lf 129204361715851) (lf 129204361715851)) (node (lf 133605361377491) (lf 16375513151) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880279) (lf 891820485607211076) (lf 16577880279) (lf 16577880279))) (node (node (lf 10403094675) (lf 1008922877850550356) (lf 10403094675) (lf 10403094675)) (node (lf 33538661834773) (lf 138552290541646) (lf 33538661834773) (lf 33538661834773)) (node (lf 104576584825608357357895706) (lf 101165002326036) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1007711)) (node (node (lf 8043618171440365453450) (lf 8855446040869469945872) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860077) (lf 107764958093380) (lf 68723570860077) (lf 68723570860077)) (node (lf 106994141370981130044981282) (lf 9002947946860493013028) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408175)) (node (node (lf 88253503491431971867082756) (lf 8855274917277769089064) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13893197963) (lf 14966734898) (lf 13893197963) (lf 13893197963)) (node (lf 16040911055) (lf 111062620389426) (lf 16040911055) (lf 16040911055)) (lf 3293533)))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (node (lf 127005338443943) (lf 9298167911833444024360) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912858267791) (lf 103361341546556) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577896691) (lf 9002902921859335503928) (lf 16577896691) (lf 16577896691))) (node (node (lf 11611119755) (lf 1597492) (lf 11611119755) (lf 11611119755)) (node (lf 103365704237220) (lf 954863182198259764) (lf 103365704237220) (lf 103365704237220)) (node (lf 12544308438262509879316) (lf 97865662087176) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8389615731) (lf 115462009143366) (lf 8389615731) (lf 8389615731))) (node (node (lf 10537312389) (lf 92368640737296) (lf 10537312389) (lf 10537312389)) (node (lf 93696104730989123407855654) (lf 138554572243056) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12839492374438441861204) (lf 990873289130475540) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 8658067569)) (node (node (lf 8117414157133615939732) (lf 10469408796) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1564859) (lf 909832138022010900) (lf 1564859) (lf 1564859)) (node (lf 7852564549) (lf 108862791794726) (lf 7852564549) (lf 7852564549)) (lf 3277117))) (node (node (node (lf 4630683653) (lf 3506557) (lf 4630683653) (lf 4630683653)) (node (lf 31338833174537) (lf 100067101294636) (lf 31338833174537) (lf 31338833174537)) (node (lf 62127843434513) (lf 13288333382) (lf 62127843434513) (lf 62127843434513)) (node (lf 66528305913909) (lf 7748515319844572790844) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5301985295) (lf 1080966176089964602) (lf 5301985295) (lf 5301985295)) (node (lf 3154452497) (lf 981902372551442484) (lf 3154452497) (lf 3154452497)) (node (lf 9003002017000365523092) (lf 936823496532164616) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727732084797) (lf 9003002014245277368400) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1237141) (lf 927820693310439440) (lf 1237141) (lf 1237141)) (node (lf 66524279136297) (lf 8043744303011894837332) (lf 66524279136297) (lf 66524279136297)) (node (lf 16980353237) (lf 7231925407792333471780) (lf 16980353237) (lf 16980353237)) (lf 3318163)) (node (node (lf 1269903) (lf 8043744272225569259548) (lf 1269903) (lf 1269903)) (node (lf 1026937276495052932) (lf 990882084351082532) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925227) (lf 7305793452179133595690) (lf 1925227) (lf 1925227)) (lf 3260747))) (node (node (node (lf 10134560903) (lf 9664225296) (lf 10134560903) (lf 10134560903)) (node (lf 32438747504683) (lf 8265096202707324796972) (lf 32438747504683) (lf 32438747504683)) (node (lf 50033618231379) (lf 14093639762) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135041812513980628) (lf 8117513251714218213436) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 9731956873) (lf 16912769148) (lf 9731956873) (lf 9731956873)) (node (lf 133602945163411) (lf 116560715481146) (lf 133602945163411) (lf 133602945163411)) (node (lf 1843415) (lf 7305676346494193844244) (lf 1843415) (lf 1843415)) (lf 141304224522429)) (node (node (lf 3959660571) (lf 8855364976076177129488) (lf 3959660571) (lf 3959660571)) (node (lf 103916399583387) (lf 9298239994716249522262) (lf 103916399583387) (lf 103916399583387)) (node (lf 12986944728738600452128) (lf 7748515306650433257508) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3522847)) (node (node (lf 1843361) (lf 8264925063722461151272) (lf 1843361) (lf 1843361)) (node (lf 5436399625) (lf 990896932791222314) (lf 5436399625) (lf 5436399625)) (node (lf 13429788191944845590572) (lf 101167015591986) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3408215))) (node (node (node (lf 92918464454789) (lf 981874339434151964) (lf 92918464454789) (lf 92918464454789)) (node (lf 8633913990596238000266) (lf 954858784151732270) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8929206034056162730178) (lf 134153237332076) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577650871) (lf 7748569367438147846212) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161207443) (lf 1008923977362178134) (lf 14161207443) (lf 14161207443)) (node (lf 64324987412501) (lf 131955623329876) (lf 64324987412501) (lf 64324987412501)) (node (lf 9224371956933029675210) (lf 7305793440084505690132) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2105591)) (node (node (lf 10478164982626875818004) (lf 9298239956233342550032) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 68723570810909) (lf 882780300131205128) (lf 68723570810909) (lf 68723570810909)) (node (lf 1876163) (lf 9003001990056021557284) (lf 1876163) (lf 1876163)) (lf 3326257)) (node (node (lf 88255274414894044026257412) (lf 117659019165736) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14027415749) (lf 909832140437930040) (lf 14027415749) (lf 14027415749)) (node (lf 1974385) (lf 990889781804892210) (lf 1974385) (lf 1974385)) (lf 3440993)))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (node (lf 100617059360903) (lf 6862972516317008347180) (lf 100617059360903) (lf 100617059360903)) (node (lf 131405532717199) (lf 936856487451033668) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577880275) (lf 114361557975096) (lf 16577880275) (lf 16577880275))) (node (node (lf 1187973) (lf 12215148598) (lf 1187973) (lf 1187973)) (node (lf 96218744414351) (lf 14227767348) (lf 96218744414351) (lf 96218744414351)) (node (lf 14295916693) (lf 101164197019656) (lf 14295916693) (lf 14295916693)) (node (lf 16980599027) (lf 9003002008747719229510) (lf 16980599027) (lf 16980599027))) (node (node (lf 1237015) (lf 774698304234946576) (lf 1237015) (lf 1237015)) (node (lf 135802102669491) (lf 8265096221399022469198) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709890977949) (lf 6567788577942053109796) (lf 123709890977949) (lf 123709890977949)) (lf 8657969249)) (node (node (lf 778273) (lf 102265050841116) (lf 778273) (lf 778273)) (node (lf 565315) (lf 990873288258060308) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 120957419880486) (lf 16443547813) (lf 16443547813)) (lf 3227973))) (node (node (node (lf 11074084997) (lf 3408255) (lf 11074084997) (lf 11074084997)) (node (lf 3825541129) (lf 116559775957036) (lf 3825541129) (lf 3825541129)) (node (lf 62128917192721) (lf 13557555274) (lf 62128917192721) (lf 62128917192721)) (node (lf 112434676543674628493180980) (lf 7674737350748855124028) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 13892722831) (lf 14228414548) (lf 13892722831) (lf 13892722831)) (node (lf 7583670313) (lf 1080987063388209204) (lf 7583670313) (lf 7583670313)) (node (lf 12618104422856248672278) (lf 6567779561946705330196) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727329366077) (lf 120960372670546) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10805747849) (lf 102264245534736) (lf 10805747849) (lf 10805747849)) (node (lf 136901614297257) (lf 8265123246295321624660) (lf 136901614297257) (lf 136901614297257)) (node (lf 9298167940976811344028) (lf 97867541135396) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3178773)) (node (node (lf 1564823) (lf 8855419025868775440412) (lf 1564823) (lf 1564823)) (node (lf 5302181895) (lf 105014367191076) (lf 5302181895) (lf 5302181895)) (node (lf 7181262891) (lf 108863060230186) (lf 7181262891) (lf 7181262891)) (lf 3408207))) (node (node (node (lf 13355835527) (lf 963859940119330832) (lf 13355835527) (lf 13355835527)) (node (lf 90068884532266470469812234) (lf 9298122878036193493036) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 102157552558725185994768402) (lf 14765514844) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121147495) (lf 990895279363031100) (lf 8121147495) (lf 8121147495))) (node (node (lf 14027071633) (lf 981897979403911246) (lf 14027071633) (lf 14027071633)) (node (lf 1089971177395601554) (lf 131953878499386) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 2040021) (lf 7305712375291212873748) (lf 2040021) (lf 2040021)) (lf 9445872513900345000124)) (node (node (lf 10537361547) (lf 8855391997673941401616) (lf 10537361547) (lf 10537361547)) (node (lf 9224227824150620029082) (lf 9298239996915272777818) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101305041) (lf 9002893903664964468772) (lf 15101305041) (lf 15101305041)) (lf 3309861)) (node (node (lf 352291) (lf 927833887449972776) (lf 352291) (lf 352291)) (node (lf 1663051) (lf 105014769844266) (lf 1663051) (lf 1663051)) (node (lf 7584210991) (lf 7674692309255023198258) (lf 7584210991) (lf 7584210991)) (lf 3539287))) (node (node (node (lf 1138699) (lf 11275624488) (lf 1138699) (lf 1138699)) (node (lf 4094009387) (lf 113261375242286) (lf 4094009387) (lf 4094009387)) (node (lf 8929206034056095482002) (lf 81372987424776) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1693423836756623476) (lf 120959433146436) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 7748434236364146507923) (lf 1080983768276009050) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638464533) (lf 123159664394326) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224371956382669815962) (lf 7748524305053594992660) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2056439)) (node (node (lf 10478164998020239958036) (lf 92369446043676) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 103916399599773) (lf 12818907144) (lf 103916399599773) (lf 103916399599773)) (node (lf 1892547) (lf 6936741474914936373286) (lf 1892547) (lf 1892547)) (lf 3424565)) (node (node (lf 125905692565637) (lf 136350717116456) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663173) (lf 14966784056) (lf 1663173) (lf 1663173)) (node (lf 13577380161132323242064) (lf 7674692312553558081592) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3539297))))) (node (node (node (node (node (lf 155653) (lf 3195245) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 8265096200508301541416) (lf 1368103) (lf 1368103)) (node (lf 120960239354052) (lf 909832140706365500) (lf 120960239354052) (lf 120960239354052)) (node (lf 140753663541456) (lf 7674728341350577111096) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 1663115) (lf 13087637548) (lf 1663115) (lf 1663115)) (node (lf 7315234853) (lf 131953073193006) (lf 7315234853) (lf 7315234853)) (node (lf 64327135158341) (lf 9002749773083725561864) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130805) (lf 1098986069003436100) (lf 16712130805) (lf 16712130805))) (node (node (lf 46732801187861) (lf 6420169578360718196752) (lf 46732801187861) (lf 46732801187861)) (node (lf 64325524299797) (lf 131956025983066) (lf 64325524299797) (lf 64325524299797)) (node (lf 68725718605909) (lf 111060607123476) (lf 68725718605909) (lf 68725718605909)) (lf 2023647)) (node (node (lf 10805813397) (lf 9297915703657241051164) (lf 10805813397) (lf 10805813397)) (node (lf 138551150198956) (lf 860280997248581652) (lf 138551150198956) (lf 138551150198956)) (node (lf 1990851) (lf 7674692302657953431590) (lf 1990851) (lf 1990851)) (lf 3522871))) (node (node (node (lf 1335443) (lf 3473785) (lf 1335443) (lf 1335443)) (node (lf 8486322024707295297670) (lf 11543150636) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8781650092016033906830) (lf 13154115652) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9224480056519836713138) (lf 990893080339775544) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1286277) (lf 1135007172595253302) (lf 1286277) (lf 1286277)) (node (lf 1071961176664260774) (lf 16643981364) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16443482325) (lf 103363220307976) (lf 16443482325) (lf 16443482325)) (node (lf 16846315707) (lf 13556875338) (lf 16846315707) (lf 16846315707))) (node (node (lf 1761431) (lf 8264916043329066860560) (lf 1761431) (lf 1761431)) (node (lf 9076653869361651925158) (lf 9150548944137946316878) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832853149) (lf 6936741473815424745508) (lf 14832853149) (lf 14832853149)) (lf 17249018081)) (node (node (lf 86441664369572614215221262) (lf 123155772080156) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1630403) (lf 81371108990996) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 8117396148228301717546) (lf 6912794663) (lf 6912794663)) (lf 3375433))) (node (node (node (lf 11074183301) (lf 1597475) (lf 11074183301) (lf 11074183301)) (node (lf 828755251310133384) (lf 136350985551916) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 123709085573265) (lf 945870277333106768) (lf 123709085573265) (lf 123709085573265)) (node (lf 139104933028053) (lf 8117477222917199183932) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 13892968591) (lf 14631329882) (lf 13892968591) (lf 13892968591)) (node (lf 1369155862324903952) (lf 117659958689846) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 16577650887) (lf 7674584206371291693076) (lf 16577650887) (lf 16577650887)) (node (lf 114852675792889672121417788) (lf 134155183489116) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1515669) (lf 119856431841296) (lf 1515669) (lf 1515669)) (node (lf 33539064487979) (lf 9298239993616737894484) (lf 33539064487979) (lf 33539064487979)) (node (lf 778319) (lf 8117396144929766834212) (lf 778319) (lf 778319)) (lf 3375389)) (node (node (lf 2214830097) (lf 94569274638376) (lf 2214830097) (lf 2214830097)) (node (lf 1035945575865442498) (lf 14966636582) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15772246187) (lf 936842188229836842) (lf 15772246187) (lf 15772246187)) (lf 3195219))) (node (node (node (lf 1122313) (lf 819744752848519196) (lf 1122313) (lf 1122313)) (node (lf 129205167038635) (lf 9298167914032467279916) (lf 129205167038635) (lf 129205167038635)) (node (lf 133605361361107) (lf 1564780) (lf 133605361361107) (lf 133605361361107)) (node (lf 16712130791) (lf 7748524331441874059332) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570207763) (lf 963886879429279828) (lf 5570207763) (lf 5570207763)) (node (lf 31339638579221) (lf 123159127523406) (lf 31339638579221) (lf 31339638579221)) (node (lf 67626072694859) (lf 7231952420594004721684) (lf 67626072694859) (lf 67626072694859)) (lf 1056887)) (node (node (lf 12550627467) (lf 8265123208911926280208) (lf 12550627467) (lf 12550627467)) (node (lf 33539064504349) (lf 105014769737770) (lf 33539064504349) (lf 33539064504349)) (node (lf 942181) (lf 8117504231320823922724) (lf 942181) (lf 942181)) (lf 3309867)) (node (node (lf 1466531) (lf 100066832859176) (lf 1466531) (lf 1466531)) (node (lf 99740291233317385788735498) (lf 990896933328093234) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194287) (lf 9002893911361545863218) (lf 16175194287) (lf 16175194287)) (lf 3178845)))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 1106053) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 8855419032465845207080) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100949364644900102929432590) (lf 12617244732) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7852679219) (lf 882806689282687032) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624500363) (lf 11678277678) (lf 13624500363) (lf 13624500363)) (node (lf 11611234469) (lf 8265123225404600696878) (lf 11611234469) (lf 11611234469)) (node (lf 51132995510293) (lf 765686710691774472) (lf 51132995510293) (lf 51132995510293)) (node (lf 17249018041) (lf 936857581392625734) (lf 17249018041) (lf 17249018041))) (node (node (lf 83418980840616371454885892) (lf 8264843985735028801552) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 93091568025196665124454420) (lf 136354475212896) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 53332555767837) (lf 9002947938064399990804) (lf 53332555767837) (lf 53332555767837)) (lf 9445859000902036996286)) (node (node (lf 14832345237) (lf 9297933718055750565916) (lf 14832345237) (lf 14832345237)) (node (lf 516155) (lf 882810540257738772) (lf 516155) (lf 516155)) (node (lf 7852630117) (lf 9002857875967457067046) (lf 7852630117) (lf 7852630117)) (lf 3506491))) (node (node (node (lf 2483101701) (lf 3375485) (lf 2483101701) (lf 2483101701)) (node (lf 22542605918217) (lf 1008900880973856812) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436465169) (lf 1098986074036666436) (lf 5436465169) (lf 5436465169)) (node (lf 68727597867093) (lf 1098979471933669432) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1171471) (lf 954865386523361338) (lf 1171471) (lf 1171471)) (node (lf 3154485289) (lf 981901273039798324) (lf 3154485289) (lf 3154485289)) (node (lf 16443416725) (lf 111059801817096) (lf 16443416725) (lf 16443416725)) (node (lf 9298289549712696230074) (lf 9002956978249003581520) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14429642887) (lf 7895990169053459496976) (lf 14429642887) (lf 14429642887)) (node (lf 1515577) (lf 9150593980134220103758) (lf 1515577) (lf 1515577)) (node (lf 16980386013) (lf 9002776810074652622884) (lf 16980386013) (lf 16980386013)) (lf 3219847)) (node (node (lf 1564833) (lf 8043735265026314502172) (lf 1564833) (lf 1564833)) (node (lf 11953940565910645915652) (lf 882810541331480612) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781927) (lf 103365502009386) (lf 16577781927) (lf 16577781927)) (lf 3162443))) (node (node (node (lf 2617319431) (lf 819744752043212816) (lf 2617319431) (lf 2617319431)) (node (lf 101166412513416) (lf 8855364991469339918380) (lf 101166412513416) (lf 101166412513416)) (node (lf 132506252353681) (lf 14966980688) (lf 132506252353681) (lf 132506252353681)) (node (lf 1135043461982863588) (lf 114361826410556) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 2214731785) (lf 16107724912) (lf 2214731785) (lf 2214731785)) (node (lf 92487031301390908245950482) (lf 138550679928886) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16711868629) (lf 738671709997269012) (lf 16711868629) (lf 16711868629)) (lf 139105067049149)) (node (node (lf 1515657) (lf 138548129792016) (lf 1515657) (lf 1515657)) (node (lf 103916399648939) (lf 9298140915524447191126) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827023) (lf 7674692301558441803812) (lf 1827023) (lf 1827023)) (lf 3522845)) (node (node (lf 10805813393) (lf 8264916056523206393896) (lf 10805813393) (lf 10805813393)) (node (lf 8486466157489704943750) (lf 860290894329774122) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429788193594314408036) (lf 6936804531906789441586) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3424597))) (node (node (node (lf 92918464454791) (lf 927831143905607708) (lf 92918464454791) (lf 92918464454791)) (node (lf 6862972516324592599178) (lf 819750793317351470) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 120410953375891) (lf 16376127604) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880247) (lf 8117477227315245695044) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013707411) (lf 1080980469741125716) (lf 12013707411) (lf 12013707411)) (node (lf 64325524299827) (lf 117661971955796) (lf 64325524299827) (lf 64325524299827)) (node (lf 121510733439179) (lf 9002839851673342902292) (lf 121510733439179) (lf 121510733439179)) (lf 1007679)) (node (node (lf 1286173) (lf 9150593946049359642640) (lf 1286173) (lf 1286173)) (node (lf 68723570860061) (lf 115461539487826) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892581) (lf 8117513238520078680100) (lf 1892581) (lf 1892581)) (lf 3506479)) (node (node (lf 88255274414894044227608610) (lf 9297996775047603634216) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 15772377291) (lf 105015306715186) (lf 15772377291) (lf 15772377291)) (node (lf 16040911023) (lf 114361155321906) (lf 16040911023) (lf 16040911023)) (lf 3318163)))) (node (node (node (node (lf 1597573) (lf 3506545) (lf 1597573) (lf 1597573)) (node (lf 100616656707719) (lf 9298239969427482083368) (lf 100616656707719) (lf 100616656707719)) (node (lf 131405666967695) (lf 1098983325056270396) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846332147) (lf 111063023042616) (lf 16846332147) (lf 16846332147))) (node (node (lf 1286283) (lf 123156241842228) (lf 1286283) (lf 1286283)) (node (lf 1433647) (lf 12482723892) (lf 1433647) (lf 1433647)) (node (lf 12544308438262509764628) (lf 9002812823478508863496) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8389615707) (lf 945864780647383110) (lf 8389615707) (lf 8389615707))) (node (node (lf 14295474325) (lf 7600815242275805528080) (lf 14295474325) (lf 14295474325)) (node (lf 93696104730989123407855638) (lf 138555109113976) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12839366271999406669852) (lf 9003001981259928535060) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 8658067553)) (node (node (lf 270363) (lf 963856087936040988) (lf 270363) (lf 270363)) (node (lf 1564855) (lf 936830092729516052) (lf 1564855) (lf 1564855)) (node (lf 7852564517) (lf 891803992932794406) (lf 7852564517) (lf 7852564517)) (lf 3350935))) (node (node (node (lf 4630814725) (lf 3539325) (lf 4630814725) (lf 4630814725)) (node (lf 3825541157) (lf 9297978762848117375020) (lf 3825541157) (lf 3825541157)) (node (lf 7584096337) (lf 14966898758) (lf 7584096337) (lf 7584096337)) (node (lf 68727329300533) (lf 8117450201319434911804) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 9731956875) (lf 1135009371618508858) (lf 9731956875) (lf 9731956875)) (node (lf 7583686697) (lf 1008923970718318644) (lf 7583686697) (lf 7583686697)) (node (lf 1761367) (lf 120955406614536) (lf 1761367) (lf 1761367)) (node (lf 68727732019293) (lf 13959528528) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 12416376969) (lf 1008885487811067920) (lf 12416376969) (lf 12416376969)) (node (lf 66524279119913) (lf 8265105231896812109908) (lf 66524279119913) (lf 66524279119913)) (node (lf 14832803997) (lf 7305712384087305895972) (lf 14832803997) (lf 14832803997)) (lf 3326211)) (node (node (lf 1564827) (lf 8265105201110486532124) (lf 1564827) (lf 1564827)) (node (lf 1630279) (lf 12819136548) (lf 1630279) (lf 1630279)) (node (lf 8255283307) (lf 107763548586026) (lf 8255283307) (lf 8255283307)) (lf 3293515))) (node (node (node (lf 11208302727) (lf 13087408144) (lf 11208302727) (lf 11208302727)) (node (lf 58827831894059) (lf 9150539918246993887276) (lf 58827831894059) (lf 58827831894059)) (node (lf 63228026216531) (lf 14966997074) (lf 63228026216531) (lf 63228026216531)) (node (lf 1135043461982748884) (lf 115461338054716) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 14026940559) (lf 16913031292) (lf 14026940559) (lf 14026940559)) (node (lf 133603213598867) (lf 117660227125306) (lf 133603213598867) (lf 133603213598867)) (node (lf 2040023) (lf 6789203541226405904404) (lf 2040023) (lf 2040023)) (lf 139104664395965)) (node (node (lf 6107144219) (lf 9298086833846011674640) (lf 6107144219) (lf 6107144219)) (node (lf 138001394393259) (lf 8855446081551400173658) (lf 138001394393259) (lf 138001394393259)) (node (lf 12987084341976450695200) (lf 8117450188125295378468) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3178789)) (node (node (lf 15100813457) (lf 819747494782468136) (lf 15100813457) (lf 15100813457)) (node (lf 5436383241) (lf 12819185706) (lf 5436383241) (lf 5436383241)) (node (lf 13429788193594314358828) (lf 828760195219259442) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3424599))) (node (node (node (lf 11342520453) (lf 1134996726765027356) (lf 11342520453) (lf 11342520453)) (node (lf 8633913991695749628042) (lf 1135002771930906670) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8043744303020015894674) (lf 6051198663690790535176) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9150697582724241866934) (lf 114362363281476) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12013756563) (lf 1080981569252753494) (lf 12013756563) (lf 12013756563)) (node (lf 33538930286629) (lf 136353669906516) (lf 33538930286629) (lf 33538930286629)) (node (lf 8191345281055680184474) (lf 107762072190996) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2105583)) (node (node (lf 85837127663781805736280084) (lf 6346436651858344083484) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570745373) (lf 936823495659749384) (lf 68723570745373) (lf 68723570745373)) (node (lf 1876131) (lf 11006738468) (lf 1876131) (lf 1876131)) (lf 3162419)) (node (node (lf 95119098552453) (lf 119858042454056) (lf 95119098552453) (lf 95119098552453)) (node (lf 14832771275) (lf 990893079467360312) (lf 14832771275) (lf 14832771275)) (node (lf 7584211053) (lf 11946262578) (lf 7584211053) (lf 7584211053)) (lf 3473761)))) (node (node (node (node (lf 1597575) (lf 3375481) (lf 1597575) (lf 1597575)) (node (lf 6715398561535624495238) (lf 95669054717996) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8781650092566125297862) (lf 945863686705791044) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577880243) (lf 9002947957855609290808) (lf 16577880243) (lf 16577880243))) (node (node (lf 11611119761) (lf 13087719478) (lf 11611119761) (lf 11611119761)) (node (lf 131403384971431) (lf 14362001460) (lf 131403384971431) (lf 131403384971431)) (node (lf 134705007206611) (lf 7231970428395444469768) (lf 134705007206611) (lf 134705007206611)) (node (lf 16980599019) (lf 13288439878) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838921751) (lf 94567664025616) (lf 5838921751) (lf 5838921751)) (node (lf 101717107859607) (lf 8855392031758801862734) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853205) (lf 6789149506826970382372) (lf 14832853205) (lf 14832853205)) (lf 17249050873)) (node (node (lf 221207) (lf 113260167282716) (lf 221207) (lf 221207)) (node (lf 581699) (lf 12819005460) (lf 581699) (lf 581699)) (node (lf 15369543845) (lf 11140956198) (lf 15369543845) (lf 15369543845)) (lf 3260741))) (node (node (node (lf 13221568645) (lf 3441023) (lf 13221568645) (lf 13221568645)) (node (lf 101716168335525) (lf 117659287601196) (lf 101716168335525) (lf 101716168335525)) (node (lf 15101206735) (lf 13556768842) (lf 15101206735) (lf 15101206735)) (node (lf 139104933028083) (lf 8117459208518689669180) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11745222795) (lf 14228676692) (lf 11745222795) (lf 11745222795)) (node (lf 7583670289) (lf 1135030259721961524) (lf 7583670289) (lf 7583670289)) (node (lf 12618104422856248573974) (lf 6789140490831622602772) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727329235005) (lf 9003002015344788996178) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12416458901) (lf 8855274904083629555728) (lf 12416458901) (lf 12416458901)) (node (lf 16711622839) (lf 8855419056655101018196) (lf 16711622839) (lf 16711622839)) (node (lf 1826911) (lf 9002812838871671652388) (lf 1826911) (lf 1826911)) (lf 3227925)) (node (node (lf 1826967) (lf 9298140883638609985564) (lf 1826967) (lf 1826967)) (node (lf 98531217821735768159698950) (lf 90167202013220) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943819) (lf 891806191956049962) (lf 16040943819) (lf 16040943819)) (lf 3440975))) (node (node (node (lf 11208417415) (lf 981874338628845584) (lf 11208417415) (lf 11208417415)) (node (lf 102816082665643) (lf 8265123224305089069100) (lf 102816082665643) (lf 102816082665643)) (node (lf 102158438020455122562727954) (lf 14764728412) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147479) (lf 9003002003250161090620) (lf 8121147479) (lf 8121147479))) (node (node (lf 936836693155233928) (lf 1008919577168183374) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1089973376418857106) (lf 136351925076026) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 2040033) (lf 7674647256766074994708) (lf 2040033) (lf 2040033)) (lf 1153060609606779068)) (node (node (lf 12550643867) (lf 9298113855443775946768) (lf 12550643867) (lf 12550643867)) (node (lf 9224227824150619963546) (lf 9150666047623862812768) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 17248821457) (lf 108862657576996) (lf 17248821457) (lf 17248821457)) (lf 3326245)) (node (node (lf 417827) (lf 963862685005807656) (lf 417827) (lf 417827)) (node (lf 50033081278475) (lf 93465736896554) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449731119) (lf 8117414167024857743410) (lf 7449731119) (lf 7449731119)) (lf 3359067))) (node (node (node (lf 5033517067) (lf 13087604776) (lf 5033517067) (lf 5033517067)) (node (lf 7315234859) (lf 116559910174766) (lf 7315234859) (lf 7315234859)) (node (lf 1744981) (lf 9002677715489687502856) (lf 1744981) (lf 1744981)) (node (lf 13872528070710259515448) (lf 990899677409542212) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1220629) (lf 1135026963804553306) (lf 1220629) (lf 1220629)) (node (lf 64325255864357) (lf 131955757547606) (lf 64325255864357) (lf 64325255864357)) (node (lf 1810525) (lf 8117459186528457113620) (lf 1810525) (lf 1810525)) (lf 2056431)) (node (node (lf 10537361557) (lf 7822176177757792567324) (lf 10537361557) (lf 10537361557)) (node (lf 139100906021037) (lf 9127583752) (lf 139100906021037) (lf 139100906021037)) (node (lf 1892515) (lf 93469628776486) (lf 1892515) (lf 1892515)) (lf 3506485)) (node (node (lf 774711505958748292) (lf 138549740404776) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1810635) (lf 105015709368376) (lf 1810635) (lf 1810635)) (node (lf 140753663541456) (lf 8117414170323392626744) (lf 140753663541456) (lf 140753663541456)) (lf 3162467))))) (node (node (node (node (node (lf 286725) (lf 3244397) (lf 286725) (lf 286725)) (node (lf 30239724216359) (lf 9298113868637915480104) (lf 30239724216359) (lf 30239724216359)) (node (lf 1695823) (lf 945860937725395004) (lf 1695823) (lf 1695823)) (node (lf 17181843664) (lf 7748515317645549535288) (lf 17181843664) (lf 17181843664))) (node (node (lf 11476787339) (lf 1080958479508570156) (lf 11476787339) (lf 11476787339)) (node (lf 7315365933) (lf 136351119769646) (lf 7315365933) (lf 7315365933)) (node (lf 46734814781461) (lf 91268592222216) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130745) (lf 111063962566726) (lf 16712130745) (lf 16712130745))) (node (node (lf 10182836931262867980292) (lf 85771570872336) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 64324987297813) (lf 136354072559706) (lf 64324987297813) (lf 64324987297813)) (node (lf 51133398294557) (lf 7748569341049868779540) (lf 51133398294557) (lf 51133398294557)) (lf 2023615)) (node (node (lf 103914654638229) (lf 774704901304713244) (lf 103914654638229) (lf 103914654638229)) (node (lf 138551150198940) (lf 860285395295158292) (lf 138551150198940) (lf 138551150198940)) (node (lf 1990819) (lf 8117414160427787976742) (lf 1990819) (lf 1990819)) (lf 3277113))) (node (node (node (lf 1597587) (lf 3506553) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 927836086473228332) (lf 1384489) (lf 1384489)) (node (lf 1712209) (lf 14966882372) (lf 1712209) (lf 1712209)) (node (lf 2007157) (lf 9003002001051137835064) (lf 2007157) (lf 2007157))) (node (node (lf 1417349) (lf 12483584058) (lf 1417349) (lf 1417349)) (node (lf 1071961176664260750) (lf 16912449588) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14832803989) (lf 9002857859474782650376) (lf 14832803989) (lf 14832803989)) (node (lf 16846250203) (lf 134153975529546) (lf 16846250203) (lf 16846250203))) (node (node (lf 12282159251) (lf 8855211853688846254096) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925142) (lf 9298122896727891165262) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103053766813) (lf 7305676355290286866468) (lf 139103053766813) (lf 139103053766813)) (lf 17248952545)) (node (node (lf 1319067) (lf 131951865233436) (lf 1319067) (lf 1319067)) (node (lf 1663171) (lf 1098983322371915796) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 101166478721066) (lf 16040911047) (lf 16040911047)) (lf 3424585))) (node (node (node (lf 13221666949) (lf 1335363) (lf 13221666949) (lf 13221666949)) (node (lf 101166412513444) (lf 138550008840236) (lf 101166412513444) (lf 101166412513444)) (node (lf 16175079633) (lf 13959299135) (lf 16175079633) (lf 16175079633)) (node (lf 136905641205973) (lf 111063291478076) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 7600842263877932630150) (lf 15033720928) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1466419) (lf 123157516910646) (lf 1466419) (lf 1466419)) (node (lf 14430036119) (lf 7748371182666264117268) (lf 14430036119) (lf 14430036119)) (node (lf 114852675792886373586534460) (lf 1098999263142969436) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12416458889) (lf 123154966773776) (lf 12416458889) (lf 12416458889)) (node (lf 94902964506261946789871642) (lf 8265123247394833252438) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1843423) (lf 101166076067876) (lf 1843423) (lf 1843423)) (lf 3391773)) (node (node (lf 6509830173) (lf 7600833269868454576168) (lf 6509830173) (lf 6509830173)) (node (lf 963883583311200390) (lf 91266713640998) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1126030764498567338) (lf 945849387484594218) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3227987))) (node (node (node (lf 1140924421) (lf 837759151358033948) (lf 1140924421) (lf 1140924421)) (node (lf 102816082649227) (lf 9150666019036560490540) (lf 102816082649227) (lf 102816082649227)) (node (lf 120410819158163) (lf 884831) (lf 120410819158163) (lf 120410819158163)) (node (lf 16712130775) (lf 8117459212916736180292) (lf 16712130775) (lf 16712130775))) (node (node (lf 5570453523) (lf 981901277938794580) (lf 5570453523) (lf 5570453523)) (node (lf 64325255864371) (lf 131955220676686) (lf 64325255864371) (lf 64325255864371)) (node (lf 104575551798932480008470554) (lf 7674674278363839266836) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 1056879)) (node (node (lf 14698111115) (lf 8855419019271705673744) (lf 14698111115) (lf 14698111115)) (node (lf 68723570860085) (lf 105015306608690) (lf 68723570860085) (lf 68723570860085)) (node (lf 876647) (lf 114360215797796) (lf 876647) (lf 876647)) (lf 3326251)) (node (node (lf 1351717) (lf 8264961092519480180776) (lf 1351717) (lf 1351717)) (node (lf 14698537163) (lf 12819251250) (lf 14698537163) (lf 14698537163)) (node (lf 16040943823) (lf 108863597101106) (lf 16040943823) (lf 16040943823)) (lf 3244381)))) (node (node (node (node (lf 1138821) (lf 3441009) (lf 1138821) (lf 1138821)) (node (lf 100617059377319) (lf 9298140890235679752232) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912858300615) (lf 14966816828) (lf 114912858300615) (lf 114912858300615)) (node (lf 7718199347) (lf 9002893914660080746552) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537279627) (lf 13087653934) (lf 10537279627) (lf 10537279627)) (node (lf 12684992683) (lf 8855419035764380090414) (lf 12684992683) (lf 12684992683)) (node (lf 64327672045589) (lf 6936777487219280986120) (lf 64327672045589) (lf 64327672045589)) (node (lf 1153058410315284664) (lf 9002947965552190685254) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10537312403) (lf 9297861653864642740240) (lf 10537312403) (lf 10537312403)) (node (lf 1499191) (lf 138553498501216) (lf 1499191) (lf 1499191)) (node (lf 68725987057693) (lf 115458653700116) (lf 68725987057693) (lf 68725987057693)) (lf 2105473)) (node (node (lf 121508719730837) (lf 95667980976156) (lf 121508719730837) (lf 121508719730837)) (node (lf 516151) (lf 882786897200971796) (lf 516151) (lf 516151)) (node (lf 7315693637) (lf 107763280150566) (lf 7315693637) (lf 7315693637)) (lf 3522875))) (node (node (node (lf 4630585349) (lf 3391869) (lf 4630585349) (lf 4630585349)) (node (lf 3825541159) (lf 1080958476085526572) (lf 3825541159) (lf 3825541159)) (node (lf 62128917192783) (lf 990900776048754758) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727597867061) (lf 7305793462074738245692) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3154255887) (lf 963872585778118714) (lf 3154255887) (lf 3154255887)) (node (lf 3154485265) (lf 1008922871206674484) (lf 3154485265) (lf 3154485265)) (node (lf 134705007206549) (lf 7748569334452799012872) (lf 134705007206549) (lf 134705007206549)) (node (lf 2072701) (lf 120960238452816) (lf 2072701) (lf 2072701))) (node (node (lf 14429905047) (lf 8855220860888101011472) (lf 14429905047) (lf 14429905047)) (node (lf 31339772813353) (lf 9298167932724164952142) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101304989) (lf 6789203550022498926628) (lf 15101304989) (lf 15101304989)) (lf 3285391)) (node (node (lf 1826977) (lf 8265096193911231774748) (lf 1826977) (lf 1826977)) (node (lf 15369674949) (lf 882795693293994020) (lf 15369674949) (lf 15369674949)) (node (lf 15503777959) (lf 846770195682263082) (lf 15503777959) (lf 15503777959)) (lf 3195211))) (node (node (node (lf 4765048839) (lf 837759150552727568) (lf 4765048839) (lf 4765048839)) (node (lf 101166412497032) (lf 9298086849239174463532) (lf 101166412497032) (lf 101166412497032)) (node (lf 1080987069898670224) (lf 990907373118521426) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1135043461982863572) (lf 936852083834486844) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 5435957257) (lf 16644333688) (lf 5435957257) (lf 5435957257)) (node (lf 102816619585683) (lf 8265123229802647207990) (lf 102816619585683) (lf 102816619585683)) (node (lf 1761493) (lf 9002749779680795328532) (lf 1761493) (lf 1761493)) (lf 141304224719069)) (node (node (lf 828750302433935496) (lf 7896134284241535614992) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 103916399648923) (lf 8855446079352376918102) (lf 103916399648923) (lf 103916399648923)) (node (lf 1843297) (lf 103365099356196) (lf 1843297) (lf 1843297)) (lf 3359007)) (node (node (lf 15100813469) (lf 783718697629237288) (lf 15100813469) (lf 15100813469)) (node (lf 5436399685) (lf 882810541734133802) (lf 5436399685) (lf 5436399685)) (node (lf 13429734148749317144620) (lf 7674674294856513683506) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3490133))) (node (node (node (lf 11342520455) (lf 954852741669879836) (lf 11342520455) (lf 11342520455)) (node (lf 8633913991695816810658) (lf 837765192095268910) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 133605092909203) (lf 16375513183) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577781975) (lf 111063828348996) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161191059) (lf 1135023665269669972) (lf 14161191059) (lf 14161191059)) (node (lf 29140480991253) (lf 119860995244116) (lf 29140480991253) (lf 29140480991253)) (node (lf 120410684874907) (lf 103364025614356) (lf 120410684874907) (lf 120410684874907)) (lf 115457138689183988937637950)) (node (node (lf 51131384569877) (lf 9298167898639304491024) (lf 51131384569877) (lf 51131384569877)) (node (lf 33538661785629) (lf 120959097626716) (lf 33538661785629) (lf 33538661785629)) (node (lf 1925349) (lf 9002956954059747770404) (lf 1925349) (lf 1925349)) (lf 3211569)) (node (node (lf 88255274378863047984037892) (lf 113260972589096) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14698504331) (lf 1098983324385181746) (lf 14698504331) (lf 14698504331)) (node (lf 16040714415) (lf 9002947954557074407474) (lf 16040714415) (lf 16040714415)) (lf 3375457)))) (node (node (node (node (lf 1138823) (lf 3424627) (lf 1138823) (lf 1138823)) (node (lf 127005875314855) (lf 783720896652492844) (lf 127005875314855) (lf 127005875314855)) (node (lf 131405532717255) (lf 909834889686761540) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662547) (lf 909828287046959160) (lf 16443662547) (lf 16443662547))) (node (node (lf 1417355) (lf 138549404860468) (lf 1417355) (lf 1417355)) (node (lf 3154468903) (lf 954865381221548084) (lf 3154468903) (lf 3154468903)) (node (lf 14295916741) (lf 7748461248061741924360) (lf 14295916741) (lf 14295916741)) (node (lf 8389615675) (lf 120959567364166) (lf 8389615675) (lf 8389615675))) (node (node (lf 14295408773) (lf 8264898028930557345808) (lf 14295408773) (lf 14295408773)) (node (lf 93696104730989123407757334) (lf 7896161339924160348238) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101305051) (lf 9932996628) (lf 15101305051) (lf 15101305051)) (lf 8658034801)) (node (node (lf 270359) (lf 1134992876326256668) (lf 270359) (lf 270359)) (node (lf 1564847) (lf 945860935041040404) (lf 1564847) (lf 1564847)) (node (lf 6778560549) (lf 114360350015526) (lf 6778560549) (lf 6778560549)) (lf 3547567))) (node (node (node (lf 1122437) (lf 3359103) (lf 1122437) (lf 1122437)) (node (lf 2751766537) (lf 102266124582956) (lf 2751766537) (lf 2751766537)) (node (lf 6510223377) (lf 108858899685446) (lf 6510223377) (lf 6510223377)) (node (lf 68727329169461) (lf 107764756545596) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9731956871) (lf 13825761358) (lf 9731956871) (lf 9731956871)) (node (lf 7583686673) (lf 1008926169741606964) (lf 7583686673) (lf 7583686673)) (node (lf 65426780905495) (lf 9127690248) (lf 65426780905495) (lf 65426780905495)) (node (lf 70926889558077) (lf 134154378182736) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 1237129) (lf 1080943082922737680) (lf 1237129) (lf 1237129)) (node (lf 11511308765289750364200) (lf 8855401042256591503444) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 139103053717661) (lf 7674647265562168016932) (lf 139103053717661) (lf 139103053717661)) (lf 3408145)) (node (node (lf 1826971) (lf 9298122869240100470812) (lf 1826971) (lf 1826971)) (node (lf 5839118407) (lf 11006631972) (lf 5839118407) (lf 5839118407)) (node (lf 7315742795) (lf 882798992701292586) (lf 7315742795) (lf 7315742795)) (lf 3342667))) (node (node (node (lf 13355786375) (lf 927831143100301328) (lf 13355786375) (lf 13355786375)) (node (lf 90068884532267570048622626) (lf 9298113870836938735660) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 50033618214931) (lf 115461539594322) (lf 50033618214931) (lf 50033618214931)) (node (lf 2023543) (lf 9002956967253887303740) (lf 2023543) (lf 2023543))) (node (node (lf 10805715081) (lf 954876381639639118) (lf 10805715081) (lf 10805715081)) (node (lf 837769598262853778) (lf 119859250413626) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16711950549) (lf 6936777493816350752788) (lf 16711950549) (lf 16711950549)) (lf 1153060609606975708)) (node (node (lf 6107389979) (lf 8043735258429244735504) (lf 6107389979) (lf 6107389979)) (node (lf 7010609527555859234970) (lf 9150593986731289870426) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 106390194929471084095471648) (lf 107763145932836) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3227941)) (node (node (lf 303139) (lf 837761893560385576) (lf 303139) (lf 303139)) (node (lf 180325276237892) (lf 11409285162) (lf 180325276237892) (lf 180325276237892)) (node (lf 1957999) (lf 9002839868166017318962) (lf 1957999) (lf 1957999)) (lf 3473751))) (node (node (node (lf 11342585993) (lf 774711505823563816) (lf 11342585993) (lf 11342585993)) (node (lf 1417261) (lf 100067235512366) (lf 1417261) (lf 1417261)) (node (lf 8929188018558074372242) (lf 6567707497755597504520) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2039929) (lf 936856481880997956) (lf 2039929) (lf 2039929))) (node (node (lf 14161240211) (lf 1135024764781297750) (lf 14161240211) (lf 14161240211)) (node (lf 33538930286613) (lf 138552693194836) (lf 33538930286613) (lf 33538930286613)) (node (lf 9224371956933029675162) (lf 9002893894868871446548) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2105567)) (node (node (lf 10478164998020239958042) (lf 756690502795198492) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 11658900734477227950124) (lf 990866691188293640) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1925351) (lf 134151425392676) (lf 1925351) (lf 1925351)) (lf 3195187)) (node (node (lf 125905692598437) (lf 123156577386536) (lf 125905692598437) (lf 125905692598437)) (node (lf 1712331) (lf 12819300408) (lf 1712331) (lf 1712331)) (node (lf 8657969261) (lf 134152364916786) (lf 8657969261) (lf 8657969261)) (lf 3490145)))) (node (node (node (node (lf 1204363) (lf 3408249) (lf 1204363) (lf 1204363)) (node (lf 8486322024707362447522) (lf 8264925065921484406828) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8191291231262545068174) (lf 990899682979577924) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846315731) (lf 8117513249515194957880) (lf 16846315731) (lf 16846315731))) (node (node (lf 1286289) (lf 927841589735833654) (lf 1286289) (lf 1286289)) (node (lf 131403384971407) (lf 14630469684) (lf 131403384971407) (lf 131403384971407)) (node (lf 134704470319301) (lf 7305757404690416893960) (lf 134704470319301) (lf 134704470319301)) (node (lf 16980599003) (lf 134153707094086) (lf 16980599003) (lf 16980599003))) (node (node (lf 1237139) (lf 7600833256674315042832) (lf 1237139) (lf 1237139)) (node (lf 135802102669479) (lf 8043744299713359953998) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103053766869) (lf 6936723459416915230756) (lf 139103053766869) (lf 139103053766869)) (lf 17249050865)) (node (node (lf 221199) (lf 116558702215196) (lf 221199) (lf 221199)) (node (lf 614467) (lf 9932890132) (lf 614467) (lf 614467)) (node (lf 134155788124324) (lf 134151559610406) (lf 134155788124324) (lf 134155788124324)) (lf 3293509))) (node (node (node (lf 1220741) (lf 3473791) (lf 1220741) (lf 1220741)) (node (lf 92919941079177) (lf 119858310889516) (lf 92919941079177) (lf 92919941079177)) (node (lf 16174948559) (lf 14966931530) (lf 16174948559) (lf 16174948559)) (node (lf 136905641320661) (lf 108864268189756) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 13892706443) (lf 14362632278) (lf 13892706443) (lf 13892706443)) (node (lf 7583637521) (lf 102266795671606) (lf 7583637521) (lf 7583637521)) (node (lf 14430134471) (lf 6936714443421567451156) (lf 14430134471) (lf 14430134471)) (node (lf 68726792364093) (lf 14093746258) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1319061) (lf 113259361976336) (lf 1319061) (lf 1319061)) (node (lf 16711622825) (lf 9298140914424935563348) (lf 16711622825) (lf 16711622825)) (node (lf 794719) (lf 6936804524210208047140) (lf 794719) (lf 794719)) (lf 3277077)) (node (node (lf 1564815) (lf 8855446047466539712540) (lf 1564815) (lf 1564815)) (node (lf 127008023109831) (lf 1098983323445657636) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943787) (lf 111062083518506) (lf 16040943787) (lf 16040943787)) (lf 3457359))) (node (node (node (lf 13355901063) (lf 1008895936393117712) (lf 13355901063) (lf 13355901063)) (node (lf 96218878664843) (lf 8855419034664868462636) (lf 96218878664843) (lf 96218878664843)) (node (lf 102158438020456222074355730) (lf 14967079004) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121147447) (lf 12617351228) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 1008919579315667022) (lf 1204243) (lf 1204243)) (node (lf 8929061901273685835922) (lf 138550948364346) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 136354475983060) (lf 97866467393556) (lf 136354475983060) (lf 136354475983060)) (lf 1139548161054572732)) (node (node (lf 14698127515) (lf 8043744265628499492880) (lf 14698127515) (lf 14698127515)) (node (lf 9224227823600260169882) (lf 9298240000213807661152) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101206689) (lf 9002902910864219226148) (lf 15101206689) (lf 15101206689)) (lf 3162407)) (node (node (lf 1351843) (lf 1008898681950601256) (lf 1351843) (lf 1351843)) (node (lf 12175328519692063694914) (lf 1098983323848310826) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175194347) (lf 103366038880306) (lf 16175194347) (lf 16175194347)) (lf 3391835))) (node (node (node (lf 1171595) (lf 11543085091) (lf 1171595) (lf 1171595)) (node (lf 59926403964965) (lf 117659421818926) (lf 59926403964965) (lf 59926403964965)) (node (lf 51132995625029) (lf 6567779555349635563528) (lf 51132995625029) (lf 51132995625029)) (node (lf 1693419988264583224) (lf 9003002007648207601732) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 29139004465171) (lf 1080987066810892384) (lf 29139004465171) (lf 29139004465171)) (node (lf 64325255864341) (lf 136353804124246) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332555817045) (lf 108861583835156) (lf 53332555817045) (lf 53332555817045)) (lf 2056415)) (node (node (lf 103914386186389) (lf 8043537106642709839900) (lf 103914386186389) (lf 103914386186389)) (node (lf 139100906021021) (lf 14966390792) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990891) (lf 6789203551122010554406) (lf 1990891) (lf 1990891)) (lf 3359031)) (node (node (lf 8412490009117514285188) (lf 7822347321140702724136) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1712325) (lf 101162318291000) (lf 1712325) (lf 1712325)) (node (lf 17181843694) (lf 103366441533496) (lf 17181843694) (lf 17181843694)) (lf 3309923))))) (node (node (node (node (node (lf 155659) (lf 3309933) (lf 155659) (lf 155659)) (node (lf 56628540203047) (lf 8265105207707556298792) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535523139655) (lf 990896933999181884) (lf 44535523139655) (lf 44535523139655)) (node (lf 1990771) (lf 8117450199120411656248) (lf 1990771) (lf 1990771))) (node (node (lf 11476885643) (lf 1135001675037114412) (lf 11476885643) (lf 11476885643)) (node (lf 59927477723173) (lf 138550143057966) (lf 59927477723173) (lf 59927477723173)) (node (lf 64327135158293) (lf 747672312182259720) (lf 64327135158293) (lf 64327135158293)) (node (lf 17249018101) (lf 8117504250012521594950) (lf 17249018101) (lf 17249018101))) (node (node (lf 10182981046450943836164) (lf 7822122127965194256400) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 93091568025198314593337380) (lf 138553095848026) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 68725718605853) (lf 8117504222524730900500) (lf 68725718605853) (lf 68725718605853)) (lf 1958111)) (node (node (lf 12684894365) (lf 94568469331996) (lf 12684894365) (lf 12684894365)) (node (lf 1135011022429847708) (lf 801722103908155412) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 8929278100447367282850) (lf 103365233573926) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359035))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2751782949) (lf 954857684640104492) (lf 2751782949) (lf 2751782949)) (node (lf 6510223439) (lf 107764958199876) (lf 6510223439) (lf 6510223439)) (node (lf 68727329415253) (lf 12348915768) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1417373) (lf 13087752250) (lf 1417373) (lf 1417373)) (node (lf 1071961176664227982) (lf 1008919572671742004) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16443416773) (lf 107761266884616) (lf 16443416773) (lf 16443416773)) (node (lf 16846250171) (lf 8117513262709334491216) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429642899) (lf 9297933711458680799248) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361651826838) (lf 8265123242996786741326) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305045) (lf 7674611236765148987428) (lf 15101305045) (lf 15101305045)) (lf 1157563659344281824)) (node (node (lf 1319063) (lf 136349911810076) (lf 1319063) (lf 1319063)) (node (lf 1728707) (lf 860280998322323492) (lf 1728707) (lf 1728707)) (node (lf 16040911015) (lf 828755797172748330) (lf 16040911015) (lf 16040911015)) (lf 3457353))) (node (node (node (lf 13221798021) (lf 117658683621443) (lf 13221798021) (lf 13221798021)) (node (lf 92919873962120) (lf 8043708252224643252268) (lf 92919873962120) (lf 92919873962120)) (node (lf 15101206673) (lf 13960208464) (lf 15101206673) (lf 15101206673)) (node (lf 139104664461525) (lf 909830486070214716) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1187857) (lf 15033983072) (lf 1187857) (lf 1187857)) (node (lf 32439284441139) (lf 131953610063926) (lf 32439284441139) (lf 32439284441139)) (node (lf 9076798001593970114710) (lf 8117306064141126238228) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067245789) (lf 16375513196) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1319049) (lf 131951059927056) (lf 1319049) (lf 1319049)) (node (lf 94905178124558541550665754) (lf 8855419057754612645974) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827035) (lf 828752498637864996) (lf 1827035) (lf 1827035)) (lf 3440925)) (node (node (lf 6509830161) (lf 7822194198753371848744) (lf 6509830161) (lf 6509830161)) (node (lf 1035941177349128326) (lf 860285396771553322) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 68727060930661) (lf 11409391658) (lf 68727060930661) (lf 68727060930661)) (lf 3277139))) (node (node (node (lf 2751602697) (lf 10940022812) (lf 2751602697) (lf 2751602697)) (node (lf 129205167055019) (lf 9298239971626505338924) (lf 129205167055019) (lf 129205167055019)) (node (lf 133604958691475) (lf 1826924) (lf 133604958691475) (lf 133604958691475)) (node (lf 16712130743) (lf 108864805060676) (lf 16712130743) (lf 16712130743))) (node (node (lf 10134659219) (lf 1008922875703066708) (lf 10134659219) (lf 10134659219)) (node (lf 33538661834789) (lf 136353267253326) (lf 33538661834789) (lf 33538661834789)) (node (lf 104576584825608357357961242) (lf 8117396136133673811988) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1007735)) (node (node (lf 14698373275) (lf 9298140877041540218896) (lf 14698373275) (lf 14698373275)) (node (lf 33539064438813) (lf 105015709261880) (lf 33539064438813) (lf 33539064438813)) (node (lf 942187) (lf 936838889694953508) (lf 942187) (lf 942187)) (lf 3359023)) (node (node (lf 29140078370853) (lf 102265856147496) (lf 29140078370853) (lf 29140078370853)) (node (lf 15772278987) (lf 11946156082) (lf 15772278987) (lf 15772278987)) (node (lf 16040943791) (lf 9002902918560800620594) (lf 16040943791) (lf 16040943791)) (lf 3277149)))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 1204357) (lf 1204357)) (node (lf 96218610196615) (lf 8855446054063609479208) (lf 96218610196615) (lf 96218610196615)) (node (lf 131405666967751) (lf 105015977803836) (lf 131405666967751) (lf 131405666967751)) (node (lf 111830139851395719213236274) (lf 108863999754296) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1187979) (lf 1335348) (lf 1187979) (lf 1187979)) (node (lf 12684992677) (lf 12214255668) (lf 12684992677) (lf 12684992677)) (node (lf 64327135043605) (lf 7231925392399170682888) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056315) (lf 8117513257211776352326) (lf 2056315) (lf 2056315))) (node (node (lf 14295408787) (lf 756683905725431824) (lf 14295408787) (lf 14295408787)) (node (lf 31339772796967) (lf 136355548954736) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718556701) (lf 120956211920916) (lf 68725718556701) (lf 68725718556701)) (lf 8658067577)) (node (node (lf 14832607389) (lf 8855220867485170778140) (lf 14832607389) (lf 14832607389)) (node (lf 516143) (lf 891817739512496148) (lf 516143) (lf 516143)) (node (lf 7315693605) (lf 882796793678037030) (lf 7315693605) (lf 7315693605)) (lf 3178813))) (node (node (node (lf 2483200005) (lf 3416479) (lf 2483200005) (lf 2483200005)) (node (lf 2751782921) (lf 1135001672419278892) (lf 2751782921) (lf 2751782921)) (node (lf 53331750412305) (lf 13289119814) (lf 53331750412305) (lf 53331750412305)) (node (lf 66528306045013) (lf 7674728343549600366652) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 5301739535) (lf 981886984287633466) (lf 5301739535) (lf 5301739535)) (node (lf 7583686701) (lf 1135023662652096564) (lf 7583686701) (lf 7583686701)) (node (lf 134704470204565) (lf 114358336749576) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727732084845) (lf 990906274479308880) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12416376981) (lf 9664102416) (lf 12416376981) (lf 12416376981)) (node (lf 66524279136309) (lf 9298239990318203011150) (lf 66524279136309) (lf 66524279136309)) (node (lf 139103322218653) (lf 6936777502612443775012) (lf 139103322218653) (lf 139103322218653)) (lf 3293443)) (node (node (lf 1269911) (lf 9298113862040845713436) (lf 1269911) (lf 1269911)) (node (lf 15369543813) (lf 990896932388569124) (lf 15369543813) (lf 15369543813)) (node (lf 1108016365720617126) (lf 9002857878166480322602) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3244363))) (node (node (node (lf 9597689991) (lf 10939924496) (lf 9597689991) (lf 9597689991)) (node (lf 1400875) (lf 8043735273822407524396) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 14094426194) (lf 1728595) (lf 1728595)) (node (lf 1117027414004498644) (lf 9002947960054632546364) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10035389081661512728584) (lf 16644595832) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 133603213631667) (lf 113262180548666) (lf 133603213631667) (lf 133603213631667)) (node (lf 16711950551) (lf 91269397528596) (lf 16711950551) (lf 16711950551)) (lf 141304224719037)) (node (node (lf 1269787) (lf 8265069165716397735952) (lf 1269787) (lf 1269787)) (node (lf 138001394393267) (lf 9298167937122211463254) (lf 138001394393267) (lf 138001394393267)) (node (lf 12987084341976450695248) (lf 9002857874867945439268) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3490079)) (node (node (lf 1319057) (lf 95668786282536) (lf 1319057) (lf 1319057)) (node (lf 4765294601) (lf 909832139498405930) (lf 4765294601) (lf 4765294601)) (node (lf 13429788193594314407980) (lf 8117396152626348228658) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3359063))) (node (node (node (lf 9731907717) (lf 963859940924637212) (lf 9731907717) (lf 9731907717)) (node (lf 8633859947400709554314) (lf 11677368366) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 133605361344659) (lf 16376389748) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577781943) (lf 9002920942854914785348) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013723795) (lf 1008923975214694486) (lf 12013723795) (lf 12013723795)) (node (lf 64324987412517) (lf 123159530176596) (lf 64324987412517) (lf 64324987412517)) (node (lf 138003407855771) (lf 9002857866071852417044) (lf 138003407855771) (lf 138003407855771)) (lf 2105595)) (node (node (lf 10478020867438799962132) (lf 9150666003643397701648) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 68723570810925) (lf 1826879) (lf 68723570810925) (lf 68723570810925)) (node (lf 1990885) (lf 120957285662756) (lf 1990885) (lf 1990885)) (lf 3244337)) (node (node (lf 88255274414891845003001860) (lf 116559507521576) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8634058124478159274122) (lf 882806688410271800) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8855513644349823500462) (lf 120958225186866) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3408225)))) (node (node (node (node (lf 1204359) (lf 3277173) (lf 1204359) (lf 1204359)) (node (lf 127004935774343) (lf 6715398563727063498796) (lf 127004935774343) (lf 127004935774343)) (node (lf 113813078204559) (lf 909834883244310596) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662515) (lf 7748569360841078079544) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537279621) (lf 837769597188259894) (lf 10537279621) (lf 10537279621)) (node (lf 91277957943849737030778894) (lf 13825065012) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16443416787) (lf 8117396129536604045320) (lf 16443416787) (lf 16443416787)) (node (lf 8255135803) (lf 990900776921169990) (lf 8255135803) (lf 8255135803))) (node (node (lf 954848892909928580) (lf 8855193839290336739344) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101717107957927) (lf 8043735292514105196622) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103322218715) (lf 134150351650836) (lf 139103322218715) (lf 139103322218715)) (lf 8658034785)) (node (node (lf 270351) (lf 100066027552796) (lf 270351) (lf 270351)) (node (lf 1597507) (lf 990896931314827284) (lf 1597507) (lf 1597507)) (node (lf 16443547845) (lf 936839989206581286) (lf 16443547845) (lf 16443547845)) (lf 3178821))) (node (node (node (lf 10000343173) (lf 3383707) (lf 10000343173) (lf 10000343173)) (node (lf 31338833158153) (lf 113261241024556) (lf 31338833158153) (lf 31338833158153)) (node (lf 7583965201) (lf 990902975072010314) (lf 7583965201) (lf 7583965201)) (node (lf 112434528969722038816768052) (lf 9002893916859104002108) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 11745239183) (lf 13826023502) (lf 11745239183) (lf 11745239183)) (node (lf 3020234769) (lf 1135026961187029044) (lf 3020234769) (lf 3020234769)) (node (lf 12618104422856248672326) (lf 134149546344456) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 68727329366109) (lf 1098992666073202768) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1515671) (lf 100065222246416) (lf 1515671) (lf 1515671)) (node (lf 12416639145) (lf 9298122900026426048596) (lf 12416639145) (lf 12416639145)) (node (lf 16980353181) (lf 8117369123332002562084) (lf 16980353181) (lf 16980353181)) (lf 3457297)) (node (node (lf 1237135) (lf 8265123215508996046876) (lf 1237135) (lf 1237135)) (node (lf 6912860231) (lf 14966620196) (lf 6912860231) (lf 6912860231)) (node (lf 7315742763) (lf 8117459198623085019178) (lf 7315742763) (lf 7315742763)) (lf 3359055))) (node (node (node (lf 11208351879) (lf 954852740864573456) (lf 11208351879) (lf 11208351879)) (node (lf 90068884478223274941366282) (lf 8855401020266358947884) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102158438020456222141603906) (lf 115455969452114) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121147507) (lf 120958896275516) (lf 8121147507) (lf 8121147507))) (node (node (lf 14026940553) (lf 963883580894396494) (lf 14026940553) (lf 14026940553)) (node (lf 1089973376620322978) (lf 123157785346106) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1843413) (lf 7231925398996240449556) (lf 1843413) (lf 1843413)) (lf 1153060609606975676)) (node (node (lf 10537361555) (lf 8265096187314162008080) (lf 10537361555) (lf 10537361555)) (node (lf 9224227824150620029098) (lf 9298167939321234718810) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12987084341976450596896) (lf 882795694166409252) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3260709)) (node (node (lf 319523) (lf 11274715176) (lf 319523) (lf 319523)) (node (lf 180325276237832) (lf 14966669354) (lf 180325276237832) (lf 180325276237832)) (node (lf 7584211023) (lf 7231970451485188653106) (lf 7584211023) (lf 7584211023)) (lf 3490135))) (node (node (node (lf 756683911430455428) (lf 819747502097350696) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3020251173) (lf 102266258800686) (lf 3020251173) (lf 3020251173)) (node (lf 8929206032956583854226) (lf 7231790284410349322248) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 66528440393785) (lf 115461874925636) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14161436819) (lf 1008926174237950042) (lf 14161436819) (lf 14161436819)) (node (lf 64325524332597) (lf 119861129461846) (lf 64325524332597) (lf 64325524332597)) (node (lf 9224371956933029609626) (lf 7674737328758622568468) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2105535)) (node (node (lf 10478164998020038606868) (lf 6862945485923151052828) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 95509714816837451367415836) (lf 9127321608) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1990887) (lf 1098968476817391652) (lf 1990887) (lf 1990887)) (lf 3375413)) (node (node (lf 125905424130181) (lf 131952670539816) (lf 125905424130181) (lf 125905424130181)) (node (lf 14832722117) (lf 12348809272) (lf 14832722117) (lf 14832722117)) (node (lf 7584194641) (lf 7231970454783723536440) (lf 7584194641) (lf 7584194641)) (lf 3514795)))) (node (node (node (node (lf 1335435) (lf 3424633) (lf 1335435) (lf 1335435)) (node (lf 8486285992611741450374) (lf 9297942734051098345516) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8781650092566125297806) (lf 990899676537126980) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846315699) (lf 115461069619256) (lf 16846315699) (lf 16846315699))) (node (node (lf 1417361) (lf 954863187500105782) (lf 1417361) (lf 1417361)) (node (lf 131403384938639) (lf 15033172020) (lf 131403384938639) (lf 131403384938639)) (node (lf 117112149942421) (lf 7674692286165279014920) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980598971) (lf 114362765934666) (lf 16980598971) (lf 16980598971))) (node (node (lf 1237127) (lf 7895981161854204739600) (lf 1237127) (lf 1237127)) (node (lf 135801968418983) (lf 8265105228598277226574) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510733455517) (lf 91270471270436) (lf 121510733455517) (lf 121510733455517)) (lf 17249050849)) (node (node (lf 778267) (lf 117658213859356) (lf 778267) (lf 778267)) (node (lf 680003) (lf 14966489108) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 6789203553321033809962) (lf 1892455) (lf 1892455)) (lf 3342661))) (node (node (node (lf 1351813) (lf 3506559) (lf 1351813) (lf 1351813)) (node (lf 101716168335497) (lf 123156845821996) (lf 101716168335497) (lf 101716168335497)) (node (lf 14027448465) (lf 111057922941002) (lf 14027448465) (lf 14027448465)) (node (lf 139104664576213) (lf 891816087560699964) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 11745222791) (lf 14362894422) (lf 11745222791) (lf 11745222791)) (node (lf 1369119578441187344) (lf 113261912113206) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 16577650899) (lf 7231862348601457147924) (lf 16577650899) (lf 16577650899)) (node (lf 114852675792889672658419804) (lf 134154512400466) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12416360585) (lf 116557896908816) (lf 12416360585) (lf 12416360585)) (node (lf 136351858475176) (lf 8855446078252865290324) (lf 136351858475176) (lf 136351858475176)) (node (lf 778331) (lf 7231952429390097743908) (lf 778331) (lf 778331)) (lf 3293461)) (node (node (lf 1826959) (lf 9298167905236374257692) (lf 1826959) (lf 1826959)) (node (lf 118211393151111) (lf 12819152934) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846250187) (lf 9002920928561263624234) (lf 16846250187) (lf 16846250187)) (lf 3490127))) (node (node (node (lf 13356032135) (lf 1080953530431176720) (lf 13356032135) (lf 13356032135)) (node (lf 129204361732267) (lf 9298140892434703007788) (lf 129204361732267) (lf 129204361732267)) (node (lf 120410953392339) (lf 120953527591004) (lf 120410953392339) (lf 120410953392339)) (node (lf 7986667575) (lf 134153036005436) (lf 7986667575) (lf 7986667575))) (node (node (lf 1543675923) (lf 1080977171206242382) (lf 1543675923) (lf 1543675923)) (node (lf 33538930286643) (lf 116562057658446) (lf 33538930286643) (lf 33538930286643)) (node (lf 1794139) (lf 9002812830075578630164) (lf 1794139) (lf 1794139)) (lf 1153060609204125884)) (node (node (lf 12550627475) (lf 8265105194513416765456) (lf 12550627475) (lf 12550627475)) (node (lf 1548349) (lf 9298276037806919712880) (lf 1548349) (lf 1548349)) (node (lf 9445746397716005126304) (lf 111061680865316) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3211559)) (node (node (lf 1368227) (lf 1080956277062271016) (lf 1368227) (lf 1368227)) (node (lf 12175328513094792527882) (lf 860290894866645042) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194343) (lf 9002857882564526833714) (lf 16175194343) (lf 16175194343)) (lf 3490139))) (node (node (node (lf 1269899) (lf 11544059948) (lf 1269899) (lf 1269899)) (node (lf 59927477723179) (lf 119858445107246) (lf 59927477723179) (lf 59927477723179)) (node (lf 64327672045651) (lf 7231862342004387381256) (lf 64327672045651) (lf 64327672045651)) (node (lf 1693423836756623416) (lf 13154222148) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 29139004465157) (lf 1135030262339436640) (lf 29139004465157) (lf 29139004465157)) (node (lf 33538661720085) (lf 138552827412566) (lf 33538661720085) (lf 33538661720085)) (node (lf 68725987057755) (lf 891794097328144404) (lf 68725987057755) (lf 68725987057755)) (lf 2056383)) (node (node (lf 12684861595) (lf 8264898035527627112476) (lf 12684861595) (lf 12684861595)) (node (lf 139100905906333) (lf 1098983321566609416) (lf 139100905906333) (lf 139100905906333)) (node (lf 1925315) (lf 101166210285606) (lf 1925315) (lf 1925315)) (lf 3424567)) (node (node (lf 1026913085091496068) (lf 8265069178910537269288) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1810641) (lf 1098983324787834936) (lf 1810641) (lf 1810641)) (node (lf 16175186128) (lf 846777892263657528) (lf 16175186128) (lf 16175186128)) (lf 3342691))))))
set_option maxRecDepth 524288 in
private def p32260 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ece2cd87b285470e5415142a9872a0aa20ffc1dd03fd07ee0ee81fa8847152c211426b83c209aa137c1e104dd09b60f0826c89e3151c27843ef874a0fba329c1e30ca510762a5841c8837152c20d44218a961082191c39306450c9e1c9832686530e4c1944471874e11c21aec39106b90d5e1c8835686ab0e441aa422183be088210ec1df0439088e0ef822284e307841384edf810a3b7a16ac1e305a90b660f182d888f30e9c23c4473874e11ca10dc1df04350f261d183c8898f1524263432187260c82192c39306490b760f182dc85af078c16b42db83c60b6a139c1e104e50f2e1d183ca878f0e8c1e343c387460f0a1e2c3a3078911de1d3847689f3151c27c44f58a8e13d2279c54709e513de2a384f68abf15142af4fd787463f5a7eac33b1fa93e761d38f9c9f0f07847c34feb8b323d527b9c1dd1ee53cd60f18f349e330e4c78c4fe981b6015c10f42a5843608842d382a49fcf03b408b4fe58aee192a3c0c7810faf1fdc3eb477f90421dfa7f1c5e30bf93f860e780da9fbf086c10e800b0ad607fa7eec0570af2087a7edc5ab0d193f66385829f03813f5e02f85ad079515e605f80bb004d006e2bc801b043d3f561c9866702420c9276cc1631db13f4e15b82b9128d11d61d384749fa30e5405b8f069f9f123c2438e769f9b059405981c09f971c5c2858fb51f9307143fc81730e971e543a54fc782aa1a5c22884e69f8b073c0a64f918d3e0d5a6a9cf911aa232fc2408d528aaf14f42ab43b180760ec27e1c5490a8a13727e0c5df0bba161a7dfc39302420c827dec157004d3eee29e87170aa63ee633c8fb78fe2207e410881e9f6b14f40e2850b0aa53d8e4f789f108a227ca75dcaf115f611445814e7d8b363d8a689cd131cfa121475d4fb38de21be436a44758c4211d27d8c71d0dad3ebe6778e55090a38da23ac0f708e93eb638e8f391f36161a272c15308a213921acc39106b13eae0d281af02991d963c98764835b06b40dd814c9f533e647d3c1c9035e06427d2c0ed08ed3e8e7cd8f9e9f431bcc36d4f9f80a608827cec5470a9211c27cdc5ab0b4e1c2a165c25b06ad076e0ed82ca9f3307240a64f97856a2a127cac3a701da11d27c9c4851ca13e467c88cc508fa331a7c8c48b090a35aa7c7c5b703b209fc7924f398e3a3ce27c6c3a708e93e2e090832686b70e441ad4f8987221a7c1ad4f878b86022c1384f858e1e18b436042a7872a0a9a100c1dd0b3208027c1c2a31f0317ac2f385869eff1c443604f7d8722184c30b835c9ef70e44309861706ad3de60ec807b04b13dde0ee828f1ed13dd62c683aa8f3b1fac3ce4f738b36011c0ff4f718b32192a7b7c0e3005e0c142438f111edb3c34084473f8fd61cfa7b5c03f03f53da601f82009ecf1b4c7b2c4a30c991d063c987409ec7011c0fe4ee38b5a3b8a7b0c10302e53d7e29e8719087215523e3c58b0f8d3d7677b87529eb73d0c38d870a9eb30e8c2a5854907953d5e0e98f4084af01ec12b4773904e1dca7aac1dd008607fa7a9c2b312513a0e2c9858f1d05355e6ab858b1ab13d4607b847886270e341894f4f8746016406183ca85a3009c77482d106493d3601f81fc9e97009c0ab81c08ecf20dc3b34f498a7a15540b88f478fde3d1641787449e871a6c34c85869e8302dc06d4f3f8b7617ba0fec1dd03f9087e0ef821e9dc7077c771441f8a96030c20f47f58fee1fd279ec03d1e06009a79dc69702aa0d1a79cc5dd0e153cde2a383910d521c2a79ac62101ee0b62792c5691e4a1742799c0870af615e42ba827302be009a798c5e30c013cbe34f870a9e5b1c7436a4f2b900a1d52794c69d0da93c9e2b8856b078d3c9640088270ff53c8e35b848d0c713c862da85cc9e3f02a40bd818303813c761a881c09e371e64402c819100903560c380d501513c66338812d06491eae3d588270f2d3c5e2c88031091e0eaa78ac61f0d520b6a789c48701c6042a788c593060a07c2787c1c50346154c3a688370fd93c363ab873d90161cf2785c43d1e1317843004f078bc60a9a2e9c69d09e9173e04080a88ac3174c2b085ce8c0b04bc0e045ff8bfe1bcc3024f058b6a1742781c0e901ce070220fc5ed083d3c061ca82a48dbf152c2f684228dbb1b7437786de9db7078c76d4eff9dd6070277ec54b083d3bee77381c08f67166474047618f661d8277cc8270f553bde4138760800b001400085b704ad1f1e35c85d08f43048c0e0472d8e5a1f1a395c72b0f411d8e2cd8ef08e631cc43b147b3904e20023afc8290ebd0a861ca82a08e631cc43d94ef589523bca3aec8270eb93bce1d083b09de307741004eef81da126408b4eed8fe61cde40887369dd7049c09580269dd304a409280269dcf047c08e80269dcb1a740ae84f49dc7017c110465381d60b62038c06b00e2009a326c6530ade1932770cee115920cb44fc4ee1865e0ccc4f14edf83be0a641354edd8bee389a76dc0eb0c2e0b6276bced71db637341758e1a9db70bdc16f8dec9daf37646fc82e51c9d07b60ea81ec9da7077c2bb82cf04453b467698ed11dae353c1708dde9db31bdc377826106b53b4e76982f705be0bcc69d4ed785ca0bec6974ed59196214c15a888c9da33b44769ced305d60c046964ed39a920b9c6ea4ed19a7a372c1778e009d9f17dc72e4ecd8dee1bd4765c05700b60702764c03d022d) (ReplayFast.packedGroup 6 0x702873c15b06b50fae0ae83eb09ed43963778600a1c717b40618420a163046c85850e1a17e3b42839c37d20e5407634b901ca1bf185c32750dd82a614147b0478b82a21a5c28083490f1605d286dc0bf04320a9a86cc10f022a009a86bc72d08b5435601a80a8a19b43340b082d4a16717b485950d3854206dc19450cd9e6a433416b50d18b8209c2867c6930d85433630f84f4a197049419050c98542099477450c7859a15e2862c40921871ef43f950c1864219ac16d50bf81d60b5285ecfed21773dbc36050b98f0620d2544c0af015a2a227bac7131ee942de2bc82a6a16b0e9c1d284f2a167030c1534f39823e04740518f38a163197c18950af883e3e1c7d650ad87da059427b50ab87ca4292825d04b0f7542a608d865f1e91429e0b081c0a14b1bbc37984f7214706c477e50a18c6a040c68550938de21bcc849509f906605d23c5c7490f15407e0a88695203e05d284ec03d0b9d426e01e80a88e8b14343a2509984ba3c0284bc1b109ed424610682a305421c04848509587e613e2849c20d054e42460db8326a11f16b402f83c8a11b096c7d6c0c31f59422e21285fea11306c406d500b8d3a402a257c4af1de5421e2b6857d0c9d42162cc8f4ca10715b4137507984c241e2840c7dd0fdd14be38f852ea0ff1c74798507d8df6409a83dc21920f30b34013505582a2415283bc15702b2009a82ac36b20a941d60348026a0e7056c7c450718de21be436d506f8e3a17f2836c71f0d3e1b6a835c5db0811186e30d870aa0d3010c100506780863bc2832c5c104e51a9e353835aa0c71a7428b86daa0630dac81850618e020aa282fc50d20bb1c4c22b505b84b61bbc379835b0362409a82cc6fb06b5415e0a890558d2a0d22829c5971de51e862a487a0a0a31c947a9504f8f4e1fca826c111021a009a825c7d30975412638f852b1fe5411e22485fea08b0a8415385e704e1403e34e900ea08706c42e95041836e053281fc4451e61405e38e9016a07b3ba4193503b8162102a81cc6a909f140de81284c6a06b0ed4819c65f023612ea818c1510a1a40be0e28ffca05b0484192502b888a17fa7fcc5d71ff140a6351815f05a60d72813c25b1e01409679a835ca0471f6c3a1502182ce13da80fc6c310671d2c419501d82aa13a280dc2cd06414066029821e9eeb3dd422b5017888a14ac80ac1d10abd14be0e6852f0abd404e295855e9ea707347a9501182ba13da807c45f09e140362eb8408a0170f9427b50099e5617427ffc1c51ffd401e0b386a909ed401605b8f00a00700e40ff50018c8e1b527ffcf5f1ffb3d1c0ba4ffb816e3f1a7fcc0af08113fde34e84f69feb175c1da840a9fe7074c223855e9fe30ed41eb4fdd83923f727f7c05100ed3f762238f529fb3054c349845109cd3f362b7851508e13f1e2f18f009f5b17b47804fa38f6e102a7c5c28f1ed53e0e34984e69eeb1b0c7b7c8170fdd3d4e296855e8ecb1d943a8474f8ff61fb2028c04f00a20702397c72f0e9d3d260d187fe9e73024c0134f23807207ea78fc5e305451e363c687f89e231e1c1a34f0f81ee188416d48418016005c08b483f83be3eb241ec3951fb120ee01e8f1e85a30e4c16848398a7a3c3a152c1df054920de1c98f8a905f0e547c1482d83be3e8a414c1c51e91209e0ef8fdc89cb14fc27245538e2e154a410c58b1e4520662a38fcc902314fc7e347f78d363ce2165c39505951fae15e8f528fbf07547b7479587323dd212bc5b904ad15560178f1081ab00d406a41e983aa07a212ac1d904a909660ec825887c70e741f144578a7a155218ac38d0629082e0eb820a8413075c10443df873a0f7a188c38d06210a5e1c7829683df07540f741eb83aa07aa0f8c1d503e10eae1cc83aa87770e6c1dd439f873e115a22ec39f08b911661cf845889d314fc27444098a8610223a6c7950e991e363ca878c8f071e543c141a38fee068a3e6c7f70f991d263fb87488f7f1fdc3df47a98fee1f7a3c9c7f70f5100263c980088ee31e4c3b8475b8f261d6a397c7eb0e5d1fa63f587e8901f204440747bd90221ef23d3c8110f4d183e410860e8f9720843e5477990421de23e9c8210fa51e9641087a4902f20bc41647dd905e1f723c4c82f0f111fee41b87fa8e6720dc39947db906e1f6a3e7c8370f9d1ede41b87b68f0f20dc3c3477d906e1df2405c80b102d1f9e40587e68f23202c3c8478590161e123f2c8190fc91ebe40c87ae8edf20643b7476d90521db22b4c8270ad11ca641387288f83209c3e046ed907a1bb241ac8410dd9205641c86ec8fff20fc37647fd90761bb23fdc8350dd9183e40a860e8ad31fec2b447518ffe15a23a7c7fd0ad1068e3a781a28e9b1d440d147338e9a068a004c73300111cbe39780088e531ca40044745838a14f42aa87ef105e1d140a88173105a1a5436087ed106e1e1c1788346868b0e2c1a2434787160d1a1a4c38b0691139e29f84e6896f150425b44b98a8212e225dc5410975102e2a1840a87c30e741f043dd873a0f7222dc39f08b53fb629e85528a9f14f42a745518a7a15427c8c3911f210ec61d083b08ba7151c2e94fa18df63e827cfc1df1f3d3e961d38fa49ed307747b44f6b83ba3daa7afc1c71ebd3de62dc8f789ea318847a84f1787323c5a793c0551e4d3c560f18f149e770e2c79d4f07872a3c1a772c5251dc9)) (q (ReplayFast.packedGroup 6 0x95a129c39b03ae0e441c9839515222a5453882c904a50dd624583fb180d081e5d98b81175e2e2c5c08be105ce0e6c1c88395040e2eac5e6420781c200bc1739161188e305461385b10ada15f41ce858f17921d4c3ad8773040e1ab41ba4335861e0cd2103c39b03ae0e543288c2b0c161ae43a881db040e29ca1bac02f05ce163c1438bc90eae1d543c8880506ea2f345d38c4686eb0d0c1ba4bc9989e0e6a5dccc3903e12ebe1c88baf17922e141738a9506862ee25e4c2ff15312ebe5d78be4977b16dc2e84baf87360e4c1738baf17721214247848b177a0c3c5474bbd8b2a00cc5e78bc9050e07c43aa880517792f266388bfb18aa2f6430a86891792311a5dec5b517792f3e5e79161188e31045f8856d0afa1a243274bcf97a20fec5e74bc98ada193a5dec5d10d5a2ef45ee8bc918331a243264bbd8ba21ab4623856d0afa19446354bb98b2a00cc5c19139188e09d45d085b10ada15f40f88755100a1f1c2e8913d17492ebe173839b07220e545d5c343052a29b2085c10b0e7a1e6c1d54ba98e8204225d3c5b10ba129ae14a8a6a970330648a58c1b17560e441c9839505aa42fc16b801d170215f430b8273177a2e9c5d4914d070a0e0c0c78f2b175e1adc5dc514d977a2eac5c086ff07221bdc3568f2b228f451c1c04f2b84ea2ee42db8c63a29a201c2e84ba9872215f41ca8273174e2ef45c0839b17520c0c14a8f2a9837306c6318c6a9e570e545374c639e562e6c1c8839305ae15bc6318c1b1eee1bfc37b86d7181245061819140a2b30a2c89c514ba29616442c58c26a2970e441c991590b1a450c6384c19858a30642ca859322cd30667958c190736452c8c38227060a00cc8b65187983631aa8c2c5b70b9945ee113839aa2eb0eac78d85cca2970e441c982d722962e5460d8ba5090615f46238b8300660e6c1138277183945ce1b58abca2db07bc3ac914d8f3a3c5a60ecc3903d9306e1c88393228530667958b8b005e452c60d82c50736089c8a6827503da1d54402916d179a0a346238c01184e16c417f85d10d7a30741cd822707fe30bc2fb8c18a2db0e6c113802f058a452c60d914d04ea07b43ab880b0eb21cfc3a987c11dee038c0eb829504ae30548ac8305090e1824789863908b6141c1fd8c1ca2b30b148b3514da2722f3413b87df22cd3cae1c88393217d094e10382530ad1313e11381ee988f0e441ca9164987345343ac4c2f83d6308679585cc977f141c7824b7989b611321cdcc2118c630e48b9858f188e2efc5bc9125044a07ac3aa88050ba21ab41c9839500a6088c2cf81d522b230bc1cd87530ad215dc2b5916b17ca182c3068c6b189e125c3284c47977e2de48b68bf522e60b848ba4c21977e45cc13a827722f52de65bc8c21177e45646178b7907fa0f44623517ba2aa2f4a610d17b1841460611a81ec987316dc2da8bd322c230e28b9d17318c545f60668946a2e745f45df81bd03562ecc8b9918101b60ff46105181977e45cc610918107f230e28c1c2ad150546063848bbf22b206f41ec84230dee17f46108c2f16f20ff462385f7080e03344a8517f894e3bca7efc1df1fbd45f65df917d22e62eca8becb7922f72efc8ac83cf185d45e630a8f8ca2ef1adc7824f798b721d947bc5175a2d62f928aac39107260e54136915504d545ce11e9124a2e30ad453d516f8afa192a8b6c23f224945ae1c88393072a45a616b82d50aee005c111516787220e4c615914317c145960408272a2c715d4111516187220e548afc5c3011609ca410d131104145762dc83dea2b71bfc0d98495094213d28acc393072a455e2d6805f044545562ba80150445454e25e915180aa0f228a7c07b0b720f828a6c79d0755452e1c8839301ee188416e513987220e5489c5149808e166c7795147831e1b528a2c1b9035605328a1c61705ad450635c8aa4a27f0504125513d8d5a1942257c045095d44ee0c58ec8a2730204135513780823bca899c02f22653e5625e8f94a26b165c25383b0895f165c25751339eda07ba898c80b0ead44be0228ef2a25b165c1d8512b8dee1c1434651298072449e2cc81fea24b0e4c1ca912380a6086a890c38b0d2a1fea88fc577078e11b288ec1e103be0a8a88dd11b086a109c4a6511b92be10ac58f446d88da131a88cc7210bf9186e30f861a86231974163832f06211b0e34a86c2a22f339470d83051a8142660138579213107a601781e8a22b070c0ba51138e4a074c225855ea22318fc3238f80a21f3c04153825f0422161a862c65b0cf141ae058906aa1771bc438085fc8fab13fc3498713038a417c1b890ba8f7b071c05790c50aad1b9605787d50f9e1ef43f6840b0dca43ea886c1670d5213d285ec7132179442e05980b5004d44260ac815720eb01bc83a510783a2404e38f9012a20b054434a8346a2070dec7c451018a561c7c1bd86daa1ff19bc19450fd8e2613fc22b4ecd8de63b3415350fb838e10d42ab505786e6094482b50f98a1a05d287bccb5046a35ca502c50d140943d67b786c4a03f0dac80f50f3993208d46a24f3d8102078479e50f18a0e14145a04ffd838a054c2808ffd1fd91e2e0e2878a9317196c87588250fea1f5c2ab8195097126264c48a5f0a02262a4c4c4ff0a1a2622877d02d044143b609684c69eeb1a4c7ba50eb8cb619ea078c0f501e20702874c39102b6) (ReplayFast.packedGroup 6 0x1bd42a38c5d0daa11fc27086b716792fae0d68c6f17c6314c3048bb3187a11ec25084a917d631745cf87b109c2038c86b4beb97c6314c0d68c6f176630f463386fd0dea15142a384a118ba1b5427086b717d62d5c21383fd18952fae2da84e107b92f8e24a85490a8e11cc7ce800f17c315bc77941ad8b2e129c1d884af035a1a247e14bdf8a92152c4d74bdd81c20bc40844b3b885a2cea5ecc0e305fa04225e8c57705b12f1e24a83b0976715242a3854b1766314c5e38b9f01da11e42be808307dd2f3e2be847897532ea43cf4bc78a92151c1d28bb318a63d445f480e10a96020c63383fb07f20fbc62e8c250ada122c2c6803107561e7c3a08107021205b41768bc718192ece5d98bd70a8e152c0418c6707f60fe41f785b718ba30942b6857d0b1a11f45e78b9f01c600c41d5879f0f321d044028107021205b46068f77176e0be413e830517f2174463786890d5a192a5e7c3f507f230946258bcd82820f4c5be4bc79eee2eda5d9c5470a962dbe04585c307dd2d4630b82da966f0f346194b35802a02a258ecedb06b126d62cc8f6893670d2c1c149b1802a0fba4c9c34b070108060198c1c837f2ecc4d881bf17f21bf437a85450a92151c62e8b1d173e08045a289931366141c0b68b4f181a40047bb8ab305f22eda4c9c5490a8e15141008b4511e226c458e8b9f18ba11ec0b5809d16de312c1fe83f518ce309461e80310b1a0eac270879f18a61d047a8810701c22fa2100c9b1163a2e7c62e820102d626c423d85450a9602745b78c4b089a0ff41fa85f118ce309461e80310b1a0eac2da87970f3e1e6477c8741100a041c2e5800709fe0f82100c9b1037e2c740d68b9f18ba26d45fc81bb0e06264c17a82fd05f20b8c6068c6f176e2fa4323863f200600e4100823d06f60c9c16b4b1d98ba044c58e89b5166a12ac6374b358dfa1bd4558c6250da9264e2a48547156214044c949b5979a15242a389b4963b044c62e86fd0dea15142a48547168a26cc2838b4f09561b524d8c1bf0e0e1bd42a285490a8e2cd45d98c5d13622d1458e8bab18a6138423e8c3d184a0fc45a84b1d973e06b4246848b18de44b461249b198ba1bf437a85490a8e152c5e784fd0a162cdc58e89b1013a25742178c4b07fa309436d831103122e7a5d9c3ff0e0e1bd45a8cc4b0bf62ecc5e34b35966a151c2a48b310a8a2ccc37e86f518ba2f3c59b8b51187a13846298f9d0c2a1b525a8c3f50a921514599854b17a22c5259ac5490a8a2ccc2a58b1516a22cd421683ff18952f462138c4a979f15242a384ff0a122cc259bc5490a8e2cdc27e8b4a936b2d2c28089b4979b15242a384ff0a1a26c20dfcb51037d2dbe2a2854b0a92446a5a8c7070dea17f2570c6811f6e153a188c48f090a31bc5d78c52837f15245a88afb0a922dbc0df8311013e2502188c2bd13e106fe5e687190e0e06fc2a4853b0a8e152c19e8337013e2f3c15a8a7d15c22bdc57e8a9b15860a9c81385d70cba080c1888ad2979f15244a0431186221a5c85c4bcd8a8a152457c4b518a8a152457c86fd0dea15242a38bcd14ae2d1c5d98c4b07fe319c62e828309fa13fc5db8b3516a240047b44bcd979a0ae41578707037e15244f88a7d054e08ec6338283176d2f362a48a3a979706542ab4bc9857628ea5e3c5450a92152c58f842916992ece21985490a96109c5904bab8a92151c5d54baf8c2a3e725d5c0ed08e52e9e1d38f50974b0c140f749af80aa0f12362c7130d8926ae4d784ff13552e86354816706b52e5e2da8b958b1a45d25c8c44520a12e3e0ef81dd0489154e29e85090c56154c5c5cfb70cf52e2638e8f2e970b0cdc1934b8381e2125c7c64b7f8e463fca104c04d04112a5654a82ef05e231ca54acc75060a31f2548c73f020d29ce34e84f094d715dc110477382921ca609b81c08c17057427c45b1862e08822b2c31705b10e6633890ec86eb09840b18354840f00cc2ca83aa8097081c0258bb317020e642ca803308f60dd21cccb9b05da2f92103c04b17662e045f08b8b05da00bc1038bc90b1e309a103cbe117160384176802f08f63db2025c20700960e645c544eb8ee61d4a1cccbb317022f84176839514de1d445e682950735012e1038bb31702012a1bac39b1872313a129c6891ecd012e129804b170a122c2478be306ea2fb2025c2530096122c5cd404b84a629cc2758c59091e03841768a730b2a00cc1cc839b03ae45ec0f7875306ea15940a58b7f00961ca403d83fb188115961cd8393072a2ffc1878a6a89d70e6c5cb83750b622e941138483172a1654019839b03de182c3a985650b3e168c77c8b8f097a0f0c1e48405002e11cc26f84eb172201ec1f1460b8b2a00cc1cc839b03ae182c17781ef0ea615a42dc83fb172129ce3a88b830916123c5e8837517b9094e3a8825317061d445e382ed15311d4614691388b630bbc1768ba484a7094c5d08beb0b2a00cc1768c3904ee07c2129c25317350b2607282c884a709f42ca803307322f9417681f104a61d4a1bac391031e1b4c1c242c98c1a116a103cbb31702081c5ef8c01171200cc2ca82ed17921d643ce8c0f0f2a303c019859517be2e241768bc90eaa2014242848f180a304c30a82c91796458489c8c47180609d42b6913d1e090b265c48c0f006616545ef82ed17921d4c77b839b03ae09f41ba8c03052a))) (q (q (ReplayFast.packedGroup 6 0x426488782b9185d426672e90991ae5435e3f9880f0bf142664e190991b3608bc7918cb4a133439486b8dc7213228d41a18df2a2f72c44587862d154145d6537836f150d45b65879167855e2a128a6c29b0bdd452e511913d946a0d945224a698c6a18c4534513181de0b6288fc055078d435e2b7856d0df6439486b835b062e446e07982d8a21f2c441b78aa0a20b17b46385101887e17ba87cc40f18e143ce2078f26a1cb15b42b590e4985f30bc4fd837312f143c602181faa1db0c5c58b85b0a1cb0a6c10f801504dd435e37d835706b20a6c85cc08704dd429e1fc8c46a13315bc2b583170b62005c16e4f7982ae03e2617c09d13ee244415d89c29707163c6174b4396862e0a1cec39d1ef141ee88e9098a0bf3e0488750518df64392805c1e320f50b462c182d097e313f45f845538e1e154a7bac4ff1ee91b9621586e48f7b10bc3de4c4b838a43e23a2c3650e8920b6892882c9883312c6204c33838a30ca5dcc59517712fe62808bf897af00bc5eb4b8987222e22800c58d1e093fd628090f09d9b02fc7664fd98a6240027ebc4291fe931ae2828fd889cb14142724129825231aa5c2c121170911b6334846c9f2b0dac882449989323e527e1c69f22010fae29183ea9dcb071482f45558a42402a12bc1d904ad07560ea8554982b10ec60a45478a8e3b927cec28104ee36aa7b6c8a511a20dac4334f6790f20aac43f4f5987063d461c4815b06b93cbe2cd8f769e5716542458bb89e1b43cc1198c809db74114135418d831a045a66ccf03022d0cd611482e10669147e28f8cd8862719741894de7810201f47804d9188ae3406861840a99b3117c590c15d09e92536590896108522532590c42b086e2c82594c05d078925a600b8127223d253e63a894f085610dc594494f98ea253c214896898fb16ec1f74c75886a10cc213895098e316941e34c6f80b20702635c213064d319e11c90f298bb12242478d0e988f311c6208ca6988f312c6238e7298970f4c6254c599d3a0f3475a4c5598aa0bb41828dec98ab342c1778cda98a7314c17782ed1a01314e66c83051bcd313e6278df5060a3372627c2ef05da345a625c3cf1d11311e1e88e66988332bc1e68ca8987b0f3c6c84c398c360b6a2a5c54b01720702619c5011fd930ae3f287c4984f0b1c1844c258c06091c2ef8222983b341c6b183051d61306e2f28586982b14541f28c0fa156157c0d281a909ee1bec77e4c0d812e02347734c05815e10c42eb840a977300cc5dc4c03810209c2600c6f30df61b5240cc1cf103241d45ffc547214d2fee773814c97f3054c5f54bf1902242042a84bed838a05ca5f5c1c502e92fa638b90ea97c7207c33d49ab935626b25eec7cf10352f5e17c81ee979b16645e64bab8b322eaa5e6c23b03fd2f0e38b8ffc976f08f403b4bb383aa15547ae8256975f15bc0ff4bab84762e7e01f81fe96fb0df436c4b5981d6045a5a1c497175d042678681089677109c55c41058eb21cfc0824b378312426a31bc4870c6d2c6e507842714012c5e00b82d8938344c40f749938c860e22084c02f0211172e40285ca8ffb08fc7cf47ab810209ba381c1891d911bf618b82d68deb01048bf459f85b20d7222ac455138115a6254859b00863bca2a4c6311685126e1128f7288ab2d642808b5c8593138416444538c2e0f8607582da837716640d6c0391de101e633c881f0ff901267db867e800f2ecc61e8c670b6a06b4612804918ba01e462984e108fa11540dd8c6f0c12116c003800307c20f7e3d58794837701e4629804918ba2ecc61e84e1035a309423e8c6708aa0b245f483df173e3b6c0dd8453176d11562da87c50e5a1ebc3cd83e100021e520ddc3df173e3fac0d68c2503761524381854b170a3f5c11e8c33079e2df2229c3df173e06b4612804918ba01e4629847d176630f42708c670b1a16d401987950f2e1e6477c87c1100a0f84164807b17d22f5c30b80eb05b60d2c60686bd050e17421efc1ad184a012462e807918a611f45d98c3d09c2319c2da803101c61e543cb879f1df21f043a083e10592041c03d8be902d605b45eb8c0d051a264a03cc04918ba319c0d68c250a92151c1d38f5117d201e45cf8031091603843ca879f0e82041c084816d05e20bb46068c6f176e0c4614789b480f312645d540498622114c5d98c3d009201ec5eb8079000e00042b4879f0e820c4423d8109094631bc1788303060a2fa46068bb7051e0d2c7bb81bf8ada09c2024c5690f3e06b4612859f173e00c40df8bb3187a319c2da87971df20f8424d8c5308aa0f7c1ce8049076a30ca024c5490a963f5c1e28bc30092075c004449b835a309401885690f3e1d04188847b0a92151c1d38f5109362fa45ee8c6e8b3f12941884569862211ec63381ad184a1e540188453894a2e7a188c1ad184a1c1c37a85490a8e0ffc62585fb06221bf458b845318a611cc7ce80170aee3d6459b445398ce06b461281bf08a62c6c5be85690f2e1e540188141173d15a663381ad184a16345d98c3d0b6a0e742a4854b1df20f7c2038c331fae01545e18f5903ae167c2b44b1b835a0f4c6124b1786222ecc61e85450a960f6c58b8b18862306b46128311179a2e7a0d6c40103592c5e2198b1a8dfb152c2a38b170a8a2ce438386f5189617ec59d41ad97d62f8c62981ad18de319c5d98c3d0dfa) (ReplayFast.packedGroup 6 0x10d42f690fb07662b943f680af1f45443e1558a829e9f443c7e98916879717b4384870707963d3c00a91c2a3574734684518f858e0c4a8b3c6fb0de646aa78ec5ed0e121c1c2628c71002a02fc78e4443a31e01c40658f6b055e0aec2cc859b065615b42b586fb0de6474460685ef22ce29bc38a91cb150e1b5427d8443150210cc2a787f1103e0cdc33f865d14e9110e2219188981b166460651d18ad61bec379892f125225242f6893d239610a44a586d50a5611346238eb5078618c4266893ea39f33cc62e8d16a39b17dc68a51cb8b9218b476351c98e1e18b433d4b3580162cd2065c0cb1481463604c8026a1e735a41728d348197032c8c690f2a37f46e452150f3a1e609141268d4500ea46d451185ed041a46fc8dc84db148543ce8cc8d45235e17b44e182391446320419990f31486356c26989c8a38f0d2c6014d1985e234628e2c17f0151470e02e8f1da08a3c7415046b38d661fea5e4cbc9123d46c618d8220a33335cc2fb8d64a31b01c4065814b236215b42b58d730bee3594640918d048e103c6ad83cf1aaa44042cb856f22fd103e207805f078d46368d88d73190246bc8c680b70bda15ac38487071aaa0f3c6ad83c3078e017c0918015230e073c8cc51b1829642644078247041e17b45118c711902356c1e78d550b2e0eb46ba91b10c6228e28dfc94f089a35928dac0752131272651b83b5147527164e489c4a09f413c2ab51a7888e3d5a8d2c4472313074c2b6856b1eae469a63fc7152311208e0148c7e8f4f1e9c411519d86a2021c82249c9876a2722065c0cb1481465e0e780db181a4692065c0cb233a17dc2cc859b00e2465c8df8f6b144615b42b587090e0246d48dc809d170a04848168381039e08341a6854b0bdd46d62b6856b1c12386406b91b5193217bc20791c1879e383a8dfc5990e021bcc3468a42a36b15bc06b917f0495465e2cc87010de61a342b786fb101e290c0fb8a23232e46fc8da8e28a37f203c5c291b8a32f465c40751b9865e28c2065cf6b048216640658cb70df61bcc511833d148646d6318862d14723f6452240cb80e246747b582410bea17dc2cc91b501960cac2b6856b066e073c518865d181a02742f789870172036c2218a3f038a462a065d19d1ed646d42fa85f7213217b448d8a370192032c19b8a310cba46e28dec1b71dce46ee04082a0a3730cac33f88250fea1efc2ab8a3f09a23f5c5e451b78352061c2e782a0a36b46c47b551b3876a12ea8d8c33d148546be4e182b3143546b632e867aa35714ac36a51a9815e033a8cec0712352389c2cc8ec714460b9417e8df31a2a03ac37d86f303120e2476484a50da9466678e9044981b15c437d87070de602dc8ce9199181946a67b585991d8e1bec379833d1486288c318862d1472464c52251a781b6469605c85eea34746748d0c5ef233f02e47f0519d816e3f828cdc4d5089945fe37d86f3041a45fc8ccc3ff0da9465e37d86f32132083414d917f0daa063c05483810b3f007403f859ea2ff0a6c37d87070de61c041c1838902b6061c8bf883c94a7289c52a862d14a5465600e80a8a32714c436a4c0d87060e240c38c0d21d1463e19e8f6aa2ff44c41ae509994360ad448d46ed813a0e2233bc52102d101c603886ed0cee0a146a6827b050a1bcc2b686fb0e02166436b868d1cbe36ac040826f053645ec14285f70576172484c8e4b1296035c125467780e219dc8bf8a40a31701242ab517f9a9a1bcc37686fb1a8a45fc52286d70db619043238a4314460b7c17a83331a7233244e180eb049a01cc29b81168d6308345c246778de61bec2cc86d7148229142cc86770bee1ac233bca450b3217dc33b46ed8dda16646a6828514821bb42cc85f71aca0ffc376918b0b32353414286fb0de61b6c522517f8d7a45fc6b7518b8b32353435e8d6f0b3245fe2fb83ff1ac91bb637d86f30dae1bb48bf8285231e462c533518f8dda463a8c8c65d0cfd463e2ce918d8bee0ff46b2518b8d7235d28bfc6ed1a9945d60b384f8a21f0adc4fb50998b920ae44fd4a4b885e292a407c91b057a270a376c6fb0de61b5c2cd8f6b04821bb41428e5f1c6a328c4078b11050a1adc72b83ff18c30f4c725480f850a15b413d8dab18061bec2fb82bb0b92392c4a583ff013a111c1fa8e5713522c342809021160d1bb637d86f30dae1bb4520880f0d722912407c80f148930be7db8556901f17dc75a86ed0d7a0ffc76146ed9cbe3dac3768a67145a18b419e8a648ddb166c71a8f6b0482328c0168e5f0bee392c33b83ff1cae0fd42448e450f2a3c6c80046b59b3a08bc65b46b18d7a1ae476183ff1d6919de72f8e4b0d6e0ffc72b40719cba45fc84c86f30df61b5c2b887090e0e3b1c71382f70cee288c8878aa504f20aec157836906e6371c497917515262644040829b03960a740ad824b03820d6407780708cef389c37986fb0dae19dc13c8dc721ca366c1168c2e8cef389c38086f30d1a3b1c6308c650baa29045228a4313861ad435886770c560acc3768a391436203c26b85ed0bf228fc2168a36a2ff16646b950999cba45fc84c51898cba17e433f881f1019461e05b82a0a2ff1bec37986d71d8e45fc88782bb230e2a944a5836d013a26a28c3c37306de264404e892ea2ff15bc5228a2306060bac3168d151be6290c19c8652a1331bec37986d71cba)) (q (ReplayFast.packedGroup 6 0x291e52083cb00a20794570824d213217b41fa83ff089a1bec1958337067a28c452187150cba135c268867f147220943eb8bc9023612ec25c83b5089e11442788a4695c30f2c02881e5049a0f2c02881e5048e42642f68b1b0ade1c24383820d053e083c5708c711446311c09b81430b2e070488d8c54963710dc214891c95c307940a4824c94171df418a444381e6110a4f4cdf305da34521e5c05115c20f2c15c8a0a879727dc4078ae100a20a0414183cb0de6074c04e84471fe6404c4bc84fb0a2a149c4fd89f30e221a4c0a990cf10621ea427384d11ec50f2e570872900a2203c8e58b1b079627a4505c1e7154127a6028880f15c21ca48e58b1b079609dc14182811302073c50780b70ae21c24383808f0132477c04c808f0ae21c2437d87070de631ec41680531dd2009c0e08bff02be282c3c589e898f7036c1fe8c7a879717b413b82830572476c0e780b70ae21c24383808f01320f2c10191de87970f2c06b8dc321ca365a1e5c0b70ad6036c1fe8c7b190e0f2c6c783cf1b2531ee2b590e5081e322c6da83cf1b752c6e39485ed04ee0a0c1408dad21ca36241138c7b141e260458d86fb0de61b6c72c850d14252c6e1ff8b1b1c9931ee8ed89f512f239341ff86fb0de61b6c72c850d13f52a560f28a9518f60bb46494d83a30631e2570ca4115c2203c824880f00a2270c119916715c246bc2f68a370852291404e89870712111c8e28df895c301444e1880f148246bc51f8ae106be1bb48ee80b70ae215ac38487070396023404b817f06fa07048d891bc95c346bc2f68a37085a089c1198ae1148a02746c18986a2cf203c8b38447029646228e5c09d101d459e02889c30466203c8e58a41235e28fc570835f22ce47764c381c5235e17b451b842d0e3202dc2b887090df61c1c379808f01323f6451c850b08ae1fbc0e78ee71e8a07040a78bea95c346bc2f68a37085a1c6437d86f30dae1b6c312864109f62b8452151cb80a2270c4078a41044e28fc522809d130e0e248d785ed146e10b46c1cd83238b0dc45114d839dca1fbc7a287ed0f6e1bec2ea8c4b17f206740a78151147a102451a8ba107b2439427b83ff1b0546f68eb904482ef05dc0c98178a36f00bc0f65167816e15c42b587090e0e072c0bf809722ce46f40e051b18e121c1c77490e9038241140ab8219004d460e1768c90a2ff05447e5c1031f952ee61828bb8a2cf1bec38386f30e0246c441e51058a1a3b947a381789773123c5dc480f9e9e203c52050c996222c2455089a515b2368e389874483ef0f1c05f82a08197475402f910480e324dc197892e80a347148bf807500e2032c0fb917f238a01446d14fd3857624fa6d1cf1d21920912699c2bb1291014603a87010de61664346823d0b3600d478e85ed181a46dc0288da31a6611348b38fd3204b47745504d338ae215b469990909b47166c2cc823d1e3a014401a91b7181a17b438086f30d1a15c438486fb0e0e46f422681c107fe135c8b383f5053a13dc7e991831c4609ec6d14fd3857624bc4a591cb1291014660685ed0ada1bec3808051036e0a7405d832721aa3f4c0c783ef18022c84812838280a31c243838c0d006a46dc02885ed0ae215b437d82a10102173c7e98027031e0fbc07884f4a3c308b468f51df981a3bea8eecb0f065e2b1a489c917122647462168914a2ff07dc065807122fe471278ecf1d05760abc494517f8e021bcc12685990d1a166c125856f0ada15ac8ee917f0bde474421f8f1ca3a315b42b585ef05760abc21f91d0a3bb1c04379824d0b321a342cd824b0ada15ac8d191dc9dbb3b7470c51dd988e017c63885ed1e3a0aec15791d0a3b727b421689f4a3b32c244d28bc31605475e02d8220a39b32641178d7ea38b032c7a78729016e01c42b887090e0e3e2c0e791cd181a070404c91bca18f27e415c8b0e9abb389c13d8da49a67431c6014cc19aba33041788d32a38701fc8e24fd3a1aa063c20144198832100a7a7cf4f1fa60aec48841f7829607da8cbc2411e45443e29086d48e53443c15782b9139d07de0fb80cb0e5215b48cb87ab1a5146960b3835c8e53470c8d281f7019601c4394910fa21e27da8eac05f043d1ca63848707016e473460681cf0e51474e5728427161146c602d91b0a38707dc06591a500e247348cc82b9055e273c05b8c0d0e121c1c06c8728a34b07dc8d280ca8d671acc40d51a5a38646928e6d0e51a51470e15c82af057624448cb8928a37702ec8dd4c83952a320a693cd6704f6349a8d2cf1d232e3d3a8cec42b15c9465e12390c9853634a66b9827b1a512e2e3168b8b0aad152631685489f4719742a94e9396122b9458781c7015e10bc38b840b2186155a606c1b1233a0a82221c34d05b507de606844300e2032c8d281f69a27114474941f78b32166c2b887090df61c1c7a78f1d047607dc7d18c4722ce0e0c1c4815b039a14b48648143026e135c0e083f5053a15e427b835d01ee460c578917b1a25432619e8f4ea18f431c0db90c8a18f1c2438387010382431c194518395e22c0c2818b109f4715ac0e883ca981b460c03880cb0b36110c7b58fa30ada15ac880859b1ed630347d1518380e2032c2cd859908863dac7d1856d0ad6465a3a3c7790e8d3e8e7d1844d0bda3c768c1894687973c741e54fa3867a251c2ea82ad161e2c245418717188e) (q (ReplayFast.packedGroup 6 0x1dec18580510bc629bc156892e9317133451d47b38a1a02744c3477b8616288a3b5c62b0d810c2e18580510bc608948d191fd23610e7619b824c861747f43d987170a9a01442f085e30df61bcc2ea8701235e0e74156893d0162109c4c5894b1fb224fc31891fb0ed61dec4128d5d06560cbc49b8b85205a080c1628297049e09e413b8251061624e408190731209357633a8d5d0cf6197449b51fb8fea1efc2a78fb520d613f448283d90a4a250a6aec6fb0de63f6402885ff0bc615bc2b6856b0e02048419b8b85205a103c26e84c701ee11dc29090ad04de35724c5c2ad127a02c438b87090df61c1c2ea87010c5a0dbc4c5832b065e24dc0908b850252080c36284fb0a1a13fc4828943039205748568b21818a0702362c54f0fda1fbc3b38817052e09ec362498b8c5a1c5c5ff84fb0a1a13fc28f890512862504590844f13152ffe316871723f5183e0e28904873b01442f191af0f66422c02887170cea17842b7856b0df61bcc2ea8701073a17fc7ec860f065646fc51b891b170a40b40e3840f0f7a155c1ec87ed0f6e40ec1da8a3b07323c3c07b847702ce1a4629084f68c1f0e7437d86f300a217847ec85890e2e17543808a37123621f451c80b1038e18c45ff439d8e2e19d402885e10b1217543809203065646fc51b891b148a21f45c2902d025202c40e3862d04060b1463887bd0aae1fc43f687670f6e0a5c81d83b7076a28ec1cc844f1e1e0d041ce86910cae183a901c0510bc2162438b85d50e0228dc48d8a4510fa02c40e3862d17ff1ef42ab87f10fda207c3b387b70cf62fa481d865d0cae196451d83b314620e6419b8b85205a3c3c1018341073a0a5a3d9c051208e1c5c02885e10bc61bec37985d5235e422c5ff8fd914f224a453d80af21f618c43d952018fe218c45f14bff8e2e175453c8929150e02bc31690fb0f671fc43f6881f0f6e102c3d98bfe98f7207c63d4f11889617fa0c9c82b03263c428ffc65d23220b1c8c5881b032a1df418951fda08e01428fdd1f90a9d2476213891ca3f31fc43f7881f102e19ec3738f84a05f40bc2a851f7810a09ba8faca45150e0aac4fd51f389f206bc2634d678506359a8f8c0b12097046c8254be38cba2f8a419c6c1106605ca8f7ca711509370e31a8aa29acf370c13b8d6694e318b43158a70984b036c05a8c24a0970ed432f904aa3db27e41558a84987b30f46c651eb844e32128f4c40f223e091a62ccc591d01479e6b282271b293fa680c8fe8a3cb08bc11a8d1e8a3f143428484ff120a24fc28f8942a3c7057429184f68a4b149480851df9dda19ea3d9c063079e1a043d991dd865609328edc7170aad471600e8017018946f68d191af2363246c1558928a35f24448d1d1a3056e0ac450d51a393860ab44e751a1825a0ca28cfc235199146761b89104a1eb1c5c31690f4a313046c25c50f58a1a3b941b890f4a30710cc63f5167a37641127e4cfc908ad3d1e21c8f46a1cb08341224f47885a2472658cf471fd9320e11a8c82989f313c641ccb121ca35d262acc551ad2330c1788d34952b2a54641510180aa1072872c2f1060a34e286bc3cd1aa9433e2198e84a14f1c4c2848feca097412c205479388521c542fc87931fe13d8e78e9098943b10cc50e85ed085229227a9cd55046a329a77dc4f709e205847c64caf9aca08d46574eed902e207272cc7190aad330638c854e9963313c6644c5398a63302645c50d1cb531ee318867a83430684205494d9e3a426452043cb8e5246bc52040518ae60f2c4a680750ae601441e58c7b19163962570cae119613a2e2148ae29d0b1c6486b855698f715cc4a683cb00ea31ea73ac0f30381371635e86b91c4931ee6e284250ae631ea5fdc5730ae22fea72cc56d1b8a15ac2b99101129937162b98dc512990eee2d183ba9be7059c0af847698f701441e58c7b129937162b6856b234531ee2b6856b18f60a4c2f78cab887e467a63dc1e5048e08942b6856b18f644041fa856b081e162414d8cab005607b43a98ef71b8a36e41e783fd1b65371612b8e85079e0ff47364cab991232ac12b8ef70ea607b401983fd194d31ee2b6856b2342162463d4dbb825a0c9a3d1c7b70f4536d621989229b2f0f4c65a4d93806607ba6c7c14b04891e4e3c98812990f28dc6438a3a9a2724d42158aa8992710d438b8bfe990f0ed46024c7b8bda0a4c11281e5048e32bc14d820f0056370463881ed0ea63bdc12b90a71d3d291e65a8e7f079e3a6a4acc6fb0de60df436d40059002202477b875b000a07b24a6c3cb00a207942b886fb0e0e1bcc3808a471e3a17b46c7814b00da31ec4a6844d03a204d4643494d8ae201441e58a471a26363c78e8281050609dc0368c7b006a17b42b786f3192646744a781d10abe145429384d11ea611c44b28959129a173c2288dc49b1f3c74645c277050607946454d13948e3c742f6805104ee0a0c14083cb03ca15c42b786fb057624f42148c8b00da31c463d8c93089a0ffc1fa84d109ee250426b847112860ed4689893e992700d438487071c9a370c040829d01aa3bea645c2470536371a570ce75079e3a2a523ca41148e0f2c02881e50ae21bec38386f30e0242642f6814b00da2b8422681d1026a31ec643c83d048931ee01a807f1f7a43525ffc1c70aae2f2677680ce8413168c1044ae19dba288c17c81412355) (ReplayFast.packedGroup 6 0x247621a891c9fbb02c4213904a9d1b048419b91f88327290c74681930c5e112c7ee80751fc206dc0e882bf2226014437987011ed2309419b902d029a03ac89d4e8d857e064c31785e10baa134485c862f1fba064c38085d5057e178451c8a230c6213448da8f57205a177c1e18051110628dc51d891b1f820ed42158617088a3a328dac337217328dc48d842b1fe7286c51b8a3b23e228c27eec1930c5e0afc78891bc8ef301d47f941938326290a184c1df03ba090a0c9ca3f14460c243178a390bbe177402887010ef20cac8dc8f57205a220c1628587059e185c8c78a350c62291489e85090d2a3e140c990bc8ef30c2c3178a390612014431887170bc228dc3bc8a310cba19ec41287f524063b4e0e3842f0aad1de643f85df0bba220c2c3870102420cdc1928617059e463c85c430b8c5e0afc18543098c5e28e415f8051236a288c2ef85dd0df61c04184832b237240b47ab81291106261c5c285871fba3b4c7e5815114690c261848779130d2f8e1af86da8ef318c438b8be31f690c262ef85dd0df61c040908337064a3d5c16289870c621c5c0818fb50fe2220c3bc85871fba0c228daca23236a48144c34be38fe22f8c51852058c621c5c7928fb4a3fb207c33e51b58666270a317c62f148146c612281ad049546b62bb857d0bdd464e63884c6a31f14dc6004fdd86be0d8c7ee8a34a1730e0c89e8e009fbb0b3c1ab90b906b1330631f86fb0de6464a60dc1b701b520ce28788328f671c3c8d8462f8f66136c3798c1b0f6618bc3798c1b0f663f748248a391486288c3188987148a0e2432683711cbd1ece8d684d90f66288a4acc22304951ece15f85f1079646d40288ff3057e17c41e58c1b147e290c8d691fd08661c641958337146219743d98a450a6a19fc8c5881b032a25643be918f14691ece3168719240a20943fa87b3198147f651182bf147e261c0e28433148639643f887191836073c2f883cb236a014490691fd23724822906c2bf0be20f2c19b8a310cba0cac4c38a3f0093071438c80491cb146b68d682bf0be20f2c19e91b500a23fca8d6ca3f235a288a905c12309b9482640f9207a32228c28d6cc1b013a0afc51c8a430c621c642f883cb236a306c02889871f6a1fc440f9205240e28c48dc91aca40f073c8fe52058be20f2c19583370cf6197451851fd824247e60a69067049946c60e28d5c9fe73da41264f6182a20d8c7b04eff8e121c1c04b817f011a3bfa7b1c63f0da93d5e0ef81e306453d2e2de87aa9e4b3edc33e4d5d86e214343168c87a3f23fb2622c54118d61a4c3ee8814983717c415f8f62943b17a460d491f888e3f822d9c5570b661fc2440c70f0c5619ea18ac42b20950afe15f85e314810afe15f84db06291dfe1b889868c5f149c7f94315862a0afc3bf862e90fb3b9c7a5477f888e01d47ab462f857e0c542f6870114861ac45118a310cba1c5451b91b9232220943eb87bf0c5e1dc4268891e8ee3046c8d9462f89a2321a2d9c81f0efe189487542bf857e28fa1dbc20f00c10afe1db8293143a0c5415f87010bda28dc35884d31462027451d8987206a07143e787ed1cb10afe1db80c70e3214f41498a1d062a08942ea8701057e290c3b888090d6228c41c6865d013a261c0e28e59219e1fc43f6881f0ff619e42d986af0b1617421dbc5ed146e1c6448d90fb0fda1edc60291fd0bda28dc48d871921f61fb43db8c05076e321c3f8881f0baa1ef40e3888110fa01442f585e71906181c2f1844d0a7a0a4c50e83150e02290c8678c450b6a1ac42668a31147219743fd86790d5e18bc7924ca99ed2091a641c87f240927260f183a70c42161a18ac5e31482178c40785eb0bda0c5426883c3139228dc21491b0862b01442f585ed138628dc18a8a4323fa134c1e18ca91906383a654c6890286288c7a68e9d19fa0c146ad43158bda270c51b8a3f0526287402885eb062a0f0c51d89c9032e320e11982391ab632a401c81fc832f196c38c918b0cfe065c41287bf1fad0c564e18a3f0e320a4c50e92070bc6203c0e780b70e121c1c09187a1190628c4198865d2322462c40d8195038a1df44c3831521d2056410190449907048c2f18051101e1c046ae83990c421854816814b0286288c7a68c831529481e2f1880f1ace179c2f58051240b220c2c34d5d8bce17ac2f6870101960f1c8c38329002a0b3c138477f8cbe046c37d87010fa61dfc6ae51ef9ab60f3c6aa51b1888e3a228d7c7cf103619fa8d1c42b1e1b02bc8254d6783c2077c8c34d5d897242c422782c50c451a0630a864e8cfb1a04371867c98cf319c7864d27a3de2a1a155ca7b055627ba185d04723790ade6b38d2680a3014482380510bc60adc185902b0d8b25141568a808617014415b902b147d0ade028908b00a2178c6ae830b056e46c2185c051208e357418580510bc2178c37985d50e0246bc8d182ad129224f419e80b10d1a24bc31285990c821914122894b127e080c389836f0a121b128d1c6f30baa1c045428a7912520cf40e380af0d1a190432284d3150e29ec53e8713234546c682391b0a34714241da8d909abb0c2c02885e10bc6286c51b8a43016235748d19203a08e246a8fec3b509a628ea6aec6f30baa1c0419e868d0b32190432284d3049a291451c8a3b00ea1c4c28483b51236071c6c8477b884e29e2185c051208e))))) (q (q (q (ReplayFast.packedGroup 6 0x79c2f8819305721ee403781fd0ef617b405b8d67218e0c2c4f689f50f260a0c06b91988f27018c0e787090baa433c3c981c513e225e488487a08f73065c0f3819305721dec05b8fe1013a0ffc4fa80b71fc2109402881971e9a064c3dc82b90baa25e40e284cd1d0a27bc141850b1add1ee62f585ed00a2065c7a6819307860ae44f689f1076a356c1418e9a8ef7065c2f883ca8ef316f41374771858e42c20f3c19700a2411c3b8806f03fa065c0c990c713ee2a8419981e7029635123b8d0470ee201440cb8f4d03261ddc14d89f7154247940f38c808ee3065c1e54769816e0f2a2d9c717038a16ca136c0870381065e3b4819304da065c78e87010d621de415d8d33126e0aec497832f0cba1c5478e85ed127a13443b889408ef31da40c9826d032e3c7438086b1158e251c78e85ed15ca02bc2ea84d10856412c57d47698e0209b40c981971e3a1ac42f680510baa253c2268769057634cc49b892f065e31fc1418f6923311da6380826d0326065c78e86b10bda17545878b09158e2a844a38ae50e2e19741978e9321f60ed43f88c7b0ed11dde69482770506371a0cbc19700ea469c0288075039e065c74684470e121bec38386f31ed2036c12380b50d8b3e6c111419780ea073c0288e8d032d147e0e2919c832f147c0cb86c48ed32bc42668afa8d8b01447b4807503260274654838905363e74694451f80a209b40cb851f00ea064c7a58a83150a29bc543862d0b9232ac3bb91ad0c95065e28f8051032e233c54288cd016e01d47f08f810de61bec04e8ca907fe023c04c829b041e1b6c01390290701065e02881971ed21de43628ac5153e0cbc05b80751fc210942f68ae304da2c2457c85eb032601442ea83c3195231fc1da829b04f60a0c69246c580a2065c7b487790ed22b0c32d86c48ef301d405b8fe10bd617b409186fb0de61c048f483ff098e1b5430a84cd0c9d1da632e86c58e2e014405b80751fc2359c37986fb013a1de41ff832b0daa1b6c312838109ba19ec1a09111104a45d443487f51865065e28f8075150232ac53a8a6f065e09b45418a79085a065c02881931e9647e4537832f0cba09b45418715111622347a581cf032617548c1918b04f60a140e28dab1dfe26320cbc26d150629f421681968a3f01d40e780511d1a064c157826d0a3e2c222a3c5a70495147e1368193055e2b1c03a80511542151c28f8cab0d89147e266851e8d8b0a4c03a85ef0b4e32a22a3c075195609b40c982af15f617547ee8ae48a3f16f42be826d161e064c0288af10c9e18c43bb827b05063da4695426d83261c042f1851f0d8a3724268877b170a0cdc02885dd0bbe1c04090832513920b147ab85e30326178437d86f30baa09b4446892914f229f42c3842b015e196c1da82cf0c2e102c5378a770f761ee41b087d30f1246cc79d819b14fe0d1c34a8a870a2e151c1c086d884db1c0409083251eae064c028876904d91dee26885e30bc217543bd892914ea29e48d18a7c8ef707442f086f30baa0e3c156893d126e2504058865d209610943bd855f1296135c5c885150e1e24fc4828c4512851dee21291068d8b3c4428fc5e303260144380851f184a37243bd8b85066e1da436285e31252178453c842f015e1c5c2ee85df00a217540968a7d21f60ed468047698bba177c380902d13920b1410185e10e121bec38385d5055a24f442980b1107e0b3c497893906c2094414b87690f123cec1a2894302a2151c482477b83263c342f186c50e2e178c2f085d5125229bc53a877b21f60cbc32e84cd0fe231ec53d4f0d83260ab44a2892f126e197419787170bc224f437d85d5084e3f744a084cd127e18c48fd88250cf5147e2ee85df0bc6064c02887090e0e1c046128dc91e1a2e3c28f902d02520484136888d0b0e3da4126807305a201fc03e8147038109b62ee85df0bc6064c02882ad1296214c497858706de18b430b82cf04da0e0c49c82511b5d147e2f181930a3e3e8c537832f14e9147e2f08193055a25144a5893d125e24dc1b7832f0a3d3c3619b832b03263c347d1c5e30d8a3e8c2f085d5099a1dea786c337065617840c982ad128a252c49e892f126e0dbc28fc6fb0baa109c7ee8bff0a3e25023bdc92914f229d4786877b150130960288c250ef136b61418daca4072a5c7ee8a9a984b1bcc02885e3039e0cdc03a84491ed23092786cf0d14f93e8e4948a8714ea3e8c53d5089834a42228fccf69056d3bfe0698efea2eb0e9c1d288c322ea229a8dcc1e103c623048d288a4a36b146c2784dc9950a0ab44a44777832601446e44307858e44843bb8306990f18b438b8c86907314040a98838996314346588c4a9f47071c7d151af8a3a29fa6e4cdc904ee3da46bb426d8b7a09b2889c015017e4112869c36f125d309e28a910c8e8f05443188103184e1d1c0b750b9807e173a7f9c6fb0de61b5a641c8c90576213a317c8cb0576214a185c8cb057221ea15fc1e103be078c86941938326136c51f81930c5e0c2c38086f3067a134c34685e1057e175464186171faa3fca096c70102523c640968c711392131a641c62f0bbe17740288c82881f1694207491d884e0ed485c85568327290c0c984d70c5e411c48e4771a35e1dc27f9ca37084e3fca48ec62f0bc2064c26682bf0baa28fc51d8717123a286c51b891b076a3b4c85cd0c32075) (ReplayFast.packedGroup 6 0x177c2ee8735184a065c380879303ea17fc91387170cae01c4816890510a624bc4a585870e8a0b3c49c4851833a065c91385fe8f2719640ce85e1049a00d49148197184a2e3c04a8853028e2afa32cc19d211648ba32bc60f0e2e252c4828d5d125d06760cb80a7033a10d40ce81c724661cd438b854d032e175438085570cae1fb43f987670e6e47ec3c9832f134a2a0c90a80ad170a033c1018063052e093432c824f051e485c8648f1122f6143485e869317422c0a3c9c19d2466195c0e387350e2e155c3f9873723f648b483592150cb2018c06780ad15051966380902d032e1bec379824d051e07d491586db0c2e128c3274657833a309439a923323f6071c38b85570fe21e9490d8b8f1daa1c0432b832f235e48548f98129024240b432c824d00c600d41eb83b30732051c07b921e8cb31c045c28215205a04840948b8f184a3b540cb81f303ea02549118027143a03dc1e384c68caf071c38b85570fe2207c37d86f31c3241ac249c67d07fe2ac20cec197014e30949188c25128e1c0461291f90e6a01c45c28203125e241442889290c1e1c5c2ab87ef1e8a1fb43b387f10f9617548678793127e18c4081850b1f76147c414849302ee195c32c819d0b1a3e3c14b47938baa309439a8701032e48cc2a691f900e204a48169223171e3b5438b923503ea28742668792a46b24143808129171e1bec1268035208a0a441af8ffd1286025428d802701e603dc27a51f9984a48c46128947184a183c39a87170aae1fc440f9233032e24bc76e91f90c4a19f2919c73506560cdc9199215245b10d40e3922ca0d7071c8355233984a48bc918c433128d48be0cb80a70e6a30943078337126e0cac916c7170aae1fc440f9190a4571bec379828f0dad48a6126824500a61b12835c7172436357490b4735832e029c39a4abf8e0204a481680c515130d240134735832e30947cb88cf0bc2177c37d870120d617fc21283f5157e2e3c4a481c71512269c913824d233a018c0368035205a033c91190450e6a02541ff82911e8a009c1af8bf901e613dc58252278df61bcc14791e987fe1b6a8cec24d048a01b41114abf984a41ac19b8949134e30943798f970bc22a2446681970bfe109446785df0df6025405283ff1dce1b6c14791e9233a142c28085d50e022afc5798b0508be131a8cec1970de61bec36d837b06be071c8ce8adaa0d730947cb8aa30bc21bec2ea908b134e2c4c28f8ee506e2040c3f687ef0f6e3d145fc8c4b160a053c5428ae715e640ec83583d909f2117c1da8afc97932f2422b51af88720ad40e387170df61bcc32d85570fe2207c33c86250c5a18c417b921714f62f0c8d786d4a44b1c5c32d918aa4473d5c04a80a505a1488607b84768a2f145c36a4793929224a449e8945128202c421387170f25487e1558026a3f31bec37980a707fe241436a91f8a407441c3264ed38bc21bec37985d50e022a5c54f8a6f1122223c54780af0e2e10bc7e0865d24063b4c26681230fe21fb454c881f0f6e19e420586250c560ecc55284c71f621b54234835f031e31ea90ad215158d01c60388948a43b0ae426346af8ff61abc33c521b934a486615a898ca42f2c4415a8a86877701341dd5215856a29d26c8c7131b21484e316863112b548460e387172422155c5608a8f0fe247f631891fca41f071c90752118cba483e38b84352315483638a8946a4130efc03051fb95420ad45374179934a2bc40e181030a1e05e28fcc7b3129547d68f98940a3db47b44a251f394fa0ad457d51eda3da2c227cbc9491f2e2c3a8f6c2b5150146ce21389529ec71bec3798f62a34f1bec38091f2a33b054481751838e1e2c328bac0f707310d26384870701de39d21a2c349068a1b9c1728678a2230c9411f8328a213021c786504fa09e0f5a882c9a315ae0dac58650c78c9e1b5283cc4a70da9411683c8eff1e193e8e30b82d89f3b3c445504f71817210727a7caa115b20d8c4d24f4b816a0182788cb1106e22692786c5bd04e53bfe00e82da9d2716941e145ef8ad617ba746c019002a002c1098ee900c137561748dd49d0b2c444d2836b15b137267008ce105e2372a694c9a90a022c1a692c12905a1306e44888cf0c5a234a0d3c1a7183534060fa859c9957071488245ef8ada17ba654cb0d13522f0c5834c7f85163dec7b84c7b953e2a745e18990984b027c0cb4bcb8c8e300248fc32f1596147c4cb45b38baa247c61285b317962a3a612c98d13363f744cb4bcb8b661ecc565477b91a61dec4634547823e04dc2a34abf95fa2b9c8258ac892b31c2437d87070de62562362c7090df61c1c37986c4939332cc74a83cf1cf125661268247066e1b122a3c54712b1247e57f899f0f662a6a41fc717117e22dc3c9c65b0f251ee630b8f708f270ed420587bb0f6e1f4c3f68bcb23651dee43487b311211de60d08abe85571c2438381e780fe01f40e0419783ce065c0c982ab0bc63d3a185c0f3069a0b5215cc059078d0aae0cb81e72379068632d83b5034212ea0f3c1cf032e064c02887090df61c1c3798701057201bc03481e70bc602dc6b3830b1f02052c09a81c100fe009c168815f105a41120f3c1970796065c02882b900d2079c0c985e1089631c426b83b123da0aac82491f50c56193462c42b983ce469c0cb80511e9a247c0c980b30ef21dda0f3c051032e)) (q (ReplayFast.packedGroup 6 0x488e26b80a7013a2e447e952218a5e193233fc65b0cfd3ef61ca90e903823ef48b34a378156472c26d80a7013a024c0518b91039a15140cb921f10fe220c48d8a4121323b9c05790af146d487e641862f1e3a3b9c1ca82a703823ef61078fbca15f07342a290ae94771344053809d0126028c0e68545243e21fc51d90991dce431441287bf1fae42bc51b521f89a2029c04e809301462e440e6854519063c7415d8ee71282431441287bf1fae24f4857c43b018643a4857521b9722027405384d71fa62e44296809d014e136c26b8d3309a2073490a8631243e11d490d8f690ade3e34238801702ae30541e2819118b20fd429290070705487e90a86311d7d3f4e51c8fd315e13afe75f8e80a4372e4462792149a67290c6998b0ea42b288c55082bb125d484e2bb82b8a307024c59483c500b2460a8e5cb91014e472a8d1c5d723454846749908f07862ca41e2857500b243a413882a8a4170f2402c8efca3f33b9c13887ab02b643a47668579209a03e41a58190a3e7015403b51eb86fe1b728f2c5310db9477e8b28290a3ab1bec37785fca3a7048419451af8e42180a8d6c595090a038c8995183814e027441d510987464422567c99b159e0dac574517b92f227ec1b589e6a2bb142c27e89a0a29b268c5868507160126f65a98b5d0a0e26f288dca110a0e25fa707ce191c120f3470750218b7a4082643c595190d40ee2ed903a92d319a44b445258d3a14926ddc6711b7511b62d691d4824f049c23643eb8d4a0faa065c5a7019544262d2858683a7074c2af50cf80aa31c2864c3cd1c79422e0298c7a8fcb1f943cc4ebf9d7e121468b4c69a11631a4666508b8906123c662506b90121582822c5a704391d962dc876504ad40862d3914c9b4316d42db8da09f7712f407c4f9d838a25e27c7c489075535ae1e78e9c8e5f01ec8ae404d809a1cba663cd6b198e121c6b84f6f83c207741484f119dce3f12769d1e523d63202745cd6104ae34aa6aec5911ae93546159888a9a3f0cc45184cc199823204642cc9904523212660ccc1046208dc68f4cc19a8a32a61158d7e990f16346b94c7f8b1e165473f4c7b8b4e087a634c4851ad918e6304863898c3354465f84871ab130be0e2902e984b069c84480db0a960ae25f6c4dd17d3048c2634b8b99e60f4c63c4abf9946318471a4a8983c62a22558c621244129c60178c7692b3482c0a6447381e211ca49bc1530a022fb248fd1d308663a2a428c3e5083912de32d84b6907f096c0ad837906b51e36772878d20a91dee0f9877980e609323b3c35b22360d5a3a4c65d065e1d1e38b8b8a8e6b1c5c6178be88e0f485c1b8921a8d67135c08b46578e121c1c2de8273221202140e043138626066c1a345ef8c56142485e45b39ede3e122a3c4c7117d0c1e4a58371125d082e026820a855724141b5893882f3485449b412d825a029c0cb412d82f240ac61281790bc20c1c19b8b8f0e0204a42d9812d118e0aac0cb8547051e15260a3824c8a8f065c0bc812d118e0c1c3808337025216cc5c7902d244641147e081f505210aae090833705562afa183c1790bfe1114183451986c60d944d4430782f217fc1fa86f3025a065c37d8b0b118e231428c8ac5153e1974197830706be0ffc2a3837b13462b5c0e1874715de33047ec8fc08a8f0d7c54f86fb23060e1481089a3161a151c58043078de605e42ff86fb23d204b40cb8179153e2c2c562832f0cba17fc2f085d5230615240f289a315c62c342a183710c5a17bc1838ad68bdf04b458689a3032e0a2c5d08c7f1602141c1ff8e5a8a93460c54f8ac5065e19742ff83f50df60a440408f0d07fe40844d18b0d16020dc42a3c62d23be1a4c28386c08a3330940968944892714648084179832e029c612812d0de647b40e88493084a151c15584d123ea135c2af81971f2e02948838f650a9247ec21b8f9d02f2485a2a4c92f128e484c294c5f71d8d124e0968c2523da14a42494547824204d42a345298de6135c37d91070a5610ec36a91ad0bde193a249c197014e065c612812d23da3e5c2ea852923f6025405284d70c9a124c7ce921709a247d40bcc1790cb61c3c26b81d11daa1754195832f171e26945418af1242a0e3c6228abf182a2c0a0bcd2170e1e152487588250e9205e2249c715056a485c53884928b6700fc03989588a53309409691ed1f2e17544a5920d125e18b426b864d09273ad46348c6d09a20ffc8fa8ec71d86196c35990c4852f14a436d419da2e22bc2096c197014e065c0ce85e10cae422c14b8b8f038e177c2ee87350e2e175438085570fe61cdc24980cf00c6093442881f303ea02542d987671a4a04b441f8fc08ecf071c38b85570fda1edc3f887d30bc215342ea8ed3065e247c4cb877902062b0c2668ac08e8b2a941978aca8b6717842ef85dd0a9a1c043bd85871a4a16ca249c5e1015e02b453c42978cae067439a8197014e0cac0e387170df61bcc2ab87f1103e0a5c24985fe852f071c38b85570fe61cdc3f68767066e0cac2f085df0bba15343bd8745015a033c031829703ba07d42c385b38b661334908429786561d1438b854d0df617542ff83f507fe091c1018297049e0a441af8385204231ec6548c871aba1e4e27f89a08e8b1c5c4c68a871aba29ba32bc19d2116195a32ccce11b960bb469e4657832e029c32c8b8f033a) (ReplayFast.packedGroup 6 0x6940b28099151123c62348a1c91df1ec42a0853d08c72ccc2a0853d0f6210943e38543163e14fc5a2818d08c63bf405c895f086e2d3428d90a50bf5118e2a0853d11de150c58f853f168a23c437d8a1d08c646d23d8c4db09a231b43d885150a7e15045a485270a562cc43158b4a8f6313443d887c7084a303c2688c6d0a8615045bf85430a822c8c3158f0516491a8620d8efd097a0ef40d886a109f11a968d3841a8d431a8435285868f8f150c2a087c718560f941fd9183164614f458f8c6d1e0a2c943158b7ea307150429e854309b62c7a5bfc4d716291f1e61583e507f606346368c5b16fe13443e34b7f88be2dfc62847c78a8614f43e38b189f4b18c45534f298c5a2a9a782c71f1e5130ae1fd87b109a20fec3d8818d18da14fc29e84cd0f8e2ce25eacc31079a308a5bfcc6d185631925a3c62d1569257605c84208f8f316c244848d184644bc5ce47b18a7e150429e8425168a1ec45a3872520291ec62a0853f084a14f45a28c6d0f622d243e384d716611f1e29f853d0a822d14315910716951ec629f853d0a822d145bf843712b91d063808415098d16e61e98b7a87c71c7430043af807e02a203dc5430a7e01ec2dc83e2831b31b43a08c650b362ed42b7856d0b120eb41d783f9187616d41ee87b11df21cb43f388010f8e302c0c68c510802316c35b8fbd1e0a123413a827d173a2f547d290071805063629f85410c1230ac5ec845d18b6121c06e818d17391f8e1ee87e31f7943462f091aea18f105c15c47c7850e1f1a857c5b720111d063a08c6ca1330f74632506982822e727dec53f0a7a3ef25ecc53f0a8218241cf47418ad6308c1e983cd16f630c48a884bd18a21504304853f09060e7c3e487410282052c5ce8bf700622f62830c141171930ae29f85410c1211fc8308c2b073d418629f853d0d6e11fc2884fbd8d6e14421eec5430a7e16d41ee4f858a7e150407184588fc73be43f1460d8e4a3c220edc60d03b53bb629b91ea8ec7011c3b14765a00615ac80c41d983b21d925dbc03900a62eda765c63b0c82287274cc3930cce1c2a734c05f1cd13a3e332868c9a633b2c1114cd79a620c141778cd69d0f47bc6404e778286313a734c5ad078d39961d384610af1398e1a990d09a6332fc1788d309c8339041514e618c360b5a6e1c62b1b85186630e86190e1519a6334870b0c3a131a720c0bb04e138467768f849b6f111430146138c2618443854db18b321942689c69f06b91afe34985030d7d33fe3908f308d470d6407c86a90d4611c267dc6630cc2161a67bc33b106d320e19e82449827199c3584a678e32299a58dc71b0da9299e0e384390aad25be4b789f6833b067449f4a6587863a4c52ec5a90e15295e1978178947747ec497496f939e0ad44884965a11e0a9c2f68e9282b3044408683950af207040ac904c92c310ec87149518ada15f434d90c692634474013857900a60a9a493cebf1f9e473a113c227046635fa490c1df05512466008801900ed22266898437085224c21dbc06d076d221e830832890770ed41978e108c5f11441da8e8e8a5f04840a644938876107a082c02f020a07ba1f5ce79090239da0e6c4db2396029c04e809301462e440e6854507d6124c0c4810d026214bc0cb862f110e20ec51148879112221c5338cf7213118be641862f1242487a41dc49302620434053809d01462e440e6854510760d941b78a35148221fc44190990af243a241dc49307d606242a28b910146024c04e80a709a2135c08681311fa618d40a08ca5182620ec49380cd1232393c8c183fd1c820f3c71b49279236214c42789218af23c7248cc3eb092606240a1852d08763b5c66881e3147514be29686dc89270fac90d83fd0a5e135c26d80a7013a2e447e9891909260aec21b8d33148a18ac75a4493813a029c26b8b911fa615140e6852d0146024c1fe855f07423bcc2b6857309a215bc1fc86ef092611c48fc856b07d628ec1e1852f0b36136c572842b056e299452b8a5d1242299a48cc09d014e135c5c88fd307d6486c1fc852d039a0ff42af86ef0926028c779856b09a20e842b98a3b078614bc26d891912de25844a8896512e224861da85030c563a6248cc09d014e15140e6852d0146024c1f5921b07fa157c1d084d71de615b42b984d10ade0fe4377849308e247e451d859b12320adc214893c9233027405384d717223f4c1f5921b07f214b40e683fd0abe1bbc24983a101463bcc2b98a3b0a5e166c58d89191242249c2818c1c99ef15e47de4cf18aee193a1f5cb91014e472c26d8cf919e20ff421d84250c4a134404e83eb19ed33e60a1814120d2093267bc93d128e25044a485d70cb6483433c88250fae1efc0d04cf189ae136c9104cd1874a0e842014a3b8a5a07342af86f70de6024c0518ee709ae1344053809d0a8a28ec90d883b0182413251dcef307f215ac51bd20b08350fae911921b09ae1344053809d0126028c2968b91039a151451b8afb148223244658ee71e3a42bc9088ae508560ed451d8e6519f63a1c24283f51d1e3a5c30a827b08e20fac6db4a3b814e024c51d8cf119ee11f41fa8cf919fe185413d847119a20fae1f5900704e128ee05380930902122c7308e6307ea1854734847104f60fac80382711b6128de26d80a7013a28dc5c88d32946f486c31280a70e2a28dc15d88831475))) (q (q (ReplayFast.packedGroup 6 0x2dc15349c1815e3f5c8618a66935b0cc4547496b838e476a4afc71d1fc5255e0c985fc924319c48d046c18d82356247fc25f105d23de2cc81fc91e3103473448ef85de0c041828cd491d323a417682ff1bbd23a667782e719bd239e3338cf682eb05441b5817491bb15b42be8650912727ec15e894a90a3264428c89988fbb1ab485781ec8fa3456402547c787220e123e2c03117511ec61638dca8c27001c30947af8e4a36da225c725089618023bec16108ca13ca3a0c719086647fa274c457210213a2374c56b0aee1942189c365062509b6135808504d9076e558839881cb03940ed44eb81ca13ac0ed46e38e02422c19346e18852175c82546c183ca335c6f182ed19e91a862fb8f208c8b078449041258726049473a863d8cce0c92308cfc10bf908161c98395142a0b1c50b41d78bb647c20cac717066208148c8918b10360654505404d83ae013222dc593138218e2071c0e3090e182422d460782c203e2189c32f058e197434a831310364722189c77d0f0e0c4a2aac46d018639a229dc5031021146e28290dd20462042273c6e30dc2114425c84e709f31f743e841998c8a18f42c3418d884a066427c818d09b6480a27cc4d70331117629090ac833f059427c41998a8214f42a18199163e13342a0853d0a86066458f851b0c0e131425e845d11ba236c29f8b27031a155488f85770a761bdc0cf8687129e192440c8521208514ee0cc851b0c0e14f42a18555223e15dc8678541163e130c25e845d0a7e2c9c0c6853b0c22192434e85210e1606cc2e94611833214f42a1854109a62c7a303c45d226e129c0c6451b8a7a06642a1845d0a822c7c0c6851b099a134c327451b8a7a150c2a08b1f0c2a18445f4445fa13e1b0222ec18d0b2e15ac0cc8bd5223e15520cfc7210e3a19220ccc19f03320634212868721561b347b2419f833e14fc29e8b00833f14fc2a084d115ed066629e845f08ba063428d84a30d4210947848b3f031a13ec31286e9033e066429e85230a4226b45a0860706e22ab2350c51b08be11740c6853f0a7a128c59c451b88be1a8429f845d0a7a2ce4266851a8d43146c21283e511ce12f4474451b8a36117422f853d0a822ccc29f8b45031a10941f288e7093a100a28dc45f0a8214f422e8b330a7e146c5a2445f88be149c268845d0a7e150460a8b3088bf109480a445d884a117480a845f0a56117222fc18d08f6117c33a864c8c0f427c7bf45b982ce1aa41ac445f88be117622e85410a7a2be2231d1370805117e60a845d0a7e1504231445d88be1174268853f0a7a02e44b184371e162d4a2aac5b91845117e22e81b10aaa134c23d864d0319117622e842508d2117422f84bd031a1094269841511ce14847b2445f884a214222ec42508f6117422f8efd083a13442f085e5031a14fc29e842511ee2d4c88484370b2e258c201809f013a296c4db85390da62ad41b68c0a88bf117421286a108f6063422f8607097a2f52303c4d10c0d1a862f483bd0841181e23d845d031a14fc29e842502461d0421083bd08be181c1ca839b22c22d8c14a8a8a8c0f14f429f88f7084a048c3a083a50bf62d4c21b8963184631441f481cf07a612143d08b7b173a03a483a445d88ba063430386150c2e14fc29d853d09a2048c3a0861307260e6c5b28b61159a0c3c0a18b668c0f063430a853b02461d043098b6b090a12045b483f716d911760c686150c2e181c29f854118762f9c62880e508ba1f143d7909888bf0e942cb8ef30022117a27cc161004d11a61f28efc88c7136c5a4445f87ce161a0c6c53f0a7a1ec40c68541168a117c6368ab50c62134c5aa418d88c61ec43e3818d0a8214f423484f9074e1a844498b4f11fe23c2449c4630f8e1094449852111d1224e3e384630f6211a427c86a10bc217a438485410a7a109425e9153169a10dc4af86a5839e3092350c5410a7a109477e841b036212f42aa8b4e89f311a423187b10f8e063429e842511261a941d188ef1dfa1a840d888ff0d3a13e2477c7c70df613e421284630f6211a444986a5077e239c29e88ef086e14844b688ff12d523be3e384630bc21ec4234842511ce14f42908b5c9127109447385410a7a14845a7446988be1ec463685410a7a18d455987c708d21094636818d0f62117c23186350a7a1a941d188ef11261a82477c7b108be118c636862b084a1f1c23486a50df6255c27c83bf0c6a14f421b88ef112625ae0b08165074646324abc5e10a7a134c5ad48ef8a7a134c4b54469884a31b40c687c70f62117c23186350a7a0e9c47784bd08d2106c7b885e1143a217421b88fc91df150429e8ab291d3106c20e86fb212d239e27884f30df6428a28ec1672071118e3d8845f18da14f42a18541163e134c7d28b2a88bf1ec43e385430a8214f4477895708c62c7c58c8b2d08be147453944638f62150429e846312ae23bc3d887c7031a14f4266842511ce23a45a086a10d3a28742348b238a4213c24abc7b10a7e150429e8b45099a2ce2477c7b118da14fc29e88ef12ae2ce42658b4716a9255e3d888ef18da150c29e89571632132c7948b2a92af10940c687c70f6223bc29e89571dfa106c0d883a3097a1a84279851b11cd255e3e388ef0df6255c22f91b492af178437d8701031a1f1c3d888ef0a7a239c4748b3f143a10dc2348957234e13e431180b9077e) (ReplayFast.packedGroup 6 0x220c3fc8869118e07141d083a50a4622ec29884570806230c212850102a623ba291c8c70ff221a423d8803004a02dc1d083a50a4623a420187f910d2148446181530a16220c0e28db7116e109c477d02f06da2242474c8c707460e941d3844907fe232c278871911863ff41af86db20e21c6c5f64803813e00923fcc09d00491db647788e88d7f1c5c2a74627889a100a2c1cd711a6e0b946a14523804215fc37d869f04e23c0222bc3a5074e29ca0b7d0311dc900961d383a502de1bec29184f11186160c43488530bc6232c15d88830de6115c463802511a61a4c3888153038622441b8845f0b8d009643481c30bc636dc45b80af0049115e1d383a509e2230c0a981c3119636dc45b84310e32140422b87ef1e8a189c5f58be311a5189e46587190a02070c6db88b70862054c22b87ef1e8a3b14625458382de178c4658e7510a5148e0b785e31196214c15d88830df61c046db88b7015e150c1d183a709f6160c46381c71ebe1fb43fc87db0c4e21a42918533107e230c45d88a7071605544088f050e99189e0b785e31196214c27d8583118e3d7c3f78f45038e189c46985210a62230c45d81531efe05c2313c85309f605bc2f188cb0b06231c7af87ef1e8a071c7674583919636dc45b84310a5a14ac293886907fe3cea160c3a3074e197432d889b073222fa0b7c16f0be2214c6db88b705260e941d38583118e071c21786bf1942220c05388690582234c668850d0fde3d140ba91190c4d0b061d283a70d5a0b042808f28858310bc0e380af0aa21fcc39b80cf00ce372c16085610eda200a650c16f0b06231c35f88530042004c13a80a91942257c4694ca199ee230c6db88b7085e071c05783a1074e1c4c27f86931792018c88c88cf1b960a1465090bd0bde062431284b11175372e1d083a31d2e0f3c73d4cd19dca43f46e546bf99a205bc88c853711a6160c4638853038e36dc45b842f0a46230c87e87ef102e1a4c38985331176233c31585ef0d7e029c142888299a313ec6db88b710a605bc2c188c7085e071c43483ff1e6241fc38688d31f92115a419c4d3117d1d0e27d85508c4f229c28e88c31122306c3ea45838e4a40fa2b8c44519a1117e0818635106505be75c88530c4e393c46582bb110636dc45b80af07fe029c22f88d3004b3f0c45384d710d236dc45b88cb117605bc01244d59ca6395c23e8e34804b160c01285710742004c1d381170c9e249a0b7c15111220d8c081816f0e861edc7eb84cf117d117e46588530576220c05388691d72393c6db88b705260e941d386ad0e223e94453851d118622440a985070d260dc422f8c1b0c6a135445d4fa590d2232c429839703b2171e26b88ba83b30dac0a8869507161c442eb8431015e150c2878175203e117c3a185c703b1189e4658db7116e10c41d083a5080614b429585271e7621a20ecc7870f6e1fec3139055201a30142d081d89e7722ec4698583004a15c4448913b0ca2428275cc8cb10a636dc45b8431118e071c75c88691e763e944698ee51f931fbc7a28ecf8a1a0e941d38ece9f4b232c38c8db7116e10c41d083a5080613ec2908531118622ec0a988291eff040c4484f3b9b6e1132794ca7311853c1608c85469d9f05d4453851d118622441b88bf89d8b0dc44484eb9919639d615d80a711051b0e1b586c29c9f070c0e6886896470e941d3869d164536de2f68db69be3229c349851d1185372e4618cf710d11b961da86e5206936de1d183a50186108a6acceb9090a343a69dc71d1a731b6c37d85fc9a23178420d4c77890211f463b4cf782ba42d2650c3a1074638cc71d83cf194133d64298883055a223266fc43d08351b7e06186de99af2d4478780f30ba530ce2b585770c2105ce0a881c50e2e30cc3f887ed0fde207c3c38f451e7605cc17182f121d5321e30e847098ff34446f882f11d8930ae77190b2981f07248744af7887a39a23d3c7a717be2bda605ce1b1ad20bcc7274bdf9cd22f5621e85fe95ef2bdc3d380551fa22db25adc7211fc51e9e57b87a7072a2f7c02a8b5b21662f544d783c718e206c40d480b70ad615dc1518fef001e00dc605825b05b62d4c26984d1099a11344a7864f18a9302e02a8af717aa02dc4074b5b80aa2db48478ee316d62bdc7348fad0aaa077c02a83a316b52fa65f4830111d12fa65f48ccd05d632e25f4c2e9060634ea5adc395039e01bc3d0814b010e2d6c8164bd5a16631c415347a79e46400c2b5911f05163eb21ebc7a707ad2ea63908b610bf92dfe30c847695ef015457b8b6d806a01da5b5c5a90ce245420cac65d03292da638c904e96cf0be48d64b63838a14047e44b559a1612147554af795ee11b4823809f16a92bde5b184d3087e26ba113c22723c22bda5b1cb63013e0f2a5b2c9cf207627b25b1c7210c022d862f090ce8d83335c3604b5596aa0f2a590c1e716412d6e079802696ab203c0cb8a0a96a72a8449782bd13ad292e4928a4b14c12d3e2b6916e969b28042178a0e8ec346143b082569697185423b4b4998fe321c6aa4b478c7619042c34b459ce617dc73f4b419bce435259fc9f9161e0af44a44b33857a27ba598c37115b92cae7678e4a964f29ec158893e964b33241748d3891ff15f447f4b198fd62a0c158894695ef089c6a24acd8bc604b2559c08105212a2e14587aa942f1cbc39882569417)) (q (ReplayFast.packedGroup 6 0x78c0ef81e1035e06c4443415590fe23441b488a4803f030c2f6864480330734445911d03c2077c15081b10df642cc2c28023003e160426b801907de145427a84d11f1900664458d67223a077c85981e11e3e0a840558701057e135c0db81b10df61614011801902aa13dc23b87f90346215442f884b0dc221620d1c88b223a1bcc0f081df054206a40aa855f003242cc37d81b121f213dc0558701057e135c0f1835d0baa068c2a081d903860c5444e88d5115223641c6865f02360544282869709ce3d2218ac585004611dc18a88a1113e141431741d990d60c5443141a3911644740ef90b303c20a8426b81550df606c400c81b70b0a008c27b84770ff222f20aac88b1ace44740ef90b303c23c7c15081a90e020afc26b81e303621bec1ae81b70b0a008c00c81dd003e004427d85592026145423b87f90a361b0c054827505220d7c0aa88e311ea22b4423886f03b223ca0aac88b223a077c0f08f1f05421c0415f84d703c606c437d835d0baa055445784b510c9055613a8543111644740ef81e11e3e0a840558701057e135c2ea838b02aa21cc48088a311f6070c0a881a30cbe046c34b85f51e9105561c585431116447438082bf03c2077c15080ab0baa3c7c34a83a711ca23ac436889f02aa1c440e190a8874f222c88e8701057e077c0f08f1f074e212443888f903b3070c0ec43a790220e9c0aa87e110c61d2c88a46c390c2212c426885b10ae0e9c42c451b91c2227446a88d711520e9c46c44b5912e22ac45888b3071a197c3888c448347070c0d188ed11f6146c44a41a382a20e2c0e185430d2a1c44361883110561efc0d187fb096a30121d3c65f074d1fe638091928feb078c0f0837b1f211e260f181e106f206523bac4d70c9d14d60b385348ebf0b341ae474d8e2e46423a1c4bd211d1cce1ac83550b821eaa397c6830d0e1c2a371d08f0bb32dac41b45c78916121470e45a38bc61b8a2bfc1a90362064405083828ae31414287850b16ad151e1b58aa48a7707140e189448a6b078c0f086a906b9148e58c896e8a3b2bc4599893e89f338d41e78ca289e3083c7a544e38bb63f7225cc28d1cc5117e145824c88af1c84346444b9df21cba224c6fb0db1102e32e832f1101102632d8451033712e40cd8f82880f1a7c1bd8fb0874f0e9c27c853a87731c0426343a788a246221d2c331241d0e8e096841a87431c741cbcacd0bf90cd629a84b082e70d8c2808172865314c4201432380ea3f12160c5db1239082e1ff85fe836b06d438542018b2a364a072c6670645006e18780e50eea1d7c00d419582b60d520b8c675066904662ca820082033c5427840df8056163c61081ec819f1c4c65840b1866e0b62012c59503d90086270914e8037168c10540138df21b5a004c009013e220c012888d0026002422482af1195004e00988c7074600241d28f71116e109c012888d0162176c29e801b11a60e3c1d083a71646008404e88c310d214040e285510fda1edc399840b081204641da88bf0732131c44d86550cca233c38b81950ff621ec2718075195a0f3c73840218036234c59188c30012054c19440138012006c82488d28013009476a88530036234c0098021089614dc28e88bb0be20ffc05482c104ea22dc00d88d30a56231c2038521118614fc29b886902a6070c27d845f004a2234056838f10860e5c1d083a30e861fb43f787f30f6e1ccc7a28737081610240b880cf07720f6c06f810100c600248358ae08897147445d801b11a6117c012888d10a602b41c783a107460e941d384570ae2100c46188c7084a10f429f81c709fa22dc22588690aa2054c81787ed06be1edc3999071081604641da85468a3b006c469871d10a60e841d2853108ae15c420188c3118e10940e3844b10d2054c280902f06be1b6c34f88a706c62242225c0250895101e2128439085e232c16088b68037006c4348025080e112e0538cf4880f006c194c09d10d10b061d183a51a21006e2bf8025111a0e3c20388cf05821c3c22f8523118e14742ec88150f12415c441801b0386027c429401b8a3a101c467870f0afe117c012888d071e0b0429188c70bb220543c48f95058a20d40a8844b074a0e9c3a6811909a222fc08d889b0b8e230c28a84f10df240b419483370035176629f85431186305445b451d874e0e94453851d1186171e20388cf0e1e0b04012888d071e117c29188c709a222fc62285c68aff0e941d386951be1148e22f8407119e1c3c1608025111a0e3c1d283a70a7a07142868fed0fda1fd43ff91211be1117e012888d07460e942ea85d90bb6232c66f88b6880f1364203444b804a22341d183a5015a02c442988b7087e3dc2203c4db118e071438983a5074e22ec203851d114e05441b5869508be2242203c8bb09b6231c46188330a1a07143898c6b21023fb2012c8911b6e22dc01288c7084e1fe42918869074e0e942bf851d1186054c4698693004a231c3898371038a117c45d87d509b2306a012c0250896027c203444b8bc6112a203c0250ff2148c1c48883074a21a446983711b6e22dc1d184068aff1fe4012852310d2234c1b88db7116e00842bf83a3074a0e144748803110609c47fd84079196172471f8e47080e111c72648e9804a1fe429188a711a621a46db88b7004215fc4638da3085a232c7fd809f04e1148e01290491006) (q (ReplayFast.packedGroup 6 0x2802455c26502c6416478048a9846a32da04bc50f012d229e2bc82a880b7016c02b809a8c4303dc3108564914b0a2c4da48a3807223da256c4ad22752286043809a85370a6c786489f8b1e07aa02ecee113ad001e003805c8b4b001c2d2472f800e1cba44ec0071cc11fe600387f89137001c5904899800e2dfa44bc007181d1dce003877284db001c1364125800e0492239c00708e519a60038668912b001c61c4159800e05620f3c00703cd18660038618911f001c532487f800e34c243cc0071fdd219e0038e98909f001c66c4847800e2e2230dc0070c35211600390e8907b001c42340f1800e03c2416c00710791fde00387f69057001c7cd47f5800e20b23b5c0071055181600386048e17001c78141c1800e1c2a04dc0070381025e387876a811b001c04b808d1006026c0e48395016e07046078869041e459a3eac2b112811f16003805d078d1e0621c89fe8897112c3a9474f85161eac2b68f688e830a2c7b546b389424522325c27d177918ce04e80a7129918be141823501bd18a65e783ee8c1b13fc4be46018296091a2e1c90d121213fc48545a189b20cfa2c2c7c51e2d15162848503160114d652a84ff149d13a628484fd14bd12d6596842b12d910be3c0877087b7005403b42ad8c46161a011c3910a8a1c7c34f85a48023223c3598011096a0ab400c81e303ba077c01182951a3636041778d7c855b00440f181dd055a050c0a58a94855b07740ef8063048d06d60f181df066e3efa0cac30519a503fe34e910e803f078c0ef801e8047078c0ee81e11b3e34841778da8802318bc42780110046170a008c0110bc205542c285730c961b3c2fe40fd88821832011c02303ba03960ef8246809b0cbc3a040118022213c21588b48023004407282ad109e03f44628867038e14f400c80ad02aa0d7c1c78845116a22942ed85350fea2304468888f02a614047728713085e01347ba40fd832a213a026cd910faa1fb42748b630b6a1fec3198629036a0f6c07f80fd0b420132156c0e50022219c4628151109e18bc45a82ad02de2342156c5c3038e00640aa835f05261c7444782ad025a233430087171f960ffc1fa82c11ffa22e445e900f11810ab60ee81df1905065600c82ad10fd03960088155003207740ef8195109e170c45a887f118a150c2ed837906fe2294468888f0d2a1c4c07288990626320c46640e580320e3c0f181df1242039445e88cd0cb61d3c4b540118c5e405c00846b38b86213a008c1cd0021170e00c82b110f1004644785730b0a004426d864a804707740ef8c83123100460f181dd0022111462a401180460044359405d80ba31ba045c08b0b8609ba448c1c9032122366a782f11a5d222e06080268bdf071c2f7488788da107c73444e982a60714274488388624742440ca6f152e2a3c0eb8a9a90fb2b8c5408ac503ae2be243dc98d132e266c0eb899e90ef1c04379868c90e70bcc0f545a58b4a2972004c009168d21c60048c3290df002485b486d801223fa0ccc009033118460048610833f00240cf486b801224c2434c00920ed21960048cfa82b300240ac4863801240f2430c0091d95217e0048f1090bb0024544485b80123a3242cc00914392066004881890af002483a4855801241ea429c00922152136004905e90970024826484980124362423c0091e79210e0048f80906b002479c48338012402a413c009104d20c60048fc0905f0024417482b80123d6a40ac0091e8520460048ee89007002477347ff80123baa013c009004d161e00485868ff300241ca8de710fa43523f0c6b70ac113c679085611cde1adc73541b583c607740ef83051a3106ce0d981b4819f0714067406b80d613c21d2c65d07491e261af8be88ecb0e6c309467f8e2a19fa1dbc0bf076d07660ec8c8489cf1614273400584fa0012128c58504a11d7e0af875e804b00cc01246918d3a1a423a5c5951ab91b0e11e87648973020425c418d831a2e4a34bc18d16e51a3e0c68c488c8b0634621457980120a4c00c85788b03071c5e444e78cd63492002c58f00090b4630a8b4284a319ac16841d9846e32a20aac1e103ba160400c815503b20944273462f8032213c15a88c88beb02e477e458182aa3dbc43f8361111d05560f181e102aa3e44452451b8e3e418a15fc337064107667b7887e832b0064156884e82ab07840aa82bf03ba077c0ec8155057e07740f0819509cf36b46914195852a00620aac8d1057e09d40f181e106e605540ca8866885f1a3c349869523710afe15f842f171e0cf427340e583c6077c19c80e489cf223c46880190b0a15cc0ef81e1119a192c3168d8b052a36ba217c87f085e21fc468878910ce0dc4447442f814e3db2216c879119200641498d50857f07740f082911ece00620eccd791a3a09f46c440199116077c0f091870031007e7df88768033222c00f801903b210b422641d983b221e4445911d0e020afc44c888b223a077c0f08f1f085e23240f186fb054206c41ae88a5171e223c195833d0e82233225ac32b171d10be00c88c4885b077c0f08f1e83b3222c0ef81e11e3e07621d3cd1307010766445801f1ace0e9c21681d910be10bc46f442d83ba077c8f343a79116359c00c88fd057a21720ecc0191116007c1d381d910b90e9e00c888b003e10e421888da862b34d46a082e31985076621688548347) (ReplayFast.packedGroup 6 0x1e6c10487951ccd2c1e5868acb15ea2ba426686e515fd0ebe1d78b1316162c146e181c70a12151634990bc875f0ebc6e185451d850ebe5868aa5160e18c427e8ec286a7252c4a2892f1292250c27f8bfe850306944af824d048e0a641ca827904ea0e0c1a88772834b09d40d2828114ca0ebc149801904f20d4c1258211041e2dcc5c98f010df6014443b88430bce185c7ac4b93916a02ec149801910952dce13a81971e0206a405d8279007e3ddc0c48bfa84f72c8413d8a4694cb00e411e82a300a23bc21d7c275034a0a0413c838906a6092c10885e7200a3c0405d83ae8bcf0a4c00c81970bce1bb6004887686a709d40d2828104762dcc1514281834a09e413a8c3318360d4c61986ed04ea06943b18293003209e41c18b93069609941a88bcf049600e4140806d1006009c14e884b01f22f8c5324bcf98660694464c03f16d50d4e6198275034a09e411d8337067a30344648197054e06dc05f81c9052600640ac838306a609941a58395007e3ddc013856b039a03e439381c1097e2f3a619c6ed04ea42e40d24c258e3603fa464c27504f20df401f829300323bc42b68051119209c2376c1a504f209d405b86ed18360e040e7803f11d5306e1be8b7f96fe3dda140c039047a0a0477846ed84f209d43764c0f8c322d8e0788f8c8da31b440e04a65a16609d45328fd309ae11942268b6f0805299613a90b316c607345324b6396c611344a785091d592fae1fe81a697d30d440bf838697c7063c5a04bcf803a047473180f9038218643394bc99792122c2468e0c9793381c2478e24977b12246734ba78b4a0f1a5d2ccf318f20f3c67e4b4799ce38942438e1c8cdf19bc335858691d70a4c00c839504ca0d44401809a8ff3067c27b41a58ff206945a3839504f209d401a91c3174a09145de818709b62e9c47545bf8b7e07025dec293003209e413a8b4100a2210c43b863b07111fe613a8197034a2d1c149801904f200d45a08de710d6061c00b8ba5048a07343fc8ba796c6030c14c8c75089a0ada5d2c14b034b093419e81a5048e09345a3839504f209d40cb8de7174a05fc3bb82990ee52e961ca827904ea02a41c080410eee2e2414c83510f42423a5c9c94b05762c420d2c1a9034a09341ca877296c72d8c5844b4780ea2d1a5c4ce870506291a5bfc56d18052d1e5a3824d04ea2dce19e8196968f09e48028de70526006413a808d07020d4404c8b4696d70a4c00c829904ca23f25b1c2bb12892d5e69f8d43091632ea554c89d01f12a9e07c857895170d441c0495d86a2026a342c6850d160702498ca8b0ada3d32140c051054d09e6140827504f23daa485c90b126232741e68c9a92630f441e98e2c915b10f41e34285a232253213cc27505023da42b688ad0f562a9c13c82851b8d22b6456827505023da40288de716ae15ac3b18931047a42cc153911f12ba2c8a498c27516ae0a047b480511bce00fc05487630ad622b4554839502aa092c55384f9041e0a6449883c8955308ec12090b3054e0ae427c48ad84ea0a047b480511bce2d5c2b58763050a22b42ff843d12022aa411e895d054d2aa61258e69148d240611d824116c522b61428275050200fc7b480511bce2d5c054856b136a1d8c5b588ad047a21ac85982a702ae447c480895d0a6e389c62c8aa905ee2a82456c27516ae0a047b480511bce00fc0548b6b0ad61d8c0aa824b148e083c73483c9018622b25b5c27505023da4028856b0ec608ec12090b316c70a9c15c8a4696af09d41408f6900a2379c2b6803f02aa282c802820f1806009c0af8b47872a200c4464b43835606f406d4b3b81b606f46124b33810a0312596c6f70e1217f2591ce352192392a590cdb31b720f3c644486590ca1a32570c131027a026a27cc4f91c792aa615d90d312952a9e6d5827b1cb92a2603f80a894cb46ec86a4a5f90ee446252ec6670d19296638e85fd00a2065c418863b10ed29562448e5e949f1c6c36b4a4d82be026a4aec1b112ba4352519c5ff129d287e00b886a943b06c40d4819094031be4377868c933735946aa83d3190126564688cc292fb1334847496f85f244ca4aec3ff120124c643481c90f412476700830519c10b4e1698586923308d4651490b9c72327c1e78e2e920300d40d4857911ff04340c848fd9006225a47dc6130b0d0a0614088fb050a35ca47dc2811a9905160a2813303cd0a0614182811cb923e62ff894c91ef0c5c8ab48f5886a2a7a479c2fd1a9d23be415822291db051c475c135013523a6434809a91cb03ac01348e3809e4402470c8150da9237e1978ac483d346fc5114109821207a246dc19f09e92366151894c91af0be411981e891ab05b435e899491a7047407c48d185f20bf46b448cf8d7a1aec75b48cd856229ba465c593005e2e92464c01d10dd186e30d82d8918f231c2148b3a918f2aa42198aa6918b16fc1f741b389de06ca25ac4b5086a46ca461ca59149a287c53184e3146523061588a7c917f3c3c8038ba6917b058c01347c783821b543e348bb91760be41708cda917733941768dcc87db0fb427948b982c622de0af8026916b06a482048b38726048404d48b1a1263f8a457cf5106ad072e0e58844915b0e5409181c902b21e840a6807310d122360e780b701351db63b6888d1979109e2138433085224544ae89fe884f283c48b842712ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x281645c88ec89e7067c279497b940a25ea564c8df13210d9e1b389908c370d6c0af861b06ad138e5748acb15fe138c5434a95891a2d1a532c50b0a12260a2e9c66d0b5d11be23785d280bb3b8402e4a4d82aa002436b4a1f89a63a4a4edc03d109d276637b87090bf526ee27e89ba93a7386464c83d31c1127368788fc4937344d434649ad894e1932324c56b0aee19224d4c089033e0fba4caceb31d360f4465a4901920226641b489a88b8317040e0466993b6274c4e689dd09c62762277c121072619c41cc8669038203d40d784cd098e13bc23b405d80ba26b4551495d8432009a480c37306ce2b7246fc36d06de26a2468c33d049923264ca88d105f6342a435c86b05ca0bf466d486b9a160b8c6f6485f8cde0c9241dc66f20591ff60e683888f8b0d2c16b857d1805161624785848f271c5c7dc90fa8eef17142c34729810e09c2386c7170e1e2d72372c099011e217a360cc530d820f3c54a4455934e2644197899684f3115428684ff1371065e37c86e480cb200c526405180a2019413a91bd00a20194823872881b32574136405180a2019413c82750e1a065c2ff8b2d00da00d409a8147087a03623aec50d0f251ce67ed868d0cce088a386c05100ca09d403a894c8dcb171433745ef8d524692157cd6521ae356a0cbc07500a103668e1889a80a309d406c85ef002217fc028871d0bfa065c2ef85dd001209ee1ff8c0080a3036413c82750dca09ec39085fd00a23dda13dc6e501b217fc2f7806504ea46f4157824b0ec61c3457b827a8e1b09d438642af8bde019406c8275032e17f48de86ef0dca17fc13c83830ec61ce4457827b087a0cdc157473984ea1b94386c27900ca1eac2b68f768dcb01942f7827501b246f42ff8247087a39a41fe8b888d4b3c64847460b8c323e321f4c3e91df917be82380d88b0315ac43f439d803a03121a8c6130c9e15ac33942af855e3bc4005800f17a20f1a157c56b0ade2c5c1e3426b801600548418ef081b309e41358f2f04f209ac188803f0b02019478e82751de2014406c908902fe0e0482483ff0d3e059c7d987c70e360abc2f740d984ea09e42c0826b0622019478e803f073a3bc42b687ab04f615ac06c8350873b1bdc1c886ff228d036606c843f0f890d4613580651e3a00fc13a8ef10ada1eac13d856b16861a92135c0651e3a1ca4123839d04060e6c032827904ea1ddc04087ab04d615d41a881cf10fd160613a80650b0209e2157c27906be0abc305916d15022f0c53f46d1905621fa305c2af131917be13c835f23b245b22c0c63307110d4e36586d0811b45540d4808c81ab0364069809a81973bec238408da3ee15d443f406580ca035406583530bc63fec0468b6c86a7019406580d50526006413c8275101e40148c386f30df601443fa88430b02052c1a940cb8196035478f80d51f5a019413a8e690bdd032e06a806504ea203c8029187019617be3bb8e7d04f517ae33781c08bcf1be41a783248b030e0c16788ae88cb0e541518f0100ae09da1d7c0570441023600a808c863b352469682f11975069600383c481ab0c747f1871d0bfe178c032839504f209d40408be901aa11940d240d581ae035401a8878834b09d413c831d1fc61c7404087250e42178c032835f208e3e2c59b83af21660a9c76989fb13ea06944f189ed13e21b9448841a5916a0cac26681a488cb436c1fe8f8b0bfe09e413a843d17120f1c1e28e690aea471c49043af80ca0c7413c8f8b0bfe0ff47718b88863b09d4032880f013a09e418e827507010d4e2f585e6863b073c05b809911d50a0e0228ef4850312f474941a5922206944fc427790560882120c1c503862452104c31d0381069610489ee80cb069413c827500ca3f8c38e838280cb06944af81a500ca3c7c10682111f8e02ec0d880ab1ff63eb42f182750bfe3f8c88c84250e1a1bc4377872506ba09040318a650ffa00d45a0886b07ea03dc734860b17da11ec13b8071160e15142a942779a8a09dc1418da6848306940328fc71e3e015c05d8293003209e413a8389109622d411d877680cb06944af8064811b002c50f406580ca018c0d285e30526006413c8275050200e411e824116b621bc8598f071fa2303400e8017015606dc731838907063bc41a5901b0b3217fc7f184251e4e1c34392884b01f20d4c046847b1cca11945838545153e2c2c57c8ac515c618b441d408d84f20d7c26e846b011a2a645838aed15e62bbc56084ff065e2ffa046c27906be0ebc27d808d0b02154e54f88df16150d4e212827904ea0e241af8071031e0fd427b83528a8b324c2c084ff16090ebe1d78b0b160a2c4c2818580875f324c5808b0d0a0618ac761428180ca09e413a8389070601cc5b58d8e80cb06944af8281034a09e413a8b5b07120e0c132835100ca2324125406584f209d41c481a51fc60724766831100c902360468dc3075e2c2c58281c70a890ebe1048a9f16022b143498e11081508260e385ef0dce154a046cb0d16262a94565920121f5019613c827507120a4c00c884b034a08ec7838fe30e4a17fc04690b301560cac0b583830ec61bc435884250bc60d7c01f8f77031e0fd4013856b200e037415c8353075e2c1c0328af316162b2457384cd0dca2bf2032c23b216608941498901174a01946498cb70c5a2a7a032cc3d00ca041c39c873d0eba) (ReplayFast.packedGroup 6 0x3a020dfc00f003a06fc0fe4113819e1c842fe85e1143e3462067c0cf014e044c823801114b1044e1258d1d019e0cc4089810d0e06092c8788cc1184237f2198c0cf228a07247d588b50f420cc23a2c745162520a654c8ac1065e2bca220c50f12fd08c60288afe819f082c82380cf027a04c4118871d1fc6475459685fd1e5a17842558ec910820a06074889a8463092c85d883700ba0a042ff9047049611144988f1f239a08c468c42818496033c07d820b198217fc21283f5088a27ec4bc89f50e261434655882922f6054c80389f284632d944fc40cf9596082c067871d04620a3c69c42318496347456580cf0e3a3f8c8a2824b0416411c00885f10bfe475485d85fd0db63cb43fb85df0bc20fd414689dd164e34647138b57050236843178c9718ee3252067d1451f562b2c125904719aa24c414785ff23aa42ec1ad88371a4a08c44fd897922f6279c0a884f9019e11044fa4d25a39a45ec6fe4cd58496335468ed0bb106e017266accc1228a22d412585ff1e0e47544fc8d1916ca110626887250882223a5b2c3b3084a411c48889f5087a25ac3f687b716c92b2e5659047007a2a2484d807d19a92b2e1258aca99ab2cb45704cb180fa2b8233cc7170cf12b6e56d82fd05ca335256dccef05c6377a565d047116a32c24f1c0070136021401343318392411c0088b911a3a1372118c331046119be337883686632b6c19889e322e62b2a691c0a1012234864018f989143021445045cb8b961d5268fc00f2329347608988350299346e09889d983ce426a4adc0eb112925568288f0913b2223c6234907920e2554283895a9a3338248e08c98960f11142958b0691eb23d44974d138d921cba376d047002217742ef86ec984330844e14ce387fe06425e4cdc51c561aec711412b825603049044307860e24125decbc919c62ef467545c1a27217046014c21984227ea688c69f0701334e175830319a530861b789d693c3206c33c460d8a1a18324eec63f0c8e161a4eac58f184207c230cc61908e125d62f18c9a8f1b27744f089750f1a275267dc5e310dd05a600b816895ff2bfc4e148c59cd2231266fccdf1b992d0602889c296532d0451143278cde0c9a462cdbb07862ca42d483268107020c4624169802a05a402d4cf7a00e2ac267ac0ef05b933861808df899bf386c1778d4092c7141c4b1491d923a34f24ddc5710a1226ea56dc9a715b60dac5894af595ea2a6266dcdeb05da3592634c4811c6131866348c608f1311d4493476d8f121db266ccc811a99221602888849417411c1e581931415061e0c3817f0135065e380819699a315ac7f24885803221d4159888495a7009c077c0ef15a5330e2ef85ae9963203c78391bc995b1c8c38f864c913333a46a282ed1ba106ce0d98898990b401c787468d8e361a32615d1cf185632124efc6170ca116fe0cc80090a7116ee2dd85be921f243c4ef843913b932a60c99005079532864628c7d10cd0f361e68cfc993f26bc8a885e90be90dce1b98aa498bb19043b54657883a106c87181a9036e195a615d1cf18ba122c76148658e3621922f5c3930bd52d3661590e292270af44a24427884a109a441c05521f11e064898b4d1226220c3c04c9d90860a9a64dd0db10a93216740848d1cf10a968928053224602dc1524c838cde218a640cc8105fe0b9c66e4c819bba0bb46764c759abe37a41768d028e63095c398914e91bf42ec43142798a9a09e20acc1c902b11dfe46f877e8f8b0a343e24b7f851a2dfa046c2990119192e2c7864a98df1c54862486fa23a21ba4abc05112ad21b62b6886c909b312c426482f989620ba161c05105852ebe0218bae966f187c59b4931851642e2386c7150e190fb6145893082cb05941f648ab817622aa446c3951119314e2188ff8876f047c1db4c4b9ace0042624c34b0ade0a242b68eff04e120ae101882a8d47057c35147618b1a1d825b4c43316d1064e0288192988b0bfc1808cea9887031404d42d382be0b4a3bbd04700221dda593cb2713dd30f6464911697ff380c672848f1c350f6e00683da961b2ffc5864c3993e20ed44f64c3394fa48945424c1b864a3d5c408485f90be077c1904baf975e0f82606c8191fc12ffe54f837113452bd657a83711339218e7ab886285a70554169835a95a703cc04d44e389c64412567c15f01a9278e4d38331132d0c4e4fc89e313ce27ec18989d689c72b3c271887b06d61c4c0e28a7705822b4a56bc9a3153e0d8c56b496985aa25a416b42d384c60b4c1ac4b31842e091a2a3c5471525146628c8b3097f7138c1b8888097d30a2c7bd8db08eef20c43bb489981e222625f1c2351add2e3e7db874c90e32e3c38e8b2d217621c452f87f700112f4641881c0979f2e241114bcb8efe288a5c9c72110e12e26101839b00a6422402d460380a21c84301477f8efe29121a4c34905a92dce38e86da96db3a1c5d282ff09f12d1e028872112ad2d061998a42966f0d3c16b4b17869e22520e5c38903960e0a301c1930c052c2e1b58a34960f1c741f186fb0db508c665182311b0d2c1624784871c6111de0788476874f0e9c1c44b019166022442b4aff9a3e290a502c39114092bbe5e58aee8bdf443423a85ee95ef080c10e882b873620aa577cf6310612ba6594846d21fe0f0a2fdc5fb1e1231f252dc50314b5019601a8065004d)) (q (ReplayFast.packedGroup 6 0xab61b984f883fb1ae4523408981ea02220ebc36106cd068e5128a291442075c50a4089811213b431440b9813a1db403780750172166c04f81fc8173027c82384a701721db403a84a9110a035c26683f9193e01a40688c7b092a01bc0e7808f004e068c3ef912501dd068e04783ad0eda035c26683f9193e01a40688c7b092a12a409a84d7094201d403780b9094e073c032802701f2217c2ba87df17d2406419281a31f661464156485f80ea217c5f487df844e1f7a43dcb8f1c411db60e780b917d60f522f2c1e103c60e9c0aa43d58952053205cc09d017107166b9858b1ae902e61fe84cd09b2135c0a581cf0172027c61040b982960cdc0e780db01723d0419583a9208e247c0e241a383460e241c08c0111d6057c4ae82a8855b05541fc90470eda392c4638c7b0bea3dc41e087010df617941d682ac838b21f443d89e5038a1c6472c87f10f4a2b0c1ea8afd076a2b9a3efc051138a1f7a4f2cae515062b1c0eb8afa93a3274450389e503ae27fa605c9f51f3a302a610d0471e820f2a605c9f1244a27e255acab51cbd2fee34f8b1a8fbf3a747488cfd0fbe356a5f4c07522463e7c152888d0aea1ca25c7cd6f04523662561d2250aae2e3c5614be3836e03e437948cd919a24ba5e5c75d1a51275601789d4972708348594b33832625341ca81c086e71dfc1b94aad8022009c55680a8963f01f40624b1789023812580c19d154e18ac7cb4a658a7a15042a18b1e94231c04780444194ca11045084add85622a12564cbe319651aae355872e9213140c48448b798162a7a1bacca3045e361a1aac35506ea22da495c7d51255233646689d695770a645994ab599da35343ef8e528227044c6594509859a2fea27ec50909fa2aec2818ab4955b21a407c43e191e60f847684a49949226d2526d0e111e5292e36f8c209357312c64e446f8dde26aa1b7c36f227905860b0846e93c7015c4f145d38bd2174a386c54d0e1902360d8808c90db15ec5c945bd989621b214ec5bd053923960f188e48a8b1c4c2a246af8e1e1aba032c39100c90d46378835094930a3c5f449bb839e2c024d5c6fb162d248e38d8a4c8bc326ac4dd85e08a131424556436d94963d1c491843114910d861b6836113310dce5e5837315910dbe1b0836f15b90dce1b98bca9983064c46c4cbd85b20b5c0798f88905b19cc416436795260d9c511429d853a47da65dc3370a5d325e1068dba988b436c10c870110c5247615a893891e7247464b8c4511e632f2622c2f705ea333248ec91d188a35241818cba9817071c49749eb9982302c17b82fb1a95214642889eb06c6260a66ac62b167d33066058ce11a81183e0e3860e992f0be417982fb19dd2b6e56d8dc8914f1c0445340438086213a64ac0ef05a9321e0de87091df931ee77e841d0bd20f2263bccf71e1d2ae655c848d08fe3412639c1d101dd26de77186df136d310e59b830b0da12ade20f846d156d308620d841d00ae1b125fdced9004d2f764498b10890f2ae475384871a0d2ae66858eab09023ac24f1c299043516c610788548acb003c2b285770b611d2e28c8b228ab7156c39347038e061d2c6ab49358de61082499c933126a10d455c4933886e10cc49943e9804e1bcc1f4454b99e60bb46f04087810e278a0d2c54b03492b3e1c88ace96cb07dc8ab4b5f860a2e92574c92115d12d5e75a8e8107a632da594c635154f485c4a541f79f5a07da4b2c965017e030c1e2482f905e40a458e41f7954e39a42b581f68caf457c32b446788ce26fa02cc08500b2031225dc65d023612ec5ee874c869345a444e829f06912996532866888cf20bc2338b1c824f20bc0938b1d8af20a82589c20f004d0e76420884f073a045a383ca3b0e0e0c1a57fc02d006231ca57ac2470672455a569c2030736078414c820f04ba2b4a050c0910142009a579cf931c652b2e123833722ad2ade20e841b018231ea555c4bd08e90c6e02d831b18850aae742917b11260af41554aa79f5a39a441792130541187657a85190c3a249a52ac20d048d280e1118339043d26fe15081b1036e2a9a454c8a91ae925de2bc8f0090a30dc44bb4547996e08ac6ce45198a8e146442849b788da086c82280570845151e2a3885092ef0d944bb491786e227ea445c4350866245a386c70d0e261c645af46f3817a222a224c6f3089125ee8e9833e8ba70ef42e949559ce63aa42418eb4908f42fc329861f21cd1e8634e8c868e071d2c74146ed94aa38d2284caaf09fe2aaa27ec4fd0a122ada334c97b140518765d08ab106ae0d5430e8df28bc326fc28189b6880f086420344e39652270a203c12102b23e62140c84b1f31044e11b8d6e819f033c08986ed2231044e3d081130502029c1c24281819e2b2c26d84d30bc2287c43b85e30bba1e8412581130e42239c823801112aa13e421291df1fd6348c2714113819e1e8408986ed080e1a0c42341138f42033c47390470022044c1bc815b1a462b2c37d8b1d10ed044e3d0824b0722044c067872111ce411c7f184d309b2136c5798acb0df6178443b888f15fe33043348e8705f22e9409e813110820a043814aff851236c47f58fab1ef92bce06784db09a61c847f1839111ce2b2c37d85e1111e255427c8425161a2fec43d4acba232033a52cc2fd066125fe75f8fcf1a1a120c67947a1968e033a198ccb71ad6) (ReplayFast.packedGroup 6 0xc146b241cb88021b720e2ce9507a232ca0dece9d07a232da0d9cab9090d069e5af8330834b1f145b2417d97663a8a092c4b1097a22fa06dc1d706c20d9a06ac4c116c5034e5858a44813b05f4302401f813a007a05bc23b1ed502d62d283c88167163c0e24099861e3652047ca01149d01d634f8a4e80df16dc072406985ee0b7c6f1401f813e026403a8f23013201d48238769039e02cc0288099028204d40a5807500de01a405b8a05003e012c0f38857024a2fa411389c2803f0264037806900ea052c02880b7140a007c89b808f0ada09c406940b3813201d48238769013201d40a58051016e02cc2688141003e02d451c88a31cfa3d344bf8fcd185502de0ef80b6816b073c05980b5013204d40a080d50096404c02884d1003e303451c84730c9a25fa06ac0b3016a0264028814b028204d40378069003e073c20091372026074c2b785730dee03545028387226a23cc1b38ab48167026403a80b5026a052c00f84dd0166282a05bc1dd044e21d2059c07500de073c0ef80b3016e214c2aa912322ea0c82059c075224a077c03488190166088477185770b56035426340b380ea44940ef801f039e3c6405980ef1376221a06ccce51c06121470b40d5803e073c40c847681a7411c65440b581ae0262059c1db1e3102660e7809901a6036c5a18f41211202cc05a80d5116a00f44728fd5184209347b48581049503560e7833d1841034e04c801f039e034c06c81a5034e0774842912b01a9069e0d280d918ce2d020d2c0d90612034c00f81cf0496080c1cd80d481b30ff404c8143026e0cf419d8f6b0096282c77182308133026406c81a50366069c4e641b3888e036404c81a5003e073c8788958834b073c04c8c2101b2026463383fd00a225cc00f89c71416111c1ff843f139639a428589c881b3073c04c8c2101323dac0a1801f013204dc19f83fd088e10fc26e80d9062e282a06cc04b124239a411840d593b61b9204cc0990496093400f914901aa13448478c47088e035604c824b04060e6c126803f003e073c26e89590246079c06a8f4121122e2447283cb1ed103560e78099049a00fc12582030736007c4ac80d3109d026604c8f690ad61d8c0e781a5013226d43b1801f02860ffc0288c2b1471026619b824701321344847842d188e111c04cc137039e091c19b80d51e82083c446842d003e073c101839b03ce077c04c83ff087e009c7348acf01ea0e045f690710559035619b8247085a007c26e8203073604dc0a182251596036411186c50aea15dc33680b90f56131c3108c47003e137426381cf03ce411c06980d5036603c46f9855b07020a9206cc42d04060e6c0e780b50396036402881bc83972d2402881bd174a3a1c5908a47039600bc3ee442d803e073c89b83fd0ad63d045e7442782062e921e5c56b1e3221fa1e1cdc314d228ba196cd971cfd0c8e2458c68861b077c02f802686170d440e042a58dba3e4433b426d9c0e171c67341bf826207843858ae1117a09b20d1c203073614bc7d5887e82271b5468886dc81a3044c71040c7865a28c205cc56b19e101ae35490952219019630b8cbc803f027400f404985e2397a00fc1cf00920e4c09081e700d601a4037807501a2035c00f81dd004e019407780b902960c94508832081730a2c0df401f80d6052c02484cd0dc6050426b80d701a201d403780690242073c1c981e7061a02e423d9047018e0abc70780510466007c01380dd01de0c9438084271a1222ec084406b813e01ac823888500d60a940e7804902420e4c0f381a310910a960358049024213341c980b91416423c118cf6b208e311c02881930796034c06a8f01151606f65b68a228347411c5058219079501ae0248121039e0e4c0f38337064606d442482130495012604f804901a201bc034806b02aa073c0de808100ca200c0d141bd809201d41528a0a83472fa476d4049813e01220afc24b211e13e208accb5045e366a072c58b18c501260358155039e012408a810f10a6036c02480e520ce15bc32984ab094a01ac36e90f10262050c26b84cd02aa02e40e784250496080c847839b03ce212421f820f034503960358155009204540878853039e036c024814309b2135c266815f02860932024c06b0092133405c81cf007e3bc42b580e5034b2cec62340e5807e3bc42b589b5087e47941e182ac809301ac0aa86e50b4201ac0aa86e50172136426b84cd00d60cac8238247211e311c5b6842500a22a8c5148a2d14562614510865f009101ae0728141013e01aa0d1c331148e346402888c303461adc1728dee80d701ac26680e50172135c0d290f109b2057c02e89d2834b01ac266824b211e02e426c80510c51039604f80e482bf1094633823118150396072807501a201bc0349047085903960358fab0bca1b92035c09f00d606f40db81cf01a213340d881a501a602e4623406b80d601d41c4853101c901ae047806a81cb0cfc1c4838113262fea035c143099a16841c08391039e04dc3b9830b1516057c06d806b03ba00fc778823b004e15ac7a5843f078501ae09b838107121a7c19e80b90132039401383f50fbe3d2c03582170d82277409685c48d831b040288a228fbf423c123476d914e20da190c321064a16ac7f4431591760c52216c381085a2812314c1e91a3113b66408b2519b10d8651a8363130d))) (q (q (ReplayFast.packedGroup 6 0x50c04a818b00d204c41458011007a04f404881b101d22c4c1504091802204c40c58069012200f4401828b21223eb40fa828f0e66026c2bc80eb021e02fc0fb8163047a08440089149094a311c28c83ff089a205436d8cad0db9058e89f813081231ccc0bd81830122212c00383b68263050c0c5828b051e00f409880eb175e2e7c2b782d902c60d6c37d8c9b00d1058e11c8131007a03ac5d78b9f0ade0b640c58163106601a211cc131007a03ac1458b9f0ade0b640c5876d00d104c6186828f1fd6062c14581311402134c26c8357229201a4155896509f104c60988733027a079c186828f1fd6062c1458011007a01a459f80bf055608e4165870b05423c0401382191fe60c4a165cfeb0af22d4c087851d0c62397a05fc355017e0b2a155c28f031601a47f5828b007a0aac58e82a3021a3fcc28c42ab851e3fac0c580a705562e7c8f280130ad62104877430d976e062c145803d06122c74034418b828217fc1fe830d0286062c85d902d0516033c25680571f8e3f7a256c2210ad62e7a186c1f50bfe050c0c5828b051e0044053809507fa0fd41ff843d061a12b4424806d042e092a256c28f0516062c0a180a70bfe0ff41ff843d23aa0d5c5b98519217640b4399803d094a04e45db8f1f073912961258b6509f10c368ea835716e642ec8168733007a1ddc18684a5022e210432680e90e422d6c0a0813d0b01129628c8849099a01b40af430da3aa42ec77786228317050c14780eb05160044399803d028204c409e81e7004e029c5ac84ab095213340678057061a17fc7e38425087a062c42d88811a32057c17b83308317233468c833105ee13e2034c14300d20a3c01e85230316029c5ac84ab09521334252418b807a01b404a88e481cf269490c890480d3029c399806900fa01fc570406980d2148c0fa828b051e00f407383f5095a12ac8f28aa70e0e050c008818b09b2217a256c14107ea0ff401e8eef14760a3c0088733033a21040a1813d09e6010c1ce843b082247b427c8d1905be45746f740e78ad2148c14780e7108205040a184cd095612968f2870702bd039e034852303ea004401e802701ce03a420180110e66050c09e814111360f9c41d84a50a4501a629181f50516004401e840107f601a4256801d07fe050c0a0818b094b092c8ab8c468317065c60d40698802062c51d828b051e004401e84a510820d541ff886b02863b5c43a80691e9e17dc70548759bee375c1728e3690d728ec291886b1faa0cf426d81791dae47b40a0843307a610d449d8f4f058e3232435c19d14763e5c3188df50286050476b886b1e9e0b7c2fb8e2a90d70f4c652485f94763e5c3f2862d1c01215e1a18a6c90a72cb41ca8847803e148a399c01f165a0e54291814302820e6c101824a8cdf2cb42914603803e2cca274c39b04060912216cbc91c0237ec35b8dfe84e7458c139436989d2296c531434f8b0e0c3e10a866e8217122c018810a853b0dbc55286ad22960da454940d988360a7420e4085803e00440e48085106a2112042c0a7003e036404280c31299063e0518aac81b3021418790d0810b029c1878603010a0364053830f09b2134c26d801f129e3f4c0c781b308ea485443586a3085a2ffa0c7c6f5039202140ad80d90322029c187818f0d4622d20c7c4db003e253c2698391135e052c6848e0f0326485417182fd1bd631641a7872e81b3063c06c442d89b210b2351c01f0ab70cf4407442da292007c45a91350859036604280a30ab615e40db84d909a61a8c23a80bf078a1004053830f09b6007c3298cff129e3f4c90a80d91a120bd459146538296311a2adc0850126029c00f82a5116a0cf48de40858222056c1c88ae1021a15e400f80110de6062409881c9014e226c399805711ce211c329857d01090c3e0ad8391003e0044429855b10a610f400f81c902b6338c187837912990c3e42983f509a60c3a429c4db003e11340538b468ab70434088855a909f22e47c4481997964532165d07d059508e66fe8239194518de513862b145d182630486368deb165c37a47e59f2e295c51d47df846e2d9a2c2c2fd0b0907be2c9802b05f608dc0f747dd803e47ca3d5c0530ed300d403b46f180a601da370c13d0dc11b96333868c8dc3007c68d46d987fa17fa368c5b70b6a36fa09dc189027604bc4ec46c192f20dc44eb46a98662089445486b508da07dc11287408cef1c74407466d867e0e6478789208cd31a74397465f99a6375467546299526407454e4621821a3de2009c6f10025181631d86108bcb02e42cc88fa8b4b1b7436d80b90b3220522c5c6191551160682386d1113604dc06740d581aa026a2b9c7e50755156e3798ae08aab280436a44c1800a192a243c68921bd11de37b86ff0db111ce0e6844c888f15bc2b590ec88833cd488690cc850b064c142443f84060e6c0ef8c5c885b30f490a419b904a1f5c3d4819a87a31e5c1d5430b8c9a1b2418543cb95be2bac3708ac0870f11043344077803e01da1b3c189007a0204146801f01510d8623e8206864318ac79290a6837f070418c889c810b04c4088810d039207841908015010a05640df432184e209bc2bc8896861f259436f4309801e005c03b42a5809e0312043c30d098a021a104d0b30bda0822118c46d15d1076e29b86dc83af0d648b241d38b6a03920e7cd091d6a) (ReplayFast.packedGroup 6 0x784101825b0b7246742df85711f3e21ec1aa8e56840709bc32682dd05161ba446e8fd5010200d400f916516b6051c1018f9f00de42cc22b844d02162d4a101c04b0d0e07844018609048a009c1018299053603c430387650d550b76326826f0516007c16e825b0e120b3418486e923391c2601a808103c2009c02988e71f450b7630b80350c9a02040f08709004e0b7402988e68e13193400f830911ba450c60991648e0b05b408246f79cae0ffc55f45e1814e09ba2b8c5e11fea15c459e850d167109be00f80810c9a1ba446e88a505ce300c1378085213a2cd486a88b5049a08840c982a68d6b122c37b46a3820618c468b45b185c20be466e4161803a421c327816107dd169e25390528af70bec68b455b86c633b2231c1b724390dd600f83750ab61a3222bc88b122a10dc50743758d460dd21f6ce4113550dd6320837500de46c45a0437586ea007c21f83770422203a1bbc01f12990dd6025863b09b61904321871b05ce007c00886fb0b4e210c1ba861d11de14dc59a42e786ee0cec333845705cd0dde0c9804b0e5e475417343758b4e0044369864110c215ec4218f3f089a118a1a1c389010a0e0a069c90101a50b9e00f880f1826253212cc3e50dbd034e069898683fb0cc40fe84f8845f012c0e488e8845b16c4437410b987a450c18a400f801e0b3460d40e181c20b8c0854227a33e31e209ac03b0fb904c626c83b0822b012c00f814710f1039600f88cc80df01bc0a58225044e3dcc0378225026a051c1138115045a389c70480390f4e014400f830900ee013c70780e51b4a2c7414a87eb0ec20fd47094115844e0894037801f00d200e40088d7f199e0f6c18480771006013c0a380e51e462c741478d8705ea2332072c3ed12620a2c422911280df01bc769822501ca08bc7b98d8c81cb3b4c1128f73194d01be769822501ca04541ba806f0fb231e208aced3044a3e2a037c0e500a23b4c112803f022a449c35a87410d7201bc64440e580a23b4c112822f007e3e2c6c38d9b03f6449c3a086b51af61ae42db813101ca333a0f8c1e1004e0984778400186860b9c2c786bd0b6e0ddc3c787911dee1d5c12c800103e1111e11d844703fd036600f8a3a8117438c04580d8899f42cc4b284cf08991bfe067852284fb09f48c246f78912345a337cdb512490b7e17982df05ea32e2304c06d0299157e12d882e893340ac24c44e9803e2c9a24cc49909ae10dc578449989ae11de00f893e87ab007c0ce439b809631ca1cac06d00e622e21c9c20f163906e63ab880b0c1106ae897856f0931012e0d5804b0736080c30088528357007c1ca866f09d2012e02587e510ae2cb423b9149072a012c0dc86f703560e4c38283d5137208145fa4477803e0e544a68a3b00961bfc38486f703561c14195833d0e8e157c8f687d1014e129c8ad86d50f8e2a9c3ae84768e8f007c1ca8f970096452402584250726007c1ca81790cba253437f86f709ae029c8f685690e8e41e455348579ee6012a3f2c7d10942012a3e8d14900950e461b189388097012c1c88bd28e67007c22643918e661f42025c73300960e6c1c8839518122e6c14a8b8117ca0ba442b475180da01cc0134205803e1f92025c05107360e441ca8b8117ca1ccc3a8804b17a60a3c14a8205143111de1c884770a32301a427c615093120f625e9178883b1bcc20e4681893a1a0241dc01f00d11f668788131803e04c23c1ce571d861ae47604777960a3eba3b8ca8713f60ac44a543a5934625e448289a7074a265a3b6c51d19f62c9a39ccb8b1a111416483890d0a0a259a385c4f906620c0c5d246e1956e253a360c03b0de119a65e3856b22a5188600f8bb68c3b205436d461b802e003c03b460f8a3a33545ee43518e020d422fac155109d04ee399813a8bd31ccc41e449f8e3e127a2c5c11d0c41160602b8aba88df1bfc237457ba08e0044101839b0e3a2f422b4c01f0c1d15161af861c8a2f10d42a2431b87260c6a279caf5049912ee1c8861a86a31c141a84349a2d60d22256c0091635127e34e851689030cf4438440ba3aa411c008871d0daa18fc30843bd808a127c7f341bd837a3ad21cbccc7072e33342408d6c872f11fc2468cc486ab1b044fd432780a228e2189cd650b2a39ca186c3051d0102f626b83b0804717a42fa841f11f217a42fa841f004617fc29140238bfe17a420d83bd0bea107c05e84db23ea28ec7cb85a90b5a0ecc5c284d702f21f940ce90330c621f643e7878310361dc4637840b154e008c56c40bd8bd2106c1de85f5083e02f42d685a9170a0ecc8fa91ed1f2e05e43f284ba817b17a477e80bd036e06c420d83bd078216b42fa8c87083e15ec2bb85750ad60cf41228327049607cc51d802709b205040ce831306aa0e5c6d8872f0d0e0c3434f858a872f28ec68b810305c6039c6fa808505ad0d562bd85750ad6189431a8865154d0c4e2f4841b076617d420f83bd23ea15d42b585ad1dfa06dc2bd832702f240cc3ec8783033a28ec0d88c870aee42c41628be308e20c344328b291c510c363348db0859726bc268894e84ab3d7412a42ab87e61b7a13cc2e11be908e6392839683170914415919c8307146412d8a3a82f709e44de41638a1a258a05fc7210e7101a60a18141017e060c0bd80691ed60044399824b00b632c442540bf80d2024639986e080d3)) (q (ReplayFast.packedGroup 6 0x5c43e28fb3180217047668185066a249c7e94185802201046908027178e234a09dc1c90a6e007c008815b20e60df4132813b03223b3442541718a6e035c7d986b082771a7c5be41118e361552076c66f086a10dc530409d81da027400f81cd01ea076c1bf8111129a4854061805106da11340e7411183b6043600f8011106a061a076c0ed01eb1c748c785fc81db076c1be85371802035c11d8b7f054618ca04ec1db030a14dc6008eed003e0434088809d0af241bc4a640c789c6288c17380c71385035e053801f0113203c33b895680f738946a182ef1b9d00b6377871d1eb1001e3908641208e00443024003800630c43478007011203d406b8063027601ec2a183ff01da316c5fb8c51046e1f7c23e8b9d095600b461d840d11e209244fe402d81ae11f401683df18c903b609d8bb4800f04ec5da80d700c603d4003874303b1001e07a8bf700f6001c24b883c800f022407680f706c208043ab878517ce1d0c003817117810d8617c82e1170d03d61b08088800f0ffc03d8615092e12f441e800708e2005c07a8ff70c920f221b0c68f00f6150c2a083ff0286316c5ce848b06c2314424b84bd107a2c5407a84110bc10d8609d8bb507761cb43cd836081af0e7c09d800318621a3c5bd8bb507fe015406b80350b2a47cc62d8141002201fc1128b9d0296009c2458bf701ba25ba1cfc07b073e44d4611439f80f61bd45b8413b827602220c6c6a516c904ee347883b07ea2e7461d803107fe319462d848b07bd022609d8c22800731940018c230d1e0e7c06b818d0b1a30ec1ee87b50f5a1d6c395853d01122f04029814b176e1da45fb83d117690e7e2898003184506361fa868e80ff01f403f86aa8007000c03d8597226e0ff424e8644800704ec611800308fa12141e7839f028206321cfc69707fe2dd20c6c18d07fe2e62001c0030f2e1f047c2853c800714fc2a0848908b20e7c001856307551226244853da0d2144e1e78b7a89130f3c5bd868f0f861cac04487c90eb6035c5e08bb70296014c5da8bf70ed216541e8c22517ad0eee2428f8483df134c326407b80f604ee1fe868e80f71a3c63683bb003e20bc03d813b1852307c2468b8d00d22eb41e8875303de050c5f743d19df20fd41ee8c16827701ec417801f07761a3c636848909061fdc62f8c4d00d22ec409d87531df20f3c1ee8852827707bc0a18bf280f70eec3f1882f005a007c1e8806910be31b42c8868f07ea0eac3cf875b03de01ec62f83df186d01ee636859107561e6c3f387971df214fc29e85730a2230fc5fe86bb00f630445ed828d02750f461dd87e3105e00b400f868f18da14fc29e885b07a20f3c77c87c110d62f641fa88571e2e30fc62f8c570f3e1e6c03d87430eb61f9c5ed8bc50a2605ac4988bbb0456232a1e8c7e3105e00b4636859107a121ae6368c2d0ae630d242fcc6d176215cc5dd485b98da2e642b98ba28fc70eec3478c6d18521f8c60f482f87761a3c636882f1852307c42d87e38fc60fd460b485b905e2dc41dd8c1f18da1234830482f877631b442d8489105e1fda42dc01f07761a3c42f8c5f10d62e640348bb10066216a435c3bb18be1a3c018885b87be216a42fcc6d10be00c42b98c6490bf007c6368c6510be00cc2b9485f973a01a45da485b87ea30da2b9c5910ae5215e636859107561e6c3f3868f07be3ef46268853986e001c61645738ae63ef21efc3df07b90eee1ff868e8113150c2a083ba800f12f420683c514ca02242ae8006905f05045ba4237976a08dc5bd47f78912123c5cc47eb93ea0ac454047e580a24602117c01f002201cc036822e872324141c8892e8a3b007c28e47d9804e11ac46d47d18c5a38a20f6c58f201207b23e3d0710b5e18721f6c1931e02253218ec21107d9065618e81951a2e0bb46fa419585de06521a3c151068d070e4c381c312351e4654b8aa1151e468c54d478f862e2cda3b9c52b0e3e0ff480a476b9c3235941148d948ecb35cc1148d9a828b33240188d548097012c0a2475d809633d23a3c04b1141179602585e48617012c18547418096310a0dfc04b037d02d602580b48413012c10440878096021a04ec04b0139010e02580428e5f012c64a439d80960e72384c04b12b51bde0258d128c33012c30c460b8096182a0b4c04b02d103be02580ee830f012c0c345bb809616ea1a9c04b06a51aae02588ec8d0b012c5d34277809609da309c04b0d09016e025805a800f012c003460780961cba2f4c04b1135178602587728b7f012c44a41e78096079a2dcc04b0c2514e6025888e85bb012c43c42d180960b42078c04b01e10a6602587f68437012c3b541c18096070204dc04b0135080e0258c0e81ab012c06a41e18c9a03a6101826f051603a409cc141049903a62f08203007a2d64040826f0516080c01e81390436178414681e105ba03a437488dd06aa1be437786fb22ca0a6479b84db0b7d0b7610185e11081075e26d853881d300f404081e1004e03a446e81d6843701bc6338053043623947ea41398bc2080c137828d0516096c5ad84531faa0b740378c6713c6014c09c85e885bb03ec00f917b05320fec1ff841f09b62cac3c08981141e32ac509429989b60e1c72b42038c9a080c137828d0bc2136c37a828b049a319c1c383550ded080e32684db04de0a2c14682dd11ba1ba43268fd50bc2) (q (ReplayFast.packedGroup 6 0x1c342ab427985f609e2155c9070a0a143c48442a586d214d45284299a1c6195a110c38d07162af20b4c16904410a5e26c84d31f190a06360806e84d3007c0084265803e00442b58575061d031e378806e8113007c04480c70326446440740c784ca203c028829700a2290c52282691236071c063832084d30c9c0288a430502014448d81cd147e071c132842504d10a060288265101e0a0414bc445147d0a06132842500a2070c521832704d3031c912898a84cb17fc407424988663962117ceaf0d723ac20e0c6c70d9a070210fc7eb1289078600f845683330aac226411585120a8205fc3530221006e5a383ff07fa08bc00d8a5f0286052c39085fd208e004443691d50bba12b413a85f1148e0cc45d2914109f20a3c1468e8716420c14124401b822a0cf408a9047002221b439085fd0bba06641ff91d5095a029c1fe81e10036092c12680bf051e292410985190949006e1179047088a029404a801110da0ffc8ea87210bfa17742568199022a134c1128b5b014e0fd421e82a500da05040a386ab05a202fc3fc885d072a15c428c838519da376c6fd8e3b1b0a3944171801a822b411c008886d0e4217f42ee819907fe47542568b5b014a029c222843d07fa087c822806f070e0d54344806f084a033c08a84d3029e27446178978843f411c008886d0e4217f42ee819907fe47542568095014a029c22283fd045e204419d863d0b46185c5ac8db118ce0e1c4eb8e871c420be45d240bf96b602fc4368a02817f029404a90470022009c21e8b5b00ae1c8405f800710da42ec2fe821f044617742738c1b033236c407986ab0499015e02b8b1e849316dc4ea4237802e16fa117c721087a287c2fe40b58df2199405a42098b7a320a100c58f11961adc2e541e78d6a04620f1c02b14e1038e01780e282c7170c0b189670a0225b2071c8cb0eb21cfc3a987c1060a116c07185071e25076e263841108c5076617c857a837f21a42f4419185c213ac44f418f8b223e3a040c08121a9062e56e89f8830f0d7c0c381711e9e0af41c84187901e148c12d8290830b28ec12d921482e3275c4bc836313cd058678d864a82af1c7c14b4133803e002609980090d9e0dec4ab413380b600241bd8d1f0c2e0b6436786c902660c7c599413386f60d2c66040098622185c36986cf0d92016c356845305b6005c68f828d02660ff40ab8009088a10ec34284d705b60c24787816118ce1bf4769416193de354c2918b21148e0a4c260400982ae016c30b82db02660fd41fe8d1f051a185c16d801705ae3c3c36786c902e2058418c81bf21f20e64291861703c60a6441885df0012191c26e41718d9e07dc36f8fe30899058630b82db0612005c37f81599056087a0abc61705ae055c4af833710e204b483741578266185c16d82d7002e00741888157063e083407a8159087603141cd415983c61134430812c82af0cdc122413380b6185c16d8d1f051a0b5c18886cf03c604cc2cb83f9032e03d400c883102ae0cdc12689b90259055e2cb80190a4504ce188805b0c2e0b6c68f828d0da6100c3678cd7003a17ec30b82db003a1b4c66b82d70d9e1b240f1815902ae05c40b0813310c2219a099c61705ae1b3c364812d026603d20b0c01d07de32842b6816082e342441048c7d037d056600b830902b23eb429141598d0a311a0abc61705b600743698cd705ae1b3c36481e30c8e055c42c83e70bd5055e1f78c7d0b7604ce0df831f0489041615781051a11035e82380111061006614980191085016e02d80d6825f3ea47d38a1d045d043609781588007000c3574079800601e2085c0030ff503d636786c9038102760f3831a80b7042c0e480f502fe027405389b5021a1b3c2dc86c9038204cc0f3837d066e450c0c4801f20de055c0b88247097e016c0c741718392079c19b9143067a0624008823f00e601b40138aad08c2421c60188d882af027436785b90d9207041be8337067a029c00f830b0ce6191c2ba831d129904ce19e83370266048c33985ab048d043607a817f0312027436486cf06fa029c4da81c9003e00440e6810d02ae061c45981711bce062a0b8c7791005055e36486cf038216e400881b700fa22d430480730dee009c0ab8245105608343398349097e234a0abc6c90d9e09140c5831f0ce2234c24b84dc821b03d40bf8189013a029c29b89b50392007c08681b7116a182489a81570bd2104c20c4157853e0912086c10d01eb03d404e80a719f104ee0a1813881eb14dc8388fa1013a029c4da81c9039a064450e8fa702ba056c0ab822f1f520cf407a8b4b210e300c780833d15962fb207ac5370392064404e9071014e26d400f801102760a64051886901ea253209dc1c90a6e28747d3822f0322027405389b5003e00444ee80a3166221a2085c0a7032503d6107806d048d0276776809c81ab239460d409d803e027407a894c813b027407a80d4813b072429b809d01ae0dfc3bd8449045a055c47f40d5827605c429b809d01ae007c00881cd180203547d682a31e02083c0db80bb02b20a0411e844d129e0adc0858a2281ab007c06b809d0a6e04ec6008fb30dba05c40e481cd1f0e14940c48c030ada15f41348f6902fe17043e28ecd030a076406a84cd08f2091476f80f081ab072406a80c30c4d076600f809d0a6e04ec36e81890392300c2b6826902fe) (ReplayFast.packedGroup 6 0x3a62ff8225188e052c707814101d21ab48838255055e0c4c14683410b6204cc0ec4341803e28ec49982931d6613046e0431396920abc2ff822504ea007c591829105e621cc0c2892f15422a7c47a875505322d1438c8eb3100a2a5c80085f30f7909560748c470296029c03680730bfe383c0a0801f0c4207d4498828f0bea2c8c7a7831305ea46aa074c0a7188e01cc2ff80e90c4207d41478b2304aa157c28c40e9855e17fc623814b1c1e050413a801f0682438c0748c5903b222246848bb91ce50d0600f8011188e01cc0368095004e029c2ff814b04aa0a3c157824504aa311c0a58e0f0282051c00f8a3b070a0be42d881d923560b343a086872049095600f8707164503a60538c4700e603a431081f5051e157c3a540e9a1c60254623806d00e617fc0a0814b003e43940748f650c9a100c24b8b4f0022009c1f789a90882234a074c2af21c60a4c0538c470296383c0a08275003e136c26c80e9129e0a446848eb31b820e1428985b706820952189c011147624bc8718209024e1e42082c2af0626342417c81048747438c1d1404b8096435229fd13504990826848825d041112ae2c78ec6872f07641cb411781d612a41528116888f111c005856486db300483742e599be0db48794195832a12ac17d82e48a7b0da456d45378a8e35d229ac2a5112113fe1528d2289d7073405383d0837f00440df4461810a016c1c143ad803617fa1a5c8450e5d01260248ddd060637d2024c2e900910a96053827b81a60222138d0c1106d09ae32683ad054a396a069c143028220ec126402981a602240c9803f208e0044049827b0052009c27f826a80531b642ff83ff003613ac73c827b2176034c0498b9100b60224028803f208e0fd403485f11de226d43a7856d04e23a8476183ad08f612c423080f70d622dac0f48a23005231fc8cb85b506962e5227fc027041e21ba275c0d3172217fc1ff83f523aa404402d84ea805300a4067427b81a617fc1ff83f523aa40445c8805b09d6014406985ff003609ec8ea805b136a22bc1ff904707ea1b640348ec3075a12c426688be84f7034c2ff83ff07ea4754808805b070609ea275c05109d60f4213dcb9100b601441e8827b09d713ac27f8a4484f7016c14e8e5681a701442ff803f208e173c0548a8907fe111413d91d507a242b41c4898906b6034c72b427ba3aa17fc38e906f23d20c4413d40e388fe038a292c00b188909f62c7827c8727047c304434f80160e4a0dac1b5069d0da61b4865e835712540d5451380a2235a015c02b0fc9078e01981e2801f00740074265866e0992191c0bd06462bca0efc1dd0b49059e0ee85e4810f077c043406b82ce01aa284c1550a111416565824c869f0cdc1a744f18eca389a165c01f059513ae0288a3c89cf2304495440783be101a172c2e505fa32e2114cce9199208a466744e399d2351425fc3051c5112ae68b8df505c60652252c4d709b6193223ed0b30a450fae1f58d0f19e611f468643eb87d6122c6ac44a1814e022224ec01f167d12260348cec87c72bbc1f144878706016c1c044858b2e121a23cc2f905e633b2233c2fd05f6332a21fc43f0d19118e21a8b0888b729d4537832f150911663918a5c889342ec4bd442d803e2d4a20ec6f90bce1c241924419803e33021b6c27919bd0ab67b88011083903060608417021b008c1e4407b86da01ea083c01f1a6500a60448965076e10346258193054e091c0d881a908321d8c01485ff055a043467140298112103412387630832064c1518965076e01442f88c4b071226cc511816b021a311c5d284dd08f614cc0518f6907ea26d467d8a470b120cc406e82f1020e00c40148c8e820f041c39d873d100a1e6c3ca84f08833257c206441380b60efa206c01f0112103419e8d32881b007c90a8413081a0efa209c01f07a2014448d81c7148210e404483370e9228c2206c01f01120cdc02883c307a20cac02d81c301da155c3f8881f0e9a28c21e8c051147d02d638d908f016a10fc74743c38e2a29021dfc05114890ee63ff80270de60efc1dc8422875b0f0c529431b884a28ca05ec14b07a212a489a83fd0bfe2cac05e88f3154102f689a83d10952007c1d683fd0bfe0c6c0538b2b07f2128436e84950076400c310828b082642442338441017a1032209cced0dba2a9c51d842d15b60bf40808e5b1b1639547248daf09c20a54546431b87fa17fc1e883ad003e12a489a81ad06351036595817b1cad0f7e479893287bb007c07643d1803e052c72e8401028233b48a4912d11e60f44500803b1de615b42b589231cbe395c35b848d155d0f468968e5f229244b401d8ef30b12050467688f307f210040e58aa307fa392c1e880510c6d0f4613a80a71cbe39741ee83d110121d6c0ea8d4c87bb17c421b89331112395c60a82aa87a33c843f08e42837306e446543bb99da196417c82e31a5d04063be8100873f165c340439b8b322e7a1ccc12122610e3603786e1195d0e2e2b4853b13450df63268dc31a2d0db619582790b050da617b82f51a2d0d860b88b22869700c46744349806e045a19ac4db129d09b613685c7162d096612c844c80330064780432780662bfa190c031005e208a18ec01f014e485218dc8f324290c6641088ca861f1a2c3934301828627aa177c96522c90b6e17f83011a2d069618b81a4856f))))) (q (q (q (ReplayFast.packedGroup 6 0x2cac71a8abf0b1a007c11e8d8706b236ac8c2829500d2201c3b08ced0f3a391401883ab07f6122c72b435980a217fc595828b14810b7e2898d4c82c339742c683ff1cae007c1d482df1cbe1bb40d68f1b02c10b7e02883ff1cae007c1038ced091607c46a68f2b023211e4276822500de24646fe86170112168c12d86fc840f007c0348d4d1cba16341ff83a9040e050427c420787520b7c3ac879d040e213c26a42df80a200ac0128ca3044a1e9a0f8c931037f029c4da41b7803e01a467685911e2e1e6440281ad80a20ffc1fa8e571c8a45dc72e4161840e3c5c2448d4c818b05843ca405980b22f5446240598bfe10f479381b7223e16a42bb89af1cd22d84039806d005a411c008906f23aa09140d680c51bfa146445c876703e20d640758058836f10f45d48b6100e601b4028902b00c607a42a9906f23aa1d140df814100b347547348b61223e16a44d7812300e601641168f07036e06c44b48fba80b301cc036904700b23ccc35541bfa08e01c400883ff03ee0fd422d87f9015a145a062c011070a0a2445c81b70b3e0314355402d805a12840369047002201cc434805103920a945ea80a70bfe338c23081e9024222c40df402d8bfe0a9467484a100da411c008807310d2014411281c902d60ff421e8ce3014e024c1dd8029004e257c16f8b4901ba42ec1228e691a8a00bc8db802d0eb211ec548402d894201b4823801100e621a4355902b07060fc44ab80850b0200b45588bec87e30224014824487d3312477843bb8392411c00888350bd10ec65de917904d90e365aa8483091e34121a0c7a701d10cd601a91f301d1059e8438166822f08ec2234045808a045a04bc695012d0b9638f843b20290b7e2ff91d507ea478a14bcc4103d634220dcc425049a0e3422b40f387760b7c67482ff05d234b2068c13d00f701ec0a1801f00f60cf426d80f3089a03447ea83f1136e11f2079c07b067a3dcc0688fd5003e148c5a6833516a61a2462a407b87fa0104068840109b60ea400f867501e61364779914920a615ac2b7807b10ee134c0dc83351d5906e600f8a3707ca11c4499849b03d606e2079c4d901a2100426d8ef320a615ac2b7811110ee280426980f3052e28dc1f284710b1615c214bcef30ade414c8a480d10802136c00f833505ca13f41fc8efa81e7134c779856f0ad6414c8a4840109b60ea400f829701e60cd40f582e503662a62079c01f00221bcc1f4893508d2047c8a885650ae103460688045054a13645ac40d18802136c1fe84d922921214068833b02961a2c09b844101e605942b88085069615fc5f082d682cb1b5459b86dc81e70cf420084db003e2d4c60e8ac908ad034624284d309b211d48a483fd0802136c00f867501a200ec1d881110ad621dc500915108de03cc16e84f5044a15c42c48341123d03ce43b91490802136c1d4801f002219d40d880f308420cd424d8589070e15c40b2875088df1364068848509a611d41fe84d90802134c1d8856b22a221dc00f8341014e0cd40d98fd281a3007c008814d106a100426984d908ea22d47d5852f095645241fe84db003e11bc2c98ead01a2115a2c9c4d9229209322c4cc3d037111be077848509b2100426d846f0ae112ae27a910d0c3e1d720dccd071d62358c75385930371121626c84850c2e44b41cc814c88df1b742378b1a882f164c25543c399b634221dec3ff200d08260f981f5041a08220dbd02704b606c40db81f7206d0c0600f853d14750a763bb8cec80eb0dec03a415b86e6056c14e42c989be446c306850113050a6635b8ac885070f0c521422f9c961ae475a41eb83d639cc2578e4b0506100411742839ce6126c0f58eb307f212a42578e4b22920c0414185891aca0a1c44f8755100a17442da8e9e845f233c11741eb9ce6126c1de8051008a12a42ff82830b1245240a184af031210041fc8b5905ca050412689f723323ab40f587530f823ad46f58ea91d3e11fc164408b96de105c04583790531126e739849b195e08941408e728b4b007c58c45a3862e448a2cdc03d11c916163d3846d0dfd0016002827c8b07007c90a457d98a6430c7af41cb89b24522023c5ff003e166c3b18f2f014e02f43109135008e072c2afc5190abe1c1a2bdc463128d15e653b891d15b115562aa8d0888bb1a7422e457389b6027a191d1ed1f2e1cd48fa426d84da33a2084cced064604244148d3c86430c8465f456d92f20ac4482409f813e11322b2c2a51f31158e07a83848aab359475a8ea901c63ab22a3c21121650ef615283bc8a87036c34f83728a83007c1c6437d8d5a0df2260c01f1265108e0a387470ea10f3664883cf1bc90d862cc89de86830fe41fe841a862710841fa8422855f0cac414801f127e0abc05680af14f60c4c56f42af803e24fc24c8063055e2b7c8b8831392c2134437142af857a27bc8b88c9715d63f5c3d18ff08433198431141bb8016005410c886281d3311c07487ab0bfe01bc0dd40e981d204120ddc105003e311c01a80a701d20c243d58523163a096c1468360820b311c0a08105055e3422082c1050bfe007c623807f006a02a402881cd01d9041604482250ca6383c623801f028201fc01a80a902d60044036802701ba0414623801f002201fc01a808900da009c06e8e0f0bfe01445208b450b0a06ec62c42af879a33ca12ac7ab0ed5) (ReplayFast.packedGroup 6 0x41600f894881db007c4b640a9803e252a04fc01f128501c60fb80e880b32e9417680e0809f0b24506860d141100e636e9071073e131a008c05900221acc027806d028200e400f83ff00e2016c08a8931051e14c42fa805b01d207dc51d808b81ce06742bc81030ab501c600f807f00b200441ff86b30296050401c862100e202a40e68533020a01443198a4119823f4c0768965168a09bc25e838c80e300441ff86b301d20a2c02781f700220ffc03680a707f601c4269808a80e3013c036807109a2022e08689ae80e318840a585d900b2007c8f68a3b154e039c7cb82050f6501661058010808f21c41d0401180a2013c036814b028200e4310801f00fe0164023801100e2290404f91aa80e307d4147828b025e33b42af85f51f423d3c1c882a3243205648fd404787fa011a008c059003e01fc027806d0296050401c8621002201c4084894d0152064c660809f054e25940978e6308061f6404541098c42052c2ec8059003e0044027807f0ea201b40a38141051e0a2c097815503ee1094084841101ce28ec21d80ef0a76040c180819d0c4a133426c8205064501c602c801f00fe013c01c862101d2027c0fa8070813f253405490b308e501c602c801f009e052c0a080390c420a3c145812f00e237f40938e2080e3007c008862102960a2c074804f02820a3c09783f5029e01640388573013e42cc72b82f51475053e0cb8836824f157c0b68fa10546039a04fc4db09b215cc859819d01ce142c8f64071803e00e41458621204a01c410290b3024e11543c8809f0206135c1574059803e0044027807f0ea201b40a580390c4200b4815802923aa17fc85d8059001207d414783f519860b4c3fc85191032395a08ac01f00fe02a2027c62100de00e40ff856f225207ec0a3801f05ba053c03b804f06120f6c0a581410c42060c16c8115005a40ac8ea8f0714be275c4fa83a513f201741b487b31f9627ec593871d1fb104565a98523022a14f20c1c8df0a4a148a0b0c48b055d05661b1857882ab021c3108055003e00e42ec87a7025e17fc49881f7198205e407381f5147605540ac86dd0bea01942bc8363058e2cac2bd8dd882b333042af802082ab135c88384db1602157c32682051c0104261e284d10899021e3d3801f025e016404388f30dba28ec90a81f703060082043c7a7010e12f406240878f4e03140ac9071024644d412285ad010e431c0ed8402810f1e9c062815920e2091426684d309a2048c02c812f044a0ecc03181550d56021c1ca911101e6063484384230e52037413a810915ae3d3c2b48b6882b31e9c06284cd0f4e07bc0624087828e01cc00f815501de1d440438ab307d903168478244816f122c5ca409d803e2de2025c5ff13ed002e2cb84a70c9d0026105836d018a411c0048309009605840c787ab07b600d4008880304e240ac02d895f016e01748378aef119a0d246748b2702060e92004cd3b0d92411c004804b12be031438e809d019e056457b800b002a42ec60d409da08e004402083fd07c6414a025c04b0db20272025c0b700b60314823830900961eac0c78b510891063e1bd869f16e5027606280b7067e1c74785895f031e15ac3238599035a3e845b98b070d3e411c04e83c7046e08c204ec4dd026e052433684ef013906b638e8f0b208e002419f82311d0e03840a180e505da2e920c7c0b70e3a3c2c4af80c5208e004469d80090bfe11142058611067e42ec30a823117d9058682384a107b64352062c0c520dd03861e68de0818b2b3405bc01b000e414458d40838106100a058c5b320b901a600f803f051e3da42b780691ed6470c68f893101620e9a03ec069051e007c014807d12620734206407d851e00a403480b7083101a61478763003e01a4014831100fa33a40288a411dba0ffc1fa8e211c5203840b08e0b1c2a00c40c787971dee06b40628da6835b0a3c00f8413126105860288e0903a6384a070c01f051e01f4014805114823b741ff8763007e0fd4710806919d21adc7058e150062063c3cb8ef7018a369c1f4921505e2374a062c05104ae0a4c4a6407d851e007c01f80c500b601f2062c0c501c20a3c0c980511ed608f4014803f003e33044a681e907d2432c43740e1851e0d0a062c28f003e00fc03481dd018a0e240498d20818b007c147805b007e01f6054807d126200a41f640c1919204cc18a40338632159c1004021817a0fd405e802107fa38d2010c0c11b560ea472e80bd003e0ffc72b802119da01a46a68033040e397c37686b70189008672b8dab004237f472e803109161e543cc88050f2e3bdc2c68e45017a01440d68b9704ae397c14a82b31b0e04645d58d4c804339740b08ced059638d401880bd07fe395c24587950f3e1d6c16f80bd07fe395c72e82cb1c6a0584676803109161e543cc88050f2e3be41fa8e450b1a007c0db8e5f037e07c46d58021229e394c26f849715622d2c6ee8d1f01c209d45df42cb87fa02f20b0c83b02c205048ee4161817a20ec1fe8e3501820a4404440c182c202f61c180bd003e0304112833481830e0c01a80bd1c6a0d646a68e4b003e0554074833500fe01540a0802719da052c0a38dfd00b211e416591ad1ca612f406080f08707397455f8ca306b23534595862f0b6a0fe472243598bfe007c7258359017a328c595917c86b3397455f834100a2)) (q (ReplayFast.packedGroup 6 0x23cc526803d0a4a2392038c0710bfe01ac0388fc703520ff40d88089014a0ffc1fa81f7047a27241c3804f190a0402038c06b1f5a09c40fb873301d23704035829300a20fe42008e9f1d5a0b24398401990660b3c0fc8018808b01ac04480bb04ba3eb47e3827100d602ec044825d1f8e3eb400e81f70e6603a44d680451ee6073c216406b803a01c419f80a100d6039407e806f08da0c5c03787ab004203840a182e9174903f6423800913f6047c07280710112045c056c0a712f1028636c884680e301c407e82b5056227dc2ff83fd015a01c407e82b100d60ad44fb800913f60f6c05081fc815b01c407e82b1056a27dc00e89f9015a018c8158c93043d028603880fd056201ac15a89f7014200244fd801d07b6033c52384f9043a1af432484a31391028603880fd05620ad44fb800900d601c407e82b1056a27dc4eb85ff003a27e405680a1088a087a050c5ff2176324c03180a1106e245c1fe846d09f103f600e8105036e169407e86ad00d60394199810b1bfa319c01682ca821701bc2368f730d86346207ec1b70b4a00240544071831e211c2ff8071139e00740c5843d14f202bc0338c9280e3047c10f406b81ca02240538847001201ac03882b1131a01ac03882b1003a2a14035833300e20ac4423838d0c5a1c3c3d9821f01fa134453c830100ce10ac1da83d721d501c60c7808900e2042c1bd80a88217211c004838480e30074082815300e21c3c316806b06660e3c423826f0cb643ac412881b0fae1efc3d9821f01fa1c940c185db0342042c2128693202a145404f407180d6054c19984d100e1054e1e6819680d701ac250897880d7211c035811f0482087c26689f1003a27e438b89cf058217fc21e89ec823f40ac423406b908e05ac274810300d603f480b84e9003a27ec1be81d1007a0b7a035c4e9020600744fc8631108e0d7c10f87171f96142c7da815302a21fc44f389f30f961244227806b0bfd045e00e89f9065601c63d9821e803b0eb4423801d03761a2410c83ad0112052c2168117099601c44b2825b05120084198870b05d62ebc0704117803a06ec1d6842d02961a2410c80890a3a045c02d83350c6a1aa419881f704b60a24010836513cd045e1d6851d003a06ec216814b0d1208640a1811712f2040c39c8ba507221d0c4bf411780de25fc35481170e86047a0ddc227003a1a241d6842d067604dc0dd8149069639da113c01d075a089c4bc842d028600740a58219075a1364269851d12ca109a113c01d02960a6410c8f53075a0b542d0851d0286123c11342d58676007214cc6891151086600e83ad0431097e454829921ed08660a4807a803b00742f690b30186134c8478312803b00741d684db09a6259439986f501d106ee0d480c30375007643b83ad003a42cc15381a90377136c269807b12ca03ae39980e8803b0eb42168877011203ac33381bb08b21b9400e825f043223cc1c2825b204e3eb40d483de84330eb407588770cce06ec044801d08b23dcc26c84d31faa0c84847821884bf03ac12f8011080d097e04483ad10ee199c0dd801d08b210b40ca84d30392136403d8965064208660cc80e881d70e741528089140221dc1ce803d01d60b541d6842d1dde0864193825f075e0f841c28111064610042ce43af81120a24527835d8a320082193c4651e021c6c1d783850ad63d5452640eb907e096c1938977069203ac1ae439d90ee28041d68089073a096c8138fad08ca06a439183df916a01ec3998340873b3b8c1d6842d10ee280404482d50a7a06547b9828901d23eb423287230e650b5616a82d7002e29aa163c2c70f190c9e26c884086431e2428e42f1821a0af457d413d854a04f416f411f81c20bc45d240a180c625e41528f99023e047402880a113850956008822504a90ace231815881c738847148ce91c3e038c6a240d581f2009a00ec03d10aa007406a4269820633b20fdcfa10739078e19381e30641007e00f80d882fb0acc584408b82fa371a038cfad03f601c200fc01f0115082613482088373007c0dc43db803e16121e6c01f0ad90f1600f85788777007c2af43b984d21d421d5c01f09690c6e00f831a874f09a41dc43a5803e0f7a1c5c01f07150e8600f91c48333007c0cc4259803e09620b1c01f02c5020600f8080830f007c0c34185803e061202bc01f00ad0e7e13488fc814309a4050421f803e087a0e1c01f03850e7613487c6872b09a427f4391803e133a1c6c01f0ee10e0e00f876c86db09a430e436984d212b21acc01f0c1d0d2613488b881cf007c0734335803e2f72191c26910c90a1600f8284862b09a44704309803e22da183c2690ff10c0600f84e685db007c55342df803e0e7216ec01f0e0d0b6600f88f48557007c15542d384d22772165c01f060d0b1e00f890e8567007c4894241803e090214ac01f126109c600f878084df007c3ea4257803e224a0cfc269033d08f600f82dc846f007c7e94179803e05e2118c01f23e9086e00f91ec840f007c7cb420184d221620fdc01f233507c600f90d483df09a442441dd84d2086a0edc2691029074e1348802837f007c497402784d2009a0dbc01f122106b600f891a833b09a42c34197803e240a0c7c01f1251063600f89528307007c49e4159803e251a0aac01f1209053e00f8970824f007c496410d803e2502084c01f1289) (q (ReplayFast.packedGroup 6 0x44d40a0809d007602bc1128255026a186c3608499055a21ec48f86b700120eaa057d13501c5027654a8ce8811f0c14674404b849a319c025407585c2038201cc039037e01d455082bb057a288c4eb84db15461344047403980ea00e2047c1bf011e02bc03a8aa115363f5c3dd881f0f4a10c420280c102160362047ca9700ea00e402b80750b060364846811508760e1428c80bc80eb40ac2ff80511446109454f81bf014e0ffc1fe8991013a2a84004801b087a2a9454b816f0a1a3b9403a8a930fda018c03387b713ae023c56689c90bfa0ecc82d903b14dd02762f88038811f015c04785ff0071023e54f803906be2644004801b070a2a8c5e18a9d07ea401a03ac1bf003610f45518a97015e324a01ccaa1153e01d416c8309037e10b42c180d90aae023c3f887ed00c6207c3db8039076607dc602825b152e2a4c5c9831d151e26440b78aa5008e2a8c3a6832b08bd00e601c8057132100e60df8a9f085a160c06c808f076e01d416c83090aae1fb43db8aa1007206148468a970e6630141e78e7300820d248818aa50a1a10047564039954206fc54f842d01b2023c0648a9b09a6048c1db807505b20c242ab87ef1e8a1fb43ed87b7152605bc552809d152e1ccc6298c0507b20f3c739804100722a740cf869080732a7c5fc835f080200e204ec09d153d03260df8a9f085a160c06c808f00ea032455089c1152e2e4c846831d21c62a3c110899104b2046c41c8a9c811f03642c18a9f00ea0b641848557011e1fb454b87db211a035c18e899081af2a841848a9f16d20ecc04ed0e30dbe09641ec8a9d0a0218a2047ca9f00ea0b6418485570fe61cdc8d481be80eb06fc38b871315462a94023c4db000e01d42698af9003a0cf402381110436304c4b28ac50332438c0964075886a027402d838b011e001c06b850b0aa21fbc7a28f6101fe01d400240d7803a027424080d709b22bc206bc12f01ae03aa097c71901060d7c7fe40ff81060d7c003871b09b22b4486e80ff15a903ae26c8aec81af001c612409d80b60e2c04180070e3601444c3837b013a05544cc843509b2134c4ce899f17e203fc4d0409d80b6268a047c01d000e023c19e8110811f023c24080830d960d4c3098665008a03648478199080203a2047c007067a21da041c01d067a023c003c0070106234400e4007862204bc38d86db0d3e0c44320863b0d1220ec01f81ff1de2001c041864300b622d4426801e8107002404e80d70c0e1a7489a812f01d6020a04ec09d01d700440a080d70c0e1a6c34f86410d06077437b8689025e1c6c1ba80eb010e07ea075c01105221eac2a3916481af190431d820101ae44d4075412f880218ec320812f01ae0804075c4db143e03aa097c6c70c0d04b65718b092346042208fc3b312ca05e41e28231085e40ca05fc0f5017d025e1b58096822f11ec1be40658266019205ac6ef0169045629582e4820f005c1a740e5803a127206dc12d00d50346112854081831e440df40b58df61072051c3050631000613f8000812700741ac408d84060e84305407d88021bd436e407396ae1ce41818abe80af029c002c0510112064c039833d016a08e483785ff000a01f402b827b011a14d4014815d02b6091c13583fd099a288c8478b6c811b064c837810680af082c05a400580e6052c0398089016a17fc21e8487032641bc1c485f1066e0894014809307fa028c123839f1cd2023402b8a471d0e2c841498004816b0224039807d00a210340e68987067a160c1bb814309a2135c4b2823702060df45d28773077d01f60a58073811201cc03e804504220b9c0c980e500b61c6c21f86f9016a0d7c06d892304ce12ea05ac07d0326022402280730422039421f86f9041e02d488c858300a2290426d83dd022a045c76e80e901a21d8c060411783321ccc1b483e70dbd045683881991655039603e834301ca041e1b9802081cb01f40448343032644642c1805114820a9404281c9025e0dbc0c08ce3165501f603e8089022a01f4028808900e622c40f4895f06e60e246fe407d80e60144520807d00b6070c072811700fa041c2c1805b00a201cc04484d70e3e08dc3188045041a00840f485431c52047c301411780fa041c2c1805b00a201cc04483810d3e045c26b871f046e180c3188045041a07a4714811f89a20d4208bc07d00a2016c0e18a4100e603961e880510506041c0728fb7049103960448051008a08340f4920680fb160c03e83bf020e18b40448051022e0a940e4812f1eca23cc714801101c9045e3bf802080fb1ff41e883bf00fa0144520835f07ba041c38c854f0fe2207c31681170dce19e203ec073011201442868987054a07241c9807d02fe093412286ab0422030c1ee83c70e6630f429f80e8822f16cc35f407381120ddc0398115805a00a412640738112045c12680730229045e01483768217083433f8ff10656018c104824282030364176862d040d03f607e814f08562cba07ec43708520632072ccbb03d102861f5882880e306542604045848a0044125403d80d60224038824f04b60a3401e82c710a2008201ec071049e0224035825b0bfe10943c6828b051a0ff400e803d19a22d4422980170c3622b45b6403d80e2093c044806b04b617fc212878d06aa0a2c14683fd0bc63c3c022801d007a0cfc86d859b07fe0a7425889ee807b) (ReplayFast.packedGroup 6 0x479431f859900b6076c0ce815707ce0024032c0e70012004448f8abf0e7205b475640498c7e166402483f901d216b40ce83e71cd1012631f800b80160ca2013c00900320a3c00f85311f4200fc8f291270c7e1664041805b05160fd40138049042e085411d82110bea01941e280d901ce08140bc83630f6101268f285990c7e14c47d08027224e020c1518009040e1094312805b009208c404e843b04360e2c022832b0e69027626b807380121cca024c0090ba61324399402783b617140ce4019851600fc1478019012a029c039809d001207d408383bb0a32009c1088048813b01cc053809980120b72039c28f004101261a4804880970024176821b0202039c16e8c8a809340a4353819c80333dcc035839b003e0a2c01f828f107601245cf804f0ad60064258883b00220ffc039401981ee3c3c79a8b1d104e22ac00c40498012012c1cd828f107610b40248d168097013c004804a809f0024216404b81ca18b419a401f814e00240278599051600fc147883b012a0274041804b016e193c30a861701322f344df801e8133002400f810703a6026205bc39b009d0276027803f224e00240278361051e20ec04a828b007e36c43268a490c2a007c08381d3067a02660088fab01a9012e04185990095013e02780a710760024072851d085a18c468b810300af25e400489a5057a0552027c009009e029c145803f051e20ec0fa805704760204151922b07760082040c00901ce0f5410386a301b1015e0048011051e029c145883b1f5622d404083d5003e440c02b4081814e0a2c1478f010df648ac1ad835c809f0024053828b051e20ec00e8083009e075c19e801108022e8445a83ff09a6007c28c82a1211e242a02bc00901b20b7413480e6809f452414786dd051620ec00880a70a8a0cf4269815e80973dec32740358b1e17dc02880351d423c84404875b236e050468740359966163c2fb802b046a03343aa876f0585009641d8025233200d2012c275107603ec0278caf052e3acc0128143109e09340258edd1d5201ac0fb896504b6114c6f58f1903223b8c04c40259d6620ec65781eb004a1d5c4058595075203ec14b8eb5028609340258edd00d60bec0fb896506ce12f41178ea912aa18e2027c83b00ae013c196405790760fe420086f500ae013c004841709523b1c7608ea3196a265401581ab0eb23af43f4847f09c22bc4219851080af1bd420b80a708020fe4254883b0d5a013c7638ec11d4632d435d80cd005602f41558753051a137c77c914f1b8d013e2fb80358286012a016c1d908ce35da014c14316d9006e0e8814c8013002401480350f56186c04e4009809e002401485ff00360cfc02b8445005a00841c28389051a02948ea8080805b0ffc1aa851905962c340168067179632ca040c75f12ea01aa027c3ad0102013c36c80cf12fa3462027c0050102002401485ff07fa033c26b80a7014a0fd421e83ff1cd247544e4806b0bc602dc45a8fab1e0213dc14a8c67009d02de014810f12ea0172040c02900d6178c3d790bb011217fc00480a7014a10f41fe83ff019e39a44e48bed09ba15c41c3846b18ce0a2c4bb4061807604646a2403389d62632016c3f5077900a65ea85ff006600b40308081049639a405b83fd1a320024014883b051e0ffc0538ba50042272417a88d4816f0ff47434081806617c4016801100a20fd41fe83ff1abe35546b785b5028233240a280b6806700b40308d73002217fc125843d1cd20ff4523402d810200b400480c100660f640f28061044a09d42ff8245014a11141fe83ff049a47540298e7f1d820c1c08c847b0ae10206016808100120e22040c02d00120794010808105220dca040c061005a0024060803307b2079404085ff048a029422f844507fe47540298ec1060e2062040c061005a0794040824c805b01840f2802c818317c411280330b6a03040288b82818317c411280610066032401085b50b1e03040288f2101be20243ad802505f60be40658d1718f244d467940cb85c207940658279095e3782065c189001201841c48245012a166c029824c818301442da858f1e42037c0608808819316d42c782871e42037c5c1880905e603063ad8025007500ce01980c11d4500ce01980c187ea17fa019c0510066082c750403383ca00cc6818061027100ce0308e1303ca08942f882f91e5600cc736853f1d49018636c8005044a17c413a85ff07ea01845a480c11cfe39b46aa85b51e42037c4048ca70eb604fc8db8cf2818301842ff83ff04ea08940608d731d82046424581431a2903060308b490bfe0fd41ff82750be203048c28f210ac23a846de86bd051a0082060c06104ea0894404875b004a03045ef823f1d0d03063008061a3aa17fc00d83f507fe029c0528009002208ec41d828b051e008428c835706b61ee40d781b1069215140928060805b00b412640af9cd20ae415440318076326405785f107ea0ffc3d58051028233a46a28e2109160464278803110f6384c2da80b6815f0fd40578c99006a1f7439986df00d502be1ff84d71932134430d803b075214740a083b0813b33ec035403b9c1232640088c991c4e0ff401d407780ee238c48f4071844a0a0201dc3f9226a38a404e8e19092a2f1c2b78669028244d401d8401015e17fc48f82ad01ee01c2057d01509a21bbc065409d8802)))) (q (q (ReplayFast.packedGroup 6 0x9647980388047096c2f7401984b6007a00bcc79194e123c65b40018a56000400b808309ae441c38f81cd0ee63f0c28d86db1f4241c434d855d09a2186400f9165014a002c1778019045a1ac409d80dd004a117c0228ad301e62a6413680230269009609d82251692052c27c8ba513923a1c014870480470fac15740018112005c04184d7220e1c7c0e686dd0db63e84836895103be02e434c836d0b2e03fc21d8c03015e0a8c780820d01760b5c0f880910001005e012801709ae1c7c356814b09b613440a1908f022a1dcc0288035044a0cdc11d81e31d0e27245238ba5004607b419885b7061603f4590403589ae005c012877309a2423c0a1814b039a013c080842700ad009626d871f002e135c0a181cd004a1b5460084b905460202012d10708761c7c00b84d103a2135c0a19107039a18940a5832b084a01bc01280f50616195465d89f9029e1c5433d88250fae1efc4f685d7034227c2012c13302961c044bd8069048d005e26b91070e3e005c26d84d10ee6006c21d80250d9214e4022806f00ba27bc68c81410c360ec2012c1cd0e3e1dcc00b801b220e10ec0b286d51802134426b84b900ee029400582a3027a00fc0ca8a9880373efc41b81331f65005e88381cd0036005c0888773087601dc020821109ae07343bd813d0101005e3b980350036010c38f86c91056005c029820f03a2068a00bc71f003600d4364882b0446001c0218017044a135c0e884d1211e009414f82d100a209b468c806300220182021c71f0d9220ac00384d7039a210411181d109a20504012829f0086093200bc71f0d9220ac0038133006a135c0248017044620a40e884d1023a05340128011053e03c46a985b100710126003803509ae13448bc80a0803700d426b871f039a0124364882b04ee1fd48eb88410035012601a871f0daa1a7c24f8ee30ee6012402e87ab1a310126883871f039a3f6c2ae8168806b048401a40418e3e073418a8d01022500d601a832502661c7c36a80b50e3e1b5434c869b03a2053400887ab036a1dcc2ce403589ae441c38f81cd0e023ecc333831f0ce201043b9908f02ce10ec0808035009e015c08180491a32050444c40498666012c61c814119f9010603887010ce208340208fb30b2e1664024831f03a201d42d880d880eb135c883871f01f6354c21d808c80e301047d985990271012e03a8e8680933ecc0208599041a135c0e6813919d203ec06c810301cd01067d986670cd61dd201fc6d50f42249a01ac0e501d6083415f402f99920bf46ba4027861a33ca012c6cf0615008e35b802f0146159c0f6400987fa0ea4004849b080200fc01184a7095212542aa402380823bcc01f800908020ff41d4859703d6008c8cc8ead23563ad4182848d1531008e1d4800907fa07ac01f83f90802054c0d98c7718aa056a004c03f004600241fc840107fa010401280a70b4e01f418d841f004e05040a5812e804f01ac02480c909e6012a012c0510245008e37a877307f2009c004840107fa02f2004c04107fa10041fc803f000a0a3437a80350012034418d815d004a041c123802307460ce45254023848e069462782d880130ea4031814106360024076841f0046052c0a3803b00f6036c1d18a370cd213340a9839705b100d637a8005014e0a341fe803f00a20fe43b9808b028201c4076811f016600d401386b71a2e1b442e6880110123bdc77c875b236e35847458d2b0526453c28380e6804f009c249810a823f1bd40458ec7028210047608d15091a1262076c0510a5246642fb91ab08523a8c6e3844b03a9022e07687730dea0ff4200810b011600fc28280c881db0ff401f808b048e10041fc86f50ee6107c73480c9004d00d61fc8401006a35ba045c3fd08020fe401f8005051a1bd43b9802500d6047c149808b04be053a045c0510a5246642fb808b235502f63c180bd0d761af476340c9932a06f435b81c480ef1c7c089404980ee10d421b804880ef032421980ec80ab001c02a841f09ba036c02a841b0986070202ac531000e421c05c852100ee05ac0e0805509860f2202ac6cd0d8e14842988007210e01dc0b6852b00aa017c09584dc82db0fbc00a868482d710544d88c7080ef0fdc1f980e88013002403b415f80120bc203dc00900f5057600481b882b70024550415980120f120abc0090ae5054e0048af0829f00244fb4145801218ca09fc009056504d60049024825f00241d2412d80120ada093c009061d034600480d0824b002412c412380120f72049c0090125039e00480e6823f002419a411b801205ea087c00902f9042e00482ec820f00240f0410180121472072c00901c903fe004837681fb002481040fb80120f5206cc00901b103de004821a81d7002410340e380123aea06fc0091505035e0048ae481ab00240ac40cf80122692066c009161d032e0048b02819300240a740c18012049a05bc009131d02760048afa80cb0024588404980122d7201fc00b0ec5009e00480fc803f002c14840198012061c01040019d0e13e45d289c91642291c070816d0001002e14780190106007c8f2863f004e002c00c828f003e14c47d0828b010602548f2802700920a8c01f883b07f20274008853123ca449c12590711f4216bc2ba82a300b601942e983c10bea00241958337023e0362032c00907de146c032409d8a62) (ReplayFast.packedGroup 6 0x56006800300b1004e00680031b05003600480170026005400681e5000629548a18019000900360098039006e003200ac06b006e07940018039002a004c12388f716d9005600181e5049a01aa009c0370026005412980310266049c3448cd11832185c0a48137099a005c221800303ca091c65d878f105a1d0200ac0130c2e04cc00181e5049a319c01f83990aca00f2009c0510036004c01c8015034a005400181e5004a046402483050a6d009623d8aab12fd006e0138038802b000c0d340138072076425f8ce8800700dc0a58039000611e467482ff1bf9003616d8020800700dc0a580030072018c1d4803b226a0762001c14b006e000c0068038800700dc0288003002604cc00d864d08f6046400a401b802604cc002828d002a007402280510006079408c8095014e11ec1dc83850dd20b348ce8b651f5a055c07440158072018c01d82f919e5004e02880390006018c0f2870303b200b4674803b000a079c18291b71c4a1d54402828d07fe36a461e85f704f900360f285b11131000e11287ab00dd0006000800d14f5000623d80130006000454380df0a9a00545428d27003629f46378825103a1ea43e688170066143c6358097092229fc0ac844f184d006e2688002802b136c0014013801a29ec001854d0066040c01c400d89ae000e540800d150a000c1af804b009e0dfc4c6803906f605648bf8a7b031e037c38c81510a6210e40e3805100d6092402687f10fda29d440f8787066e006c10984cd14fa30cc0098173068a29fc22e81ef002a01cc6844015880a285c1f28d028027037c540818f038e003454282490fe2207c01c84390e3229f461982fd218900360c7800d008e2a1a006ca810096000c356801506f2263401c80130d5a012c0018a81002a0de401c818f01be10e428f898c80072a04006818f01be10e43568015000600e4042898d0a3e004e0818056801b00340258a81150e00e40418a8501be063c0ac801f00b6093c8af898d06c605448bf878b1ffe29ec53f84fb14e6125c8f2400d9502063c06f804b150e020c5428039001a29ec3188a670fde3d14029800b00b62634285810302ee0bcc01b8cc8801b012c0358013001a29d2009ca810072020c542818f0cba0cbc907400d803e098c34f800d066e099409082d300261b5c19281290a12166c0f98024802b2a1c0ac80150086030405b843502dd010e0ac805d0086263202ec159032e10cc0b7405789b229ea00ac0a7050a013a006c00d002a09842fa40539e4a299a027ca870007000c0c7404b80a2286a001c1450006486405b400380720dc428681c701d6037c21c8f5f21ea02c43f887ed0be61b9c375881f000501266648ccf045631e2021c43902dd00de0698016805f00bc2714031800200fc26d81cd070a0e241a68095014a050c0e881d3013600c406184d7010100c60e881d3013602ac00484d709a211d44938031062e0b3419b838280630f2c0a94017803a005a011c501013d005e00b8023021e00c400b8037087204fa01bc031038e00e401180e50666489415e815f12d613343f891fd02a500c6082803900a206b405380230666035400b810908660e2c0aa9225240a04342668100802f008c0008017039a135c03380a908ee055426d8105007200fc19981030fa2050c08b4017803a005c26b814b006e010c1d480110096008c02487ab068200c4114816110f50126268855901d2423c0374037802e008c01b80c6802f012400b80230286319a024c0171fd632dc00084d70125005e00080430752135c080864d002d010e0118049002205040a584d70076010c1198d548087004489680428093012c0008023009e32cc28a85270ab214b424d8429086e02a40c18477013e136c26887110d260414086804916ee18ac32d85d500f1013e025800104ae135c26d8001196a1adc3268cb68097012c0658c1501ae145406a802300ce000403281cd019e134426b809d02a60ed42878e95135e32ca025c04b09ae054a025c01d00020194281847b09be0334387862b09a2027407190c50cb6066a024c711021a027c08281550cb6012431589e0809311443e787db096e13941d983d90835008e0728675036e053c21b802313f600044fa82b512d6273c3f887ed00a2207c3c389c3009227c402d897900961e4c33e86e70656017478c82c5009e00841a3837b13cd013e1af801902e1012e01c80e50c6227bc02484cd13e101260a780e5004627ec00089f5036e01444e1843712d61fc440f81c7244a31bc195862500920e544bc8039029e039401189fb000227d40db82b5139e27044f685ed018610dc4b587f1103e31bc0e3922509661fbc7a282f705fa24dc15389f3211e0494871404980220504021c02f0071008e021804b13e2053c02485c91386039438a81b7039a25e426b89ef0c56143c8628825103a1f5c3d488170812025c15a89f313ce273c28a8022809713440214049836e053c21b80e50e2a3acc21d89ed0bae17e440688130fa61efc0d084d113e1010e02889c3015a27d40a780e50cea06dc15a89cf00a2270c0e386ad086e04b43f78f450a1a010c4f3825b1f5a007c0fb89ed00e60d7c744857d1b8200e461c8731099a43744f740438a1a05d2017c1d9005d01065d28d1905c60382016c02d1a8e023c715403f8002129201aca59174900a62f680c30625)) (q (ReplayFast.packedGroup 4 0x3ba006c14b000309340318039000e01fc1ff83b9005e00fc03980a707ea003c0008033062602ac0d8800d00223fdc012804b0056324c01140118c9a1df408d82b502c60032007c007018a220c04384c3099a03d43264007803a0cf426984d9000e0114847800f2292152403d400f8086004468c4007800e003c12684db09a6051c062807b01d20004039400f801e001e0e58039008a004401b84d909a6423c01a8041000e0d82007c045049a01b401380831566007c007804900420214023400f849a00e4022806d004e2acc1dc801f0ef6199c128800f07c20a6c0268606804f093401680310ad604c40188663049a01b40228027017e15dc2b58039027613640148651189d00b6126802d028e01ea016cfd5005304ec26c84d308ea0314074802d07fe0052000c02900010136149906480970a4c0734049852609ca023c2930131000e0018c608087000c6a2403d852623da01dc0031d0d00ce14980da80630a4c8ce402d852603ea015c29301ed009e14986c4804b0a4c075401b8006266a00cc003233100560018d528027096c000400d9ade000e00b8037003200e40288225001a000c0f282470026152c08c83d3002a0f0c1ff874307d5006601b8051007200340f280130032163c015875507fa0fe440283c30d4231d200cc00d13d1) (q (ReplayFast.packedGroup 2 0xdc0058009000600040a5801a8007002402280010032001c07480c51cd21d0c26684d102a6000c00a80550c9900061fe800100720034123803b00be423c7348743081e23c426284c3082202940538095074e003c00880f90692004c14684ec8027158c00f40118c2e0c5c01e86fd00262d92007cc4f0292) (ReplayFast.packedGroup 0 0x5002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32260 : (runProg 6 (evenMask 217) (s32260,get4 s32260 0) p32260).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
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
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6701 := (m.poolC false [51, 53] [30] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h36 h52 h70 h76 h88 h90 h96 h100 h102 h108 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32260 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3810,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z915 u90 90),Z5289,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u102 (R u70 Z1968 70) 102),Z6494,(R u102 (R u70 Z1968 70) 102),(R u102 (R u70 Z1968 70) 102)⟩,⟨(R (R Z2909 u88 88) u118 118),Z7642,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z4271 u32 32) u96 96),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u24 Z1087 24),(R (R Z5460 u32 32) u96 96),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2143,(R (R Z6761 u52 52) u116 116),Z2143,Z2143⟩,⟨(R (R Z3097 u44 44) u52 52),(R (R Z7767 u52 52) u116 116),(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨Z477,Z4726,Z477,Z477⟩,⟨Z1306,(R (R Z5743 u32 32) u96 96),Z1306,Z1306⟩,⟨Z2352,Z7144,Z2352,Z2352⟩,(R u127 Z3257 127)⟩,⟨⟨(R u70 Z706 70),Z5070,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R (R Z1547 u90 90) u96 96),Z6102,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2536 113),Z7342,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z967,(R Z5327 u90 90),Z967,Z967⟩,⟨Z2028,(R (R Z6558 u52 52) u116 116),Z2028,Z2028⟩,⟨(R u113 Z2958 113),(R (R Z7682 u52 52) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u70 Z290 70),Z4450,(R u70 Z290 70),(R u70 Z290 70)⟩,⟨(R Z1176 u88 88),(R (R (R Z5539 u32 32) u90 90) u96 96),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2173 108),Z6835,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u127 Z3162 127),(R (R Z7812 u52 52) u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4794,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1388,Z5825,Z1388,Z1388⟩,⟨(R u102 Z2382 102),Z7190,(R u102 Z2382 102),(R u102 Z2382 102)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u15 Z735 15),(R (R Z5143 u32 32) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6162 u118 118),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2608 49),Z7426,(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3644⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3886,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1010,(R (R Z5370 u32 32) u96 96),Z1010,Z1010⟩,⟨Z2064,Z6626,Z2064,Z2064⟩,⟨Z3002,Z7704,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4534 u32 32) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R u24 Z1204 24) u32 32),(R (R Z5601 u32 32) u96 96),(R (R u24 Z1204 24) u32 32),(R (R u24 Z1204 24) u32 32)⟩,⟨(R u108 Z2219 108),Z7044,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3200,(R (R (R Z7849 u52 52) u116 116) u118 118),Z3200,Z3200⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R (R Z4853 u32 32) u96 96),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1447,Z5849,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7231,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3420⟩,⟨⟨(R u79 Z757 79),Z5191,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1810,(R (R Z6283 u52 52) u116 116),Z1810,Z1810⟩,⟨(R u113 Z2744 113),(R (R Z7471 u52 52) u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3697⟩⟩,⟨⟨⟨Z139,Z4046,Z139,Z139⟩,⟨Z1057,Z5412,Z1057,Z1057⟩,⟨Z2113,(R (R (R Z6701 u52 52) u116 116) u118 118),Z2113,Z2113⟩,⟨(R u127 Z3045 127),Z7734,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4646,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1290,(R (R Z5726 u32 32) u96 96),Z1290,Z1290⟩,⟨Z2300,Z7107,Z2300,Z2300⟩,(R u63 Z3232 63)⟩,⟨⟨(R u79 Z657 79),Z4891,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1505,Z5883,Z1505,Z1505⟩,⟨(R u49 Z2510 49),Z7271,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3517⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5234 u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1896 u38 38),Z6410,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2840 127),(R (R Z7594 u52 52) u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3817,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z940,Z5303,Z940,Z940⟩,⟨Z2001,(R (R Z6522 u52 52) u116 116),Z2001,Z2001⟩,⟨(R u49 Z2920 49),(R (R Z7649 u52 52) u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z238 65),Z4312,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1107,Z5486,Z1107,Z1107⟩,⟨Z2153,(R (R Z6790 u52 52) u116 116),Z2153,Z2153⟩,⟨(R u108 Z3113 108),(R (R Z7779 u52 52) u116 116),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R Z483 u12 12),Z4763,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1311,(R (R Z5747 u32 32) u96 96),Z1311,Z1311⟩,⟨Z2360,(R (R Z7155 u52 52) u116 116),Z2360,Z2360⟩,(R u127 Z3261 127)⟩,⟨⟨(R u70 Z714 70),Z5083,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R (R Z1552 u90 90) u96 96),Z6126,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨Z2541,(R Z7351 u118 118),Z2541,Z2541⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3868,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z972,(R Z5334 u90 90),Z972,Z972⟩,⟨(R u36 Z2036 36),(R Z6563 u118 118),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2972,(R (R Z7686 u52 52) u116 116),Z2972,Z2972⟩⟩,⟨⟨(R u70 Z294 70),Z4482,(R u70 Z294 70),(R u70 Z294 70)⟩,⟨Z1181,(R Z5563 u90 90),Z1181,Z1181⟩,⟨(R u108 Z2177 108),(R (R Z6853 u52 52) u116 116),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3166 127),(R (R Z7820 u52 52) u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4802 u32 32) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1393,Z5832,Z1393,Z1393⟩,⟨Z2386,(R (R Z7199 u52 52) u116 116),Z2386,Z2386⟩,Z3317⟩,⟨⟨(R u79 Z744 79),(R (R Z5147 u32 32) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1712,Z6190,Z1712,Z1712⟩,⟨(R u113 Z2634 113),Z7433,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3658⟩⟩,⟨⟨⟨Z88,Z3955,Z88,Z88⟩,⟨(R Z1020 u116 116),Z5393,(R Z1020 u116 116),(R Z1020 u116 116)⟩,⟨(R u102 Z2072 102),(R (R Z6643 u52 52) u116 116),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z3012,Z7711,Z3012,Z3012⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z4542 u32 32) u96 96),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1248,(R (R Z5606 u32 32) u96 96),Z1248,Z1248⟩,⟨(R u108 Z2269 108),(R (R Z7050 u52 52) u116 116),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3210⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R (R Z4857 u32 32) u96 96),(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨Z1471,Z5855,Z1471,Z1471⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7237,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3456⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5202,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1815 u100 100),Z6302,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2768,(R Z7488 u118 118),Z2768,Z2768⟩,Z3706⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z4148 u32 32) u96 96),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1065,Z5417,Z1065,Z1065⟩,⟨Z2121,(R (R Z6705 u52 52) u116 116),Z2121,Z2121⟩,⟨(R u127 Z3056 127),(R Z7739 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4660,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1294,(R (R Z5731 u32 32) u96 96),Z1294,Z1294⟩,⟨Z2319,(R (R Z7115 u52 52) u116 116),Z2319,Z2319⟩,(R u63 Z3239 63)⟩,⟨⟨Z669,Z4898,Z669,Z669⟩,⟨Z1509,Z5915,Z1509,Z1509⟩,⟨(R u49 Z2524 49),Z7277,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3538⟩,⟨⟨Z885,Z5255,Z885,Z885⟩,⟨(R u102 Z1901 102),(R (R Z6440 u52 52) u116 116),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2849 127),(R (R Z7609 u52 52) u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z950,Z5309,Z950,Z950⟩,⟨Z2010,(R Z6527 u118 118),Z2010,Z2010⟩,⟨(R u113 Z2940 113),Z7659,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u70 Z281 70),(R (R (R Z4380 u32 32) u90 90) u96 96),(R u70 Z281 70),(R u70 Z281 70)⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z5514 u90 90),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R Z2159 u44 44),(R (R Z6815 u52 52) u116 116),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3125 63),(R (R Z7784 u52 52) u116 116),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4773 u32 32) u96 96),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1363,(R (R Z5751 u32 32) u96 96),Z1363,Z1363⟩,⟨(R Z2369 u38 38),(R Z7168 u118 118),(R Z2369 u38 38),(R Z2369 u38 38)⟩,(R u63 Z3266 63)⟩,⟨⟨Z720,(R (R (R Z5104 u32 32) u90 90) u96 96),Z720,Z720⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6138,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2549 49),(R (R Z7367 u52 52) u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3878,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z978,(R (R Z5341 u32 32) u96 96),Z978,Z978⟩,⟨Z2040,(R (R Z6591 u52 52) u116 116),Z2040,Z2040⟩,⟨Z2981,Z7691,Z2981,Z2981⟩⟩,⟨⟨(R u15 Z320 15),Z4502,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u24 Z1188 24),(R Z5572 u90 90),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2187,(R Z6867 u118 118),Z2187,Z2187⟩,⟨Z3184,Z7829,Z3184,Z3184⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R Z4818 u90 90),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1403,Z5838,Z1403,Z1403⟩,⟨(R u102 Z2391 102),Z7217,(R u102 Z2391 102),(R u102 Z2391 102)⟩,Z3326⟩,⟨⟨(R u79 Z748 79),Z5178,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1762 u100 100),Z6219,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2700,Z7444,Z2700,Z2700⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4007 u32 32) u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1025,Z5399,Z1025,Z1025⟩,⟨Z2084,(R (R Z6663 u52 52) u116 116),Z2084,Z2084⟩,⟨(R Z3016 u90 90),Z7719,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u70 Z380 70),(R (R Z4550 u32 32) u96 96),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1277,(R (R Z5656 u32 32) u96 96),Z1277,Z1277⟩,⟨(R u108 (R u76 Z2275 76) 108),Z7073,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,Z3219⟩,⟨⟨(R u15 Z621 15),Z4880,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1481,Z5861,Z1481,Z1481⟩,⟨(R Z2476 u44 44),Z7251,(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3467⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z5218,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u36 Z1825 36),Z6334,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2778 u38 38),(R (R Z7575 u52 52) u116 116),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3718⟩⟩,⟨⟨⟨Z179,Z4170,Z179,Z179⟩,⟨Z1074,(R Z5424 u90 90),Z1074,Z1074⟩,⟨Z2130,(R Z6710 u118 118),Z2130,Z2130⟩,⟨(R u127 Z3063 127),Z7748,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4680,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1298,(R (R Z5735 u32 32) u96 96),Z1298,Z1298⟩,⟨Z2342,Z7128,Z2342,Z2342⟩,(R u127 Z3249 127)⟩,⟨⟨(R Z693 u6 6),Z4902,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z1519,Z5991,Z1519,Z1519⟩,⟨(R u113 Z2528 113),Z7289,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3551⟩,⟨⟨Z889,(R (R Z5262 u32 32) u96 96),Z889,Z889⟩,⟨(R u102 Z1951 102),Z6462,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2859,(R Z7628 u118 118),Z2859,Z2859⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z960,Z5315,Z960,Z960⟩,⟨Z2019,Z6542,Z2019,Z2019⟩,⟨(R u113 Z2952 113),(R (R Z7670 u52 52) u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u102 (R u70 Z286 70) 102),(R (R Z4426 u32 32) u96 96),(R u102 (R u70 Z286 70) 102),(R u102 (R u70 Z286 70) 102)⟩,⟨Z1167,(R (R (R Z5535 u32 32) u90 90) u96 96),Z1167,Z1167⟩,⟨(R u108 Z2166 108),(R (R Z6826 u52 52) u116 116),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3151 127),Z7793,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z512,(R Z4785 u90 90),Z512,Z512⟩,⟨Z1371,Z5819,Z1371,Z1371⟩,⟨Z2378,Z7175,Z2378,Z2378⟩,(R u63 Z3272 63)⟩,⟨⟨(R u15 Z730 15),(R (R Z5127 u32 32) u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6155,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2576 113),(R (R Z7392 u52 52) u116 116),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3882,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z987 24),(R (R Z5366 u32 32) u96 96),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2050,(R (R Z6618 u52 52) u116 116),Z2050,Z2050⟩,⟨Z2990,Z7698,Z2990,Z2990⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4526 u32 32) u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u24 Z1195 24),(R Z5581 u90 90),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R Z2212 u44 44),Z7040,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3195,(R (R Z7837 u52 52) u116 116),Z3195,Z3195⟩⟩,⟨⟨(R u76 Z602 76),(R (R Z4838 u32 32) u96 96),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1429,Z5843,Z1429,Z1429⟩,⟨Z2397,(R (R Z7224 u52 52) u116 116),Z2397,Z2397⟩,Z3412⟩,⟨⟨(R u79 Z752 79),Z5184,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u36 Z1772 36),(R Z6226 u118 118),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u49 Z2719 49),(R (R Z7458 u52 52) u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4026,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1048,Z5407,Z1048,Z1048⟩,⟨Z2105,(R (R Z6690 u52 52) u116 116),Z2105,Z2105⟩,⟨(R u63 Z3023 63),(R Z7728 u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u70 Z394 70),Z4630,(R u70 Z394 70),(R u70 Z394 70)⟩,⟨(R Z1285 u90 90),(R (R Z5660 u32 32) u96 96),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z7098,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,Z3226⟩,⟨⟨(R u79 Z646 79),Z4886,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1496,Z5867,Z1496,Z1496⟩,⟨(R u108 Z2491 108),Z7256,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3495⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5227 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1871,(R Z6342 u118 118),Z1871,Z1871⟩,⟨(R u63 Z2815 63),Z7581,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3724⟩⟩,⟨⟨⟨Z194,(R (R Z4210 u32 32) u96 96),Z194,Z194⟩,⟨(R u24 Z1078 24),(R (R Z5456 u32 32) u96 96),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2135,(R (R Z6745 u52 52) u116 116),Z2135,Z2135⟩,⟨(R (R Z3092 u44 44) u52 52),(R (R Z7763 u52 52) u116 116),(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨Z455,Z4698,Z455,Z455⟩,⟨Z1302,(R (R Z5739 u32 32) u96 96),Z1302,Z1302⟩,⟨Z2347,Z7139,Z2347,Z2347⟩,(R u127 Z3253 127)⟩,⟨⟨(R Z697 u6 6),(R (R Z5062 u32 32) u96 96),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1534,(R (R Z6018 u52 52) u116 116),Z1534,Z1534⟩,⟨(R u113 Z2532 113),Z7296,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3566⟩,⟨⟨Z909,(R (R Z5266 u32 32) u96 96),Z909,Z909⟩,⟨(R u102 (R u70 Z1957 70) 102),(R (R Z6484 u52 52) u116 116),(R u102 (R u70 Z1957 70) 102),(R u102 (R u70 Z1957 70) 102)⟩,⟨(R Z2880 u52 52),Z7636,(R Z2880 u52 52),(R Z2880 u52 52)⟩,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3811,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z917,Z5294,Z917,Z917⟩,⟨(R (R u102 Z1971 102) u118 118),Z6502,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R (R Z2910 u88 88) u116 116),Z7645,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z4272 u32 32) u96 96),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u24 Z1089 24),(R (R Z5461 u32 32) u96 96),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2144,Z6763,Z2144,Z2144⟩,⟨(R u108 Z3100 108),(R Z7768 u118 118),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z478,Z4753,Z478,Z478⟩,⟨Z1307,(R (R Z5744 u32 32) u96 96),Z1307,Z1307⟩,⟨Z2354,(R (R Z7149 u52 52) u116 116),Z2354,Z2354⟩,(R u127 Z3258 127)⟩,⟨⟨(R u70 Z708 70),Z5072,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R (R Z1548 u90 90) u96 96),Z6110,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u113 Z2537 113),Z7346,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3862,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z969,(R (R (R Z5329 u32 32) u90 90) u96 96),Z969,Z969⟩,⟨Z2029,(R (R Z6559 u52 52) u116 116),Z2029,Z2029⟩,⟨Z2961,(R Z7683 u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u102 (R u70 Z291 70) 102),Z4466,(R u102 (R u70 Z291 70) 102),(R u102 (R u70 Z291 70) 102)⟩,⟨(R Z1177 u88 88),(R (R (R Z5540 u32 32) u90 90) u96 96),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2174 108),(R (R Z6836 u52 52) u116 116),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u127 Z3163 127),(R (R (R Z7815 u52 52) u116 116) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4795,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1389,Z5826,Z1389,Z1389⟩,⟨(R u102 Z2383 102),Z7191,(R u102 Z2383 102),(R u102 Z2383 102)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u15 Z741 15),(R (R Z5144 u32 32) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6163 u118 118),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2610 49),Z7430,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3930 u32 32) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1017 u88 88),(R (R Z5371 u32 32) u96 96),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2065,Z6631,Z2065,Z2065⟩,⟨Z3003,Z7708,Z3003,Z3003⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4536 u32 32) u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R u24 Z1208 24) u32 32),(R (R Z5602 u32 32) u96 96),(R (R u24 Z1208 24) u32 32),(R (R u24 Z1208 24) u32 32)⟩,⟨(R u108 Z2223 108),Z7046,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3201,(R (R Z7850 u52 52) u116 116),Z3201,Z3201⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R (R Z4854 u32 32) u96 96),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1452,Z5851,Z1452,Z1452⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7234,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3451⟩,⟨⟨(R u15 Z760 15),(R (R Z5197 u32 32) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1812 u100 100),(R (R Z6284 u52 52) u116 116),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2745 113),(R Z7472 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3699⟩⟩,⟨⟨⟨Z141,Z4138,Z141,Z141⟩,⟨Z1058,Z5414,Z1058,Z1058⟩,⟨Z2115,(R (R (R Z6702 u52 52) u116 116) u118 118),Z2115,Z2115⟩,⟨(R u127 Z3049 127),Z7735,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4650,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1291,(R (R Z5728 u32 32) u96 96),Z1291,Z1291⟩,⟨Z2312,Z7108,Z2312,Z2312⟩,(R u63 Z3233 63)⟩,⟨⟨(R u79 Z658 79),Z4894,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1506,Z5895,Z1506,Z1506⟩,⟨(R u49 Z2511 49),Z7274,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3524⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5236 u32 32) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1897,Z6434,Z1897,Z1897⟩,⟨(R u127 Z2841 127),Z7596,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z941,Z5304,Z941,Z941⟩,⟨Z2002,(R (R Z6523 u52 52) u116 116),Z2002,Z2002⟩,⟨(R u49 Z2921 49),(R Z7650 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4326 u32 32) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u70 Z1108 70),Z5499,(R u70 Z1108 70),(R u70 Z1108 70)⟩,⟨Z2154,(R Z6791 u118 118),Z2154,Z2154⟩,⟨(R u108 Z3116 108),(R Z7780 u118 118),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z484,Z4764,Z484,Z484⟩,⟨Z1313,(R (R Z5748 u32 32) u96 96),Z1313,Z1313⟩,⟨Z2361,Z7157,Z2361,Z2361⟩,(R u127 Z3263 127)⟩,⟨⟨(R u70 Z715 70),Z5087,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6130,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2546 49),Z7352,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3873,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z973,(R Z5336 u90 90),Z973,Z973⟩,⟨(R u36 Z2037 36),Z6566,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2977,(R Z7687 u118 118),Z2977,Z2977⟩⟩,⟨⟨Z300,Z4486,Z300,Z300⟩,⟨(R u24 Z1183 24),(R Z5567 u90 90),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R u108 Z2178 108),(R (R Z6860 u52 52) u116 116),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3175,Z7822,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z556 79),Z4807,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1394,Z5833,Z1394,Z1394⟩,⟨(R u102 Z2388 102),Z7201,(R u102 Z2388 102),(R u102 Z2388 102)⟩,Z3320⟩,⟨⟨(R u79 Z745 79),Z5173,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1737 u38 38),Z6194,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2635 113),(R (R Z7441 u52 52) u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3998,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1021 u88 88) u116 116),Z5394,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2076,(R (R Z6644 u52 52) u116 116),Z2076,Z2076⟩,⟨(R Z3013 u90 90),(R (R Z7715 u52 52) u116 116),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u24 Z370 24),(R (R Z4544 u32 32) u96 96),(R u24 Z370 24),(R u24 Z370 24)⟩,⟨Z1259,(R (R Z5607 u32 32) u96 96),Z1259,Z1259⟩,⟨(R u108 Z2271 108),(R Z7051 u118 118),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3213⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R (R Z4858 u32 32) u96 96),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1478,Z5856,Z1478,Z1478⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7241,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3458⟩,⟨⟨(R u79 Z786 79),Z5204,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1817,Z6306,Z1817,Z1817⟩,⟨(R Z2774 u38 38),Z7567,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3710⟩⟩,⟨⟨⟨Z173,Z4158,Z173,Z173⟩,⟨Z1070,(R Z5418 u90 90),Z1070,Z1070⟩,⟨Z2122,(R (R Z6706 u52 52) u116 116),Z2122,Z2122⟩,⟨(R u127 Z3057 127),Z7744,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4662,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1295,(R (R Z5732 u32 32) u96 96),Z1295,Z1295⟩,⟨Z2326,Z7117,Z2326,Z2326⟩,(R u63 Z3240 63)⟩,⟨⟨Z671,Z4899,Z671,Z671⟩,⟨Z1510,Z5931,Z1510,Z1510⟩,⟨(R u113 Z2525 113),Z7279,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3542⟩,⟨⟨Z886,Z5257,Z886,Z886⟩,⟨(R u102 Z1905 102),(R Z6442 u118 118),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2850 127),(R (R Z7615 u52 52) u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3831,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z951,Z5311,Z951,Z951⟩,⟨Z2013,Z6530,Z2013,Z2013⟩,⟨(R u113 Z2943 113),(R (R Z7664 u52 52) u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u102 (R u70 Z282 70) 102),(R Z4406 u90 90),(R u102 (R u70 Z282 70) 102),(R u102 (R u70 Z282 70) 102)⟩,⟨Z1129,(R (R (R Z5521 u32 32) u90 90) u96 96),Z1129,Z1129⟩,⟨(R Z2162 u44 44),Z6817,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u63 Z3127 63),(R Z7785 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u76 Z498 76),Z4776,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1364,(R (R Z5752 u32 32) u96 96),Z1364,Z1364⟩,⟨(R Z2370 u38 38),Z7169,(R Z2370 u38 38),(R Z2370 u38 38)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u15 Z726 15),(R Z5109 u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6143,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2550 49),(R Z7368 u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3879,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z981 24),Z5351,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u36 Z2047 36),(R (R Z6592 u52 52) u116 116),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2983,Z7693,Z2983,Z2983⟩⟩,⟨⟨(R u79 Z328 79),Z4510,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u24 Z1189 24),(R Z5573 u90 90),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2189,(R (R Z6878 u52 52) u116 116),Z2189,Z2189⟩,⟨Z3185,(R (R (R Z7830 u52 52) u116 116) u118 118),Z3185,Z3185⟩⟩,⟨⟨(R u76 Z599 76),(R Z4822 u90 90),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1409,Z5839,Z1409,Z1409⟩,⟨(R u102 Z2392 102),Z7218,(R u102 Z2392 102),(R u102 Z2392 102)⟩,Z3327⟩,⟨⟨(R u79 Z749 79),Z5179,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1765,(R (R Z6222 u52 52) u116 116),Z1765,Z1765⟩,⟨(R u49 Z2705 49),(R (R Z7450 u52 52) u116 116),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4008 u32 32) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1038,Z5401,Z1038,Z1038⟩,⟨Z2095,(R (R Z6664 u52 52) u116 116),Z2095,Z2095⟩,⟨(R Z3017 u90 90),(R (R Z7720 u52 52) u116 116),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u70 Z383 70),(R (R Z4552 u32 32) u96 96),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1280,(R (R Z5657 u32 32) u96 96),Z1280,Z1280⟩,⟨(R u108 (R u76 Z2278 76) 108),Z7095,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,Z3222⟩,⟨⟨(R u15 Z622 15),Z4882,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1482,Z5863,Z1482,Z1482⟩,⟨(R Z2477 u44 44),Z7253,(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3488⟩,⟨⟨(R u79 Z793 79),(R Z5222 u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u36 Z1831 36),(R (R Z6338 u52 52) u116 116),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R Z2779 u38 38),(R Z7576 u118 118),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3719⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4186,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1075,(R Z5430 u90 90),Z1075,Z1075⟩,⟨Z2131,Z6731,Z2131,Z2131⟩,⟨Z3068,(R (R Z7751 u52 52) u116 116),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z449 65),Z4682,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1299,(R (R Z5736 u32 32) u96 96),Z1299,Z1299⟩,⟨Z2343,(R (R Z7134 u52 52) u116 116),Z2343,Z2343⟩,(R u127 Z3250 127)⟩,⟨⟨Z694,Z5057,Z694,Z694⟩,⟨Z1520,Z6003,Z1520,Z1520⟩,⟨(R u113 Z2529 113),(R (R (R Z7290 u52 52) u116 116) u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3553⟩,⟨⟨Z902,(R (R Z5263 u32 32) u96 96),Z902,Z902⟩,⟨(R u102 Z1952 102),Z6479,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u24 Z2863 24),(R (R (R Z7630 u52 52) u116 116) u118 118),(R u24 Z2863 24),(R u24 Z2863 24)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3858,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z964,(R (R Z5316 u32 32) u96 96),Z964,Z964⟩,⟨Z2024,Z6546,Z2024,Z2024⟩,⟨(R u113 Z2953 113),Z7672,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u70 Z287 70),(R (R Z4428 u32 32) u96 96),(R u70 Z287 70),(R u70 Z287 70)⟩,⟨Z1168,(R (R (R Z5536 u32 32) u90 90) u96 96),Z1168,Z1168⟩,⟨Z2168,Z6829,Z2168,Z2168⟩,⟨(R u127 Z3152 127),(R (R (R Z7794 u52 52) u116 116) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4788 u32 32) u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1375,Z5820,Z1375,Z1375⟩,⟨(R u102 Z2379 102),Z7176,(R u102 Z2379 102),(R u102 Z2379 102)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u15 Z731 15),(R (R Z5140 u32 32) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6158 u52 52) u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2577 113),(R (R (R Z7395 u52 52) u116 116) u118 118),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3883,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z998,(R (R Z5367 u32 32) u96 96),Z998,Z998⟩,⟨(R u102 Z2058 102),(R (R Z6619 u52 52) u116 116),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z2992,Z7701,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4528 u32 32) u96 96),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u24 Z1198 24),(R Z5583 u90 90),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R Z2214 u44 44),Z7041,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3196,Z7839,Z3196,Z3196⟩⟩,⟨⟨(R u76 Z603 76),Z4846,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u76 Z1430 76),Z5844,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2401,Z7226,Z2401,Z2401⟩,Z3415⟩,⟨⟨(R u79 Z753 79),Z5186,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1791,(R Z6227 u118 118),Z1791,Z1791⟩,⟨(R u113 Z2738 113),(R Z7459 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4030,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1051,Z5408,Z1051,Z1051⟩,⟨Z2108,(R (R Z6691 u52 52) u116 116),Z2108,Z2108⟩,⟨(R u63 Z3024 63),Z7729,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z404 u88 88),Z4634,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R Z1286 u90 90),(R (R Z5661 u32 32) u96 96),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z7100,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,(R Z3227 u118 118)⟩,⟨⟨(R u79 Z647 79),Z4888,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1497,Z5869,Z1497,Z1497⟩,⟨(R u108 Z2497 108),(R (R Z7262 u52 52) u116 116),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3496⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5229 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1886,(R Z6343 u118 118),Z1886,Z1886⟩,⟨(R u63 Z2826 63),Z7584,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4212 u32 32) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 Z1080 24),(R (R Z5457 u32 32) u96 96),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2136,Z6747,Z2136,Z2136⟩,⟨(R Z3094 u44 44),(R Z7764 u118 118),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z459,Z4706,Z459,Z459⟩,⟨Z1303,(R (R Z5740 u32 32) u96 96),Z1303,Z1303⟩,⟨Z2348,Z7141,Z2348,Z2348⟩,(R u127 Z3254 127)⟩,⟨⟨(R u70 Z702 70),Z5066,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1535,(R (R Z6019 u52 52) u116 116),Z1535,Z1535⟩,⟨(R u113 Z2533 113),(R (R Z7304 u52 52) u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3569⟩,⟨⟨(R Z911 u90 90),(R (R Z5267 u32 32) u96 96),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u102 (R u70 Z1959 70) 102),(R Z6486 u118 118),(R u102 (R u70 Z1959 70) 102),(R u102 (R u70 Z1959 70) 102)⟩,⟨(R (R Z2906 u116 116) u118 118),Z7639,(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3813,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z922,Z5297,Z922,Z922⟩,⟨Z1977,Z6510,Z1977,Z1977⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),Z7646,(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z232 65),Z4302,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1091 24),(R (R Z5462 u32 32) u96 96),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2145,(R (R Z6776 u52 52) u116 116),Z2145,Z2145⟩,⟨(R u108 Z3107 108),(R (R Z7773 u52 52) u116 116),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z4757 u32 32) u96 96),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1308,(R (R Z5745 u32 32) u96 96),Z1308,Z1308⟩,⟨Z2355,Z7152,Z2355,Z2355⟩,(R u127 Z3259 127)⟩,⟨⟨Z709,(R Z5074 u90 90),Z709,Z709⟩,⟨(R (R Z1549 u90 90) u96 96),Z6118,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2538 113),Z7349,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3863,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z970,(R Z5332 u90 90),Z970,Z970⟩,⟨Z2030,(R (R Z6560 u52 52) u116 116),Z2030,Z2030⟩,⟨Z2965,Z7684,Z2965,Z2965⟩⟩,⟨⟨(R u102 (R u70 Z292 70) 102),(R (R Z4470 u32 32) u96 96),(R u102 (R u70 Z292 70) 102),(R u102 (R u70 Z292 70) 102)⟩,⟨(R Z1179 u88 88),(R (R (R Z5541 u32 32) u90 90) u96 96),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2175 108),Z6838,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 Z3164 127),(R (R Z7816 u52 52) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4796,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1390,Z5827,Z1390,Z1390⟩,⟨Z2384,Z7193,Z2384,Z2384⟩,(R u127 Z3298 127)⟩,⟨⟨(R u79 Z742 79),(R (R Z5145 u32 32) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6166,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2632 113),(R (R Z7431 u52 52) u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3931 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1018 u88 88) u116 116),(R (R Z5372 u32 32) u96 96),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨(R u102 Z2070 102),(R (R Z6641 u52 52) u116 116),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z3005,(R (R Z7709 u52 52) u116 116),Z3005,Z3005⟩⟩,⟨⟨Z349,(R (R Z4538 u32 32) u96 96),Z349,Z349⟩,⟨Z1235,(R (R Z5604 u32 32) u96 96),Z1235,Z1235⟩,⟨(R u108 Z2224 108),Z7047,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3203,(R Z7851 u118 118),Z3203,Z3203⟩⟩,⟨⟨(R u76 Z608 76),(R (R Z4855 u32 32) u96 96),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1468,Z5853,Z1468,Z1468⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7235 u52 52) u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3452⟩,⟨⟨(R u15 Z762 15),Z5200,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1813 u100 100),(R Z6287 u118 118),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2750 u118 118),(R Z7477 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3701⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4142,(R u36 Z154 36),(R u36 Z154 36)⟩,⟨Z1063,Z5415,Z1063,Z1063⟩,⟨Z2116,(R (R (R Z6703 u52 52) u116 116) u118 118),Z2116,Z2116⟩,⟨(R u127 Z3050 127),Z7737,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4654,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1292,(R (R Z5729 u32 32) u96 96),Z1292,Z1292⟩,⟨Z2317,Z7111,Z2317,Z2317⟩,(R u63 Z3234 63)⟩,⟨⟨(R u79 Z659 79),Z4895,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1507,Z5903,Z1507,Z1507⟩,⟨(R u49 Z2514 49),(R (R Z7275 u52 52) u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3525⟩,⟨⟨Z864,Z5243,Z864,Z864⟩,⟨(R u102 Z1899 102),(R (R Z6438 u52 52) u116 116),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2846 127),(R (R Z7602 u52 52) u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3828,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z948,Z5306,Z948,Z948⟩,⟨Z2004,(R (R Z6524 u52 52) u116 116),Z2004,Z2004⟩,⟨(R u49 Z2932 49),Z7651,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u70 Z275 70),(R (R Z4328 u32 32) u96 96),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u70 Z1110 70),Z5500,(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨Z2155,Z6807,Z2155,Z2155⟩,⟨(R Z3119 u116 116),Z7781,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u76 Z486 76),Z4767,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1341,(R (R Z5749 u32 32) u96 96),Z1341,Z1341⟩,⟨Z2364,(R (R Z7160 u52 52) u116 116),Z2364,Z2364⟩,Z3264⟩,⟨⟨Z716,(R (R Z5091 u32 32) u96 96),Z716,Z716⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6131,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2547 49),(R (R Z7359 u52 52) u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3874,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z975 24),(R Z5337 u90 90),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2038,Z6587,Z2038,Z2038⟩,⟨Z2978,Z7688,Z2978,Z2978⟩⟩,⟨⟨(R u15 Z308 15),Z4490,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u24 Z1185 24),(R Z5568 u90 90),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2181,Z6863,Z2181,Z2181⟩,⟨Z3177,(R (R Z7827 u52 52) u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z557 79),Z4810,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1396,Z5834,Z1396,Z1396⟩,⟨(R u102 Z2389 102),Z7215,(R u102 Z2389 102),(R u102 Z2389 102)⟩,Z3324⟩,⟨⟨(R u79 Z746 79),Z5174,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1755 102),Z6195,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2636 113),(R Z7442 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4002,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1022 u88 88) u116 116),Z5396,(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨(R Z2081 u100 100),Z6659,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R Z3014 u90 90),(R Z7716 u118 118),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4546 u32 32) u96 96),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1273,Z5643,Z1273,Z1273⟩,⟨(R u108 (R u76 Z2272 76) 108),Z7052,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,Z3215⟩,⟨⟨(R u76 Z612 76),Z4877,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1479,Z5857,Z1479,Z1479⟩,⟨Z2454,(R (R Z7245 u52 52) u116 116),Z2454,Z2454⟩,Z3460⟩,⟨⟨(R u79 Z788 79),(R Z5208 u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u36 Z1819 36),Z6310,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2776 u38 38),Z7571,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3713⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4162,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1071,(R Z5419 u90 90),Z1071,Z1071⟩,⟨Z2125,(R (R Z6707 u52 52) u116 116),Z2125,Z2125⟩,⟨(R u127 Z3061 127),(R (R Z7745 u52 52) u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4670,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1296,(R (R Z5733 u32 32) u96 96),Z1296,Z1296⟩,⟨Z2339,(R (R Z7125 u52 52) u116 116),Z2339,Z2339⟩,(R u63 Z3247 63)⟩,⟨⟨Z690,Z4900,Z690,Z690⟩,⟨Z1517,Z5939,Z1517,Z1517⟩,⟨(R u113 Z2526 113),Z7282,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3546⟩,⟨⟨Z887,(R (R Z5260 u32 32) u96 96),Z887,Z887⟩,⟨(R u102 Z1906 102),Z6446,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2852 127),Z7617,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3837,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z952,(R Z5313 u90 90),Z952,Z952⟩,⟨Z2015,Z6538,Z2015,Z2015⟩,⟨(R u113 Z2946 113),(R Z7665 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u102 (R u70 Z283 70) 102),(R Z4418 u90 90),(R u102 (R u70 Z283 70) 102),(R u102 (R u70 Z283 70) 102)⟩,⟨(R u24 Z1130 24),(R Z5525 u90 90),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u108 Z2164 108),Z6823,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u63 Z3128 63),(R (R Z7791 u52 52) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u76 Z500 76),Z4780,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1366,Z5817,Z1366,Z1366⟩,⟨(R u102 Z2376 102),(R (R (R Z7170 u52 52) u116 116) u118 118),(R u102 Z2376 102),(R u102 Z2376 102)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z727 15),(R Z5114 u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6146,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2551 49),(R (R Z7380 u52 52) u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3880,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u24 Z982 24),(R (R Z5352 u32 32) u96 96),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u36 Z2048 36),(R Z6595 u118 118),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2984,(R (R Z7694 u52 52) u116 116),Z2984,Z2984⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4522 u32 32) u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u24 Z1192 24),(R Z5577 u90 90),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2209,(R (R (R Z6881 u52 52) u116 116) u118 118),Z2209,Z2209⟩,⟨Z3190,(R (R Z7831 u52 52) u116 116),Z3190,Z3190⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R Z4823 u90 90),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨(R Z1418 u12 12),Z5840,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2393,Z7220,Z2393,Z2393⟩,Z3393⟩,⟨⟨(R u79 Z750 79),Z5182,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u36 Z1770 36),(R (R Z6223 u52 52) u116 116),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2706 49),(R Z7451 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4018,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1045,Z5402,Z1045,Z1045⟩,⟨Z2096,(R Z6666 u118 118),Z2096,Z2096⟩,⟨Z3018,Z7722,Z3018,Z3018⟩⟩,⟨⟨(R u70 Z390 70),Z4622,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨(R Z1282 u90 90),(R (R Z5658 u32 32) u96 96),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 Z2280 108),Z7096,(R u108 Z2280 108),(R u108 Z2280 108)⟩,(R Z3224 u118 118)⟩,⟨⟨(R u15 Z634 15),Z4884,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1494,Z5864,Z1494,Z1494⟩,⟨Z2478,(R (R Z7254 u52 52) u116 116),Z2478,Z2478⟩,Z3491⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5223 u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R Z6339 u52 52) u116 116),(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,⟨Z2806,Z7577,Z2806,Z2806⟩,Z3721⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4190,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1076,(R (R Z5432 u32 32) u96 96),Z1076,Z1076⟩,⟨Z2133,Z6735,Z2133,Z2133⟩,⟨Z3071,(R Z7752 u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z450 65),Z4690,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1300,(R (R Z5737 u32 32) u96 96),Z1300,Z1300⟩,⟨Z2344,Z7136,Z2344,Z2344⟩,(R u127 Z3251 127)⟩,⟨⟨(R Z695 u6 6),(R Z5059 u90 90),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R Z1522 u32 32),Z6015,(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u113 Z2530 113),(R (R Z7291 u52 52) u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3555⟩,⟨⟨Z903,(R (R Z5264 u32 32) u96 96),Z903,Z903⟩,⟨(R u102 (R u70 Z1954 70) 102),(R (R Z6482 u52 52) u116 116),(R u102 (R u70 Z1954 70) 102),(R u102 (R u70 Z1954 70) 102)⟩,⟨(R u24 Z2874 24),(R (R Z7631 u52 52) u116 116),(R u24 Z2874 24),(R u24 Z2874 24)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3859,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z965,Z5323,Z965,Z965⟩,⟨Z2025,Z6554,Z2025,Z2025⟩,⟨(R u113 Z2955 113),Z7674,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u102 (R u70 Z288 70) 102),Z4438,(R u102 (R u70 Z288 70) 102),(R u102 (R u70 Z288 70) 102)⟩,⟨Z1171,(R (R (R Z5537 u32 32) u90 90) u96 96),Z1171,Z1171⟩,⟨Z2170,Z6830,Z2170,Z2170⟩,⟨(R u127 Z3153 127),(R (R Z7795 u52 52) u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4791,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1376,Z5823,Z1376,Z1376⟩,⟨Z2380,Z7177,Z2380,Z2380⟩,(R u127 Z3292 127)⟩,⟨⟨(R u15 Z732 15),(R (R Z5141 u32 32) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6159 u52 52) u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2593 u116 116) u118 118),(R (R Z7396 u52 52) u116 116),(R (R Z2593 u116 116) u118 118),(R (R Z2593 u116 116) u118 118)⟩,Z3639⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3884,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z999,(R (R Z5368 u32 32) u96 96),Z999,Z999⟩,⟨(R u102 Z2059 102),(R (R Z6620 u52 52) u116 116),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2994,(R (R Z7702 u52 52) u116 116),Z2994,Z2994⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4530 u32 32) u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u24 Z1201 24),(R (R Z5587 u32 32) u96 96),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u108 Z2217 108),Z7042,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3197,(R (R (R Z7840 u52 52) u116 116) u118 118),Z3197,Z3197⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R (R Z4851 u32 32) u96 96),(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨(R u76 Z1440 76),Z5846,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7227,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3417⟩,⟨⟨(R u79 Z754 79),Z5187,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1808,Z6230,Z1808,Z1808⟩,⟨(R u113 Z2739 113),(R (R Z7465 u52 52) u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4034,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1052,Z5409,Z1052,Z1052⟩,⟨Z2109,(R (R Z6692 u52 52) u116 116),Z2109,Z2109⟩,⟨(R u63 Z3025 63),(R (R (R Z7730 u52 52) u116 116) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z406,Z4636,Z406,Z406⟩,⟨Z1287,(R (R Z5662 u32 32) u96 96),Z1287,Z1287⟩,⟨(R u108 (R Z2289 u100 100) 108),(R (R Z7104 u52 52) u116 116),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,(R Z3228 u118 118)⟩,⟨⟨(R u79 Z648 79),Z4889,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1499,Z5870,Z1499,Z1499⟩,⟨(R u108 Z2498 108),Z7264,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3498⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5231 u90 90),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1892 u38 38),Z6346,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2834 127),(R (R Z7585 u52 52) u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3735⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R (R Z4269 u32 32) u96 96),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1083,(R (R Z5458 u32 32) u96 96),Z1083,Z1083⟩,⟨Z2141,Z6751,Z2141,Z2141⟩,⟨(R (R Z3095 u44 44) u52 52),Z7765,(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨Z465,Z4710,Z465,Z465⟩,⟨Z1304,(R (R Z5741 u32 32) u96 96),Z1304,Z1304⟩,⟨Z2349,(R (R Z7142 u52 52) u116 116),Z2349,Z2349⟩,(R u127 Z3255 127)⟩,⟨⟨Z703,Z5068,Z703,Z703⟩,⟨Z1536,(R (R Z6020 u52 52) u116 116),Z1536,Z1536⟩,⟨(R u113 Z2534 113),Z7320,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3572⟩,⟨⟨Z913,Z5285,Z913,Z913⟩,⟨(R u102 (R u70 Z1963 70) 102),(R Z6487 u118 118),(R u102 (R u70 Z1963 70) 102),(R u102 (R u70 Z1963 70) 102)⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R Z7640 u52 52) u116 116),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3816,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z935,Z5299,Z935,Z935⟩,⟨Z1978,Z6518,Z1978,Z1978⟩,⟨Z2912,Z7648,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z237 65),Z4310,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1094,(R (R Z5463 u32 32) u96 96),Z1094,Z1094⟩,⟨Z2146,(R Z6777 u118 118),Z2146,Z2146⟩,⟨(R u108 Z3109 108),Z7778,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R Z481 u12 12),Z4761,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1310,(R (R Z5746 u32 32) u96 96),Z1310,Z1310⟩,⟨Z2358,Z7154,Z2358,Z2358⟩,(R u127 Z3260 127)⟩,⟨⟨(R u70 Z711 70),(R (R Z5077 u32 32) u96 96),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R Z1550 u96 96),Z6119,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u113 Z2540 113),(R (R Z7350 u52 52) u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z971 24),(R Z5333 u90 90),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u36 Z2035 36),(R Z6562 u118 118),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2971,(R (R (R Z7685 u52 52) u116 116) u118 118),Z2971,Z2971⟩⟩,⟨⟨(R u102 (R u70 Z293 70) 102),(R (R Z4472 u32 32) u96 96),(R u102 (R u70 Z293 70) 102),(R u102 (R u70 Z293 70) 102)⟩,⟨(R Z1180 u88 88),(R Z5562 u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2176 108),(R (R Z6845 u52 52) u116 116),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u127 Z3165 127),Z7819,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4798,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1392,Z5828,Z1392,Z1392⟩,⟨(R u102 Z2385 102),Z7195,(R u102 Z2385 102),(R u102 Z2385 102)⟩,(R Z3316 u96 96)⟩,⟨⟨(R u79 Z743 79),(R (R Z5146 u32 32) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6174,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2633 113),(R Z7432 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3951,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1019 u88 88) u116 116),Z5392,(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨(R u102 Z2071 102),(R (R Z6642 u52 52) u116 116),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z3008,(R Z7710 u118 118),Z3008,Z3008⟩⟩,⟨⟨Z353,(R (R Z4540 u32 32) u96 96),Z353,Z353⟩,⟨Z1236,(R (R Z5605 u32 32) u96 96),Z1236,Z1236⟩,⟨Z2241,Z7049,Z2241,Z2241⟩,⟨Z3209,(R (R (R Z7852 u52 52) u116 116) u118 118),Z3209,Z3209⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R (R Z4856 u32 32) u96 96),(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨Z1470,Z5854,Z1470,Z1470⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7236 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3454⟩,⟨⟨(R u15 Z767 15),Z5201,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1814 u100 100),Z6298,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2764,(R (R (R Z7486 u52 52) u116 116) u118 118),Z2764,Z2764⟩,Z3703⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4146 u32 32) u96 96),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1064,Z5416,Z1064,Z1064⟩,⟨Z2119,(R (R (R Z6704 u52 52) u116 116) u118 118),Z2119,Z2119⟩,⟨(R u127 Z3051 127),(R (R Z7738 u52 52) u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4658,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1293,(R (R Z5730 u32 32) u96 96),Z1293,Z1293⟩,⟨Z2318,Z7114,Z2318,Z2318⟩,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z660 79),Z4897,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1508,Z5907,Z1508,Z1508⟩,⟨(R u49 Z2518 49),(R Z7276 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3536⟩,⟨⟨Z875,(R (R Z5247 u32 32) u96 96),Z875,Z875⟩,⟨(R u102 Z1900 102),(R (R Z6439 u52 52) u116 116),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2847 127),Z7604,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z949,Z5307,Z949,Z949⟩,⟨Z2009,(R Z6526 u118 118),Z2009,Z2009⟩,⟨Z2935,(R (R Z7657 u52 52) u116 116),Z2935,Z2935⟩⟩,⟨⟨(R u102 (R u70 Z277 70) 102),(R (R (R Z4378 u32 32) u90 90) u96 96),(R u102 (R u70 Z277 70) 102),(R u102 (R u70 Z277 70) 102)⟩,⟨(R u70 Z1119 70),(R (R (R Z5510 u32 32) u90 90) u96 96),(R u70 Z1119 70),(R u70 Z1119 70)⟩,⟨Z2156,Z6808,Z2156,Z2156⟩,⟨Z3124,Z7783,Z3124,Z3124⟩⟩,⟨⟨(R u76 Z489 76),(R Z4770 u90 90),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1343,(R (R Z5750 u32 32) u96 96),Z1343,Z1343⟩,⟨Z2367,(R (R Z7167 u52 52) u116 116),Z2367,Z2367⟩,(R u63 Z3265 63)⟩,⟨⟨(R u70 Z717 70),Z5099,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6134,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2548 49),(R Z7360 u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3598⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3875,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z976 24),(R Z5339 u90 90),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2039,(R (R Z6590 u52 52) u116 116),Z2039,Z2039⟩,⟨Z2979,Z7690,Z2979,Z2979⟩⟩,⟨⟨(R u15 Z309 15),Z4494,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1186 24),(R Z5571 u90 90),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2182,(R (R Z6866 u52 52) u116 116),Z2182,Z2182⟩,⟨Z3182,(R Z7828 u118 118),Z3182,Z3182⟩⟩,⟨⟨(R u76 Z594 76),(R (R (R Z4815 u32 32) u90 90) u96 96),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1398,Z5836,Z1398,Z1398⟩,⟨Z2390,Z7216,Z2390,Z2390⟩,Z3325⟩,⟨⟨(R u79 Z747 79),Z5177,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1757 102),Z6218,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2645 u116 116),Z7443,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4006 u32 32) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1023,Z5398,Z1023,Z1023⟩,⟨Z2083,(R (R Z6662 u52 52) u116 116),Z2083,Z2083⟩,⟨(R Z3015 u90 90),Z7717,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R Z375 u6 6),(R (R Z4548 u32 32) u96 96),(R Z375 u6 6),(R Z375 u6 6)⟩,⟨Z1274,(R (R Z5655 u32 32) u96 96),Z1274,Z1274⟩,⟨(R u108 Z2274 108),(R (R Z7065 u52 52) u116 116),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3216⟩,⟨⟨Z618,Z4879,Z618,Z618⟩,⟨Z1480,Z5859,Z1480,Z1480⟩,⟨(R Z2475 u44 44),Z7247,(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3465⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z5211 u32 32) u96 96),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u36 Z1822 36),Z6318,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2777 u38 38),Z7574,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3716⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4166,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1072,(R (R (R Z5420 u32 32) u90 90) u96 96),Z1072,Z1072⟩,⟨Z2128,(R (R Z6708 u52 52) u116 116),Z2128,Z2128⟩,⟨(R u127 Z3062 127),Z7747,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4678,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1297,(R (R Z5734 u32 32) u96 96),Z1297,Z1297⟩,⟨Z2340,Z7127,Z2340,Z2340⟩,(R u127 Z3248 127)⟩,⟨⟨(R Z692 u6 6),Z4901,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z1518,(R (R Z5942 u52 52) u116 116),Z1518,Z1518⟩,⟨(R u113 Z2527 113),(R (R Z7287 u52 52) u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3547⟩,⟨⟨Z888,(R (R Z5261 u32 32) u96 96),Z888,Z888⟩,⟨Z1923,Z6455,Z1923,Z1923⟩,⟨Z2855,(R (R Z7627 u52 52) u116 116),Z2855,Z2855⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3847,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z953,Z5314,Z953,Z953⟩,⟨Z2016,Z6539,Z2016,Z2016⟩,⟨(R u113 Z2947 113),Z7667,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u70 Z284 70),Z4422,(R u70 Z284 70),(R u70 Z284 70)⟩,⟨Z1155,(R (R (R Z5534 u32 32) u90 90) u96 96),Z1155,Z1155⟩,⟨(R u108 Z2165 108),Z6825,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u63 Z3140 63),(R Z7792 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z510 u90 90),Z4781,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1369,Z5818,Z1369,Z1369⟩,⟨Z2377,(R (R Z7171 u52 52) u116 116),Z2377,Z2377⟩,(R u63 Z3270 63)⟩,⟨⟨(R u15 Z728 15),(R (R Z5116 u32 32) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1659,Z6154,Z1659,Z1659⟩,⟨(R u113 Z2575 113),(R Z7381 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3881,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z984,(R (R Z5365 u32 32) u96 96),Z984,Z984⟩,⟨(R u36 Z2049 36),Z6615,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2989,Z7696,Z2989,Z2989⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4524 u32 32) u96 96),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u24 Z1194 24),(R Z5580 u90 90),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R Z2210 u44 44),(R (R Z6882 u52 52) u116 116),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3194,(R Z7832 u118 118),Z3194,Z3194⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R (R Z4827 u32 32) u96 96),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨(R u76 Z1428 76),Z5842,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u102 Z2394 102),Z7223,(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3395⟩,⟨⟨(R u79 Z751 79),Z5183,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z1771 36),(R (R Z6224 u52 52) u116 116),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u49 Z2707 49),Z7457,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4022,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1046,Z5405,Z1046,Z1046⟩,⟨Z2104,(R Z6667 u118 118),Z2104,Z2104⟩,⟨(R u63 Z3019 63),(R (R Z7727 u52 52) u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u70 Z392 70),Z4626,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R Z1283 u90 90),(R (R Z5659 u32 32) u96 96),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z7097,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,(R Z3225 u118 118)⟩,⟨⟨(R u79 Z645 79),Z4885,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1495,Z5865,Z1495,Z1495⟩,⟨(R Z2479 u44 44),(R Z7255 u118 118),(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3493⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5224 u32 32) u90 90) u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R Z6340 u52 52) u116 116),(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,⟨(R u63 Z2814 63),Z7578,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3722⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4202,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u24 Z1077 24),(R (R Z5443 u32 32) u96 96),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2134,Z6738,Z2134,Z2134⟩,⟨Z3075,(R (R Z7756 u52 52) u116 116),Z3075,Z3075⟩⟩,⟨⟨(R u65 Z452 65),Z4694,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1301,(R (R Z5738 u32 32) u96 96),Z1301,Z1301⟩,⟨Z2345,Z7138,Z2345,Z2345⟩,(R u127 Z3252 127)⟩,⟨⟨(R Z696 u6 6),Z5061,(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1525,(R (R Z6017 u52 52) u116 116),Z1525,Z1525⟩,⟨(R u113 Z2531 113),(R Z7292 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3563⟩,⟨⟨Z906,(R (R Z5265 u32 32) u96 96),Z906,Z906⟩,⟨(R u102 Z1955 102),(R (R Z6483 u52 52) u116 116),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u24 Z2875 24),Z7633,(R u24 Z2875 24),(R u24 Z2875 24)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3860,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z966,Z5326,Z966,Z966⟩,⟨Z2027,Z6555,Z2027,Z2027⟩,⟨(R u113 Z2956 113),(R (R Z7675 u52 52) u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u102 (R u70 Z289 70) 102),Z4442,(R u102 (R u70 Z289 70) 102),(R u102 (R u70 Z289 70) 102)⟩,⟨Z1174,(R (R (R Z5538 u32 32) u90 90) u96 96),Z1174,Z1174⟩,⟨Z2171,Z6832,Z2171,Z2171⟩,⟨(R u127 Z3154 127),(R (R Z7800 u52 52) u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4793,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1382,Z5824,Z1382,Z1382⟩,⟨Z2381,(R (R Z7185 u52 52) u116 116),Z2381,Z2381⟩,(R u127 Z3293 127)⟩,⟨⟨(R u15 Z734 15),(R (R Z5142 u32 32) u96 96),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6160 u52 52) u116 116),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2594,Z7411,Z2594,Z2594⟩,Z3641⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3885,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1004,(R (R Z5369 u32 32) u96 96),Z1004,Z1004⟩,⟨(R u102 Z2060 102),(R Z6623 u118 118),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z2997,(R Z7703 u118 118),Z2997,Z2997⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4532 u32 32) u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R u24 Z1203 24) u32 32),(R (R Z5600 u32 32) u96 96),(R (R u24 Z1203 24) u32 32),(R (R u24 Z1203 24) u32 32)⟩,⟨(R u108 Z2218 108),Z7043,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3198,(R (R Z7841 u52 52) u116 116),Z3198,Z3198⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z4852 u32 32) u96 96),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R (R Z1442 u90 90) u96 96),Z5847,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7228,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3418⟩,⟨⟨(R u79 Z755 79),Z5189,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1809,(R (R Z6282 u52 52) u116 116),Z1809,Z1809⟩,⟨(R u113 Z2743 113),Z7467,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4038,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1053,Z5411,Z1053,Z1053⟩,⟨Z2110,(R Z6695 u118 118),Z2110,Z2110⟩,⟨(R u63 Z3037 63),(R (R Z7731 u52 52) u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4638,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1289,(R (R Z5725 u32 32) u96 96),Z1289,Z1289⟩,⟨Z2295,Z7106,Z2295,Z2295⟩,(R Z3229 u118 118)⟩,⟨⟨(R u79 Z656 79),Z4890,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1500,Z5872,Z1500,Z1500⟩,⟨Z2504,(R (R Z7269 u52 52) u116 116),Z2504,Z2504⟩,Z3500⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5232 u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1894 u38 38),Z6406,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2837 127),Z7587,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3739⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),(R (R Z4270 u32 32) u96 96),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1085,(R (R Z5459 u32 32) u96 96),Z1085,Z1085⟩,⟨Z2142,Z6754,Z2142,Z2142⟩,⟨(R (R Z3096 u44 44) u52 52),(R (R (R Z7766 u52 52) u116 116) u118 118),(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨Z476,Z4718,Z476,Z476⟩,⟨Z1305,(R (R Z5742 u32 32) u96 96),Z1305,Z1305⟩,⟨Z2351,(R Z7143 u118 118),Z2351,Z2351⟩,(R u127 Z3256 127)⟩,⟨⟨(R u70 Z705 70),Z5069,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1546,Z6026,Z1546,Z1546⟩,⟨(R u113 Z2535 113),(R (R Z7340 u52 52) u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3575⟩,⟨⟨(R Z914 u90 90),Z5288,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u102 (R u70 Z1965 70) 102),Z6490,(R u102 (R u70 Z1965 70) 102),(R u102 (R u70 Z1965 70) 102)⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),(R Z7641 u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩,Z3774⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32260 ok32260)
