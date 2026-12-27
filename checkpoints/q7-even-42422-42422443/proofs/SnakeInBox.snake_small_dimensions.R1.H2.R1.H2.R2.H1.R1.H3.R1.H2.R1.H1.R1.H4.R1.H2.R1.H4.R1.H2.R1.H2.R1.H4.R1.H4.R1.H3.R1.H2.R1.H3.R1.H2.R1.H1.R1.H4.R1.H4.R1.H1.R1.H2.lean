import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s22026 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 119856431841332) (lf 155659) (lf 155659)) (node (lf 93696104730989123407855638) (lf 1080987069293920352) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555767837) (lf 6789149493632830849036) (lf 53332555767837) (lf 53332555767837)) (lf 9298289549712696230074)) (node (node (lf 10403094675) (lf 9297933718055750565916) (lf 10403094675) (lf 10403094675)) (node (lf 68723839311901) (lf 1004396185324437524) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443613413) (lf 891794094777925652) (lf 16443613413) (lf 16443613413)) (lf 17249018049)) (node (node (lf 270351) (lf 8265006130714777223212) (lf 270351) (lf 270351)) (node (lf 12175328519692063694914) (lf 122607492366386) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 9298240007368016167084) (lf 8707746001783609655338) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3293509)) (node (node (lf 1053944579064430763) (lf 1135030259721961524) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1089988771729391762) (lf 990900776048754758) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 138555110105330) (lf 1044956066809086012) (lf 138555110105330) (lf 138555110105330)) (lf 3391869))) (node (node (node (lf 11208351879) (lf 1008908580776837178) (lf 11208351879) (lf 11208351879)) (node (lf 4362543159) (lf 1008926169741606996) (lf 4362543159) (lf 4362543159)) (node (lf 139103322218653) (lf 8117396131735627300876) (lf 139103322218653) (lf 139103322218653)) (lf 139104664527069)) (node (node (lf 10470203538) (lf 9150422815860589019164) (lf 10470203538) (lf 10470203538)) (node (lf 11806208975238779568160) (lf 122610043224084) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040911015) (lf 7748542319452104507412) (lf 16040911015) (lf 16040911015)) (lf 3293453)) (node (node (lf 1826971) (lf 8265123224305089069100) (lf 1826971) (lf 1826971)) (node (lf 15906463885) (lf 1004418177973239864) (lf 15906463885) (lf 15906463885)) (node (lf 1974385) (lf 1062968271261499442) (lf 1974385) (lf 1974385)) (lf 3277139)) (node (node (lf 1433647) (lf 8265006138411358617658) (lf 1433647) (lf 1433647)) (node (lf 12618104422856248672326) (lf 1044957722653294666) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16577781975) (lf 9003002007648207601732) (lf 16577781975) (lf 16577781975)) (lf 13086916660))) (node (node (node (lf 13624500363) (lf 136352864796792) (lf 13624500363) (lf 13624500363)) (node (lf 136352328261814) (lf 747674510333100044) (lf 136352328261814) (lf 136352328261814)) (node (lf 12987084341976450695200) (lf 9003074034455920082956) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 115457138689183988937637950)) (node (node (lf 1269787) (lf 927827290783072284) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 882810541465698342) (lf 1613893) (lf 1613893)) (node (lf 1117024664621465828) (lf 8560054953404329705510) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3244331)) (node (node (lf 15101075617) (lf 837769590141796404) (lf 15101075617) (lf 15101075617)) (node (lf 16040714439) (lf 14496292924) (lf 16040714439) (lf 16040714439)) (node (lf 1974505) (lf 9002893914660080746552) (lf 1974505) (lf 1974505)) (lf 3408225)) (node (node (lf 12953428113) (lf 1008916280579457088) (lf 12953428113) (lf 12953428113)) (node (lf 1117015867454570696) (lf 127557845901416) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 136905775325369) (lf 1080949682140479516))) (node (node (node (lf 5301723147) (lf 1080987065535823968) (lf 5301723147) (lf 5301723147)) (node (lf 1126004372998013082) (lf 1004418175020449804) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1876163) (lf 801722101559345172) (lf 1876163) (lf 1876163)) (lf 8658067577)) (node (node (lf 33537050976269) (lf 8855220876281263800364) (lf 33537050976269) (lf 33537050976269)) (node (lf 7896134315035445444742) (lf 860288695306485802) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16846250187) (lf 972886382303821862) (lf 16846250187) (lf 16846250187)) (lf 3359035)) (node (node (lf 126456052433063) (lf 1116998268757737524) (lf 126456052433063) (lf 126456052433063)) (node (lf 1974417) (lf 1004418178778546244) (lf 1974417) (lf 1974417)) (node (lf 16846315699) (lf 891820483057057852) (lf 16846315699) (lf 16846315699)) (lf 3375473)) (node (node (lf 133053122240658) (lf 113263120121934) (lf 133053122240658) (lf 133053122240658)) (node (lf 138003407855819) (lf 1062977070374420584) (lf 138003407855819) (lf 138003407855819)) (lf 9445854496202495295672) (lf 864786795630952494)))) (node (node (node (node (lf 1138821) (lf 138548129792052) (lf 1138821) (lf 1138821)) (node (lf 135802102669491) (lf 1135039060915486832) (lf 135802102669491) (lf 135802102669491)) (node (lf 12839366271999406669852) (lf 972868788372684812) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 70926889558125)) (node (node (lf 14161207443) (lf 864776894657495068) (lf 14161207443) (lf 14161207443)) (node (lf 68723570745373) (lf 81370236289044) (lf 68723570745373) (lf 68723570745373)) (node (lf 1876165) (lf 1044916484390223892) (lf 1876165) (lf 1876165)) (lf 3162371)) (node (node (lf 778267) (lf 981894681473007660) (lf 778267) (lf 778267)) (node (lf 14698537163) (lf 1004418177570586674) (lf 14698537163) (lf 14698537163)) (node (lf 7584211023) (lf 828760191998033970) (lf 7584211023) (lf 7584211023)) (lf 3227975)) (node (node (lf 1417261) (lf 8265006136212335362102) (lf 1417261) (lf 1417261)) (node (lf 64327672045651) (lf 1062972120894373958) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147507) (lf 1099008059235991612) (lf 8121147507) (lf 8121147507)) (lf 3359103))) (node (node (node (lf 13356032135) (lf 927847086018904128) (lf 13356032135) (lf 13356032135)) (node (lf 8120639543) (lf 1135043453861691476) (lf 8120639543) (lf 8120639543)) (node (lf 794719) (lf 1044912086343712780) (lf 794719) (lf 794719)) (lf 1153060609606910172)) (node (node (lf 1237015) (lf 864776895999770652) (lf 1237015) (lf 1237015)) (node (lf 11806492703664705568800) (lf 1044916484390510612) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 9076870068535266164902) (lf 8117513229723985657876) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375385)) (node (node (lf 8191210140627507527822) (lf 9298167914032467279916) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1941725) (lf 1044940129259290680) (lf 1941725) (lf 1941725)) (node (lf 1657395039200723052) (lf 9003074055346641010738) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3408215)) (node (node (lf 11745452199) (lf 1008916280176803898) (lf 11745452199) (lf 11745452199)) (node (lf 135804250415315) (lf 1099000918181838922) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528440393833) (lf 990910678565617734) (lf 66528440393833) (lf 66528440393833)) (lf 774704907478728732))) (node (node (node (lf 147337511018506) (lf 1080977169931173966) (lf 147337511018506) (lf 147337511018506)) (node (lf 1531963) (lf 1004400582834143244) (lf 1531963) (lf 1531963)) (node (lf 17248821465) (lf 7231871355800711905300) (lf 17248821465) (lf 17248821465)) (lf 2105567)) (node (node (lf 6107127827) (lf 981870486714220572) (lf 6107127827) (lf 6107127827)) (node (lf 1459221260487139394) (lf 1004413778718703654) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1117024664621449416) (lf 828753594928267302) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3440943)) (node (node (lf 417827) (lf 1008906378532012084) (lf 417827) (lf 417827)) (node (lf 1695945) (lf 127550328660028) (lf 1695945) (lf 1695945)) (node (lf 7852679219) (lf 8117513249515194957880) (lf 7852679219) (lf 7852679219)) (lf 3514795)) (node (node (lf 131953073684624) (lf 8265069192104676802624) (lf 131953073684624) (lf 131953073684624)) (node (lf 1117015867454570696) (lf 129757339123820) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 136905641238745) (lf 864785696119324716))) (node (node (node (lf 11745222795) (lf 1135039057157390448) (lf 11745222795) (lf 11745222795)) (node (lf 68723839311931) (lf 990868890211549196) (lf 68723839311931) (lf 68723839311931)) (node (lf 1089999768121016514) (lf 8560090972305744085012) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 8658034801)) (node (node (lf 85837127663781805736280084) (lf 109962705928236) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 13490512069) (lf 1004410480452206634) (lf 13490512069) (lf 13490512069)) (node (lf 1941613) (lf 8707908129171172032550) (lf 1941613) (lf 1941613)) (lf 3178813)) (node (node (lf 466983) (lf 123158724870196) (lf 466983) (lf 466983)) (node (lf 50033618231379) (lf 1004423676336767044) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727329415221) (lf 1044942872669356092) (lf 68727329415221) (lf 68727329415221)) (lf 3506545)) (node (node (lf 31339638579221) (lf 1117005970708299854) (lf 31339638579221) (lf 31339638579221)) (node (lf 9224371956933029675210) (lf 1099008059235991647) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 8389615675) (lf 963865987433283630)))) (node (node (node (node (lf 1204359) (lf 981884783989309494) (lf 1204359) (lf 1204359)) (node (lf 135801968418983) (lf 1135020364117213262) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101305051) (lf 972870987395973132) (lf 15101305051) (lf 15101305051)) (lf 68726792364093)) (node (node (lf 1220629) (lf 981870486713958428) (lf 1220629) (lf 1220629)) (node (lf 516155) (lf 891794096455729172) (lf 516155) (lf 516155)) (node (lf 7449927719) (lf 7453367392674450538516) (lf 7449927719) (lf 7449927719)) (lf 3227907)) (node (node (lf 1319067) (lf 8855364991469339918380) (lf 1319067) (lf 1319067)) (node (lf 1663173) (lf 1044957721042681906) (lf 1663173) (lf 1663173)) (node (lf 16175194347) (lf 118759201669170) (lf 16175194347) (lf 16175194347)) (lf 3195211)) (node (node (lf 59927477723149) (lf 109963377279030) (lf 59927477723149) (lf 59927477723149)) (node (lf 64327135158293) (lf 1004418179181199434) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986896983) (lf 8560235113882099269700) (lf 7986896983) (lf 7986896983)) (lf 3539327))) (node (node (node (lf 2885804043) (lf 1008911879311720512) (lf 2885804043) (lf 2885804043)) (node (lf 466997) (lf 9298167939321234718810) (lf 466997) (lf 466997)) (node (lf 1843423) (lf 7748515293456293724172) (lf 1843423) (lf 1843423)) (lf 1056887)) (node (node (lf 12282159251) (lf 9298023790048298139676) (lf 12282159251) (lf 12282159251)) (node (lf 565315) (lf 1099000914557960212) (lf 565315) (lf 565315)) (node (lf 7584161893) (lf 990910675210174484) (lf 7584161893) (lf 7584161893)) (lf 3440925)) (node (node (lf 6509830173) (lf 109962840145966) (lf 6509830173) (lf 6509830173)) (node (lf 15906414733) (lf 107758515421244) (lf 15906414733) (lf 15906414733)) (node (lf 16175194345) (lf 990893079265771576) (lf 16175194345) (lf 16175194345)) (lf 3391835)) (node (node (lf 16040452263) (lf 8265069188806141919290) (lf 16040452263) (lf 16040452263)) (node (lf 8191327264458147414166) (lf 1004423677276291154) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13872496543863466164280) (lf 9003056058540317540434) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 837755302262030364))) (node (node (node (lf 10537246859) (lf 136349106503764) (lf 10537246859) (lf 10537246859)) (node (lf 94905178124558541550600218) (lf 122604942229516) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 876645) (lf 9002758786880050085908) (lf 876645) (lf 876645)) (lf 2056415)) (node (node (lf 12550643867) (lf 1134992876326518812) (lf 12550643867) (lf 12550643867)) (node (lf 1468229558850871362) (lf 1004423674323501094) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 7449960523) (lf 882796790993616934) (lf 7449960523) (lf 7449960523)) (lf 3162419)) (node (node (lf 1867908) (lf 109963645501492) (lf 1867908) (lf 1867908)) (node (lf 15101190345) (lf 129757338239036) (lf 15101190345) (lf 15101190345)) (node (lf 7718199347) (lf 1062968271664152632) (lf 7718199347) (lf 7718199347)) (lf 3228003)) (node (node (lf 32439284441139) (lf 8855401031261475225664) (lf 32439284441139) (lf 32439284441139)) (node (lf 67626206978123) (lf 1044956066809110620) (lf 67626206978123) (lf 67626206978123)) (lf 141303956185273) (lf 981879286431170604))) (node (node (node (lf 1187983) (lf 7084324429206577840156) (lf 1187983) (lf 1187983)) (node (lf 33539064438813) (lf 1044957718492545036) (lf 33539064438813) (lf 33539064438813)) (node (lf 7047258181) (lf 7231952420594004721684) (lf 7047258181) (lf 7047258181)) (lf 8657969217)) (node (node (lf 121506840682645) (lf 1135001672419278892) (lf 121506840682645) (lf 121506840682645)) (node (lf 14564270277) (lf 990885382885965866) (lf 14564270277) (lf 14564270277)) (node (lf 13429734148749317144620) (lf 9002812842170206535722) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3440961)) (node (node (lf 1400875) (lf 1008919572671742004) (lf 1400875) (lf 1400875)) (node (lf 63227757748243) (lf 1062972120760156228) (lf 63227757748243) (lf 63227757748243)) (node (lf 68727329169461) (lf 1044946171204288572) (lf 68727329169461) (lf 68727329169461)) (lf 3309941)) (node (node (lf 64324987412501) (lf 123158724870228) (lf 64324987412501) (lf 64324987412501)) (node (lf 1810525) (lf 6789068428839538032652) (lf 1810525) (lf 1810525)) (lf 16980599019) (lf 1116988374764159022)))) (node (node (node (node (lf 1155205) (lf 109963646206010) (lf 1155205) (lf 1155205)) (node (lf 9076653868811560468630) (lf 8855446074954330406990) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853149) (lf 8707664920497642422284) (lf 14832853149) (lf 14832853149)) (lf 139105067245805)) (node (node (lf 5704687637) (lf 7084369465202851627036) (lf 5704687637) (lf 5704687637)) (node (lf 1564859) (lf 945837291984273428) (lf 1564859) (lf 1564859)) (node (lf 16577798375) (lf 8560172037099036901396) (lf 16577798375) (lf 16577798375)) (lf 3318163)) (node (node (lf 1826977) (lf 1116987273641623596) (lf 1826977) (lf 1826977)) (node (lf 14832722117) (lf 882810542673657912) (lf 14832722117) (lf 14832722117)) (node (lf 16040911055) (lf 8707746006181656166450) (lf 16040911055) (lf 16040911055)) (lf 3359055)) (node (node (lf 15906218155) (lf 1008906378532257846) (lf 15906218155) (lf 15906218155)) (node (lf 64327135043605) (lf 990902975072010314) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130775) (lf 1044953873959944260) (lf 16712130775) (lf 16712130775)) (lf 131951059927075))) (node (node (node (lf 11476770955) (lf 13422952532) (lf 11476770955) (lf 11476770955)) (node (lf 8120705081) (lf 14497079391) (lf 8120705081) (lf 8120705081)) (node (lf 1843297) (lf 990910674673303564) (lf 1843297) (lf 1843297)) (lf 1007727)) (node (node (lf 14429905047) (lf 1008916278163537948) (lf 14429905047) (lf 14429905047)) (node (lf 1614019) (lf 860288695038050342) (lf 1614019) (lf 1614019)) (node (lf 136905372803301) (lf 8707908119275567382548) (lf 136905372803301) (lf 136905372803301)) (lf 3440927)) (node (node (lf 10805813393) (lf 1008916279371497518) (lf 10805813393) (lf 10805813393)) (node (lf 12322920488879339945998) (lf 122609103093820) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175177961) (lf 7748515317645549535288) (lf 16175177961) (lf 16175177961)) (lf 3244381)) (node (node (lf 11745468561) (lf 9298167921729048674362) (lf 11745468561) (lf 11745468561)) (node (lf 123709622509769) (lf 1099000918718709842) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905775554777) (lf 1099008065946943596) (lf 136905775554777) (lf 136905775554777)) (lf 85771571331100))) (node (node (node (lf 10537246853) (lf 1008926172962881626) (lf 10537246853) (lf 10537246853)) (node (lf 138001260044443) (lf 1004411577950584844) (lf 138001260044443) (lf 138001260044443)) (node (lf 106994141370981130044981282) (lf 972870987932844052) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 2023615)) (node (node (lf 14698373275) (lf 9298167905236374257692) (lf 14698373275) (lf 14698373275)) (node (lf 127007486189767) (lf 1062972118746890278) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906726091) (lf 1098969576328626214) (lf 15906726091) (lf 15906726091)) (lf 3359031)) (node (node (lf 6912598055) (lf 927847081589604404) (lf 6912598055) (lf 6912598055)) (node (lf 1974473) (lf 1004411581708681284) (lf 1974473) (lf 1974473)) (node (lf 16443662515) (lf 9003002001051137835064) (lf 16443662515) (lf 16443662515)) (lf 3244397)) (node (node (lf 92487031319405306755432466) (lf 9150593972437638709312) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 121510733439179) (lf 1098999263142862940) (lf 121510733439179) (lf 121510733439179)) (lf 9445854497302812360888) (lf 1135001673762045996))) (node (node (node (lf 3422724115) (lf 7895981168451274506268) (lf 3422724115) (lf 3422724115)) (node (lf 35738221977629) (lf 1099000914021089292) (lf 35738221977629) (lf 35738221977629)) (node (lf 15906709733) (lf 8560117993903508357140) (lf 15906709733) (lf 15906709733)) (lf 17249050849)) (node (node (lf 990879889489084564) (lf 900822191598682156) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1044953874296258756) (lf 1062972119015325738) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 139104396091621) (lf 8707691958588081111082) (lf 139104396091621) (lf 139104396091621)) (lf 3547567)) (node (node (lf 90068884532266470469812234) (lf 138546787287092) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 102158438020455122562727954) (lf 1004413780866187334) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104933028083) (lf 120960775323708) (lf 139104933028083) (lf 139104933028083)) (lf 3449251)) (node (node (lf 64325524299797) (lf 981902379933450326) (lf 64325524299797) (lf 64325524299797)) (node (lf 68725718605909) (lf 972858892767887372) (lf 68725718605909) (lf 68725718605909)) (lf 16846315707) (lf 13422952500))))) (node (node (node (node (node (lf 286739) (lf 123154966773812) (lf 286739) (lf 286739)) (node (lf 93696104730989123407757334) (lf 1117015866312949856) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057693) (lf 747674507984289804) (lf 68725987057693) (lf 68725987057693)) (lf 2072701)) (node (node (lf 12013707411) (lf 7084333436405832597532) (lf 12013707411) (lf 12013707411)) (node (lf 33538661785629) (lf 1004400583371014164) (lf 33538661785629) (lf 33538661785629)) (node (lf 1941733) (lf 909808493555843092) (lf 1941733) (lf 1941733)) (lf 17248952513)) (node (node (lf 778273) (lf 8855301941074556616748) (lf 778273) (lf 778273)) (node (lf 12175256455500754599946) (lf 882803389875388466) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1957999) (lf 1044953872215113770) (lf 1957999) (lf 1957999)) (lf 3342661)) (node (node (lf 1053937981860438154) (lf 900825490804703286) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1089990970752647314) (lf 1004423676470984774) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 136355885498596) (lf 1098999263142838332) (lf 136355885498596) (lf 136355885498596)) (lf 3416479))) (node (node (node (lf 13355835527) (lf 1080966174814896186) (lf 13355835527) (lf 13355835527)) (node (lf 4362543159) (lf 1135026961187029076) (lf 4362543159) (lf 4362543159)) (node (lf 16980353181) (lf 8560117989505461846028) (lf 16980353181) (lf 16980353181)) (lf 9445872513900345131228)) (node (node (lf 10000416900) (lf 9297996768450533867548) (lf 10000416900) (lf 10000416900)) (node (lf 11806492703664705601592) (lf 990873288258060308) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16577781959) (lf 972888580119150612) (lf 16577781959) (lf 16577781959)) (lf 3326221)) (node (node (lf 1237135) (lf 8855419034664868462636) (lf 1237135) (lf 1237135)) (node (lf 1810629) (lf 118760075100216) (lf 1810629) (lf 1810629)) (node (lf 70926084186217) (lf 1098997068280528946) (lf 70926084186217) (lf 70926084186217)) (lf 3391829)) (node (node (lf 11142328850567594852390) (lf 8855301948771138011194) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12618104422856248672278) (lf 1062960569982378058) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577781943) (lf 8707908145663846449220) (lf 16577781943) (lf 16577781943)) (lf 138546787287075))) (node (node (node (lf 1155085) (lf 138551888052348) (lf 1155085) (lf 1155085)) (node (lf 136352328261814) (lf 1004393985764278284) (lf 136352328261814) (lf 136352328261814)) (node (lf 1585337444088922144) (lf 6567788569145960087572) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 2105595)) (node (node (lf 3959660571) (lf 7896134290838605381660) (lf 3959660571) (lf 3959660571)) (node (lf 178126521409602) (lf 882796792805621798) (lf 178126521409602) (lf 178126521409602)) (node (lf 1080992019110461640) (lf 801731997163995174) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3309867)) (node (node (lf 1008911880453062800) (lf 864791188308672564) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 13893165199) (lf 14967046204) (lf 13893165199) (lf 13893165199)) (node (lf 2105585) (lf 972886383511781432) (lf 2105585) (lf 2105585)) (lf 3440993)) (node (node (lf 16174817453) (lf 1080973874617516096) (lf 16174817453) (lf 16174817453)) (node (lf 123159866687688) (lf 127558315868264) (lf 123159866687688) (lf 123159866687688)) (lf 141303956283625) (lf 1116978479159509020))) (node (node (node (lf 5301985295) (lf 1117015862554853472) (lf 5301985295) (lf 5301985295)) (node (lf 35738222026805) (lf 118760074739724) (lf 35738222026805) (lf 35738222026805)) (node (lf 1925351) (lf 7231925398996240449556) (lf 1925351) (lf 1925351)) (lf 8658067569)) (node (node (lf 51129237020685) (lf 819749693805723692) (lf 51129237020685) (lf 51129237020685)) (node (lf 8486430125394151096454) (lf 105014769451050) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846250155) (lf 9002956955159259398182) (lf 16846250155) (lf 16846250155)) (lf 3440955)) (node (node (lf 126455515504774) (lf 1135012667535654964) (lf 126455515504774) (lf 126455515504774)) (node (lf 15101141137) (lf 118760409915460) (lf 15101141137) (lf 15101141137)) (node (lf 16309182643) (lf 945863679390810172) (lf 16309182643) (lf 16309182643)) (lf 3441009)) (node (node (lf 133053390676114) (lf 981897981886939214) (lf 133053390676114) (lf 133053390676114)) (node (lf 120410684874907) (lf 1099005865245966440) (lf 120410684874907) (lf 120410684874907)) (lf 2056315) (lf 109962840899630)))) (node (node (node (node (lf 1204357) (lf 837769595913191478) (lf 1204357) (lf 1204357)) (node (lf 101717107859607) (lf 1135043458961997944) (lf 101717107859607) (lf 101717107859607)) (node (lf 12839492374438441861148) (lf 8560036924712169029644) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 68727329366109)) (node (node (lf 12013756563) (lf 109961632186396) (lf 12013756563) (lf 12013756563)) (node (lf 95509714816837451367415836) (lf 122605479100436) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1892455) (lf 1062930883168141332) (lf 1892455) (lf 1892455)) (lf 3187075)) (node (node (lf 188431) (lf 1008916279237279788) (lf 188431) (lf 188431)) (node (lf 13893197963) (lf 118760075051058) (lf 13893197963) (lf 13893197963)) (node (lf 7584210991) (lf 972878686527619122) (lf 7584210991) (lf 7584210991)) (lf 3293511)) (node (node (lf 33538124898317) (lf 8855301946572114755638) (lf 33538124898317) (lf 33538124898317)) (node (lf 51132995624981) (lf 1098987168514957382) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147495) (lf 972886384317087812) (lf 8121147495) (lf 8121147495)) (lf 3383707))) (node (node (node (lf 1138699) (lf 105562780631104) (lf 1138699) (lf 1138699)) (node (lf 8120639543) (lf 8265123247394833252438) (lf 8120639543) (lf 8120639543)) (node (lf 778331) (lf 1098955282677465100) (lf 778331) (lf 778331)) (lf 1139548161054703836)) (node (node (lf 450583) (lf 8043645193033766928412) (lf 450583) (lf 450583)) (node (lf 12953526433) (lf 1044957719029415956) (lf 12953526433) (lf 12953526433)) (node (lf 1908841) (lf 8560235087493820203028) (lf 1908841) (lf 1908841)) (lf 3424537)) (node (node (lf 1318945) (lf 9150666019036560490540) (lf 1318945) (lf 1318945)) (node (lf 1810573) (lf 1044957721445335096) (lf 1810573) (lf 1810573)) (node (lf 1657395039200723048) (lf 882806686598266936) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3424599)) (node (node (lf 11745452175) (lf 1080973874214862906) (lf 11745452175) (lf 11745452175)) (node (lf 119311441748119) (lf 118761350226002) (lf 119311441748119) (lf 119311441748119)) (node (lf 70926621122665) (lf 1044953874094161990) (lf 70926621122665) (lf 70926621122665)) (lf 783712106733486108))) (node (node (node (lf 1206988891270258698) (lf 119856431841364) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 33539064487979) (lf 860288693293219852) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101272225) (lf 7748380189865518874644) (lf 15101272225) (lf 15101272225)) (lf 2105535)) (node (node (lf 6107389979) (lf 1008892084881096732) (lf 6107389979) (lf 6107389979)) (node (lf 1026930679425286276) (lf 1004418176765280294) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1925227) (lf 7231952430489609371686) (lf 1925227) (lf 1925227)) (lf 3457327)) (node (node (lf 1409156) (lf 1080963973643681844) (lf 1409156) (lf 1409156)) (node (lf 1843407) (lf 127556167467068) (lf 1843407) (lf 1843407)) (node (lf 7986896979) (lf 9002956965054864048184) (lf 7986896979) (lf 7986896979)) (lf 3539297)) (node (node (lf 131954281660560) (lf 1008911876090396736) (lf 131954281660560) (lf 131954281660560)) (node (lf 136354476007624) (lf 134154915668084) (lf 136354476007624) (lf 136354476007624)) (lf 136905641238713) (lf 109962706681900))) (node (node (node (lf 11745222791) (lf 774704901304713244) (lf 11745222791) (lf 11745222791)) (node (lf 33539064504365) (lf 1004423672578670604) (lf 33539064504365) (lf 33539064504365)) (node (lf 1876069) (lf 8707664924895688933396) (lf 1876069) (lf 1876069)) (lf 8658034785)) (node (node (lf 86322065875085) (lf 94563637559340) (lf 86322065875085) (lf 86322065875085)) (node (lf 14564270279) (lf 1004413778987139114) (lf 14564270279) (lf 14564270279)) (node (lf 68727060930667) (lf 9003074048749571244070) (lf 68727060930667) (lf 68727060930667)) (lf 3350935)) (node (node (lf 860199) (lf 131954818023476) (lf 860199) (lf 860199)) (node (lf 47834460741651) (lf 1044942872669577284) (lf 47834460741651) (lf 47834460741651)) (node (lf 68727597867093) (lf 1062957271447273532) (lf 68727597867093) (lf 68727597867093)) (lf 3539313)) (node (node (lf 64325255864371) (lf 1135020369217814606) (lf 64325255864371) (lf 64325255864371)) (node (lf 9224371956933029675162) (lf 1099008066416705644) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 8255332411) (lf 981880385942798382)))) (node (node (node (node (lf 1204363) (lf 1008906381753581622) (lf 1204363) (lf 1204363)) (node (lf 9076653869361651925158) (lf 8043744299713359953998) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103322218715) (lf 8560054939110678544396) (lf 139103322218715) (lf 139103322218715)) (lf 114852675792889672658419772)) (node (node (lf 1946329107) (lf 1008892084880834588) (lf 1946329107) (lf 1946329107)) (node (lf 516151) (lf 1004411578487455764) (lf 516151) (lf 516151)) (node (lf 7986798663) (lf 7748515297854340235284) (lf 7986798663) (lf 7986798663)) (lf 3252619)) (node (node (lf 1319063) (lf 981879282807242796) (lf 1319063) (lf 1319063)) (node (lf 1810635) (lf 1062972119552196658) (lf 1810635) (lf 1810635)) (node (lf 16175194343) (lf 1044932977064640562) (lf 16175194343) (lf 16175194343)) (lf 3244363)) (node (node (lf 1417387) (lf 1008916279908368438) (lf 1417387) (lf 1417387)) (node (lf 64327672045637) (lf 118760813355082) (lf 64327672045637) (lf 64327672045637)) (node (lf 7986667575) (lf 8707809066472044118084) (lf 7986667575) (lf 7986667575)) (lf 9664102435))) (node (node (node (lf 5033517067) (lf 1080969473349779520) (lf 5033517067) (lf 5033517067)) (node (lf 8120639541) (lf 9150666047623862812768) (lf 8120639541) (lf 8120639541)) (node (lf 1827035) (lf 8707745985290935238668) (lf 1827035) (lf 1827035)) (lf 1056879)) (node (node (lf 14429642899) (lf 927851484870721564) (lf 14429642899) (lf 14429642899)) (node (lf 581699) (lf 860280998456541222) (lf 581699) (lf 581699)) (node (lf 8121098345) (lf 1062968269248233492) (lf 8121098345) (lf 8121098345)) (lf 3490077)) (node (node (lf 532513) (lf 927837185984856110) (lf 532513) (lf 532513)) (node (lf 15906611341) (lf 122608700391484) (lf 15906611341) (lf 15906611341)) (node (lf 16175194345) (lf 1044936275599523896) (lf 16175194345) (lf 16175194345)) (lf 3440987)) (node (node (lf 131403384971431) (lf 1008908577555513402) (lf 131403384971431) (lf 131403384971431)) (node (lf 9076798002144061571222) (lf 1044957723190165586) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13872528070710259417144) (lf 1098999269853921372) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 864776900026302492))) (node (node (node (lf 95118293082253) (lf 138548129792084) (lf 95118293082253) (lf 95118293082253)) (node (lf 102816351084699) (lf 882782499154460684) (lf 102816351084699) (lf 102816351084699)) (node (lf 876647) (lf 6789167512429386874900) (lf 876647) (lf 876647)) (lf 2056383)) (node (node (lf 14698127515) (lf 8265123215508996046876) (lf 14698127515) (lf 14698127515)) (node (lf 1468229559387742274) (lf 1044940128051331110) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 7181262891) (lf 118758396362790) (lf 7181262891) (lf 7181262891)) (lf 3227955)) (node (node (lf 15302230148) (lf 1008908577555300404) (lf 15302230148) (lf 15302230148)) (node (lf 16174932169) (lf 134148203995196) (lf 16174932169) (lf 16174932169)) (node (lf 16577896691) (lf 1098997068683182136) (lf 16577896691) (lf 16577896691)) (lf 3309923)) (node (node (lf 63225878437907) (lf 8855419045659984740416) (lf 63225878437907) (lf 63225878437907)) (node (lf 67626072694859) (lf 1044957723861254236) (lf 67626072694859) (lf 67626072694859)) (lf 141303956054201) (lf 1008900884195442732))) (node (node (node (lf 1187981) (lf 900814493943431196) (lf 1187981) (lf 1187981)) (node (lf 68723570860077) (lf 1062926485121916940) (lf 68723570860077) (lf 68723570860077)) (node (lf 7852630117) (lf 7748461254658811691028) (lf 7852630117) (lf 7852630117)) (lf 8657838145)) (node (node (lf 121506572181645) (lf 900819992575393836) (lf 121506572181645) (lf 121506572181645)) (node (lf 15638012101) (lf 1004423674591936554) (lf 15638012101) (lf 15638012101)) (node (lf 13429788191944845590572) (lf 828755793951522858) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3473729)) (node (node (lf 32438747504683) (lf 119852807913524) (lf 32438747504683) (lf 32438747504683)) (node (lf 102158438020456222141603906) (lf 1098986069003329604) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 112434676557187077582389332) (lf 990907372917112892) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3252619)) (node (node (lf 33538930286613) (lf 131954818023508) (lf 33538930286613) (lf 33538930286613)) (node (lf 53332555817045) (lf 666609714691473420) (lf 53332555817045) (lf 53332555817045)) (lf 16980599003) (lf 1135002773273673774)))) (node (node (node (node (lf 1220741) (lf 927843787484020794) (lf 1220741) (lf 1220741)) (node (lf 1515577) (lf 9150593980134220103758) (lf 1515577) (lf 1515577)) (node (lf 139103053766813) (lf 9002812825677532119052) (lf 139103053766813) (lf 139103053766813)) (lf 139105067245789)) (node (node (lf 46732801187861) (lf 7084387479601361141788) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564855) (lf 1004418175557320724) (lf 1564855) (lf 1564855)) (node (lf 15638257863) (lf 8707745989688981749780) (lf 15638257863) (lf 15638257863)) (lf 3326211)) (node (node (lf 1269911) (lf 1135001672419541036) (lf 1269911) (lf 1269911)) (node (lf 15906463941) (lf 882806688410271800) (lf 15906463941) (lf 15906463941)) (node (lf 16040911023) (lf 9002893911361545863218) (lf 16040911023) (lf 16040911023)) (lf 3457359)) (node (node (lf 1417357) (lf 9298167919530025418806) (lf 1417357) (lf 1417357)) (node (lf 12544308438262509879364) (lf 1004423676739420234) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16712130743) (lf 1062968272469459012) (lf 16712130743) (lf 16712130743)) (lf 131951059927107))) (node (node (node (lf 13624254603) (lf 119860190380122) (lf 13624254603) (lf 13624254603)) (node (lf 991289) (lf 127558314950719) (lf 991289) (lf 991289)) (node (lf 1585337444088922204) (lf 1044953870201847820) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 1007711)) (node (node (lf 963870385950048390) (lf 1080973872201596956) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1630403) (lf 1004403883113906214) (lf 1630403) (lf 1630403)) (node (lf 136904835899593) (lf 9003056024455457079316) (lf 136904835899593) (lf 136904835899593)) (lf 3522847)) (node (node (lf 12953329821) (lf 1080973873409556526) (lf 12953329821) (lf 12953329821)) (node (lf 12322920488879339913230) (lf 115455096930364) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1974509) (lf 972885284000137272) (lf 1974509) (lf 1974509)) (lf 3277149)) (node (node (lf 16174669997) (lf 9298276008120105762874) (lf 16174669997) (lf 16174669997)) (node (lf 136904298930391) (lf 120960776134748) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905775554745) (lf 9003074085033454960744) (lf 136905775554745) (lf 136905775554745)) (lf 963856091828633628))) (node (node (node (lf 11611119757) (lf 1080983767000940634) (lf 11611119757) (lf 11611119757)) (node (lf 855786745484361882) (lf 909804096918732812) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1892581) (lf 8707628896098669903892) (lf 1892581) (lf 1892581)) (lf 1958111)) (node (node (lf 8043618171440365453450) (lf 9298275991627431346204) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 127008023060679) (lf 1098983323579875366) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906726059) (lf 7748515307749944885286) (lf 15906726059) (lf 15906726059)) (lf 3424567)) (node (node (lf 100617059360903) (lf 105558753935412) (lf 100617059360903) (lf 100617059360903)) (node (lf 1646737) (lf 909834883244310596) (lf 1646737) (lf 1646737)) (node (lf 16577880275) (lf 8707908139066776682552) (lf 16577880275) (lf 16577880275)) (lf 3260781)) (node (node (lf 133603213598867) (lf 9298167925027583557696) (lf 133603213598867) (lf 133603213598867)) (node (lf 138003542139091) (lf 1099000919389798492) (lf 138003542139091) (lf 138003542139091)) (lf 9445854497302812229816) (lf 95667175718958))) (node (node (node (lf 5570207763) (lf 8264916049926136627228) (lf 5570207763) (lf 5570207763)) (node (lf 68723839311925) (lf 860278798225293332) (lf 68723839311925) (lf 68723839311925)) (node (lf 16443580645) (lf 8707691946493453205524) (lf 16443580645) (lf 16443580645)) (lf 17249050817)) (node (node (lf 990879889489084556) (lf 8855274919476792344620) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1663051) (lf 1098983323848310826) (lf 1663051) (lf 1663051)) (node (lf 16980517101) (lf 9002839863767970807850) (lf 16980517101) (lf 16980517101)) (lf 3178821)) (node (node (lf 102816082665643) (lf 1008926169741606964) (lf 102816082665643) (lf 102816082665643)) (node (lf 133605092909203) (lf 1004418178912763974) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104933028069) (lf 127557845188668) (lf 139104933028069) (lf 139104933028069)) (lf 3506553)) (node (node (lf 11363716799950966136852) (lf 1008923977697722454) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 51133398294557) (lf 8707529812508821061644) (lf 51133398294557) (lf 51133398294557)) (lf 16846250203) (lf 113259361976372))))) (node (node (node (node (node (lf 1161964990027153418) (lf 131951059927092) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 101717107957927) (lf 1135030264822464608) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718556701) (lf 7231871351402665394188) (lf 68725718556701) (lf 68725718556701)) (lf 68727732084845)) (node (node (lf 14161191059) (lf 819740897712701468) (lf 14161191059) (lf 14161191059)) (node (lf 68723570810925) (lf 1004403881905946644) (lf 68723570810925) (lf 68723570810925)) (node (lf 16443547845) (lf 118757188403220) (lf 16443547845) (lf 16443547845)) (lf 17248821441)) (node (node (lf 221207) (lf 9298023798844391161900) (lf 221207) (lf 221207)) (node (lf 12175328513094792527882) (lf 1004410480989077554) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584211051) (lf 1062968270724628522) (lf 7584211051) (lf 7584211051)) (lf 3162439)) (node (node (lf 1053944578930204810) (lf 864791189650931766) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 8929206034056095482002) (lf 1044943972181205062) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 138554908754148) (lf 1062977062656868412) (lf 138554908754148) (lf 138554908754148)) (lf 3506557))) (node (node (node (lf 11208417415) (lf 1135009370343440442) (lf 11208417415) (lf 11208417415)) (node (lf 66524816023607) (lf 1117015860944044116) (lf 66524816023607) (lf 66524816023607)) (node (lf 1135030266232520860) (lf 8707691942095406694412) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 1153060609606975724)) (node (node (lf 85771907383428) (lf 900825489059872796) (lf 85771907383428) (lf 85771907383428)) (node (lf 96718788228421268288241696) (lf 1004423673115541524) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577781927) (lf 9002920916466635718676) (lf 16577781927) (lf 16577781927)) (lf 3178773)) (node (node (lf 1826967) (lf 9298140892434703007788) (lf 1826967) (lf 1826967)) (node (lf 1941701) (lf 122610043519032) (lf 1941701) (lf 1941701)) (node (lf 13577380161132323242088) (lf 8707908135768241799218) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3424597)) (node (node (lf 11142328850567594852366) (lf 9298023806540972556346) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12618104422856248573974) (lf 1062972121162809418) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577650871) (lf 9003056050843736145988) (lf 16577650871) (lf 16577650871)) (lf 1135024762163740707))) (node (node (node (lf 1206988891270258698) (lf 981897978128842830) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 16644513974) (lf 765688908842614796) (lf 16644513974) (lf 16644513974)) (node (lf 15101305049) (lf 6789149498030877360148) (lf 15101305049) (lf 15101305049)) (lf 2105591)) (node (node (lf 6107144219) (lf 8043708243428550230044) (lf 6107144219) (lf 6107144219)) (node (lf 178127595151426) (lf 1004410480183771174) (lf 178127595151426) (lf 178127595151426)) (node (lf 1117020816129425608) (lf 8707664934791293583398) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3326251)) (node (node (lf 319523) (lf 109963377033268) (lf 319523) (lf 319523)) (node (lf 131405532717255) (lf 120952655151164) (lf 131405532717255) (lf 131405532717255)) (node (lf 1990771) (lf 972888582535069752) (lf 1990771) (lf 1990771)) (lf 3473761)) (node (node (lf 105564794618000) (lf 1117002671636545600) (lf 105564794618000) (lf 105564794618000)) (node (lf 136354476007638) (lf 129756869156972) (lf 136354476007638) (lf 136354476007638)) (lf 141303956283609) (lf 1134992877669023772))) (node (node (node (lf 11745239183) (lf 1135030261064368224) (lf 11745239183) (lf 11745239183)) (node (lf 35738222026797) (lf 118756651819020) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990887) (lf 7748434233061047418900) (lf 1990887) (lf 1990887)) (lf 8658067553)) (node (node (lf 51131384569877) (lf 837764092583641132) (lf 51131384569877) (lf 51131384569877)) (node (lf 8486466154191170060422) (lf 122606955495466) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15772246187) (lf 1044953871946678310) (lf 15772246187) (lf 15772246187)) (lf 3473723)) (node (node (lf 126456052375686) (lf 113263120072756) (lf 126456052375686) (lf 126456052375686)) (node (lf 1080987069697294480) (lf 122610043617348) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 2007157) (lf 118760409694268) (lf 2007157) (lf 2007157)) (lf 3457393)) (node (node (lf 1089973376620322962) (lf 1008919579651211342) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 138003407855771) (lf 1099005860212703327) (lf 138003407855771) (lf 138003407855771)) (lf 8389615731) (lf 927837190414254126)))) (node (node (node (node (lf 1597573) (lf 864791193677463606) (lf 1597573) (lf 1597573)) (node (lf 135802102669479) (lf 981897974504915022) (lf 135802102669479) (lf 135802102669479)) (node (lf 12839492372788973043740) (lf 6789167508031340363788) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 68727329366077)) (node (node (lf 14161240211) (lf 85767544537116) (lf 14161240211) (lf 14161240211)) (node (lf 1564735) (lf 882786897200971796) (lf 1564735) (lf 1564735)) (node (lf 7047274567) (lf 1098959680723976212) (lf 7047274567) (lf 7047274567)) (lf 3195139)) (node (node (lf 778263) (lf 1080973873275338796) (lf 778263) (lf 778263)) (node (lf 15772377291) (lf 1004423675128807474) (lf 15772377291) (lf 15772377291)) (node (lf 7449960495) (lf 9002839868166017318962) (lf 7449960495) (lf 7449960495)) (lf 3342663)) (node (node (lf 59927477723179) (lf 9150449851752004452406) (lf 59927477723179) (lf 59927477723179)) (node (lf 64327135158341) (lf 1099000917913403462) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147479) (lf 972892981386952772) (lf 8121147479) (lf 8121147479)) (lf 3441023))) (node (node (node (lf 2885787659) (lf 963875883037933632) (lf 2885787659) (lf 2885787659)) (node (lf 4362543157) (lf 9298167937122211463254) (lf 4362543157) (lf 4362543157)) (node (lf 778327) (lf 7305793435686459179020) (lf 778327) (lf 778327)) (lf 1153060609204256988)) (node (node (lf 712727) (lf 8265006121918684200988) (lf 712727) (lf 712727)) (node (lf 17248559289) (lf 1062930883168428052) (lf 17248559289) (lf 17248559289)) (node (lf 7584161895) (lf 8707809040083765051412) (lf 7584161895) (lf 7584161895)) (lf 3490073)) (node (node (lf 270365) (lf 9298239971626505338924) (lf 270365) (lf 270365)) (node (lf 1941645) (lf 1062954527768805432) (lf 1941645) (lf 1941645)) (node (lf 1657395039200706664) (lf 945857082320977976) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3490135)) (node (node (lf 16040452267) (lf 1117002671233892410) (lf 16040452267) (lf 16040452267)) (node (lf 119311441649815) (lf 122610043732050) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528306077753) (lf 1098997070428012626) (lf 66528306077753) (lf 66528306077753)) (lf 85771571068956))) (node (node (node (lf 147337511141389) (lf 123154966773844) (lf 147337511141389) (lf 147337511141389)) (node (lf 33539064422427) (lf 1004403881369075724) (lf 33539064422427) (lf 33539064422427)) (node (lf 9445746397716005191840) (lf 972868788909555732) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 2056439)) (node (node (lf 10537361555) (lf 1080949679992766492) (lf 10537361555) (lf 10537361555)) (node (lf 1630279) (lf 122610043371558) (lf 1630279) (lf 1630279)) (node (lf 7315742795) (lf 972878685722312742) (lf 7315742795) (lf 7315742795)) (lf 3506479)) (node (node (lf 1867948) (lf 1116992771199516724) (lf 1867948) (lf 1867948)) (node (lf 1974479) (lf 127558314950716) (lf 1974479) (lf 1974479)) (node (lf 7986896947) (lf 990910677626093624) (lf 7986896947) (lf 7986896947)) (lf 3162467)) (node (node (lf 131954281644176) (lf 1116998268757901376) (lf 131954281644176) (lf 131954281644176)) (node (lf 1794139) (lf 134154915053663) (lf 1794139) (lf 1794139)) (lf 136905641107641) (lf 94567664353324))) (node (node (node (lf 13892968591) (lf 6715389547731715719196) (lf 13892968591) (lf 13892968591)) (node (lf 33539064504349) (lf 1044940126306500620) (lf 33539064504349) (lf 33539064504349)) (node (lf 7315726437) (lf 9002812830075578630164) (lf 7315726437) (lf 7315726437)) (lf 8658034753)) (node (node (lf 121506572230805) (lf 981879282806980652) (lf 121506572230805) (lf 121506572230805)) (node (lf 15638012103) (lf 1004418177033715754) (lf 15638012103) (lf 15638012103)) (node (lf 68727060930661) (lf 801734196187250730) (lf 68727060930661) (lf 68727060930661)) (lf 3375425)) (node (node (lf 860217) (lf 136352864600116) (lf 860217) (lf 860217)) (node (lf 63228026200147) (lf 1044957722250641476) (lf 63228026200147) (lf 63228026200147)) (node (lf 68727597867061) (lf 1098986069003108412) (lf 68727597867061) (lf 68727597867061)) (lf 3178869)) (node (node (lf 33538661834773) (lf 117661166649428) (lf 33538661834773) (lf 33538661834773)) (node (lf 9224371956933029609626) (lf 6272559594774731063308) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 8255135803) (lf 1008901983707070510)))) (node (node (node (node (lf 873778601320824964) (lf 1080963975791640630) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 9076653869361651925142) (lf 8265105228598277226574) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709890977949) (lf 9002776796880513089548) (lf 123709890977949) (lf 123709890977949)) (lf 114852675792889672658288700)) (node (node (lf 3557007381) (lf 1080949679992504348) (lf 3557007381) (lf 3557007381)) (node (lf 516143) (lf 909808494965243924) (lf 516143) (lf 516143)) (node (lf 6912794663) (lf 972885281584218132) (lf 6912794663) (lf 6912794663)) (lf 3285391)) (node (node (lf 1319055) (lf 1008900880974118956) (lf 1319055) (lf 1319055)) (node (lf 1941707) (lf 1099000916571226162) (lf 1941707) (lf 1941707)) (node (lf 16040943823) (lf 1062947375842558002) (lf 16040943823) (lf 16040943823)) (lf 3260747)) (node (node (lf 11611234445) (lf 1080973873946427446) (lf 11611234445) (lf 11611234445)) (node (lf 51132995510293) (lf 118760812568650) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130803) (lf 9002956971651933814852) (lf 16712130803) (lf 16712130803)) (lf 105562780467235))) (node (node (node (lf 9597722763) (lf 1116998270368809024) (lf 9597722763) (lf 9597722763)) (node (lf 8120639541) (lf 9298276029010826690656) (lf 8120639541) (lf 8120639541)) (node (lf 1827031) (lf 9002893890470824935436) (lf 1827031) (lf 1827031)) (lf 1056863)) (node (node (lf 12282159239) (lf 109961632448540) (lf 12282159239) (lf 12282159239)) (node (lf 614467) (lf 860285396503117862) (lf 614467) (lf 614467)) (node (lf 136905372803303) (lf 1098997066267262996) (lf 136905372803303) (lf 136905372803303)) (lf 3522845)) (node (node (lf 794657) (lf 7600923345159537033262) (lf 794657) (lf 794657)) (node (lf 1062970471896088716) (lf 122608834625596) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1974511) (lf 1062950674377441336) (lf 1974511) (lf 1974511)) (lf 3539291)) (node (node (lf 8781505959233624260750) (lf 1135009369000935482) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798002144061472918) (lf 1062964968028889170) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13872528070710125199416) (lf 1062977069904658536) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 109961632940060))) (node (node (node (lf 10537279629) (lf 981902376175353942) (lf 10537279629) (lf 10537279629)) (node (lf 138001260109995) (lf 1004410478438940684) (lf 138001260109995) (lf 138001260109995)) (node (lf 942183) (lf 765693304540315668) (lf 942183) (lf 942183)) (lf 2023663)) (node (node (lf 12550627475) (lf 9298140883638609985564) (lf 12550627475) (lf 12550627475)) (node (lf 12027736550504854511682) (lf 1044957720237375526) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040960235) (lf 1044926379994873894) (lf 16040960235) (lf 16040960235)) (lf 3309875)) (node (node (lf 1368103) (lf 1135009369000722484) (lf 1368103) (lf 1368103)) (node (lf 13893181585) (lf 134155384815676) (lf 13893181585) (lf 13893181585)) (node (lf 16846332147) (lf 8560280143281303289912) (lf 16846332147) (lf 16846332147)) (lf 3342691)) (node (node (lf 92487031319406406334308386) (lf 9298140903429819285568) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 104576584825608357357961242) (lf 1062970465587028060) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 136904835801273) (lf 1080958478233501740))) (node (node (node (lf 1319057) (lf 7600833263271384809500) (lf 1319057) (lf 1319057)) (node (lf 68723570860061) (lf 1062972117002059788) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315693637) (lf 972878684514353172) (lf 7315693637) (lf 7315693637)) (lf 17249050873)) (node (node (lf 720662262378037388) (lf 8855256905078282829868) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 128107668906181) (lf 1044940128319766570) (lf 128107668906181) (lf 128107668906181)) (node (lf 139104396091627) (lf 972878685990748202) (lf 139104396091627) (lf 139104396091627)) (lf 3506497)) (node (node (lf 90068884532267570048622626) (lf 123151745450036) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 102157552558725185994768402) (lf 1099000917779185732) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 112434528969722038816768052) (lf 1044950569250865212) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3375481)) (node (node (lf 64325524332597) (lf 136352864600148) (lf 64325524332597) (lf 64325524332597)) (node (lf 68725987057755) (lf 7231790286609372577804) (lf 68725987057755) (lf 68725987057755)) (lf 16980598971) (lf 100065222246452)))) (node (node (node (node (lf 13221666949) (lf 102264245747770) (lf 13221666949) (lf 13221666949)) (node (lf 3825655861) (lf 9298167932724164952142) (lf 3825655861) (lf 3825655861)) (node (lf 16980386013) (lf 828739301277106188) (lf 16980386013) (lf 16980386013)) (lf 141304224719085)) (node (node (lf 10182981059645553156114) (lf 900822190524940316) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1564847) (lf 118760074805268) (lf 1564847) (lf 1564847)) (node (lf 15638257831) (lf 9002893894868871446548) (lf 15638257831) (lf 15638257831)) (lf 3178765)) (node (node (lf 1269903) (lf 8265105209906579554348) (lf 1269903) (lf 1269903)) (node (lf 13624713357) (lf 1004410481391730744) (lf 13624713357) (lf 13624713357)) (node (lf 16040714415) (lf 9002920932959310135346) (lf 16040714415) (lf 16040714415)) (lf 3490127)) (node (node (lf 1941677) (lf 900825491073138746) (lf 1941677) (lf 1941677)) (node (lf 12544308438262509879316) (lf 1044946177043005514) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577880279) (lf 1098997069488488516) (lf 16577880279) (lf 16577880279)) (lf 1080958476085649452))) (node (node (node (lf 11476885643) (lf 123158725263456) (lf 11476885643) (lf 11476885643)) (node (lf 136902151184567) (lf 666609717040283660) (lf 136902151184567) (lf 136902151184567)) (node (lf 1585320401457348640) (lf 1062968268711362572) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 974959)) (node (node (lf 466965) (lf 1117002669220626460) (lf 466965) (lf 466965)) (node (lf 1663171) (lf 105014501015590) (lf 1663171) (lf 1663171)) (node (lf 136905372803273) (lf 9003074038853966594068) (lf 136905372803273) (lf 136905372803273)) (lf 3424553)) (node (node (lf 15100813469) (lf 1117002670428586030) (lf 15100813469) (lf 15100813469)) (node (lf 13893198023) (lf 122609640030268) (lf 13893198023) (lf 13893198023)) (node (lf 17248952553) (lf 8117450199120411656248) (lf 17248952553) (lf 17248952553)) (lf 3318163)) (node (node (lf 12953444497) (lf 927851487286640704) (lf 12953444497) (lf 12953444497)) (node (lf 136903762043081) (lf 120960775348316) (lf 136903762043081) (lf 136903762043081)) (lf 136905775456473) (lf 981870490338148380))) (node (node (node (lf 6346382602072256233604) (lf 1117012564019970138) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1126004372998078634) (lf 1004413776973873164) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1925349) (lf 9002776801278559600660) (lf 1925349) (lf 1925349)) (lf 1958079)) (node (node (lf 1286173) (lf 900815594528817196) (lf 1286173) (lf 1286173)) (node (lf 127008023109831) (lf 1099000915765919782) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943819) (lf 8707745999584586399782) (lf 16040943819) (lf 16040943819)) (lf 3473719)) (node (node (lf 127005875364007) (lf 1008911876090232884) (lf 127005875364007) (lf 127005875364007)) (node (lf 1974497) (lf 1004413780731969604) (lf 1974497) (lf 1974497)) (node (lf 16577880243) (lf 9003056044246666379320) (lf 16577880243) (lf 16577880243)) (lf 3342701)) (node (node (lf 102266796662930) (lf 9150666030031676768320) (lf 102266796662930) (lf 102266796662930)) (node (lf 121510733439131) (lf 1062977068226936936) (lf 121510733439131) (lf 121510733439131)) (lf 9187586568371679461560) (lf 819750799357165614))) (node (node (node (lf 5570453523) (lf 8855211860285916020764) (lf 5570453523) (lf 5570453523)) (node (lf 35738221912093) (lf 747678908379611156) (lf 35738221912093) (lf 35738221912093)) (node (lf 15638241477) (lf 9002839851673342902292) (lf 15638241477) (lf 15638241477)) (lf 17249018097)) (node (node (lf 990878240020267148) (lf 9297996777246626889772) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 58829979639883) (lf 1099000916034355242) (lf 58829979639883) (lf 58829979639883)) (node (lf 16980484325) (lf 1044928579018129450) (lf 16980484325) (lf 16980484325)) (lf 3227973)) (node (node (lf 129205167038635) (lf 1135026961187029044) (lf 129205167038635) (lf 129205167038635)) (node (lf 1089990970954113218) (lf 118760544133190) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1135043461982863588) (lf 129756868476988) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3539321)) (node (node (lf 1499191) (lf 1008926176720978010) (lf 1499191) (lf 1499191)) (node (lf 68725718605853) (lf 9002677717688710758412) (lf 68725718605853) (lf 68725718605853)) (lf 16846250171) (lf 9664364596))))) (node (node (node (node (node (lf 1106053) (lf 136349106503732) (lf 1106053) (lf 1106053)) (node (lf 101717107957911) (lf 1117024662405972080) (lf 101717107957911) (lf 101717107957911)) (node (lf 12839492374438441861204) (lf 7453232280287582666764) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 68727732019261)) (node (node (lf 12013723795) (lf 837755296490618908) (lf 12013723795) (lf 12013723795)) (node (lf 68723570810909) (lf 81368088805396) (lf 68723570810909) (lf 68723570810909)) (node (lf 2007269) (lf 990873288056471572) (lf 2007269) (lf 2007269)) (lf 9482761497348356702400)) (node (node (lf 221199) (lf 927851485944463404) (lf 221199) (lf 221199)) (node (lf 12175328519691862294538) (lf 1004411580500721714) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584211047) (lf 9003074050948594499626) (lf 7584211047) (lf 7584211047)) (lf 3211591)) (node (node (lf 1053944579064422538) (lf 8043645207327418089526) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 51132995625029) (lf 1062958370959122502) (lf 51132995625029) (lf 51132995625029)) (node (lf 138555110105316) (lf 1099005860212703292) (lf 138555110105316) (lf 138555110105316)) (lf 3539325))) (node (node (node (lf 13355901063) (lf 109964048859200) (lf 13355901063) (lf 13355901063)) (node (lf 466999) (lf 1135030259721961556) (lf 466999) (lf 466999)) (node (lf 1826911) (lf 118756651532300) (lf 1826911) (lf 1826911)) (lf 1153060609606975708)) (node (node (lf 10470203524) (lf 7600923335263932383260) (lf 10470203524) (lf 10470203524)) (node (lf 11806492703664705601568) (lf 1044940126843371540) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15503777959) (lf 972892978165727252) (lf 15503777959) (lf 15503777959)) (lf 3326229)) (node (node (lf 1826959) (lf 8855446056262632734764) (lf 1826959) (lf 1826959)) (node (lf 1613965) (lf 990893079467360312) (lf 1613965) (lf 1613965)) (node (lf 1657386792662171752) (lf 9003056040948131495986) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3359063)) (node (node (lf 11142328850567594819598) (lf 109963645714490) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 119311441748167) (lf 1098989367538212938) (lf 119311441748167) (lf 119311441748167)) (node (lf 2039929) (lf 9003074065242245660740) (lf 2039929) (lf 2039929)) (lf 1135026961187029027))) (node (node (node (lf 147336437276682) (lf 1008919575893114958) (lf 147336437276682) (lf 147336437276682)) (node (lf 16644571321) (lf 1004396184787566604) (lf 16644571321) (lf 16644571321)) (node (lf 123709890961569) (lf 747678906030800916) (lf 123709890961569) (lf 123709890961569)) (lf 2105583)) (node (node (lf 3959644179) (lf 8265069172313467502620) (lf 3959644179) (lf 3959644179)) (node (lf 1459221260487139394) (lf 1004411579695415334) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1117024664621465800) (lf 9002812839971183280166) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3359023)) (node (node (lf 352291) (lf 100061195714612) (lf 352291) (lf 352291)) (node (lf 8781650092016033906830) (lf 122610311200828) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679251) (lf 972892980581646392) (lf 7852679251) (lf 7852679251)) (lf 3490145)) (node (node (lf 131954281660588) (lf 1135017070146060352) (lf 131954281660588) (lf 131954281660588)) (node (lf 136354006221000) (lf 129756868477023) (lf 136354006221000) (lf 136354006221000)) (lf 141303956283577) (lf 94567664091180))) (node (node (node (lf 13892722831) (lf 1117024658647875696) (lf 13892722831) (lf 13892722831)) (node (lf 35738222026781) (lf 122610043158540) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990891) (lf 972875385979420692) (lf 1990891) (lf 1990891)) (lf 8658067521)) (node (node (lf 51131384569869) (lf 864785690750517292) (lf 51131384569869) (lf 51131384569869)) (node (lf 8486466157489704943750) (lf 882798991828877354) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9224444023324234301610) (lf 1062968270456193062) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3522875)) (node (node (lf 1035927981531652230) (lf 13422460980) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1728595) (lf 990899676537126980) (lf 1728595) (lf 1728595)) (node (lf 68727329415253) (lf 990899676335603772) (lf 68727329415253) (lf 68727329415253)) (lf 3482023)) (node (node (lf 33538930286643) (lf 1080977173689270350) (lf 33538930286643) (lf 33538930286643)) (node (lf 138003407790235) (lf 1099005867393450088) (lf 138003407790235) (lf 138003407790235)) (lf 8389615707) (lf 95667175981102)))) (node (node (node (node (lf 1138823) (lf 100065222492214) (lf 1138823) (lf 1138823)) (node (lf 100617327796375) (lf 1008919572671791182) (lf 100617327796375) (lf 100617327796375)) (node (lf 12839492374438441811996) (lf 7231889365801174908940) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 68727329235005)) (node (node (lf 14161436819) (lf 963856087936040988) (lf 14161436819) (lf 14161436819)) (node (lf 532543) (lf 1004410478975811604) (lf 532543) (lf 532543)) (node (lf 7047274535) (lf 7305793440084505690132) (lf 7047274535) (lf 7047274535)) (lf 3219847)) (node (node (lf 86441664369572614215221262) (lf 1117002670294368300) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8634058124478159274122) (lf 1044940128856637490) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449731119) (lf 882803388063383602) (lf 7449731119) (lf 7449731119)) (lf 3162443)) (node (node (lf 59926403964941) (lf 9298023804341949300790) (lf 59926403964941) (lf 59926403964941)) (node (lf 46734814781461) (lf 945866978798223434) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147447) (lf 8117513256112264724548) (lf 8121147447) (lf 8121147447)) (lf 3506559))) (node (node (node (lf 5033271307) (lf 981890281547448384) (lf 5033271307) (lf 5033271307)) (node (lf 4362543157) (lf 9150593986731289870426) (lf 4362543157) (lf 4362543157)) (node (lf 778319) (lf 7453367388276404027404) (lf 778319) (lf 778319)) (lf 1056891)) (node (node (lf 5838921751) (lf 8855301932278463594524) (lf 5838921751) (lf 5838921751)) (node (lf 1153027620231119008) (lf 1062972117538930708) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 8121032807) (lf 9002956945263654748180) (lf 8121032807) (lf 8121032807)) (lf 3391773)) (node (node (lf 4362346525) (lf 9298276000423524368428) (lf 4362346525) (lf 4362346525)) (node (lf 15906611397) (lf 1099000916973879352) (lf 15906611397) (lf 15906611397)) (node (lf 132507192107241) (lf 118759604322360) (lf 132507192107241) (lf 132507192107241)) (lf 3359067)) (node (node (lf 11745419407) (lf 1135017069743407162) (lf 11745419407) (lf 11745419407)) (node (lf 9076798002144061571270) (lf 990907373118521426) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13872528070710259515448) (lf 9003002015344788996178) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 819740903752515612))) (node (node (node (lf 95118293049483) (lf 131951059927124) (lf 95118293049483) (lf 95118293049483)) (node (lf 94905178124558541550665754) (lf 76972189777932) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 843877) (lf 8707610881700160389140) (lf 843877) (lf 843877)) (lf 2056431)) (node (node (lf 10537361547) (lf 1116978477548601372) (lf 10537361547) (lf 10537361547)) (node (lf 1468220762757849154) (lf 990883183862710310) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 7315742763) (lf 8707691956389057855526) (lf 7315742763) (lf 7315742763)) (lf 3522863)) (node (node (lf 15302230148) (lf 864793387331960884) (lf 15302230148) (lf 15302230148)) (node (lf 1695889) (lf 129749620613180) (lf 1695889) (lf 1695889)) (node (lf 8255332403) (lf 1044953873154637880) (lf 8255332403) (lf 8255332403)) (lf 3195235)) (node (node (lf 1466419) (lf 1135012667535818816) (lf 1466419) (lf 1466419)) (node (lf 51133398278219) (lf 134155385634932) (lf 51133398278219) (lf 51133398278219)) (lf 141303956185305) (lf 963864887921655852))) (node (node (node (lf 7600842263877932630150) (lf 6862963500321660567580) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 68723570860085) (lf 1044912086343999500) (lf 68723570860085) (lf 68723570860085)) (node (lf 7852597349) (lf 828743699323617300) (lf 7852597349) (lf 7852597349)) (lf 8657969249)) (node (node (lf 88521223348365) (lf 1080958476085526572) (lf 88521223348365) (lf 88521223348365)) (node (lf 128107668906183) (lf 118760074985514) (lf 128107668906183) (lf 128107668906183)) (node (lf 68727060930605) (lf 8707664936990316838954) (lf 68727060930605) (lf 68727060930605)) (lf 3408193)) (node (node (lf 162734700691494) (lf 138551887888436) (lf 162734700691494) (lf 162734700691494)) (node (lf 50033618214931) (lf 1062957271447494724) (lf 50033618214931) (lf 50033618214931)) (node (lf 66528305913909) (lf 1044943972181000252) (lf 66528305913909) (lf 66528305913909)) (lf 3277173)) (node (node (lf 64325524299827) (lf 119860189937748) (lf 64325524299827) (lf 64325524299827)) (node (lf 9224371956382669815962) (lf 6567707499954620760076) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 16980599027) (lf 1080959577745129518)))) (node (node (node (node (lf 10000375941) (lf 864793392700719162) (lf 10000375941) (lf 10000375941)) (node (lf 9076653869361651826838) (lf 8265123242996786741326) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980353243) (lf 801717703512834060) (lf 16980353243) (lf 16980353243)) (lf 114852675792889672121417788)) (node (node (lf 5704491029) (lf 1134992876326256668) (lf 5704491029) (lf 5704491029)) (node (lf 1581247) (lf 1004413777510744084) (lf 1581247) (lf 1581247)) (node (lf 16040927463) (lf 8117450179329202356244) (lf 16040927463) (lf 16040927463)) (lf 3293443)) (node (node (lf 1564833) (lf 1080958476085788716) (lf 1564833) (lf 1564833)) (node (lf 1663117) (lf 122607895019576) (lf 1663117) (lf 1663117)) (node (lf 16040943791) (lf 1098976173398392882) (lf 16040943791) (lf 16040943791)) (lf 3293515)) (node (node (lf 11611234445) (lf 8265069186607118663734) (lf 11611234445) (lf 11611234445)) (node (lf 64327672045589) (lf 122610043666506) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130791) (lf 990910678431400004) (lf 16712130791) (lf 16712130791)) (lf 105562780491840))) (node (node (node (lf 10403029131) (lf 1135012668878323776) (lf 10403029131) (lf 10403029131)) (node (lf 532537) (lf 122605479125012) (lf 532537) (lf 532537)) (node (lf 1827023) (lf 9002956940865608237068) (lf 1827023) (lf 1827023)) (lf 1007735)) (node (node (lf 14429642887) (lf 981894680399265820) (lf 14429642887) (lf 14429642887)) (node (lf 680003) (lf 1004400584578973734) (lf 680003) (lf 680003)) (node (lf 136904835915977) (lf 9003001981259928535060) (lf 136904835915977) (lf 136904835915977)) (lf 3359007)) (node (node (lf 6510092321) (lf 927851486078681134) (lf 6510092321) (lf 6510092321)) (node (lf 1695823) (lf 111057050353724) (lf 1695823) (lf 1695823)) (node (lf 16175177961) (lf 1098979471933276216) (lf 16175177961) (lf 16175177961)) (lf 3178845)) (node (node (lf 12953444525) (lf 9298140900131284402234) (lf 12953444525) (lf 12953444525)) (node (lf 9076798001593970114710) (lf 1062972121699680338) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775554793) (lf 1099005866923688040) (lf 136905775554793) (lf 136905775554793)) (lf 927827294809604124))) (node (node (node (lf 95118293049477) (lf 1080981567977685078) (lf 95118293049477) (lf 95118293049477)) (node (lf 138001260109979) (lf 891789698409218060) (lf 138001260109979) (lf 138001260109979)) (node (lf 942115) (lf 7231889370199221420052) (lf 942115) (lf 942115)) (lf 2023647)) (node (node (lf 12550627467) (lf 8855446047466539712540) (lf 12550627467) (lf 12550627467)) (node (lf 118211393167559) (lf 1062954526560845862) (lf 118211393167559) (lf 118211393167559)) (node (lf 16846266603) (lf 1062940778772791334) (lf 16846266603) (lf 16846266603)) (lf 3424565)) (node (node (lf 3691372583) (lf 109964048203828) (lf 3691372583) (lf 3691372583)) (node (lf 1843401) (lf 891820484734795844) (lf 1843401) (lf 1843401)) (node (lf 16443662547) (lf 8707854095871248138296) (lf 16443662547) (lf 16443662547)) (lf 3178861)) (node (node (lf 92487031301390908245950482) (lf 8855446067257749012544) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 104576584825608357357895706) (lf 1062972122370768988) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 9445854497302812360920) (lf 1116987275252531244))) (node (node (node (lf 1204243) (lf 774704903452196892) (lf 1204243) (lf 1204243)) (node (lf 35738221977645) (lf 1098955282677751820) (lf 35738221977645) (lf 35738221977645)) (node (lf 7852564549) (lf 8117396136133673811988) (lf 7852564549) (lf 7852564549)) (lf 17249050865)) (node (node (lf 8117288054694580748428) (lf 7084387488397454164012) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15638143177) (lf 1044957720505810986) (lf 15638143177) (lf 15638143177)) (node (lf 16980484331) (lf 8560118005998136262698) (lf 16980484331) (lf 16980484331)) (lf 3522881)) (node (node (lf 90068884478223274941366282) (lf 131948912214068) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102158438002440724053245970) (lf 909835982755938374) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 112434676543674628493180980) (lf 1098993765584617532) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 3424633)) (node (node (lf 64325255864341) (lf 138551887888468) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332555816989) (lf 7748299120674179547148) (lf 53332555816989) (lf 53332555816989)) (lf 16846315739) (lf 105562780467252)))) (node (node (node (node (lf 1613957) (lf 981886983012565050) (lf 1613957) (lf 1613957)) (node (lf 3825655861) (lf 1008923970718318676) (lf 3825655861) (lf 3825655861)) (node (lf 15101304989) (lf 972878683977482252) (lf 15101304989) (lf 15101304989)) (lf 141304224719069)) (node (node (lf 85771907383428) (lf 8264979100320919928860) (lf 85771907383428) (lf 85771907383428)) (node (lf 1581121) (lf 118757188689940) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 9002902902068126203924) (lf 16040911047) (lf 16040911047)) (lf 3244301)) (node (node (lf 1564827) (lf 8855401020266358947884) (lf 1564827) (lf 1564827)) (node (lf 15906611403) (lf 1004411580903374904) (lf 15906611403) (lf 15906611403)) (node (lf 8855513644349823500462) (lf 9002956961756329164850) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3162451)) (node (node (lf 15906218125) (lf 864793388674187322) (lf 15906218125) (lf 15906218125)) (node (lf 12544308438262509764628) (lf 1044946171204460618) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16577880247) (lf 8707854102468317904964) (lf 16577880247) (lf 16577880247)) (lf 102259078152244))) (node (node (node (lf 13624369291) (lf 131954818285680) (lf 13624369291) (lf 13624369291)) (node (lf 12886417590) (lf 1004384090159480844) (lf 12886417590) (lf 12886417590)) (node (lf 12987084341976450695200) (lf 8560280119092047478796) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 974943)) (node (node (lf 1261038684136980500) (lf 1135017067730141212) (lf 1261038684136980500) (lf 1261038684136980500)) (node (lf 1728707) (lf 122606687060006) (lf 1728707) (lf 1728707)) (node (lf 9150666052579048063176) (lf 765703200144965670) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3162411)) (node (node (lf 12953329809) (lf 9150512897748741242926) (lf 12953329809) (lf 12953329809)) (node (lf 16040714443) (lf 14497079356) (lf 16040714443) (lf 16040714443)) (node (lf 17248952553) (lf 8560172056890246201400) (lf 17248952553) (lf 17248952553)) (lf 3375457)) (node (node (lf 16174817455) (lf 109964048367680) (lf 16174817455) (lf 16174817455)) (node (lf 136904298930377) (lf 122610312216668) (lf 136904298930377) (lf 136904298930377)) (lf 136905775456441) (lf 1008892088102420508))) (node (node (node (lf 3154239499) (lf 1135026962529484890) (lf 3154239499) (lf 3154239499)) (node (lf 1126004372998078618) (lf 945832893937762316) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1990885) (lf 6789203541226405904404) (lf 1990885) (lf 1990885)) (lf 9445859000902036996286)) (node (node (lf 51129237069845) (lf 7895990184446622285868) (lf 51129237069845) (lf 51129237069845)) (node (lf 8486466157489772093634) (lf 1004400584847409194) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040943787) (lf 9002893904764476096550) (lf 16040943787) (lf 16040943787)) (lf 3506487)) (node (node (lf 100067236438150) (lf 1080969471201902644) (lf 100067236438150) (lf 100067236438150)) (node (lf 1843345) (lf 945863680263340100) (lf 1843345) (lf 1843345)) (node (lf 16846315731) (lf 9003074058645175894072) (lf 16846315731) (lf 16846315731)) (lf 3285391)) (node (node (lf 133053390700723) (lf 9298239982621621616704) (lf 133053390700723) (lf 133053390700723)) (node (lf 138003542139035) (lf 1062977062656868447) (lf 138003542139035) (lf 138003542139035)) (lf 9445854497302006923448) (lf 837765197866680366))) (node (node (node (lf 10134659219) (lf 9150359765465805717532) (lf 10134659219) (lf 10134659219)) (node (lf 68723839311917) (lf 1004393986301149204) (lf 68723839311917) (lf 68723839311917)) (node (lf 1908965) (lf 882786895388966932) (lf 1908965) (lf 1908965)) (lf 17249018081)) (node (node (lf 990879889489035404) (lf 900825490133614636) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 50033081278475) (lf 1004403883919212594) (lf 50033081278475) (lf 50033081278475)) (node (lf 16980484269) (lf 1098971775351881770) (lf 16980484269) (lf 16980484269)) (lf 3260741)) (node (node (lf 837765199746654346) (lf 1080987063388209204) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 981902380672499858) (lf 122610043633734) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1135043461982863588) (lf 134154915053628) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3187075)) (node (node (lf 93694038668630720082395158) (lf 1080983770759037018) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 68725987057749) (lf 6272640659568023879692) (lf 68725987057749) (lf 68725987057749)) (lf 16846119099) (lf 117657408553012))))))
set_option maxRecDepth 524288 in
private def p22026 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xeda1dac43507690ece21a83b2842b0a6c10a42e785760b9a171c2bb05c50b7e15d82de85c30aec1704383857e0e0a1d7c435075d0ec621a83b0889b10c422643ef88660fba1f5c43307d50fb621983ec80d70aec035419f8906067a735c2bf1cd53a362438e309bf310d46fc4e0d85363832745c0bf0e861aae3bc86aa9c5b129c7164e8988f61304232857e8d7b1de435e472d8e921cb236dc7790db53a1e0bd825a9d0b034407a4cdf82be0584003845b02a11dc62ba82c70e021dc2624cc4919bd3a0e27a84f908d1363601482f880d700a425382e680d301ac0348014858f0ac41634cdb885219cc21f4c4b98960e441c68c949897329c1cc8d8c930708dc113898287030afc1c04c499892312c1cc8cda98930e441c68c489d03030c0744d8f8722363a6c8c3990722364273fc66b080239d435ac1310e9603a437c86b49ce304dc7384e7d8bea0972221c429088539ee21a84310781313624e84c49813313466980e1181139e6289851108d139de3a187778ef21dda73ac4290262100421f4e43893a13026d7c483033a053a6d0c4891c85338e65b8da1071e36ba1c0c5630701337e6288ce3071e337a739cab117720e3c5ba4d77991a35dc1c78d6c8703023c1c04e71885219cc21f8e0b054d067e00c819f029d097e14c825e8d8b1bac3624e6f810a0e0a736c43508620f12735c433086a0df2252c4a50942197a0ebc14903ad39a615f80850701399e1c78d729ccb17d412f4e63899e051c0c6869298eb19dc63a42af8cf60aba730c2bf0701379624e81608d8f37943634e5f8272108c72d42618532098272ec2990bea098272dc0d101f539662728041030925864b08e568a37146c28b846885870ac41614e57828e00b40bc4e4f831e393a4c6c471058d0cfe19f830e92c3377434e494d931a25844a1823912992586111822b12c1027e00d809e9cab193432185de9ca70a642aa855904b939460a3803302f10b2623a82c89c9f11d426782b1028e00b40bc86bf05911c0639e87009c9b122400f81509c97121c2bf4e498a7e14cc32f4e478032052a722c7030d4f1bac3534e43803e053a720c46308ca180271fc45d08be18026e5c4a71b9538f604d80e89c77194c327864d02ba086409181b49c730a5c3428141055d1b4e33d86288883142c277852883ab10a4337844082eb051c2a4824b03aa1b4c0ba470788e61c1a71bc6d10d4938d671286750cbd174615d8437086a0b9a2dfc5bf0ba2197a719c03302ed1b463bf86d09c63006c0a84e2f811e0e12100c2930401350e1478d429c5b00a4715c1b102c538a61028dca9c4f1e2c36346af8f061aba685c58f1a1538962f885ef08d1388e26e851e9c430a5c1574e1f88f6172c26048df8be6106c31447cf8f9e06f40e088de8f9f1fa40db87ce9c2f142c2954e158a16055c0d34e0b8dea1d1e3a487469c1311fc703c19b1c0b00640a74dff8d0217bc2bc86249a8704dc1544d0b8526055c28581a70216080a2f6c5ed0196093a63ac5110cbd1d6621982990bfe197a382c563011e078207fc55308d2165c2c140fd81fa044407f469388b2385c279468b83e20e6403c809c858b1254169403b9c0e122469d803b1a8a0ad423584831aa213341628e130312120c6a8814b0032385460f45e18bea197a2eec5e10c8a1772162c4831aa2121c6ff8d52807700ec15882c4807700ec162c3111a7500ee01d846108ba0b1437d868b0e0a1a4c6a1830e8d270c4c2438d530eb20b1437e86930e72342c63a8315079a35346a98d510c1610340718317183d342e1e683131a9a121c6a98759058a1bf434987390df61a2c38f8e0500ee342c04283791a8d38162438d530906006c6a8860b081a380606e809e8eb30e641c9838d18ea35346a380851c090b1623582c4807711ac2448d3b1bfa382437e86930eb200ec60f804119ea382c2438d53099e380270ec60b09e5386e6f086fa9c0311ac7004e0588c2117c1c68e049c33116470bc7570efe1d32685c5470a92351c0478d0a81df133c0c784f080bb017407580ef025138560c88d2e9c270b14708c4f31c1f1bf4701c7730eb11afe70186be9a870cdc19e8d43091a0b42706c5a501720852705c18f1c13120c6a84e0788fe353a702cd4707b20e0a387c70f1c071dfc37d4e0189e637fe3068d2e9bfb0ac41624dfb88ee0e641644df98b4a02e41d94df78262043c21f86b70f161cfa6fac5b70b86197a6f9c6ad0e921dea6f8c5f307d5029e23f814c8143029c00580a08b9f00e402e45bd8b7a173c32f4def841600940b24ded9bd2027a165c4cd09e50ae615c82f50595374e0cd8dd29bd717f412e4de9810201fc094462d886e14741a3462b8c56190c316470b8e7a1c2a6eacdd50d7d379e320852b0f1237963c587609bc71dfc3874de18d161c126efc083014537763bf86be8e431a3c38846958d2a1c82383c60d09e51a3e34787069bb711fc0a74dd985720b2a6ebc4f30e1e37563bf87569ba7067461947178cc614aa34cc6990e2d374615c82eb05951b4e36986c18ee61b0205bc0b3016e00526e7c0b5016200526e6c5f301a60faa6e5c02902c90a9e14782a68b0f020c0f045818b0e117c2c0498d846a08bc10f898c9b93020c6e3c55903c13716089811b01f5370e325864901da03c40944dc187260e1c6a54dbf802e02926dec1370549) (q (ReplayFast.packedGroup 6 0x3cce03981c49e630a6414e8eb4931f089c4c74dbf8ab2077a56dc26712a92b5e016804a95a7064c0a94ac18496133c72b4abd81e636fa55cc889110e09a444b417f807205fa55ac48d05a52ace1d38e6894f7017c0d349419e720a6414d8f2d156a29ec2438f33029a25040c98abd04962aca53dcf2d156a39345608ad71e720a6c14b8adb157229ec79d839915a6250c2a481d70da21db42ba82391e612b4e79681f115692ae656d829905360a5c777801b15a62ad40a881eb08fe2ae479a824095af11ac726814d158211d40ce8ad69e730a6c14b823f1e713cee14c829b00ee01e40ee8ab49e73089c55c42218442256a737c5571cdd3cde14d8297047d2b4e56d829b052e006c0a8847f15a63cd440382410b5a2ae279ac64b0536196414b823f0bb13cce7968ab505360a5c7468a7b03d23cc611f8ab89e5f121c0a84f2d85320a6c0ef81dd1e57117c794c00b02a13c9e14885e90ea13bce08a811d1de53c96792895704d22542792c26f04f62672791c88b12de09d44a8437b88ca0b8c1bd83b68abb15842ae46178bd2185a763c0631d8d3c8609a8f1f817e1aac3a184429e3b03642ff83ea9e3719fc2ed4f198cfe3c5e09e844c9e2b164c05782029e2702b42c683a29e231b6c3714f0f8e861d143bb87650b6618f42924f0d87fa0fec5134f0b845602ac2c7820297f303940738bf89c3b12cc70e4f0981720eda783c58d0b5d3c1606680f48113023404481289e0703ec72d80cf03093c0614c80d102513bfe06882609ce30ffc7384eeb815e3baa77ec01d01453bee13581d119d93a7e09b8e9e9df3034472f44c98ab2160a263c4c708b6132234dc429015a1a6c2214ef7812a04b4074471b8e361d1277ac05b1cb5093e083824e9de7016c07a4ef183a217b23c8c1350f213bbe04181dc9ddb02e41da4791887e1e4430a4eeb8b260802063c0c7049d3ba60248ee78d461c0a772c6530c513b8e2fe817d04c135966bf8c8507323592770c0d3082a03ea76fc45d08ce160a76ec48702993b6e0a5814d001211740c14ed98e561d0a76bc47b0b051c9e393873f08853b562858e150d8e14a24b6c0cd019e0052403c96d100d3b4e06980fa9da3191432686289d9f13cc3aec6a30eb93b3602d84ff01fa3a343154ecb810a028a764c59d0cbd3b1e28783388abb157432f4ec58a1e0692761c13b1cb53b0600d81529d7f3a8437a4ebd89c6061a754c2811d513aee32a81b49d73199421f4eb7818617a41284eb589b60602759c4851bb13ac633382a70c2e1dbc3774eaf9d2214a2756c06306750fbe2ff83ee9d5712740b14ea98cce0a9a753c48302993a9606983ec9cfb142419c4633894e0b921ebc5e707ad14b62f484410a1605cc3b08e270dc239f40d245278a5a18cc2934ea38ce20a9a4b6c35b12d93a863a384429d3f19cc1534e9d887e3a6e3a386cc9d333a442954e9788f6131274ac7650a551dae37b876a9d271a2437d4e919bee110a743c6ad0de939f608382509c670da41ea4e1d8a1214aa709c43f1bef1d1c3b44dbd8a1e069a685c6950dfd31d62f383d48f231dbc3a0478f801639823c6c7010d711e2e36286ba8f13006c3c1c47f02a11a6e34d873e8f030b5c1da477f811e158c0f1433f800e0044052405d802e017215ec2bd067d1de62148df68ee70ac4709417583de05d2114c2291a15110633184408ecf11cc70e474985323a1a39ec5f118e91c7615882c88553134c719428f851e0aa20d2c295034905e60a3817882ef051c0bb42d385660b4a101c2930405069e14a81a6860b0ad418241ff852607fa0d1c295034507660a481d88df30a3c6de42a5851e0a92151c28f05450a8614782a086ef0adc1bb42cf85660b3a168c2b305a10b5615982d486e70adc1b94375856e0dd21ebc42b07ad0ce62178338821f1be408746f78df21bda373c6f90dcd1b3e37c86ce8d671d2435946eb8e921c72356c7490d59001637580048d471bac35146978e7a1a5a350c73d0d411d963b387648e371d9c38d46cb8ece1b2a392c7790e491b5e3bc86d68e571de4395476f8f061e02398c7830e611c8e3c187228ea31e2c3a8469b8f161a6a397c78b0e5d1c9e3c587268e331e2c38c46e18f161b8236cc78b0db11d7e3af876e8e771d7c39d47398ee61ce2389c7730e251a7e3b9869e8e9b1dfc3a646898efe1a2238fc77f0e3d19063c886408eab1e3c32047538f1a19023a8c7890c8111663a884588e9f1d3c22c474d8e9a116235dc75508b11ae63a98458821f1aec08746b78d72043a34dc6b7021d001634d80048d2f1a5c00246918d220012346c68d00091a263448004849f0a441274251852209421eac42b07a90e8621683a0874710b41d143a5885a0e9219dc42f06750c0e15a8302860f0ad41834301856a0c021bcc2b706f110fe214843e887710a421d443d885210f266dc13719b5399614c8e7c9be310cc6f842af852e0aba72fc2991cc9015602a8e5e9cdf0afc7374e29894e38a26a1c6731a8539462698e509c5f158c7174dfb856237ea2f6c2910bd90b1615982c4857311f415c4deb853237aa6e6c41b1b993a3e00d814a836b0a740da4347886e0d1a1f4c43307d10c3e15e830e84270a6c10942178536085a10cc29b04310df615f837c84bb0a6412e425b8532096a1c2c2bf07090dfe15f837e85cb0aec17243b7886a) (ReplayFast.packedGroup 6 0x624747819889a306246d044278652000a1e8c1370ce60a3c7058cda87433b9c6fe4199800606640018a970002010c2188119024210cc2388dfd06522abc1d0860301ea10921d0c6fd1c0611c41658191151506661918a8e8007000435b8199154a2a5c0018ab1154a2a3c0218119024203dc1d08ab1154a2a3c1c9843313de0d6c42543a194fe0e4c23782c70dfe1d7c37d8de1056a28dc21a842708660f3c1e88a9b057e38bc54181490a921a642d485ab0e9a134417e87550e5a230c16883a0918710c421a8437142a0fdc4614a7f886a10dc247848d14fe01ac54946998a9215cc3078a8a80072ac40008aa108de1a6454d854707120bc45648a93091a000a564c435086e0b7c245800380060c942668aae8d3310d42198e6b06fe117c0058fd08333066435b8ad10d323e640308bcf0ca219242198bad07120f3c19286231faa2f222d6cbcf0b5a2c9234cc061172d0de621a8437091e1234564806b16f10dbe1b7868880070f3c15a8f590e2a1a6434a86b900060de2588c435086e123c2468af7958a01ac5ac4ad18086006c6d78334955710d421b8acd00d62dfa538c435086e2b740358b8c83331adc5ed80010086066419a8a3b80c22efa0ccc199064a2da20ccca3b1f322ec42a388c908de2e6c15a838d058e1bec3a684d3033128ee0a3819995e6120c0cc8ec0919310d421b848f091a2b440358b828d6f3a3435b473589b61402399c4ff1f5d1ade7cd8043023204842198aa5152e03dc54d83cf0d6e23241c38a8f00c22a8235bc6b715491b9e3088a8a8d6f039c545454f8ab2136604181e28667064c7d741d795ae3b9c38e4001978600042188435078a173459581d7017a2aaa0ebce8d000300040eb8b6c80c310c421a806083af10c421a8bc300c30bc41e1400197ce3eec5f38477058e1bfc3af80610a8e00047d98fcb0ae9037e73b85b280033ecc5f380610a8e000423b82c70dfe1d7c38186a30ae615d406f81d717c218345a641d795562f4c0eb80dd0141075e199831f14e22e84017804b050a2d3206fc433086e0f3c1fe860b17422f847e2832109b20c3c57b8a7100563efc025406180022f9c23b82c70dfe1d7c37d86d10e0628ec21a842708662ecc15f8e2f16223f242a486a708ee0ac40f8868b00f215dc2ba812d018a153c0ec81d707fa0f5413a80ab0e661cd436d86e7021e3c2c7b28eb680032f9c23b82c70dfe1d7c38186a70df61b441588a3b086a10cc0008bb3057e38bc58881490a923f6c5e98f99155607c434580790aea04b406f81d700c2100c2bb4061886210d42138433086e28ac50b80af1e26018439586b69fb72f9c37f875f0e061a9c23b8fdb0c0610d421982bf1c5e2c442188f99084a2aac06e868a9fb72f9c21a8433057e38bc5888549086215cc2d383c5178500065f38477058e1bfc3af86fb0e3e151c1b9837900f600047ee8fdb0ae63ece2d38fb29fbb192432b821b0bb23eca7edc4310866288405681350cca3f66745843e80032f9c23b82c70df61c7c2a3837900f62aac03b80010dfe1d7c38186a3086210cc5108bc31cda169c2b984030142028c02c804714e13f5e34a86ff0e393eee1cc838d1f762aaa7eac60b14453f4e242801d1fa30bc46ec4fcf85d237627e6c04302320484219809101c603dc1e7838b11913f2e0fc8b4c9f933e645554f5b831e3d6a1c2c46707093f1e218843311a2288c1fb8a269f8b10cc21b8fc3808213941874fc18ab2078a7dfc18b16993ef630184249f773e645d9406180c21a227dcc4871c093ede21a84331f253ed632886490c513ece7368bc29d8b018c7624fb1865a18a27d7c01b1e693eb60988fab9bee10fa7d4c19b1d1d3a5674a828e9bef37dc2954fa78ce20a8a74ace950de53e9621a84330a8a151c530808507093e6621a84331f313e8e041809e9f43120c0ce8ec09f3f169c7364f9d87320e3c53c8a611f37155c7354f99810a0dfa7cbc7710b4e0f127cac483033a05327c9c2bf1c5d3e4652c806b14853e3e33c84211e2d3e364688f8b87ea23227c4c5ff01b209822a7c54f0bd20762319c0290c653e1e33e85de8bc319dc2f04e379c6e07627c2c49d1ef13d660178f589f0717cc1f44f81805e01227bfc3cb0b320f0a182c02f06093df624682d0860b13341824f7b899e063c72b4f79840a05927bbc5f50c493dd610281e09e1316947844dd7805e13346eb83049ee701f42a883789ee3133c2794f6f84d2239a7b6c5cd0b053dae2e685809ed326dc4dc83f711451ba636886e88efb19b42d7877d0dee0a3a7b3c66d051d3d960a2803100091a9634486a49ec70a6414d8dbe9ddf0a6414d8eee9ec3133c27844c588ca117c2624f5f832a05fa7aec38f058d3d6e26787669eb30f3c1834b9d899e133457a8f4917391c8639083049ea32b0436186a115ad25067a889409eaf038456b4f558aae11a27a9c70b0d711afe35f8dfc9e6306647984f5185360a7466f4df39be602fa022c69d00893d3e003801101453d3614c829b053a059e0ef81dd08ca00440b34f4b805a01227a4c299053a061e2728041030d3d1e39687549e8b133c3a64f4385360a5c4a64f4189a60c12750cea10dbd1a36347868c9e7f1a840254f3d891a0b5279dc44507853ce614c829b0d9f023c2b181e48573007415c46418d9e190279ac487029d05fe14c829d02fd))) (q (ReplayFast.packedGroup 6 0x8844a3462180c22b745668e6d0b9a08c455d4061866201845628471058e1bfc3af862115962b342a38a5903f22afa030c0611599188656686210d320bc45624699886a10cc15f8e2f156e0cc4566843108e23e6c7358add0a8a07c47cb462186622b342358ac508e211ac562843508660afc7178ab708620f047cd8e6b0b4e2b742a281f10ee111ae21a84331cd60dfc22f800b1bb10de60af81a904c10cc6198846b06f2024421a84330d320e643108e728d3310d42198b610c430dfc7958e6a86f311ac1988f9b16c211c41bc816d16410de67cd839517622eb42438433086e17342e8858102a205342338621001200640c48bb7061e3e745c883791bf911ae1988091023204841c78391158a2dd45b2848708d617342e88151029a11942ac8b33000e00640b18b0503da295407a81bb100e038425988948ba3121c7b6446b82da2c72198c32300c20cc47cd8bbf072e2f3a198cbbf07162eb2197c62508490c6e2e8847114ea007c2378a7108da1a6423584ab00560cc47e7832f0f460c6c5c18b791f363f3451f45d1895600ac2e88a3714ba29d22e8ca3714ea2aac255802b086210d41e285a70f4a29c43d387710f4217423d3c1f90f4d1e962e687a49503122400f8dd08d3310d421b869894eb10d421b8af694b33e7c2ba4a4385d20d922e8c4350866151c2a48a3f1c5e2962245c19b1f71115610281e100223de2227c4ab005612342478a7514e2290c555806116221154227848b08a60e640f882c70dfa380c52c84ad0ba2001c0a8814b090606242788ac88ba317447bc8ac694b310d421b8a5894eb12342478aab0dce290a22ac48d08aa2c442478a3780c22aaa22ac48d091e28dc22a8a5d87320e3c52e8a7088ab290c246848f1556115453885cd1cda2aaa22ac44f08aa12bc3b84a5d9f3628fa52ccb0700d62ada521c48f091a1e960b687a4947f10d421b8acb00d62dea51bc4ab00552326048802a9187192421884350cae17641e247a7966a10d421b806b157d1e9621a8437163e01ac55d47a3886a10dc7c8476d802e028a396c03903051b9e2e68e6c8ae72a5c7e28a80805700ac19585728d2712343494573800628fc74680010ae629642468f9514ea11b453a8a79146e3e947cc8a61056e19443248435086629443128e63148e3f1452e84cd0b561a4c3d387a506d21e8a2b9cf9514ea00044618437086a01ac521846d1f32298415b801b1f4a1cb4464876d146e15cc2d386e6946f183452848c9891e0514236874d063213345238fc514b91cb61c68a5514ce12246e846e79cda299a18cc14708da3d12015c6510c9200ac31483190056000c39686e691873a3453c472d8e5a29ac53a861114a11cb60cd801b1e6a1cb45f58ad117b51cb6396860b0c1e2d42396cbd70c1a2d1a373c31900063a3c00d86510862046409084330336064c5358261148e03ec5288f69049629242e7c08303c6117c0a842a5845e02fc74382a489972e941e78bb686332a940158aaf09962ac430586510c92188c0018a3f00320c645528aaf000628fc08c812101f22a2c373818d150201cc2e746e7886210cc39688808997000c51f8019090e053c18cc003033628fa015c0031f42067c51f400380060c5401541998316039c025402b80060004461802b09963f14540846d06322a3c0cc8dfc89970004461802b00063f145408aa51526133c0c7846d0dce1dca22cc3fd0593100c510402b9186000c189802a8333133c0c7802d033100ae188800108da3f14015845915e62ba41588f9915da0e1c16486ff0ebe23242a384ca91933f147468afc8997182c2b94459862200047cc84cb08b23a345ba445980020c447cc84cb146e133c0c7846d0562232422c854515b22ee41c385511c9e2c5412484d895b3121c7da8584946f0004247848d1d1a29c222cc2b1099e063c0a384590e9a1a4c34f86fb15ae101416448c9828e006c0008433086e23245ed84871f6a16142a2846708b20c3c34f8013146d132e267814708da132c1588ad311922ec41c685470f1a0b22265c4cf031e051c2368b611622132c5b4402b862200042368fc50b4e3e64575802b15d22d845888b6916ea051c0c784cf09970adc30585470d2500ae2368fc51bfa1c0c37e86a31c062b645798afd0b5610cc21b876709960c3c01580130096037404f4aeb9f6a160256cc18f08da29fe53f8dfc95a70ac41c98f5b1c1e0b22568c61116a9230e0008aaf118611bc7468bea918700040018ad11bfa230a568caaf0df63e645db82b71f8a2be40a38ac9086610dc7468beb0a8e1d34265830f00261c0c351801b0296062451b4ac9886a10dc247848d0d312a4e1888a8e94ff1c0c3518f4a946f380456b472d92520fdc49245a980fa0762213c2c71dce012a1bcc4cd005e066621884331525000e0cc84270b520004396846d1f32000c5c8837914fd000e0018199084e16a439684cd005e3e641918a37000211b421884331bfa2a4e38186fd0d46380c02584f301ba3ef251bc00108da2d745888b61056a3a345ba85471d1e064c5998a3715d129fe15b8e8f1d1a064c5d48b3915d6151c51bc60d1cc5230e7268b708e5b2e9401782b50e5a1bec38186a30036230c05280dd0095230e03b80830d120524589472d80360544726846b1bfa2dc235bcad304c11a665c4806b15b116ae0c48e8e8b53) (q (ReplayFast.packedGroup 6 0x15de2a385769d9f19bc7d54e23999a05ac6a74d9988da11d46cc4345868a388a047c563011d0126267818f005a3b3c0244ea982663aa27cec64f0c8e18a26fbc66f1bed08ae11586e89d5f19bc09a8eae9d5304d47544ca981120dfa64bcca9071a325a245c0c507ee122a7cbc671051d3e4633885289d7f3afc6a14f8d9c4e069a74fc66f1d5d1e8e04b87a29c1704dc33984431c163a7a70ace651c2a397a565c17b1dfd0cc63358acb06613db63bf8f089ed30b5c1db4f6584da09bc4584f5784f2098c3d84f51850e26e2455c3f511553d1609b844281bf19ac2c680de811f023c1c144138826188a79acf3504f60a043d64f358f8a09e44044f2b84de2272786c113042d16a62a485a8933b09b44ce4f0b815607fa783c49f05cd275e335866d13ad3bb62b689689dc30fdc20089ee9d83127c16f4ea588b63a92686c1ed1a193ade69b8c6f03e234224eac8b107ee2752451c26304f209ec4514ce1891e3382754c12d11593a9622e851e9d43394c72540378ab2392a01ac037006a04a2745c007001201ba011c02305c539fe26f818294cf02e415f82188ea7163c3a9477987ee03143bc475394ce1d4a73bc4df030139b6056858d1cd708d45e941059786041404b8e7e94cf02ac2c78a66960f10045834e3d82ae3c526d7c6651b5d2e2623284670a3d1ba6055858f17110a2e374828a90df21bc435826711c921be13c826310dd38be10a8213016a058a70ac0d703053806332809508062c1a6f9c2eb076d37461dd8a749b9b030c1368e3c9b5f04d404c83ff1fb1336e73b85b0960f04b421f87430e821aac3578b07017d2fae32786470c49146624b84c08a2b146428a4be78cc215ac2d74bcf81722f3c7844be1850e21c25e9c0990ade2e225e7c56304312f26212833495b302ac09a821f15b10afe15f856308d12f0e09a80971d1639d22dac0ad04423c1c1c88f1e8b6316d431885b0976f15ac30a4bb380de04a21f6c41707d928de1da8a37075d2eb650589f70ade25ba5d4c135015623aa5d2c0c30d5e122a5d0c571100d2dee2b68b7a97370a0443d4b978912121c6d34b9188363a925c4cdf30b5d2e0e3a18725073925de009801100dd23ae745843c919b02e410c40af815e0e8a44ac8eb119a2252475c095012e25da466c099119921de475887710d523ae04a809711d51ad635a843e96ff08f42ec4525896614925bdc6130c6e16ba3d2c0950f492de633283ff087d2dc61b483a280cf04e40334b6d88060a0437c4525826a149251bc0b30705033e00980cf146d2d9613b8ad0966b19ac59a43a58b1a0e9259ac13516692d76337844296b302ac05f4b4d8cde10ea59acea11e152cae14188ae8a4b19bc2928442964318443068d58963f125416a4b1d81b203541c14b138172085a588c5d5098d2c1e08280e8960b1dfc10c4af98052058a57bc5cd048d2bb609a858f015619ac221874314cf1aac36d877714ce02fc0f885ae95d719ac574c13508852b460998ad095b3025478f4ad5813202fa37cccdb1c161be2568c6731d7e1be248cc8eb123615b448c40df81be110a43bc09910ed2b362e683ca959739dc22145258e8a1d9429241b38366147a47ecacb04f6098c47e4acb91ee09bc48246a58d4a0272564c5710ade24ba563c13901e907662a4807903b12b1622f845b040a3de400881e4958306447a8469b826a1a6a15ec4dd05791dce23a8772833300b40cc452d84e614b22f0c2990bc10b2e23a82ca957f06345604abb87ee3c3255bc2951c2905de0c78176825f04bc7544aab827a3b824c6c2b113190aa60a382a88df319cc37c4a9788663732030c06115a92a4e2388dfc82ef00b4267817694eb16947764a71892e126432f4a678b1e080238dc17b1f110cee21f871b0675298606983ea94bb009c1704a598236044c07b437b802202cc1bd4a5589ba0c3a526c4190705291e24f82e2947f008c0944a37814603da4a3c55d03c5019e21b806702511e9e09980be8f4b026446747a3880232c23d0c7a1012e02544ad47a191120264454477186d20fec654472784c6099c44945158a2a11a2373c1410d0a1132353c03903091a6633a85d68bdb030c136866b02620fdc21f87430e7e1d043bb86e10d5e16d42f681f101d115fe09d8e20891704c407443318cd63c1a18dcba91f8a2bf2110c66b026a1c9c789400384420c6c7cd833114ce2eb419184ab00062efc7e68311172d0cc6193831b895600ac2bf833108e20b1c38186a30d4e1bec7cd8221175a02f4592833100c20c6c15984871e5e122c005814d0d3215647ba457f84422d921bcc5590afd08861bc80610ca2046409084ab0056121c7468e4d02da2c742458221029a03d452a8b0504be064c59980e103da2ba412588868da33e34465437982da1b9c1bc469983121b44227819d03261a645808b5115ca154418c469980f61a642a881ed03b2027412580e1148d1a665248f5715bd0de61bc848b08e2194409084ab149a000c198807b058e1c0c3538487162e038404e81ed02a2053457f800b0ab2078c310c19304c10de624584711f3601842558a6100060cc416386fb1bba05b45908f9b090e05340c48221033a064c5848bb7167a2b0457642218ca204842ac820503c2077c008837880c312ac015806115ba0cc456681250c92046432b86211cda173455d82171c42) (ReplayFast.packedGroup 6 0xa4e40f85b2821f0a4c055810e8e4710fc1cf87230e813fe60b4816b0b653fde2fa86d29feb1a0409f8e209d0f3a1c2ee835907853fce22d84650b093626340857e99ff36240c78cfe9fcf1a047f34ff19dba18aa190c0d31722106c46f832101f53fbe211862a9e67108c07e465b8c9e196c3238a711c3d3b9e11e859b0bbd352e1ed837c98e7352c6394e9788c6119c0f18e2e9a3f023c7844bdb9dce01325ebc47508e211dc6dd4bbf846e27725d8c46308ba13025b4cdf91b952d1e53a8af916252c662cd8214961b25b407a4a3b9e6e28ea0e3c19b1e6507160e3836103892bce0f680e1110d28ee58c816912811cc62e48e968e531cc4394802b14762da4586838f17622f6a552c14714d700b4344473194762da4394800108e237f4398816b1f751cc65ed872900561cc40fc8b468e632f6c39886ff0ebe1ca40008a3b16d211c421884350aea169c1e28bbe8e531ca45eb819d014d1ca63948a3b08fe13a40a8801906691ca651d8b6908fe0ac47e28317062a2bcc5358bd7028e00b423a8dfd0df61a243948e3115492ec67cd8bb08913007c2444b0d87320e345868aa498cb3ba46fe4b0d9f322ec2394c07b00f21ca2398c5490a8e1ca65868fb7176118be3178c6d071a3192317c399071e347a1eac599075d0e8e318862f06d20e8c1ea87310e513fb609c805301f5184e3c386129fd72d14598839515113fa604a89749fcf08f42bf4a618aaa155c5304fe381b20fbc1c08fe29fcb03647f1c5ff04bd1e1e3c386f7054d1e062cc83bd0f010fbe06c83ee8bf710ac2148a208bef17dc2fd84689fc300746ec4d0b88ee342a7efc42f0852283a7eec1b915f13f6e1c98bbc9fb33e347eac70f1bf93bee1808efb1f913f4633e85990bad3f3e5598bb49f9b10ac2148419083e27f27c6c42f08563e327e5c3931f9310ac2148fc89a170e341638d0b06e710ac216854706e53ef6215842d071a151c7de871c9f93182c2034fbd9a160dca180c42f085613341804f3d885e10b479e4f8d805e0c0a7b7c0e308110dd6215842d00f60dd278fc3031df7378c39b41ff884607fa75dc4cd060d143e031850e8f17051c3c54e838af215ec28a44b98536166c32f402980523a0a25ac4b9096a11a2743c5990bb13a0e25382e2876b16841da4dfb8aba077a5d6cbad1742259c2b689f4974315ac5d0455b8abe156c32f4dbd893a05926d8c5550aa6197a3c8c4870b09199633283ff0ae217a43c84b2580c636f2591cb25164604a22cac5970b2a11a25e9c67d1d0616542bc85d8946f16342d943a5815a0e9242ece911c2d216e7438f96908b12dc42248558be617bc32683bd0d3215ec51b82db1c49211625d8e24907719d4311481f8c7a14aa408c2391a851f462cc83b4881b0e5c6fd873908191ef623e8dd88ef70b7c76087758946197a3a8ca71097d1b9679286e4891312246ec46e99d760862372c9c704c626ba287c50f1d8e3ef40d34641885e0a542878641034d1b762ab837c8d97119425f46ad9b6236922f1c5e312ae09fc4b745e384ee0a144e34353823a03e2128c8e51ede23c20ffc4ff0c5504062f985f5103e17bc2f886430bc61fac7e4882f06a6217408081c30fa206040b981ff0f7a15fc11e88011022077c77d41ff82e6030c13882510dca1b2c762834d108904062f98fc9105e0d4c42e87eb10b6142c32181011c7215fc42c87bd0d5a186c42580a11002100411881ff18ed1ab6321864d0c5617641f884ab1f5907fe2f98097109504062f98fc9105e0d4c42e87eb0bea207c10d823d100220440e880ab02ae07fc36f86dd0d5a1b2c55b8101017e026442543538ea20d742f9884b0ea22164400856f047604d433580990dd2204473688550b4e1fac2fa864d160a0f2c1a985b10ef61d4e3a38aea86a704d41a984431e3e211439f810b02d6143c7c647518be620042f98fc9105e08ec42d86690fd6142c2fa881f0522178c5e9883b0ea621542c687510eea3f3c2d747538be619a45e987eb0a1617d440f82910bc6193471c8859026a3f2c3a988109f9738343bf8df910b204d433485a710960f2c2b780990dd2204405c8e0d0efe37ca41dc5f30476216c3348bd30fd6142c2fa881f0522178c3268fcb09663f342c68855160a3f4442c83b910753f462f987eb10b63a662858669096604d474c4fcf8ade212a582c0b914ea37e457c8b049f9b19a46f34bd3821a040c31f8bd310953f2e2d382449f933f2414f81ca9f9317cc7e4822d10013f262f9835d10b23afe09b86731d7d3efe25c84b51c493ef637586cc9f77000c0004fad8cde3eb226fc66f0cca277a0d9c4df0365275e33489d6979f16945e74b9789062e5a756c50f1d590dee2ce837a972317cc5c84b138b4a2c4a57cc4a715f10dbe159836e9dab0a5476a4ecd88463b326fbcdf716b93ee61a08a4694cf299c6fc4fb5858e101c39cc7390df930c61c88c309b6336c41c78cba829f120c0a744a1894205824c4c22713111e2e269878b0551384e3378e130a511dae3b58f96836712840d94fb3892e3eae23f84c299d305b40b48ce8999f333c0b58d5a8a3311fc28c4cc9999205ac6994f91893e0d0428f48eb826a23aa751cea30ed71dac7c84f4180663d02639cc7118fa0e346394fa58942058a715c4a11c55352e7d28399071e352a7d2cd41072234e27cfc41701b5)))) (q (q (ReplayFast.packedGroup 6 0xda448a49b39f62132c80d865108620a141398a31079e0fe480e89b31f8a3bfa518c431086625ea265cfb107e2046409080f91f3203ec02d8431167a28c41938317065a2d842658611144e0e4c7d78bb8946310c4219892114620a144bd501d886204841f8811901f6016c48a8b39050a25d280dc431086a10cc5168a3106d2289a42fc84b07fe217a7d8c3f10232048407d86510c923ec280cc3cf070e288236fc0ad1e41087610e8ead0dd61b7a78cc41f1e3110162b884050c29400634090011631167657c8a748167167405983b086f311ec2e583788837106c31150178b32176a51fc66f0a55207e2e58ed68bff1064069881e804f009c51f44e5897612dc234418381b217fc78e838104bd010602084e50305405617b83c290231d2c37b8810a0270cb407e46e38dc61b6c785501182220aba2cec3af14ea16740f04f539ea60b42807c5f30c493efe199802916253d9632a86470bb12b1656281508e7b11a439e84be96173ca47e04775893e1dd2006c00d161517de00685f6961b0034586496d801a25b2422c00d1089215600688549e7300347df4bd3801a2f4a2cac00d0b293a0e0068e82896b003425a4515801a145228dc00d0a3539e60068e789c6b003471a40ff801a03fa712c00d1c49373e0068dce816f003405b4015801a0052234c00d08d13bc61378ef085df0bbc26146f389661bca6e6c11f1e712eee0988dcc88c309cc23048a3853e228a32ec6811775196e32e865a9e8b19cc7a24d4b8abe352a1f6c5f307d9071e23b81c689bf19cc26f4069801a01a25bdc66116f516d609a85b4820b19ac0824e01850e3802576c2631ec908d611a8aec9fdb034c20c8fec86ef134c1bb500d80b63b4e09d8ed2a01712cc295476b8a121daa42dc133046e216a4fbc35d039927be46683c688c3198c23045178a2e06d2319c3a70c6517162dc85c50cbd0ff650288b907fa27f24f6c395071e35224d3c6550c8e175a4c8c59709511d7e4f789a713ee27b43af899086a704541a94c4982d63122804c3fb080a1004518500784ea258a468d00704f609e4468500792f20a044464e95879629d242dc6711d291e9e099885b0f4d401623b82c69d3719bc79045939d3610f2057c593015d400e1a383649b9b10046e65001822638827ffc35f078516be2cd8216844b163c11285ae9ae7359c1c68d729edb111419a40af86d202ba245c09509153d7e118823b100d3d56341857e9d0309d474040c9819231d27a4c25b04ba04443218e209c7b016c07e421d843a38f235ac0c50d693d1e2f386670c293ce6090865e9e63166c1094adb81a2096a451cadb11453c461ab84249e1b11d46fe4eeb88ea383e0c784f189e2383c6fe4ee98c9a190c2ed4ee79e1a3882728c6731e8a1d2c37b82371a8536b637b8133046e3e5a625cc4b1b3a32d41c78dac9c9f19343124e2b87863dfc1db46178cde031404a86b488c313bc30b400d88c200340a84dd5877e1b9a292c5090a492f2e09d82ae978b142474f4bc18236044c07c462d80da18b25ddc23d0b360a6c10a8213024a02d4715865e9767157c1be4adb8502061a451c18711462b6a5d5c5f307052e4e32f83e109e51ad609883f70d69135e33a83c30bbd0ece01f830e85770aec16d8f550765135626a84d70cbd00d601a8bb294cf16945334b698cea177a4a5c94b0446087c4af4b3f8caa191c2ef4b0b8af215ec2344af38d023b9a577c28713492afe33d8f769297252c117898a957b32cc1cc8db895733ba438e43b38b320eca396c1970e592a760d08af894d71dfc7064a6382f606d242ec66f10b923362d288cc94730f64047475f84de07447788f111dd50dc615b8de10d120dc455a406b96d201aa1b5c48d056e11b40a3802d099e1d3c35c868f0d2e0dac55a471f83263a3a2bbc1a102ed15d619e802889e7156c1c144918a82131a247c33d05c50f4e6c183991acd0dde0c684f31baa3942199cf6d1c190a3622e84670b09061e55c88a31eca226a08bc1171c9a28ea08bc333153a0a3402182c1022e047c59f80f5030e03845858f631e722f2c62581f91119061e0c38bc5167e3cc4577824b06662a7414680430532045c08f8b3f01ea2bca199c1871f422f12146c187178a067c53141c787260b1a0c3c28d1796061c7b18b0a830f061c14e8297038d061e531818715de0a345e58333167e03847468a9c86672b0459f4187851a2f2c1998b3f053a0a640c38b93153a01e47af82b1128205145318191005e038402586890d390a36146838d17560e6454e808507262eec1bb8abd14c50dde146838d17562cfc3068f39161611d40c8837717263d245778f711baa2afa1bbcb3f032218341b7c4cd0ee50a3623a82b105320a745358aef030e2e4c2668f5f14c61c7401786fb0dfe378c3af8307091e2a7414681f9167d0a3638f84cd1282051451c828d17822c2c79c8bab0a8e01ec1bb857707a60dbc3a685750b1a0e9430484911e8d2f060a280790d11123e4a0814500363bbc58585490e9a123c3c18bc094d7393c5358baa9c9f3ce4585854908ea0ac44a08e4f14c638245e0848f06321bec1634e4f9e722c2c727824b167d29ae7968b0b0a9201f438e84cf08ea0ac44a081450df61d342478bc11c1229ac5314ec9886a3b227fec55d03c93fee0d78162903f04e407c46f38cd21bc437987770eca) (q (ReplayFast.packedGroup 6 0xf9c3bdc4e1061d0f961f28dcc8eeb100c1fa88b68ea32044575473d9f12023a339c099045e19cc13c8b06889b19e420e844c80d301a40da472983261b2e0d48040804b009401081288d6f2c4c1c0468b87321a2c72290048cc3004c051465f8cbe19846578393192519861c383891939197e64b8cb68afb166c5bf455382763a12260c599077a177a013c57d004e154c2aa84c0804f1b2c2be40018002009a32bc0010ee91946000873c8b8b00042e24649800237ea01ac0010069135600084d48bc300045c944f3800213ca2dec0010b7916fe0008ffc8b5b000465445738002251a2aec0010ea1156e000855a89a700046d844cb80021dea25cc001097113160008a708983000472444a580021782235c0010ab911660008f0081130004044405d80020172227c001094910de00085be886b000471a4433800237d2218c0011bd90cbe0008de8863f000432f4129800204a217ac661176d09062ca85da824f000401382e2824b000430c861d09ee1294234404782ae143a015c46508be130a001c45f098100062628431086a000480a804708b1000600180470056192432b80010bb2230c2d68806823313fc0e640038006000426580471d1a1162001c16b0005011e2628127024a0464023846a839f066c723412785ea0ca4394412585ea0cac394412185ee131a08cc119024203d417a87290ca219242188433065d011e23f84c505ea1ca43288649086204640908433014e0544003800b00323e540c980f504c2011c2e5832e808f011c030ceab0376390a023c119024203d417a87290ca219242188433065e049432b8fc1043209040e184c1006711942c1402b839e00cc0158f9b1f6e2c52015c033039e00ac58a8b091602121c23584c5039e2a0c03d82b7014e05440c4801914920384093819315bd00ae01984c50ca20484030804704c200ac23f80a702a20624003800b003210dc7e08b8d15622ee453c8afd056601ec0708127954a1a7456b402b8ca2048402382610066049c726802b0002131418e8bb915fa2dd473982b700f6051c0168e931319049e3288121008e09840198001024e0c7453c8019158a05ac56e431d890e2c2a023c06100660b2c000802b008e0c6e24381930299011e18e8171063629e407084c5005e39345ba8e73131a1c0c35180468597064c05340618066049c5aa8559103e00cc2358b548067131421a84330ae63e4c165802b03f20184528831d15ca051c019431d832e391a019c433086a13142b98f93059600ac0fc806114a2067c5a88b3d072201ec2a382b7000211bc227831f06321aec37d898d000a2ccc019831d167101862198435098a15cc7c982cb005607e459e807b0a8e0adc000846f089e01845728147005a0c7c34b86b8863f0bd439484cf09a62d4418f8b3880c310cc21a84c50ae63e4c165802b03f201847268b3280c310cc21a84c50ae63e4c165802b03f23f1459c802f167a00042378f5d0df610cc21a8127098a15cc7c982cb005607e459e807b056e1a240a28061040a06a466f4573839e2c040fc8a82859711fc0a88019014e393416581f9167a2ccc52882b700f60e4423b82c70df62a940c98ae48597029c0c484c51c9a2a2c5478a9b08ee0e3416386fd1c060b2c7ca8aae859711dc30682cb1ee215ca093c6b7024e2cbc58b81f911922a1248ac91302a118860098184824f1adc0e78aff0ab2195c09281271f76055410b81e10016077c24381530ca2048431041278d6e048409381250232132c59141cf8d6e24540f781ed1236073c7468a849237131455841cf805611ec2e581cf024a195c0538245048e08640e18e42922b1adc48a81f1162e2d5423584310b962d0c17b83ca922b2a2c464c78900551ade4648e8d0d6e07a40f38a8a8d6f1adc23f8151001623243288121029a064c1308fc11d1a2c040f98a8291931adc46481f703ea1e245454913800e058a464c6b70f122ac40f98b548d6f00ac0fb81f30d6e3eec5aa46b7805607cc0fb8b55005607a40f9815504362c042438657024a085c32881210ab207840ef800b0d6d075e0c781d6886f10d421b849b05cd116609381250232048422c4623893a130a262c78911910e161c2830e879f06746d042f5879e0bd4235cfbb02d600021e7c3cf05ea3a3417a8127024a046409084cb08b32a8405e8b22879f0bd423d85cb0b060bd42e58465098a0d6470f42f58c9219441f883cf05ea188a1e7c3cf08d611647e3446b886210cc804846b07e60fe446c446b886610c480488d507fe234a17ac46b1236244c7cc8915072e0bd248acab1072a245248dc389070e24561928b7492272ee41c9832516c111ae1e783f10ca2192422c86271f8d11661e78431086611647c588ca88b310c4219845885eb2a840158ab107120e4c54d8a8f05ea11aa265c5c905ee39ea1e7c3f10232048421980fb00b63ec426583cf122a246c1fa8912922b0ffc1f98924879f04841f8811901f603e402c8fb109960f3c48a83ff07e61944090843312fa09ac48e89b6922b04841f8811901f603e402c8fb109960f3c328891507ea25e413589b5123b377c12f49158866288c1428972879f3e6459e8327062e0cb45998b3916a20e1c1e78fd71ee6377c58044cb82420fc408c80fb00b610c421984cb122a26cc19383171666406459c4915886210d4219891d1242) (ReplayFast.packedGroup 6 0x19f47434b219642357c3078d568c27199c3094b339c0a325a0bfc17f16661a9a605cc0b17fe062c7704e238a820d641e58e229dc305b40b48cc09d93006c6ef4ec788be054a62fc1ef03f2317a757ceaf0a823b1c71a81bb1dc2070c7648b3c9d5f38d4290819303363aba770c67d167e395425c8bb89d933b1c2a08e3505f206ec57c4ec78a82388a758cf3112853abe69d8d51183e115c67a414f8036053a612c0111849263e11b898e894700a42514e9f810e078274bcc5517e6063c6454e9387ca04a252ec4c508d1128e58982df14ba128c10b4e239d26388a721c51d1c853a4e0b6816919c9390e03681b496872d0c605c16d02d2302a5c6cb8d1a7d309600780db0049300623f8e429687308c0b58c00962f2c5c5a18c248f7b00743de4e7f89de28122b4c5690e9939ee5e581cc807300e40d68e7e928708c411b8227128539ce75580111d2d38d671a8f5f1ce539161188e449c6b3b7471a429d852e0a740e24e7380760532724c50b1d3d28ce24d84c291c728cc34084b90462089c4714e45844e251271ac0a70bb9367604381e2946708c46ce49bb84da0a1c4dd48d59f2e0a3c4eb8a3291a340241ff88d48ac723442b1895a9c0b38144e38287114905762cd815c9bf7171c2698dfa9c3f325465383871961057628d815c9c3b271425989c29c0b09ec13c88be9343268413789da8dcb3c94372896e9ac70e2c6b1426990ca09a4410415d82ba10d26fdc6010b7522c608d88b089cf19542734ceb9a3e0f1248ec1e3171215ca043c0871239313e19780a29537196432585de951f313c675465f951e197c1cb8a9a9beb19fc33c85809bdb295419a4de9921e12cc48645018902135430c850082bb05744c84db18c3617cc3bd8334981b098478443e587ca30326cec23711cd1dd604580870eea077a6cbc807096625aa6cac6750bb1259e11b895a916b259c04a88b489c32e2426944dd89ba138252ac77b14aa12e2461c4cf1185363e09c8e8499f308c411b895699c72ac411f4cdb89722aba66bc28904fa258a668c8a71d8e220a31cc6391d61165633a8594999730e40708cb0977f08ec5df4bab88c611742614b6d8c9a190c2eb400388ca000a56ac50b1d5d22c608980f4824b13f40924405850e1012440c13515a921be2f78baa8cdb19b4437485591622202336c27716d9089633682248e5b211442a45cf8036173a0cbc1970e59331611e900083cb15840f2444f82aa113a15dc2bb0fa132fe3348f0e88af133c775437188ae0dc2152c133054916d633585b4960b19a470e478b856a1e2a332c26f0cc926262d28b0482fb01bc09440d581aa05f24a4cd971b3a0e5c64a40c381863bda140c949131209ec1408892996f02544524a9b87162a6c6ca49d9846e08ec4ec498992ba0a1c456494991b2276c13c89808ac7273c14388a884c3158c58e877e84472624111822f129105f60be8260923b022c09447278ab21e4212fc91d02a1076e0ed825f12ba09b44d0425f8e4e09e44a941db915a1c9c44f417d82fa076c12f4aefa00e253a576caed15dd32be80780da99533ce4584464180c61902627cc4f03e23312547cce3151e363c32f4c979116255c140896e8ebf1d7c4b34c0d811213ca5f0c5591c5d16862d0831e920b23c460688e684a323f4128488191022f84482492992522402320c5e90c8130de335856f19b639d2609c4d31dad3036140886a973717d45844929973624a2440c27b04f222025ffc16d02d233525fbc3990722358a151c66d05452fd647f8e0b12152ee60aa8161089f25042274bb7919a2be4784459d8b3a23325c9cd6902d633425c6c16b19952226458888904fe225a5bfc27111112dd61c08c4a83cb095c04581e496db099413e888696c3018c32048cf919e27323bac29902510ff61fe87751dc222fa46ac3f311a92d560b58cbe96a3063c67e4913829a052c22d8912968730340c68c1c967b08ec11b89c48303138c0c04b39831a303a599c4e3063d2cbe0c8818d165e05ac5ff4b2f832206346094b2399ae05ac6c24b17962e06440c58cf8962f34d40c78cf2962b23340148a74961319dc31248b184ee0a0c14288b08177166405d459f8b3e085246bc8d712fd2c1e2cf8218960300f40c245f98bfa17e42724aff898a387a57ec47f1c0916ce33485b28c8f195432385da89cf193427348ab880622aa273c4e70b3d235e04a88d695cb156c7304a6b94d637e256fc4d31c9515f6340857c95bb004c0374ac5804a057a0b2c02102c92ac633a84b8936f052c0a68007136d2abe22781649543083418f40b38e0a02ca54dc3950cbd2a3e32f839919c5168676485a108d128a6233818490bf217c1f983f510a5233e4678a2516da28a2545c00d1ec92a161c78399186d2a0e2ad8a7981123982538cbf517fa0e345fb4a5187320e5c6cb45a38cae0b8a2cfc5a30b3e11a2270c4e1063d2926334866b140116ee2dd85c7063d28c623585868e5b1cb422e8e048b2b16542ec49b788b605924dac0bd190926ce33a862492db05944b68dcf0251258632686430bb1076e0ed8468928f0e246b149258c3a134a490c4d308d12476005881092373e1c2ee84810b292326464809701321eb2464c7fd012a1ee2461c9611e9512fe7e081df016212fa45bc0b7076d207e0be84e6897f16bc10b8499097d204623581e087cf))) (q (ReplayFast.packedGroup 6 0x6f479086df015621e443683bd1b1d21d61aa88751b0621ec1b0887d1af319bc09a8d789b1f08f45a34d8386be1ea26bfc66f1af33a445824d7394020f444e14d67842615642344845908a26ca0bcc4cf02f133867588f5e87430e8402548b78b3222da665c1891c69123e24d82ed091d1ade20a8f16804f172417b80268243150409046ad8d6e1ab20ecc1f103b132160d48eda96d32da46708daa98930f2c6f983c496a32d446c24c27964631240c78bf996aa33f2473c18f189119b64f28ec51271192609a813312b914062808bf9199514066428c2701c635e224fc67517d619244d9434585ea18dc5f342a5893e0d12103c671054900f6103803d02510e1633683850a02239a1d5c3ab14f1355e7e1825a99cb03846194b69891a125467241538016054a001c0031dad27ce2ee8b690b0922961ad84888caf2ccc72f826685cb195c172489d93e6355c04d8d9684cf099c45282791139358e2fa89b29aaf22f425988ba9a3f347c7064ac997422b24478425980163b1a0bfcdcd04b205fa6a0c3951ac534b66968d37071a34aa673cf89157e1092657c62b1cca3e7a242c4851fc1303669e89ed18ed2f5e5eb846d08e63692550c3230c5500ce22d80329453303470648f7957e32ba129c1b1154100f601e825314523672043c08711ed32e60f88d86933b2f5c4ce8da508e6368a4cec46d08de369a444c889193522964ce88a4920b192c772488983f2369a42ac85511111cd613b82831149136e26d87349113222448248f79d3e2e24408489b99ce280a280c8f704da21c2046cd85197207e46dd403f811a00fa1f1c64d0c8614021c2c89b11cd00fe01f83e3070910de21b84c699cf12cc5004cd39af605ac6694cd78ca61892661c13310611d663ac82091fc932666b68d0f03e231fa4eac82f10620fd441b48ab9156275259ccb39186531264c08c289807339c0b58db494e334040168c32816729d4059488999ae2222408cc991021285662381f1198526960f781f91885188626a8620930305ac601497d989216fa4bdc38b1a7125ce214842d085e285248dc539123523f64b9897d13020fe44bd48d3934a23f2468c54114e1014e0298d8e87cf00fc1f344bf8ab212fa368c2b31ea5097e796825e804f11ec01342bb877a0aea283c6d111a2234a282c5050a0e1d324b9c97312e9348e59580e701ca2fc2688c32901f9302e0ce81cc91370a0c336826b1135269613b826b050a2692595cc6f1a62038c60e48ad915a0a0c13c8900915b21ec13b88ac8b0f2cac48140838106161a5bfcdc11a81161e2c38c0b03b9289620f80fc89b7136c70a8eb489c7138c18f49cd939a3afc51241df85d618b2045c1e103be022c72e48e78cda253c5bf88e68cb3191432c41e983d23ada06ac1e101aa077a218c01b0861236e04381dc82bf372c316815e90bf217c46d4cbf801627be7ba84651ef1090e4f78242990f0e5c6434cab87560ea47494c99853207724f9c9f3096627d2612cc2502c5013e02780fc8abb186430e855c992f001c3c149bb992e35fc65a81ed1a45236e64c884c914326ec46d826f11411dd63ba826d1ea1326643283f910b1325e64b81f903e2344264bcc6703de321256ec6690a51267e19f843115ba02924a8c13d083e3bd2040c0a11ac9015e20f8e3c809f028c04080fa802b013c02b801482cf08140b344e189c2160a133c95112ae099c445495b9cce359a0bec95b133e09b44544025804a082c0be45638ac6061c12e865e990f0e4c63f4aef991a0e546b64aed823a045407a49af86860be245fc6610146373c041821884af081c10482571b9a04a2451cf2311463cac45f48a3850e09b44d7418795de061c4518aec82bf2be40af84a100420d1a577c8a315de061a3aac50b0ea930c6618831e913b098c44e4c618382091a61fc297036e1382519c479146503c614d81af041603b607880ed025130d646681e51bf1198600486609863113c28f4c0b8ac23bfa12bc12904ae36725d9c5f317652ca60708c3e93730efc1dd82e09343390c0e549799ae6360a4b9c97907ea25ca4bec3f307fe25f22afc9a104f6098c4dc425d9f12023c12e825b0abe2c721e9c3d3190d2c26259852691b312cc70b48d391b20fe44694a8b862a400a542c4b3197d05867a681608c9317d432441e583ca023a26cc0fd1cb61362538c2f7162107967c4877e82c3058456281e5089d24a6047871b0efd1dd646c826f113d196632686550cb2168239ec77503c11b3e7218dcb0c591ab639e86ce8c43195c23445a5817216947498f08815f3b6405745bf8d5a3644655838d1931138e27182550c4216fa144ca71150a30c461a427d925209f44ed8289115909f613f827d11b107de0e28535036907a60f481f703d631820f4cc8d03d2345a398c49b0e610dee0418572824f0dec09382e3001e036a4c8c5591e610b661ae82d891c70ea42f04513802201bc04342d99c46150416c859b1e6219f42ec85af01623f04288872685b30b6428981c31285144e16c85411c463b744a18e4712c23d940df88e31db6302a288c51109490b66711854116523e5475785130a222c2476e85b90af6066c0a880090b8a10d44c882d91b61144e2a085351652388c33e8c9709a61e42288c5110a262a2a584c96116112ca64a082dd82d62ca216cc2d905ba0f0a64bc5411c46) (q (ReplayFast.packedGroup 6 0x12cc4f28939047628dc1148ead13f6264c1668e9484e711043a98173838206f449082730cf60d3c038813f06c20a5c4f38a011276281c575873f1c4e3b140b881731356399415782571d4a0532220c1c1037a2484248834f00e60d8422089e7140224ec5038aeb0e7e389c45e4441869e124403981bd088219bc336893d13d221cc031889b034e21ac366489b826a24f40aa852d1d8a1b343a38b5c8cdb12cc6bc885d126d1106248834f00e606f44f28a0312722c143b08e270cda226c592427383820d8422082731216149673f8a0084e707041b0844104e612441a78073037a2bac39f87451242389c3b2852513ce24ec45ecb251d8a226e0aa852d831a239a292c4ef160a27aa220c34f00e606f40e083610882281c49e8a031416243c439852d026a26b470983f108063b0c45e4441869e0d8422089eb141214945024441838206f448284411ebe226a3a9cb090ea61da244dc361124a2baa220c1c1037a24141b0889b140224e4220823b0ec61ddc77685b0924b1d0c3a08a850eee1dbc504896b050a2dea490c3611216243446e8de910bb04d442e490586c2242c4868ad511b9238e28581a6913f254c0c4889f012a238c72381891d4e052c0a68e8f001211740c28e9691c7227c141895291ab19a480544d588d2389426a862887cb00b423a8c64823f047c1f2486d9dde28c21fdc3fb10d9104e33c8412866f0ffc19b42098caa0822010c0211ff5234e09a8cc2824f1194093487d9a862352320ce731bc9057614d815c897f11ec25f45e591c62b921f2c11107c9148e30c8db089e3070c61f442188324032209c5f308250cde09a8eb886330e0c6a342d39a462cac61080e118ed0aa65e28958832f32d40cb82a910fe3142154c16b197611fc43e41979c9a32747ca8cbd08ea31740cb8c5102d632ec7048bfd031e108464641979c9a327415482d30eda32ec54986fb1bc605540cb8c9f066e1ca20cbce4d193a3e5465e84751bfa1bf470186fb1bc2377426782b1091a3df455a8319032e16445fe84f1031e05dc72b85230c823dc2169ce4d193a3e5465e847505620bdc1758dfd1976327c37d86fd091a37746f08e0305a60b440b58c51032e2ff443f8c5d08ae0c640bb85230b222d840c785e51ee121fe0c98c8490fb0aa417b862311a231440b48c7c866f0cdc19e8f41194914861798488855321f429d8cbd0a4205ac2368c5110fe0aa47268c9c90ff14ec65e85211b42321464e8c5d08ae065c5fe487d8a8232ea316cddd02f113c62678e0f17f90aa60c4819318ba133c278419f862618b20cbc317194a38240cf8cbd17ae3274646887d0a4213347048cbb03360aa427881a1031a065c62e487d991a066c0398317194a382465d819f197a32740e481a105533c3437d816b1bba31446428c5d031a0aa2346c68d1569085656680a1002e3daa0b2c123042a0592353c2d9039117ae2f58b7f1ab117ae2f58d49071a34f22f5cdc1071234e214cc29904b507ae6958d0f03d635b20fbc1f70399074e5908d371a62182c69a40c78bd6074c063455d9fca061c297c41901f90a6614c8111023a0344218427f890214bc2ae42739416281c277890e84cb1a9c58080f484a3234c128896311e209944aa42518c060944139827f129d020e068808304b50e466c98da70722326a235cce51935095e2358256808b00b403c80e1154a011243dc4cf1c323d8243ccc4b13e920462a0876d88fe188a322c1a102c50826322820910211ce62638c4d05b11ca617580288d830bac2ba40a580ee029234fcc971d5511f623a842186421bf46fe43ab9f2a108469483ab0f12349c2368dfd0dfa3a3c7d48d170312064c60d832119e10eae1d58d168843393468d43ab839e31b46948c1b032203847268d1b08ea0e84017802d1a3a33c40c98729014e331c0b58d26864300b4360869f1c063dec02582751ee105fe3bf88cc81ff0c7c2e28edf01fd053e00d8eca81f7317c6868c7c81f30bac1e540eb8c5603b46e18cd6819b191472740b78c3e186c2698a5c804b0094562401786ba005a034c033090e248200bc34b002d016623e8622802f0d5c00b40358c5618a401984871c49005e01a80171f1e112c33c842101fa03e47688f9d019a02dc71e805902fe03ac03481c881d7005c7c7844b084203e408e80351f3a3b444828bc10cf200a40758cab076d03ae7c78421006a18ac07585cd078d03ae21080171c7a39ea05bc017084201cc07e40358842404c00bc017062a00d202ec3ab025101461a58fc2806b005c7c7844b0cf210841908629062e17c407d834b0765008e39c82c6802f005c7c784210046016c43c402389fe005e5c88f8f0842005c0a78878802f0d7c1a583571f1e10841968051120a18ac7688e6f006a005c1dd80b7076e01740198022806b108433c832d0c5217c47c7862b120a3e7476880eb06be0d2c1ab844b078e00342e4876d1e9e01fc197803505c206bc25448798c563f4c19a48758b9a13223aecad70eba3dc225ac4b516d921ce284850b127d1106285844115ba28d212bc2570e79115622f845b08a921c607e85010f5114be33b847b0c3213d4297892514b921b60628e32817712e405d486b8e8e2ba23d4c7a910e621ac6c1887b026a0d8443e866f08861d2c37b8871046e0a3a435cd8310f60d8443e866f10ea21fc43588770462) (ReplayFast.packedGroup 6 0x16b221ac07d0ae510ce03e855a884f01f426943e380fa132a1ccc07d0989022603e808886f301f421a432f80fa10ca18fc07d065d0b7603e831e825301f409442c980fa2a0a02ec07d00b90b162838abb20120b2451141c5872a071214ec07d1712156a009c07d123a004c289412784da03ba07fc68502821134165841d01fe18a42aa85d11c4103fe03e8141089a1a14710835705960b141a5841d002e0d7418a84fd09fe0f8c43a858309c203fc14e85571ca606c47c182dd024e3b0216ec685028238841e38bcf04890b2e20e8f950c550b160a0844d083a1a147ca8e210b9a18aa045c08b1cc901be03e8f4f00de313a15bc1ed03de065a14ec1ad09b50a6e0968b58852f0d3c52a424b814209261418229812a03ba0fbc309068d07662ab85d082b311540a8413f80fa37ec2c040ef81de393463f40ef9f2a322c23a81cf17e637f438186a3027e03bc7c08c8281df3e546458475039e2fcc6fe87030d4604fc0778c4710fe3d2c62a40ef9f2a322c23a81cf17e637f437e8e030df637846ee813f05622a1c544814502d6322405381930f06315400384cf02ee03bc7bd8f71091e056428585e90cc632043a68de70b220b1209fcf95191606240ec887f1c8e04fa0ecc189188e05ac0538c88838b0e4c0cb4167838a021c0e441178cda341c0c58c4081e70a543aa40b78a6a3e4203ec0b7091201f205bc07d05e20bcc4a08f3715363d0c16e409d84da205a03ec07d033a0a7203ec29d00fa28ec1588941028a062404e80b716962f7423a819b03263d8c5368af5161e00b4560832101ba03843488aa700ee027a04eca3b00fa02740c480b7173a2f8c5a5860d0ee502de0b58940813b25040b58bdc80fb28ec329864b05360a5c03e8f37053a06240ce8193022e048417b85c90c4a02741f28ae315c22bec306898e813b0a6c14b8983165901f6704829b052e08fc4a0816914950186240891b1cf21712022c0611b4602dc03e80f3008a059c0cd8adb0aa608fc102809c82cf03cc02280d1016e2b6c03e8e47029a2bb42a98ac708aa07da022c1671c8e011461941679ba6011605b8d0100fa03cc0ec80451a321dfc18e8c9b01ba051c01682b6808b076405b8d011ad6092c3cf8167031235ac05b8d0100fa326c0228dd282cf391c472818b186503ce079816703b301f464d8d6b03da222418e8d1882cf03cc6b580b71a0201f411480611b46092444387ad049605ac68c8cdd0372059a079c07d1ad60de423580b70596326c6cd81d90b9a07e4079888c86f301f405b8d6b1a0208a40218dd2859735ac05b8d0100fa08a41658d9a8453391c619846b04510b2e03e8c9b1ad607640fc8247038235ac3d68249833611aa0ecc0b71b4e394c2e840f384ba0e4203ec0a1049238c45cb8e8d003602dc68081471ad6076468c8adb04960b2c0798a710f3e3b2c6c9807d0b521a5c36a42cb9ad6367c315860f12a90766718806103b2368a124ce31172e35ac0308da303de34640ecc455013902de0308da310fe02760b58cdc80c3393470482cb0a7e1e2404e80fd00c2367c6b58da70c562224307889680c339341658e09014e1e2404e80fd1ad628ec124853f0f06001c23f85cb00c231841bc8d1903da1eb204ec2cb1c9a28ec05b80a703260b2c72687891ad622246d38e091866092429f8d0114e20e6468c809d03b22e842ea8d9a873334040a38d6b1112079415bcd9307220adc03d86a48597234479b82cb0b96000c2e585328597029c0c982cb08a209243c48abd1afa34844dd8db9013a3412165c2cb1e6e0e641bc8db88733029c0c98249073211dc228853f014e0624682802d084d11467048c3c86f31e0c005820908fe029c0c985cb0e9e3f041bc8c611f3a3fdc72e84a5023a09ca165c783000e092429f80a708fe3e14690868b00c2172c6dc42499c121e245fd8e4d0a7e029c0c487830016196c0cb82cb18b600b464586eb08a2092472b8f3f0d8502de2a080b6849309241258fc118d5196e3c48e091c9a326c29f80a708ee196c375cbfb0312326c01683a08a7f1e2429f88d1196502de23f85cb016d196e0c98c5a8a7f234437540b79d12196c5d880b68a6714cc29f8c128e9f08242ac83790c3e186c18f8e7915fd1bae7048c3d01c235f20eccd01049607640c4818b15fa2ce235ec2f716c519b60c6819118290dde23a8376851715047d5403180621a220ecc28b03b1163e2448d6881cb163c07280e31851163e5948d808a5b2fdc6bb44419a96312a139c1cb037a06d207ac13b01e9080e19a83491f8506f60c981cc82e73ccc657416f929229441ca8db2813b038403c8549049638dc04e413f89d23a5c0c6819117d9023657587430eee19ac59a858f1ff1021e1ad804782e63fd413981bd052e04fc0b9868106c20d3c038823d010e086c03981c11b42029c7538edb1d1e244c4ce816f04061104023890d011a25aa220c907011a2592101c8f3011a25120b7c8dd126202360b7808d0a5a2cbc5fc408d82d602320b7c441151d011e055806302ae011c55b82b50d921b3435e86db0dd605bc1018f0b1e2a3ab425686310a9a052455a8ed50d1e13343a744418a5a2cbc5aa8cc084e7070476e417386be05ca114c18b0f5105ce0de844102e608a449e8ad5140508a61b08a4902e611040de834f16121d8c3b487610db61ddc3758e2704e6))))) (q (q (q (ReplayFast.packedGroup 6 0x8c5ea818d1731008e1678477058e1bfc39d8f95085610a401184070c1e2d3a15cc175007e3e541678a5316de2d9c77d831716b5008e23b802280030bac00041c7859e11dc01f8f9514e629a4011c0231f910636180870f0e3905d601f8f95059e0cac1898a7314a6296c23984cd06021c446f1868f0df61d5c163803f1f2a29cc167838d14be29942228a4f0c1a1c1c1ec818d074e291452b887f072e290201fc2cf007e11cc0e382b91f7a0b1c33686ff0e763f240ba8b8f06262eba0bac1c705720b3c01f8473058e1bec6f0866d02ea10b421482d506262e542228a1f074e1a42170c42f085227c41a589e085ab11cc16386ff0e763f2437d8de10cda2e645de800106260b8215cc2b905aa2d6c0e3803f1f2a0b3c217830316ce182c7e4873b0eb63d6c573830500a2104c1848a10860b17ec1848fde86070dcc16ac1c7059e00fc21783050e2a1cec7e4817509122d9c217842b05aa10441a58a0c85ab10ac2148a21082e289c3068b30838f05d416781c705aa0c0c7ed848916cd0c0e16a803f06060b3a1b9c31316b50c0e239842f06060c4c5ca8dd70c1a2d02181c19116810b560ba82d5060611141c48373085610a41a7841710b10dce222837287b310ac2168429145a105c5154397885e10b458f4389885e10ac2148a1d082e285a1b9c42914090c0e15c81c7059e00fc239817516ce3ef45d78fd91bfa2e6437d80011bc20b8632d8b8085ab071c167803f0c1a2d14167803f05720c4c306847316623f6459b42b982ea12220e3c2cf02ea0e4c1c483970572071c2448b5e85730e4c2448b62838f00fc16783f102ea010c0e384891f2a2d5c0008334838f182c217842b08521224546869708161cdc6f08de3038e0c145ad41c7810a10bc2168f7d05aa2dac24a8ac30eda14c429e855a807f05d47ca82cf085e10ac216803f16de2f1c0e3832317aa0e241cb8bb5155a3f8418887bd08be2e8c5ef8ab3005e0c0c5c38711091a1a3c16a41c79f2a2f1c01f8b6f02ea0ae45c383111746071c0178f95059e10bc21583d906062ab438a801d0d2a37641b9845f1f9d0ae67ca82b917be00fc5b782e1085e10ac216802f06061c443478ab487b300bc217842b07b10ae67ca8bc7007e2dbc217842b05722ab41918bd506222e8c01783d99e3e1a2a170c3111745071e1918bd4807f3e545e382cf08ee05d47ca83d9170e071c5da83a700022e8c33683931e762f52000c3a7067a0b844b9803f089600020e3cf95059e11dc1c6866d06e62e8c34a83130dfe071c5ea43d99f2a0b3c23b81751fb2342c5d18bb507b22f5436a81c687b310ac214844507b227f20bacf9502ea39345b78bc705ee194c5ef41759c9a05d435e817505da0bdc3a78b7c83fb378432d4175859e11cc2bb8189085e10b40ba8b6b07ba3c347ec8b850df61bf45cf8de11c060b5422987670dd505d632982cf0aee11cc0c4816b02da2b0c58d819316622b9c0a384cf005a1a345ab8e2915f2372c58181a103fa05d2346c42d05663cf4246868d0e161ae403b85450a923dd458145779f2a1a943a982f105ee0bac5b78b5716d63cf438686c502d62b0c43f89130aee2b9a3a9c6a51b422d8a352c6a50ca70f7416784771fb23e543a98ba3170e194c1c9831317a91d4e23b8fd91e1a1bec37f8de10e763cf45bb83131f962e02352c3dd1f2a1a9417b8b8517be1d3e78686d59c36196a352c2cf08ee3f64352842f08520d5c1a48a0e87bb0b3c23b8fd905d61b541ee46eb86262f4236ac2cf0d4b3f6c1898b9487bb0b3c23b8fd91f2a401437f8bc7172a1cec7e48313177901761ee805c8d2f039c59846918cb62dda345c42b08523dba336cf8d0e1e0b1a329d0050a6f386c79e42cf89d20b3c5f4832d064a0c5453b8b73174e3e343888de30d1e1bec32d8a9317162f9424d85371f5513a61a48357085e10a41ad8846859f0b3c27482eb179913a61678653174e0cf4274842f085610a44f189e508260c4c4f58bd90c222d4a329c65316e611d47ec81cf14ed194e16782e985d21222167cb8b085e10b416787090e2619b43298a768cdb10bc21682cf1bc21bec3848713060a2e9c786831116e5194e18086528cb710bc21682ce8ca70c5c5d3465199be06dc4db463d92862c647af43e3810e0d6c67c42df8c7a0b7c1f180d11c81192e71c81ca827f0a3409f463d80020b8204ec7b3013a1fda310c8b10f0117962e287e68b6712cc46a863d0b6517867f488ca8b8b0d6c2e282370b8a0d7c75f89f084c3098409445d18ada3572061c26d01851716043835b137d16f62778e1289530d5c244407d9da212a403e44d581fe0d7c4fb407d80fa1352030c07d00c1019e03e80668b7701f4627427f80fa09fa034c07d00d1009603e8024804f01f4013449f80fa127a172c07d05c900f603e803c84af01f412b443180fa10c2129c07d04a516b603e88da8b5301f4310443780fa10da271c07d09c5169603e8caa8b4701f461245a180fa30c22c8c07d0b4903b603e80ec8ae701f44cf455b80fa17921bdc07d06f514fe03e8d9c8a6701f453c451380fa247226ec07d09b9141e03e8cda89fb01f42d044f380fa2b7a270c07d0b45136e03e8aae89a701f42dd44cb80fa25b2092c07d0249000603e8000898b01f432844a580fa1712247c07d0bc111ae03e84f288a301f42de444d80fa) (q (ReplayFast.packedGroup 6 0x1860008f2680a30dfc12c837c807f321c5774029929205bc0e28cb0804f1864030402388f6109c234400d8b920482000c00d1c0e0002006c487004500060748313001a009c54f8029004e0004006803f085e0d2c02880f701ce2302028c029010a009c074803f00a2019c073c0e31779019e0008067007e1c7437f873b085610a420481d715e1021601380e9062a2f1a013c001007e019c2158429004e021407380e30211039e074800d00462a44175857514fa05ac3988aa8810b019c074800d010a0c5455686d50e39021601f842b0852038c0868408804f0034551800101d2019c011802703b22ebc1ba86950dfe1c7418a8bd4804f00040748067164e009c5e8817502d22e043608ace804f008c243806705820bdc2e487388003019c0738395177a0e3c5d780011702009c0818bd0804f019c0738395177a0e3c5d780011702008c17b85c9004e09fc3a7808481cf00340338aa3153e0e1c54c80011522040c55480e7021b07f439b4001800203a2081c06708e214dc6fe40e7804600340338aa3153e0b042158429004e180c20580e71fd503a6074800d007e019c215842902062e6454a80e3072a0426204873b0dfe0b0a081c0e9007e019c7c687151bc61cec37d8103058600fc7c68de30df600340338109021a2a4c554410d81d2019c160810d0045042607480670582008c1ca810917a2043601382f70b9209fc19a41099526019a081c00d00ce00fc5de8a9f072a1a2a074c029082203a4014842f08560d2c20f88c481d300a4222800d153e042401f4029805210ac21489fd085610a40868029885e10a40148a0f069227c2014c0e906520c4c0818029024a019c01f80e1071e2cea014c029038d049607480230aae105c3c8410981c22d02081c00d00ce00fc54a8aad08ea3f62074c067058203a4014842f0852231c7ef80e7001a019c1608fea81d30c247ca833481cf003401f80e101ce2a8a014c00d1a2200a41a48fcd00520d2403382c1085610a419a830913f902160068067155a0e545ea4029885610a42178a170a5e003601180e90aae1e4401180e90aae39a40428029001a024403382c1085e10a42f983ed082e046c58e83350a9e120430e84f7024a1964234821909fa16a41da8515132e08544f240e9801a021403382c1004603a41f483350aaa0632074c085001a0fbc20c81c7010a105c1f880290122008c2b2863b085e04240818635085208ac07486b30f0a1854103422b805210bc214822b13620d244d4422b805202142148417085e09d4103ca1d06922812042c085085610a4014810d885e0d2450b4085885610a44fe802986960d5c217842b13c62aac050400d801a0d2c05080230626003400b828d0cc20c3c5308790801b0c4c0488023085e10ac21482c705d2285c0148997054a003411585991e9e02841718a4701a63fcc6f88675010a123a006c42f05d210a4189835914320a9416382db0052265c2158a17061a0244011822b001a25c40508a1d021a3b4c4e4410d821a09ec10342a588520ba42178029132e10ac50b8313061a0b1c04880670582008c152821505c2155c11584e505f10a9621482e9085e2792115c429085e286c0118565020618d411542158046159421781030c6a10a41de822b143500a617482c70572008c706802914ea0b3c10a4029858e0ba415c88cd00520d6416a81b105490b56217842905d210ac50b8023058e0ae4466830107c238344b88a0f0c7e040c086863509a60b52180cf090e5237e2174c309085610a41a489fc85c3008c2b2842b020618d421483af07aa0ec4326811b07d608ac51742c7885610b42148973061228aa15cc313004637242a7842b085a377c003800909d20b8478e82c7057227e2170c0231b92156431f842f0206043431a84291cd239bc1f0830905c227944b28df509c2374473589e885ab39ac50d42cf8c7e10bc081810d0c6a10a41de83b914363f7c7358970858f008c217842b085a10a41878a1714263b7c1dd8df885730cf4784418d8e661e42033c06706920b3c01f818d0572019c163842f085610a42978a16859f0d5c03342c7951a0d5c217842906920b1c46340f7882a034c09e80f680cf063415c8a8d007e019c1678b6701c6071a167c42f08560b3c1a5841113c50b3e033842905720634546803f11720b1e0708b3080cf3f340c6842f0856019c09e80f701a60d2c4f14067831a2964217842b085227f44f280d300ce20f215cc18d064603f401f83230572071c07180e11689071e2178429038e0d5c1a488c685730c4454a8f8d0e221a3c32d82e91521071e217842911660d2c45c403f807e28f40c6ce8d004500fe011803f14d229940c68a6f05ee009c2e4860304fe29cc0e38a5309520f2a0e3c42b08520e5423a8fb4831b00fc534818d14ae071c529839502e9071e217832506223df45398a5b0e121c4c180418d94ca00fc534802305d606341c5839514be294c2ab83a70f1e3aca0c6ca6505d60b8201fc03f0646294a01fc03f00460e3c52f8a650aae11140c68a6f05ee11ec01385c90c36187c1e08399075213120c6c47106520c4c5398a5b1faa0c020bac537131900fe1918a530626296c194818d14e5008e0ba8023007e12241788a6482eb0c9c011c03f0046073c5294023804605d401f82cf0726073c534402382ea0ae40e38f95062e) (ReplayFast.packedGroup 6 0x111c0a141e9846209fa0e2cf950da5049e0e2812710a602844648384824f049c0e287b9014223243fe80ef05061f3411881e91f2a08f46ff81930115049e0e287b9103a028446481270ff907160e28ecd070e21341a2813b038a06dc2f28fe7101e055c28587fd046204d433788530842016c42f884b042a2074742808302e23a740d1421583a21b8c77841c5868a1ff43e68fe71f2a0854429828509de07121eac0e707633e547f743a39c7a006c027438786ae20e21c2c0ef0f720a1c3fe437d9e2237521a2c5c5109d0cb62c98ec48607028444a827e85a7171441542c38462259a153c5d30585050e155814284eb0e142fa8854844f089c3fa4229850e08a20e4c12d026a1efa0c6cf95136618ac20e8ee9031a11fc127411981fe08540e48bcb0231072610a80ff18160aac11e84ff0392005c2118365065a0c5427b8f030d9d07a605088c904fd045e0f481171855062e677818b183108e628a8a8a84030c0c13a41e9822e33fa0acc2ab04ad03fe27d8214818b210c0438a050ea2271a05fc9b51a5d01961b088af012a257a02cc159000e32fa023c91701fe249c02c866b026a011c48f8e6d11dd0166023891f01fe249c056892b00b21a0403287a903d224b405f88fb04020fc420b8917124603141d18e750e861cfc395872f045508062fa87a9008e247c3138579122e21dc050818306fa1dc449140bf91de24ac03287a9008e247c07f8927026a02b404a82010d5608c405f4201925601943d480ff124e1ac45dd891683d324ac03287a901fe249c47782311c01019602c88ef1b1201944968423070d019610d80ff124e011c48f80ad1b5e245a02cc0ff124e394448140478faa011c0438902808f011c49383e31d7d011e02c80470fa901664818059002e24b448b806504f623ba032c059002e24b43338133054e1bc437787770ede019410081e9125619fc35b89231e8e15c4477420180ca016400b892d0cce04cc15386ef0ede1bc43bb83bb125607a611c834480cb016400b892d0cce04cc15386ed1c4e1bc43bb813d0f3a0fe449180d306960b4c488892b047215ac5f385b1044a18dc2c4858b11ea184c05c846d02520ec476288e100ca1f5207fc357121901663d48059125a23bc14382ce80b323bc11887a901fe249c48b86731206028404a805903d208f447a80ab05362f0c35482cf0c621b641008edd056d07a648b892b0ade3b7413a40ff859e0f5407f890281f703ec0f4408981120c621fdce4d12260b621f6c1cf1da50fae1898fe284570fec31b822a85df0bbc7af43e9835e2be20f8c2b703e203ba0f6c1ed032e03bc0f78c6883db07b468981f9075507b60f68cb887c319ec46f43dd856611bc349436b8aa20daa1ecc33d06690f5613c82770f510f3e1d98d56823f17f440f40fb809603ea08ec11d023d0f066a0895a876b3bfc068856104b50ec60a3887a875f19ec47b40bb81760b721d4c29f10f90e6610d8ce0872f063c46142c98b4a0b221c7c6391d450e2e0d681850be20b721c4c66911b10e1e7ca8ff086ff3be40798b9a86eb3a2c2b943738f4e24021b1c45b08ca165c4f94329814204e42dd400f8012003c3308b0c86430ef41234319853a0e0a044c97701110c4658b848303120532186c543039909d643b82748613199c3c38f46860f3b6c66f81cf1f2a029c613430588ca117c0b18b0686072b2448c42f3809e0282177c5af12850ba63d080ee85c3028413f819f833e22d215ac3cb007507d64b8876b12fd038e05087a104fd016643b80a104fd012e0fa81f3032d00ee02c8d4f1c12332c01d804b1aa100ee71a8c1f00b2353c0c9803b19ea34bc23e8d3a80b3393469d8e350312012c6a8846d15261bf40cd8193183e33d41908d2e8097067471a403b9c6a062401d854105e60c9c1888059098e00ac2618c1f06460c946a28ccd093235346a884cd028a012c6a98ee90bb63c6c305883b0d02281475f89c6809700bc15a848504fe038c025869d1bc61a241838f5900ee0f3418c42db981a27b44bd42d58b8a1ff200ac01511610b4e1dd8f18859f2254163c0a101dd0b0e15686868573338c123427f858609fc1918c7084ff0b0c13f832918f509fe161827f06562fc213fcc6f057231e413f80a68573064423a8a930dfa0c840b582b88587073c5f882c718e20b3c63d847518de064416142cf833a0b3c0538c78859f073c5f882c718e231dc54987030d4605ac622887f18a6066463742c7879e134463d852118f211b4161c1cf17e231dc63782d301fa18443d4875d0326314a15fc7211ef90ae6622887f18a50a9615f859e84ff06240ce819b032631ec6378bf108fa314a13ac0a1032d09662b88196849f126c17741f789360e640fb8e40804716dc26e8022804f093c6ca80270199093e29c8ca8845702b45b842199f2a3d7c10ac423040f039c31541fd8c36187c16e41c785ae01b428e8590804f2f4c27a84f908ca009c2ca41c5814e1944591419f812e0264445418d833e0d920bac49706c23eaa0b7c8e912de13bc4b541698bb225842cd8bb8824b0ac41598d8a821f389c370824f11c504362bd85790a362ac2023c363008d042604a827901dd040e23d8399098503de227816281e7121c07384c8819f002406740e9835a39da073c57b029a3a3402d8f328003000407940858002379a033c001021d))) (q (ReplayFast.packedGroup 6 0x3e540b2821b00aa19c41af806508463aa414786f50d6626cc05083f102ca021c1af85f504ea03bc43b8111113e25d406188ca80cb3e54315816480ab021c1af8065120205947ca88a5017604e410c8073069e108c02a80cf066a396474783110bfe0af43bd82b88177021c050835f00ca25744e58099115a03ba032c065010e0d6c4ab406582ca019421180ba81d306440c540bb9f2a040c032c06502ca19d47ca808701760fc405087a10c5209d407740bb81d2019405d816f026a059430180871f2a07543a1873f0e4a389c38c80eb04ea09ac14189b3156222a42b28e83021a1e841cf88a7049e220c66883771d8903ae04380a105d103a609a808706c203a44e980eb0b0e22bc24583f70d5e1d0421e40eb82ca019433a816f010e3e541b0821901ce01c47bb89a304d6081c1f88345013223ac05480eb01dd081e7ca810382ca081c03240e982ca019433a8f950be603a4073841a81d30d840438587059d019605d8165010e0d840748bbf13ba2bac3a1872b00ca274c0818587115e04141a24103810e0d8409c8a9701a601c41b381291e2602e44e84065810e0d8407489dd15d61d0c3bb8bbf017601944e885b5068901960b2835f010e0d844ee89d700ca0d3c043835b00aa091c7df4065810e0d842c388af00ca1ad2074c13516ba1d143b2808706c20d6c1a789c5137a387420340bb826a021c1b080bb01d20d6c1a789bd0a1238746fb40e993ba08d44c540bb810e08fc0b78165010e02ec01d8219043e040c13b80a1130a105c3d140bb82de021c05d835b130502ee0b28675010e3e5445280e30272039c7bb807300e20c4407482c9054a039c33a8f7701d20c7c07586611e9e033405d838b1d7909de04383610432087c081894b130e0a0c30b42519b2a039c071416f810e0d6c47f416587c60d6c043816510aa05bc12880871d1e32dc077425186b605940b7825106c2021c42a835f1d1e03bc5b2827d11ad0946043816510aa0d6c1b080471c1609f20fac09901dd05960b2835b03ea021c1af8bf482cb0d3c0398f95114a059419a8dc500e603f403a80710252034c1d9845d1c6105960fa807102de059407680ef013217120b2c3f106b607d40b780a902ca021c1b084df0df209444e780991e4109466d785c48483006c194416586be0d84292816483eb01d4038807302de021c1af836104a23a1422c8091015207d413b828513b63a6c4ef41f5810e0d7c120416f86b60d840b7808706be19241b0834f055207d44ae42a9869e021c1af864906c23afc154895e82cb021c1af83611382281450085e302c90ace12f83c30bba0d8c5f089f284fb0d7c159834f06be09f475482ef1d4614244f242ef86be2702159ce7f12150a9663985c4853b34cc60e8d2b17b62a4a130c1751ec9097e25180b9145204a212ccdf9162a02e4130424f9c922f1449a405d80ba0e0a120c361008e3a6c1b942398ba63e5411f8efd1bd90326266848d056611b43a682b31bc61a241b880c91d75081615682ab09c600f60d5803c82c3081415582ad02c1089615186f10eee08920b2c133071d029606e80a4823f0ffc2b88b83066d020671a819d0bba12ec25b86471896020408f8704810300ec04090171c1a1a044a1408180761774040829d128502060148c4b0bba12dc77486470cba166c5588b191e620594089844d065610642ae8080842f026412c411f8052312c5ba80b914d60a9451c811e83ef07dc0db80a683ef1a0410b8e21022607dc2d7849d02c6001c11c81c31bb508e610b86811c42044c0fb85af053a1db20fbc2171fea39340fb8de50d4d07de14e8681042e388408a8ff51c72070c015836503ee11e4519823883ef003410b8ff5053a070c71c819306ca2eac3408e21022a11fc7d58fb30482093c12f83471e920c4c0fb429d85ee085c7fa84bd0d0200343c484bb1c9a191c80b822708663ca47304217810e085c1a480a71f2a1e0c00582170f12393411e85d5036e003425e884509560a740f089bb05dd084e64c82b704250bbe40488050fea1f6c3fd82ef02ae1b1c59242ef8cc61c5c70b850912650a76340829d044f312c0934217814e021c11e85d50f12003472682170e0a312c0e18126842f021c2ea8789001a26ec3fc4213875607e463141f78c5607da0e0c1ad09c5040e117821f1131008e1ad8102801b0034001803b00463d7a081c49100471504109802303820e140818231044d044604b80991125008e01181cb02060d6c0068003130600ea081c023042616dc2e18003020612dc717855909ca04440e58355042e3b8c08d869f0b5d085e28986410162085a088c5b70006170c0888ee68427000c0068e34822316dc2e18003001a190471a8e2102223b8a081c00308f6188c2618f310b86040c25f85f51fe5008e2db8003001a11ec17782130046188c71a8f31042e048c0da817b097d084e28d81b11321008e17784b70046000c0068e350426067423d855909ca146c08f8b0a8427000c25b847b0b6e0de42e182130362109c3c840238b6e170c001847b004613740d88d6685df003476e8193036e000c2048399024600ec00182ee881336f4003847b02a10e1600183848733000c006847b036a146c2ac839900750de62bc851b06f1000e2e580a7048e070c00142db85b609fa203c5090cd214aa1c2c00d007506360dc818c842b) (q (ReplayFast.packedGroup 6 0x26e0628a0a812706fc2a0891319a50216040823d1ea9020604081c3010a020401187cb047a073c1888683037e14d425c818104aa3312042c079010a021e01187b4810b02040e18023020621043fc8283020a20e2040c0230086209a03cc0231079010e021802306ba20f2021cebf00860a7c10d8b3d01fe15042cd851104ce382a021c2370046210c1e883ff008501de050813880870d8441c40178086020403b80790606005c34080770afd01e6040807914010206118896a802f020400b8077167a0c0a040c0810476281a040c0771c7201dc15a4017940e08ec5038077002e282401d83c7079638e44e1808104f625aa040c13d068a15ac03b82a302661df411286ed0dde18dc4ca8e270ede0bd405c8b1307f205544ff80d3069604a44f38b25035e24ea00bc219002e0ad203ccebf138501de03b88bb12d6020403c89c3010e28240e78084810f3e5410d80170c560fc46b9408582660d142b8827b1ce202145004081810225ac03b88bb0126073c043409384c609ec4d58a0901e63be2043c1330aca01dc45d821b05421bd43a380851e8a2802042c3451556005c4ff8a0907f20c2203bc96b00ee09e4040c9c300f3021c41f4077868a25ac04d80dd058d010e1af883e805f032434e402d81b233540a280851a663e546c280811c9a35a415880231e1a1bec017868900ee00b40c48b511d1e052c76d814d01de00240d6845d00f2061468982550412081418682dc805b02047268d691f2a361478680d919aa00bc15881450df61a2423a802d01260e82017c0810086360401780d6805b020407780a5005a1c7c67e40a581de006c7268d6901023e546c28f0d0df6036466a814508ea0ac41d080a50d110366040887f19fa3e545a88e4d1ad20f946c240439c9a35a47ca8d85010203646c38ad319fa010c38f80ee81b3010c74680ee808704846c38f951b0a02047268d69072a010c1f880e503ae0362090cf951b0a02047268d69072a1c7437f873b00860fc404880e503ae33f407e85650c1618ac206840f079a10e410183fc810b021405ec0bd01dd030e7b68364810b02147468d870186073c6148fa117fe21fc67e8b51024229fc6b4412185e235ea042c58f1f4236145ff81cf185221fc5a88cfd099e00b40a38e8d1b0e030c5a482b1024235d412e85cf1a2635ec2a486331ade3c3422b87730df6141430486050e9a124c0424121871a2ae2081c0230f95036618d8cfc81af0c4c6b840c388ee11cc6b483251b0902060e78c2880eb3d7c4a18e55097101a676f806880e7064c7c4406f8cc201ba038c0230395019602982b70c5e084a02ac1c3037e029c489897c80a714b4077402b8a822c42011c02306be0d6c1e580710482015404380c3047e0204038807506b60d3c090807300ca062445280d701ba014c2ff802b0dca0a7206bc087018608fc040807100ea0d6c1a781210205030e0118081010e01c403a835b069e048403980651f2a22941af83610172097c09482a702ca05bc061818701b2035c52a8bc882df0194011836106be01d40388081069e0d6c12f82a700aa06e403980530bfe3c142898319176d05960948661063e028407680d30471048610d825f128500ae011806506c204840158bab02ea1804228408186b63ffc011c08100463fb402a408186b602040438cf9007502060408e8d069e01540118081037201941b080531fe60a3428f813e8047021c032802306b62cca011c0810046334c4528081004601547ee82f91d1a04e60cf80ee810301c4120813900aa06e403a8071010e22941b085c502de00ec0b28f5f128602045a3802b0a6505be45285c5027201d4038807300ca021c11f8d6506b60d3c12c844d070215720b2c5dd1ebe00ea09cc8a518961712086c18701dd030e050808706be03bc0678ad10f41019602a80c318c2030c0328675010e3e5408683130c5217cc11f8f2f00120a5a086c10d00ca039c050835f010e030c10d83f102221734301805503123e544528c9519660dbc6514111819e0f443d0410d9f2a229403983348187030c7af80551d9a021c081c35f01d63afc07140c380ca15e42bd80c30a36195402a8ecd010e0d7c03880750046040c4a18e8306b60aca061c0650af219d402a8ecd010e0d7c03880750046030c16e85f50a7e040c4a18e0d06b6135a081c2511d7e03aa061c59b0b72250c01d406580ca021c4a18f95019a019410d835f018619d46b18d950bb621141e1834f1f7d030e7af80648177312c2ea85be80cb01540ff8f95014218ac1f8835b00ca021c1e880e30f42091c0778d6304cd01961af806501d6021c1af80651f2a091c6b181db019e0b1a032c1ff00ab019402a8165010e3e541b080bb04323d7c4a181671c1609d408689b28177015475f806586be0d84032835b140101961a7835b02ca021c452835f00ca02ec33a8e3507863dfc061826105ba17d47df822301d604e421180710b8a0b242f540eb8142033c13f40c386be0d6c0328e350786021c05d834f02ca0d8407380a10186033c13f822309463efc5898d1f03663e22067c1110bc1030e1ad80651c6a05941af80870176039c0508f7f078619d41a782dd0bea09d40778fbf1b7e21dc08882231a12227c4ba81d1133102ee4ec82b480cb021c123835b02ca021c1af806501ce0284485896913e21cd40fa4065810e) (ReplayFast.packedGroup 6 0x7c400f857d093e015409389b30e5a2ecc066869912c2180c1ea80a104260a2405d805301c20bac0cb80390722318c6478c91032205242a484cd07b900e61c68ca1195a13340c88772804f00640118f95136607c400f857d0e5a2ecc24f8055024e01941d880a0803f008c1ac8019014a07fc0118f95003203340f88699077e26cc4b080a100e208fc3968bb3043618ac1f885ef0bea0bac178832b022205740cb80ef03b60f440be81bd063202ec4be828903de1154317801e804700647ca89b30bde17c401c802716da12d40fb80a50eda008c1a34027804e01d40fb80a500c601c203ac0191f2a01d42be849f023218ac01380a100720d1c189815f010201dc0cf82b718d205ac6214075823200647ca89b30bea099a013c019004e0154021823e80c700642ea818c80730b2c00cc00d0af600640a8401f9926326c6478c6306d6315a00ccf950072007c00d8375001615e433a86290be60e0c004801900c6173416d80e70bea036c7ce84350af60cd4291833d069201f403a865701b101d6662865080c700e41ba80e70cea3e54314886f1c3e148c1a4819e80730f8420e80a90af215ec03a8e790a36145428183f106ea039c2b2803900c608140dc822f07a1018e0e4809904f20554127809d053a09d4337843d15b2018c3a1873f040e0cec3928719059a0e7419c836705f60fbc784806782ca03ca01cc0a90af215ec03a8e790a361454281837501ce00e413b828304fa04e4337826d1cea0a3c39f808b1c4e05c411881a502162f0a01cc0e7039202a41ba8099014215e42bd80751cf2146c28183f100720354148826d03ea0aa40dc80af087a018c337824d0e960cec34d8067059a04f40e6823d0665035615e81d1059e19bc56c82c7047a07a201cc0e7039202a41ba8099014215e42bd80751cf2146c1f8808b02e200e4057c1c905520cb40dc403982e200e4128832d030100e60b8850301aa3b1414b8fad007202ba06ac6c90d9a1aac3a38b4d046209fc14d823d0469022e2bc808b1cba08f480840af82d605b413f85cd047a128460440a98152039c10940a98af215ec03a8e790a361454281865507e20dd42b28097025a08e412082a3052a018c20e830d087a19bc3a1873f06761cac392872f059a0e741b3841701fe1de411580a9076e0c3a03ac61b09a6129401d84170c36134c03a82af025619d407380a11c7215ec16e85990b2e129425c83f106ea15e436e80d5015e054c07f8369061d054e0508097194d02be442888f1122224c057843c81ab07cc0f38c6703c203540a940758c3619d419784a509a601d401d437586ea0f8607383cf81420d8c077437581ce097c1ba82d504f20b4a1bac055024d045608a8374823f026408f428d9fca0f3a0f8cf95108902e605c828c832b15940f840459f2a011201cc19500710f4e7ca83e0860b119c18243cd843618f21e4c441005100c60a3803085333b2414c43b38ada08920b2c36902c90436706894c807f00fc1e940cf830e04340678e0b0f410e7e66f8e4d05b10e662aa85fd08d10e5620c8e3c871f2ccc03b438b836201c203ecf9d00f90e1e12984da84cf099c03b40b981ce3b7a011c0230171030e01180c280df008c03742278046089a1c2c023070d049e01181268393008c0e4437f8046213210ac0230429050e01181428233008c08c4089804602221bac02306e90de6011897686ef008c325409d804602721b9c0231071004e0118012837b008c0de4273804609ca1b8c02314850096011802486df008c469436580462752134c02304d10d8e01188c88203008c080436180463d5a1afc0231e690d6e0118e8a86ab008c428434f80461e4a1a3c02306c90ca601187de864b008c3cb431f80461e5218dc02310110c6601187f68623008c3fa430f80461ffa186c02310050c2601187cc8607008c3ec42f580461f1a177c0230fa50ba601187c885cf008c3eb42cf8046208a163c02310150af601188208573008c40b42b580462092159c0230fd50aa601187aa854b008c3ee42a380461f6a14fc0230fe50a7601187e0852f008c3f6428f8046206a141c023108d09f601187e484ef008c4244275804620a2135c02310c5098e011884284c3008c3f1425f80461ee212cc02310a50956011885684a3008c430424f804620ca120c0230ff508e60118804846b008c409422580462102111c0230fd1087e01187f08427008c3d6420780462032102c0230f6507d601187c083a3008c3d841cd80461eba0e5c0230f8506e601187be8367008c433418b804620520c2c02310d1060601187ee82eb008c3cd416f80461e620b2c023105905560118830828b008c41a413d80461eea09cc0230f6d04ce01187c48243008c4324105804620da07fc023100103ce011882e81cb166c45f40e3986a0b9a06cc16d0059035e07183d101d5032626e834b061d031669a81d7183902e60c989a0814b008c0e6409b85621e347864093837e0fea02ac1c31dba0152047c8e911f2242c48785ed1211015629d8beb0cee403c049808f03860d841ac814b001611ac02a8838812714ec550408f83863a3a021c35d008608c4040c0230ff1010e02180810386021601188268103010c0118827010a02040118f550206024c1e58df90d0606fc29a89890b3a1d6404740938a760f243fc8093050a09ac04d837f1031)))) (q (q (ReplayFast.packedGroup 6 0x6247c48fe51fc6070402040438086007c09b4115822a10c2021c121087204bc08b8189078a04d409380c7027a04c45bc83ff0e821abc3b78133008604b2099c4ef08c22f14147413181fe04cc0988271056904c633784011cea1d0415a80971749010e04b8e81008504861ab81530262055c1ab826b003e04820abc5a7026f0d5c09783c4826313bc09b412f822e0ee409781b9022e0ef41dc812f0692072409681391afe072a097c1170496000206cc1cf026203e409780d9199104be07c8b43032204ba08bc1cf01d3000409d8f9503123b740a68e8f08ba117c0ab8aed04ca14fc074811680db062403680c6827b01b407c81891c8639640ef406d802e04f4259806d0376024c0b280f91c86169c248818f027a169c248802d032204f42d38491039e30ea036c13d0b4e06f424880171f2a03e42598ce91ab60ab41558137005a098c04981650a3a01b400080f91f2a33a46ad818904ae349476e8e8f056d063e09e85a70796062405281ad035604f40c48e39055a0aac76e8e8f0002095c0f684b3002d05ce1ec816481f703ec0004157839e154a0a0c1e1014904f6112801f04c606ec09bcf9501f206240538001050a2c8a097cf9501f233a466740f99f2a03e40c480a51d1e21fc0e78e391dba016408b800101d3065409780e91a2a063c676412f832a305c0fc8bee81f306247478189026e073c7ca80c7035e06c40528131025e368419a80011dba05344db814b08b6056c004800b01f227bc15682ab00fa37bc094817307be38fc56d8ce6826f0624642412f862e0c4c0c48315018e06bc05286cb025e3b7415682ab136e082c129862b022e08f4000812907ce0d241d98262825f04bc098c189014d04be0c485ab0d960c5400080f983123b7458b80c980960362061c581040102066fc80f91e11000600083570101000600082d4804f39540068ee88003030c17a8001061a04f40138319026e07546d6874a804f06dc01382a28137016c09d83a28003000418683f107fe0fcc0648131025e026c44b4131861a0ffc0008213061a0c647a2874b0dee04dc18d8319003e201c10c8f6681930c341f983ff0002030c3d488f111da0f4c05240278002030c186802707e20fcc09280c9025e1ea41e988ec825f07142f98ecd11210326092830d004e0ffc00080c3112e23c404dc42111f9009e0d08071027a009c403830d169a1d143b28388804f04f4000830d0cde030c17a82131b123f9c10d8ae906221d0c39f81571752020436d8e2700b63c545928091061e188412040018192201c00f830d0802009c09e850b026207543a287650e861c943a380dd0cde0d3c18d80a106c628fc29480ef096212b427586070c1a00041ce87230a96026a013c2a3004e05041868131027a10040ea874b0dee0c64097831a828306dc06182f4804f009c064c0c90b4e3d7a064c30d026204f420081d50e8a1d943a187770b65030e09e80c3003e201c1868aeb0e8a1d940408349160a0902061c31b01020c341a482410a1204d42de83ff05a9013e0d080c6803b38e4049838503d21b9c6ea8f6b0776170400e804f07da060c0498e4d114600fa027c3ed014100761a580930dce3dac7ca81410d0a07cc0fa81cf0cc20324061801d009d07d60a08a2506a60c9c226865e83e7024c04080a1042e098a0f4c0930822107c1be81e900ed07c60408287010d07be0db80b683d30204043828704c5079e20f8f1683c307dc24841db86823c1a0d9c02d036603ba049c4d509fe024a086c21b0219074609e856f0255073625985d083870d2427841bf80b602920dec189014906ee13184ef002d04960d08070803304945b48019090e160c2a2860303263a346018d991cc6340c0d98c588087010c16741b3808622720d2c0430715005e02180168187010c061419f8086089a0cbc043054d049e0218126831b010c1a2408980860222023c043008d062e0218376830b010c60040138086004a0c0c043037905fe021827282fb010c1b84179808637a20bac0430b4105c602183a882df010c26f416d80863eca0b3c0430a310596021834682bf010c13b415d808609520a9c04304a10526021824e827b010c11c412d808607d2095c04303650446021818a81ff010c0c240e78086060206ac04302e90336021816e80e3010c03840c78086059a052c043014902f60c783e48177010c7d9843680a7010c02940af88ea384438e4093803e107433c803480ab121c729858280870d64021809300aa09140dd839e812701541228da1136e0b6202ac0bd00aa116c0a64055817a015422e814c80ab024c05782ab047a19f40e78535018e01544368aed04ad015672680af012602ec0df823d017a0d3410d805506ba073c76e8edb029a052c7478adb08be001c00588b101fa0b8c20c8a4d1c56312c7e8875e818f02bc0df8093047a0aac05e834d00aa0d740e7853b0206368476d814d02960c1c22f835b11461cf41468edd19ce0cd205ec1c3015d024e05781c3012602ba05dc1f7015f02bc05d81bb0086337a05dc0af008626da057c0431c9a08fc16c40a989ce07f204ec42700d2007c3c8408b88c6117448a407d870e06d203ac17f1bf1018e05e8d3080a707dc0384039818e05e2013c01f100d008e705837e803f00640118f9503e2033434c82f100323e543158313039e009c00c80231f2a) (q (ReplayFast.packedGroup 6 0x3122019c34902e9008607c81af036e04a40a580470f52002400584b3075e08a4497401180860ab410a85cd0b0200cc049861b0042011412983c502c62edc008855700b901162e68244807f08540d28071047e06bc1ab81a90416056c0948247003e065c21283df00f900e605080011c9a016417c8af9007206dc76e89ba8073393417c8e2d00b2000412389bb0b8e0272011c023055a194411e80391e5e3b7400381b71f4a01a201cc0230002194411e820b041a21fc02680f90c56030c0db83571892097402883ce8047016443f8e4d0002013402d802f06ae00e42e6801f0ac600fc011403986ae00bc726805b0436017c0ec805506c20d5c01780390089017e31581ed0ac600fc46784b3031901463ba80051141010e0b081af0362010a026c0f9039e393417c8af9009a06dc7478870809b393417c8dcb041638b41f484a700b2091c050800106ae050c09489bb1e5e121c269800900160e642fb80da80931a040b44045831a3aa40b886f3139900e61e080ee80630144000804907e204d402681d50e7e1b8471380730a163b3c25684b11c26069c59281a300be01140a384cf062601ec1588a930df6378c018874d1e8200e407c8c0680732a4c37d8ddd00c200e203dcc05185e2be415f8c2c80c3133c54987730df609bc316405180920fc409a804d00e6142c0b58ece80933e54039833505f60144287804d0436142c337813500022d7439f8e27034e042c7908091012a03f4043834902710116039804d0a16389c0d1866f095612c425680c7031229fc000804500e6142c71381a3099e051c024839704de17a4030810f1726153457c86d11ac10146026813500e6142c0b58df6809b0144002812b02ba007c04b80ad01fe0134000405180a2394401740518156023400f8d8f00f60144000407b8d02166410d807b03c2177a055c08d077a005a046c0050255014607f8051022101ee2cc80850162177a028c0ab009b36bc0c6400580a204d433584430e7e389c3a187770e5601cc11d80d5019a01340ae858d04420cc406f86df074a01ec2a3846f1ff212bc59282d10da21c342868a7b00090136046805100e604d4335844302221d44017873f0e321d0c39280c70b4e0304784818d06ce00040e88099023e0e7402680fe81830b34756801705ae057a026cf951d9a0134096405189662174039402781a201c456587490c9a190c32780270bf201642eb80511d1a3bca05ac1b700e502ce76680a4809b0fc41fb804c812f08c400040838336064c041855280e7098403880b3043e007414b8135018e007c14f80b50566108415484030bca0cdc04b87410d5e3a040398328816b01c4059821f003a0a5c1fa81f701ce19bc340843f0e861aac05a8223077a1304579821b054a000405588810bc902d62f2801d052e0da408f8000816702cc14b835704c102ce130813501ce35fc1a4827c813f393408a89af0861026e7268c4a810b1e2417b800d01f6148417680b307022dd40cf82c3007501be0b68193102206d2033c4b30449016e02d844500de0bac02d80a100de0f0c1d680ed0686059202dc09f00de3a3c0338f95010a016c050406780de0bac037806701420f1c1d38f4f1f72112404985811d1e3e5404f805b066a254404d86c106f6043412185eb06e5027e540806e80ff091c072823e80df006c765806f013e028c03f84451c55027e0378e8d0f1202d4060809f1f4601fc1e68f5f0afa3912060cf5f1c8a3f9c67c40b59d1e067472681cf003601bc05a80c106963b2c19a830b116e0f0a060c16508960bca05ace8f033a3a34315806f1c62117c00d8ecb04c6074c12382ab048a06dc05a8bb7078d02d60e784d91f4501be00d80a1016a01c409d834900dd02d600d80a300fe3a3c0c982991d9202847658e8d1c9a06740e78001012206dc1ab83cd005e0dbc75f80b5048e08fc00f837f01ca157c07882a112f21bc436b81fb0726251a05ac0dd1d9a157c0f58d2d018a33ca058c68100e10216175817280cf0eec1df81cf0cfe024c225806715560d2c16f4067867e0d2c4dc404d82020712017c0b5016205bc089802f1d520484455843f0e821dbc08280f3040a179c1698405000100be04280dd024202c40b78113037a0524192831f05d20414079836508761d0c39f87450e4a1c643978765025e016c083834904ea142417f82fd0a5228fc25680710342019c01782d301821aec3c586a3009a060460740c186da159c1cd402f85e20c8c0be8c391b5200bc0264067837a0ba402d8113022e02c40b780dd010a0524082812101e60d9421d873f0e321cbc08382c105a60d2413a82ff0e8a1d9409783a10a1228fc25681a1018231d41b680670f160ef40c08c1081830b4c06080cb057205ec3a4825d1d921c9c144410787ae041c73e834904e904be25884ed0a4d048605881bd020a0ba4038871b05720b4c3328000816b007c08b40b18226055200ac0b1016a005208bc11302aa0524337813516ba1d0c3a287770eca0514259823b0525044e1ab808480a3029453180708083062402080a480870ab40ac4041825e048421c83c50086007c0908439025e045c02083eb084901060208043024e06240978117030602840288e4d0cbd0106021801f0d02073c0908439025e045c07c85cd0b72388408985af008210943938f491f2a06246d082028083) (ReplayFast.packedGroup 6 0xbdc002800700021e0c15681670f120aac05a80030692008c12b89ba800f00143c48005000614842558007033611fc1238aed116200bc11f85d5096e064c092800902fe0094013850314ce2dd442d818c8013000412385d5000601644dd4007800a000c0178001048e175401980070052026c08483571ca2232a003c5d5000626ea002c00b000e04ec002805b1c9a006a003c0a1000b002400580051b122f2c2c080010012002c0028d891c7202d407d8013153a00840cd8e4d01ea0be40698cea800b0004004800b016a001c0188013090e00440028681038500167af827f01d600143d240138012066c5a18e4d0326067407d80c90d5a09fc5c68c73199203840fc8d5f03ae33ea003c00b016a004c2438f2f000e191423280108027002c0048e39016a2a7407d80370326393401082f9041e08440f28c4880130674004400b80320674007800b00b63a342ee400b832600640ce801f001e00e400583b51dfe1e444b0400b803206740cd81930002393401c800b077e03f41f8801f001e00bc09280130029002e4588aed003e003c2ee8b3f05f21c9c58c800a807300040c98019033a007c007803d077e033c7c48425058a035c01c8e530f2100f60c98019033a007c00785dd0f22394c0c380be8073012c0314015802a0f4413440378342012201ac06f00e500160d080048067068402940318342062a014c92900e5009e28b8072804b1ba4039402383420d6a010c1a119bd007671d8072803300bc11b835706de00bc0b88ebf04d61bcc0a94015983a33cc0168d351a5605dc23686be802708b4017400f801201b4009800f1d9a040a007c00900da040c0008009001e004c1318e4d039e06dc00a823d0ca2020c00c805b0b9a085c0934019803a098c669803104de26a200ac00f036e002400982ad048a006400a83cb004100567978e8d1c9600dc00380150609008600b8bad00ce36da00cc1e700b6015a009c00900da003c156821b0026024c00f80191dba1ea40bc8abf201e023a00cc013003e024c00483cb0142064c00781b700020ab4009801f048a3934004802300420094797861b000e03dc61a82e50031009600f80930c4a2afc4c483c913761dfc43c800513e1008e00f80348043007c0d940138012098c0f8800900ed003e00780090002086c00b82470232098c017827b1f4e1bc436b83730ae202640fd400f848e007c004838e8017372c0bf40098012002c007805b039e154c45880210026173424380b9063a2c1c122401380420024000800f00b6002c0e782ab1e0a22c45768553055a00943bf853f0b5a082422f8fe7029a06dc0098f69144a0f12010c009001e016c00581cf01ea034c07e8aed055a0aac3288059088a3f9c1e280210362071c164830080432edc1a48088801f073c00582ad0012000472682f9001e02e404e81ef1db9003e1558e4d003603a417c800f0046009a00dc01b1d1e028c2dd81b70041009e17c82ad0556154c5768f05004a14fc21a81dd00ea2dd423380b7036e0c22011ce4d055a0aac3288af91b1a38b425383e90996082c10681b70252006c08e809b061100462c1801f0b09002e00581bf0011002e000800b00b6002410d8e4d03022bb445880fd064200bc038823f07e20f441ab824715ee174c1bf80110dd20e044be401180e239340d2805902b6141c6a58064801700240df80090016091c052823f004e004400d807e802301c40c08aed116205fc374831d134d002e72683490002002417c80a5034a38a403582470166009c0a78395027e26ea004c1cf0022008c0048edd0b9a121c7b581d9036e091443a8093176e0f12004ce4d00460004008805b00120094005823d024e1c144be400b80020024011801100b60094020824500520f1400580c703260794040402980020024008805b004a393402080930772030c1c0819312fa097c014828704b1002e0db814d02961ea422f800b03c62afc11483028047004402d821b005e0d5c123801f1d7e0d8c14080ee804326bc1bc401180220aac0118020805326740c48001005a26045918b55172605ac5498457028e133c15880af19b21bec25685688043393417c82cd0002073c00880090042007411e801f00523b747978487036e064c00580731b8e334c1a480310eea096c6f581b902360aec1438a2d1336087450e4029804a1c140cf40219c9a0be400882ad0042002412280291dba3cbc0c98007006630d40ed4033890e13cc18980a88053000400480210022393415682ab004a00a40638193006600e45f58abf04ae26bc009403980723e24788403980a20d4400940338012334a014c0110556091472682f9001206dc0a6814b007a116c0038e4301c500960f68025056e0eac0b589a4804b05ac50a8cd880430044155802100473a3c0db809e8043393417c8001039e00441568009004208f400f8025036e064c66980231e5e002c6e380291bd602dc04e40298dce00c43ba40259dba008e0148126804300040048011055a393401a81cf0dce00840db819319a6014475080290a02097a010cedd018600a4124825e802300bc0048247003e0d7c66940098002008c01c805b042a00fc1568043002207b4328820b047a11140108033157e403c2d1845b02a2002400583af06920092019c03f00b6004410a8651041608f4010808b041a0ab4019842507b6))) (q (ReplayFast.packedGroup 3 0x50200cc003008d005e00187a8802b000c76e40138006040a008c003014d003600180a48017000c184400980060c0a003c00305dd00161738003800a025c0c9819b033a000c003801f0002098c0048d8905c10026726802f04f6307469a8cf3017a34aa003c01709220894259802d1ab6308c67b800700623a6403c400782ee1b0c35087011e1a34fc19181991aa900160018f95001e148401581e109220034092878901760a2c0c98035047e126c00e81230fa22dd41b94003800a003400187890009000e0038003000a064c042818501f6148417b86ad189608ec1aa40078006001417b803a8007001c00281f7000a) (q (ReplayFast.packedGroup 2 0xc7ca8357001d000e0068e3900033e5400e800d000e0064000800300122f2c00b8011000a08cc2598c3700150046001801f0011000e00c80010006001411980110029000e0068003000e0004340801303ee13043e78127015a08c46d7400f8036003a00ec011001d005600a81cc8007000c027401b8006) (ReplayFast.packedGroup 0 0x11f2a0072000c0d90002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22026 : (runProg 6 (evenMask 217) (s22026,get4 s22026 0) p22026).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h4 h12 h20 h44 h76 h82 h84 h88 h90 h94 h102 h104 h106
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u3 := (R u20 (R u12 (R u4 Z149 4) 12) 20)
  have u2 := (R u20 (R u12 (R u4 Z155 4) 12) 20)
  have u8 := (R u20 (R u12 (R u4 Z158 4) 12) 20)
  have u36 := (R u20 (R u12 (R u4 Z161 4) 12) 20)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s22026 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4821 u8 8) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1364,(R Z5783 u36 36),Z1364,Z1364⟩,⟨Z2361,Z6920,Z2361,Z2361⟩,Z3175⟩,⟨⟨(R u65 Z437 65),Z5087,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1516,Z6112,Z1516,Z1516⟩,⟨(R u113 Z2572 113),(R Z7119 u94 94),(R u113 Z2572 113),(R u113 Z2572 113)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u15 Z728 15),Z5369,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1892 u38 38),(R Z6408 u94 94),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2801,Z7451,Z2801,Z2801⟩,Z3639⟩,⟨⟨(R Z1071 u81 81),(R Z5583 u90 90),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R Z2133 u106 106),Z6587,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z7727 u94 94),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4845 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z1399 20),(R Z5843 u106 106),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2390,Z6978,Z2390,Z2390⟩,Z3220⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),Z5136,(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R Z1627 u24 24),(R Z6152 u44 44),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2633 113),Z7146,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3378⟩,⟨⟨(R u79 Z750 79),Z5408,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1960 102),Z6472,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2859,(R Z7625 u44 44),Z2859,Z2859⟩,Z3703⟩,⟨⟨Z1129,Z5659,Z1129,Z1129⟩,⟨(R Z2210 u44 44),Z6620,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3061 127),Z7765,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4396 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4866 u8 8) u36 36),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6039,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2478 u40 40),Z7036,(R Z2478 u40 40),(R Z2478 u40 40)⟩,(R u63 Z3247 63)⟩,⟨⟨Z618,(R Z5165 u106 106),Z618,Z618⟩,⟨Z1712,Z6254,Z1712,Z1712⟩,⟨(R Z2695 u84 84),Z7304,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3521⟩,⟨⟨(R u79 Z794 79),(R Z5509 u90 90),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u104 Z2009 104),(R (R Z6515 u44 44) u94 94),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z7651,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3759⟩,⟨⟨(R u88 Z1222 88),(R Z5713 u36 36),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R Z2289 u106 106),(R Z6678 u44 44),(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3107,(R Z4765 u8 8)⟩⟩,⟨⟨⟨(R u15 Z315 15),(R Z4898 u8 8),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1497 u94 94),Z6080,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2528 113),(R Z7096 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u63 Z3265 63)⟩,⟨⟨Z688,Z5324,Z688,Z688⟩,⟨Z1813,Z6302,Z1813,Z1813⟩,⟨(R u113 Z2743 113),(R Z7365 u44 44),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3589⟩,⟨⟨(R (R Z965 u81 81) u84 84),(R Z5540 u90 90),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z6548,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u113 Z2956 113),(R Z7688 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3826⟩,⟨⟨(R (R Z1285 u81 81) u90 90),(R (R Z5761 u36 36) u106 106),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2338,Z6704,Z2338,Z2338⟩,Z3123,(R Z4802 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4825 u8 8) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1371,(R Z5787 u36 36),Z1371,Z1371⟩,⟨(R Z2370 u38 38),(R Z6927 u44 44),(R Z2370 u38 38),(R Z2370 u38 38)⟩,Z3188⟩,⟨⟨(R u65 Z447 65),(R Z5104 u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1520,(R Z6127 u94 94),Z1520,Z1520⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z7125 u94 94),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3317⟩,⟨⟨(R u15 Z734 15),(R Z5377 u36 36),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 Z1899 102),Z6428,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z2814 63),(R Z7567 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3645⟩,⟨⟨Z1076,Z5604,Z1076,Z1076⟩,⟨Z2142,Z6596,Z2142,Z2142⟩,⟨(R u63 Z3019 63),(R Z7732 u94 94),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4851 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z1403 20),(R Z5852 u106 106),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6989 u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R Z3227 u94 94)⟩,⟨⟨Z512,(R Z5141 u106 106),Z512,Z512⟩,⟨(R Z1631 u24 24),Z6159,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2645,Z7159,Z2645,Z2645⟩,Z3432⟩,⟨⟨(R u79 Z757 79),Z5414,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6482,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z7632,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3718⟩,⟨⟨(R u88 Z1156 88),(R Z5668 u36 36),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2218,Z6628,Z2218,Z2218⟩,⟨Z3073,(R Z7787 u44 44),Z3073,Z3073⟩,(R Z4752 u8 8)⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u8 8) u38 38),(R Z4880 u8 8),(R (R (R Z270 u2 2) u8 8) u38 38),(R (R (R Z270 u2 2) u8 8) u38 38)⟩,⟨Z1447,Z6052,Z1447,Z1447⟩,⟨(R u104 Z2497 104),Z7058,(R u104 Z2497 104),(R u104 Z2497 104)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u15 Z631 15),(R Z5173 u106 106),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R (R Z1737 u2 2) u38 38),Z6264,(R (R Z1737 u2 2) u38 38),(R (R Z1737 u2 2) u38 38)⟩,⟨(R Z2699 u84 84),(R Z7332 u94 94),(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3539⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5517 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u102 Z2057 102) 104),(R Z6521 u94 94),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u49 Z2921 49),Z7674,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3763⟩,⟨⟨(R u88 (R Z1231 u84 84) 88),Z5728,(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨(R Z2293 u76 76),(R Z6684 u44 44),(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3111,(R Z4788 u8 8)⟩⟩,⟨⟨⟨(R u79 Z340 79),(R Z4902 u8 8),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1504,Z6087,Z1504,Z1504⟩,⟨(R u113 (R Z2540 u81 81) 113),Z7104,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,(R u63 Z3269 63)⟩,⟨⟨Z694,(R (R Z5330 u36 36) u90 90),Z694,Z694⟩,⟨(R u104 Z1845 104),Z6312,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2753,Z7395,Z2753,Z2753⟩,Z3598⟩,⟨⟨(R u20 (R u4 Z978 4) 20),(R (R Z5547 u36 36) u90 90),(R u20 (R u4 Z978 4) 20),(R u20 (R u4 Z978 4) 20)⟩,⟨Z2084,Z6556,Z2084,Z2084⟩,⟨Z2972,(R Z7694 u94 94),Z2972,Z2972⟩,Z3831⟩,⟨⟨Z1291,(R Z5766 u36 36),Z1291,Z1291⟩,⟨Z2342,Z6711,Z2342,Z2342⟩,(R u63 Z3128 63),(R Z4807 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4833 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1382,(R Z5822 u106 106),Z1382,Z1382⟩,⟨(R u102 Z2376 102),(R Z6941 u44 44),(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3197⟩,⟨⟨Z459,(R Z5110 u90 90),Z459,Z459⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6135,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2607 49),Z7129,(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3321⟩,⟨⟨(R u79 Z742 79),Z5394,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6440,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u127 Z2834 127),(R (R Z7583 u44 44) u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3663⟩,⟨⟨Z1096,(R (R Z5610 u36 36) u106 106),Z1096,Z1096⟩,⟨Z2146,Z6608,Z2146,Z2146⟩,⟨(R u63 Z3030 63),Z7756,(R u63 Z3030 63),(R u63 Z3030 63)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4855 u8 8),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u20 (R u12 Z1408 12) 20),Z5865,(R u20 (R u12 Z1408 12) 20),(R u20 (R u12 Z1408 12) 20)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6995,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u63 Z3233 63)⟩,⟨⟨(R u79 Z550 79),Z5147,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6168,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u20 Z2660 20),(R Z7163 u44 44),(R u20 Z2660 20),(R u20 Z2660 20)⟩,Z3454⟩,⟨⟨(R u15 Z762 15),(R (R Z5421 u36 36) u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1969 102),(R Z6495 u94 94),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u104 Z2891 104),(R Z7639 u94 94),(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3735⟩,⟨⟨(R u88 Z1162 88),Z5683,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2237,Z6660,Z2237,Z2237⟩,⟨(R Z3095 u44 44),Z7841,(R Z3095 u44 44),(R Z3095 u44 44)⟩,(R Z4756 u8 8)⟩⟩,⟨⟨⟨(R u102 Z282 102),(R (R Z4887 u8 8) u106 106),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1471,(R Z6060 u94 94),Z1471,Z1471⟩,⟨(R u49 Z2510 49),Z7067,(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 Z647 79),(R Z5177 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1788 u3 3) u36 36),Z6280,(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨(R u49 Z2712 49),(R Z7343 u94 94),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3553⟩,⟨⟨(R (R (R u82 (R Z914 u81 81) 82) u84 84) u90 90),(R (R Z5522 u36 36) u90 90),(R (R (R u82 (R Z914 u81 81) 82) u84 84) u90 90),(R (R (R u82 (R Z914 u81 81) 82) u84 84) u90 90)⟩,⟨(R u104 Z2061 104),(R Z6528 u94 94),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u49 Z2932 49),(R Z7680 u44 44),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3769⟩,⟨⟨Z1236,Z5740,Z1236,Z1236⟩,⟨Z2303,Z6691,Z2303,Z2303⟩,Z3115,(R Z4794 u8 8)⟩⟩,⟨⟨⟨(R u104 (R u88 Z389 88) 104),Z5077,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1508,Z6092,Z1508,Z1508⟩,⟨(R u49 Z2544 49),Z7108,(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u63 Z3273 63)⟩,⟨⟨Z710,(R Z5339 u90 90),Z710,Z710⟩,⟨(R u104 Z1855 104),Z6335,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R Z2776 u38 38),Z7422,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3616⟩,⟨⟨Z1023,(R Z5562 u90 90),Z1023,Z1023⟩,⟨Z2099,Z6564,Z2099,Z2099⟩,⟨Z2984,(R Z7709 u94 94),Z2984,Z2984⟩,Z3848⟩,⟨⟨Z1298,(R (R Z5770 u36 36) u106 106),Z1298,Z1298⟩,⟨Z2348,Z6889,Z2348,Z2348⟩,(R u127 Z3152 127),(R Z4811 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z4839 u8 8) u36 36),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1393,Z5832,Z1393,Z1393⟩,⟨(R u102 Z2383 102),Z6969,(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3208⟩,⟨⟨(R u12 Z475 12),Z5116,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6147,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2622 113),Z7134,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3326⟩,⟨⟨(R u79 Z746 79),(R Z5401 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1955 102),Z6454,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z2849 127),Z7595,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3680⟩,⟨⟨(R u82 Z1109 82),(R Z5634 u106 106),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2156,Z6615,Z2156,Z2156⟩,⟨(R u127 Z3050 127),(R Z7760 u44 44),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4037 u8 8)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R (R Z4861 u8 8) u36 36) u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u12 Z1413 12),(R Z5935 u44 44),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2454,(R Z7027 u44 44),Z2454,Z2454⟩,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z557 79),(R Z5153 u36 36),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6246,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2684,Z7170,Z2684,Z2684⟩,Z3463⟩,⟨⟨(R u79 Z786 79),(R Z5469 u36 36),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2001 u40 40),(R Z6504 u94 94),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u88 Z2898 88),Z7646,(R u88 Z2898 88),(R u88 Z2898 88)⟩,Z3745⟩,⟨⟨(R u88 Z1211 88),Z5704,(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨Z2273,Z6672,Z2273,Z2273⟩,⟨Z3100,(R Z7848 u44 44),Z3100,Z3100⟩,(R (R Z4761 u8 8) u106 106)⟩⟩,⟨⟨⟨(R u102 Z291 102),(R Z4894 u8 8),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1493,Z6068,Z1493,Z1493⟩,⟨(R u49 Z2524 49),(R Z7077 u44 44),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z660 79),Z5189,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1797,Z6288,Z1797,Z1797⟩,⟨(R u113 Z2732 113),(R Z7352 u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3572⟩,⟨⟨(R u20 Z924 20),(R Z5534 u90 90),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u104 (R u102 Z2068 102) 104),Z6536,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u113 Z2947 113),Z7684,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3813⟩,⟨⟨Z1260,Z5748,Z1260,Z1260⟩,⟨Z2326,Z6699,Z2326,Z2326⟩,Z3119,(R Z4798 u8 8)⟩⟩,⟨⟨⟨(R u1 Z414 1),Z5082,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1512,Z6100,Z1512,Z1512⟩,⟨(R u113 Z2568 113),Z7115,(R u113 Z2568 113),(R u113 Z2568 113)⟩,(R u127 Z3293 127)⟩,⟨⟨(R Z720 u94 94),(R Z5353 u36 36),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1868 u68 68),Z6344,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2790,Z7432,Z2790,Z2790⟩,Z3620⟩,⟨⟨Z1048,(R (R Z5571 u90 90) u106 106),Z1048,Z1048⟩,⟨Z2108,Z6572,Z2108,Z2108⟩,⟨Z2992,(R (R Z7723 u44 44) u94 94),Z2992,Z2992⟩,Z3861⟩,⟨⟨Z1307,(R Z5774 u36 36),Z1307,Z1307⟩,⟨Z2354,(R Z6896 u44 44),Z2354,Z2354⟩,(R u127 Z3163 127),(R (R (R Z4816 u8 8) u36 36) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4822 u8 8) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1366,(R Z5784 u36 36),Z1366,Z1366⟩,⟨Z2364,(R Z6921 u94 94),Z2364,Z2364⟩,Z3177⟩,⟨⟨(R u65 Z440 65),Z5091,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1517,Z6120,Z1517,Z1517⟩,⟨(R u113 (R u82 Z2574 82) 113),(R Z7120 u94 94),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u15 Z730 15),Z5370,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1893 u38 38),Z6411,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2806,(R Z7480 u44 44),Z2806,Z2806⟩,Z3641⟩,⟨⟨(R Z1072 u81 81),(R Z5598 u36 36),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R Z2134 u106 106),Z6588,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z7729 u94 94),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4846 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u12 Z1400 12),(R Z5846 u106 106),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R u102 Z2394 102),Z6979,(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3224⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z5137,(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R Z1628 u24 24),Z6155,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2634 113),(R Z7147 u44 44),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3380⟩,⟨⟨(R u79 Z751 79),Z5409,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z6474 u44 44),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2870,(R Z7626 u44 44),Z2870,Z2870⟩,Z3708⟩,⟨⟨(R Z1151 u24 24),Z5660,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2212 u44 44),Z6623,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3062 127),Z7766,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4669 u106 106)⟩⟩,⟨⟨⟨Z247,(R (R Z4867 u8 8) u36 36),Z247,Z247⟩,⟨(R (R Z1443 u76 76) u90 90),Z6040,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R Z2479 u40 40) u44 44),Z7055,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u15 Z621 15),Z5166,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R (R Z1734 u2 2) u36 36) u38 38),Z6255,(R (R (R Z1734 u2 2) u36 36) u38 38),(R (R (R Z1734 u2 2) u36 36) u38 38)⟩,⟨(R Z2696 u84 84),(R Z7321 u94 94),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3524⟩,⟨⟨(R Z810 u76 76),(R Z5510 u90 90),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u104 Z2010 104),(R (R Z6516 u44 44) u94 94),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z7655 u44 44),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3760⟩,⟨⟨(R u88 Z1223 88),(R Z5714 u36 36),(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z6680 u44 44),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,Z3108,(R Z4766 u8 8)⟩⟩,⟨⟨⟨(R u15 Z320 15),(R Z4899 u8 8),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1501,(R Z6082 u44 44),Z1501,Z1501⟩,⟨(R u113 Z2530 113),Z7097,(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u63 Z3266 63)⟩,⟨⟨Z689,(R Z5327 u90 90),Z689,Z689⟩,⟨Z1814,(R Z6306 u94 94),Z1814,Z1814⟩,⟨(R u113 Z2744 113),Z7387,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3593⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R Z5541 u90 90),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u104 Z2074 104),(R Z6551 u44 44),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u113 Z2958 113),(R Z7691 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3828⟩,⟨⟨(R (R Z1286 u81 81) u90 90),(R Z5763 u36 36),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2339,Z6706,Z2339,Z2339⟩,Z3124,(R (R Z4803 u8 8) u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4826 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1375,(R Z5788 u36 36),Z1375,Z1375⟩,⟨(R Z2372 u38 38),Z6929,(R Z2372 u38 38),(R Z2372 u38 38)⟩,Z3194⟩,⟨⟨(R u65 Z449 65),(R (R Z5105 u36 36) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1525,(R Z6128 u94 94),Z1525,Z1525⟩,⟨Z2594,(R Z7126 u94 94),Z2594,Z2594⟩,Z3318⟩,⟨⟨(R u15 Z735 15),(R Z5378 u36 36),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1901 102),(R Z6430 u44 44),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u63 Z2815 63),(R Z7573 u44 44),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3649⟩,⟨⟨Z1084,Z5605,Z1084,Z1084⟩,⟨Z2143,Z6599,Z2143,Z2143⟩,⟨(R u63 Z3023 63),(R Z7736 u44 44),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z3881⟩⟩,⟨⟨⟨Z194,(R (R Z4852 u8 8) u106 106),Z194,Z194⟩,⟨(R u12 Z1404 12),Z5853,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6991 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R Z3228 u94 94)⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z5143,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u88 Z1649 88),Z6160,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2647,Z7160,Z2647,Z2647⟩,Z3434⟩,⟨⟨Z758,Z5415,Z758,Z758⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6484,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7633 u94 94),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3719⟩,⟨⟨(R u88 Z1158 88),(R Z5669 u36 36),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2219,(R Z6654 u44 44),Z2219,Z2219⟩,⟨Z3082,(R Z7788 u44 44),Z3082,Z3082⟩,(R Z4753 u8 8)⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u38 38),(R (R Z4884 u8 8) u106 106),(R (R Z272 u2 2) u38 38),(R (R Z272 u2 2) u38 38)⟩,⟨Z1452,Z6054,Z1452,Z1452⟩,⟨(R u104 Z2498 104),Z7062,(R u104 Z2498 104),(R u104 Z2498 104)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u15 Z634 15),(R Z5174 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1762 u106 106),Z6272,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2700,Z7333,Z2700,Z2700⟩,Z3540⟩,⟨⟨(R (R (R u82 (R Z911 u81 81) 82) u84 84) u90 90),(R Z5518 u90 90),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u90 90),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u90 90)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z6522 u94 94),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u49 Z2926 49),Z7677,(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3764⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),(R Z5734 u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z6686 u44 44),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,Z3112,(R (R Z4789 u8 8) u36 36)⟩⟩,⟨⟨⟨(R u79 Z343 79),(R Z5074 u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1505,Z6088,Z1505,Z1505⟩,⟨Z2541,Z7105,Z2541,Z2541⟩,(R u63 Z3270 63)⟩,⟨⟨Z702,(R (R Z5333 u90 90) u106 106),Z702,Z702⟩,⟨(R u104 Z1849 104),Z6320,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2755,Z7397,Z2755,Z2755⟩,Z3613⟩,⟨⟨(R u20 (R u4 Z980 4) 20),(R (R Z5548 u36 36) u90 90),(R u20 (R u4 Z980 4) 20),(R u20 (R u4 Z980 4) 20)⟩,⟨Z2087,Z6559,Z2087,Z2087⟩,⟨Z2977,(R Z7695 u94 94),Z2977,Z2977⟩,Z3832⟩,⟨⟨Z1292,(R Z5767 u36 36),Z1292,Z1292⟩,⟨Z2344,Z6712,Z2344,Z2344⟩,(R u63 Z3137 63),(R Z4808 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4834 u8 8),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1389,Z5823,Z1389,Z1389⟩,⟨Z2377,Z6943,Z2377,Z2377⟩,Z3199⟩,⟨⟨(R u12 Z460 12),(R Z5111 u90 90),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6136,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2608 49),Z7131,(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3322⟩,⟨⟨(R u79 Z743 79),(R Z5398 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6444,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u127 Z2837 127),(R Z7585 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3665⟩,⟨⟨(R u88 (R u82 Z1103 82) 88),(R Z5613 u36 36),(R u88 (R u82 Z1103 82) 88),(R u88 (R u82 Z1103 82) 88)⟩,⟨Z2153,(R Z6610 u44 44),Z2153,Z2153⟩,⟨(R u63 Z3037 63),Z7757,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z3993 u8 8) u90 90)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4856 u8 8),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u20 Z1409 20),Z5869,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6999,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u79 Z551 79),(R Z5149 u36 36),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6234,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u20 Z2665 20),(R Z7165 u44 44),(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z3456⟩,⟨⟨(R u15 (R u12 Z764 12) 15),(R Z5423 u90 90),(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨(R u102 Z1970 102),(R Z6496 u94 94),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u88 Z2892 88),(R Z7640 u94 94),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3737⟩,⟨⟨Z1168,(R Z5689 u106 106),Z1168,Z1168⟩,⟨Z2238,Z6664,Z2238,Z2238⟩,⟨(R Z3096 u44 44),(R Z7845 u44 44),(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R Z4757 u8 8)⟩⟩,⟨⟨⟨Z287,(R (R Z4888 u8 8) u106 106),Z287,Z287⟩,⟨Z1490,Z6063,Z1490,Z1490⟩,⟨(R u49 Z2514 49),Z7070,(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 Z648 79),Z5183,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1789 u3 3) u36 36),Z6282,(R (R Z1789 u3 3) u36 36),(R (R Z1789 u3 3) u36 36)⟩,⟨(R u49 Z2719 49),(R (R Z7348 u44 44) u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3557⟩,⟨⟨(R (R u82 (R Z915 u81 81) 82) u90 90),(R Z5528 u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,⟨(R u104 Z2062 104),(R Z6531 u94 94),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u113 Z2940 113),(R Z7681 u44 44),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3773⟩,⟨⟨Z1254,Z5744,Z1254,Z1254⟩,⟨Z2312,Z6692,Z2312,Z2312⟩,Z3116,(R Z4795 u8 8)⟩⟩,⟨⟨⟨(R u104 (R u88 Z395 88) 104),(R Z5078 u36 36),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1509,Z6095,Z1509,Z1509⟩,⟨(R u49 Z2546 49),Z7112,(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u63 Z3274 63)⟩,⟨⟨Z715,(R Z5342 u36 36),Z715,Z715⟩,⟨(R u104 Z1856 104),Z6336,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R Z2778 u38 38),(R Z7423 u94 94),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3617⟩,⟨⟨Z1025,(R (R Z5567 u90 90) u106 106),Z1025,Z1025⟩,⟨Z2104,Z6567,Z2104,Z2104⟩,⟨Z2986,(R Z7719 u94 94),Z2986,Z2986⟩,Z3854⟩,⟨⟨Z1300,(R (R Z5771 u36 36) u106 106),Z1300,Z1300⟩,⟨Z2349,(R Z6890 u94 94),Z2349,Z2349⟩,(R u127 Z3153 127),(R Z4812 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4841 u8 8),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1394,Z5833,Z1394,Z1394⟩,⟨Z2384,Z6970,Z2384,Z2384⟩,Z3209⟩,⟨⟨Z478,Z5127,Z478,Z478⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6148,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2623 113),Z7135,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3327⟩,⟨⟨(R u79 Z747 79),(R Z5402 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1956 102),Z6455,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2850 127),Z7596,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3684⟩,⟨⟨(R u88 (R u82 Z1114 82) 88),Z5649,(R u88 (R u82 Z1114 82) 88),(R u88 (R u82 Z1114 82) 88)⟩,⟨(R Z2157 u44 44),Z6616,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u127 Z3051 127),(R Z7761 u44 44),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4039 u8 8)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4863 u8 8) u36 36),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u20 (R u12 Z1414 12) 20),Z5942,(R u20 (R u12 Z1414 12) 20),(R u20 (R u12 Z1414 12) 20)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z7028 u44 44),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,(R u63 Z3239 63)⟩,⟨⟨(R Z562 u76 76),(R Z5154 u36 36),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6248,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2687,Z7171,Z2687,Z2687⟩,Z3467⟩,⟨⟨(R u79 Z787 79),(R Z5470 u36 36),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z2002 u40 40),(R Z6511 u94 94),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z7647 u44 44),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,Z3746⟩,⟨⟨(R u88 Z1212 88),Z5707,(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2274,(R Z6674 u44 44),Z2274,Z2274⟩,⟨Z3101,Z7852,Z3101,Z3101⟩,(R Z4762 u8 8)⟩⟩,⟨⟨⟨(R u102 Z293 102),(R Z4895 u8 8),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1494 u94 94),Z6071,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2525 113),Z7080,(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3260 127)⟩,⟨⟨Z669,Z5192,Z669,Z669⟩,⟨Z1799,Z6290,Z1799,Z1799⟩,⟨(R u113 Z2733 113),Z7356,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3575⟩,⟨⟨Z960,(R (R Z5535 u90 90) u106 106),Z960,Z960⟩,⟨(R u104 (R u102 Z2069 102) 104),Z6539,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u113 Z2952 113),Z7685,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3814⟩,⟨⟨Z1280,Z5749,Z1280,Z1280⟩,⟨Z2327,Z6700,Z2327,Z2327⟩,Z3120,(R (R Z4799 u8 8) u90 90)⟩⟩,⟨⟨⟨(R u1 Z415 1),Z5084,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1513,Z6106,Z1513,Z1513⟩,⟨(R u113 Z2569 113),Z7116,(R u113 Z2569 113),(R u113 Z2569 113)⟩,(R u127 Z3294 127)⟩,⟨⟨(R Z721 u94 94),Z5360,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1871,Z6346,Z1871,Z1871⟩,⟨(R u102 Z2793 102),Z7433,(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3632⟩,⟨⟨Z1051,(R Z5577 u90 90),Z1051,Z1051⟩,⟨Z2125,Z6580,Z2125,Z2125⟩,⟨Z3002,(R (R Z7724 u44 44) u94 94),Z3002,Z3002⟩,Z3863⟩,⟨⟨(R Z1314 u18 18),(R Z5775 u36 36),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2355,Z6899,Z2355,Z2355⟩,(R u127 Z3164 127),(R (R Z4818 u8 8) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R (R Z4823 u8 8) u90 90),(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨Z1369,(R Z5785 u36 36),Z1369,Z1369⟩,⟨Z2367,Z6922,Z2367,Z2367⟩,Z3182⟩,⟨⟨(R u65 Z441 65),(R Z5102 u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1518,Z6124,Z1518,Z1518⟩,⟨(R u113 Z2575 113),(R (R Z7123 u44 44) u94 94),(R u113 Z2575 113),(R u113 Z2575 113)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u15 Z731 15),Z5372,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1894 u38 38),Z6412,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2808 63),(R Z7481 u44 44),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3642⟩,⟨⟨(R Z1074 u81 81),(R Z5601 u106 106),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2135,Z6591,Z2135,Z2135⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z7730 u94 94),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4848 u8 8),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1401,(R Z5848 u106 106),Z1401,Z1401⟩,⟨(R Z2397 u106 106),Z6980,(R Z2397 u106 106),(R Z2397 u106 106)⟩,(R Z3225 u94 94)⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z5138 u36 36),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1629,Z6156,Z1629,Z1629⟩,⟨(R u113 Z2635 113),Z7151,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3412⟩,⟨⟨(R u79 Z753 79),Z5411,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z6476 u44 44),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R Z2880 u40 40),Z7630,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3710⟩,⟨⟨(R Z1153 u24 24),Z5662,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2214 u44 44),Z6624,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3063 127),Z7767,(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4689⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u8 8),(R Z4878 u8 8),(R (R Z268 u2 2) u8 8),(R (R Z268 u2 2) u8 8)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z6043,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u104 Z2491 104),Z7056,(R u104 Z2491 104),(R u104 Z2491 104)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u15 Z622 15),Z5167,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R (R Z1735 u2 2) u36 36) u38 38),Z6256,(R (R (R Z1735 u2 2) u36 36) u38 38),(R (R (R Z1735 u2 2) u36 36) u38 38)⟩,⟨(R Z2697 u84 84),Z7330,(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3525⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5511 u36 36) u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2015,(R Z6519 u94 94),Z2015,Z2015⟩,⟨Z2912,(R Z7662 u44 44),Z2912,Z2912⟩,Z3761⟩,⟨⟨(R u88 (R Z1229 u84 84) 88),(R Z5715 u36 36),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z6682 u44 44),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,Z3109,(R Z4767 u8 8)⟩⟩,⟨⟨⟨(R u79 Z334 79),(R Z4900 u8 8),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1502,(R Z6083 u44 44),Z1502,Z1502⟩,⟨(R u113 Z2531 113),Z7101,(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u63 Z3267 63)⟩,⟨⟨Z690,(R Z5328 u90 90),Z690,Z690⟩,⟨Z1815,(R Z6308 u94 94),Z1815,Z1815⟩,⟨(R u113 Z2745 113),(R Z7389 u44 44),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3594⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R (R Z5543 u36 36) u90 90),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u104 Z2081 104),(R Z6552 u44 44),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z2965,(R (R Z7692 u44 44) u94 94),Z2965,Z2965⟩,Z3829⟩,⟨⟨(R Z1287 u81 81),(R Z5764 u36 36),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2340,Z6707,Z2340,Z2340⟩,(R u63 Z3125 63),(R Z4805 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4827 u8 8),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1376,(R Z5818 u106 106),Z1376,Z1376⟩,⟨(R Z2373 u38 38),Z6934,(R Z2373 u38 38),(R Z2373 u38 38)⟩,Z3195⟩,⟨⟨(R u65 Z450 65),(R (R Z5108 u90 90) u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1553,Z6131,Z1553,Z1553⟩,⟨(R u49 Z2597 49),(R Z7127 u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3319⟩,⟨⟨(R u15 Z737 15),(R Z5379 u36 36),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u102 Z1905 102),Z6436,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z2821 63),Z7577,(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3651⟩,⟨⟨Z1085,Z5606,Z1085,Z1085⟩,⟨Z2144,Z6600,Z2144,Z2144⟩,⟨(R u63 Z3024 63),(R Z7754 u44 44),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4853 u8 8),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u20 Z1405 20),Z5859,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6992,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R Z3229 u94 94)⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z5144,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u88 Z1650 88),Z6163,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u20 Z2654 20),Z7161,(R u20 Z2654 20),(R u20 Z2654 20)⟩,Z3437⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z5416,(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6486,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7637 u94 94),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3722⟩,⟨⟨(R u88 Z1159 88),(R Z5670 u36 36),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2224,(R Z6656 u44 44),Z2224,Z2224⟩,⟨Z3086,(R Z7836 u44 44),Z3086,Z3086⟩,(R (R Z4754 u8 8) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z273 u2 2) u8 8) u38 38),(R (R Z4885 u8 8) u106 106),(R (R (R Z273 u2 2) u8 8) u38 38),(R (R (R Z273 u2 2) u8 8) u38 38)⟩,⟨Z1455,Z6056,Z1455,Z1455⟩,⟨Z2503,(R Z7063 u44 44),Z2503,Z2503⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z645 79),(R Z5175 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1765,(R Z6276 u44 44),Z1765,Z1765⟩,⟨(R u49 Z2706 49),(R Z7338 u44 44),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3542⟩,⟨⟨(R (R (R u82 (R Z912 u81 81) 82) u84 84) u90 90),(R Z5519 u90 90),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u90 90),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u90 90)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z6524 u94 94),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u49 Z2927 49),(R Z7678 u44 44),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3765⟩,⟨⟨(R u88 (R Z1234 u84 84) 88),(R Z5736 u106 106),(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨Z2295,(R Z6687 u44 44),Z2295,Z2295⟩,Z3113,(R (R Z4792 u8 8) u106 106)⟩⟩,⟨⟨⟨(R u79 Z346 79),Z5075,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1506,Z6090,Z1506,Z1506⟩,⟨(R u49 Z2542 49),Z7106,(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u63 Z3271 63)⟩,⟨⟨Z704,(R Z5335 u90 90),Z704,Z704⟩,⟨(R u104 Z1850 104),Z6328,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2764,(R Z7412 u94 94),Z2764,Z2764⟩,Z3614⟩,⟨⟨(R u20 (R u4 Z990 4) 20),(R (R Z5549 u36 36) u90 90),(R u20 (R u4 Z990 4) 20),(R u20 (R u4 Z990 4) 20)⟩,⟨Z2089,Z6560,Z2089,Z2089⟩,⟨Z2978,(R Z7696 u94 94),Z2978,Z2978⟩,Z3842⟩,⟨⟨Z1294,(R (R Z5768 u36 36) u106 106),Z1294,Z1294⟩,⟨Z2345,Z6886,Z2345,Z2345⟩,(R u63 Z3140 63),(R Z4809 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z4835 u8 8),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1390,Z5824,Z1390,Z1390⟩,⟨Z2378,Z6945,Z2378,Z2378⟩,Z3200⟩,⟨⟨(R u12 Z471 12),(R Z5112 u90 90),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6139,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2610 49),(R Z7132 u44 44),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3324⟩,⟨⟨(R u79 Z744 79),(R Z5399 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6448,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u127 Z2846 127),(R Z7586 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3666⟩,⟨⟨(R u88 Z1105 88),(R Z5614 u36 36),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2154,(R Z6611 u44 44),Z2154,Z2154⟩,⟨(R u127 Z3045 127),Z7758,(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4005 u8 8)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4857 u8 8),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u12 Z1410 12),Z5871,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7000,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 Z3235 63)⟩,⟨⟨(R u79 Z555 79),(R (R Z5150 u36 36) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6242,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2678,(R Z7166 u44 44),Z2678,Z2678⟩,Z3458⟩,⟨⟨(R u15 (R u12 Z765 12) 15),Z5456,(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R u102 Z1975 102),(R Z6500 u94 94),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z7641 u94 94),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3741⟩,⟨⟨Z1181,(R Z5692 u106 106),Z1181,Z1181⟩,⟨Z2240,Z6667,Z2240,Z2240⟩,⟨(R Z3097 u44 44),(R Z7846 u44 44),(R Z3097 u44 44),(R Z3097 u44 44)⟩,(R (R Z4758 u8 8) u36 36)⟩⟩,⟨⟨⟨(R u102 Z288 102),(R Z4889 u8 8),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1491,Z6064,Z1491,Z1491⟩,⟨(R u49 Z2515 49),(R Z7071 u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z656 79),Z5186,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1791 u3 3),Z6284,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u113 Z2727 113),(R Z7350 u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3560⟩,⟨⟨Z917,(R Z5531 u90 90),Z917,Z917⟩,⟨(R u104 Z2063 104),(R Z6532 u94 94),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u113 Z2943 113),Z7682,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3774⟩,⟨⟨Z1257,Z5746,Z1257,Z1257⟩,⟨Z2318,Z6695,Z2318,Z2318⟩,Z3117,(R Z4796 u8 8)⟩⟩,⟨⟨⟨(R u104 (R u88 Z399 88) 104),Z5080,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1510,Z6096,Z1510,Z1510⟩,⟨(R u49 Z2547 49),(R Z7113 u44 44),(R u49 Z2547 49),(R u49 Z2547 49)⟩,(R u127 Z3291 127)⟩,⟨⟨(R Z718 u94 94),Z5349,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1858,Z6338,Z1858,Z1858⟩,⟨Z2781,(R Z7429 u44 44),Z2781,Z2781⟩,Z3618⟩,⟨⟨Z1045,(R (R Z5568 u90 90) u106 106),Z1045,Z1045⟩,⟨Z2105,Z6568,Z2105,Z2105⟩,⟨Z2989,(R Z7720 u94 94),Z2989,Z2989⟩,Z3858⟩,⟨⟨Z1301,(R (R Z5772 u36 36) u106 106),Z1301,Z1301⟩,⟨Z2351,Z6891,Z2351,Z2351⟩,(R u127 Z3154 127),(R (R Z4813 u8 8) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),(R (R Z4842 u8 8) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z1396 20),Z5834,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u102 Z2388 102),(R Z6971 u94 94),(R u102 Z2388 102),(R u102 Z2388 102)⟩,Z3214⟩,⟨⟨(R Z484 u2 2),(R Z5128 u36 36),(R Z484 u2 2),(R Z484 u2 2)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6150 u44 44),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2624 113),Z7136,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3372⟩,⟨⟨(R u79 Z748 79),Z5404,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1957 102),Z6456,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2852 127),Z7611,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3686⟩,⟨⟨(R u88 (R u82 Z1115 82) 88),(R Z5653 u36 36),(R u88 (R u82 Z1115 82) 88),(R u88 (R u82 Z1115 82) 88)⟩,⟨(R Z2159 u44 44),Z6618,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3056 127),(R Z7762 u44 44),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4303⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4864 u8 8) u36 36),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1427,Z6031,Z1427,Z1427⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z7029 u44 44),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u12 (R u4 Z579 4) 12),(R Z5155 u36 36),(R u12 (R u4 Z579 4) 12),(R u12 (R u4 Z579 4) 12)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6250 u94 94),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2690,Z7172,Z2690,Z2690⟩,Z3510⟩,⟨⟨(R u79 Z788 79),(R Z5471 u36 36),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 Z2004 104),(R Z6512 u94 94),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u104 Z2902 104),Z7648,(R u104 Z2902 104),(R u104 Z2902 104)⟩,Z3756⟩,⟨⟨(R u88 Z1216 88),(R Z5709 u36 36),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2276,(R Z6675 u44 44),Z2276,Z2276⟩,Z3105,(R Z4763 u8 8)⟩⟩,⟨⟨⟨Z294,(R Z4896 u8 8),Z294,Z294⟩,⟨(R Z1495 u94 94),Z6072,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2526 113),Z7081,(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3261 127)⟩,⟨⟨Z671,(R Z5317 u36 36),Z671,Z671⟩,⟨Z1808,Z6292,Z1808,Z1808⟩,⟨(R u113 Z2738 113),Z7360,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3577⟩,⟨⟨Z961,(R Z5538 u90 90),Z961,Z961⟩,⟨(R u104 (R u102 Z2070 102) 104),Z6540,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u113 Z2953 113),Z7686,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3817⟩,⟨⟨(R (R Z1282 u81 81) u90 90),Z5750,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2328,Z6702,Z2328,Z2328⟩,Z3121,(R Z4800 u8 8)⟩⟩,⟨⟨⟨(R u1 Z426 1),Z5085,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1514,Z6107,Z1514,Z1514⟩,⟨(R u113 Z2570 113),Z7117,(R u113 Z2570 113),(R u113 Z2570 113)⟩,(R u127 Z3295 127)⟩,⟨⟨(R Z722 u94 94),Z5362,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1885,Z6348,Z1885,Z1885⟩,⟨(R u102 Z2796 102),(R Z7441 u94 94),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3635⟩,⟨⟨Z1058,(R Z5580 u90 90),Z1058,Z1058⟩,⟨(R Z2130 u106 106),(R Z6583 u44 44),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3012 u106 106),(R (R Z7725 u44 44) u94 94),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3864⟩,⟨⟨Z1341,(R Z5779 u36 36),Z1341,Z1341⟩,⟨Z2358,Z6900,Z2358,Z2358⟩,(R u127 Z3165 127),(R (R (R Z4819 u8 8) u90 90) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4824 u8 8) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1370,(R Z5786 u36 36),Z1370,Z1370⟩,⟨(R Z2369 u38 38),Z6924,(R Z2369 u38 38),(R Z2369 u38 38)⟩,Z3186⟩,⟨⟨(R u65 Z446 65),(R Z5103 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1519,(R Z6125 u94 94),Z1519,Z1519⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z7124 u94 94),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3316⟩,⟨⟨(R u15 Z732 15),(R Z5374 u36 36),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1896 u38 38),Z6416,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2811 63),Z7488,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3644⟩,⟨⟨(R Z1075 u81 81),Z5603,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2141,Z6595,Z2141,Z2141⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z7731 u94 94),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4849 u8 8) u36 36),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u20 (R u12 Z1402 12) 20),(R Z5849 u106 106),(R u20 (R u12 Z1402 12) 20),(R u20 (R u12 Z1402 12) 20)⟩,⟨Z2401,(R (R Z6987 u44 44) u94 94),Z2401,Z2401⟩,(R Z3226 u94 94)⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),Z5140,(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨(R Z1630 u24 24),Z6158,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2636 113),(R Z7158 u44 44),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3420⟩,⟨⟨(R u79 Z755 79),Z5412,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6479,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z7631,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3716⟩,⟨⟨(R Z1154 u24 24),(R (R Z5665 u36 36) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2217,Z6627,Z2217,Z2217⟩,⟨Z3071,Z7768,Z3071,Z3071⟩,Z4705⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u8 8) u38 38),(R Z4879 u8 8),(R (R (R Z269 u2 2) u8 8) u38 38),(R (R (R Z269 u2 2) u8 8) u38 38)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6044,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2493,(R Z7057 u94 94),Z2493,Z2493⟩,(R u127 Z3250 127)⟩,⟨⟨(R u15 Z630 15),Z5168,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1736 u2 2) u36 36),Z6260,(R (R Z1736 u2 2) u36 36),(R (R Z1736 u2 2) u36 36)⟩,⟨(R Z2698 u84 84),Z7331,(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3536⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5514 u90 90) u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2029,(R Z6520 u94 94),Z2029,Z2029⟩,⟨(R u49 Z2920 49),(R Z7673 u44 44),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3762⟩,⟨⟨(R u88 (R Z1230 u84 84) 88),(R Z5716 u36 36),(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6683 u44 44),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,Z3110,(R (R Z4785 u8 8) u90 90)⟩⟩,⟨⟨⟨(R u79 Z335 79),(R Z4901 u8 8),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1503,(R Z6084 u44 44),Z1503,Z1503⟩,⟨(R u113 Z2534 113),(R Z7102 u44 44),(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u63 Z3268 63)⟩,⟨⟨Z691,(R Z5329 u90 90),Z691,Z691⟩,⟨Z1817,Z6311,Z1817,Z1817⟩,⟨Z2750,(R Z7390 u44 44),Z2750,Z2750⟩,Z3596⟩,⟨⟨(R Z969 u81 81),(R (R (R Z5544 u36 36) u90 90) u106 106),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2083,Z6555,Z2083,Z2083⟩,⟨Z2971,(R Z7693 u94 94),Z2971,Z2971⟩,Z3830⟩,⟨⟨Z1289,(R Z5765 u36 36),Z1289,Z1289⟩,⟨Z2341,Z6708,Z2341,Z2341⟩,(R u63 Z3127 63),(R (R Z4806 u8 8) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4831 u8 8) u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1381,(R Z5819 u106 106),Z1381,Z1381⟩,⟨(R Z2374 u38 38),Z6936,(R Z2374 u38 38),(R Z2374 u38 38)⟩,Z3196⟩,⟨⟨(R u65 Z452 65),(R Z5109 u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6132,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2598 49),Z7128,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3320⟩,⟨⟨(R u15 Z741 15),(R Z5380 u36 36),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1923,Z6438,Z1923,Z1923⟩,⟨(R u63 Z2826 63),(R Z7578 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3661⟩,⟨⟨Z1086,Z5607,Z1086,Z1086⟩,⟨Z2145,Z6607,Z2145,Z2145⟩,⟨(R u63 Z3025 63),Z7755,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4854 u8 8),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u12 Z1406 12),Z5864,(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6993,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3232 63)⟩,⟨⟨(R u15 Z531 15),Z5145,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1655 u94 94),Z6164,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u20 Z2656 20),Z7162,(R u20 Z2656 20),(R u20 Z2656 20)⟩,Z3452⟩,⟨⟨(R u15 Z761 15),Z5417,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1967 102),Z6492,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2886,(R (R Z7638 u44 44) u94 94),Z2886,Z2886⟩,Z3733⟩,⟨⟨(R u88 Z1161 88),(R Z5671 u36 36),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2236,Z6659,Z2236,Z2236⟩,⟨(R Z3094 u44 44),Z7839,(R Z3094 u44 44),(R Z3094 u44 44)⟩,(R Z4755 u8 8)⟩⟩,⟨⟨⟨Z281,(R (R Z4886 u8 8) u106 106),Z281,Z281⟩,⟨Z1470,(R Z6059 u94 94),Z1470,Z1470⟩,⟨(R u49 Z2509 49),Z7066,(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z646 79),(R Z5176 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1787 u3 3) u36 36),Z6279,(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨(R u49 Z2707 49),Z7341,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3543⟩,⟨⟨(R (R u82 (R Z913 u81 81) 82) u84 84),(R Z5521 u90 90),(R (R u82 (R Z913 u81 81) 82) u84 84),(R (R u82 (R Z913 u81 81) 82) u84 84)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z6527 u94 94),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u49 Z2930 49),(R Z7679 u44 44),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3767⟩,⟨⟨Z1235,(R Z5737 u106 106),Z1235,Z1235⟩,⟨Z2300,(R Z6688 u44 44),Z2300,Z2300⟩,Z3114,(R Z4793 u8 8)⟩⟩,⟨⟨⟨Z349,Z5076,Z349,Z349⟩,⟨Z1507,Z6091,Z1507,Z1507⟩,⟨(R u49 Z2543 49),(R Z7107 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u63 Z3272 63)⟩,⟨⟨Z708,(R Z5337 u90 90),Z708,Z708⟩,⟨Z1852,(R Z6330 u44 44),Z1852,Z1852⟩,⟨Z2768,Z7421,Z2768,Z2768⟩,Z3615⟩,⟨⟨(R (R u20 (R Z992 u18 18) 20) u24 24),(R (R Z5550 u36 36) u90 90),(R (R u20 (R Z992 u18 18) 20) u24 24),(R (R u20 (R Z992 u18 18) 20) u24 24)⟩,⟨Z2096,Z6563,Z2096,Z2096⟩,⟨Z2981,(R Z7702 u94 94),Z2981,Z2981⟩,Z3847⟩,⟨⟨Z1295,(R (R Z5769 u36 36) u106 106),Z1295,Z1295⟩,⟨Z2347,Z6888,Z2347,Z2347⟩,(R u127 Z3151 127),(R Z4810 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R Z4838 u8 8),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1392,Z5828,Z1392,Z1392⟩,⟨(R u102 Z2382 102),(R Z6960 u94 94),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3201⟩,⟨⟨(R u12 Z472 12),(R Z5114 u90 90),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6140,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2621 113),Z7133,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3325⟩,⟨⟨(R u79 Z745 79),(R Z5400 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z6452 u94 94),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u127 Z2847 127),(R Z7587 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3668⟩,⟨⟨(R u82 Z1108 82),Z5628,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2155,(R Z6612 u44 44),Z2155,Z2155⟩,⟨(R u127 Z3049 127),(R Z7759 u44 44),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4007 u8 8)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4858 u8 8),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u20 (R u12 Z1411 12) 20),Z5882,(R u20 (R u12 Z1411 12) 20),(R u20 (R u12 Z1411 12) 20)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7026,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z556 79),(R Z5152 u36 36),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6244,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2681,Z7169,Z2681,Z2681⟩,Z3460⟩,⟨⟨(R u15 Z768 15),(R Z5465 u36 36),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1977,(R Z6503 u94 94),Z1977,Z1977⟩,⟨(R u104 Z2897 104),(R Z7642 u94 94),(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3742⟩,⟨⟨(R u88 Z1210 88),Z5701,(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z2241,Z6668,Z2241,Z2241⟩,⟨Z3099,(R Z7847 u44 44),Z3099,Z3099⟩,(R Z4760 u8 8)⟩⟩,⟨⟨⟨Z290,(R Z4891 u8 8),Z290,Z290⟩,⟨Z1492,Z6067,Z1492,Z1492⟩,⟨(R u49 Z2522 49),Z7072,(R u49 Z2522 49),(R u49 Z2522 49)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z658 79),Z5187,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1796,Z6286,Z1796,Z1796⟩,⟨(R u113 Z2731 113),(R Z7351 u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3566⟩,⟨⟨(R u20 Z922 20),(R (R Z5532 u36 36) u90 90),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u104 (R u102 Z2067 102) 104),Z6535,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u113 Z2946 113),Z7683,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3810⟩,⟨⟨Z1259,Z5747,Z1259,Z1259⟩,⟨Z2319,Z6696,Z2319,Z2319⟩,Z3118,(R Z4797 u8 8)⟩⟩,⟨⟨⟨Z406,(R Z5081 u106 106),Z406,Z406⟩,⟨Z1511,Z6099,Z1511,Z1511⟩,⟨(R u49 Z2549 49),Z7114,(R u49 Z2549 49),(R u49 Z2549 49)⟩,(R u127 Z3292 127)⟩,⟨⟨Z719,Z5352,Z719,Z719⟩,⟨(R u104 Z1861 104),Z6340,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u102 Z2787 102),Z7431,(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3619⟩,⟨⟨Z1046,(R (R Z5569 u90 90) u106 106),Z1046,Z1046⟩,⟨Z2107,Z6571,Z2107,Z2107⟩,⟨Z2990,(R Z7722 u94 94),Z2990,Z2990⟩,Z3860⟩,⟨⟨Z1304,(R (R Z5773 u36 36) u106 106),Z1304,Z1304⟩,⟨Z2352,Z6895,Z2352,Z2352⟩,(R u127 Z3162 127),(R (R Z4815 u8 8) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4844 u8 8),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u12 Z1397 12),(R Z5839 u106 106),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u102 Z2389 102),(R Z6977 u44 44),(R u102 Z2389 102),(R u102 Z2389 102)⟩,Z3215⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z5134,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1606,(R Z6151 u44 44),Z1606,Z1606⟩,⟨(R u113 Z2632 113),Z7144,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3375⟩,⟨⟨(R u79 Z749 79),Z5405,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1958 102),Z6460,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2855,Z7622,Z2855,Z2855⟩,Z3697⟩,⟨⟨(R u82 Z1121 82),(R Z5656 u106 106),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R Z2162 u44 44),Z6619,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3057 127),Z7764,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4375 u90 90)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4865 u8 8) u36 36),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z6032,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2477 u44 44),Z7031,(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R u63 Z3242 63)⟩,⟨⟨(R (R u12 Z588 12) u44 44),(R Z5156 u36 36),(R (R u12 Z588 12) u44 44),(R (R u12 Z588 12) u44 44)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6252 u94 94),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2694,(R Z7296 u94 94),Z2694,Z2694⟩,Z3517⟩,⟨⟨(R u79 Z792 79),Z5486,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 Z2006 104),(R (R Z6514 u44 44) u94 94),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u88 Z2903 88),Z7649,(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3758⟩,⟨⟨(R u88 Z1217 88),(R (R Z5710 u36 36) u106 106),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2285,(R Z6676 u44 44),Z2285,Z2285⟩,Z3106,(R Z4764 u8 8)⟩⟩,⟨⟨⟨(R u15 Z314 15),(R Z4897 u8 8),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1496 u94 94),Z6079,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2527 113),Z7095,(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3263 127)⟩,⟨⟨Z678,Z5321,Z678,Z678⟩,⟨Z1812,Z6300,Z1812,Z1812⟩,⟨(R u113 Z2739 113),Z7361,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3578⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R Z5539 u90 90),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z6547,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u113 Z2955 113),Z7687,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3823⟩,⟨⟨(R (R Z1283 u81 81) u90 90),Z5751,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2331,Z6703,Z2331,Z2331⟩,Z3122,(R Z4801 u8 8)⟩⟩,⟨⟨⟨(R u65 Z434 65),Z5086,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1515,Z6108,Z1515,Z1515⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z7118 u94 94),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,(R u127 Z3296 127)⟩,⟨⟨(R Z723 u94 94),(R Z5363 u36 36),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1886,Z6404,Z1886,Z1886⟩,⟨(R u102 Z2799 102),(R Z7443 u94 94),(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3637⟩,⟨⟨(R Z1070 u81 81),(R Z5581 u90 90),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R Z2131 u106 106),(R Z6584 u44 44),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3013 u90 90),(R (R Z7726 u44 44) u94 94),(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z3866⟩,⟨⟨Z1362,(R Z5780 u36 36),Z1362,Z1362⟩,⟨Z2360,Z6917,Z2360,Z2360⟩,(R u127 Z3166 127),(R (R Z4820 u8 8) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22026 ok22026)
