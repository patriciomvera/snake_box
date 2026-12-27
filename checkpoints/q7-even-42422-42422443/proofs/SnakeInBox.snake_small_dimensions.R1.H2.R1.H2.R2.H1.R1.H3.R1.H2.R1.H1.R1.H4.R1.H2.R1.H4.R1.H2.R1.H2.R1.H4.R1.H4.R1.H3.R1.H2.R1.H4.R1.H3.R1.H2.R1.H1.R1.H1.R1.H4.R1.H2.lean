import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s34715 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162439) (lf 9002758795676143108132) (lf 57349)) (node (lf 1335331) (lf 1008926176385433690) (lf 1335331) (lf 1335331)) (node (lf 7315480589) (lf 1135009369000722472) (lf 7315480589) (lf 7315480589)) (node (lf 7986913395) (lf 6789032397843495747592) (lf 7986913395) (lf 7986913395))) (node (node (lf 40134926082057) (lf 3539313) (lf 8560118003799113007142) (lf 40134926082057)) (node (lf 25841409253391) (lf 963869282075574288) (lf 25841409253391) (lf 25841409253391)) (node (lf 53332287234073) (lf 7379535397975390371892) (lf 53332287234073) (lf 53332287234073)) (node (lf 113643749955258445950943320) (lf 828737104132898824) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14161191059) (lf 100066497314840) (lf 9003056040948131495986) (lf 14161191059)) (node (lf 1098979476296204436) (lf 113254932529176) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 12987084341976450662432) (lf 1008923971792142422) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1056879) (lf 8560036924712169029644) (lf 1056879) (lf 1056879))) (node (node (lf 14698111115) (lf 102265520603182) (lf 9003056054142271029322) (lf 14698111115)) (node (lf 1423205656064065564) (lf 1134992876326207516) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 66528037642341) (lf 1062939679261450276) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391773) (lf 8560027921910960783380) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597575) (lf 3539279) (lf 7453313358275015016484) (lf 1597575)) (node (lf 10773348927598900822020) (lf 85763786211344) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8781650092016033906830) (lf 123152819290152) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867123) (lf 666607517547266056) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 11476770955) (lf 3391869) (lf 8560280133385698639910) (lf 11476770955)) (node (lf 133602945179827) (lf 102262098051088) (lf 133602945179827) (lf 133602945179827)) (node (lf 138003542139083) (lf 9150593965840568942644) (lf 138003542139083) (lf 138003542139083)) (node (lf 1121531563521933496) (lf 9002902895471056437256) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10537312403) (lf 136352529055768) (lf 8707773031077955321912) (lf 10537312403)) (node (lf 135801968418967) (lf 963870381587218456) (lf 135801968418967) (lf 135801968418967)) (node (lf 1990887) (lf 738665112055087112) (lf 1990887) (lf 1990887)) (node (lf 2023663) (lf 8117369110137863028748) (lf 2023663) (lf 2023663))) (node (node (lf 85837127663781805736280084) (lf 138549404860462) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12027736550504451858438) (lf 9150422815860589019164) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 136355080093896) (lf 101161445589048) (lf 136355080093896) (lf 136355080093896)) (node (lf 3326245) (lf 7453286327881157722132) (lf 3326245) (lf 3326245)))) (node (node (node (lf 172037) (lf 3473755) (lf 7748542328248197529636) (lf 172037)) (node (lf 1035927981061849222) (lf 810733698323546128) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 133605092909203) (lf 1008906378532012078) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712114357) (lf 8707601867903835865096) (lf 16712114357) (lf 16712114357))) (node (node (lf 10537246853) (lf 107212852920336) (lf 828760191998033970) (lf 10537246853)) (node (lf 64325524299827) (lf 1135026961187029008) (lf 64325524299827) (lf 64325524299827)) (node (lf 8389369947) (lf 1116992771199991862) (lf 8389369947) (lf 8389369947)) (node (lf 16846250171) (lf 9003074032256896827400) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282159239) (lf 89620667564060) (lf 1044946171204288572) (lf 12282159239)) (node (lf 66524279021593) (lf 117655261069336) (lf 66524279021593) (lf 66524279021593)) (node (lf 7315693605) (lf 747674510333100044) (lf 7315693605) (lf 7315693605)) (node (lf 3162371) (lf 990868890009960460) (lf 3162371) (lf 3162371))) (node (node (lf 270363) (lf 1116992774085738550) (lf 270363) (lf 270363)) (node (lf 7047028807) (lf 9298167905236374257692) (lf 7047028807) (lf 7047028807)) (node (lf 68727060930667) (lf 990900776048754758) (lf 68727060930667) (lf 68727060930667)) (node (lf 3457327) (lf 81369766526996) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11208302727) (lf 3309923) (lf 8707908128071660404772) (lf 11208302727)) (node (lf 32438747488267) (lf 136347495235600) (lf 32438747488267) (lf 32438747488267)) (node (lf 103367511432038939215151126) (lf 1117010363385823278) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130775) (lf 8707628889501600137224) (lf 16712130775) (lf 16712130775))) (node (node (lf 10035172900632860393480) (lf 123158389325840) (lf 8707755013380910923826) (lf 10035172900632860393480)) (node (lf 93091568007182266614972436) (lf 1116978477548142616) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 139103322218653) (lf 963880278936961096) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852675792886373586534460) (lf 6789140486433576091660) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 84628054252196339615170568) (lf 113262784528424) (lf 9002920943954426413126) (lf 84628054252196339615170568)) (node (lf 94905178124558541550600218) (lf 837755296490520604) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7449927719) (lf 828743701672427540) (lf 7449927719) (lf 7449927719)) (node (lf 3440913) (lf 1044912086343942156) (lf 3440913) (lf 3440913))) (node (node (lf 1269911) (lf 963883583041880142) (lf 1269911) (lf 1269911)) (node (lf 6107553867) (lf 900818886352863272) (lf 6107553867) (lf 6107553867)) (node (lf 7449960495) (lf 127550328922200) (lf 7449960495) (lf 7449960495)) (node (lf 3359035) (lf 1062930883168370708) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 155655) (lf 3342663) (lf 8707628904894762926116) (lf 155655)) (node (lf 417827) (lf 1117012567442522202) (lf 417827) (lf 417827)) (node (lf 7315628045) (lf 109958679560232) (lf 7315628045) (lf 7315628045)) (node (lf 111830139851395719213236274) (lf 630578720528236552) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 9195012228) (lf 3309941) (lf 91265371176998) (lf 9195012228)) (node (lf 11142328850567594852366) (lf 1116991671687872528) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12691792317210438467608) (lf 8265042163909842763828) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 113643749955258445145505848) (lf 9002839845076273135624) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14161240211) (lf 109964249595928) (lf 945857082320977976) (lf 14161240211)) (node (lf 65424633258023) (lf 7516569624) (lf 65424633258023) (lf 65424633258023)) (node (lf 843877) (lf 9298276023513268551766) (lf 843877) (lf 843877)) (node (lf 1007727) (lf 6789167508031340363788) (lf 1007727) (lf 1007727))) (node (node (lf 15944730714125) (lf 113262784528430) (lf 1062970465587003480) (lf 15944730714125)) (node (lf 1515681) (lf 7896017197248293535772) (lf 1515681) (lf 1515681)) (node (lf 62129453998121) (lf 990883183862710310) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522845) (lf 6789149498030877360148) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335443) (lf 3342675) (lf 8707691955289546227748) (lf 1335443)) (node (lf 1368103) (lf 100059182202896) (lf 1368103) (lf 1368103)) (node (lf 1835214) (lf 138546787516456) (lf 1835214) (lf 1835214)) (node (lf 13724936103172250681396) (lf 9002677715489687502856) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 11476885643) (lf 3506557) (lf 9003074048749571244070) (lf 11476885643)) (node (lf 6863008549520194945170) (lf 1117002666804314128) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 120410684874907) (lf 9298276004821570879540) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615731) (lf 8707773004689676255240) (lf 8389615731) (lf 8389615731))) (node (node (lf 12147925125) (lf 89620667023388) (lf 1044936275599753272) (lf 12147925125)) (node (lf 1107986675685179542) (lf 1116992771199516696) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1925315) (lf 828737104602660872) (lf 1925315) (lf 1925315)) (node (lf 8658067577) (lf 828739301277106188) (lf 8658067577) (lf 8658067577))) (node (node (lf 86322065875085) (lf 981883685752750132) (lf 86322065875085) (lf 86322065875085)) (node (lf 113812943986823) (lf 900805694897848348) (lf 113812943986823) (lf 113812943986823)) (node (lf 7181262891) (lf 1098979471933562936) (lf 7181262891) (lf 7181262891)) (node (lf 3260711) (lf 8707664924895688933396) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074084997) (lf 3318163) (lf 8707773020082839044132) (lf 11074084997)) (node (lf 57727112241189) (lf 85769423388688) (lf 57727112241189) (lf 57727112241189)) (node (lf 16443400341) (lf 963872580610506798) (lf 16443400341) (lf 16443400341)) (node (lf 16443547829) (lf 6789149491433807593480) (lf 16443547829) (lf 16443547829))) (node (node (lf 1140973575) (lf 13086605328) (lf 9002839868166017318962) (lf 1140973575)) (node (lf 33538930286629) (lf 136347495825424) (lf 33538930286629) (lf 33538930286629)) (node (lf 6510321693) (lf 9298059835337991585850) (lf 6510321693) (lf 6510321693)) (node (lf 68727732084845) (lf 6789068428839538032652) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 13745439023113) (lf 1135014318951071772) (lf 1062964968028782652) (lf 13745439023113)) (node (lf 16711622839) (lf 119854284357656) (lf 16711622839) (lf 16711622839)) (node (lf 15906709733) (lf 76972189777932) (lf 15906709733) (lf 15906709733)) (node (lf 3285391) (lf 7453376395475658784780) (lf 3285391) (lf 3285391))) (node (node (lf 221207) (lf 963872585778118714) (lf 221207) (lf 221207)) (node (lf 57729259986953) (lf 100059182383144) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584194661) (lf 945866978798223434) (lf 7584194661) (lf 7584194661)) (node (lf 3227955) (lf 1098959680723976212) (lf 3227955) (lf 3227955)))) (node (node (node (lf 11208417415) (lf 3211625) (lf 765703200144965670) (lf 11208417415)) (node (lf 12550758539) (lf 109955994992656) (lf 12550758539) (lf 12550758539)) (node (lf 1108007568553951430) (lf 1135026961187029038) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577781975) (lf 7305712368694143107080) (lf 16577781975) (lf 16577781975))) (node (node (lf 1224996691971784712) (lf 136352529055760) (lf 9002920932959310135346) (lf 1224996691971784712)) (node (lf 99517816152213) (lf 100059182333976) (lf 99517816152213) (lf 99517816152213)) (node (lf 778331) (lf 981894677446475848) (lf 778331) (lf 778331)) (node (lf 141304224719085) (lf 7748371178268217606156) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3959660571) (lf 123151745089571) (lf 9003056051943247773766) (lf 3959660571)) (node (lf 138001260044443) (lf 981870486713860124) (lf 138001260044443) (lf 138001260044443)) (node (lf 16040927463) (lf 81370236518420) (lf 16040927463) (lf 16040927463)) (node (lf 3424531) (lf 8707854071681992327180) (lf 3424531) (lf 3424531))) (node (node (lf 1826967) (lf 1117005970372755534) (lf 1826967) (lf 1826967)) (node (lf 12175328519692063694858) (lf 98963563118632) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16040943823) (lf 1044956066809110620) (lf 16040943823) (lf 16040943823)) (node (lf 3522875) (lf 9003056024455457079316) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1106053) (lf 3391821) (lf 7453286336677250744356) (lf 1106053)) (node (lf 1466531) (lf 1117015863829921888) (lf 1466531) (lf 1466531)) (node (lf 12322920488879339945998) (lf 1135020364117164072) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16443662515) (lf 9002641686692668473352) (lf 16443662515) (lf 16443662515))) (node (node (lf 13422895236) (lf 3408249) (lf 1098969576328626214) (lf 13422895236)) (node (lf 30240126951443) (lf 981884780365135888) (lf 30240126951443) (lf 30240126951443)) (node (lf 1794139) (lf 8265105214304626065460) (lf 1794139) (lf 1794139)) (node (lf 136905775456441) (lf 74772696760328) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 29139004465171) (lf 119857706909720) (lf 1062950674377441336) (lf 29139004465171)) (node (lf 93696104730989123407855638) (lf 900818886352863256) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 942187) (lf 1117012562409291866) (lf 942187) (lf 942187)) (node (lf 909407) (lf 8707628891700623392780) (lf 909407) (lf 909407))) (node (node (lf 33537319477269) (lf 119859854393390) (lf 1099008059235991640) (lf 33537319477269)) (node (lf 1630403) (lf 9150395794262824747036) (lf 1630403) (lf 1630403)) (node (lf 108807456308923179341512744) (lf 1044928579018416170) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3473695) (lf 8560036929110215540756) (lf 3473695) (lf 3473695)))) (node (node (node (lf 872488965) (lf 3539287) (lf 990882084149493796) (lf 872488965)) (node (lf 30239724199943) (lf 117653515730960) (lf 30239724199943) (lf 30239724199943)) (node (lf 1522279352254513235) (lf 900818886352863278) (lf 1522279352254513235) (lf 1522279352254513235)) (node (lf 139104933028083) (lf 6789140484234552836104) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1155085) (lf 3408255) (lf 828755795830571050) (lf 1155085)) (node (lf 8929061901273685835922) (lf 981902372551442448) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8191345281055680184474) (lf 900819988549009462) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255135803) (lf 1044909887320686600) (lf 8255135803) (lf 8255135803))) (node (node (lf 1677910023) (lf 900827138327379996) (lf 8707854095871248138296) (lf 1677910023)) (node (lf 31339772813337) (lf 102262098051096) (lf 31339772813337) (lf 31339772813337)) (node (lf 8929278100447367282850) (lf 945830694914506760) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658034785) (lf 8117396131735627300876) (lf 8658034785) (lf 8658034785))) (node (node (lf 121506840682645) (lf 1135014320561684532) (lf 121506840682645) (lf 121506840682645)) (node (lf 118211393151111) (lf 927827292662120476) (lf 118211393151111) (lf 118211393151111)) (node (lf 15906726059) (lf 120952655151164) (lf 15906726059) (lf 15906726059)) (node (lf 3162411) (lf 7453313349478921994260) (lf 3162411) (lf 3162411)))) (node (node (node (lf 738671712145571973) (lf 3473761) (lf 8707809048879858073636) (lf 738671712145571973)) (node (lf 31338833158153) (lf 100059182333968) (lf 31338833158153) (lf 31338833158153)) (node (lf 134155184259220) (lf 1117002666804314158) (lf 134155184259220) (lf 134155184259220)) (node (lf 8121147495) (lf 8117315064743311228936) (lf 8121147495) (lf 8121147495))) (node (node (lf 3154239495) (lf 102265520603152) (lf 990889780730888242) (lf 3154239495)) (node (lf 64325255864357) (lf 85764994203672) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101305051) (lf 9298167921729048674362) (lf 15101305051) (lf 15101305051)) (node (lf 68727329366109) (lf 7748299120674179547148) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 31337759285257) (lf 98959536488483) (lf 134148203937852) (lf 31337759285257)) (node (lf 33539064487979) (lf 1117015860944044056) (lf 33539064487979) (lf 33539064487979)) (node (lf 15906676901) (lf 76972190007308) (lf 15906676901) (lf 15906676901)) (node (lf 3482023) (lf 909804096448970764) (lf 3482023) (lf 3482023))) (node (node (lf 516119) (lf 1008913531397734458) (lf 516119) (lf 516119)) (node (lf 57730333745161) (lf 117653515911208) (lf 57730333745161) (lf 57730333745161)) (node (lf 16980484331) (lf 1062960569982378058) (lf 16980484331) (lf 16980484331)) (node (lf 3424565) (lf 9002902902068126203924) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1122313) (lf 3260781) (lf 7453286337776762372134) (lf 1122313)) (node (lf 1400997) (lf 123151745138704) (lf 1400997) (lf 1400997)) (node (lf 9076798001593970114710) (lf 136347495825454) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2039929) (lf 8117369107938839773192) (lf 2039929) (lf 2039929))) (node (node (lf 3422724115) (lf 107212852920344) (lf 9002956961756329164850) (lf 3422724115)) (node (lf 134702591025317) (lf 123151745089560) (lf 134702591025317) (lf 134702591025317)) (node (lf 1827035) (lf 9298167929425630068808) (lf 1827035) (lf 1827035)) (node (lf 9445872513900345131228) (lf 8707601870102859120652) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6107389979) (lf 10939662376) (lf 9002956974950468698186) (lf 6107389979)) (node (lf 137451504222362) (lf 1134992876326158364) (lf 137451504222362) (lf 137451504222362)) (node (lf 16040911047) (lf 801730900001177636) (lf 16040911047) (lf 16040911047)) (node (lf 3293461) (lf 9003074034455920082956) (lf 3293461) (lf 3293461))) (node (node (lf 2214830097) (lf 1008923975214694486) (lf 2214830097) (lf 2214830097)) (node (lf 129207314768011) (lf 1008906378532012072) (lf 129207314768011) (lf 129207314768011)) (node (lf 70926084186217) (lf 1062977062656868447) (lf 70926084186217) (lf 70926084186217)) (node (lf 3350935) (lf 6789149506826970382372) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3408207) (lf 8560090981101837107236) (lf 1597573)) (node (lf 10773132748219717271556) (lf 136350381572208) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 13893197967) (lf 1008926169741606952) (lf 13893197967) (lf 13893197967)) (node (lf 16846315699) (lf 6789068426640514777096) (lf 16846315699) (lf 16846315699))) (node (node (lf 2885902347) (lf 3506553) (lf 9002920926362240368678) (lf 2885902347)) (node (lf 92487031301390908245950482) (lf 1135007169977434128) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 104576584825608357357895706) (lf 981883682330198068) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141303956185273) (lf 1098953083654209544) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10182836929063844724740) (lf 7516479512) (lf 8707755016679445807160) (lf 10182836929063844724740)) (node (lf 135802102669491) (lf 98963563118616) (lf 135802102669491) (lf 135802102669491)) (node (lf 1990885) (lf 9298276029010826690656) (lf 1990885) (lf 1990885)) (node (lf 2105591) (lf 7305712370893166362636) (lf 2105591) (lf 2105591))) (node (node (lf 51131384569877) (lf 13087146030) (lf 9003074085033454960744) (lf 51131384569877)) (node (lf 1630279) (lf 9150404801462079504412) (lf 1630279) (lf 1630279)) (node (lf 1117020816129425608) (lf 97862910935090) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3195173) (lf 9002776801278559600660) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1409392645) (lf 3293529) (lf 7453376408669798318116) (lf 1409392645)) (node (lf 127005875298439) (lf 136347495104528) (lf 127005875298439) (lf 127005875298439)) (node (lf 14698602707) (lf 1008905279020367918) (lf 14698602707) (lf 14698602707)) (node (lf 139104933028069) (lf 7748371176069194350600) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1946296333) (lf 3539327) (lf 1044928579018358826) (lf 1946296333)) (node (lf 31339638579221) (lf 1135024762163740688) (lf 31339638579221) (lf 31339638579221)) (node (lf 1810525) (lf 9150548930943806783542) (lf 1810525) (lf 1810525)) (node (lf 16980598971) (lf 8707854069482969071624) (lf 16980598971) (lf 16980598971))) (node (node (lf 3691175943) (lf 981891931620196380) (lf 909835981346619452) (lf 3691175943)) (node (lf 66524279136281) (lf 109958679560216) (lf 66524279136281) (lf 66524279136281)) (node (lf 860261) (lf 1062924286098661384) (lf 860261) (lf 860261)) (node (lf 2105597) (lf 891789696731414540) (lf 2105597) (lf 2105597))) (node (node (lf 990879889489084564) (lf 1008906383028650038) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8486466154191170060422) (lf 9150566931048665137180) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16846250155) (lf 134148203995196) (lf 16846250155) (lf 16846250155)) (node (lf 3326251) (lf 8707691946493453205524) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4765048839) (lf 3162467) (lf 1098968476817227812) (lf 4765048839)) (node (lf 10920940896786378440740) (lf 117653515862032) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 48934106587207) (lf 1117005965339246638) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986798647) (lf 6789167505832317108232) (lf 7986798647) (lf 7986798647))) (node (node (lf 13892706439) (lf 117660831105040) (lf 7453376416366379712562) (lf 13892706439)) (node (lf 64325524299797) (lf 963856087935844376) (lf 64325524299797) (lf 64325524299797)) (node (lf 14832853149) (lf 8043708267617806041160) (lf 14832853149) (lf 14832853149)) (node (lf 114852675792889672658419804) (lf 9002677717688710758412) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 48932092846089) (lf 107214597963816) (lf 1062977062656868412) (lf 48932092846089)) (node (lf 32439015923739) (lf 1135043453861691416) (lf 32439015923739) (lf 32439015923739)) (node (lf 7449944167) (lf 1098955282677751820) (lf 7449944167) (lf 7449944167)) (node (lf 3293449) (lf 9002920912068589207564) (lf 3293449) (lf 3293449))) (node (node (lf 86441664369572614215221262) (lf 963880284506996808) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 128106595147913) (lf 136347495284776) (lf 128106595147913) (lf 128106595147913)) (node (lf 7584211051) (lf 1044950569250971730) (lf 7584211051) (lf 7584211051)) (node (lf 3473719) (lf 9002920916466635718676) (lf 3473719) (lf 3473719)))) (node (node (node (lf 22541129293829) (lf 3441009) (lf 9002812839971183280166) (lf 22541129293829)) (node (lf 1351821) (lf 819754091852234768) (lf 1351821) (lf 1351821)) (node (lf 66526426882121) (lf 7379517383576880857140) (lf 66526426882121) (lf 66526426882121)) (node (lf 66528306077785) (lf 828737102253850632) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 82814444134824463330082835) (lf 10939121688) (lf 8560280139982768406578) (lf 82814444134824463330082835)) (node (lf 1098979476296319140) (lf 98959536537624) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12987084341976450695256) (lf 8043744299713359953998) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 1139548161054703836) (lf 747674507984289804) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14698127515) (lf 138549404860456) (lf 1098989367538155594) (lf 14698127515)) (node (lf 68723570860061) (lf 927827290380156956) (lf 68723570860061) (lf 68723570860061)) (node (lf 15503777959) (lf 945846088077295652) (lf 15503777959) (lf 15503777959)) (node (lf 3473689) (lf 738671706776043540) (lf 3473689) (lf 3473689))) (node (node (lf 6509830161) (lf 1117010366271782998) (lf 6509830161) (lf 6509830161)) (node (lf 1053962173196812426) (lf 900822184887795752) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1657395039200723052) (lf 6051162634893771505672) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3227973) (lf 747687704002871332) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 90117) (lf 3211591) (lf 765702100633337892) (lf 90117)) (node (lf 303139) (lf 119857707090010) (lf 303139) (lf 303139)) (node (lf 893021) (lf 963880277192015912) (lf 893021) (lf 893021)) (node (lf 7852679251) (lf 630578718649188360) (lf 7852679251) (lf 7852679251))) (node (node (lf 79791760533807327459983364) (lf 3539315) (lf 8707691956389057855526) (lf 79791760533807327459983364)) (node (lf 61026049810471) (lf 981883680853491728) (lf 61026049810471) (lf 61026049810471)) (node (lf 66526963769369) (lf 8264979113515059462196) (lf 66526963769369) (lf 66526963769369)) (node (lf 113643749955258445950943288) (lf 8117396129536604045320) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12013723795) (lf 107214597963800) (lf 9003074055346641010738) (lf 12013723795)) (node (lf 1499191) (lf 117653515911192) (lf 1499191) (lf 1499191)) (node (lf 17248821469) (lf 9150593984532266614870) (lf 17248821469) (lf 17248821469)) (node (lf 1056863) (lf 8707610877302113878028) (lf 1056863) (lf 1056863))) (node (node (lf 14698373275) (lf 109962102112302) (lf 9003074068540780544074) (lf 14698373275)) (node (lf 516155) (lf 6715425576528734748700) (lf 516155) (lf 516155)) (node (lf 62129454227497) (lf 1098968476817285156) (lf 62129454227497) (lf 62129454227497)) (node (lf 3440925) (lf 8707601874500905631764) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1204363) (lf 3162451) (lf 828752497295687716) (lf 1204363)) (node (lf 12148056197) (lf 2684551184) (lf 12148056197) (lf 12148056197)) (node (lf 15101190345) (lf 1117015860944044072) (lf 15101190345) (lf 15101190345)) (node (lf 68727597867109) (lf 8117233999950018412552) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 13624254603) (lf 3416479) (lf 8707854085975643488294) (lf 13624254603)) (node (lf 102816485367955) (lf 1116994970222805008) (lf 102816485367955) (lf 102816485367955)) (node (lf 121510733373595) (lf 9298167918430513791028) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153058410315186360) (lf 7748542312855034740744) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12147925139) (lf 138549404860440) (lf 945857082723811384) (lf 12147925139)) (node (lf 828762948696850582) (lf 981884780365135896) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1892547) (lf 747672311309844488) (lf 1892547) (lf 1892547)) (node (lf 1958111) (lf 8560090967907697573900) (lf 1958111) (lf 1958111))) (node (node (lf 85837127663781805736280076) (lf 138551552344110) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12027736550504854511622) (lf 7896107269240841109532) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 136355080077512) (lf 891813887665029176) (lf 136355080077512) (lf 136355080077512)) (node (lf 3162407) (lf 7748434233061047418900) (lf 3162407) (lf 3162407)))) (node (node (node (lf 303109) (lf 3490139) (lf 909817290588504100) (lf 303109)) (node (lf 1035927981061849222) (lf 900805692213133328) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8929206034056095482002) (lf 100063074762798) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980549861) (lf 9002749773083725561864) (lf 16980549861) (lf 16980549861))) (node (node (lf 85771370446980) (lf 10939072528) (lf 828760193877082162) (lf 85771370446980)) (node (lf 29140480991253) (lf 123152819290128) (lf 29140480991253) (lf 29140480991253)) (node (lf 6241869853) (lf 1135007169977909302) (lf 6241869853) (lf 6241869853)) (node (lf 16846119099) (lf 6051198665889813790732) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429642887) (lf 107212853608476) (lf 1062960569982206012) (lf 14429642887)) (node (lf 11511308765289750364200) (lf 1117010363385823256) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 958565) (lf 765688908842614796) (lf 958565) (lf 958565)) (node (lf 3187075) (lf 1044912086343712780) (lf 3187075) (lf 3187075))) (node (node (lf 270359) (lf 1116999922186387510) (lf 270359) (lf 270359)) (node (lf 4899528713) (lf 1116978477548830748) (lf 4899528713) (lf 4899528713)) (node (lf 7584194667) (lf 1044943972181205062) (lf 7584194667) (lf 7584194667)) (node (lf 3506479) (lf 990873288056471572) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13355786375) (lf 3342691) (lf 9003056033251550101540) (lf 13355786375)) (node (lf 58827831894059) (lf 138546786926608) (lf 58827831894059) (lf 58827831894059)) (node (lf 103367511432038939215052822) (lf 1135024762163740718) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130743) (lf 9002776794681489833992) (lf 16712130743) (lf 16712130743))) (node (node (lf 10035172900632860393480) (lf 10939662352) (lf 9002902918560800620594) (lf 10035172900632860393480)) (node (lf 101716973740197) (lf 1134992876326060056) (lf 101716973740197) (lf 101716973740197)) (node (lf 16980353181) (lf 9150548940839411433544) (lf 16980353181) (lf 16980353181)) (node (lf 139105067245805) (lf 738667308729532428) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 84628054252200188107210760) (lf 117658683621416) (lf 1044943972181147718) (lf 84628054252200188107210760)) (node (lf 102816351084699) (lf 900805692213231644) (lf 102816351084699) (lf 102816351084699)) (node (lf 7986798663) (lf 891794096455729172) (lf 7986798663) (lf 7986798663)) (node (lf 3457297) (lf 1062926485121859596) (lf 3457297) (lf 3457297))) (node (node (lf 1269903) (lf 981897981551394894) (lf 1269903) (lf 1269903)) (node (lf 7181295691) (lf 927840484519739432) (lf 7181295691) (lf 7181295691)) (node (lf 7449927759) (lf 129749620555839) (lf 7449927759) (lf 7449927759)) (node (lf 3391803) (lf 1098959680724205588) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 155659) (lf 3457353) (lf 6789203550022498926628) (lf 155659)) (node (lf 1351843) (lf 1135026965952036954) (lf 1351843) (lf 1351843)) (node (lf 1495254456089526284) (lf 1117002666804314152) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 16577896691) (lf 8117197971152999383048) (lf 16577896691) (lf 16577896691))) (node (node (lf 109960357789828) (lf 3342709) (lf 990883183661121574) (lf 109960357789828)) (node (lf 11142328850567594819598) (lf 1135006070465789968) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12691900407449987498008) (lf 900818889037381684) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 113643749955257345633878072) (lf 891787497708158984) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14161436819) (lf 113262784528408) (lf 101160975827000) (lf 14161436819)) (node (lf 65424633258007) (lf 136347495284760) (lf 65424633258007) (lf 65424633258007)) (node (lf 876645) (lf 1008926170815397978) (lf 876645) (lf 876645)) (node (lf 1007711) (lf 765688906493804556) (lf 1007711) (lf 1007711))) (node (node (lf 33537051025429) (lf 117658683621422) (lf 1098999263142838360) (lf 33537051025429)) (node (lf 2105529) (lf 8043591149838238384156) (lf 2105529) (lf 2105529)) (node (lf 66527500509225) (lf 1044926379995160614) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359007) (lf 747678906030800916) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597587) (lf 3359063) (lf 9002839860469435924516) (lf 1597587)) (node (lf 30239724216359) (lf 102258473893904) (lf 30239724216359) (lf 30239724216359)) (node (lf 1835208) (lf 1135043453861691432) (lf 1835208) (lf 1835208)) (node (lf 13724918087124272316468) (lf 6125057697579801018376) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 13624369291) (lf 3539325) (lf 8707664936990316838954) (lf 13624369291)) (node (lf 8929061901273753084066) (lf 1135017065582231568) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 138003407855771) (lf 7896044233139708969014) (lf 138003407855771) (lf 138003407855771)) (node (lf 8389615707) (lf 9002920909869565952008) (lf 8389615707) (lf 8389615707))) (node (node (lf 810733704834072708) (lf 819744752848519196) (lf 1062950674377670712) (lf 810733704834072708)) (node (lf 1107986125593821334) (lf 1135007169977434136) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1925283) (lf 74773166522376) (lf 1925283) (lf 1925283)) (node (lf 8658067569) (lf 7453313345080875483148) (lf 8658067569) (lf 8658067569))) (node (node (lf 121506572230805) (lf 1008905283517022260) (lf 121506572230805) (lf 121506572230805)) (node (lf 127008023060679) (lf 9150485866255372320796) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040960235) (lf 108858027065404) (lf 16040960235) (lf 16040960235)) (node (lf 3309863) (lf 9002812830075578630164) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000375941) (lf 3375457) (lf 9002920925262728740900) (lf 10000375941)) (node (lf 31338833174537) (lf 1116978477548142608) (lf 31338833174537) (lf 31338833174537)) (node (lf 16443482261) (lf 1008908577555300398) (lf 16443482261) (lf 16443482261)) (node (lf 9298276040563618513076) (lf 747672308961034248) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 3154255887) (lf 98966985670672) (lf 891810587452342322) (lf 3154255887)) (node (lf 33538930286613) (lf 138546787516432) (lf 33538930286613) (lf 33538930286613)) (node (lf 68725987057693) (lf 9298122885732774887482) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727732084797) (lf 666609714691473420) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 31337759301653) (lf 3087335459) (lf 120952453791804) (lf 31337759301653)) (node (lf 16711622837) (lf 1117012562409111576) (lf 16711622837) (lf 16711622837)) (node (lf 16443580645) (lf 891789698409218060) (lf 16443580645) (lf 16443580645)) (node (lf 3293443) (lf 8707754992490189996044) (lf 3293443) (lf 3293443))) (node (node (lf 221199) (lf 963877535123947578) (lf 221199) (lf 221199)) (node (lf 7047159881) (lf 102258474074152) (lf 7047159881) (lf 7047159881)) (node (lf 8389533805) (lf 111057050468426) (lf 8389533805) (lf 8389533805)) (node (lf 3277107) (lf 7453376399873705295892) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13355901063) (lf 3309929) (lf 8117333095634495160358) (lf 13355901063)) (node (lf 15772115115) (lf 113254932529168) (lf 15772115115) (lf 15772115115)) (node (lf 999917328870719638) (lf 123152819290158) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577781943) (lf 7453286321284087955464) (lf 16577781943) (lf 16577781943))) (node (node (lf 1224996691971768328) (lf 138549404860432) (lf 945853784188928050) (lf 1224996691971768328)) (node (lf 134702322573477) (lf 102258474024984) (lf 134702322573477) (lf 134702322573477)) (node (lf 778327) (lf 9298140907827865796680) (lf 778327) (lf 778327)) (node (lf 141304224719069) (lf 738667310608580620) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6107144219) (lf 123156241842216) (lf 9003074066341757288518) (lf 6107144219)) (node (lf 102816283967642) (lf 1008892084880736284) (lf 102816283967642) (lf 102816283967642)) (node (lf 16577798375) (lf 990873288258060308) (lf 16577798375) (lf 16577798375)) (node (lf 3178773) (lf 9003001976861882023948) (lf 3178773) (lf 3178773))) (node (node (lf 999887088542466190) (lf 1135020368882270286) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 129207314800843) (lf 1116991671687872552) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911055) (lf 1062970465587003455) (lf 16040911055) (lf 16040911055)) (node (lf 3277117) (lf 9003074038853966594068) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1138821) (lf 3490125) (lf 7748434241857140441124) (lf 1138821)) (node (lf 1351717) (lf 1117015865977405536) (lf 1351717) (lf 1351717)) (node (lf 12322920488879339913230) (lf 1008923970718318632) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577880275) (lf 6051198663690790535176) (lf 16577880275) (lf 16577880275))) (node (node (lf 1138699) (lf 3424633) (lf 9002902911963730853926) (lf 1138699)) (node (lf 63225610018867) (lf 1008906378532012048) (lf 63225610018867) (lf 63225610018867)) (node (lf 50033349713947) (lf 963869283820683316) (lf 50033349713947) (lf 50033349713947)) (node (lf 141303956283625) (lf 990866690986704904) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 29139004497941) (lf 119859854393368) (lf 1098979471933276216) (lf 29139004497941)) (node (lf 93696104730989123407757334) (lf 927840484519739416) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 13060808272824844976162) (lf 9298276025712291807322) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 909375) (lf 9002776796880513089548) (lf 909375) (lf 909375))) (node (node (lf 33537319477261) (lf 123156241842222) (lf 8707908158857985982556) (lf 33537319477261)) (node (lf 1663171) (lf 9297969746852769595420) (lf 1663171) (lf 1663171)) (node (lf 108807751456828358694338600) (lf 1098971775352168490) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3490079) (lf 8707610881700160389140) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1409359877) (lf 3178841) (lf 1044925280483246116) (lf 1409359877)) (node (lf 56628540203047) (lf 119852807421968) (lf 56628540203047) (lf 56628540203047)) (node (lf 1522266157846519826) (lf 927840484519739438) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 16712114419) (lf 738665109706276872) (lf 16712114419) (lf 16712114419))) (node (node (lf 15944059559947) (lf 3441023) (lf 8117396148228301717546) (lf 15944059559947)) (node (lf 1482805) (lf 1008923970718318608) (lf 1482805) (lf 1482805)) (node (lf 9224371956933029675162) (lf 9298059833138968330294) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599027) (lf 1062924286098604040) (lf 16980599027) (lf 16980599027))) (node (node (lf 3691192343) (lf 927848736091652124) (lf 9003002001051137835064) (lf 3691192343)) (node (lf 66524279136309) (lf 1135009369000722456) (lf 66524279136309) (lf 66524279136309)) (node (lf 1876069) (lf 74773166751752) (lf 1876069) (lf 1876069)) (node (lf 8657969249) (lf 8560117989505461846028) (lf 8657969249) (lf 8657969249))) (node (node (lf 121506840682637) (lf 837769597188259894) (lf 121506840682637) (lf 121506840682637)) (node (lf 8486466157489772093634) (lf 8265105201110486532124) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040943819) (lf 127550328922172) (lf 16040943819) (lf 16040943819)) (node (lf 3195179) (lf 828743701202665492) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1105927) (lf 3490145) (lf 990882084149723172) (lf 1105927)) (node (lf 57728185999397) (lf 102258474024976) (lf 57728185999397) (lf 57728185999397)) (node (lf 16376283284) (lf 1135017065582231598) (lf 16376283284) (lf 16376283284)) (node (lf 8121147479) (lf 8560036922513145774088) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301723143) (lf 109964249595920) (lf 1044932977064640562) (lf 5301723143)) (node (lf 64325255864341) (lf 810733698323546136) (lf 64325255864341) (lf 64325255864341)) (node (lf 139103322218715) (lf 1116994970223247418) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727329366077) (lf 666609716570521612) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 48929945329673) (lf 98966985670696) (lf 1044956066809086012) (lf 48929945329673)) (node (lf 67624059232307) (lf 1135030259721961496) (lf 67624059232307) (lf 67624059232307)) (node (lf 16443547813) (lf 990868890211549196) (lf 16443547813) (lf 16443547813)) (node (lf 3383707) (lf 8117477196528920117260) (lf 3383707) (lf 3383707))) (node (node (lf 778263) (lf 102265521045562) (lf 778263) (lf 778263)) (node (lf 12101532535098123534344) (lf 119852807602216) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16980484325) (lf 1098989367538212938) (lf 16980484325) (lf 16980484325)) (node (lf 3359031) (lf 7748542319452104507412) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13745036271623) (lf 3285391) (lf 801731999043043366) (lf 13745036271623)) (node (lf 1400973) (lf 7516569616) (lf 1400973) (lf 1400973)) (node (lf 53332287348809) (lf 138546787516462) (lf 53332287348809) (lf 53332287348809)) (node (lf 66528440393833) (lf 8560090965708674318344) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5570207763) (lf 10939072536) (lf 1044932977064869938) (lf 5570207763)) (node (lf 134702591025301) (lf 7516520472) (lf 134702591025301) (lf 134702591025301)) (node (lf 1827031) (lf 1117002666804641864) (lf 1827031) (lf 1827031)) (node (lf 1153060609606975724) (lf 9002749775282748817420) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10537361555) (lf 13087146024) (lf 990902974870650954) (lf 10537361555)) (node (lf 1126002723126591642) (lf 810733698323693596) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16040911015) (lf 828752497765449764) (lf 16040911015) (lf 16040911015)) (node (lf 3326229) (lf 6125057704176870785044) (lf 3326229) (lf 3326229))) (node (node (lf 6509830173) (lf 1008923977362178134) (lf 6509830173) (lf 6509830173)) (node (lf 1053962173398212802) (lf 100063074762792) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13577380161132323242088) (lf 1099005860212703327) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3547567) (lf 747687702123823140) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3440975) (lf 8707664933691781955620) (lf 1138823)) (node (lf 10773348927599102173218) (lf 136352529055856) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 16040714439) (lf 119854284357672) (lf 16040714439) (lf 16040714439)) (node (lf 16309182643) (lf 666607515668217864) (lf 16309182643) (lf 16309182643))) (node (node (lf 5033517067) (lf 3187075) (lf 1044926379995103270) (lf 5033517067)) (node (lf 92487031319405306755432466) (lf 963872580610506768) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 121510733439179) (lf 9150566944242804670516) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153058410315284712) (lf 891787498916200456) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10182836931262867980292) (lf 10939662360) (lf 909828285704781880) (lf 10182836931262867980292)) (node (lf 101717107859607) (lf 1135006070465789976) (lf 101717107859607) (lf 101717107859607)) (node (lf 1876163) (lf 1135043453861691504) (lf 1876163) (lf 1876163)) (node (lf 2105583) (lf 7453286323483111211020) (lf 2105583) (lf 2105583))) (node (node (lf 51131384569869) (lf 136347495284771) (lf 51131384569869) (lf 51131384569869)) (node (lf 12027736550504854519879) (lf 7379535384781250838556) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 136355080093924) (lf 1044932977064927282) (lf 136355080093924) (lf 136355080093924)) (node (lf 3227941) (lf 6789203541226405904404) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483134469) (lf 3342681) (lf 8117459195324550135844) (lf 2483134469)) (node (lf 100066766635142) (lf 138546786795536) (lf 100066766635142) (lf 100066766635142)) (node (lf 16309215443) (lf 98963563118638) (lf 16309215443) (lf 16309215443)) (node (lf 16980582645) (lf 738665111585325064) (lf 16980582645) (lf 16980582645))) (node (node (lf 1946263557) (lf 10938941456) (lf 1062942977796276266) (lf 1946263557)) (node (lf 64325255864371) (lf 1008926169741606928) (lf 64325255864371) (lf 64325255864371)) (node (lf 6510321755) (lf 8265123229802647207990) (lf 6510321755) (lf 6510321755)) (node (lf 16846315739) (lf 9003001974662858768392) (lf 16846315739) (lf 16846315739))) (node (node (lf 5838921751) (lf 1008892084880695324) (lf 108857557303356) (lf 5838921751)) (node (lf 31339638497305) (lf 1117002666804314136) (lf 31339638497305) (lf 31339638497305)) (node (lf 7047258149) (lf 1098953083654496264) (lf 7047258149) (lf 7047258149)) (node (lf 17249018081) (lf 909804095509331980) (lf 17249018081) (lf 17249018081))) (node (node (lf 990879889489084556) (lf 1008913531129298998) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8486466157489704943750) (lf 9298140883638609985564) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15772246187) (lf 909835982755938374) (lf 15772246187) (lf 15772246187)) (node (lf 3359023) (lf 9002839851673342902292) (lf 3359023) (lf 3359023)))) (node (node (node (lf 79187223900077411688054791) (lf 3195235) (lf 8560280132286187012132) (lf 79187223900077411688054791)) (node (lf 10920940896786378440712) (lf 119852807553040) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 48934106587159) (lf 1135020364117164078) (lf 48934106587159) (lf 48934106587159)) (node (lf 7986667575) (lf 765686707470549000) (lf 7986667575) (lf 7986667575))) (node (node (lf 113259295359110) (lf 119857706909712) (lf 7748524321546269409330) (lf 113259295359110)) (node (lf 64324987297813) (lf 981870486713761816) (lf 64324987297813) (lf 64324987297813)) (node (lf 139103053766813) (lf 9298086864632337252424) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792889672658419772) (lf 6125057699778824273932) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 84626873552489231146975240) (lf 102265520603176) (lf 1099005860212703292) (lf 84626873552489231146975240)) (node (lf 67623924949035) (lf 85764994301980) (lf 67623924949035) (lf 67623924949035)) (node (lf 7986815079) (lf 738671709124853780) (lf 7986815079) (lf 7986815079)) (node (lf 3244301) (lf 8707809035685718540300) (lf 3244301) (lf 3244301))) (node (node (lf 1319067) (lf 1008916280780783688) (lf 1319067) (lf 1319067)) (node (lf 15638012041) (lf 138546786975784) (lf 15638012041) (lf 15638012041)) (node (lf 7584211047) (lf 1062964968028889170) (lf 7584211047) (lf 7584211047)) (node (lf 3506487) (lf 8707809040083765051412) (lf 3506487) (lf 3506487)))) (node (node (node (lf 22541666230281) (lf 3457393) (lf 828753594928267302) (lf 22541666230281)) (node (lf 1941669) (lf 837768490630152208) (lf 1941669) (lf 1941669)) (node (lf 48934106505241) (lf 8264961099116549947444) (lf 48934106505241) (lf 48934106505241)) (node (lf 66528306077753) (lf 7305739390291907379208) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10134659219) (lf 13086605336) (lf 8707854092572713254962) (lf 10134659219)) (node (lf 1098979476296319124) (lf 100059182383128) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12986944728738600517664) (lf 8265123242996786741326) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 1153060609204256988) (lf 7453232280287582666764) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 12550627475) (lf 98966985670702) (lf 8560280153176907939914) (lf 12550627475)) (node (lf 68723570810909) (lf 1008892084880785436) (lf 68723570810909) (lf 68723570810909)) (node (lf 9076870068535266164902) (lf 90166329540644) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490073) (lf 7453223277486374420500) (lf 3490073) (lf 3490073))) (node (node (lf 1319069) (lf 1117010368419266646) (lf 1319069) (lf 1319069)) (node (lf 761931) (lf 1008908577555300392) (lf 761931) (lf 761931)) (node (lf 1657395039200723048) (lf 6124949611188743929864) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3260741) (lf 8117315080136474017828) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 155653) (lf 3260743) (lf 765702102512386084) (lf 155653)) (node (lf 319523) (lf 119859854573658) (lf 319523) (lf 319523)) (node (lf 761869) (lf 981894675969933352) (lf 761869) (lf 761869)) (node (lf 7852679219) (lf 7453115184498247565320) (lf 7852679219) (lf 7852679219))) (node (node (lf 79791760605864921497911300) (lf 3178869) (lf 9002839861568947552294) (lf 79791760605864921497911300)) (node (lf 11142112669538808283150) (lf 1008905279020367888) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 66526426767385) (lf 837768494254080052) (lf 66526426767385) (lf 66526426767385)) (node (lf 113643749955258445950812216) (lf 8560117987306438590472) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14161207443) (lf 102265520603160) (lf 891813885987225656) (lf 14161207443)) (node (lf 31339772796967) (lf 119852807602200) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101304993) (lf 9298167937122211463254) (lf 15101304993) (lf 15101304993)) (node (lf 1056831) (lf 9002758782482003574796) (lf 1056831) (lf 1056831))) (node (node (lf 8043618171440365453450) (lf 109964249595950) (lf 1062964968028831826) (lf 8043618171440365453450)) (node (lf 516151) (lf 7379508363183486566428) (lf 516151) (lf 516151)) (node (lf 66528037642313) (lf 801731999512805414) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473693) (lf 9002749779680795328532) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1335435) (lf 3195219) (lf 8117396144929766834212) (lf 1335435)) (node (lf 15369412773) (lf 3087204368) (lf 15369412773) (lf 15369412773)) (node (lf 15034073288) (lf 1135030259721961512) (lf 15034073288) (lf 15034073288)) (node (lf 68727597867061) (lf 8559955857719852957704) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11476787339) (lf 3441021) (lf 8707908129171172032550) (lf 11476787339)) (node (lf 133603213615283) (lf 981894675969933328) (lf 133603213615283) (lf 133603213615283)) (node (lf 138003542139035) (lf 1116991671688364084) (lf 138003542139035) (lf 138003542139035)) (node (lf 1153058410180968632) (lf 909801897425715208) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10537312389) (lf 138551552344088) (lf 8707809059874974351416) (lf 10537312389)) (node (lf 1107986675685277862) (lf 1008906378532012056) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1892515) (lf 765686709819359240) (lf 1892515) (lf 1892515)) (node (lf 1153058960071049438) (lf 8707664920497642422284) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 85837127663780156267462668) (lf 819754099167117364) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 118211393167559) (lf 8043681221830785957916) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925227) (lf 909828286174543928) (lf 1925227) (lf 1925227)) (node (lf 3211559) (lf 801722103438393364) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9463472261) (lf 3539291) (lf 8117477209723059650596) (lf 9463472261)) (node (lf 31338833174565) (lf 981870486713761808) (lf 31338833174565) (lf 31338833174565)) (node (lf 16443482323) (lf 1116992771199516718) (lf 16443482323) (lf 16443482323)) (node (lf 139104664461493) (lf 6272640657369000624136) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1171471) (lf 13086556176) (lf 8117396152626348228658) (lf 1171471)) (node (lf 64324987412517) (lf 1117015860944044048) (lf 64324987412517) (lf 64324987412517)) (node (lf 68725718605853) (lf 9298276005921082507318) (lf 68725718605853) (lf 68725718605853)) (node (lf 9298289549712696230074) (lf 6272559594774731063308) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14429905047) (lf 1116982328255512604) (lf 1098989367538040892) (lf 14429905047)) (node (lf 12416639157) (lf 1135024762163740696) (lf 12416639157) (lf 12416639157)) (node (lf 7852564517) (lf 801717705861644300) (lf 7852564517) (lf 7852564517)) (node (lf 3219847) (lf 1062926485121630220) (lf 3219847) (lf 3219847))) (node (node (lf 270351) (lf 1135007172595253302) (lf 270351) (lf 270351)) (node (lf 57730333745223) (lf 9298275991627431346204) (lf 57730333745223) (lf 57730333745223)) (node (lf 8389501035) (lf 1062958370959122502) (lf 8389501035) (lf 8389501035)) (node (lf 3522863) (lf 1044916484390223892) (lf 3522863) (lf 3522863)))) (node (node (node (lf 11208351879) (lf 3539303) (lf 9003074047650059616292) (lf 11208351879)) (node (lf 10994736874783047434250) (lf 98959536537616) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 135804116164807) (lf 119854284357678) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880279) (lf 6789203534629336137736) (lf 16577880279) (lf 16577880279))) (node (node (lf 1224988445433233416) (lf 13087146000) (lf 8560199075189475590194) (lf 1224988445433233416)) (node (lf 101716973740181) (lf 3087335448) (lf 101716973740181) (lf 101716973740181)) (node (lf 1135030266232520860) (lf 9298122893429356281928) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139105067245789) (lf 7305649320498383061004) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 84628054252200188107194376) (lf 117660831105064) (lf 1062958370959065158) (lf 84628054252200188107194376)) (node (lf 138001260109995) (lf 927827290380107804) (lf 138001260109995) (lf 138001260109995)) (node (lf 6912794663) (lf 909808494965243924) (lf 6912794663) (lf 6912794663)) (node (lf 3490065) (lf 1098955282677694476) (lf 3490065) (lf 3490065))) (node (node (lf 1826971) (lf 1008919579315667022) (lf 1826971) (lf 1826971)) (node (lf 7181393995) (lf 981883680853491752) (lf 7181393995) (lf 7181393995)) (node (lf 7449927727) (lf 129749620613208) (lf 7449927727) (lf 7449927727)) (node (lf 3440955) (lf 8707854076080038838292) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 286739) (lf 3162443) (lf 801730897652367396) (lf 286739)) (node (lf 1368227) (lf 123156241973344) (lf 1368227) (lf 1368227)) (node (lf 1695823) (lf 1135017065582231592) (lf 1695823) (lf 1695823)) (node (lf 16846332147) (lf 8559919828922833928200) (lf 16846332147) (lf 16846332147))) (node (node (lf 109960357789828) (lf 3252619) (lf 1044926379994873894) (lf 109960357789828)) (node (lf 1466419) (lf 900819985864507408) (lf 1466419) (lf 1466419)) (node (lf 12691900403601495359512) (lf 9298059832039456702516) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 136905775554793) (lf 909801896486076424) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 7748434236364146507923) (lf 117658683621400) (lf 990893079265771576) (lf 7748434236364146507923)) (node (lf 93694038668630720082395158) (lf 138546786975768) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 942181) (lf 9150593986731289870426) (lf 942181) (lf 942181)) (node (lf 1007679) (lf 7453250294686092181516) (lf 1007679) (lf 1007679))) (node (node (lf 33537051025421) (lf 117660831105070) (lf 1062977062656868440) (lf 33537051025421)) (node (lf 2105505) (lf 8264952078723155656732) (lf 2105505) (lf 2105505)) (node (lf 108807751488355205487820872) (lf 1098969576328912934) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3408159) (lf 747678907909849108) (lf 3408159) (lf 3408159)))) (node (node (node (lf 7158066364012550996100) (lf 3424599) (lf 909817289648865316) (lf 7158066364012550996100)) (node (lf 30239321546759) (lf 109955994812432) (lf 30239321546759) (lf 30239321546759)) (node (lf 1728595) (lf 819754091852234798) (lf 1728595) (lf 1728595)) (node (lf 13724936101522781798452) (lf 6272631650169745866760) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 13624500363) (lf 3359103) (lf 9002812842170206535722) (lf 13624500363)) (node (lf 8929043885775664726162) (lf 1008919572671741968) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 138003407790235) (lf 8264979114614571089974) (lf 138003407790235) (lf 138003407790235)) (node (lf 8389615675) (lf 945830694444744712) (lf 8389615675) (lf 8389615675))) (node (node (lf 1237015) (lf 878301993364799516) (lf 1098979471933505592) (lf 1237015)) (node (lf 1515577) (lf 963872580610506776) (lf 1515577) (lf 1515577)) (node (lf 1990851) (lf 891787499385962504) (lf 1990851) (lf 1990851)) (node (lf 8658067553) (lf 7748461250260765179916) (lf 8658067553) (lf 8658067553))) (node (node (lf 121506572230797) (lf 1008913530995081268) (lf 121506572230797) (lf 121506572230797)) (node (lf 118210990497927) (lf 9298059818845317169180) (lf 118210990497927) (lf 118210990497927)) (node (lf 16846266603) (lf 111057050353724) (lf 16846266603) (lf 16846266603)) (node (lf 3375401) (lf 828743699323617300) (lf 3375401) (lf 3375401)))) (node (node (node (lf 11074117765) (lf 3408225) (lf 945846087607533604) (lf 11074117765)) (node (lf 57728185999399) (lf 3087335440) (lf 57728185999399) (lf 57728185999399)) (node (lf 16376365266) (lf 1008916274136809518) (lf 16376365266) (lf 16376365266)) (node (lf 2023543) (lf 7453232278088559411208) (lf 2023543) (lf 2023543))) (node (node (lf 5301739535) (lf 100066497314832) (lf 909824986230259762) (lf 5301739535)) (node (lf 64325524332597) (lf 1135043453861691408) (lf 64325524332597) (lf 64325524332597)) (node (lf 8389369885) (lf 9150566947541339553850) (lf 8389369885) (lf 8389369885)) (node (lf 68727732019261) (lf 7305577262904345001996) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 48929945346069) (lf 10939121704) (lf 127550328864828) (lf 48929945346069)) (node (lf 136351858475188) (lf 1135026961187029016) (lf 136351858475188) (lf 136351858475188)) (node (lf 15638241445) (lf 909804096918732812) (lf 15638241445) (lf 15638241445)) (node (lf 3318163) (lf 9002902897670079692812) (lf 3318163) (lf 3318163))) (node (node (lf 778267) (lf 981891933633462330) (lf 778267) (lf 778267)) (node (lf 5973286921) (lf 109955994992680) (lf 5973286921) (lf 5973286921)) (node (lf 8389501029) (lf 990902975072010314) (lf 8389501029) (lf 8389501029)) (node (lf 3309875) (lf 8560181044298291658772) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13356032135) (lf 3342697) (lf 8560054953404329705510) (lf 13356032135)) (node (lf 15771984011) (lf 117653515911184) (lf 15771984011) (lf 15771984011)) (node (lf 1108007568553951382) (lf 1117015860944044078) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577650871) (lf 7748434226463977652232) (lf 16577650871) (lf 16577650871))) (node (node (lf 1204243) (lf 138551552344080) (lf 8560235103986494619698) (lf 1204243)) (node (lf 134702322573461) (lf 109955994943512) (lf 134702322573461) (lf 134702322573461)) (node (lf 778319) (lf 1008916275210747976) (lf 778319) (lf 778319)) (node (lf 141304224653533) (lf 8117306059743079727116) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 3959644179) (lf 123158389325864) (lf 8560235117180634153034) (lf 3959644179)) (node (lf 137451504287914) (lf 85769423487004) (lf 137451504287914) (lf 137451504287914)) (node (lf 15638257863) (lf 1044916484390510612) (lf 15638257863) (lf 15638257863)) (node (lf 3195157) (lf 8707908114877520871436) (lf 3195157) (lf 3195157))) (node (node (lf 1318945) (lf 981902377450422358) (lf 1318945) (lf 1318945)) (node (lf 120410416439435) (lf 1135006070465789992) (lf 120410416439435) (lf 120410416439435)) (node (lf 131407344877774) (lf 1062970465587028060) (lf 131407344877774) (lf 131407344877774)) (node (lf 3309885) (lf 6272640672762163413028) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 1204357) (lf 3539277) (lf 801730899531415588) (lf 1204357)) (node (lf 29139809902597) (lf 1135030262339436640) (lf 29139809902597) (lf 29139809902597)) (node (lf 13893198023) (lf 117655261069352) (lf 13893198023) (lf 13893198023)) (node (lf 16577880243) (lf 6124985639985762959368) (lf 16577880243) (lf 16577880243))) (node (node (lf 1812045835) (lf 3449251) (lf 7748542329347709157414) (lf 1812045835)) (node (lf 32439284424723) (lf 100063074762768) (lf 32439284424723) (lf 32439284424723)) (node (lf 104575551798932480008470554) (lf 9298122882434240004148) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 141303956283577) (lf 1044909887320457224) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10182728842672787832836) (lf 123156241842200) (lf 891813887195267128) (lf 10182728842672787832836)) (node (lf 101717107957927) (lf 963869282075574296) (lf 101717107957927) (lf 101717107957927)) (node (lf 1892581) (lf 1117015860944175200) (lf 1892581) (lf 1892581)) (node (lf 115457138689183988937637950) (lf 6789203536828359393292) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 33537050976269) (lf 123158389325870) (lf 9003056064037875679324) (lf 33537050976269)) (node (lf 1728707) (lf 7379517370382741323804) (lf 1728707) (lf 1728707)) (node (lf 136904835915977) (lf 97860763222066) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522847) (lf 9002758786880050085908) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483101701) (lf 3211609) (lf 1062939679261163556) (lf 2483101701)) (node (lf 88859811084653856798556166) (lf 123151744958480) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1522279351986053138) (lf 963869282075574318) (lf 1522279351986053138) (lf 1522279351986053138)) (node (lf 16980549875) (lf 7305649318299359805448) (lf 16980549875) (lf 16980549875))) (node (node (lf 1140957195) (lf 3473791) (lf 8707755008982864412714) (lf 1140957195)) (node (lf 33538930286643) (lf 117655261069328) (lf 33538930286643) (lf 33538930286643)) (node (lf 9224371956933029609626) (lf 7896134305132256542774) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599019) (lf 1098953083654438920) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838675991) (lf 963859940924637212) (lf 8707908139066776682552) (lf 5838675991)) (node (lf 31339772715033) (lf 963880277192015896) (lf 31339772715033) (lf 31339772715033)) (node (lf 7315726437) (lf 990866691188293640) (lf 7315726437) (lf 7315726437)) (node (lf 17249050873) (lf 8707691942095406694412) (lf 17249050873) (lf 17249050873))) (node (node (lf 121506572181645) (lf 963877534855512118) (lf 121506572181645) (lf 121506572181645)) (node (lf 7896134315035445444742) (lf 8265123215508996046876) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040943787) (lf 129749620351036) (lf 16040943787) (lf 16040943787)) (node (lf 3244331) (lf 8117396136133673811988) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2617319431) (lf 3514795) (lf 1044925280483475492) (lf 2617319431)) (node (lf 57727112224777) (lf 109955994943504) (lf 57727112224777) (lf 57727112224777)) (node (lf 16376365204) (lf 1008919572671741998) (lf 16376365204) (lf 16376365204)) (node (lf 8121147447) (lf 8707610875103090622472) (lf 8121147447) (lf 8121147447))) (node (node (lf 5301985295) (lf 113262784528400) (lf 1062947375842558002) (lf 5301985295)) (node (lf 33538661720085) (lf 819740897712504856) (lf 33538661720085) (lf 33538661720085)) (node (lf 123709890977949) (lf 9298276008120105762874) (lf 123709890977949) (lf 123709890977949)) (node (lf 68727329235005) (lf 8559955859918876213260) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 48932092846101) (lf 107214463729704) (lf 1062970465587003452) (lf 48932092846101)) (node (lf 33539064422427) (lf 136347495825432) (lf 33539064422427) (lf 33539064422427)) (node (lf 1099008067021611172) (lf 1044912086343999500) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3457287) (lf 8560199054298754662412) (lf 3457287) (lf 3457287))) (node (node (lf 516111) (lf 1116994973108994106) (lf 516111) (lf 516111)) (node (lf 15638012103) (lf 123151745138728) (lf 15638012103) (lf 15638012103)) (node (lf 138554371817700) (lf 115455096979538) (lf 138554371817700) (lf 138554371817700)) (node (lf 3408183) (lf 8560199058696801173524) (lf 3408183) (lf 3408183)))) (node (node (node (lf 22541129293831) (lf 3375473) (lf 8560090982201348735014) (lf 22541129293831)) (node (lf 1941675) (lf 136347495284752) (lf 1941675) (lf 1941675)) (node (lf 66526963769431) (lf 1135043453861691438) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528440393785) (lf 8707664918298619166728) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 5570256915) (lf 13086556184) (lf 1062947375842787378) (lf 5570256915)) (node (lf 134702322458773) (lf 136347495235608) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827023) (lf 1135017065582559304) (lf 1827023) (lf 1827023)) (node (lf 1153060609606975708) (lf 6567788564747913576460) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10537361547) (lf 136347495235619) (lf 1044946171204403274) (lf 10537361547)) (node (lf 33539064504349) (lf 819740897712652316) (lf 33539064504349) (lf 33539064504349)) (node (lf 16577781959) (lf 90166329311268) (lf 16577781959) (lf 16577781959)) (node (lf 3375385) (lf 6567779561946705330196) (lf 3375385) (lf 3375385))) (node (node (lf 2214797329) (lf 117658683834454) (lf 2214797329) (lf 2214797329)) (node (lf 981897982089117834) (lf 1116992771199516712) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13577380161132323242088) (lf 1099008059235991647) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3178821) (lf 7453232293481722200100) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204359) (lf 3457359) (lf 9002812838871671652388) (lf 1204359)) (node (lf 10773348921001831055364) (lf 138549404860528) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13893165199) (lf 1117012562409111592) (lf 13893165199) (lf 13893165199)) (node (lf 9224480056519836713138) (lf 7305577260705321746440) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9597722763) (lf 3219847) (lf 1062940778773020710) (lf 9597722763)) (node (lf 102816619602099) (lf 981886979388424208) (lf 102816619602099) (lf 102816619602099)) (node (lf 138003542139091) (lf 9298140896832749518900) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445854497302812360888) (lf 8560181037701221892104) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10182836931263069331460) (lf 13087146008) (lf 8117477220718175928376) (lf 10182836931263069331460)) (node (lf 135802102669479) (lf 837769590141796376) (lf 135802102669479) (lf 135802102669479)) (node (lf 1876131) (lf 630578720997998600) (lf 1876131) (lf 1876131)) (node (lf 2056439) (lf 7748434228663000907788) (lf 2056439) (lf 2056439))) (node (node (lf 85835946946058649289785356) (lf 136350381572142) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12027664488512367419398) (lf 8264979100320919928860) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 128108541542600) (lf 1098976173398417458) (lf 128108541542600) (lf 128108541542600)) (node (lf 3260709) (lf 801722101559345172) (lf 3260709) (lf 3260709)))) (node (node (node (lf 106501) (lf 3359067) (lf 8560181053094384680996) (lf 106501)) (node (lf 126456052375714) (lf 85764591550480) (lf 126456052375714) (lf 126456052375714)) (node (lf 14430134419) (lf 1116991671687872558) (lf 14430134419) (lf 14430134419)) (node (lf 139104933028021) (lf 8117306057544056471560) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 9887580933094851559428) (lf 13086425104) (lf 8707908131370195288106) (lf 9887580933094851559428)) (node (lf 33538661834789) (lf 119854284357648) (lf 33538661834789) (lf 33538661834789)) (node (lf 68725987057755) (lf 1008906379606097974) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846315707) (lf 8707908112678497615880) (lf 16846315707) (lf 16846315707))) (node (node (lf 12282159251) (lf 1008895937198424092) (lf 1044943972181000252) (lf 12282159251)) (node (lf 66524279119913) (lf 1135017065582231576) (lf 66524279119913) (lf 66524279119913)) (node (lf 7852630117) (lf 666609717040283660) (lf 7852630117) (lf 7852630117)) (node (lf 2105593) (lf 945832893065166860) (lf 2105593) (lf 2105593))) (node (node (lf 990878240020267148) (lf 100066497790006) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1646665) (lf 1008892085954936860) (lf 1646665) (lf 1646665)) (node (lf 9224444023324234301610) (lf 945864779774967878) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408175) (lf 891794094777925652) (lf 3408175) (lf 3408175)))) (node (node (node (lf 9597689991) (lf 3228003) (lf 8707854084876131860516) (lf 9597689991)) (node (lf 10920940896786378424328) (lf 123151745089552) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 47834326425623) (lf 1008923970718318638) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130803) (lf 7453250292487068925960) (lf 16712130803) (lf 16712130803))) (node (node (lf 9346855575561) (lf 119859854393360) (lf 891810588660383794) (lf 9346855575561)) (node (lf 93091568025198314593337380) (lf 1008892084880637976) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16980386013) (lf 8043744296414825070664) (lf 16980386013) (lf 16980386013)) (node (lf 114852675792889672658288700) (lf 6272631652368769122316) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 84628054144109948558278664) (lf 109955994943523) (lf 1099008059235991612) (lf 84628054144109948558278664)) (node (lf 94905178124558541550665770) (lf 810733698323644444) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7047274567) (lf 747678908379611156) (lf 7047274567) (lf 7047274567)) (node (lf 3375377) (lf 9002956940865608237068) (lf 3375377) (lf 3375377))) (node (node (lf 1319063) (lf 109964249923656) (lf 1319063) (lf 1319063)) (node (lf 127556839325832) (lf 819754091852234792) (lf 127556839325832) (lf 127556839325832)) (node (lf 7584211023) (lf 1098993765584724050) (lf 7584211023) (lf 7584211023)) (node (lf 3522871) (lf 990873288056700948) (lf 3522871) (lf 3522871)))) (node (node (node (lf 40133852274697) (lf 3482023) (lf 828753596807315494) (lf 40133852274697)) (node (lf 1941645) (lf 900818886352863248) (lf 1941645) (lf 1941645)) (node (lf 66526426882073) (lf 819754095744565300) (lf 66526426882073) (lf 66526426882073)) (node (lf 66528305946681) (lf 7453313342881852227592) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10403094675) (lf 98966985670680) (lf 9003001997752602951730) (lf 10403094675)) (node (lf 9002839869819446395028) (lf 102258474074136) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 106390194929471084095537184) (lf 1117005965339525198) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1056891) (lf 747674509863337996) (lf 1056891) (lf 1056891))) (node (node (lf 14698111123) (lf 100066497314862) (lf 8707854105766852788298) (lf 14698111123)) (node (lf 1423171021246464028) (lf 85769423536156) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 1908841) (lf 990882084351082532) (lf 1908841) (lf 1908841)) (node (lf 3522841) (lf 738671708655091732) (lf 3522841) (lf 3522841))) (node (node (lf 15100813469) (lf 1135024764781297750) (lf 15100813469) (lf 15100813469)) (node (lf 893003) (lf 102262098051112) (lf 893003) (lf 893003)) (node (lf 1657395039200706664) (lf 6272523563778688778248) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3293509) (lf 8560036937906308562980) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 286725) (lf 3293511) (lf 8560054952304818077732) (lf 286725)) (node (lf 352291) (lf 1117012565295038554) (lf 352291) (lf 352291)) (node (lf 892941) (lf 1008916274136809512) (lf 892941) (lf 892941)) (node (lf 7718199347) (lf 7748263089678137262088) (lf 7718199347) (lf 7718199347))) (node (node (lf 79791760605869319544422404) (lf 3277173) (lf 891803990382575654) (lf 79791760605869319544422404)) (node (lf 11142328850567594852390) (lf 98963563118608) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12691900407449987498056) (lf 8043681235024925491252) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 113643491687329514818043960) (lf 8707691939896383438856) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12013756563) (lf 107214866432024) (lf 909828284765143096) (lf 12013756563)) (node (lf 30239992635415) (lf 123151745138712) (lf 30239992635415) (lf 30239992635415)) (node (lf 1153045214564941984) (lf 1117010363386036310) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1007735) (lf 6567806579146423091212) (lf 1007735) (lf 1007735))) (node (node (lf 1286173) (lf 113260637044782) (lf 1044956066809086040) (lf 1286173)) (node (lf 516143) (lf 7600869292068403839004) (lf 516143) (lf 516143)) (node (lf 66528037642281) (lf 91265841168422) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490077) (lf 6567788569145960087572) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597579) (lf 3277139) (lf 8560118002699601379364) (lf 1597579)) (node (lf 1026919682161262724) (lf 98959536357392) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1687752) (lf 136347495825448) (lf 1687752) (lf 1687752)) (node (lf 13724936103172250681444) (lf 8707529810309797806088) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13624270987) (lf 3473789) (lf 9003056034351061729318) (lf 13624270987)) (node (lf 102816619585683) (lf 109958679560208) (lf 102816619585683) (lf 102816619585683)) (node (lf 138003407855819) (lf 1135006070466281524) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056315) (lf 8560199052099731406856) (lf 2056315) (lf 2056315))) (node (node (lf 12147990677) (lf 89620666974236) (lf 990893079266000952) (lf 12147990677)) (node (lf 1107986675685277846) (lf 100063074762776) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1990891) (lf 801715506838388744) (lf 1990891) (lf 1990891)) (node (lf 2105473) (lf 9002812825677532119052) (lf 2105473) (lf 2105473))) (node (node (lf 85837127663781805736230924) (lf 963877534721294388) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 127007486189767) (lf 8265042150715703230492) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315742763) (lf 1044936275599810616) (lf 7315742763) (lf 7315742763)) (node (lf 3227943) (lf 8560090972305744085012) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000343173) (lf 3342685) (lf 8560199067492894195748) (lf 10000343173)) (node (lf 22542605918217) (lf 1008892084880637968) (lf 22542605918217) (lf 22542605918217)) (node (lf 14832787605) (lf 1135007169977434158) (lf 14832787605) (lf 14832787605)) (node (lf 16980549813) (lf 6567788562548890320904) (lf 16980549813) (lf 16980549813))) (node (node (lf 1140973579) (lf 10939121680) (lf 8560118010396182773810) (lf 1140973579)) (node (lf 64324987412501) (lf 1135030259721961488) (lf 64324987412501) (lf 64324987412501)) (node (lf 8389402717) (lf 900822187572265018) (lf 8389402717) (lf 8389402717)) (node (lf 2072701) (lf 6567707499954620760076) (lf 2072701) (lf 2072701))) (node (node (lf 963870385950048390) (lf 1116999920441557020) (lf 1044950569250865212) (lf 963870385950048390)) (node (lf 136901614297269) (lf 1008926169741606936) (lf 136901614297269) (lf 136901614297269)) (node (lf 827429) (lf 828739303625916428) (lf 827429) (lf 827429)) (node (lf 3260675) (lf 1098955282677465100) (lf 3260675) (lf 3260675))) (node (node (lf 778273) (lf 1135014320695902262) (lf 778273) (lf 778273)) (node (lf 48933166964745) (lf 98959536537640) (lf 48933166964745) (lf 48933166964745)) (node (lf 68727060930661) (lf 1098987168514957382) (lf 68727060930661) (lf 68727060930661)) (node (lf 3162419) (lf 1062930883168141332) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13355835527) (lf 3178857) (lf 6567806593440074252326) (lf 13355835527)) (node (lf 10994736881380117200906) (lf 100059182383120) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 135804116066455) (lf 1117012562409111598) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880247) (lf 801715504489578504) (lf 16577880247) (lf 16577880247))) (node (node (lf 1224996691971784716) (lf 136350381572112) (lf 8707773027779420438578) (lf 1224996691971784716)) (node (lf 134702591025331) (lf 98959536488472) (lf 134702591025331) (lf 134702591025331)) (node (lf 794719) (lf 8265123239698251857992) (lf 794719) (lf 794719)) (node (lf 139105067180253) (lf 7453223273088327909388) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1269787) (lf 119857706909736) (lf 1098987168514900038) (lf 1269787)) (node (lf 138001260109979) (lf 963856087935942684) (lf 138001260109979) (lf 138001260109979)) (node (lf 108203214782563847118569510) (lf 945837291984273428) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3522833) (lf 8560280119092047478796) (lf 3522833) (lf 3522833))) (node (node (lf 1237135) (lf 113262784806990) (lf 1237135) (lf 1237135)) (node (lf 6107521035) (lf 1008905279020367912) (lf 6107521035) (lf 6107521035)) (node (lf 7449731119) (lf 134148203995224) (lf 7449731119) (lf 7449731119)) (node (lf 3506491) (lf 8707908119275567382548) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 9518673074317735018500) (lf 3260747) (lf 7305712384087305895972) (lf 9518673074317735018500)) (node (lf 1400995) (lf 123158389456992) (lf 1400995) (lf 1400995)) (node (lf 12322848423038629232654) (lf 113257214492712) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16443662547) (lf 8707493781512778776584) (lf 16443662547) (lf 16443662547))) (node (node (lf 13422895238) (lf 3375481) (lf 1062940778772791334) (lf 13422895238)) (node (lf 32439284441139) (lf 963870381587218448) (lf 32439284441139) (lf 32439284441139)) (node (lf 12691900407449987383320) (lf 927840486801653812) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 136905775554745) (lf 945830694041911304) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1220629) (lf 117660831105048) (lf 1044936275599523896) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 819754091852234776) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 942183) (lf 9298167939321234718810) (lf 942183) (lf 942183)) (node (lf 974959) (lf 765688908372852748) (lf 974959) (lf 974959))) (node (node (lf 18143888187405) (lf 119857706909742) (lf 1099005860212703320) (lf 18143888187405)) (node (lf 17181376672) (lf 810733702350274588) (lf 17181376672) (lf 17181376672)) (node (lf 108807751488355205487820840) (lf 93464864194602) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3440927) (lf 8117315071340380995604) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1089541) (lf 3490135) (lf 90165859549220) (lf 1089541)) (node (lf 56628540153895) (lf 113254932348944) (lf 56628540153895) (lf 56628540153895)) (node (lf 50033618214931) (lf 837768490630152238) (lf 50033618214931) (lf 50033618214931)) (node (lf 13724936103172250566708) (lf 6567779555349635563528) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 7453250302387237781643) (lf 3383707) (lf 828755793951522858) (lf 7453250302387237781643)) (node (lf 8929061900174174208146) (lf 113257214492688) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9224371956933029675210) (lf 9150422830154240180278) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255332443) (lf 8707809033486695284744) (lf 8255332443) (lf 8255332443))) (node (node (lf 1677910035) (lf 900805692213190684) (lf 8560280143281303289912) (lf 1677910035)) (node (lf 31339772813353) (lf 1008908577555300376) (lf 31339772813353) (lf 31339772813353)) (node (lf 1990819) (lf 909801897895477256) (lf 1990819) (lf 1990819)) (node (lf 8658034801) (lf 828739303156154380) (lf 8658034801) (lf 8658034801))) (node (node (lf 88521223348365) (lf 98966986162228) (lf 88521223348365) (lf 88521223348365)) (node (lf 127008023109831) (lf 8265069172313467502620) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906726091) (lf 6376063036) (lf 15906726091) (lf 15906726091)) (node (lf 3424553) (lf 7305739396888977145876) (lf 3424553) (lf 3424553)))) (node (node (node (lf 11074183301) (lf 3440993) (lf 8560235096289913225252) (lf 11074183301)) (node (lf 57727112241161) (lf 98959536488464) (lf 57727112241161) (lf 57727112241161)) (node (lf 14765670548) (lf 109958679560238) (lf 14765670548) (lf 14765670548)) (node (lf 8121147507) (lf 747672310840082440) (lf 8121147507) (lf 8121147507))) (node (node (lf 5301723147) (lf 107214597963792) (lf 97862440943666) (lf 5301723147)) (node (lf 31339638464533) (lf 85764591550488) (lf 31339638464533) (lf 31339638464533)) (node (lf 12839492374438441861148) (lf 1008908578629353530) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 70926889558125) (lf 7453151215494289850380) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 48930482233365) (lf 13086605352) (lf 129749620555836) (lf 48930482233365)) (node (lf 1531963) (lf 123152819290136) (lf 1531963) (lf 1531963)) (node (lf 16443613413) (lf 945832893937762316) (lf 16443613413) (lf 16443613413)) (node (lf 3326211) (lf 7748542315054057996300) (lf 3326211) (lf 3326211))) (node (node (lf 188431) (lf 1008908582051905594) (lf 188431) (lf 188431)) (node (lf 7047028745) (lf 113254932529192) (lf 7047028745) (lf 7047028745)) (node (lf 13429788193594314408036) (lf 1044946171204460618) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3375413) (lf 8707754996888236507156) (lf 3375413) (lf 3375413)))) (node (node (node (lf 7305658333200028598407) (lf 3244397) (lf 801731997163995174) (lf 7305658333200028598407)) (node (lf 1053944578863022218) (lf 119852807602192) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1108007568553853078) (lf 1135030259721961518) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9150697582724241866934) (lf 801715506368626696) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1543675923) (lf 89620666875928) (lf 8707809056576439468082) (lf 1543675923)) (node (lf 101716973625493) (lf 117653515862040) (lf 101716973625493) (lf 101716973625493)) (node (lf 1843423) (lf 9150593976835685220424) (lf 1843423) (lf 1843423)) (node (lf 139104664527069) (lf 8560027917512914272268) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 3959644171) (lf 7516520483) (lf 8707809069770579001418) (lf 3959644171)) (node (lf 137451504287898) (lf 1116978477548240924) (lf 137451504287898) (lf 137451504287898)) (node (lf 15638257831) (lf 1062930883168428052) (lf 15638257831) (lf 15638257831)) (node (lf 3277077) (lf 9003056020057410568204) (lf 3277077) (lf 3277077))) (node (node (lf 2214830105) (lf 981902379597906006) (lf 2214830105) (lf 2214830105)) (node (lf 129206509461643) (lf 900819985864507432) (lf 129206509461643) (lf 129206509461643)) (node (lf 62129856946281) (lf 1098999263142862940) (lf 62129856946281) (lf 62129856946281)) (node (lf 3326269) (lf 6567788577942053109796) (lf 3326269) (lf 3326269))))) (node (node (node (node (lf 1335429) (lf 3359055) (lf 8117369123332002562084) (lf 1335429)) (node (lf 55528894308389) (lf 1135030264486920288) (lf 55528894308389) (lf 55528894308389)) (node (lf 16040714443) (lf 1117010363385823272) (lf 16040714443) (lf 16040714443)) (node (lf 16846315731) (lf 6567707497755597504520) (lf 16846315731) (lf 16846315731))) (node (node (lf 2885787659) (lf 3473785) (lf 8707773021182350671910) (lf 2885787659)) (node (lf 63225878470707) (lf 1116992771199516688) (lf 63225878470707) (lf 63225878470707)) (node (lf 104576584825608357357961242) (lf 8265123228703135580212) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905641238713) (lf 1062924286098374664) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10182836931263069331474) (lf 123158389325848) (lf 8560181064089500958776) (lf 10182836931263069331474)) (node (lf 101717107957911) (lf 1008905279020367896) (lf 101717107957911) (lf 101717107957911)) (node (lf 1925349) (lf 1135030259722092640) (lf 1925349) (lf 1925349)) (node (lf 2105595) (lf 801717703512834060) (lf 2105595) (lf 2105595))) (node (node (lf 51129237020685) (lf 10939662382) (lf 9003074078436385194076) (lf 51129237020685)) (node (lf 178127595175940) (lf 8264961085922410414108) (lf 178127595175940) (lf 178127595175940)) (node (lf 136904835899593) (lf 97862910705714) (lf 136904835899593) (lf 136904835899593)) (node (lf 3178789) (lf 8707628896098669903892) (lf 3178789) (lf 3178789)))) (node (node (node (lf 73733) (lf 3277145) (lf 1098968476816998436) (lf 73733)) (node (lf 88859811120682653817520134) (lf 7516389392) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1522279352254488594) (lf 981883680853491758) (lf 1522279352254488594) (lf 1522279352254488594)) (node (lf 16443662517) (lf 7453223270889304653832) (lf 16443662517) (lf 16443662517))) (node (node (lf 1140957189) (lf 3506559) (lf 8707773023381373927466) (lf 1140957189)) (node (lf 31339638579237) (lf 1117010363385823248) (lf 31339638579237) (lf 31339638579237)) (node (lf 9224371956382669815962) (lf 8265105215404137693238) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599003) (lf 8560280116893024223240) (lf 16980599003) (lf 16980599003))) (node (node (lf 3691175955) (lf 963877533110681628) (lf 9003074058645175894072) (lf 3691175955)) (node (lf 66524279136297) (lf 1008916274136809496) (lf 66524279136297) (lf 66524279136297)) (node (lf 7852597349) (lf 1044909887320743944) (lf 7852597349) (lf 7852597349)) (node (lf 17249050849) (lf 9002839847275296391180) (lf 17249050849) (lf 17249050849))) (node (node (lf 720662262378037388) (lf 981884785264377910) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8486430125394151096454) (lf 981870488190664732) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846250187) (lf 129749620613180) (lf 16846250187) (lf 16846250187)) (node (lf 3309867) (lf 8560117993903508357140) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4764803079) (lf 3539297) (lf 1062939679261392932) (lf 4764803079)) (node (lf 57728185999369) (lf 113254932480016) (lf 57728185999369) (lf 57728185999369)) (node (lf 1761367) (lf 113257214492718) (lf 1761367) (lf 1761367)) (node (lf 7986896951) (lf 9002758780282980319240) (lf 7986896951) (lf 7986896951))) (node (node (lf 13892706443) (lf 117658683621392) (lf 1098976173398392882) (lf 13892706443)) (node (lf 64325524299813) (lf 900805692213133336) (lf 64325524299813) (lf 64325524299813)) (node (lf 16980353243) (lf 7896134315027861192776) (lf 16980353243) (lf 16980353243)) (node (lf 68726792364093) (lf 8707529812508821061644) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 48930482233353) (lf 100066497314856) (lf 1098999263142838332) (lf 48930482233353)) (node (lf 67624059232299) (lf 138546787516440) (lf 67624059232299) (lf 67624059232299)) (node (lf 1892455) (lf 1062926485121916940) (lf 1892455) (lf 1892455)) (node (lf 3211529) (lf 8707773006888699510796) (lf 3211529) (lf 3211529))) (node (node (lf 778255) (lf 1116999922454822970) (lf 778255) (lf 778255)) (node (lf 13490512009) (lf 7516569640) (lf 13490512009) (lf 13490512009)) (node (lf 1957999) (lf 990907373118521426) (lf 1957999) (lf 1957999)) (node (lf 3424567) (lf 8707773011286746021908) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13745036271621) (lf 3408241) (lf 8707664934791293583398) (lf 13745036271621)) (node (lf 11476967565) (lf 138546786975760) (lf 11476967565) (lf 11476967565)) (node (lf 53332287348761) (lf 6863008549512073887796) (lf 53332287348761) (lf 53332287348761)) (node (lf 70926621122617) (lf 9002812823478508863496) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 5570453523) (lf 3087294488) (lf 1098976173398622258) (lf 5570453523)) (node (lf 828761849185206420) (lf 138546786926616) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1843297) (lf 9298276015816687157320) (lf 1843297) (lf 1843297)) (node (lf 1153060609606910172) (lf 6789149493632830849036) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 12550643867) (lf 136350381572136) (lf 1062960569982320714) (lf 12550643867)) (node (lf 68723570860085) (lf 900805692213280796) (lf 68723570860085) (lf 68723570860085)) (node (lf 16577781927) (lf 891802892548751396) (lf 16577781927) (lf 16577781927)) (node (lf 3424537) (lf 6789140490831622602772) (lf 3424537) (lf 3424537))) (node (node (lf 6509830169) (lf 117660831318102) (lf 6509830169) (lf 6509830169)) (node (lf 1053955576127045770) (lf 1135007169977434152) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1657386792662171752) (lf 5460866824533992112136) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3195205) (lf 7748380198661611896868) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335431) (lf 3490127) (lf 828752495416639524) (lf 1335431)) (node (lf 88255274414891845003001860) (lf 1135043458626453624) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 16040714383) (lf 1135026961187029032) (lf 16040714383) (lf 16040714383)) (node (lf 2007157) (lf 7748299118475156291592) (lf 2007157) (lf 2007157))) (node (node (lf 10403029131) (lf 3375485) (lf 1098969576328855590) (lf 10403029131)) (node (lf 100617462112403) (lf 1008908577555300368) (lf 100617462112403) (lf 100617462112403)) (node (lf 121510733439131) (lf 1008905280094470196) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153058410315284664) (lf 8707754990291166740488) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 99516339626131) (lf 136350381572120) (lf 8560199078488010473528) (lf 99516339626131)) (node (lf 135802102669463) (lf 900819985864507416) (lf 135802102669463) (lf 135802102669463)) (node (lf 1925351) (lf 666607518017028104) (lf 1925351) (lf 1925351)) (node (lf 2056431) (lf 801717705391882252) (lf 2056431) (lf 2056431))) (node (node (lf 85837127537679366701088780) (lf 136352529055790) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12027736546106405347334) (lf 837755300114546716) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1117020816129425608) (lf 1098976173398679602) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3309861) (lf 7305712375291212873748) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483200005) (lf 3391835) (lf 8707755005684329529380) (lf 2483200005)) (node (lf 126455045701766) (lf 85764994203664) (lf 126455045701766) (lf 126455045701766)) (node (lf 16309248211) (lf 1135006070465789998) (lf 16309248211) (lf 16309248211)) (node (lf 16712114405) (lf 8560027915313891016712) (lf 16712114405) (lf 16712114405))) (node (node (lf 10537246859) (lf 89620666875920) (lf 9003074050948594499626) (lf 10537246859)) (node (lf 33538661834773) (lf 1117012562409111568) (lf 33538661834773) (lf 33538661834773)) (node (lf 53332555816989) (lf 9150593966940080570422) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846250203) (lf 9003056017858387312648) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429642899) (lf 1008913529384468508) (lf 945866977925742652) (lf 14429642899)) (node (lf 66524279119897) (lf 1008923970718318616) (lf 66524279119897) (lf 66524279119897)) (node (lf 893029) (lf 738667311078342668) (lf 893029) (lf 893029)) (node (lf 2105569) (lf 76971720015884) (lf 2105569) (lf 2105569))) (node (node (lf 990879889489035404) (lf 107214598438966) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 5973286983) (lf 9150593952646429409308) (lf 5973286983) (lf 5973286983)) (node (lf 1941613) (lf 108858027212870) (lf 1941613) (lf 1941613)) (node (lf 3440943) (lf 909808493555843092) (lf 3440943) (lf 3440943)))) (node (node (node (lf 10134560903) (lf 3260771) (lf 9003001990056021557284) (lf 10134560903)) (node (lf 1400875) (lf 7516520464) (lf 1400875) (lf 1400875)) (node (lf 103367511432038939215151174) (lf 117655261069358) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130791) (lf 8560054936911655288840) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143082815497) (lf 123156241842192) (lf 8117459203021131530290) (lf 18143082815497)) (node (lf 93091568025198314593337364) (lf 85769423388696) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101304989) (lf 8265105225299742343240) (lf 15101304989) (lf 15101304989)) (node (lf 114852675792889672121417788) (lf 6567779557548658819084) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 84628054252200188107210772) (lf 109964249595944) (lf 8707773038774536716358) (lf 84628054252200188107210772)) (node (lf 94905178124558541550665754) (lf 819740897712603164) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7047274535) (lf 801722103908155412) (lf 7047274535) (lf 7047274535)) (node (lf 3408145) (lf 990868890010189836) (lf 3408145) (lf 3408145))) (node (node (lf 1319055) (lf 1135017070347386952) (lf 1319055) (lf 1319055)) (node (lf 1663051) (lf 837768490630152232) (lf 1663051) (lf 1663051)) (node (lf 7584210991) (lf 120952655151192) (lf 7584210991) (lf 7584210991)) (node (lf 3277113) (lf 1044916484390453268) (lf 3277113) (lf 3277113)))) (node (node (node (lf 40134926016521) (lf 3506545) (lf 8117396146029278461990) (lf 40134926016521)) (node (lf 129753781928076) (lf 927840484519739408) (lf 129753781928076) (lf 129753781928076)) (node (lf 66526963769417) (lf 9297978767246163886132) (lf 66526963769417) (lf 66526963769417)) (node (lf 66527500640313) (lf 7748461248061741924360) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12013707411) (lf 107214463729688) (lf 8707908135768241799218) (lf 12013707411)) (node (lf 1098977826827436180) (lf 109955994992664) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12987084341976450695200) (lf 8265123247394833252438) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056887) (lf 8117315066942334484492) (lf 1056887) (lf 1056887))) (node (node (lf 12550627467) (lf 107214597963822) (lf 8707908148962381332554) (lf 12550627467)) (node (lf 1423205656064114740) (lf 1116978477548290076) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 62129454243881) (lf 1044925280483532836) (lf 62129454243881) (lf 62129454243881)) (node (lf 3375389) (lf 8117306064141126238228) (lf 3375389) (lf 3375389))) (node (node (lf 1843361) (lf 1135024766928781398) (lf 1843361) (lf 1843361)) (node (lf 614413) (lf 1116994970222805032) (lf 614413) (lf 614413)) (node (lf 1990771) (lf 6567671468958578475016) (lf 1990771) (lf 1990771)) (node (lf 3342661) (lf 8707610890496253411364) (lf 3342661) (lf 3342661)))))))
set_option maxRecDepth 524288 in
private def p34715 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x99a92fc60f089d1ff642487fca4bb154c325477190921dc292dc7ff0ee71fc43b952598806101470752578a3e148436247538af21d4a3dac5490ade48ba3d3c73f03fe0e3a3b1c7390ded00c60fc873309ce177c1c380cb069e212c42888af10fa1e2c3dd88ad0ec621ec92a828b01ce03a42fc85fb04be157c02a80970062169c29a82670f6e1ed4424888d0e9621743d3800f0a2608dc09b865703b21c540b386a706e149562ef838701960a22929c8a1114621da928c4e70e6613fa37dc0bf0df60194016524584160bd4922524f8f8e1daa926d22f0e6a1c92925c6910d321c92924c15302311f1e44d87c6a48f082c1779245809e089a921c5310c621752920c10b08850c461c28310a47f1d243fb423f841a01b411f523d81460fd291dc17902ea0fd291cc8af0f7548de27384ff033e48d6426923391461e0290bc655242d48c68ec8816a45f1ad43598530a45b083411f522b81460fda3a9c20d0ea548a62db83f707e6009435d8530a44f152c34b859aa44b072c07352238d6e136c37b522182d6126290fc5df0bf548762ef822b0515486e05183f8a4331aec21f84b290a721544295217870a08ac2ef828b039e0c4a908c6b102e20d7a907c4ef09be141a906c4f10d861c92905c5950d35481631d86f4837f186c08582ac837b06f40ed81bea3eb0b1c078811a900314ec10f47a38aca01641d04757810a1e643a4c89d0ead000e2998003225215342a59023225a010c3d1910b0f3a1d2444380032252152c89685492256153481185330a36145c1fe920d0806446c89383f9241e126c30191228e9b0114061455187fe47d2001c0031d020f3c01b85330aa21d0e3cf874d0ffa0e5a2a8c0031d0215448118255006e14cc8d146a58fea0e5a2a8c0031d0200dc3a1911b0aa20ff489546a18d4a1c643504743a40a000c74083cf24221fd43a188010a36145c90583f6a42314cc1cb520580063a0429980a31e5e00c41e7839700063a040518f2f006214cc3fe874d0f3e4834895855120461ec612a91a28437472c3fa4003800644ac2a89023043648148968533221608743cf874d0ffa1ec48fac27d1e5d1ec6001912b043614cc1ff911b072e0ef41e08427082a44523d1c21d2215000e9069205225a000c90b90230f621e8a858c203007608823d8c51d0a360b6c1628fb32186011c07f802c8f474814896851b0a2e1e8c3cb874310461ec402280471e5e3ecc1ff84052236449c8fa83f88f631e8c3cf874d0ffa485c8118043000614cc1cb83bd01151e8e90b90230086080c2998220843b080c16b82208007087410d912b0006442a10dc5512431000e90890b1043a018c88a855d00c241f4029801d0006408c01e82791e5d000e2d38003040a481489685330a3a146412482d704361e5c3a187a30f621f1c11b8267000e0c0c1a782b12185484610e92112433010c8115211843a00f413b8f2e843b484410e9023242f154490ad12b04f2484e2038f2e8ff31fe4437c88d10dd0876030907d040a14cc124821ca423018c88a879f0e9a1ff429983c1072d483e16b86d30c5948162a7912b240a154c81180430a66147428a91a30492095483e8e8100c208fa906c3fd080e446c0518f2ea417103420a91150aba482602b839ea40b1e7c3a687fd240a481e1fe911aa40b154c81180430a9644a4299851b0a2a0e5c1de83c1079e4454740841500c60eda901c749110e18b2900c66d028a0c9a8ffc03d040e151c10e51fd8036004c04551fb8c321b0c15751f981e6046a8fbc66d028a11b28fac4910936448c8f9c60301e610da8f8c79d0edf21cc3b751ef83b220fc451878ca3db1a343498724a3d704d4329816311331a243bdc77b10aa22628f4c3850266195418986890fa622bc44740918d6e12ca047c0910022023a8f1c39323c5479e2b7831b00d209028f2d1d70255478e2dd80ad07ed4786360836ca3bf14c42f6860d0e49475e07e80fb03d5467e2c991d70f451bee0d481af017e07ac07d919e8df31be438b86faa33f0834061802d035206bc8cf51af84220bb48d751dd8f56201e4248806a3b71c542fd88ad23b322bc43a480d913620328e5c7431001001e00380050582472a8ebc89b10cd475613e9048a3a709f482b51d191361ec2413c749104d473e2ae839e90d3164c3a2c74510d147362c9850f0c4d472e1a8860505351f2e3a487ca90071d1440151c987aa16728e3c27b1e89471639585fa8f4b22743d251c391361e8a3e4c7c9238322343da51bf83ee139c03d84ff237b03ac8ddc851237321f43b151b7827e050c01651b5828204f401651b38d6e05e4259475380da09023a8c5df0e6613a406581f909fe212c42887530ea220f43b1887b0932039c20085f8a3630b9407f82aca35f03fc30882aca35b07740f081baa23b10141ff911ca35705d40bc83f8a2430ffc2039120a353077c0f181baa34b44cc16b90249e833d047a2840522a93d0620384031e813a6e1e083cf07963a6a8d1c203043946868d191a52341469e78b8ee3058a3d1a8d2d1a5206e0adc86b51a3a3460b3415a82c92039469615d82d1201946868d091a3a3460b0416b900aa34740ac15e90c8a343407c86082c52225467e03481eaa33b46748cf8031006a3b0a8cfd19d1c2600ec6fb519d806600e401f8df8a337466c7b184052311466e20384031ebd) (ReplayFast.packedGroup 6 0x1241135235a46a068a98dc76b02314c6642987c2a62f03342085315a37203a2989c1a3246a13fa988c6b709694c3e02492b8a61b4c14280530b83fa141a984c5dd0bf54c1e27f930590a621fa981c88101d14c0640b875ca5ff162490f52fd8bce0a2a97dc0e9110217ea97cc8270ff54bde3558496a5eb1b7c979c87310994bc697692efa37603a2966c04f25731534113529b90b6212a93dc74f109549b602e805f03d549263a5878ea48715242cd51bda37a4bb291bc1d910bd48a607385f911031d9c44052218036022290bc5432599482e2a492aea40b12e422a51f5874a11ba8f5c6ab10f947a606680e8a39b1cb445cc4cb09f922de3f48856916b042c30d82ae8df7012c37d48b38a861a92458c393253522be2a79242915b14dc8e6475189761d42120c20d0481228e0f9923691430cdc90b489d88fa47aa44dc0332491225619c91e8911b13bc95c4887806e49b2441c38724f51ed610687b490fb13a4910421d8a8a0872400c203100121561c99228909301048fa48438cbe482a3f9c73524090866101821885130e1c1444267840e099a132c20704c913fe27384fe86270e141894237840a08da11ac20504690a2e1c3828a850b0e1c142430f870a0c3a186c38506190d761c1835c850f0e1c143421f8406087a110c20304410a6e104829a892b13a424a449989d21262208c4ed08211da63f987688fd31fcc3f447dd8fe61f723e2c7f30f891df63f9877c8ecf1fcc3b341d990aa07623c3c8550f0d204e42a8812903f215440f47f190aa210a3b2c8550ec9003e3f8800e8fdf1fc43f747a18fe21e823a5c8490e9520e6424883880b721f402d487b90fa21ea40ec87d1039202e43e880a8f8321f43e040f9912a03e23e8c8950fa120b644a882c90e7228c450483f914620fa408c8a310211f8e45187e290b722bc42d474f915e1d3a41ec8af107920ae457882a902f22bc40b47e1915e1f823e9c8af0fa521964398886906f21cc41b47eb90e61faa3efc8730fbd1d6e446875a906b227441a479391361e4a3a0c89b0e81208e44d88228e2b22d438a486391721c52430c8b10e29217e45b871490bb22cc38a485b915a1c52304c8830c11159e43285668a27217c289485990ba144a3cac85b0a251e4e42c85128f23218c289478f90c2144a0ecc79303b11e2e3c881d88ed31e540ec47558f1e07623a7c78b03b103e63b480f880b71d5402d400f8e9e003a3a5c74b001d1d1e3a3800e8e831d04007478183e6139c27f884d11461e040b481a111421ab436e884b115e1f84163835f87060d7a1b0c38306c1125e274849688bf13ac22f446189d61182231c4eb08c5103e276840e882713b420944fd89ce13f227cc4e709f113ee27384faa58313c4960409189e20242943c20d250d4a5e1079296a5db07e492852618b52498291dc393247548f61c9923ca483186c920521b8726486a975c5412161483e0fe920ea3f708448fd521187064842915c393245548662789218a367136c8d942278416089a210c4f5084112be27884ae87eb0e4c1fa43f387260fca8d8c211236108f6106823c8487083412142a984220aa2156c2110559110e1ca84428477083411d43b987220ee2238c4f308e111be279846e88db13cc23642b184220ac2155c21105550abe10882ae84df083c13743bb87220eea1dbc391076d0ece1c883b2876b0e441da43f787260fda1fcc39307f111a6279846888d713cc235450789de141a25bc4f1096d12ce27884b2896313c425844b589e212d28d5c393235549162a99244a3ef13cc8fb41bf842206fa8f3c20d23cd4ba6023928b02554b9e2a5864aa5cb03c414c924f02354b8e0af92e1909e1dde44a877684831d4c120856f07b908fe2bc823e8f1b1e340ec52df80820e5a96ec04101e64b6e952811aa5b303cc95352d78a96166c96ac5210c951ebe44a87ae905f215441747d7912a1f5a969c177036d4b460ca8e0ea59f08ec11e80110a2a089a966c62b25970e5c964c7fd11114b1e07892a6a58b1dc444452c38aee15bc34e52c18302024295fc06100da0f7295ec2110d721acc15852bb8a46008491652b989ba141a95bc6b709b61bd295ac16903414ace2a4859ea56307cc42b81a10f131fcc3c44f8d8d720db2280c4e70a013bf67c69089032a3bf2710ce911c12065471052ad909e224e44a88929bef4ab49588199033637da958ce23032a382a957c56f0b354ab670d8e03032e3a4a955c0612553011c0444f5987fa101c7ac52a780820464952d25b072d4a8e1ca8452a54305d405f81b6a53f13cc33483ab08dd4a7659d807b15514a6e1ee841507754a6605c8a38a52f0e4c2dd8530a52b2d44611807b15894a4e024929180c202223dcc7f10f714a3e19a8b98a51b00640108088a5170074044528982fe0dc2943c06104814a162bb85730e490a661048298a5071ae41b752818e720e3a435c86b0eb321243ac527f841a15bc11e527d81960e142ef8733243a47662fd87bba3b21eea93dc0cb051549e635c8370a4ef05dc0dd52758e52189436e5273840e025c133527187ba106c1dd5163879e0f0c8b14cdf890a337a937c47d08ee11ec6774f539ea649bc1fe8f68a4df0fec7a9526d879e49ae29c83969ea73d5c2018f52a4d3013c09552678e3a1c5c35152658e561b72931c60d0c220db2930c2070136)) (q (ReplayFast.packedGroup 6 0x472c3ac8745239e021c042859103ea03342f79300a90b16ec056826ea7574eac2c954838b4e1e4aa40c51f07ed4d8e9b187daa8eb51d4962889aa8ff03cc3018434a8eb14dc1639474a6d3209c40248018a764da4400547d88fa120c559547b956e28e423b8ac4a8f313b406a81d88e93021c3a48799234551de2068426a8eb181431554738b5e486aa38c08b28df006c061546d82b2021aa35c41523c551a629d804307961d0c11054678aba0e6aa32c49b243518ae33c862aa8c7042c30d82b0a8c316bc2ea53bf8caa49bc39793bea8bf1844155545d86a2516e2d392728eb71d6c3cd5459879a0e5aa2bc3bd072d51561e4855d28a7015c1d0545180865052a27c56d0771513630380f70869512e0aa8118a893181431554478a8a1814a22c62b11161e841105443809251062a98226a87f018411d543d8bbe17e2a0dc47d283550ee1c186ad10b550e65c28c8d06f23202a1bc44108e14dae30c936a8dbf1ab436f4219807e0862a1ac5850bed4ec69d883dca6db03549b6535590a61fc427f81c109314bce25e86ab0e5a07cc9aa837b25e550ce0fb943182be1ddc4278500a85f060c36184b2a85b1cd431d869ea78b1cb49e2542b8e761a7aa14c1f700fa326aa13c4df284b1cec985542382d21ab41af54218cd60caaa0fc72d097a13faa0ec1f90a0104ee32d813b0625506e09a865308c150663eb87e4a82f0a3430f82fea82b151c1cb5413909e2144449887b0d121c3c2f954118fba215aa07c48308ee3422a06d1b5005a0a7c193540b8bba17e29ffc65506721a0a91ac1f302d612fc91a84fca7f70ce49fd526f867204cc681c6550625337e66f91350cfa466266fc6790cfe44da59bccdf16a22cdc23c8b3e99bf49bc66f8d02966b4ffc59a54098332066c76954078b0a30aa984c58726114ffe24093fea80b0514238534783ee4d1aa01c4bd15c5500635592f499c707dc0b14b35a802338c2418b34a80311d423b8b3aa7ff11fc2398b42a7fb194c34253fb82664fb28bec173036d04267a983ff080e45f2082c109020a07aa9fcc47515b14fde8bb83ff1ec52eee26384c909762eea9fac43908d14fce09381b6a7e34b840ad53ef87b616829f6c73103ee120c9a353eb82ee07aa9e4c17706e14dd603e9374a5934b2431353bb82764eea999c2b327924682941c6b1266548960bb92828b4707c439580b9271116862d085150b451e1e0f887650f0e48929f4c0b903e24d549f3d1bb01cd4f9609d865b03b21f6c18853e3a6fa039a9f0c1f909ce03a43ae91b90e9e21440a68500a7bf10e4236527b89ce11dc09a927b0a014f763aa877702b54f6e2a7864aa7b3015411b53d780fa058a1b0c1c906c14f5608981ef03414f4e0f99354a7a31aac36f53afa75e06829e7c4c7099a2efa9e6c04701154f2e1479210a78704ec9e153c981fe0aa29e3c14508dd4f1627e92f3a5e61b729e1c4eb0706196c14793c186224efe3ee8862a5eb1cb497a53bd82ee06e29ddc65b06214ee604593b7803a04aa9dad3ad02c54ece3b48820a76301c40744ccd8d5a1aac66641a38f12068a9d7c7870fcd4eb63bb87548f03132c3c053ab8e8a1e529d4c7710f6d4e9e21c91f6a74b0cc49a453a38e8a1fda9d0c6c104d60dc29cfc04724da00b29cec047273749b40445399a5e613f2144c37101aa097c14453979d2e423c1239034a72b20b44275301a60210429c9c87b0bed4e4641f884ca71f07d49c6c07b01d14e2e06680e6a713172c9ad5387809e089a9c2c82b109614029c1c54d0b3d4d3e0b4934ea703177c90e87bb0bf14dfe0b9817500594d3e1bc934ea6eb04cc0b14b9182f206ea544cb91151207f439f93750a0d4df68dc878aa6f708a41945379907e20629baca8909be2e4295bc73f0a0d32a62c4807f25f532969a280e8994305cc09081b8993714049708164987b02c49ad475182e21ac43a84beb8e321c7437b4a89987a4dd46548ca1194a1ccc54481f9172207ec39c8beb26a64bb425c8429097613d464d817923664adc22481b8a6ef09bc13f5375994232943998a89098e172c976885110f617e42ef8c3ca6e74d4c97653718cca1c929b7c3e126db179c208536b8c2a1c92144c5e705114da62c993678e8a1e629b2d1ab08414d8e4298500a6c3018c045535f8b7209ba9acc6c106e1134e35b84d30ded2e465c88ca926b24d760ff888d8e6e22325c8cca515122e4405c81f10e56172c61e935b8196177c9145301a602039a9acca891722328465281f10172132497688512372039c0658c3ca66b0de499a53578196039a9aac4cb0e5a13fa9a9c85110f646e442592390196177c90f8883049e03a29a8c25f24a94d3e35683609017202c428534d80fa03a29a5d30d0bf14d260fc807d09024d1e28092e102c54d163bb8760a68701f424080eb268346ec280533fa4721d7299ec6b107c2126299dd1b50651104e06a8412a6731b0c25b5337887212da99ac169099607cc42692330172068a98bc5dd262d4c9602580c29157172c39584cd02d61aac1f086df264a12623c6d2330f191e263c488aaa66705c424c533180c248b297ad2f509fd489691281a2a65f15bc916532d826a058a995c17909694ca62ee8410a64f1aac24c53258fe222a2991c77310754c860c186c3096917f6390846e8bef17f438085f6a63f1b7c38485f8a63b) (q (ReplayFast.packedGroup 6 0x458e0fb9162ab9b1ccc28055cb8266057aae4c73309f14d8eaa38f80a2c749bc24193629d37458c74d55b38b0a1214ad955c7a3ae051aae2c65506721a22ae1c3a50bd957069d6815eab7f1dec0b15121a2423cd41fe8f2aab7b1b5c3699132ab771b2442d43a38aca0e8a3abc0350f620f2402b8756ab73120c39895b782c61dec34255b5828a0ca2ad9c72f112956c6240941cab5f07e423f85012376038aa61d17f07fe3db28b2d18d080e3d820d1c16b03464f4274fd1651d660efc74f516587860f348b241a78426530c71482c31ced06960d281c1034d56b601f91a282cb11148fb416182ca070c0b055ab83920682ad4c72d0f01569e68a8b5508ee341a824c8b506553bc677883ff209156965f08aed02262d8aabfc7312afd568e21e802caaf755ec82483fb20b9562e034958a9133195444c9374ab43530c72154038c4a500c280559f8c4a4ff274dce9b1d613a8675083c11d7d5676240848319e5566e0fb959aa74b04cc9d2559b8906195409987310a02213caccc7770fae224caaa815f058e1a1291ac4832469565e2228468ab2b1ca43128684ab271954ac8c133246d563e030805f0655563639881f709061402ac5c31b048556261fe8e369017202c280558781fe0ab2ac2c67b23214a6e358929aab07137c2145581820a110aabfc47f29ef53dc280557d8caa1a22abdc3fd08064112abcc3d900c65302abbc3db011d55d69568500a9ff53fc34455738be61a24ab8c89310f155be43d85f29e770ff479d556d880e0ff4773556b87fe3d12a50d4a10235460e8c183ff1ee155a620b922aaacf04d49a3556580c60edaab1c60501e20a6aab0c107055954b6078952caabf007415846fb841a1beaa47c47d291d4f9627593e4993707dc64d527b83ee49ea9a1c1f5268555663329558810b14fc0425401897a5002a14c481285152362ef948ca6eb07d49ba478186ee1e02aa7c5692a9d550e0f99542aa7b07e4a9e538588ea4e12a95c03b2345087e01f821ea97f14e4a95547d8abe51f2a3cc039297d50de1c39478a6df03549b7533d82e24cf2967c20b259d48761c3921ca7b3093c9ec54238cca50da8d9c379284513c627891b2aabb150ca2c555b89360fe2aacc52f0a5a46dc01683ad08dd4f1e33693c6aaaf15a42b58724aaa71364aa955558caa0c42aa9c4392aa305e4259554f8b561524298554d8ae20edaaa5c06703d5103e066840eaa9355247d282bd1ef9552616a82bf20290d1e1a3823caa8f551c88082db1f4d551e16282c31fd155169b582aeaa8712fc27e490f921a243c298552f88ea54baaa0cc6d01962b1216fc28f05bd54fe2f48530aa7b032c9f392eca56f07fc95b553b8156128c1fc55398e6a1a6aa9bc4bb25d954d60fd838eaa67190435055318bba535aa97c73127f954b63028298a70b1cc40fb9385283554ae1e092deaa531164a26552785ce0ab2a92c60f0885548e308864a843f0b3c10f55218aa60bc4113551f8aa60bc40268226a46b1cc491a551d80020e5a3d8c0350f6147c68f89512aa37011405080c2a89703cca25551985e2510aa8bc06129f954562218452aa2700fc08c55118aa60bac98e550f8c5a010c9654c91962a324458b4b1588ea120c58a51bd83f246f2a41c2070a6a520a689c4bb1a2554361598226aa17008c09544f589de13d4214550981fe04aa9d1d3a3072d16362c687f6846b157c02a824f04691ec629d87b0a7674ecc2085507a68203a2a82c0ff055d42c629d90b08b1b1d142c655038c2203fc17682aeaa034be421b54ff91262172a7ec045011153ee02c8565073d53e630194e723f11d1e4138746a9ef4ab434454f5826a07dc23b872d25c613f2a79c3411139480e90187faa9e3149c22154ef88961bcaa76c611055d2d3625d8b4ca9d7191c37a54e98232539e962862c95b72b6ca738b4709962d32a73c4bf098a2d4aa72c3290555538e0f994e1a9aa13faa6fd25b0229537624494db906a1fdaa6cc0f30c064922a6bc73325da535698285faa9a704042214c9188fa3242a68c0ff24d152be30280f1072e1fd43ff87fb0f8e1dcca575241872a4902a67c2db043d53362d783f289c31cdc270930aa9971b0c0c18370a99314241cb54c78906131c34292ad09f9500e956868495b72b6ca018adca98b03c430282c70232493e927829aa8fb0f2c29c867f049a164aa3dd47d28f518ae29b862aa987530c16282c71c25530e70b82db1c5d53062b683b6a97f0b640ca91f8a97b16bc1fb40f58b760fe204ac0f5012a1d02904c55d07924822a5dc315048552e635c86f2a7b3157c9ec54b78aba0f242c954b5862a0ab2a02c66d280952ce00d83f6a96309a40bf836aa95f219414d884906f218b2a56c5472957010c110422f8c8231ea116c205045a08bc924443781ee181c21b54a9a8f2217aa53c153010d5296005829a90e3219443854a3882a028c24d83f4a9431d043b55471808a51c221ac4eb086948a62e59228a93f005401180c281170114045549d90ce1642a4dc55d0b215266293826ea92f48fc1cb4807900e1e3a352d1cb0d4952563eb8754a927147c2ea549181fe0ac2a47c13527fa1dec0af548da87a1eec441548b8a4e192aa44c0430e86087aa43c51f0aae48ac206839ea39f10348e7530180861d0c8d14085806e101c1fe855d0792015c3cb879f0f32) (ReplayFast.packedGroup 6 0x1cbc44a56db8b660fcab6cd08f206a09248ac5627ac4e47daa62c351298917b66118c1308fa2bc22b4c5690bd95b5e1d293c6adab45348448249205d56ce11595b2ada70184b5056b783c212cab56d6b71dc54b2e7828ef304923dba836c54300824b2c3175007a00e41b2728ce512d5a095412390a0ada309ec18045738ae608f2b67d07b1cf2091c80f56cd826604d465b53078e664c1c2fc4c17982e2bd423a8aee982f120c60b56cb82520142b64c5692d8f15342ce4dfb9c1a09346fd4e55ad8e3af41268e54ad8f095c12590a4ad8b1534b0656c3ad8a40a4b618e40ad8b5b14b6182451ca95b16743824721055b0e128824b1ffd5b067588e4f049238eab52d6a5214a41841238ebcad4b5a9472082491ca95a9612a96a4ad7f39e4b5ed07b049e443ab5dc571083617b2b21d6452c8545a61e783c322d15ae62c5858916a95ade1ff902ca5834b04a5e4e519ca238f41248eb6ad6b3bbc1238f00a10b09441239084ad67092c80056b19bf6092470656af9dde093c76d56ada0b6093c7fd56aba95a1d0e2a380430e855aa62a19062ad4f411c1278ff4ad4b3ffc12790609c573fc4b4f8e3f1c560934718569fad3e094c1228e52ad3f5a7c7424ff19fe2095c12582511ff93fc68408ff1049e409a840c255048e4202b51c53f0a724182b50c57324595a7e1248e48ad3b00dc90b569b80124a9ab4cce5f04923912b4bc6030c595a56b4a8e951c6609247255695ad2a40cc1278ff2ad2b091c12a908cad2715a4b48c5490b395a3e7409023048e41f2a70c73329c141b66058c0709062bb2803d00708fe120457a500795e212146114feda00e093c12a8feca00f401c123906cad1b010490b46458c8a1552b45c73329a95a262c285faad0f26ec4f2893f13a2280432a84c32c1d58d63299634ab935724982d3050bed5a16189966f050d4d2e399934aad07054c7d6445f8ca6117ab40c39107b94d3e0858452916f4f4c45b934eab8715c4ae1556186e255841b654038e62500ab3fc4c709fd55d639884752aea54bab3ec5b3082e0fca405c7230b6a09bc40580a503d51fa61c1865506660a3c43187dd0fd24c4eaaa81c906bd1bc626b86f09ea707e498941099ea61014084531381721324989567b890a3a6a9bac48526e905862428160ab7f016411b416180fa05829fec1352b7e4ff2b3cc127037922e63948483117159de19f84832b5559d626892b6ace70774283567189ba1bd2883d11107fa441a436c77310d959be3e087d88f130dec3c4566d86f63342b2ac1132ca959ae2d585d4acd33eb486082c3203d599e2e98530accb21cc36c54f78e62194c23a94f6ac570a74b15836e874701641d143b1876201baad7c73100fa4d240e795aea2cf0f0c8b35663916a47da547c653151d598623b8c60acbf120c23e8c5cacbb0404226565b802e00940615659875201baa37c01128dd2e6e1bb8b9aacaf0774194411f823e06dab2ac28f275d594e88a83c122514e662659398aca309a40575641a9da569e45a8452901702a4b2043d390160f4a689cd132b4d56e60fb95b8ab4f4f3c68c4d13a79e344a94dc38325353406099830c965b569c5969651169d2cb6241847d1a011e0623a8b15168a2cb43c08ad8aca311d45a0564f8ae20eeab26c5cb25e9592e30882acac9310f423656478e464792b22c3cb079a3a52b21d14d079e3a42b20c5b504dd58fe9e38b34ac7b0afc864563ba2263eb416390c0966f1c7c38d86350de52cd659a8b36abeb5804afa56298c2258a2938d2710ae20f72b1cc5492c1558de931925cac6b195465b56338c224972b18c09f013a07aab17c0110026036ab16c57d07b958ae0f08326ac5357fc22955a3872a568ab13c1452bfe0caab12c3cf1c11462e33d918aaa871ca424184c709f94a6e273929b2a851e2635584c502d61e22ab8c6552ae156660ee8326aae3566442e4687aae21a1ab03c4d92c0d566609986552b3104ee115813aac4715a42ce56218a42149c2f6560f89da4cf4358960e8f1306843c49274ac3f0c9c1928141245956ae3968113099656aab0ec84f09f9586e21d846cac330e942345617809604aab0ac29d06dd584e1068211064958469568686ab5707bc27e884f109a1ddc91995ab02bd583e41f8860ac1b15a42cd53afa3660de40b493aeac1715a42cc56098d5a1b62a9fc5eb2a7d55ae152836ea5c34b840ae5143aad6450ab03c43f2aa15816ae793feac07484c8955601872a0e4423455ff84220e5430d8530abfb0b6482c55fb8d6205c424b55f9878640f2afbc1531ee557d68db846e8dff3dec1fe8f828d173f842038ed28d0f1a2c37f8686abe710ec23455f18e5a131c27c55efa67a4de49b752e383ee04cc97155ed8d5605ac36e878903414e669cc86deabd71cb49a355e98e52131c24181f7278a1c1ca63532b89b64caaaf3c7310a015756011801d01b54b8e97184faa863044c19f84830e625754a1855e5828a0caa44ac22b1129578e38d87210d35578603d93faa5634ac427f55dd86921a72ad0c1f703ea2972aa3c731184d4d8eaa393632bba418a60bc477182d069e0d395a0abbf044c0af55dd858e0b6c80c55db83b612caaced59d19da121468a55d989ba1152aebc133067256fcabe55738e5e55caaeac1c91145574e0999554a2c71cc48b155d18ca6118aae7c8731121)))) (q (q (ReplayFast.packedGroup 6 0x5dc635c8762aedf177c115976f050d4c1698292ec80b70ddc02d57598e7a5d6226dc17909b6488c13e81ba86c30d84189576facde0c3ab54c22b0196177c441933f01d156d61a295b48e471c7c391871b2aae489aae3c3492b2b198c351557989021402a6ac5df296f1ccca6a941ca6cf147c29382af2c3d4c4e39096d3065148462d783f890db571c0f548678a7e14e42a19198906b14e4b54475b8cf2485a05ec03b04421d6c05e47e98a9217543e7c51f0a2e166a3cac5230a36166a3c8c5250a3a166a3b6c5290a361752304d3c7047e56d22c8c663064d0a7e14f83228ab34dfc0db4305882a55e214cd6670de508de2af8305049a164c43391c30f8e08dc004829886bb081c04b874085bb14ec12a87b126ce52da0b7caf316da044c5f4405b86660a3c32a86ad0e52189498987cf111e227c16f82dd2b2a1a0c36e86db007e080c29a886d0fca46cc908835f06ba072c0e481cd02da05bc2d395550fd21f643ee85ef0ab216442c5825504921e4408a876b0eda20d426384890f261d04304845900b51e4623e8791100a200c413976f0f291ee60fd81b88f231ee441487912edf10cc30447b98f72003c132805b0bce0e6a2c8c03f23461e7c3cc87710e8a0454242859090db18943568729051e0ccc989889f0db61b7425c8655111e1a0c29a87cf05be565416e803f0fae0c3cae995550492157c0e981370fd217bc43692b715e121b6265847f022a21b42c853138fa61f8498953c5899607cc9e2576d8db61c242fa576b82f207f426a81b8aed3032c9f157678cc211a20c0c63f0c6614c20bec18102f95cde0229736aecb029c1fb576385d60dbabb0c6bb2e8e12d2bafd1cb07355d7613994caaeb7153c2ea5759869254d2babc6bb0a620fac25a5755868a1e9aba9c1830d860dbaba8c66123e95d1e1c9854f2e8d05f60be802c87e310e4af993f508d61c7433481e1236e14c41f884b691330ce444c56fbadf614c2ba7c1e3096d5d3635b84b6a673060c99c4dc9888e372235dc6bb0d7e14c2b9dc5432e755d2e2b586650a61019e03383baae931e8441d57478b5e14c2ba2c27b04fa34fa10ec03b043916a627684e9013616a41f44cfb89da13a427584e719fe0e9467d57439bb6111c6b7574189b20fe2a6dd4db072d22cea3391cb1165536ea6d8486ae7f111c6a7573d888e375297cd2f9072d5cee1cb92f92e73180c27484eb08615cde051802cae6b13ac273815309125cb44118832ae6720dc402546789da13aca33573184f637d2b97c83709115cb627484eb01e610cab95c27d1ab15ca602b839cae4f0accb55572584f2356204cd1d10132099c0b68740a72b1e843d84463ab9a4e54231571f8da614f42e755f98c6218e4a9f54f38cc61c9244cc485113106960fa807b29e503d605680f480db01b4b8f40e383ea044c05c81a50f061e143bb91b902b6073c0714e359c6a0f3cafc5723949e01f45735721962201ec53e571f8af20eda71ace3f078238d2b8ec08100fe289ab8dc66908dd51169b582aa9cdf1514a224e699cde0efc734571996c601ec56b57178c2e184c39257158cca1c9430b8470ae2715bc12155cfab9e49d2b88c60d0c161c92b87d21b0d8216ec1b852fd81aa4bf2b86c65f0cba14c2b33c5d12ccd5c2e39e834b2a695c26329847d0d115c1e330869aae0b21b408d55d1826a11f4ae853d783ea4f5ab81c5952e055076399941c87db0fb421057038b2e48bab80c5870e5e032c90f87bb24395bfe1eb9360adfb1cbca0e884f10a2224c43d86810e1e17eab7dc02507f15be63189538adef198423756f58a86212430294e69953177c0658ca8ade715d439256f1aaae16628b3d1671d695a2639d8506acc716145f446878b0a1a1c55f552588aa549422755718bbe2afe3979688956318441584a9d8b6e0fca522c6b715622afc55e8a450c762a4638b871d0d3d291635b8a5b15622afc53786b9153a1a9c196834b06922a0c5198a91051e04cc115830d0faa1f643f187c1243a072c1af8375148a538e31d920189c61be2558c6b714de2af42ef8ab115064d7455d86b70c8e1be425c84e3148a538c2c38a5a95631adcb788abd14661cbc53785df0d722a741c186a72dee5bcc9008ab10ca611f442d884b2dea07dcae652018d6e1cbc51996f714de177c35c8a9d07061a9c3d38abb03ee120c900957115214806159966324015bce35b8abd2dee0acc53785df0d722a741c186a70e3a5bcc52d85872df2194c5589049828a4f1c8fb823f20915be639791daadef139cb7ad35d15755bce159867106995bc635b8a330d6e0d0452d411d8c8e1be208bc11d000a045a1ecc56d07b21672b77c5490a3e16b4925859aa9c71ccca7156ed87c2177439585cb09821aac2f9887f0fe2207c24c96eb83961042b51c5890bed51660199458a51309a494456818a8e5a8ab0dc6652c3558ce1759632a9a30ba4a6855d38672574aaf9c6652be5104e2f38412aabb00dcaae56078d76581a995c6b7265556d633695b4aad316ccab45423827e508a9d9c4ed2765531e39494c6a7030e1c9c05271ad0249c2b74c64706015a2eb4595ccadcf44a4811824920f9553620d954cadcb5b94129824d1ff15b9682a824521355b8e39884fcadc33d7c1ff9172a5c307dc97056df849a094c7fd507fa0fe44bc1249024adbb120c23a890e912b) (ReplayFast.packedGroup 6 0xa2614496010c9a0e441ca94050e3211ac0ee8999025a233c18887db03ce0e4c390842103c21c7425b8917140227944bf893f03de05aca1b899492ff14b40158393036e4fcc22582ad135a1f561f090e9219a0b5c8084289ac0219341c883950e3211ac0ee8999025a233c18887d7070a079c1c987210842078438e84b709ba0a2426f89391266252427486ab0e5221742ee89428513580438c8391072a11ac0ee864d133204b446783110fb21f043ea87e30fb6207c3f887d7070a079c39081e10e3a12e41c8839308420e5425b897f137e1ca48d989c713c60a244e649c789d24dbc355885d0bbe279a4dfc9eb26de282a4bfc9a313122644496c3e123d5233e1c883952c021c64bed94051206270c24189bb241e13744df88cf125a271c2d1897ea1e3198c34f5013929227fc0898f9ea01f0e441ca90f108b2438a7d1c391072a404c22c900e9f3f0e441ca8fa308b23e7a8e9c2512911427e1df96aaa0e707943924f518cc60c92756c0f70f930d4414d87c924c13a9613890ba92e705dc1b54961a2760f048a6495f85ae0b547f1478b8f164fda4a7c94f2dc125669a980308f170ff43c54493a51a124a4aad04307fe3baa4a7c3fb080a3d423c5c4071ea1124e249851b0a460e443c5859d1d351e2e249878b12be234c03d890891eb146c00c8226918b0b44a4447959d4a0ff475944ef8a8e468a249c39107ba0084013849309de108c06d81ff0e7e1e54bed8e091d5a41cc4b088c5129e13b40668973070e0e3c4b2802b00420d2c1a4895511ea051c4ac81f5026a07ac0b393e505865702839c39107ba124c3ca8ead257638241de852d0056148cb47834b0692489c156878b12e6091c84f9073058a5aaa756c51b00325fac1134e098e7e07fc4ccc32d071d25ce1c9904307fe0ff48e98eea8f170e4c75283fd07fe3acc13e8e0889270e441ee849311ca26643ca92bb12e61cf448e807b1c9e08ac4df83490cc61c16b2b838e892760341c9839511c2603cc0887030e0a1cac50b899512da032c48b938f00f65fec8dc8ead1d4a1e2c0b384932e9a2802c08d80d11c20e441ee857d132a177c065896d0bf621fc3b2938f122d603e0fa8916b01b1cccc06941d0a0207dc45e580d8e660e441ee857d10a246e443d85fb0bee175c2ef8391072610a421088c9018a07e4c05c40701cd56fe2b295beb0131c743795807897657bac02c0b901cd5d361c983952e99600e06597ed83f2039a408c3e11032204420553e783f24f9c27f57e1afc25fb44a44fabaf123eaac00c72f25f55ffe8dc885109fd4bee06685dd0b0e4bea4f0c48308ee27a4bed89e08f1b04cc1c2878d27a95ff6276890aad6b04d423b9346ad5f5abc12a96b4aff70e441ca8133026a26eca0289f2aff316fc2fc57f783b60e3abfad7f514261ccc50d57f58e5e1cc450757f3ad4a394436b9694afbf14b428d8395089e5f7c226534b83f24d2abf8c1fb25015fb6bf68a16afdf00ac00c8395089e1134320812aafdb12fc50557eb86961e9abf4c47711e15f9e39797e58b0e0692bf1d33527a557b650089d106f257b2bf0d7e1098a132c50057e1927e12f449c5379a6524de443e57df824e192abeec0cd07fe101c994923128155f6e3309600afb30de436f57d7817246f2beac1e103ba06e2be9c2d7202907a61a48663064e0c940f481412d421c92ab6c5cb260d22e60fb88b92822574a778d56d1de15f465e2834115c55f3e7e3903505b64572be6d7cd05ae3eaabe6d7cd1f0a0b047ba57cd857e0b6480e57cb8dda1b9c39257c9af92121423f8b16af9332242418b10a97b1054a5e565182fe5942958c1f3097e4ac21e9c47f0b160f4abe3c4cb03e64bd2be2c043007a3b9abe1c5ab0b5a1c92671c48302660ce4671567786f659da980c54726015f061d596278cda589abdfc2d105924542bdec7350d45522e28b948aaf770b3ca4457b9827e5e6abdbc0a5014e16f2b24c6612c9118e6390871b0d4518c631886390a615ed682a867b20b15616ac2918cab8f1cf4ae357b3984e0cfc5f457b196d62dbc2418ace982f10f422945ed982e17b2bd7c6610cda0d32a5cc73929715eb62ba866107755eae288829aaf53126c27257a789ca126c22957a59f020afc80c57a380920222220c391075604fc22057a18c0a0a6a220c46d088214c2bcfd0270cf240aaa52c351294a099aa44c54729115e76377975aaf371984236449782d6125abccc1f3097e13fabcbc4c9260d579e0fc95e6a4a71b6492985f4846f181415d8236a54b4a9408b55e58cda5792a0cc377051e4f2ca0c93baa8db0154a3652478a9a491abcac4a3030951b6125946caf27141421557918b6e12841fc406d882a01b2b97d72f10095e3e053841907e92a762508a9caf1b15bc2ce578b882a0edabc4c2c505ae0b6c7ce4fab9f560b0c16a90d69f573f2415e8faaa92b04cca4a95d2a72307c405c935aa3b3177c8ec92548dc30dec31286e0834713140d1449783e612fc9289391092d1d5e12a8756a4bf497c32557878a921752bc2c0a3018554362a6950ca6e3012c05181b5018513ce2799370af074dac15852298e5648a2bc0c5190ba95dfe22a955b08a503ae23383ba81cb03940e280eaaefb0e140998768aef7188c2e386d8aef312ec1f0977789fe4e4424c57758e0e0d7abb9c24b049e1a22ab5c6bd2ad5)) (q (ReplayFast.packedGroup 6 0x11ac38c81dd019e285c47a82898c8e114c177838e819f1b1c01083912c021c841c9839508d6079c21089e50e3a078425b8a012fb6284ca02852d0056146c27283e1030e251c3ea89ad055a192c31290e88043033c26e84df001e14b40158019004204ac951925d2fb626c449b4021801e0e54010845305de1e9a010c00f05e21e9a007c819001e0a24010876d943e284a010c82900420a343b684e3072a114c0158019118304ac422c34b05f11db63b6800e9053003c06986ef0edb1db40694819801e034c144851b0a5217544f7800f01a6146c29485d5227e1bbc2398477004222f405c8fcb057a0b04779449588ee2422069c0d307220e5440c83ff1eb611647a54289819e003a069c40707fa034a067c0cf09be1374144847b13be277449889850b46234a144c91d11e2249447d85a31179033e21184df09ba13443b680cf092a24ca067c0cf11ba239447683e10b962062067c0cf07c2206406980b91286172c4a440d387220e4c1ca8f4908b23d3a067c93914162114502400f87220a24b00872107260e5423581e70842078438e84b7119e0e1409697db280a008425c80cf2fea1f544dd81ef01a6284c50489e92f320f8442597c5107a003a069c18707260e5425b828d0906279450785dd06de5a1a067c289019e1374b00871907220e5423587210726079c21081e10e3a12dc46783850c9a483c49c89331286252446084e907c21cac2ee86ab019a217c40f9328819f13741448021051a034cb008391072a11ac0f083930e3a12dc09688cf097220a40678a0b140a2374422c5a3132120a61c896010e420e4c1ca846b03ce108424ac9e713d623542d18988819f07bc1c280ce81a70e44b00872107260e5423581e70842078438e84b7119e0e1432697db09722484489890b123a1cbc2ee960f06de241a067c39307c25f140b584e9001e2104422881d0ed24db406688c8801f05ac104887d092a1c2407b944d276620a406780d3001d26ee1048393122e2484489890b2ffa1cc40f9816b07c25e64be2884b107a1d3c24a80cf01a603dc3a3944c8fab0e44b00872107260e5423581e70842078438e84b7119e0e1432697db09721f5448b88f11242244c48597fd0e62138c1f089250d564d5442f89b58bce23ea3eac391072a11ac0f096010e3a233c14687d5090624fc4a389ad051e0dbc4e8494783ba07849f947d5872258043908393072a11ac0f3842103c21c7425b97db0972284c4a38a0913d21f54425883d267a0dbc4eb49a7afb6269c24084851425269ebed891708fe2482498c4df126123a61ff914485130a2449b89b108b712e426e89cd13e50a26010828d09c6137c4ff89f30e5a0a2476889a7131a5d644da828f139605dc1b5836f04be1c740fd873d11b206dc225869b13ee15f48ec428993e614b428d85290a46267a010c52d0a3614a4291828908b623a449b84df13e600844cfca1b13f50086768852d005600842918393131a5d644da82ad04862594115907107fe3bd24cac38f0d2e25b694683dc91d3116c47489a31d9a238423b892108b623a489f89a31da223fc768852d005625b4bac82ac92db3e8c4cf82d70896403a470ca13132a5d644dd891711c225b45078f9f83ea3cf603d96a89da3049c32092a293df138c4d1d7e9127d20661c88393072a2062474c39107260e5426f84dd09a224e44a488f108f624c421189430eda24cc2e583e1103345bc22c915e88b723a44f7847d08f2242422d913f13dd116e40c88e913de11e423e845b1f9602e445e445b86f6108c25c84dd09a2268c47689eb141607c40b5845a9d9b11d450fc47d122d27be47482890a5a146c294852313de27cc50dc483121d23a6144881911d227be26e89b193fe263446c85a313ed267e7cf82d51f4523a689f8819030e0a2426e87a713620dec4f7899f1436168c47449ef830e14b4015801906960d2447f812b055a11ec7cf81951f9526c6296802b0032287c1a58349124a26c409582ad2025206614484b907260e5489c881913e627bc0f9933909ae272c4ff86ad23661cb41bc93af0fc2043c44f92a30c3e1b7240cd13907220e548f5847310323cf47e58ed108b23b9416b82d51e9a112c7664ed19dd20b5c16a8f5d08963b427e5c3951f961164b558ee89f970e44b558ee4903311cc40c819507fe3f2cb55839107260e5481c845920813f2e1c983951f9611648208fd305ae112c8b84fcb87220e4c81c8fcb05ae112c8b0481987fe20628f5c393072a280499c84d713a2285c1bc913f90320ffc79e5139851213a40b5913913e626541c38917026a07bc47080cb0e9e1d74c025139851244e279ec391072a3ce422c8f3ca27312e44e689e388ee23ec45e89bf123927364c688d913ee26fe05c953c90330e441c983952272116489f445b87c20e1c9b785e701aa20649d9883f08b61252144c391072a5804235871903ba266414489be938f50dc4cf49bfafb60e441ca846b03ce0e4cb008721084227a40f0871d096e2824326812d119e0c443ed881f26de267a3eac1f709c6507c50f428987220e54a0296010e3211ac0ee899903ce0e4c390842103c21c7425b852d00560a242418913121625fc47881b727e6112c15687d511fd25fe2418391072a11ac0f383932c021c84210890b03c21c7425b89130c9a04b446783110fb607cc0b5943711f5) (q (ReplayFast.packedGroup 6 0x161c485ce5f06a239ca422c02513020844105884512f60be417b864713420de44874845804a26041ba837712525fc44d041a18422082c30f81a123420be44bd41a1865a068430f8211041621144bd82ff06960d14087890b12f9243e0938928921723e4099899d129a00944c0801f04161474292820f002e231c044807b11821dd43e995d324de0d4471682490b36397a460c1f500f6056a422c1a105ae0b0417ec8c7129a084400f820b002e23e4044807b1c5d06860d0897b0422007c1068017129a0bf4162906f048e022473342fd929a231c00f820b002e23e4044807b1c6506860d089290c3e0844105812705fd06860d08291929a007c105851d041a149400b81e58112166cb4a41a18c3e0f9c4bd81e5052226849ae899309920a444d0935d132607cc30f83e7004a26040b481a10efe1f843c187d712f600944c08169030e00a400b88f902560bf4196834912fa04cc147977506210f9e108820b10890a460c3861f042200a41058017052223e446081870c3e00944c082fd0696243a17ec211041608347a882fd12fa25ec198828f02263e6a148c61f133a18944bd88f905220f9625c84cb256e264a148c94d133a0d040f780251302084410582f905fe0d14087897d072204cc3c1877702b601ec46340258422083c4b98929004a0dac0ed836d0e2e0e3c47c820d03c21c74195897d121626841a5899d03de1ca44a688c7132e01ec2c395e125f622644c989870846260a012c211041e25cc494897b004a079608988f8804b084410789731f1a0dac0ed81e303ca0db414889a1041a078438e832b12fa24a44bd837b06e6263c26280248523005c8f2422da12240dc1238e98804b25ec108820b004a08347e18f9d1ef23e2cbc8829305223efc1f283e7129a010c2a3822c921f24a44bd837b042200a4105801711f204ac08997891ef10dce0c18372921708441078f8c92130d14a9a49078e3a1c64bfb836e92071cc4abe48ff8caa04cc3bb87d71126057cae98685021e505a47dc00f0c761c74b81953891eb093c12a8ff891e3028c99248ed99e22e9c2628ce691c3010447048e5808203cc470d4df072d2376272952491b3093c7fb43738422083c361837291ab0f0c1e08e9491a7150c1cb48cf83f24d6a464ce7b07823a1245ec3c3079e445a414d33f1105207e38f86f490331cf4a9a44fd8e5a13f23eac73109f11db688e8f308bcf1c7437a452d9eb2460a28dc3830e5e146a013c4ed004d14a639785851131148e0998339275a4dd228dc5dd2c1d12be0f38420892b0cec1a08a88892707dcaa1439583f24bba1c9c81f0fe20f84b75932687230de495a428983b60dc2069c36b06da076c015c717071d009e2f394a880335994426400f892600ac00c839107260e5400780272c0211ac38c871d03ba141c25789a7089a113c069812b0566191c17a82f32fc22664b55902481a70e540078027089e5f6c09397df004e0e441ca94050a5a00ac156922501a604ee19697f081a7034c1c88395004e11ac0ee800f2c021c6428387210726079c21088190e3a12bc096864d2fb6501409d89211386282454489d703ee05c41478311138e1f6a09dc0d307220e54013846b03ba003cb0087190a0e1c841c981e708422064276871d095e04b4326940509061cc4481891311fe241c1c286b1051e55543eb89b510b9034e1c88395004e11ac0ee800f2c021c64283871d00560064226844f01a6285c323812b0dee09f48d640d3801e0e54013839108d60774b0087190a0e245cbed8a13089a501422791af021e187c1c9871d095e078436387292fbe5f8449f81ef06de57b2067c32f0275009e0078027019e4adc4f940cf801e033cbf7876d001e4ada067c00f019e1db427097de819f003c1ca9425122e113423d828913b5009e0078395089a033c013851b092a034a28dc0cf004e003c1ca844d0a5a146c2948523121e120c4fd8495afde0a260fd873d07222652067c52d0a3614a429184730902243a013c49513b1003e3ea80cf001e009c23b891d016212e445e953d11f5009e3ea80cf0512003c0138019122e11f447080c281a711d4069481993ca2784485428989be0a223eac28909be0e441ca846b2c021c840f383910726116e2108428819f033c144c00f004e006406140cf89be003c0d981b50a5a146c294852313e64a8c4cf852d0a3614a429183910e7a243c1c784810d2e25b44ec40218c0e3ab2007c52d0a3614a42918021019e5b740678021001e27ec069c4771241003e00780cf004213dc25c8ed101a6278c01084f7019e003c76880d312ca27dc144845b13fd0a2639981f3131a23649a993d281a7268c49b400f91ea003a067c021097214b4015839107260e54a02960108d65f6c467864d0e321c74390812d03c207740f384b713321084067848313c2282406982ad15120dbc4eb828f06221f6c3f8933c81a7580438e8393072a0e4423581e1096e008438c81dd09ee003c9f9828909c9033e1c896010e420e4c1ca846b03ce1084bed871903ba266438e81e1096e0084490891312161cc406793f311e207cc4bf816b051a5de41b786b1120d033ebed892107220e54a0296010e3211ac0ee899903c21c7446780210a5a00ac15688ff06de241c147805b12fe249427188f08043008406789f3001e09ec06940cf8042003c1c883952c02) (ReplayFast.packedGroup 6 0x251445f97e5126903464bd80d10502084410780291f1a26cc4958169119a26f43998f528503034414b8211041e00a47c680250416083414088d113a6256cb54822b24fa09547f94281804a0844106828120de0a3c14185df003e005c4d7891d12e21e44044893285070844106828120de0a3c4a4835b06b20094068829709ce0e1c141828b052a1f0c3e081d906161c52141c0d1052e0094065894d0b7e22fcbcb88e28503252401280d1052e0a0c1408309004a08ac14b8029070e1ce44938971118605a41af813311e50c2601282810506139c1c38359051e0a54184429783f207cc45f42958e621ccc50c891d135d03464bd89b912920094108820f00523e344e78261127a25f44bf82630d8e007c105820d002e09f44b5822b20de3fcc8478297052a0a3c4b28541004a08ac1008255006a08843cb879b0e821e4c43780d100ae179432c85cf243a1f142b3497f804a083477c822b12d525f605c88de92f7084410695e5041e00a47c68025070e007c00b81a101121e44499895b124e25ac4b8896311e6230c0b4873312f3032c93d492380520844105892286bf1ccc273874f03b2212c43a87e725da17e41af84b90b7e1a9c37b4949805200944a4892712d625c42ef8733118649543e1923910a621d497697990bf212e44b385bf0d6e1d8a4a4c211041e00a47c6801f002e25ec4e7893d141a25241ba89ab123a02244bc8a110f22161c72f4949841a083c4a4906892f7084410780291f1a00944bd89d311a2177c3999255247221d4bfc894c92f7007c00b8089004a082c28e820d0a4a083c4bc8e451c5a396c1158249048a242c72c859b069224744b64979804a0844105851d041a1494107897d1fda166c48e81a112da08ac833828f119601ec47e496d92560dd44d2494d8416083c4b64947858a511a491c64705f1248626293d491d7194c09a9236908b13ac27489ec85bf0b7c7714373851e41ba0d0c211041a25fa014c025042208344bd894d12f200a44758a1d03f21ccc9a9941d124601ec23b96a913fa57944e2402992f221144bd894d0416083449088e303f200a4501837313a606843c88933130a1b5c1bc84b92d4a250413e89808343084448e891b135e01ec19d83771cce251c14789bc805307e401280cb09ce084428e820d0a4a12f44c2859b123a246c4d7807b067600a47248f51045626f2014c9af1236149428e859b004a0e1c10880290416005c9138349034e26f4087812b02664f740d0817113a5261639682110416083410789331c5626144d7837706f6274c4b98940930b0cb4105891d068a286448d89bd090623fcb0e492192f6253442289791242131c01285df117607dcab64921804a177c396820b041a032c0fc935325da4f4ca0f84b9130602c49ad80e70b7e1d94bf9887f1241260e01280cb0bbe082c107827f0b7e17e443f8765271e2444477898183f62e424bcc97b129a0094105820f118625c44bc81f90bbe131ca9e93070b7e02c413f497f86923d424bec20b041a083c8348247200525ee39f920f04161474295820f0baa25b6b2d827e92170844107890a929b237c4b5891500f628544a6897b13562474508896b11be007c00b8a0d0e56022448a81f50f2225b24bdc211041e0ddc1bd89cf12e624f24b6c20b041a38ac19680250422161c44e8e5313e208acaf289b8929b237c00f820d002e25344a489658112392a4a4c8df129a007c105801712920224719494d92d601ec48a494992d6009400f80170456091412389b90112251e28e8525126639e44a1c3490b3524feb7296e69273092c7fc49378b0e17ea499c20b041a5a5248ec21104160d2c48e4931873258b20f2c01f041614741068525002e5c2c0f249298c761a82492c211041e25cc995970b2eb224444828901279623f2490c57d0bf50c261ad8307061248da48ec64105f123e68419135049240a244bd393112d231eb5796b11bf1211600f801701110f9e0fa872f2b250bf61f0937885bf09247a14291a2ae40c416290d0834308441078972804b0b7c48e897d05fa068401289810422435c147897b07ce0a4216fc99705be268448e897d0c8e18ec422897a87cb0224b4a42df924224744be82fd034200944c086ad07ca24a40fd89970e56172c36d88a5113e1f443f088c712f60a3c16f93cb06be043c4c7816709b206e2463c2fd07ca24a44cb872b034200944c086ad0b961b6c45288f9118e07d4490891d12fa082cb85899d11fe120c4c988918e7e483a1f2c02513021ab449082fd03422244439899707ca4992490c91d12fa23e419a894c9123224448e897d11f20bf40d0801f0416083400b8921124a25ec1a5899d129a1ca49ff80890afa5a52492c8f903de24744be802513020f94b2a492191f20bf400f8017118e02244a6807b1cf1247647c8211041a57944c5891d0692267423e894d05fa007c00b88c7011201ec748491d8422083448bc3250646244e38c890f83ba0e3a422c02513022674147894d05fa08442c3879121a50bf647c894d132e231c422832d0342084410681f500f60bf44be95e50692262c4ce8653026a11f439795b685fb00944c0890f12f6007c00b8089129a231c03d8845034208441068303051e0d3473b82fd1c8e1a5c1248e72921f21144a688f90696267401289810422007c1078017118e02244cb879100f6))))) (q (q (q (ReplayFast.packedGroup 6 0x7dc04083d2801f003c3184835801e599a0c0c00f03011f9e00797608fc7003cb9b4299801e0a623eec00f2ead1aee00786ba87e3003c1f847c1801e5d2a0bec00f02f9156600785588f7b003c9bf47b5801e5c0a3cdc00f2e191e06007933a8df7003cafc46f1801e54fa358c00f2a9d15d6007940c8acf003c9cf4531801e1bea295c00f0f6913be007924c89a7003c45743e7801e48ba1f2c00f23bd0dce00791b486bf003c8db402d801e00b21adc00f0a610d6626085dd0b961cac355839311521b621abc37727950d566488a8886a7185c24e8442861f3edc1248f76861b3fb4b4c8e2c853f3bdc1248f32834307cc0d041718a3205c214ac72b27110a0e260892c83d31cf40f4428183ee55e2131c6b70de10346068969e84c3010c27740eb8aea03aa10ac5471069080609e829e83cb1974b7c41c38e621e020d0c72d273105c62909628827307dca18413783ee531a08fc37b2b5503461289080805305cc08f402581b2596200fc33f2b35005e01480d1034204dc0128211041a25c40f289af002e09844de4017805225c409b80d1003e082c10680172eb21e441f24029804a085406580d1005207ec39c84db034204dc1c38211003e083400b85df02720c0caf29759108a1e44044893312ce070c4b188f302e21ac439781350ca607d491b413980520344012821503f61ce426d81a10402003c29785250a3a034401481fb0e72136c29580252df6177c10a80cb034204dc1c3826309d205c4358813903ca24744bb83e711e504e601280cb0052034409b813912a648743e187bd2e021d943f18a89271e249209cc1a1026e034401480250422083414793cb20de1f9c11588532a6e04e2131c0d1005207ec39c84db034204dc0128211041a259c0f2822b06e626a210ac1a101a200a40fd873909b6236c35888e3026e0094108820d1186079410a88cb119a09861158372842f06ec8d5810881c301ec0704137826e06860128211041e00a47c688d10196274c4ad81a1136648743e18765271e24120d0c0d10422083c0148f8d041a5794bac89c913aa5f9c482413780520344bf8832d0e7207ec26d801f002e04dc484891d01121e440d08217119a24044ab82831381085e01285df070e085c461897712ce23cc065872f0caa0d640b886b103ea564210bc0250bbe0e1c115821711b622ec47384e90d624efa10bc0250456177c06588830f861f043b28217271e247a10bc0250bbe0e1c397865506b20a541a987148343007c00b8089004a0e1c47189711406246c4de8a19019613a40b881f5292a0d44140413780520344bf8832d0e7207ec26d8025070e084410681a1026e238c4b88a03019613a40b88217137a5794bac89f51432246c23e813503ea01ec9da4217804a084400f820b041a149400b8216826f00a406897f10e7207ec26d81a1004a084400f820b041a149400b81371186236c3588215119a085e147822b1fde0b5c83c922720ea09540448e46842b0344014873903f6136c46d84e9004a177cbf8832d070e084410695e52eb2235c47388bb08fa194c397858729fd04de01280d1005207ec39c84db034204dc10a86710f22080439780250196177c1c38211003e083400b95e5108a022410b81f50506259c4b181710d6223aa10bc211041a5794422872f004a177c1c388f3122224342c386b10ca6476a10ac0d100521ce40fd84db026e08540fa891f01a25d64480421581a200a439c81fb09b604dc0e18215004a032c1c38211041a281c4e084e902e257944fc891f026a4df49c7421581a200a439c81fb09b604dc0129759040326dc3a884e11371070e06889772eb2255a09bc025019600a406897f1065a0a3c0e1813712ce1d4409cc4e112d504de1478025070e08441058201041a083c115921d1b0a419c7f787bf0f86098c1308355042e08543eb81d9061e04e409b86590cae49220e1c025019600a406897f1065a070c0fa88f304564874b37830c852b00942ef83870e5e19541ab8359052a218c0e187dd2aa90d6601284e92e02259a1abc0250d620d5cbb78966852b195439780250196177c1c3886310b61d9c43a980b2879068601288cb019626bc01480d12fe20cb44a981a1134a48743df87d705290c2e39988ce8613120cac6833911fe213a14bc73709a50a5601289530456007c00b808911fa0a041a88d008343254c4d7801f002e068404488fd0f222a24141c07b05050346014935d01a10a0e2c3890a85030094106820f045601ec72240d18422083c0148f8d004a0e1c106894901a20a0414189cf127a25ac46f835506a207c41ba822b019626ac6c2891d1422525448a428385060a5c273828101a22524108820f00523e34012838713a62504471835506a20dd406589af123a2864a4a891a8507253414b80250bbe16fc98384b904fa1ccc26484bb117e260c493428185020344108820f00523e344e7893d13720dd414a89aa85030344108820f00523e34140828313a626f41ba89af052b0d1449142838e660a0414b80d11292084410780291f1a009414189b3119a255c4b69353123a50744e0848312010a0e108801f0416083400b95e5034202243c8828311a2230c1ba8e2b068a232a141c733004a0e1c065828312b6258c479835524f50a0e399802526a61324976428184220834495894103425794399892711de) (ReplayFast.packedGroup 6 0xd6c8f5c66923d50a7e14f8ee0939b27340828452a6930db40c24e37ad4e38da16fc2df1df14cfe1d6802ca10f015c02a90869e77101c79d533d980e2bb423b8c02932345747e3899121a94cee8478e97049e456299cd111080e3ca2995d05504ae38ea1a9c35308a54ca64f189db05fd4c8630c82f8a60719840a352fb86820ce45284d85a3b20c9a577caf11b0a2bba978c4b515b54b8621e846a888355642209422887f10fc27252c38d821af448052bb93ba489a95acb072cbe31b2958cbfb0d5a3092952c72f0d114a8e39887291a2d4a5e2a185470a7e4192946c0a308414a164f189e508a545de1fd9176a4db1c8438d869ea4b715b4b8d524d824600b2925c71d0b7a4762924c9e327b545be00d916e8f13044c3c44f619ec219ec7b2523f93c64972501c73d1405457e1d2915ea4771cf49615145a28a2a22917ca0f047548968ec87248487238c121522183e607c452e48cb837e232a8f8c5ad0d7a0d6a279c4f30cd20d6a8f7c6550666500a8f6c3ff208d47ae1d5857aa3cb337cac251df9e5e19e47994fcd87fe3f5a767ced707fa3b3a1dbc571076d387670e8e2507863f3270ec3cf078238728ecc66b0cce0d6a4cbd47b132d2c8632a8b20a3af16dc39251b7a5c20a028dac4f3252d460e34786950e4945c671d83cf20a9069e0d383cf26c545be0118146a2bf4adc21451459632324c9c28c9ea0e3276c8d85069a0e205648345139a27245148ad867d2299451633d867f22a144fe20a923aa27b0efc1e5913c9f97539c08d469d8f361a7246ac8d51f9544eeb128f60a273444c8878679221508de33d8537046d42068f1878aa0eb0b3454450719c360554748506982a23f02833ce792d06442a809c7350de5403e0f181df0371400e38e87170d393fe60d981ad03d53fde0a98e369fdb0a8c0164fd3828e07aa7e5d13d079e3a2a7e1d11305b63eb2277c79b09dd22b633c88ad2ab93e8e00a8abe9f1b0b4c81b4f5981fe00b210cd1f104313d46be48a889e9f02bc0164f4b84d616f250dca1b28c53d2608181469da3151401f94ce9d9b0acc1564ead8a8215147f54e5f86be11aa72cd733090d391e41b84869c8b06044e44d8588e611dc5764d0186c609fa5c8c2db22a12afe4ed82ac943f11ec68244b58d7612d21b4c36904dd287645a8a1ba642490250cc4cb097a2e920bfc17f02f600b250bce91078644ea50ac0ab07f1237e7d588df1ef1284e3e095f48d7f0fac35f974f0841241e14e890687b315241ec4a118e32141a365c7290e0e1b2c3414a0f80d201940f54a0da84204f42214a0b8a864b7a504c2c72a59281e424925b11a51dee24187312b8a1dec6714a05815207aa501c6632bb928063568379278927fe0fd92d293fb0b6cb55452b8a565e1a4fdc1eb0f7a273a4fcc6610d4524161eb846e89eb13d448249f789ea4e6a4a2c4f5128915c627a857093eb13d4a2249f389ea5f0a4f8c4f52f9521b627a886c93df13d4bc149ed89ea5c524f5c4f52a8927a627a96f093cf13d4b1849e589ea5c5a4f1c4f52e21278627a96ee93bf13d4a7949dd89ea555a4edc4f526d5276627a93ea820b13d4082456789ea159a4ebc4f52739275627a926c8a6313d429849d389ea492a277c4f509dd274627a91ec87cb13d41f249cf89ea47924e6c4f523ad1c9627a872483d713d40f549cb89ea5c5cac049c98f361a7a4e3c4f5035247924e2c4f5120a0eda4e1c5210c264cc419549c1a3961fd4a5f49bf877a023a4dec3bd0b4124ce301893293771e643a2949a9373181c14d49b782d64ac24dac5190b3526ce01a8e6e93630ef4b5549918a8626424d7c56d0b3526b630194829357150c1e18990935349042294087806a505491f8086934f092498049a5879a4c024d1c3cd134309549804087806a01541238086933f00f41cb49939326089a4cec3c7131926661e2898c932f28d451884751471265600893b6932700449164991858e4b1a4c7c155254d263622c898326d251324c5c04702552626678896d1679261e34b85a0930b0104952498388b21e8a4bfd241089925f633885a092f70b1cb7a49778046110a4b8c5850b122dba4b6c477090233924b5c0152a49259e42891b92fd9259609387b892c704d4a19495b83ee0cfcaba4957984a189461149538e5a4d22487c16b09d203348f78282920f0d14483962b064e1c5c487494d8e7a243c2c84949802648824a2c0452735250611f93c6927b181429e86d30b4e18b44428935a3a21f1ca5249338a8e543a496d4cb0561232e465813f08d524ae2a586972a4522b63fd87f710ca1d144564927898e130464b49258bbe21ba491c72b0b9650f2490c6610d3d247e0b58920923b1ccc2fd491ba7ea079c48ac3f90841244606588cc921b13244df490b887211aa482c06b2a9524062cb859506b51e1e05c878691fb060c361961491e7131c92848ef8e7253aa475d47307f216dc37b48e7855e4682471c4f52509237e81b82c720191f963f287d71a01136e0fd873909b5236e06c802c91af23ec3f948d1818202fc1af48cf82d607ccbbb48cd83f24bc2465c469278e199415648c38002002408c4807900e0e7a45fc5250ade15b4037802c872713042ee839291771cac2e593d0915f134428381dd27bd21be263956c908b07d403e9303157d18c601994a68ae315c4b7943d38e62)) (q (ReplayFast.packedGroup 6 0x3ccc700824f1ded5cce08182b0ae2f061427a571580f607d4c004e478ff619e47235711866e2c929a2cd1908fa3412317c24720f518a6317850d0c512306072934511814936094924ca3bf477c79b570d897a507c466884b039620f497b4bf584a23ac20e2c1c510dd0cce5fa8af506662ba25fac33f17e933ae5448be709062b9a49ccceb12715c0e842902aadf7283c99756f9a65e00749b356f5879a0efc73d56f38c1208ec11f823d02865c6ab78c56d0b3924e649c8e3aaddf041c1b856ebaf7e40bc16690589f873f0c80f56e7a046442c16b912cadc3040c15756dda996486ab69d42f037e5d4ab18c495067a58c2b60c31d2da64cc4392851f0a2a1ae4371937699ab0dd41bd8cd4ad6327bc15885192cd5334676d81951ee5332e229849b08a92cce5998cd108ee332ab57c4e508a943ae07880f321d53bb677690411fea40444cc9038ad0f5a1c1dc42a5854a06120d8c047036206ac4fb56a78d362794480569f8492454a9f8c1f727e2494246fd7cd11bd5a66a9f9032ad0f495c2b8552d8dd21b8c912550f83c2543a24fc455093e114a4e0c9c10f454b5616a94aca4971c8492545158a2a4b525eeca892a5a2a245ee833915cd5a0e157962113d54b6e02092daaca70cd466251eba3d60f9aaffc2e70aa95656106831b13f5447639d95949e5757fc0c0476da23a1db41fd8f2aaa5b0d04a965117a22e594a813cfb7204e0b0c863566f8e4257d2767cecf1f9b101c7e65667950a289c23b8a80accb327c58c84771925520e2ae86052905598e4f9961cacb7475c1f954f188a61154bbf849b29e15966b258103820e040c0f55655951259545f08587191559562c59662893f127c2215649a3ae0fe2b18c32f16512fd624a833117e958b68f48881281558aebce86ef291558a622a84dd2a8a550a4e1c9c3088558962d985b713a61f3a84dc7392135587631d975aac2b58844f151d78b66475ab07d48b2eb5090e4ef8242a69f03fc9a75601887e114aaffc5b90b6a460aa96c337161d524e33189f293db1454a4946958d2a54b22fec5fd13d9445e1e583bf222d41de26f96788d3b174c34e4ef59dea101c83b55f9ab465e1aaf6c3ff22e9520620a94812ac9578639d869aabbb1cd437a445b87ae116a7eed6ab2f3d07960f288349ebf3d7c0ca8fdcab831cbc9c855b986c65266a4c82b0ab6f2524afa55ab96a20cd465f55a38a3e145c2ce536b807a4daaacdc17727a9564e38e87170d355646210958581ea5d4ca4255818caa04ccadc557d8e421c7c30e86f0aaf3086ca7d49b58a4226d2ab6c35313a555666378379189525c64b88bc30b162db2aabcb6d185230840d08bfcaaab06543ce87eb06f9553e0f3925aaa9747643c055458a4e5e02945c0152515550e22a845309a2110a58acb15151154fea9f82d5057a3e9aa9fd0d305863f12a9cceed07fe3bba872d6ab12a93bb68238eed2d55163629c858ca08b410480885392a020e5a776d04721ca0b0c7ea458d8b1a0e5a773cee707f60ffc7764ee79dce1014822552d8d1e27cc0c0552788a60bfc085892d0885543e0ee81b6915b0f3c456496388ee258a467c4bf119d24f6160893c8ab3005c2ac4a078082281a295c5ad0a55270e30d89c29177130445d54f58c2224b20b8c52702e10a9635e82a4a5471cbc95151cd83e6473235fc5e90d7d53ce3089526929b0d244a6492b85ce24aa9ccc619273153ae09f964881d701ac07554e7802e0d6aa6fc5770e49070e24181c28f1b07bc3c652538e56494a013c387004d504e3979412a99f16bcbbf4099840e0262984c72f2611531e24a97b2a9535f049e350498e5e5dea370c7290dc119b6336904893c316ac4f04575ac2615d2a53c2d505ae3eeaa52d4cb248109ae13595fea92b518c229547b88a6115426c84428f1307bc3c45393ab1e4e4aa39c2d70582405a6c2cd85041a0c8aa23c4e5093e114a3fcc4b7088e12d23c0d6130f01173e3fc85cea88b2654229543793ca11b2a18d3012045508eb2996ab2045505e2f695f508da0eb4ad142a5854a0db27d1cfa3044d50562038e8680b72fc46128be71846016c5fd540daa923f0481782c3219d501639486250d054ffe56e847b17654fde35d861c894b129427253eb86be11b29f2d3dd1c0a0ff470753dd880e0ffc75453d5815209ba082c44f020a54921a9c35308a9127624e845280331cb400c84fe89e713cc39241a186f206829e8ce351c3a0b5446a53cb81560fd29e2ca0f24594efebd38454a76f131ca7a53b5847e38aa84dc6b70e49415638f86f691eb5b0447a909b048e4152725ce4b04a2092c7f94e4b9c66091472553b3a7664ed481982511d294ed612982571c654ece887901f04aa39e29cfd39f203e3fcc1269032a73f4e7c129824521194ebe70d8f8b048e3de2727d023225209547404ceb84a209147274a1991c608f24a0c9412bc923b64768a19175a12fc67553ad981a301c2658b62a73f41ec124910ea73b07840578372a73712ec2648b68a6eb131c9ba539986ce041c158417b86e205ec55f836ca7270dcc01681eb020e0caa8b7d16f03d54e2617f92d305614dfe741912f04aa40929becb0704562c927e9c9d51fa54de660c84c316d54dd62668b6aa6db2f7c5f18be7178e601c5f249ed93da5c6c1ad536b80823b0a9b4c6690af54b8609f92e0a6c7) (q (ReplayFast.packedGroup 6 0x4774a03c0170ba60f9c37a46198c324f221b3c1eb06ce5b829ccc373065547ae38f91eaa7270af416b8e7704aa44029a5d30120612c7ea038c28951b2c7c03d8a8ca3f747ecaa853498e325502965c587243d4a1e4938ca2a4bf161ca0951dd87ba43f61d38428852343f41485005847a48bc9cc88e2a0032fa45f38a4f178e3bb62ef934a9dd3390c831824f2001061672182c11c5d02ee05d854f030a09ec13e808f07120e2c1de92b7200a2234225844528c258ac4f687e907ae0acc1a282e7250e4394b5595391dda0ffcc098ee8a09b4c04b565045870e5da281cca6306f2294a802c68f256e27ccbce4ff5817203927eccb8514fa32346458edd8b4630c2761c72b01964e02668c5dd245127065279391178d26667c082d920c502ee0c2827504f609f4047838907164a2c907888d2a8a0f5c05d9755278e262caa140bb911a27b49988949256e1344908842307ae55dcaa2928b077a3f64159834b01760b9422390e52d5626641ff8edf1dd23b740108ee293333fd4808904720722664820437da09a40148218021202902ee159920f077a13dcb14845305fe115ca31834f01765aacb56837d1d863bbc76d89c11dc90df63d18a3d16de2dc45b68b650e525f7205dd6ab21ca5ab4b5580bb090e33443d1837d0fdb1fb43fe899f842a267a668d2cb0cf23bba3d1c3ff032a3dea05dd6ab106620ec41b91cb0fde1fec1be8cd1042a1e8c1cb80bb1dc93f66907834d13165c1caa149c385aa0b5c76c866787fe3f620c2c9bf138606141a2801704f609f4945894907120e2c1a496c1208a011c4c592a908960dcc93b805d29da50849c987210cce20d492450458a9e005c214962b24be174431a86f12a59270e0c28345002e023c945894907120f5c9e39045008e262c4eb8373036205e44e1844ca08b061404783d7278e0d244a4928b068a09ec13e94cf08a611548ee83152089477646f835521c941161c5827504fa0c640b888b513e627fca65844309ca174ca54492da3ba56fa0c2c9bf03090a9631a86e30ae220d20c2c27b28f60d2c159827d011e0e2c1eb8429030a153c32386372eb627b4a30966b13e6108433781e708d61114c0d4185885250fc04783d7071209eca3d834b27de252494582b304ea09f4496812705ca4aa44eb805f00ba4d2415284470952108438f836d030a1244b5590e5302a0ffc01e9045208d12a62d7953a854b0acc22682a50952606eb558ee6a69311bc485871d26910a961528442925b005c13a827b04fa0bfc229845502e2518ca939389125a139441a927903c24a7ac0cc3ff2095605e5f48be7149e2f1c4868b5c93c32784bc3547b811e0d34945894907120e2c1eb83db28f6262c95489d700ba05e4c0784292422578c21058159dd23bbcc09cee51dbe266476d547b869a0e2cc07947a973b2f041bb8b9c96670dec1ba8b32a8f7023c1ed83d712924a2c038801704f609f44218455299e5f4cb83869b2bc6079425c84290cba1084a3d80c521ca599cb3288cd1872328cc08c5a31719603e3479662afa7114c0df88dea8e730fc5458ca7194649f463f50fda8e6417c15e90fcae2f5c5cc0782c12fa5603e87b82bd20b15c5e8a890cf058a40ba641cca3171a0de464155418e3a1c842794a158b5e2852775d6ab1dd610148295419997e31b4aa0921c990b2e3c653837919092cfe5928b3f16a62cbca0c8b46a2ff0ffc203917ead0f2b1405c8bbe8b6f16dc915516984a2095c82d4ea1a2d23a8225bc6bb096d435e26b80f49f3b5a1c00d801d2e2d0b4e33e867f1edd0aee86b82d305763e7286bcfc90572435ac06c3e70de55fee27a81eb138a035c0164a05814a2812a59c0ff13d544ee1d983b50a3e52ca464d13b079a0f2c70648bd917a2322b7ad6f52ff63a02c05c01d01b6040a198cbf117ce0cc45785807883207aa977c07d03f24bbc14055bdab7a44dc36a9130aeeb0d94bba56cb9d7e093472b43b182860ec29cec1e7273a088cb655321a6425242946c09d2519068652e8a3d14c60684529580187fa39f2bfec1b526495fee1e19114876303641d857f9a82a3802bfac4c700315fbe0f3939cafd32dbc19c8b5eafcb06845ed57e1afc210142039130afc33cd4befc4031e613e6e16082d91f355f6e38e857aaf9707c451a563183f207cc5104333866658c45ee57c9968a2d4c23a8b589fdb4a247f6836c85474a241b682a306e200b40f081e300dd5f1600d9790af87527cb0b57c18c6a190c1ad57bf818202fc3c057b3879e4c02bbcc9e7018550de44697788f83496c1ad87c1286d22de5f38bed16ba22dc5ef549185f25244180433386662f72bcbc04d2571173e29f85cf072d5e269ff8ba6af0709b4016578184f20c02bbdc0b91c1d5de62689256aeef114caa195d513955dd62dc86c4aedf238c9e2576182060ab2b75c4dd0df15a3e938968eadcf5bacb73568f8b620f7299ac56d08414cae1d6806ea3b34cd48e6517393ba0d6a49cc9392d1d3cce8ec83289c9f0ff48b94bf59c9e4cac1298bf49bf73ccc6fd825704963c0299ec53f25b12bbe99e8aef090211ec609491388d2244c2355757a502076c93c45b18e4a15c43374325a3b20c92144c5b10e7a0e3ca49828913dd020e01b8082ae9f14e429f9134ae9b00dc0208e1896772ce42c38b3aae97152c2cd5737920216d42dc89d09e67) (ReplayFast.packedGroup 6 0x5aac7a7451b92aa0de45fb8c111852307c32a851a92ab2da45ad95ef16c922b64aa88c68c275aac45690e487730ee454484650b7e4adc26f861317d22d7439789c08c2702ec0f2846513da0ee495b861309a2137c13d827d118e3f6421194cd12ab5aacb60461389be48b495f8fd887730794254846504f609f42df92b709be13441dc861312aa5334211955092ab25549808f4fa3da3bba4aad30112aa22b633c952c8c2730ac1bd8b6e877311940f284a9256e137c4f680bb04f609f41a68ee511ea184c75188ad1e7a3ba431283b905b23e021dcc995088e47dc1dc904f207a11646724f3d85ae3bce75f8247214d22b658888ac9d4733dc1bd8baa96230b5c46dc2550492395a309c4d109be108c1ee94cd0c26265422391f7077522b633c8ee88d1f60549c982c1030a3fbc1279018895307944f0846511b612a4347873b2cc512a623288db0e7619c405d827504f6564caf1869b2e0e277c32e84a90566549c17296ab1c6640dc80686052d3912a646d959308ca1cecaf189df0d361974b83942704f609f425492b71622134477944a9afa626541c492b709a222b4254978f10d9236e0f287e903ca005c13d827d13da551475193db2e8e0acc46d4ea384f63a8c159827d08ca41dc0f289ed017616fc95b834509a208f4b4a95511de7108ca6688da9d4711940f280bb04f609f41c5920f1de62a2470a96ab1d453bce95b84d113da16fc77296952aa2108ca66904c9dcb08f418a922d132a237a751d02f0cf240da70ad6ab206522b6be991b111592cce1248e1488cb1cdc232499fa7fe12042398ad888cb1194215460b847e08ec2b9806508411196232834b03ca2784232834907160e244cf81e5017609d413d827d0c1523a68d781bf089d182e1ee8017065a5514214980f083610741d284150752564c4e69761028e05ec0f5849f021e23a459998170c164394463966701722e4c5c493b715a52cceb8b88ad16665da43f689c386ee2d824cfc4650692253e11d927f257d23a609281210f7a3d3a46dd6ab2d5922b6b5691a707fe23a416290cc8053049c0144843894a1082232c4650855207e4ca83b88dcf08ac53846c596b2132c570466f8bbe217a232c1e50fd2119230bc4cb159900a601493888c27237c18a89c28c17328c5428c9f302230e22d8d2a30e5a1ccc68d44ab8d8a52c490844a581ae236a232c3bd03ca02ec13d827d0b7e0f741c48465094a16b4255979d2a8a10a420e8415074a17b42d882b321c916c61a690010b625c5a255c46501760f7413e842922be10542f6894e894b11941c580bb07ba079413d85bf075e551421483a9074a5a3c1a2831927b617b4b8b900088cb02ec1ee823f07160e240f2827b04fa23d423295450852107420a83a9074a12ac2d6975b139a0d4c3058345024e1294436460b869a0d54bb485b1862e0d9a255d54511ea0f741d7968f068a0c649ed976906a9119605d83dd0716079423284ab0b5a5d6a255c3af0e42182c924834522be16c2232c27b01760f7411f88f5071209d413e844d08aa119430b8101002e10a48af841d082a0ea422184ab03d6051c9ce8355062e5da2232c38b017609ec13e8571075e184c232866f068a0c642148355082a5da21d7c9f32d761c920f2d35d08560ebc00b87350c76210c0f2883511f60ef42e885d3017609d413d827d07aa57cc1a584290bfe15f43f984e3002e1e6c31d86710d8e1b9c1c4834909de107c20b881f302e5f4cb23802f2fb9207e2eb84b9103e4394b33966529ae30e458b8b8d18f607bc79e481f939a17fcbe984472c8e187401782a9069e4b24a9698130fea47448e588ad103e45e2456c3ff24c23c4a40fcea32132260c8b046e7869249fa1d7c3af0dde4adc1d786e90dc6005c2e897c1017627748ee842a875f4d7439b83af0dda1b9c21494cf075e1bb436380bb002e09ec13e842b07ba477420d8415047e20d42ff89db0fda267c87247edae2e5da498096ad2a5a0b0480c88ad1c5d0ebe1d7844d0bce115408087ed28f626d42d084292136110cb6b834c8fdb1c6c40f43af875e1fb439bc3bd08550ebe26e8737111a57642269671280e077409186b70d66110c94f971b075e109a4cfc2152d5654b431688890ffa267caae8df88fdb3b9437686e70d8e02ec13d827d299e10a421582b307ba0e9411f841521ca17b44cb9695118e02e43f683809dcb0acc05d827b04fa51ec90592430ada10a42068eeb1ff61014b558df91dca3b6cabc8ef29ff75aac82f8ffb1c7a40ecabcd5792ab951ee05d842b0e7251eaa52d4a51169607608189ee93f7005c0de91ad23520494a10823913f5606ec0d8b6a93875a5446389c32d814de69cd9378b03729746108bd52b82308a3d1c8c72d561e8a2f3c7190bcd40e681c8a3ca5834b04a665369875e4da2c0cc5df0bba2f3a750c8e3106939a67508e351cd2010c4a34c799d420b5c71a4b1198622c446458a7d18f23e7c5f05815ad2a4e4c7745807aa76601ac09d2c928a254b2beed301259254b2bb4d695118e4e4cb60c3ff1c6d23a64748f46a593234c2a192c8ac5340647f7824f1c5d56fe2a496f0aaa329546048b63181657045e650958ad627c2657cb99198a0de4657406f87aa01ba751cea3048e4252aa0c9ed28c212daa9cc0b912e13d3e1d4841d082a3d3aa96d8191de5533e4ee9242a8f7)))) (q (q (ReplayFast.packedGroup 6 0x102c22686152bea242c390921108b5185617c924115b22cb44cb94cb0196177ca4883290e320e3c0f680e90eca21fc491943d17361ccc68c440b85660c0423892ab07ae1174023808900be005c21482f901fe129403883bd09721394a65890b29220ca4989871908b60e3c1ef81ed08151176b72942288172b6459689970196177c466845d081602e4b438add06823f72238d3b507b90ebe0f287e904f60be418080ff04ea2e442df801708520ebc1ee804712920224252805f08e21394908844d08b659bc9204471a996242c2f681a0875f005c1d483a50bda0684944924c8343606c0d095571dda30020f2d28103ba09d4bab85d304f60c040f2871d26420ca495792ab054308fc1ee41e5a502077c0ee81db03da09d4bab873904f609f45c8801703ca20d4a48866b11c60ca20f2c6f50d8e0be44ed96210bae1484150823d0c36185425c94cf06020acc1de85bf075e105c23880af025207940389099196e5b944994cb795b22cb44cb96a9260e32fc592847d196d426615983bd002e505c8725077885241361ea8420a03f1324beb4f7da602407a649d1a5221931e616782c905a23f22499d023225a24cc8914b9181761e9a56acfdd00050aee15d963a902b1c64b3943bb87ba108c1dd4813a266449c33c912e8ecf1cbc2f945fd8bfa47acae184f288bb2054409876710fe039c5cd968686ab2a241aa8ad50e6231e4af3884f24be20b48a28c931632574422e807b268d257e2f690011722257cafe8f7ca07b5684b184f3d899a3cf2347c68f2d2940ee1d58468a06f17742ef8b009ff705d40574b919f822e448174ba3897613245c5499f933e5e245d1847715ad210e42184289fdf4f24a824961a27a25827f6d4b50a4252ea7ecc80b084105f60be84b68fc7005ca4f87e2854b1ba41524fa5878643727cec44d1c6a110a7a7c35513e93cf62618d0e95b34ad479e8ad91615070e1aa8cc903862e7279ed2b52cbe5982772d2c306dd240e5448ad50e62140442794131126240c63e4e698dc61ba44f44e35acba115270ec1e30841336e384930698f3293c543925f18f133565d691511fc60afc87b4c79948231e4542455983f61562664ccd5178a0ddc5d04b9d973a0dd4b364c7983e61402184c1f7061130065e5981b2fca2d6a5dbc0b916b5259e4b384f897635aac71e4bad975a0b6416390ce975b3e941608fc0973f13644c04b9b8e5e17e2588c013044d2b6623a848316052b565448c39171a327cae08a84956f1cc43424aa9a136135c2f34aa388aa0406226810124d12836b55902e93eb4c041bec37d205d27869808f7c938714849208a0c938300dc0208e1292ab55144f6854f2e8e59ac2104941817e030401640fd8096585ca8480fd06d52326583807b17a922b627181bc81f7534493480fb0655207eaa084e48fdb078c0ef81b6895710741ee4465837e114a1dcd34f065507961d783dc834f532ca5883f8817709d405d81e508ca27841dc827b04fa2324b21838b256e483c26881a706960d143f682e705e65d6c222805123c212ac34a87a28fdb079423292b713da069c1a2823d06960acc05d827513c20ee41de842709a20e2c907964304fa232400b827b0fda0b949a78051233a26a4b5884a507620d3c7f6802d23e2594429984151c6a3874aaa82208fdb27b411e9643002e0bfc094844709561e8c94c869506da52c438e93eb0172298455b847b11e91e8e5708b6f14962f0c5e28b7f03ea1cac654469581722b341bc8aa2895727b411e95452c86005c34a836d2962478438e84ab27d61e8c47a95ed12e2161405c8a5e8f471e8c05c87ec8d2b0ef42138695090a59ec47a8415207254e4af646958d2a288456a8adf15a25c045674695817228ac1bc8a3a834f079423292b713da13441c5920f071209d405d89e107720ef400b827b034e19c434a83492e0e564caf1817b13ea3e7474d83cd1cd1069e05d827503ca11944f083b9077a4adc213954513da13441c5920f0712590c13e88c904f64f6c1a681a71512595440f8317063227ccc0395ed090a2b4c05c8a26903f250440f836d06d6478438e871f095607840f18421047e0caa40fc3bd1f3a207c23c8e9a834f0e2c1c48ee5034d207e5c480b915011fb6242847915b11e8e24284791461069e63c841d0836069c1b3c31706320d9c83981ea834f0ef40d395e5103d184e5888f3c8a3730345558b3d19b65c5467a44a9a87212a45cd8bac89530dec1ba8cc8877311941dc873b301e11941dc84a903ca02ec13a827b04fa0d2c39d869b0cc6197c32e95e32b265c1ca13817b13ea0e2495b823d09a2146ca1c842307ba5ddc4ca97ac8a375f4c4ca868f0a36303445887ec8a370dec4e143b984f609f405d83b904ea079423284a92c1e0bcc17390770566153c30f85bf065a27b4bad94612cd616b48f092b70972140c26883450e4a08f4326851b115a40e44aa8bd88a37184c21187a32072146c5e58b6117fa168c60047a3912e1e8c5cf8b7d176257bc5db48978e5e161c44b86828c2755443d18a4316ee2ea4b808b94877307944f684650b7e02ec1dc827d20ee4adc26882b304f60d1411e8613084e554420688f5115a10544e08cf319ee2aa45d585a318a12706b558ee90cf23ff471f95792079184e4f6823d08465334456861317b229844aacc2b184e168c5b746138c26) (ReplayFast.packedGroup 6 0x162c2c38ceca05742e48c7893d21e5409e60485cb1819325e82d824521412b0656084c3192d40062f795ba951f19545474ff19842172c6124f3d94be172c53146178c2e2b1277cd03d2b422bc2773c1ef2f953b560d892e883575eb44ca81ab09e93aee76782d90a592a4e90683192ea51b9e54986e714b939c639685009643194c5904e4583ea411271ec6f32fb660325cccb991e8538de1fe8e36993b3f9c2038ed4992b049c9924c939d82100c75d4c919cea100c738443d804610f49f548cba78e232a1dcc72506a604f41dc4bc58196259a4bbc97707f12f067c582c720dd2eee16082d91f0d236682788d91c712e66701824f1df12e3664a8477194513be2778a88924f249c9434ac197462e32540c7290db115d611c8574924f249c25d8c9c88b74dd422d8b70821b111408649f59e7a2eec5e084c11769255656e93f915c120d611e857324ae537a40fd55916f51f9e13793d5014a45ba1aac35515761304563476d89ca11422e8d3cf178a132468c44ef950a11d4540445d8e4a15ec35d445b8992309221fc1210a610ebe272843f27ed0d5626384bb15810a2670d8fc504aa3de20f2c07b162d0686845969f2061042e05d810a82fb1364b3c410b83ca0a240d0864713da18dc13d827d04ea0d541d782f70a9e51844f6975b0f4e005c214817d089e042c22d82b129ea4d6422181e3074a255222dc9ed0f4e182446e87e703b607840f1838f12aa1c6411f832882fb111427286bf07ae0ea4028817c875f191c3f4854f2cd651843d382b3077a005c094812305da11242258429094a116c4aa847122be17b44fa4355824e1fb4a8789ff2a6a07ec17b81030e320ac41948c9124590a2600b81e52a66165c2ca864124da0d5413d830102462a4417c82890ba90d562e884ee864f45a475b82531c790a963cd86a30b2a39120f2c1e50a9e09ec13e82750b7e005c1d7962b2c1e174437186e925025fc43d394cf03da0774152845d1d4218d47998333064e0d54b3490272a92265c56c8b2d0bda161c7f8907f2d522e445cc42a5802e4ba415283dc875f07942a7827b04fa005c39e87a710320e3c0ed81df075e1744371800f0f362774bde43af8a9e005c4f6975b2a8a59aca3085ad2926274411e83af103e1f9c1de845b1c561db4773937905924d2a40fc54f088a207a1d7c9ed047a153ca30966b075e605a30acc930c2a0b34164905e83cb005c0f2873d106a17442e989c8906b079439e838f03be1e9caa286a10b2e518441a4fefa24e10147974ea18c6a1b8c3748ea08ddb102ca8291a08d3b1744376869c8fc751bc3f14f3d89923cf235ec6bd06dd3f7605495b89f870f5ca404f8d8e664bfa7acc06504753d3e334903a9ddb17ac9b445b189ee16c2775c73b13f108461088f5892b31ccc4ac48ff867223fa3fcc6bb0ff1110628c84409b0b12048db49c783b6271a487c1f1121d33ae23e93fc91d7028c47547e78a9e1f9a14cc017053132de19691e49923482c95f443b88764d8a600c40b2a1246825eec40b2b0e46825cdd7e9159d2e46499819b03323b223dec7bd03752b56009950a942b0494090802c92ff0ab4b7782aa92bf06e40b98179088524ce7d6910d032e3ca230cc0ff2b0e1864154490398462fc419c8af0919f1ccc4674835802e1ac483b446788ce07aa1aac355126519ae0fb9630864f0ab4155810724f1068605d832703ca049c0d04327ada2079605d827b0cd62a2441a832703ca55144f681a10b7e09d413e87a72a6a07ec38c87170e361fa49e495052c3e08f44998e2b120606c44c04903877a240c8d481bb142a116a499cceb2001240e7ee81b117e920d619381e5034219ac13a954513da54d438c871717ba3fbcb0f466b83420794aa283272342541413a93c90e2e54d230ad03105a2455a193c1a104fa06f426f83268817102c2fecc790bfa3e347bc45fd859a0b2c7c2440b9f86529c81582d91eed0c9e2058549034209f4a8787ed03ca55141de953503f627fc38c96e111be0c9c544833315a9102e0d0827503ca17542d693c92cd6518413e87ed2a8a27b41de85bf0fd254d40fd871922fa5b849b388df066608f45448fdd20020ebe22d8e2a83cb02ecbf881a1834209ec13a8b9101760794aa2840b075e17f406994cb2b0e1394304897e8bfb54148d09816875f102c0f287e913da02ec0d0827b132a4ba41d7440b83ca02ec0d0827b04ea2e4420585fd302e569c8d0440b83ca1fa405d81a104f609f413a8b91077a11c4945840b0bfb532cb57440baa8a0abc46f8a8908aa1394bd39447093a439499b8c90875f48b471541e58176068413d8275172216fc39c85d10ba64a040ed81dd24f2079400b840b08ba257c238928b075e361498989ea875f0ccc15483ae88bb5bcc2fe440b8b364abc4da856b24b60ca44af833305560ebe46f835483cb16fc5c8827b034202ec39c85d3250207b40ee827503b649e40f292e90ba20ef400b91dd07ba11c4214883507ce501c20d8415088e0e9491289db26663d3a0f2c57d0b364abcb06856b29660ca48d083331512240c94f8c90834302ec0f2827b04fa09d45c883af0e2e0e3c0ee871d05660ef42df840b085247d42f681a10d86139477543af83ca09ec13a8b91075e102e3f4954505f20c0407f82b30b7e005c214847100e2011c955894901120f5c252805f08ba)) (q (ReplayFast.packedGroup 6 0x43260d781a912891b46ade9113221a1b448884f0984e209e478450ad849e467c9ec4e698a9e39a283cd2c52891407625d84c118493c9e0bb861906d5119e23387249e17180c40349db9e723d1c7a18f1729063c2a46bc01711ad0d9e4ed8366864307ac1b883210e4939de2058a889b3f53b4205417f82fe49e218ec71d0e32238c18e4d9d949e2f9c5f4953d178d26f638c8319157d26ee1f0931724624c22417c73d069243c231cc4851d6111fe398847f00fe541a121d2670c72090a3ccd34908d11d5e5308a5d0906288a3a4d7ef24960ca23a2c3bd141516b69ca87fe8b2315bc91680110a9a4ae41a392ae8a6316b44e842dd8332045a10fc245043d025604a90792606407416e8247049239dcabb910085bb14c488182dd07fa43a216ec53122064c0c80e80430a820b743cf87fd28ae0b743cb91cb012a41e4213840d082a43dc87183bf29f514c698a809520f24c0c80e8531220255dc73b804305ba1e7c3ac90f70b1f0f34a36453185ba1e643a2809520f202ec864947d21ed0b7698182612039037e030808a81331a84b2a40958a62440404a8e772a2e08fc79390e326264c0c80e80bb21920be48d0825302160f045f040958b1e14c48809303203a367c6ce809913761ec43cb91cb006a080c02b875705ba1644904945501be0374397865308fa04d404a887f080e502a04ac82f03b202542304099a606407429891010f621e5c8e580351b3e3674793827d04e6440c85685a7047e438c02b87570b224824a2a809903ea033409a93e28b1f14c48809303203a163c73b8749137708fc871458f8a624404981901d13764324129853b2662545c2ab8f272a561e643a2858f0cfe43da4ddc53122024c0c80e823f21c61d2473b80bb2206545c97f47498a7609543d883c91375164629d82550792015c3a445318a620acc981856f05f20d1c4de93032d564072298d2431e4e4cbc034801d0ade08f42c885a1077a4c842988994a6434c0c80e931991be5aaa2c8c3490b21490e99780690ade08f42039103248602ec2c8531581764322989c40722054c0e13d9302a61b054c1e68984a607440c13c92ff880e3c9a964c99500ba00444e381af13a9463e1e683cf231d4af635683792f8d480642192009f373e6cb1e8fbaa31310541ee4e4f9c9e462295ad31924a9257e271895ea53311b4468c01711a2543a4afc11d108713843dac10b08551bee715936c8bcf56342419610887b57d421e933e89e3179c13e85e70182005c27092010a961bec0da8f1b0c761f3c2cd856d02421124278921b10851bee90084e112be005c3468735085610a43da86fb0e49257e2f392010a96005c3e789b52c1a166c8b9856b0ada030400b80bf2bea07ec4af844ea36f1c64c0451a9802e46da2f3c5e70a92152c90045e789c646a431d92010bce02eca1651a989c659e48d691a90b364abc4da856b2fe20d340fd832aa513042c28e51738dd61b944f19172a04340841fe9028917f0484252417383c605cc45f4fa187fa3e82943c10b084d41fe73a8e670da639da162d0911fe60b148374c97a0fe5b7c64b52618bba177c62c525faf3e19fc33e906286430c84c0e436786ce5d82924c3d708550cae4ec832aa44b07840fd9225128a06da912c1e103f6275a4efc9df2605254e1f0931683a31cb44a981d1285111ee09a92250e5a120c0fb8501109e20b4ae888930eee4e14329847b2ace53dc4b1952f280601dc29b949b01e65c12912c48300f60d04af5521190a2073c98a4fcb8c0a03c47e541d1839e07240e893e088f704d423d93d6908b032c2ef8844a41b0d2430452038e664c3498451f1824e0d328f6d1ed0e66551a8f6cc210e5e308a8f2c1b52f8547761e68e0ea3770f54a6051b78f6a404a8d3c5a704cd4156021936a84c7191c1314f1b8e364152786cf1b127a3c328d2d1bb01c946762b683d52f1522be2688439115e141c38e95da8e9300d43a4518b858e558a06dc05d01b545f603193cc9c3b069c70e836a9d3b0f341df8e9c863b0c7411e43098e620c228bcc1f10172067a8bbc24f2bed45be2038b98a0574534815918ca2d34f9412a8ef0a2c3162468d5157802e2852343c5df0d0d452e1e68e969ebf452ca048f5ea2973f0479f81972295454671f81531f01451695e86f2a287172cb3249cd88aa114c4e684d91ff20d7c221432badc20caa89ec9db2eea1c92899c4071d2d38f671e878aa25f332c07a4e3da7ca054c7674dff9bfe101c73a49f1a24638f228ec5a12b4614742a496932bf21e6c4f84c8d991a172c64551238e361c7c37950e58a5a3cec86ec2d91d9d43463838682a0e70f341e58e3e975701540414971a55a4a9234ec421095b02ac256907286d31bbc34e40a9815241cc2dc83688a4b25c45b18bab0b0e2ea228ec5250a3a167211bd10d21a2422c8ab823722a50c9e193937e895b12b41fc50cd858e456a70ad6991c2942f676082d91c4d06160c282bd05ae39da041c083006e525a85cc40322ed40c6ac48e4099df301c8188ceea14354fcbd296988947128c9e55099a2a63a4c127908a91f723ec809505f9e7614b416b8ef0a0b71c6438e94ef17d53cee79d9142a09f150c9014f6da17a3db47f3919921fe00e4a624f67a07a3db42018f66a07b101c2029192a0771a5cab64c97992e41fa5d1c67f23152b065d18ac0a063) (q (ReplayFast.packedGroup 6 0x3ad67488eb50da63aca438c8710c51276e0fd81b6937f5354568475b9eca1b4c7b141a78b6213fa046c27904e2069c046875b05c6471c00382f1011e3e5cabb83bd13b61fd4505475b84f602340d3800705c60acc01c87450c0a101c8a7808f2aee0ef43ad915886bb0d7402997a28e8b101c86a408d834e012400382e3056602343698745127a101c1598f1f137e41b433c95771e4526fe1de83bf26c23c623a2c6d3080e26fc783408d834e012413d800705c61d1485590bb1e22065450383bd077e023403190b48e8b069c13d8f0d000e0b8c1598f6b1e4a03c41a897a10f9a1ff43a2808e9ed701240ca8f5721ea150c20290fb1ed64b6c505800901e61fd487791cb1f2e55dc4a4849b21c243fc8e783f49ed70ef41df936121c13d5e0ca803901e218141a8924f0235069e78682e3034e09ec024800705e20acc98180f11eae3dac85f8f7106a200e40ca811b0ed647443e397ab24e53dae7b584071e253dae07883511fae3d940208fe30236061c0cc8f6b07122524945979513ed3f8e29f876b0ede47443fd91a7072e024c1df8fc31e993f5e0788039032a51749d4811a9e1b09ec17882791e1a14b27abcf47080e4572786c27104f209ec00382e305663cec78680f1137e1b4c7eb83510f925e847ab87cd032a1dc44244fd79e220ffc85b49bf8c0a01044df88669e1b3c3487383ff1e493c3620383fd1e193f5622b849e9f2f0124b7f4ec5877a4d844b04867a09e234a1f1d719148501661388f96800f016476282f105de026417182b304f63f847d48fc71fce219c30286790796512490b8885007a1f1c76b800704ee3e5a02cc27b1d8a0bc4177809905c60acc7f08fa90c0a01647ea867107c6023c7134fd580b216824cec54d2de10f8e1e6969c80b30d2c1778ec500b255dc71340599d8a0bbc2a692af1f26166c2b685570f9e0bc41718fa905663f3c1de8fc700b2026430282091fc2150caae899d0fea1fec7ed91cb0f2621941cf83e30c5a10347eb86d507e6126c7f24ec5880e0bbc13c82f101323f541718ec7127a09c47624fdd8a9a166a7eac27905de3f462038eca9f93389c73a8a071d813eee18d922e9f3318ec47d4f958bbe30ca7c2d58d109e224c241873122c61954bb993fa9eab21d4450d2390fa622827a9c5df051524de397893685c30b8408781b69e631bf486849f386b60f9c4f986f69dcf0c54a794ee580ae0f1c1cf4ed9881a10a2756c0f10c0a53a24e3c3fd138d3a9e0f081dd03ce040c18b927905511f2616c80f10c0a1f22714d7b923ee0ab24e3c9c71eaa16fc8bf49c7880645ec75391751c523f54020853f138e0e5c3ff87a104f23f5482392d522813a9e201917b1c523f5429f8187035a06cc8a091751d5a411c76c918105b24c344a28ea69db3450476c844522d93b6607988e51d4e022ca8c83bd223e0b2c96d48e5879a054c4724ead8a7e0b5498696ab1d4e3a861de808a9c5306d4be182b322ea271c13c96ab208d271e1de83cd28e23a9a4ded3cd28e2049c96444418a4e11020bfc01702fd21662da85688b1f00dc2c7420d841a3a823d9c1e3138d1e9639089bc8ccf0f5c333406580ca48b21f6c0d707d9170e0f98ee6820f041c7ee4535aa6e212c91c9255097654f4428887b0e6650f43a8945b2382170c2ef85fb0a6a220c102855f0f661e9406588cd27b20e1c273885310be195c42c49fbacf227ea151c017054525660fc895899030accbe9452fadf249fa220c52f08811ef600b87bc9723005c77241a7a3c2069a041c53f2d36020a496c92d29f521f626896888eff072c7a94411819a05ac1f091790efe205c41e84110e1221f2435d21127d918c6435863093471cbc3958cf69287392cb674933972224cc79881951f6918fe0748881123907a631f85970d41026604c8feb2212250c8868f852aee38a40f48fe3079a268a4a1cfe91fc60f2c4a18e29134644347c282492a2e3e524d1d10d26023e124a1d10d1f0a268c7f141e9848e09447ca81e91f75199e20a9564813309ec4a180991c523e1464082510a8e010c756854923461e5c8e5810b084e5e3420686671f2a3f441e194fa9d5b02647148f8519020944bd98fe8990302ec7dd40998176042c20583010131199e20a8666813355dc04c8fe88fbb48643ee494384fa3b621a3c0452dfd07a62b7823d062a02540f48feb04ea0d1c8cf8f9883d315bc11e8315012a4cbc00d8fc9068e250c0f483510a2e09bc7cc4347868e44147f543478ade55dc71485bf047e08f42c88fd1062a07a41e18ead0b420d1c46f8c809d5b3e14abb8e292226237ca5649438ade250c11e41e98b2215bc11e8315265e007411f91e724621c7c75681e90b353ab628c8ead2dee5d4ca8a4ead8b7e3e1475695771c5200d492152318b7e16447c28ead2aee38a401a856f047a0c54997801d047e479c91892438b42515c3ff87a11f925f34a56523193a65bdc1a9519f86a23f22889cead006a1e7c3fe9456a21b09e476c827b080e3faa884c4071db144162a4810b2f19425612797b28b331524b1c8599212a27b2045c08b28e2017402f8ff8a207194c94d51018f4e10aa87bd60b266a1662878c14106452d362638b4ca1d34abc3e7832497ef43a457b8bf7067230aa874d0e92ca62d62874c341066e2caa83dd10b218239e483d9109133a4412871d46f0111) (ReplayFast.packedGroup 6 0x3dc2026c92b0dd61b9495d40398066001c95c801500225e5c2a6930f0072065416c8f0d1c1e4774aae85431fda054c3fa92a725b247440058f5b037e22d430d8317069e09c478894cb04ce110c2d2925b2c4d00e60198007257200bc00a80112f2e4c3c2be8f0d1d2e36dc6da8f452296150c7f681532aba063c0c4908f0fea081402a8bab016603743a080ef0222076443f85f7163100ce00397971ec606548a7400780720b8c2a68277009a001c1cf80330106023413d82b305e212462a194ae85e30ef42ce856d1d3d00e613c82b3000e020c01c827685df0e1432a94fe85c709e41598007010609dc17180398a7a0e7c019804d0da63ab40a98039127a09c478742e384ee0134003839f010609ec15982e31ed63d8c7ab8ea485c701341cf800704f60b8c17882ef231a054c1388f6c84ef0134003839f0066020c078827b05e20acc248919102a60f3495381190a1a14243b591cb0f8e0a6c1a890bf04ee14b48f1946b081a3b948b54491873e02341788491077a0f348c7899d22cd1246178800701060e7c02682b30a7e03c496d92a7032a054c13c8f64809b09ec178804d22ba09e42038f46809b0134203839f04f6001c17182f105de0d868a7809382a60f344c8404d84f6013413c8f44809b001c1cf804d02a6158a026c49106c2061c29e8083000e0e7c01980f105664c6c2c685cf0f8e2824181803301e2082402680928b1b03c433890790231024e4d58f38809b0134061946f01265c4c84387408ac709e479f4491800e0e7c04182b304f23cfc7b58f4286c30d842d384908ac3105491544918a7a020c3028007073e0824159930d1092281c3b58771077a0f3c3c988890aae5124338938322990d860418605000e0e7c01982b3065a281c97283c3070a0ff41b08d8f1b5a51ac6d5447588ea5b8a1b0c53d0c0a00cc104930d12f6212450392e50d9e1b243b5876f0ee20f3c2e287c70a2622248c58659289253fc3448561111e1f4c3f08360873f158c1cf808d091b101c7f1439f8ac6001c041808d05e212341cf82b30a7a1b4c4bd893d0072061c6fe804d07fa5e1472e448d8ac6023413d82f105de1244649848d04ee37da248c563011a0bc42488277080e3842248c56301060acc302853d0da61244442862c8923158c0468007104609dc20383fd1c0a03d4736849123e6381a2b1c083011a09ec00382f11d823a5c2c68e610ac625ec42486d50ed63ae4411827727ca03d4736849123e63aba2c6c2f104f60234760800701063a5c15983511eae462c70787cd009a1dc442481870f925e147544563832a09dc70745378082219a246c6d3010625ec0034039807206547e5439f800e020c15982791c223f5c7f34083811a0b8c04182f104f6399c2c6800705de0acc6ff8e6b1921020e17180830a6e15341de83cd2de23e92041c00700660b8c17880950b1a14f429b854d05660cb41cb87fb106e0e7c41580830ada433c0a9848d0ce2166a041cd951b2e00cc29e83970ff620dc3fa91cb0afa432c02b839d28a6178c287856308065a3443386cf0d9253fc42f8153261a1224429808303e213fa415c00705c60bc404a80330b1a14f41cb87f510460e7ca3f91cb0a6e0acc369906d10ce19c4287882b28a6436c2038f1907fa100c86c90df0f9e5192415c2b3000e0b8c17880950b1a1b4c83686710a6e173e2a689ae873f14dc78382e305e2025400380330b1a14f41cb87ff0ee60acc2e78153261a226c96c88c301da20ac22b82e305e20254003858d0a7a0e5c3fa91cb05661b4c0cc819510ce143c2ff82791e3a3c8478c8443073e134476c45cf85c6001c2e78e75032a3c7a73ac2e3219d39b624d80f48b9f001c019858d0a6e15f417182f1012a0acc19685cf209d20ae7f4858c8b9f14f44c283970ffe1dcc8fc86d320da219c329941b0a2220ac44792a50b9d163613d82e30b1a43d2300d4870b35163617182f1012a150c003808d04f60b8c73a82b31fd64c3229bc2e305e20254046827b000e0acc2c690ff1cea14dc1e788870fea1ffc3fd91d10ee6219441b90f50cf2054c986889b0c5641b42478f0d257a002c288827704ce42aa2c6c2e305e21634823808d000e0bbc15986011ce600cc73684071e4539b604a86d30a7a082c02689c70146030c0c389cd29f243b2300c2e305e21634823808d04f6001c17782b30c0237fc735c04d00820254369853d04160ff473580a30186061c4e694f91cd927360d980a309365194bc78527139918061e782e305e2025400382b30b1a1b4c8368679216d163617182f1012a023413d8007056643546cb90d31cce365485a90cf079e00cc29e83970ff620dc43286cf0cf2054c986862b091e143c30093d30b1a400442550b5800e02341718e6705e2025486982b3079e41b433c90cea08f411c827c2e304f643547f4c4071fd1411e15982e3000e09ec04682f1012a42d482382791bfd411e17182f1012a09ec00382b321a2411c82790faa1a30b8c13d90f5216f101c78f504f880e413a85ad0f921fe39cc879853d03324c32827c2791e41411e36a867902a618a496282dc9e3f09e478f4feb84f23c327f4c2791e2d3f9e1388e629fc709e47014f6986a2026c8d34197832e06640ca8f68832f3d140cb91549ed703c4a3a4f0da1aa06547924b1f963e3032783c54d0ada47223adc75b1e7d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20246c9803504ea37d2404c3ff1ba6212469d80351bea20ac6e3861910121e848ff80bb04a236a2415c8491a7620ac01a8df500da52f420a8d8d0036530484a8df28e8f5cb407987469093023c415c035021637d23a1c0352e611aa629f8396806b00d46c184072e4900d641586a9006a0f346f340358e8600d230cc4ed09d6015c1e1839c806b1aa401a8541234652b41238251056636346d482731b724b5415e83fd013202546e988f1062a1862354cd3b0d5220ae2038d588d53011400b83fd1ba6028c3f184031bde5ff44e68db90132377496a879710465cb2149c2930d524f02285d5770a1514d61ed842a8a1714d436f832d03f60e3c38c894910561e0419497bf0a1520ae945832d273e20640fd97f106662fdc36b8c9703620bdc1808611056227fc0bb89448a6b0cb40fd838f0e2e1c6439388190f4e5fc400b804904e24f24924894913ee1e04afa816702f22fdc29a8341066e28a45938b2516462c743a88afa8a6b333429a8335152e311465c8cbf070e25e229aca3916a22c2c5a5853516a91fa69f282570f991f4e4ec96e08f9b271ca6145ab880e40a2007d26d0b56003cb3547c984e6566c0db476f9d360f2c74e475980fa07d442788510eee46e40b181cf0b9d1c8e38792a48dbb1ad49bb457b97d615ec4f9429f8dba0a7a36fc723048a094c85246dd8dbe09141298f008db71b7436d86df080e1c8e830824d1ffd1b7e777824d1db51b7647c8407053d1b6e12282531e02101c85246cf821609fa2f7d3df08725ada107c20f2e6d0c2e6778c0d181229540fc830b17f2131c367925086171b6c6778a5503f230342d8830b016217bc8038e708bdf302c677884d10e6212c91c88530d5a29540fc8c0909ce1b7436f926500320ddc2f78be12876194c32a8c0317de56d4114888317991b7e25c84bd1302301236ec6ad181219cc1028bcc8db729546058c09181a33bc2d884e70a4a4eb49e9884b109a21cc3678bf907061ab41bc86df0dba19cc80046cf92ba25645e646c9851a187c08782fe861730345e68c0919de172c1858a548cdf58844f24659ad06008cc0545e3940a09ba2e7c1f5269916461e597ba8aeb15dc2ba458f857e0b0404c458d92921d322b1c1ef2b95148e291858d10b2158c13982750d2e19c4923858f0bfe105c9f28ef10a5a417c4d9458f8a461a5c41791b08b1b1a6417289d329661ae417280ff0f4a41c4a598a932279148e17280ff0f4a0e242918317071626d43e7950506ca0d8c39281eb083e15a22b1d2a906920e2408389d48a674e5c98090348a4726d48d8450b808e543a248d20f0851100633093de87ef07d429143b9882a44ea1cfd4851fb10856299836104290b8e2a5979d0dde0b8a17fc2ff000e0bea1b0c00726390bc650b83bf079a3a2a144c2891c360d841788fc7080e545c7654361873e0bc41b08fc6873f3e2c7bc839f0772269c7e243b9851255dc70d439f877a0e7c7e283b91f7a0a2470d9361008a3b2c1788fc7060a10047df43b9877e3f021cfc3cb1f810a261788fc71fa20a2413c8f7885130e7c1098071051226947e0439f842601c47e083cd134a09449d78fad0ade489c2b7839f062a08f21cfc21326310d8613c8fd085e30bc47e2827b1ef20bf470d830f8f621e7c3fe888685fb042c04742f1aaee09ec7bc854704fa415405d8fad1c3609448d1879f0eb2441470d8f8b0b1e3f02171c7e92cd614c215ac2c9056a0b2c7ba42c79e621b6a13bc33f2b3d082e26182fc840b0e1c33741d9a4be5ed481141978abe42b20c7c9c720c101be1ed806e83135b7413f41158cf60262088c655156d0376a3e83cb274502ce2d7979c8127078c0bc89ca811b1b9437588e280b30c3c7c4404d9196529201ccad316ba01ec5204033871227da009c0390066001c95c80132f2e491c2a6930f009a383c74b84051d72016476090bd0a864f74b12955b05e24b747574059809a001c98797971c1e10140418eb8809b001c92392b9002a013434b96c50106489c96b8beb0ada426ca9293c706990136138804d012600e4923836100b2054c87a8cd523223d5c85d4059800e09c4026803900664ae40178059012a42fc8c883cd011901362c8804d0716153400392b9002a1e949238465069216843e796c529520ee202cc2710072024c2c88007248e00cc95c802f00265e5c02c909d2176453c1028055012e0b64a50919b0f1603ccb12955b230901662a1861f261a239416c914921ca01647a04093800e4c3c01c8033257200bcbcb8f6323ba054c8e382711e220234792804d1ee2150c16c930c809b001c95c8015009a53b4bb8892a811b03c415f811511c21dac285850d12690166b12955a8073001c95c8011248e00e49978f928073001c98792472f2e4ae400a80130022153402c8ed704be0bc47e68405233a3f9401c8fce8107153400380b28067491c0198059248e00cc00397971dae3f1c0cd8fe5261e389c95c8015002600442c88f9301063f3c8ce8fcc8107097c1e180399f9a5e44b128fe12a760fdcaad8371082e3f6c4e9898d136a0abc7d44033800e4ae40179797248e4c3c0198039051a020c30f80dd0126023206ec2c7032a47742484083800e5e5c04180072f2e065c2a680b384161a5c96b87230f9e45ca046d2d11d2d00e6003979700723c340039797032e0134041d15d032a) (ReplayFast.packedGroup 6 0x209c6a883bf041a34f400084e909d611246a7843108661434267c005072d10d61068d3d04ca18646a092ab1a3907360e684890a125d7c41943d9841a34f49228000825735441e583cd1aaa04ac68e43b5841a34f41d9c44900010e8e1068d3d053f112c000421b8c0e03dc21a420d843635341d18d53041a100c6ab420d841a0a7c6aa420d843635342d7820d0fea208cb968d4f1aa21fec41b84eb09ce0f2c07c84891a96054c20a94bd1a3a0fcc00d83d708720ed214fc20d1aa21fec41b84eb09ce0a7a106c21b1a9a0e8c6a9804109d6139c2018d57041a20dc6a883051aaa0a7e1d98489017605546a3420d843635341d18d530806355c2d780010a9e1e74ba282130a8e51441de94612c3a02ec10683c7053e56b21e3c5af1cd25e1a1d9c3cd077e34740958d4a8747010400084451a9e3544b9688270ff60c146aa82e31aae14fca2c839707463472182c3cb24d5086e020800107fa355c1fd8d5305c611146aa8d4f1aa20f2c29c92f92e5904ae1828d4d07fa0f646ab4117878203e607c94be817b2a742818724807713ac2738153078e5cbc01ac4ed09d65ca2000c001007604ac08b8279076602f4201803507f6374201ac03b006a13a427388f1030e36dc36a82d7099e20aca5640bd800202f40958279076600d46d882d72d560f3401d821b1bbd0ece01d81d39afa100c6c041178002115205ec1d3002e000401d80bd1bda34d408b8d6b07fa373405188f1035206bc0908566822f00ec0008ded006a01041fe8dcd01463f0c6e081171bd20f6c06f8d8904ca472c3fa8889141502f60e980bd0076086e2018de4817b00ec01a84031a7209e46c08043017a55dc6f841d3800204ae10d803b1aae100c6a94001800200d409583b31a6600dc30a8d6903a61664b9d8a0b1baa1fd424d91cb247a186420a8dbe8b330ef41e183cf1b7e16646f04615807637941fe93711b95151601b80411a3d0f161de83cd077e34dc69684150ada128c4e243b3806a04ac0008545076634bc9b88d1f008202f469b83c5077a0efc6968599882a467425184250a0a13d21e2c035008202f469b84eb09ce282cb9d87fb1a6220dca3284870cfa589469443b3806a00dcaae83cd07661fd4b9d91cb0c320f142cc8d652946359a2ccd3711b91151601a803b0a8a00dc1e683b307fa5cecba1454580760ff469c451d84f234821e2cdbb26e2358a0e6c4ed09d6139c1df8489106620dc8e587fb039904ae0008ea10255074e01d8de507fa372a095c03b03a637940008017008a00d40958d6900825cec1fe8dd5078a372a095c045036a09e4a4f812b2e4e35ea0e9c001008a00d428e81b504f2527c095947105660f6c1eb96ab1aee074c6bf451d8a3a00ec6b7854507fa35922a2c001002e01143f189cd08a5147601a8001002e011401d810f00825cec05e808b07b637c46ec83fd1b9e0f164e687e28003086c01a80011a7a01046a880bd1aaa0eccabb8d1c876713ac273955d02a60f34a6e400184360004b9f43a3877e0c146a54001843600d421680012e72209c3fd8d512aba023c68e421b880e086a132c4ed09d60e8a0e9c4eb09ce0f140e9421b843600ec01a803d1bca02f41ff8df11ba20ecc6e2830504ca34e46ed83cd2e750ece01d8035077e234c3fa91cb0c320d0e0478d3884cb13b427483050ada105469c83b3079a08c621c8cd8843700ec203803d043637146f283bd007600d405e88d31be21fd41ed91cb0c3234e210dc03b07aa086c2038df0843700d401e803b017a080e2038de483af101c6ed4001877a13b42758d4f2e765ce40008037104a347440183d7073a352a0e9c6791cb2519a0e6d51d073902f627584e70179071e2a188d3242e1fdc287886883374d249fa403b84f600ea08bc3c1116503e610d9466817b0f2c72388d28077042c13e803504ea00ec6a197451a920b5c42484271aa21e5c40696ab0b520efc6a684151a9500ee01a819b0c2a00ec05d8daf1b420b44b5583cd07960efc1ff8d2b1b6636ac1828dac807700d413e819b0216185416b803b017a109c21580bb060203e41ff8da51aca19f408b40f98a06141416b85af2a7610540db80f9213e358a07cc4e909d606545c488af171502f601a819b021618541ff82d709d210ac05d8d691b96332c26f8301032a2e2a01dc21d0f2e208c01d97392e7900ee087821d0f3e20e43fe82d704ea042c27584e72d56557401d83cb077e122c33885991a6e45f46e1403b843a1e5c41197390f3a1f7c432879f0ffa474416b803b0a8a071c0e981d72d5655741e58485128e39bc3148511039a025c93980f906f2056c65280bc839b042c28e8d9081f3474401d82030e2207340e381d303ae025c132927306f202f407487610eba03e491c8741051608c412283428c2b042c27584e71aea02ec6bd8d73059a19f408b8d5b0c2a121c1e6808f1a41185641988232e72111c6bc411789d6139c0ca815509164c8c08b419b84fa00d430a8867108e21640cd83fb1a99219e6a983ff1b991856085827d006a109c05d841510ce35f430a8dc12d5622261df8dde90cf211c42c819b2e8a352c16b96ab077e3542423c84710b310146a4484789d2139c36a84cf108e1e8442484051a7d212616b94ac90571e8442347438782519a01ac0351bea1d0cb954809884a2a7428183b68e8720243a18d829013)) (q (ReplayFast.packedGroup 6 0x74e00480051a6e34b41ea81cd800a03e4000801704ca34dc696856d00d64674aa68d2f07fa34e40eb9545042101ae00d806a814300240e683bd079a074c05082651a6d028600280f900020994696839b0036028c050944f1a5e34948fb85a9235e203c3ef8d2687370014696856d002e00042a580f9009601ac8ce944f23760d7cbcd841d21ed01ae00b932500d6007402581a9035e5fea132c9bd01f1074e07c804b000a36f49b08d30839b00ec0cdc4eb09ce5374a28411789d6139c01a848880770024002800109d6139c1018d7f1aee35e41ea856d0076348401b83cd006a121c33892b30896074a01ac4e909d620cc41b88230ff610c428683968013002401a803b800a080c6bb83d722f900d601a82b328d100d600480f900964b2404440098796000401a8d3104063484a2887f51046086c0048d26806b0f2c29c80f909d6139c01b83970fea1fec4118837091205644d08279000213a42758d791ae610cc10d80ed1ae2540c2cc94f2800b0e64002819b022e1dbc01a91cb0fea00ec69888871bb100ee1d981170a8a066c1cc876f006a472c3fa83970a7237846b6803b1a6d045e0cd80050002045c0e68dd9089235b20e6c74323961fd40e683bf000a03e4132827928a235e2132c1cd077e1d0c8e587f5100a20dc08b800109d6139c2249451090e356c33f95191ac1073608b8005000237542248d68822f066c0e681171bc107360cd800109da13ac27383bf022e09946bf95191b4e05540e64265822e0efc0cd80f928a21fd48e582652a2e362a0ebce690dc627420cdc0010336183c1cd81d70687005c35882110a3e15ac4f685d50dc61c92108c6b10a964acc298835a83af0e6c0eb834303ae3794108819a8737066c0eb83db0216379469c8211876600ec6b7419b83ae00140cd41d7800a03e40eb821107b6100c0458dd68423075c07c83db01be001400084450a7e100c14f8ddf1b1201041df86a504c9075e29f840303ae001400082110a8a0e5c3fa91cb0c3234c42228d34853f08440008d67088a35aa108c001089611246eb420384f203e20ebc3c3077e34ca0cdc0f904fa376a095d3d91ab900268d785992a05001627684e909d604ac1df819b086610c40028008833713b42758825104e200c3fd839b073a1424a8e412b83361fd48e5812a833713a4275819b2e5a086c2198431000a14341cb83bd078603e40008d691a66366402591fd05da4b24108419b904a200c095c61904ca1d0c07c8d331b0e37841ed80de81f304ac14f80f9078a066c0eb8d692e5a045c4128de11006186413284071a66361c6f283db0acd075e0cd80f9078a04ac01e84ed09d213ac1df81d7086610c4004c0090a1a1a941ce41d781f20f141df812b007a13b42758825104e200c3fd94c90735066e07c83c500020f1c222829f1ace375401d8117077e34c46ec83db076903e6000819b078e03e428284450a0604ac20a84a3153a13d41db810b03ae03e40cd8415078e2a742818505094613d41db810b0256080c07c819b082a0f1c54e85030a0a128c27a83b702160a7c09583d901f2066c20a83c7153a140c28284a309ea0edc2b8810b077a199c0959735080e34e21e2cdbf078a04ac1da810b080e37121dac0f9078e140c095920f07690f160cd83bd078e03e428283cb078a10d46e1812b0002101c24dc2e31b890f662038d6e878f04ac14f83c7080a35aa1e3c6d9033603e400083c70c2a16bc2ea83d91bd2045c6e08415227622bca6643d9880a04aa1e3c19b0002185400b83c683371d04095819b07fe101c6e880f90002042c26f82e30e060ed20cdc12b07fe372a07cc0f90be6134c09540f98256126c05c84070be60a7c00084eb09ce005c1ec8ab308560ef408583a509e635bc6e283eb01f237c42a5819a8e070f2c6e7449b8be6139c523812b09ce17cc20384ed175e24ec2758bb30e060a7c01e80b5085613cc1de810b074a126c6b78ddb1b8a1d1c07c80571be20f6c69c43d989da139c1ec470388561b6608586148be70a7c0de87f7021600043fb86ef0a9e16fc25c812b0c3e1c4438584e90e06139c26c8ce71a1e0ffc36c88a710f6342ca3085f30796372a3fbc4290fee136409584e909ce339c1ff84071ba210546e283bf1bc91fde14f812b09b233ec2038d6f1b8a138c67d84e709d213ac67f83bd0972000430f870b0e06343c22291f72ece1b6407c8cbb1a1a58145a347df904e086a14fc29f0002112c3a0c12b07fe10146e644f382560ffc203810b1ba10a7e14f84f30c2910de4578719086d1ba6234881508d513ce14f8001089200042d785d50a9e13a427584e72eb602ec37192c1002e105c27986e90f4e33fa374d7f7012117562a786e90ba918560958407080a37b22ccc00109da13a427584e708961124a1791f719fe33e42118cdc89a713a42738bb501722aea1e3c54b0b5e0f1ca30869309a61b8c4ee45678ade5a4221bc7170bdd10d620a806310110f665d780b915590ed627484d1174a02e455243a3884613541fa420d85aa42c201ad467006a34da095c20d1a7a000427484351a960ed46a7812b07460bd41768d3f1a8a5404a2843a3886a352c1d1812b076a353c1068d3d000213b427484eb07b234fca2887f5101a208c21b843108663514288800b2a0623a41f4942f23ee353420a8cf8886b10d48e587f5100a) (q (ReplayFast.packedGroup 6 0x1dcc3fd84cf023111e613f80512f0511b622b847908da1c7439085bd04e642047678e3d0c0111be30a91f6844f11bc13c855304da0eb421b8423021613dc22b83bd0e7e4adc3d38445237647dcbd7834d044e596c338802f0f9a1e2c24388370ff60c1223cc85527960fd4b6d97b703d511be00387a684db11bc0a186151e9e5d9c13697a308f109b630a8437084609b41fa8f4f2ece5d2c4a483dc8c030ef424488370ff61804ba596808c03133c953426d8c2a005c30086490f3211a4390871d0dd2112c26f846f021616f431583db08d21c7408587210b7a005c136835f04e60142315c2b3077a0f74a8d8619ad563bc2300c6152ece4f1c3004615888a4ada237c46b08de1114508460f8e3a1c847a54601869a1e9a23cd74b07b910de2688436879307dc23c87310a02213c41695d10eee194c99683c92afd17ce92b89dc88e72d142398b528bab5c74b9145ad82a2054c89344e7a03a139c60f40098566002420545a986020bfc081831705611666728958b064d15c616a82d70131159e2d885008ac30acc473454793ba15c41ee43c196a63414bf38d18873b001c95c42fda45e05e441a42e39632172c58d40df96422ca432d8b4280b307e431f405781be015c7dc82fd1c3201642a38f771f660f3417185a880b33edc29c80591d92015c7dc82fd1c32221c3ff87a104f63ddc12a952a80b316b402bc0591c32015c7db84071d9215842cc405781be0ff47d884071d92028cbc880591c3209e47bb805708563ecc28183cd2d560e742054057880e3b2406f82791eee0ff47d880a32f2255a402c974d1c320ef41ea86a92d563ebc3fa840b00ae472c2a589d10c01016606f84071d9201647db83db011501662038ec9008a4a442038ec90afa16fc2b3827900b104ae3e2812a86870d0c31a954481bf037c76484051f69037e13e85d480b33edc02296ff01be3ebc1e080588bab3ed42018fb88b5b09f47dc45a988165aaa2ccc2791eed159e1de8fb90ace01667bb80592601159e20382791d9115861e780370b5a1aa22a3c27b04f23ee42038ec88a8b07ec9de45318456220c3878312800b1a348eb80048a3b00f401b80431bf10f9629783e48a23210c5f5450f8dca1bac392450d9086488a284c1ef067e577a163c72b0a12224c1638683114e1c3cab745098e5621e4452976c89e719e401f82db1da220043ce850f10ca18aa276c1f903e22b72275cb4d167d0ee6ab483b889d34694af344e7898e3062269d12b0806449a24dc6d310e25c7a245c44d13ca3e7221ad4890dfd10ce1a2866c886306bc0d484f5002e02fc50a43fba3ae15821fbc3cd07963af21f4d6f31c550f6602e842087731c9435d9648821b043417f401d8772467420a8011003a050c21284a30a0a5fea1e3cfa11f510f16060805081b7106406d43bf8ff2534a1dac1f90e6201ec24183412d164fb464d8713039e07249f042a780460a9c13743b3a4b2388a1cec54b13ba1672157c3f90f150a4e271861103f61ce41c7977105ce3284157400180020a4a102c00104090e6e00083f685df0004177430f80023912181c00120010b760009044853f000491b426580021e32118c00123b5087e000977c84370004a1d421180022172101c0010ea9074e000874e839b00043b4419b80021c52095c00110c5045e000886081f3000442f40a18002216a035c05f279900ee80195dc806b42e4727400986ce237a002c54b13c60d6a000c00500120f542b680010a961672004c035040600246f0830f1af500d60048d33006a001600480051b7d0026004804100d60f3427584e702a6122441b87fb072e14fc01d80f904f209f46c0406b807601ac28e80f880770284035803b0012000427584e70a8e04ac69b83d50a96045c69481552f1a002c6918671043e5d242454117822e04ae00483cd02a6066a08bc0a100d600ec0008d3707aa261a050c06b0012010418280a10ffe054c0aa87a11a52045c69092d51a55045e07c951f00010286004804109d6139c1e594dd060901ae07c83470077001401d8d2d00d60f2cabb8dc280d70014004806b1aee51443ff87a125aa36aa035c005007634b40048041000213ac27395191b56368c0aa82cb091220ec41b87730ff60b7418283971b82370c29f849a8077001400480f9079a054c0cd82791aed002600080090892002400084450076042c6b784031ad500ee01d8d1f079a00146b18009085a13b427580a100d6335a050c03b1a3e0f3400484ed09d208c40028d63001210b4035c4151aca0fec14f403b800a358c01ac34701f1002600280f90012358c1a380091ace00146b184eb09ce151468f803b079a35b401a83d512fa121a01dc0091a3e15146b383cb022e00ec0ac8d608077000427484eb110e1fd48e188230866086c0768d5f29e60c0c18a812a8017152c4d74009800200242a580a1039a05641e6803b000a13ac27394510fea1fec4068823106e121c338800b135e36f2005c00501f213b427484eb086610c400580ed0a2217fc1f481d31b4636942b683d500d646720e9c0f900020bccb0b84f125cd002605081cd02b20f3401d800901f2012c00084ed09d213ac6ec8da705e6112ca2887b30fea203441184330862086c00580ed0a22366cb0b83e92a0647ecb878dce839b002400281d3039a370c1eb8264839b074c00483db0399) (ReplayFast.packedGroup 6 0xa440d781a9128a10c41ee83b889d7005c02588be877306d4a12842a85230a4438580bf036a1a643489425002e10ac08585970b2a0ee401a4291809602fc00b870b0d2206d4a12842b07aa57d40858697235216542cb83bd0d3215f413c81af03522514058810f065a049c650844d142a283c21483b9004a1f7425283bf143a04b41b989cb0d7a175c27582911b3a2ec4388d6672cca01eca6b8b1689d7249c273835509d601ec460470b817e005c0d481af00960e2c8f8837303d6048400b804b094a1242381c4292dae10aa374ce0b080e3ae236cc2710601114650d84508d8326a417f46b1817609fa29cc53f0a7243fa354c6a901320a241608fa68d531aa486982d901291aa615f90cc8d4b337c65b800288ff07e423f469d86725602333c6c11e9519961bd891e876b161c1da409383b6024a324c72f2595050e0a1932a8b23094c2c8463f83c23eea0b9c1e102e518be01d8f9a8c57005c7cc44ada3ae12b2220c6650881185642182928c07153495746019786292c5df92ed109620f45d0928317710ebe29083ae8be3478470e45eb802e27c22eac79121d116ee4ef87248b7309548bb45b583c61a72181c5f10605130e0fc970c8823130c20842a58dbe23e20bac54b22e505ce0ba817283d307a415245b385662f722d2d07322e1167e02b859f04a609347b9459f9f0209147c84551ae660bfa29ac1dd03ce5b82295c27d22b11416604902714aa2d8c4d1939117990a56491829510ea02c491c935104fd03b65ec8a6101da2dbc2828c2b0b46309a076c0ed1122308a282c0ed26ba308a076cc2714c203b45b7890d17b113f635b84d711dd13d625e84fc81db03b46158c2714c22f640fc892489a7131cb2640ed89ee03b4267d7f1108617b4271811d084a0d32076c97510861ce46138a6124462f640768c1d0ea22ffa0e4c72d2cfd057e427884d0eee48cc0af81c9033d12de5798af50b0a2bb2243d6b9167512060408a3688f31754b908be088df1894540446d8c3e1cac2be83030c9a1a6a212d7710cd90f9628f91d7096d0ede20a842509462a74282850309ea0eda06ec53901b900c601892ec87b316d42dc89d2841f18cc10743c78de65e9a1e1c661002e57d4031802c8303578c2f485eb03010eb62a689dd0b350eae07882bf29410e8e24087592b610d7e39881df03c656bca1480b105b20afc16a82e085a34f943e683d10f150b36af885cb28250ae68f185bb300d09b618091390d4239da133c2892cd20b3c15c900c84c3018c1ec42279d462a2204dc6a120e9003e1e691d2800b084c7258251065a4ecc00b8227001e098415982b71cce026c00242618a9626c4bc6400f8a9615bc905852b001e2742113c2510426392c19693b30ade3a64168822713625a42113c227136216843388e971d32010c73784030c063a4c2238e8e844f3a64021828904c23a5c11385a12b4619c47378403080e0ff43018e931c063a34a328e8e84c315bc2a4859d044f0ef44fe40058ade152c00b861106b60194196974b0b3a1a3434989d1000a1b0482683e4813715bc2a580170c220d6c2d2832d04261c8411f85b5265e16cc026852f1cb600447468e911d1e0d3c9ac809b04fe099c3d987b705121dc4167803f289506ce1098e4b0c5e39e209fc26f0d9d04662fb88811fe903b64ac941c810b1c6438e8721279227aa01dc2cd0596026200ec63b0075000e0428003003a44ac13e8f2f1fde0ffc88d84dd28c1007600e8e810b7e0ff420196032236449c05187e30746022a042c017003a3a0429a9249085610a48949117021614e4895960307fa100c022911b224e106405187e326e206b40d98ff9030e015c88589d506be0dcc0a38f4901da430c15f92da803b02148948119027e09f48958017044e0f0c88a856d04c200749034261823209f42694227810a44a408c8279027e000c13e912b20460ff420182610856446c893859f2c16140c05197910ad61c9209fc0852252046413c902300e2000c1de813f2256089c49c92af04c30464042912907fa100c88d9127014655a49b8979100ae27444fe912c844f0ef4a18413f84fa0466b01810b010a44a4b0180032f1a41f403881191272408c1308797239656fc88a83c328ee53ea08cd213023102162be8085077a089c038960304f22fd4a184085810a089c90a4085844e44ac09f907d0afa01c48118bf50f6202141fe911500da446a113c27b204604fc83e810b0f621e5c8e58551223601b488a9477241104fe09f912b0433042c880413f879e093c09f8f2f04f250c209fc0b12425046613d912a817b108c05e406980d24cba075c4370846042c27b8457077a09b41d683ab044e03ac33896890e7619043198017088a112c09f83d7237647dc7148eeb1e561d4c23c83c72a9208640208118878f5a04243846f1066208c1e3846d289a387a23cd68108f250345064479851211be02094da88db00dc267446785660d3209fca9d27965b6cbc7846681d709b41eb92b7089611bc3d38753088a1cfc113810b075a108c8dd8017075610dc27b8457077a58541a682b30c920b9c1ad846d027e03acb2d847904e6046421ac04313810466b408119086a5aac1be8153206110d610c96ab086a063c8bb8e128233046410c8489099f20dc3fd8396843323d44f041198232122487588f504320df208cc83b106e)))) (q (q (ReplayFast.packedGroup 6 0x1cf44e4429f8fd24482132c0452b6d06668cd97e102aa05641d9416f87120d9a0afc0cd0bba016209bc1fb0965009e0138c2102de03b409b848315e504de57980271842057c6148137239a213c449877702de03b43968a5f2cee2fa48ec8bfd120e2fcc32a88b90672133c3648684826f2db40b780ed004e30840af8c290e5a297c0fd8af3090604dc5f4812702c2124c42787d7112606645fe838304ca2fcc48483450e322f5c06589670162543c0db832902ce08fc93d93c71829099624186552ba60ce455b828d0c3e0bfa0ccc13717d2049c0b08027184205bc0768af30906057c614872d14be27fc5eb80b1178904de0138c2102de03b4579848303f6057c6148a5f03f225bc312833f03322ff40bb8161092657a409b91ef0bce256c42787070ca2193c5f98c150fa200640a285c50b9a07ac3c9835f29390666579816f01da0cfc0af8c290c4a009c61083772bd105be0af8c2914be009c61081f9039221448dc816f16da02e452f980317ad05be52f8027184207e40af8c29039221448dc884b102e215c396873d2e1607ec5f48af32eb254d45f9832d17ae0e149d281330196073460497ed02ce02c40dd81b709b2043c2238c1b12c64dbc60a8c0f2f5e58620afc02702de057c46b842a82df009c0af863b002e05bc47d842a82df4a2405d836882bf2bcc013842b004e03b4610815f17d2007c5f98a5f0906579c425881702de30549d393c72dae306c1cc83e1181d05be0af94c714be009c61080ed23da07e44b1957502de187c900415f94be009c61080ed0906579c0b081f90566191c132832d000e10ac1de84290176522482984e309ae2db460d80b9246a057c0878199236e0c2417f8c1523ea0c5c5f94265804e308407684830006297c0138c2101da120caf3884d246605840fc813b16da13f405c8c1b09d205ac0a8819e804f4adc26f8b6d03fe297c3d38bd70196009cbf5834917d22bcc5f9935d18520decb4484b909a209940b58c1a804f0a7c5f487a7004e30a426e80bb0239009e14f8be92eaa2fcc5eb80272cea306a013c0ed0e521954579813314be032c1c381f102d61aac1cd80271812108c607429f856607fc579888d17d2044c6148a5f03e203b4a6387290c4a1e24a478c1b086e30520ccc16f000e2db40f7810f01da11f409a832d0332062c1a28bf314be0a7c614864705fe0a3423a935d18410a7e1c281ef0e5223fc10180cb17ad08561f78428841b197430e41c387ce1ce4379417b95ba2cbc1bc8b5281f705a4356829e812731fc63d8b83140231da029c04925263e5c945808900be01742ae8361000e00cc1c4851900a602543d288cb0fa60ab407d849e80a73e5c2ae8049073a0d8428c8517000e4a4c13882790126101c0294093851a0e241c58033042a02240298f651e0a3d1c7898f6f0b4e08340bd834d278e563c38e8721236e0db418381c301260e82183d28b0a0e3b5424f417b9e263d1c1a88f650066059c1c5928b1292578cac983c3069205ec18392b72a7614b2183c565060e181c575822b15f9181e30386e7061e312a303c47703ee312416e8a9a8acb32ac58e847719591576047855d07b61a822aec08f252609e402983db0aca181c2ae84071e6d181e2038f648acb101c7b7455d8cfe03b412684071e09144e4888bca87430e8430384071eb90e861048513080e209c7b28f4d2a523d72106c55f0aba424a029c08f041a419402982791ee20e8476a8405232d0e861ed9199041a41940039137074242a4126862e87430834949906480a71bb41069065252642a48c8809900823e5c8b5856500920224029928b077a0c1406e87f5226e472c1b08033074214647ea420d8dd2083489b46ed87b64662374c32d07b6466435286a104a603b2106c213041a545c85483db2332092410983bd0dd20264a4482d52f9d1ba61ed91990492084c1de948905664ba405f820d87b6466410690a920ca09241de9300841b0f6c8cc83bd1ee24194955809928a21ffc3d0820d22b918be35285638d4203b22b0d06920cd142615986ec8137187c33e809a89d71a8454444e7a3723fd2270c4cd0f0d103ebff8ff487c30f8420744cf8672158a259d277017e4ef223ad3bb282211d222dc37b04210c4e12b824f06250aee31782ba88633bcc77442178f361a8a0b0c4b902c20674bf8829103f61ce427080bb0ec61be435a863b042e133c47590b883730a443d3419d89724adc0b0819d098e12e4273817912ca2f9c0dc832d15e20cfc40c80ec87730cfc07641b982f207ec0dc83b9130202fc7f8827d22210ee60bc896517ce0ddc4c0975d17f5067625c92b702c2139c25c819d052307ec0bc8981017e06e20cec17912ca2fb40fd960713020e3c0dc8ca104f209cc38b94cb096611242b0416182c21af422d416187720a4435e84b926f2297405c8af109fa2f9c284942f17f60dd427e8be70d6e142425984eb01da0cfc0b38113244229740ce87830eee05842188c068a1313f45f386b70fe62bc421c8c13026a03b437485ed10621df428446e9885a10e4a0d8c128d7b12e495b44eb8d6e1fca218c10b0ec50ee6148935d16d50a4625c84c927361adc3b1829102162d8a148c4f70e6d0846396877f27d106d64498210835f458467b41a9a4b21ba205fc1b5256e0a448f881a9035e02fc0258429002e0dcc27581ea8523) (ReplayFast.packedGroup 6 0x2cba0b9c003173611641f28561066a0d0465741598126152c2cd80212502077492d89b50ad6583484d87a703be005c3e781590046110c0ba85a10216002c214928d014a09fc922844e82b3024c3e7854b2c1a002c48a8428821b172c2639304816725541f28adc812700842be810d0f4e02cc049815915e22c949be8a35169e2c1c19785df06da220c31e923916a621d4395921e82b3024c05980210f4e04340ac8335067608ba0acc0210f4e1904198409380421e9c215837d01661a4c010838f03be076c0f687a71032005c086868d0c3e15f40b9864103d2475c9d083b3099e009c1b481590125133e19a833b06be31fa1b4d819123a538443f8369099e057c5e740938a5e0cd419d80928a5f6064b4540598bbe032c02c44b5a48a09e471044a7804224e4125924504f23bf21f2ca21137e2b7a1bec021002e1a4c1be81e9004244021bec69300420e3c0ef81db0f4e2064346854b0afa147cad191d727420ecca16801706fa12e497843b38bd24132059c6410165083e5a9807b158d02ce01080030d260e3c0ee87a71032043493f868d0a96083c047859d016615b492d8479133e50b4010800315de152cb11808f07660decb67924504f23e8c499844520f5083e01088190216083c1f28057248a5f0c13f43e58d261a3401080170b2a07a48eb863b00060e3c0ed87a71032152c1f284b9096a2b6c0a983db00d10f960868021002e20643d38693071e076c085820f0c7607a434691d72742517c29784a707ca431489890b3057e0d447eb8c85185e54f453d43e58042005c40c87a70d260e3c0ed863b03d21a342a5844507ca13922dad6652cce535ca988f948a5f1284253c021220d12865ce8c8286fb19ac1be8a3715be2d5cbf18b3086fb40dca7041738d1a0084a16410d8d1a0084b09810d0b2a587c30889010c821a3401086930e0a1a3434980210a5e0e3c0ed93a0821b1a34010854b2f1a0ca40ee8693071d02f6176952281071d743b2923910fe24dc48e9418806b1cc434192ad09fd008601a802101064ada010c0350042261c34b80bb0a96166cb06856b021a05cc05e878a82e702ec8cd410d806a4adc4c383bd0042152c34b87cf006a108c139922b2c1a005c0ba844b12561114a06837c806b261c34b854b006a49140039521069a004400a838b265e4aecb0687cf01064b5ca54871d2136549201ac0bb00421284173803504fe56143c5403589420acc34b854b0b3600844c383bd017604342b6856b0f9e58341c584290b6a0d141738389293e51bc139836b02e6051c0f5841906fa111401a437dad560df2250c987021a1a5c05d854b069a0e2c95792d70b364aec3e794a90d721adc37289c30942113a010c0210e72261c323810d0d2e02ec2a592af069a166c95d87cf29521ae435b86e51386113c92384a195aa5f0c36e40218d2e4b5c01080070566261c1de80bb09425aacabd44a180420bcc22786972e9615b42b587cf0c6e24ac4c384a1253e05cc9fa81e101ea0daa250c977094e1732010c6972e96152c95795770b8a24ac4c383bd021a11142728f4f004212842e6c38b13b9008659685ed0972001c15980bb0c3202c4139899700422b642e5953d078117164958987077a1a5c05d832d0a96187c2be92b7084607fcabb844b088a134495780830f9e03ac96b83f305660d1430c80b104e6173407680270e5e60642fd887910fe224c3b2868316422a3c2e281f52715173601096ab0b9a0ff47fb8f7a8b9b0ff47bd933d208100869cb96ab2012475480d802120a107f60fe8a3a86b7177c92a94d724720f0443a91c483fb2b1c2418acc82e7005c2a5863706b615b42b5864727ea0e2c2f9410d82e6043434b84e325ad05ce34b854b0b3607ec08686970ade0d3409b8ca129da50844fd80bf2fa9043634b85a105e6043400386970a9655dc028859b02e6276a086c2f3021a07f4bb584df01d6403c082410d8d2e1f3c2a5960d07aa005c17982e708520c243dc84d9243610840f380d9021a25022e2c6550ca632d222ccb7b177a2e5c56e8895177d0d0e0fa80e08643177c39785fa80d302cc0858e870c3e15f400183d5282a39ec20183fd1c023a0c73e80a32ad25e444e884451cfe01a422c8321017a1c943758b2d0b9634245a285e71a090c86059810b282a380474383fd1cfa55a42018e8301465e444e8856b2e9501a6059810b000650547008e8708063a0c1fe8e7d088a39fcab480a32f220f5473d83bd0a96565c38c856b236a11ac0f081dd03ce01a4724898d06423992059c3431d0e100c1fe8e83016639f2281c3b72de902ce0598e870a0615762038e008a07152cab480a308565e4428189d113d115461a2927e89d30d142a844cf8196214c3b2941d02b203a21abc28f0fca0d5a24ec4c927cd124e065938c88eb04cc29844738caa0ce455b428183f20a049088d8481c3032c07043ef8dfa1c242fd43e1893a511cbd3933687672624239896d143d0e8635f84e487370c548024369947a29742658a6286bf0cb43d388190e7a0e3c0f6835f0e560da41b684cb07364bb49a98af9066a30b21cdca79066a289a1b6cb17066a31ea1b4cad3066a2e0a1afcb19066a31f20ebc10b202646a4801401d8e6a0074b4896930cbe075c34f401d802e0da400e40ad9086538a052c0a5015a1082184c1e326c9085e39e8216860f)) (q (ReplayFast.packedGroup 6 0x16240764215a23a198c005942a841b45a43e641e9953a128c1fa967d2f1e07ac00d80230b75078e05f87a683af01f414040f781ee26e20dfc57900c906765c68b1a83330c541c4838b200905d633a86770cf608c20b8d4632f720aa2094cef7080e420a06ac2192fc102ce83b842a80df01bc017910080df00bc08580b3129a49fc39e838f03b62e44005806f05760bfc0eb859703be20643d380170afa2a44936892108aa0c1c25c80d504be521413883b32aee067206ac3c70b7902ce00580b301aa20bca3140d5801601bc22940b3805e002c2cb85950e7a0e3c0ed806f002e4b0c1b8826b08a500be05d800b025246a42cb869106960d24037873d002e07a4059827f00260d8406a8453037e05d40178e3d05c500be06a80bb03d202cc13f839d002a04a4009806f005e0ef40058671002e14fc1cb87fb10ca05c42ff8f3b0b1e0254369862682e3165c48086f1076640ec0f3975081ab02ec0f480b304fe0e7400a81290b2e0d84109806f06920d2c00591a9065a005c2be820d12020ab4b1280d51e76163c86e809481ab078c06a8e3d15cd035606a87ad0f5e48e443c819902e231fc61f8f9f1635066661d8c8f03324bf206ac25904ba01ec587822b15f102ce05d834b0252002c03791a9069215f40589797190202cc0f180d515ce2c3c58c8af916360b8c76141e39516293c5438a7914ca29fc0b8822b0f764bf206ac34b06920cb40fa81e3004e2fb45f19819178e035491441e383ea01ec07287610eca1ebc43f825b033205c463f96a9187d066661d822b18f905c639591c5243e177461940b38252005c0b889012c4a002c037834906965e5c64080b101760e2422a84b923520ef42be8423076617a46ce81e303ce199ca3989452ea20aac81d80b11b3a527c0c38199016601ec58c8b172a7a2be2059ca85150e599c05941999d6a450c7e44171801601bc1a4834b02525e5c64080b1017607a41c48455097246a41de873d0ce215f410684232c02367495080c12aee110429385ff0972114c94281710332175c388969d2d564162106c5270e7a15a494241e9801604a400b83d9120201bc05d91a90b2e1a440f4402f805e0e7482a41e9871211543e4873d002e114c0b8866f08460eba094c34b069201bc0058465069601bc005873d071204a4ad1801708aa08340f488de841b115422995a3011e02ec338801708f206640f4c54d073a5b1cb64801513ba40ec3e081e106d650dc2154199a52e09fca32819903d252ac7198e411c5e24f471641e981323a6496a8e4283331e5c3ce91d110ca06647608e99012a398c7b48eaa8333512483f86288253023c1a580bb00de002c138827311be11e489793e480df01bc094844703310796b599702833b22dc49c94730b6a0d7c25096ce833320643d3800b0e7a005c215842903ae0f541d081e882af5ff4215842907aa4a32037c12906964794037800b01764a5cabb834b065a04a44178447097219c400b857d0a3a0e2413f825f07b2148c0cc819d08f25c5c1e683970ff620dc0ab820d03ca2a32106c02715da2f340fa85df24aa538491c8c0710ea5bac8e28c0c83cb01ec57f8b3924fa123a0abc3cd14d229545538a2d0bbe055ca7094db151a08ac099865b2d0906761ea89012ece083496187e6833356149f2412982520d2c0058e3502e6113495b80bb0d221cf400b842b085204240bad1d7082e5a9a0b9c0bf2c2d04a63d381290b2e10aa0acc481004d04a639e838f03b61e9c005801712422a44936869f1392113424589dd0cba0efc1f5842880df002c39e80170a9a491c3d38819071e53440ee81df04f609c44a6938724fe2a4493689c92b4616f403782152499048e091812901320b5c709412985aa0b647214123851208b416d8e32817b07945f340ab802e4932052c5ab1dc1024e8f18ef0810701ec013400b814a024c0ac80210f4e4b5c2a5859b0ad6168408583bd0f9e5834abb800b255e15f42148083004e02ac05e85ed1236496a05ec00317ee240c0ce80b38b965722055c0ed004e0acc3d380170c3e1c0c48383252a9617b405e9633078a283477c90392dfa2f5414a8c248107029401081590f4e024c96b85a102161f3c00b95770a964abc2be80830e06241c799832503ba58cc1c7813f12725b0c39380b1165a2b644cb921f0b9621fc1e087653005020e01081590f4e10a404992d70f9e152cb06957700164abc2be8083000624e492282792c6609c405985f102e6129c25a4083804205643d38429014a024c96b80170b421f3c2a5859b2c1a55dc00592af0afa02ac13c8273192a0bdc09180c1061254d450987b90e4e1c5c59689970546020a091d49f29ea0fe446e954f084102ae01081590f4e10a4052809325ae005c2a5859b0ad6168408587cf2c1a55dc005857d016602ac92280bd0252048c13f84a52b2102ce18481fb27e502ae05584b9088a13947a78b2d15b2265c1ad85df04be535ca6583c10e56020a055d7e1033204245fb83f927ea2cb456c89970b4602ca052c09302b24b5c15980210f4e152c2d0810b2c1a55dc00592af0852035c1f6928d08420294055827f248a58cc4ed85d509ca27d4bf0919b035206645fb817504963bd477f8f8f2146422c7eb906a82eb009c3ab97b10b462b92041c4b9088a3d3c56c85df0196487ca6b8083271e21d41e080df0436) (q (ReplayFast.packedGroup 6 0x255c5f343edaad64e84a7343e78b5207aa088d58d109e224c3eb84830e620ce409995d302221b24a1942779e6249d20dac7290ca611f40da827687cb07bc0f88a22822b045402b43e1967a303403d8aaa81e74b6c07880f2879b0cf42c389370e1e50121e3c34504750ebe78d83ae8783100c7bf408b938e463200bc01701150efe00b843c84cb005c1324217802e085a0e1c0170385060600b81808767005c4a043af802e15ea1d0c01713e50e7600b93988737005c3a4437d802e55f21bac01708750dce00b845c86d7005c2524369802e47aa1a3c01726910c1600b87c085e3005c72f42db802e492a148c0170d7509f600b83f084f7005cafa4275802e1bc2122c01707cd086600b8372805b005c016421189b20a42079c0f321de101c78e41e5801e095c00240dd8f221f3c9578f32811708943018f32808738ac00580431d1209147214043a10a079201ec04101b90016002827b1c65001610980431c06001401e82f1276500f60218005001e09d43cf87fd1c0600f41828e90808709f474b83fd1d1a010c2018e92808700140078e91079609cc13c8e3326e2028cbc882890432010c73c8e992d564c0415982c32d2a399c308831512fd010e7198005001e0b6c04584f2800b00141088043077a09ec71980211d3227f4b558289067f0acc18e400580860f5413d80051c65084602183d504f638cc1b480059cf2001419f82108087010c701800b1d3209ec71983691cf2001419f83ff068d0da670182f1817644ca021c00b1d3209ec71980430b4219c413e8e9706d239e434c8691128e399c17882b305b60a2405f804b2a110bc6b5583fd05e20fec7464369800a0cfc1fe8347884e1054746433f85e2231218ec0bf2f8509ee13d848d1d2d022e71993b32d2a02ec74b800f0a76010ca5683fd0f3e3a343fe808b072d0a4e05d827f01530c741a2838907163d642b980a884eb14ec3d8952b1c05086600782890b223a42108c00b1d310636aaf823a81c701ec0434091a07e3ffc828898d2035021e435958c810710b4afd402f8856020c01780e2810700bc674942717524adc26e8cf5031a020a017c08709a206e404384d103fe5a24017408799da024467a8219154e08440438ba8812313f464584db17521ce435b84d70ec61fcc37a80bb19e64a040ed8b390122044c19f844900ad086610c8cf509ae1adc26d84fd0ec62ea464580bb06ea4a0466381db04ea0dc210ccaa719da021c5d48c4f01964fa2043caa719da061c0bc84d9052254d44b28b3910321c5c6458cf32aa60cfc23d8ce0805f00bc5d4406b81760862007c00f221e02ec8ac8407229a3d0c007910f00d609b414480bb22b214fc201827922a640cc1a3915b088a451c1498e952c8a054c472808725b2061c84682b32a7e51bca4f8fec8527003c8878f4300d609b414480bb22b2100c8a9834722b611148a380f32ad2028cbc8918304f214fc3a680451d8a0dac1498e14868f3d0c035800f221e09b41448347008a3b141b44347801e443c7a1806b04da0a248a6964506d109b605f88f080d7003c88780bb138e4562007c06b05120df42038f4304f240cc167840322a614fc196914d04da055400784451d2a451c1a3896125b10df6035832d22b214ac7a1837d07fe45042d7979d04f609b21bed153080a3d0a045c3bd00da2352035c08b065a01ac8ac837d27660e74225840322a50df6035837d22b101ae045832d04f64ecc13e806a8117023c085808a86fb09e42038f428117456404584070b1a3d0a045c1b101150ade0a9828880d73d0c035840522a501ae8198f430176443c03590d3056e0df417c913909d50df6377854f28c20ffc8a0408ba2a6100c202915904fa3d0a035c06b04f23d0c13d837c80d740cc8a6806b134a3a52035c06b221e0b9476a406ba06601ac225915b01160ef4462406b9e860e6c1ff914102165e4c94385af00d6601a1ced1390ac50e6e7a1837d880e45621b4c36913fa40ca1b5c18725b60acca45974086d309e47a143618e5e08c216fcd9f04cd0ad61f084e4852f532c9e484e4840702e49c5402f81c6063401740e383fe038c4468cf481c733a439f80e3241e2ea2071ccf318122a9c0f880e3052e322cbaa8b391962313c1c28133045649bc0658202852f1e2459c418d81722a9a054c63f015207aa071c1ff0e7e059c0b4816b198e33a436194cb005e09c40c6976f0b4230240479694805f07fc39f829701c6059c0b48cc70d86532c3d3827304e25dbc60482df005e168214bc1ff0e7e1e9c05d8c09052e33d41bd83791916331c1a594cb011e001cba985a104e60e6c46340e3954e07c421b8ce1167204d416e8c4e81071e9c1968b3902d6133455382b519160dec04180e2856b2a9cbaa8cb1189e04cc187426784ce0ad402b82d5057e402a04dc3610216026c80c873d0b410d860858361002e026c80c85490176568c4e485a086c3026c005901881370d842be80bb2016403420283ff202e40442d790152f3a025417c809a86c309f476f413186f626da097c12f02621d2a101c7d7040509161228e5686bf336c00c435ba2de4cea198cd0103d50c96290856f29c90c1e18b965885c70fcc1fa851716210ab61de83b70edd00de01b83968557174c32242a9849e4f92151c5cb1d790a061a880f684d75f24a07934484b713440f4422f8b0a) (ReplayFast.packedGroup 6 0x241403694b913fe5ea4307405384f20864112800705d2014c08587a70852105c1be84470211014e10c80070092022494982e921e2049c7cb827912920ae41ed822500be09c40858071077a1e9c029842904c203ec37c817f07ea08dc0768f6701aa09345fb86d3214505fe2e886a508120b4a07dc42901a612e422382f105b60fe4c038aa903da0e341b9864d01f6000c8158bf702fe1d6c126840721390b6e28f83eb0386139207dcb2d132e17b456c826b070e5aa42ef80cb12221cac5928b970aca5b3407d42b9800e01bc35042198092022402f928b1f2e09e498e92b90a320864b7b82b90d41086613c827104320d34199931d0a2e252408582db2efe448216dced501a9086698e85190092022402f9293251625247cb93c704320ae6019849f1daa49a44c08f9c84330ca410c804d010a511214cc73901860a620ddc84317d63c6c26d873903f623ac25681ba855701ec561427587b21f3a0d7c239163e162c0d74239967a0aac6788e0905722aac0178c0d04ea0ae41f0808f181a02ec555802f19ee08e42d097e70b0e339475e89c718a610547cf93c719650ae604783e100d10aae27b842a84eb0d246598f9f18a5091639983a28473146c67b4103845e009a061c4dd02061bbc0619485004609fa061c0c321ae49e2081c429020610aa0bfc0ed23da2e6c481850110a246e47fa92fb1445030e214842b00161bbc0ed81e10572030c13f81038016191ca21918881870784214841908563fe43f1918881830eac39c860d075d028e0a983d115ad027e1a79462813b1b4c007405587a2157c02a86310b2500e6022858d035a00ca011d35d0f6a10ac01186b709ae1d8a011c0230182012c022801526ba1ed400e8279016200e4b74928104e6076c0ef92792c82099c5608d9d08e21f3c005921b224602ca01cc0230096005401c85190c86114c221935d0f6a448c011804b002a007439c94b90a5610cc11c834c8073008c0258045002a4d743da801d0852158439c8039069a1c0ca92809d250a545204ec7b50042143c8c4827305b500e639c87b50c8e0bfc36096d72289008e04f82730046138ca37817f293e5e1426b832b26ba09e401c844b0c8e190c31a800b29da099c04e82752d421bea04ec6eb0dca1ed400e850f048a19a42a380a28073027c01184e304e651bc0bf949f06564d743da8279224646dc21e809d2f86030c0348057000600e40a984a0818700741998739250227acacc409da6ba1ed4891802309c6030c04e9785085610a494683a7209a0aac0e1409f8046138c061809f013a51bc9ae87b502060c7482d844707120d144368469085605161d284288207008c271946f065609cc9ae801d04f2040c11c8389069a5de439c831f028a0c9c005850f24e2028a193c02309c6527c9ae87b506a61bca11cc64705fd040e061809f013a51bc0bf87b507125de4753864707ce448c39c932880470cac9ae87b5003a1be478d8beb023a190c31a800b00460d3439c977107120e8411c83af073a0c9c2958103083a1962193c2792bca43f40514239869a0e2422c823913ce00b465080c281472cd4a0684792caa3ac2011c32b2fe24d743da86f90016047413982790a22006c011809f01462b540bf931129da099c5608327302d1446bf880c28657007439c90e309c64804288895f2192403cbea953503f618d4a8b832b0699158e32394408ac32cdc13a4245848a16f4a73455d9946172c64f432396a6172c5a7421984320c8a2adc2bd0129153e159864a84df006c137454bad4a1b4c218cee911b610c21ffc40707fe425a2a4c2db0a1d150e77d83fd1e0506160c280048a7f147c28b89928a7743c404444c994325f1411d440f8992103a298c2b30a2914be06480e889d34ca4274452b93de0d144f5439d817e54241ce451d9c6e271c12a824907fa3932281cb1b151601ec5f644fda306522a045d1650fc6022a13dc07104f513ce3d38069008a5bfc21483b7808a252494594fd0e9a0dac02f90c91ff207eca9a89450e3205e41328104868f0acc4ca427baaee01a2036c34704f501a6034806b1d0d01a603484031d0501a6c00806926e21572034c55d04f216fcbfc8057076e38c40348e8913fa0ff41de8e7d00da5bd2034c0691d0a38c4001800505aa51a21dbce31076e01a4744805713fa100c1de83fd1d06140c73e43b784f238c4715840326020ff474183bd117a0edc73e44ebadf61e0226ad5b5068a5bca13bc7290b0e09dc38787092b9e1a0a13bc7290bf621e443b889310e609da267c5e90b7912dea9d98072eca07aa10fc7610eba1f5c91c8530825f087c0e993d9025e1eaa25ac55b2755057623b815d29b21182253d4b72b9a1c3c4b844a5819a082a226c0cd19a10e7656a839c82b301fc0ac401d889a10ac31d96eb01760072251d38d004d12865138b19162e243457c448f92b213fa246c487096d122e5db8a4c89032324538420383e2080a155c225055511ee2a1969688bb011c9dc41c380d6070a0dcc8431e3501a6010806881b713540dc40a7814e036a22cc1dd0c7d1136085862a875701ac3b1409b8136406a009c0bb0025082610483aa8003195c00044418dc61b7221ec2b31801074603e81d0887728ec03f8af687f725649764395872a5072169d1df05a63d821fac8131746465433e918687e7228c0e593e687e3))))) (q (q (q (ReplayFast.packedGroup 6 0x214443d8649149d0676140825b163609ec06580e3017a2fb428183b51f3e01641ca8a8918fe15f439e834903390a0613d80bd03f2038c39987b5003a1ce4544828126a60ed4b8092ed283a2c3c25c842516290a0607180bd12a22b9cac6895917be605c3a8850d17c909ee12d80e3017a30fc00e8a8915f20ed45e3425b817a038c12d8bc704f62a241da8af884f7038c05e825b04f62dcc5e38af900f6407a13dc73d04b62f1c05e80e30e66206457c806f065a084403d96b5074630dc2618c35186212f421686612e0e5e6c94c8f4f248a4894225859884b702f40fc892501c508de1a481aa846b499c0058a908237458c32a838525da2134439884f11261f5c3bb884b0e66120c19c95d319c64b8c23995c50c0a03c403b8581046a1eac3d4877110ca1f2c08d862d05360c0cbec421d80ea14ba081c655066e161c95240e3817a040c5448a8701c62c6210ac0b90939040e5438103019630ea081c0bd003a329c3968b19150e07e497784a3005e46e44288e7109fe507c9e99665097232640818b8e83ff04cc10f41e98d6e135c1d540e3804e07e4a6380e2820719849ef84390bde040c8d696190b6d079e36a96fc833b02f458d819d090627e454440bd962e02f41968be706da12540ecc73d0cc601bc35140bd993e2a145f380bd162e30e40658f9f271e31ec3b2834910fe192454441938162032c2ef8ebd04fe38fc12f92eb24aa1e743e192390fd61d9443a80e9238a064c1c040bd83b201a405e8a8483b3011c0f381d9103211720ecc1d903cf011c7a8800283b31ed400181d9008e32241e581e71252157489a41e784f60766001805700d2054c58b41ab808e01a20d1c069031f011c0474103887210040f084b081e74fbc02ac0550f4d03ae23c837b07c502968d795e320e101561a4834b017619c40ff873f014a0ef421192b700aa0c7413c803900de10d41ee8753284e21f4a3781e92f5a578407583bb0aae03cc28e96a481e75a04980818f2746164a02ac0a5256e108c1a581ff00aa3b5403783dd089606acaf04055814a4adc21181ff0e7e096c052842306920d2c05d867103fe1cfc3c58ecf00de3cec3e680f305aa0afc16c8ef10a5a0104967952127ca5854b1797610a723bd4127805481e702ec79d8ecf014a108c1a4834b01e62a1c63e8b19191e07d406683850266128c3ae81d302ce062c4ed8b8e81e702ec79d8ecf014a108c1a5935d01e63bc40208e3d284e040a079c0bb1e763b3c05283bd01e5040e5138b1315a62c6c0f88195089903ce16a96aa814b034c0ff887d2d12509c047834b017603cc9ae810304f20294967808f047200bc2e581a32676076423c8b852ef629f20ecc02f06f6290c5ca8ad71f3e2dda0d1c02f0b961cac52a8be116c630141f280b906f6068a081c0f3284e07fcb44842710fa06040ec808f069602ec39f935d03ce527c18e8abf042a040c7598e272d4a0fdcad24215811e11e4a0690a107a208e401783e30b960dec29941e7811e02ec35880f527ca0b4479d847907c60dec11c41d98e7e1324305410383fe109cb44806f030221f4a13834b01e6023c00280bb26ba040c30593e5138e1e5413c851d0796409a081c1ff0e7e4d7407a978f055a10541b385f1095103ce1a4821481a701bc2d040418082023a060c41b2c9d029615682d08113162c081405383ce0c1a024c041008e17f4020805303b20122029c047077a31e4b5540498d420c045444047877a01c40249451008e015c3ff87a125aa042c2799338809301c4020804909e63b82024c041021616aa023c0710082042c02480470112014c4d882b31daa4b2420397de81330294810840326e24092029c0030082042c1de902928a21fd48e58053008e4aac04484492106018c89289832231014e1de810b008240a4a2887ff0f4244dcb93804701124444964821d1e69012627980a480830ef40858053009208dca8c82712886002c92282b30132015c3fa87c70082015c005974f04f203044998195088a3c2478a82811e590306079844501a9010602082791e52430485780f106b901260299519046e030402492930a75030606080532a3201c43d382b901a619fc241827d066e009c5728059144509f65938a2900b22bea069c0c104fa014ca8c87a705721cc411b827101a60bd413c807105b606f425c87d505e20d0419b82d303f228a2178c05304fa0304a8c8071021609e4005823704e2034c16d82f5037a11140c382b3077a009c345916521d6160496d42db8f4e187c32382b90cd619c45fb92a30a020b4c0138b9b1402132c2898a5285a70d0419b8b2714524d4c57d42b98ce2240c1a0971084fb510c0294237aa22014a060c0532a22014c02494410c8e03020d3ccc1066a2d52060c0532a324a4c08580c11032142c07640c18092014ca8c855304f24914a20800b2526245c7cb80c10f4e01c432080ed2b5619ac0d38851237203ec07480cb18e2086680f8b7e81f728e419a8a9681831e9c08584b9037a030407d95331a2503ee32080ed17ee09f407d928f15c103ee25c86171ebe132c5968ad916a23e7c65f4099ae9e4b7c02b406d80ae026408a867d1fbd014e13882790092042c7cb894925164a4c044805f0432001c112805308aa114c17d861b00da0ac49e394f1073501b600382fb0c36089413882790092042ca6584430f4e) (ReplayFast.packedGroup 6 0x1cbc3ba8c73159648e4441822b004d03f66618a99108a311a01fc7371c12022405682b3077a023c2d080690176001c17982e71d7a38fc7128e730a8200fc07882210f3e1dc431c9512815b0ef404785a103e602b407e80890c7103f605681f3077a023c1938069000a1cdc9ae806b017a168407681971a3606bc5668c7501964e3c3b0875d0f5e48e412e925504260b5c16a82bd04be3afc7128e7304fe540c0f180fc832f0ef40478005017a0dec1bb8329045e14940cb8cd2865302f41bd83bd26ba01ac04785a11d7a1b5c75b84df0f4502b60f983bd011e001439b80bd09ee0ca4056837b11222b82194c3bd03e6023c00280bd0e6e4d741948b5706f6224456f4329877a168439b808f03e60014246832926ba01ac75e80a10e7e1cbc2e58b0d195207c49078ae2865302f49ae8af706f6224456741f380fe03b40ac8327017a1cdc9ae81f3090a01f45268a630c4a1a1a0f9c73f00fe03b49ae80a108764adc90784b903e62b3a193ce090e6d099e2b889988103099c11b407f80fe0204050415982b2009a191d59d16a90c7e3da8d1518e22b24065807f03f203a48dc88510ace13ec39c84b90dee1adc25d8d10860f1b1c0e483228607483c2154301814211dc55a42f980fe039217bc007017907068c4878a82831cac2e584cd038104f609e81410766543a01ac58729ae1c3c01a42f583f2103a133cab104cd04662e5811885e31b0405e42dba56a50720b7c38b02dd07be0f881ef01410b46a5c92810d72076cbb142cd8dbe010472a40898ce2022215dc2bb04f50ab617c91a101790a6e1678288850f03ec97d80a084cf0bdc13380bc8503002427480bc84f70bfc05e4277817a12541dc425b80de54ca015c02b06e108de2058203860202f20e2c90701790706270887f11524c7a0cbc4df026d038e0568055003a2d4a056cb5926ba2d42050c0a1147602b451081c10b86065c51b8a3524a2214443d8a23003a28e43248a24814328dc0e08a35015a1ed40cb80e30d8e172c2728deb04ee02820e0d35d147602b451081c506f602f40e08a24838b4d7451d8055147228dc2e580e3146602b451088ab117628bc453842310f650d4516419781c628cc0568a21097e131451a935d147502860718a330d5602b43358a370e662884bcc8497109610b4050864d032e28e4037873d29c24c1c351846d06964bcc05e41978caa194c51491f71461038e5128197146a038c05e81c1946e015451c9755144619247aa8a2881c707a451d8197146a288c0568a2106f628dc02a8a39067a1af40714197946e07a451d872b144a177c0568a210cd64f4c427884b10a2224c91c887b02ea28ac0c186c306e2097c0e280bd144607041e68f8d243e160c1438a29032e28e4516824d046d07160f48a3b146e02b4510866b02ea28ac361818306e2097c9e9884b247223f451481c1946e28942ef8a2304560a1a0bad3d3109a21cc919884b0fc2132c35683792b5246cc1c892650d9202f2056c175015a28ec51b8891146a1cccbac8a25144628a42ef85cb038a4e020bac203146e224451a873302ea02f451c825b147618942e584c704f628cc35583592fea2a0451781c11152214c3f8935509f24bdc1ef8997085a0e94b0c846b0e4212ba13dc891146a096c51d84c7146e172c0ba80bd1472189410183bd0f6a581c26c919725ce49748c9905d0b0e4c0212dca39146e096c2c38a2284b7480400584e311221ed40118f6684072244215417582ea257c51d4175ae1628e41018a35098e28dc2e581270502096c5118a250b0e0e1c2ef817524a5096e09382812e1628e41018a35098e28dc2e5825b0c3e2a0413d88a51452224c1a2952f0c1228c2140c6ab0d5a28cc51584d90a8909ee32a8385098e28dc2e587331502227c05082778bbe289212dc1272e1628e451b85cb040628d439982ff1446161c166899711a21354b0d8a2904b6305c158425b83f628dc4ec8a25018a4e02101ca3726ba28ec2e58a372e165d5451c8a29144628942c385df114221d43b341f3804e0dec3c385cb11521b820cdc20311024c22071c62504ed02f60cd80bd00d6015454480e3163207d40f98c8f084600bc242807d0b42023c12d82ad0f29096e95b80bc83e7066c0f980bd0e7e038c2068491256e2e3c26880b919320a0c42091b92715066e0cd80bd04b6108c0f980e30b4630cc071819b017207cc0f8844c833702f412d92b709a21cfc90784230216015454481f30e52038c5c38b8b0b9617741ac86ab12a65bb433c881d0ce6378c0cd425b817a59d412d81f301c602f45e388910b462d7212dc0bd26ba01ac0f980551512038c2c385a104b6323464384c12326137c76e8b8484b7038c05e80550b422a242c3806b03e601fc04782a283e702f439f920f017a4d745c980e303e202f402a8a8926ba329c5f68c3f0196192443f876530090676038893081c702f402a8a4f017a1e9c05d8a89150e4d74545858701c629f406985cb231a121451340e3950e02f49ae8a8b0b9617dc43f92b709a22a0c211839314fd02f612d827b033a07cc52080e3017a02b4545892514c909ee0ce80bd03ee289a0f9c19d01c602f40f98a650bbe09ec00e886f151509ee071819d14ca177c52780bd03e62a24324858710ea5a2ca7088a109de12fc53c93a71505096e544819d01c602f45328a272b1a)) (q (ReplayFast.packedGroup 6 0x8ba014c11d010e04640458029160e29c41a097e718ba5b5c0d5802114e22c1c0fa86710f9e49fc620834d0266035c06c810f024e056c5bd84e70ef10366229845501b20bfc3da946329720ad206cc3a525c207ec18481b72aee0ec41d940d780421c848fa81e103ba035c4688021160e55dc22a87b5082e0ad40118e3c81af1c7c3da812705ca275c002912306de207a014c671023a022c4da80870b0e04640af83b503062b641d296d725c203d40d58021069a001c01480c501ae036446680ab240900a693f95770286407c56881fb076600a20c1c08702be0ed447b8077077a0474206858702325074b7e94b7072a129c42788510e1e17642ed81cf019203d4416887b0bee14f4b6b8b0308c63c2c230415f80ee0474043872f0b0e02841a0877b113a299cb6b8a6c823b021c2c38119023a01dc0af8483076a480c535415f8142057c580411d960e29c4b8a8c5481eb0ae41a0833704f9022e043858702321ed4338808b074a0694020894925165b5ca1f8eed03f208c432687190e3a03d4139874d008a0edc0fd90c90a164f241b58039069a0a0408e861f0442172c44b40f5a87e01043e686db069a09fc07a8183290908c6020846904ca1f347b38e6d04fd07e61d28721082e09943e641a5874a0f72045c0870b0e04643da867115b23ac48c6808b22ca100c0fd8945035a461a043c11914e62c2463581f90682021a08cc67126ba1cfc1188119017a0cf40d28625054629cc58481f519d6317c16381ab069a4f1c1eb800506f6483c5be42c78ce200fc01742a3834a19c42c382c7011e168403582a2858f04640d2873f241e161c05e833d058e2b4451f971508462de2163c0bd0c4a0dec2e582c6834b4d74586935d18e629dc338971518b6108c01f8c5282334d743d38345023231cc53b8c47161a5c542948c5b084608e208cc7a7068a224417781a51612028408c8ad0834b1e9c1a2889105de001c19682b30ce2069412e808f0b4238fc134c03f2d5509761de85cb0bee21e43d796ab04b906969ae823114e62df462181a5070a22640998c5f005e108c21b826885df4d74338858b038e161c5398b0918e62df4621838502664adc268842304d331944878c5684631cbc3948c72845f2bfc6288a69005e0ed46264221988e31d4586869d18dd060e0c197532bfe0fb20d8c4b303624b4a0fbcc4b06f22dea0f9d6e7017907c67c08f91048e38920f1d7f3089603820ebcc6f06f62dea0e8c2491f0d071e6288587005d0546b6582570496429a09cca7300f62c2208dca7700f62c3208aca3f00f62b4203bc1f903ee028200cc01917aa01dc4488b5a80ef00645ea8055149a07c40c3935d17b6009c245844d179e00fc2118bcc8033293403b8b5b022a02f400c845b17b50066572807716b607a45e984bf022a02f400c80ed091604e208ac01901da01dc5ad84f70f6a009c3998a4d022a2f6c08e8ae5091612e4241811105ea0fcc5e48151068a000a08ac2b3003203b403b8b5b149a07e401384cb02ea2f2c4838bc902362b9203bcae509ee1ed400c80ed090601dc13b811517b6008c271919a822b02f400c80ed149a07e401394030e1e21ba03bca4d004e2b9400c80ed2b1a213443984f70f6a07e44a5812712be04445ed8bc902c221bc2e583450e1260642ec85db260a5fd4880904925ea5b5c30f867b0c422f44bc081151e6a1e4c9c2876b28f1006600c881915ca08440f14019803a2f6c0e883bd0ce229340fc80270e662d6c2658ae505ea21bc2e5845b00ee1c2498281c70031074652680270e662f340e88b5b15ca023c9a1807d03ae065400241d1803a2f6c5e68a4d10322b9419681d083c72f4c0138733149a13dc0fa801d17b61aaca0f84bd109e21343eb923303c62d6c0b58665091613940cf80bd05ea0d2c2d641e3803a2f6c39e8a4d004e07d4b859535017a5d641968bc9026621bc2e584d30e1e0064160831081ab177c2be8b2529ae0164c01824b002702c425c80d50812004c13f41af81964874594941900f601620d3c0cb0bbe1f0c91c876510ea4e3c190891d16a104860938085821601bc00581a7259a002c09080bd136a16cc8d0827f010a10fcbdf41a7824a4b3403782ad136a5414ac381772a6a07ec38c826909d5065e2b585350649064e0138159834e0d0419b8b2681fb08e401780fd0b0e0c2a07ed305013a5bf2070c54b2d2902b62c3929c8113295401fc737077a1684056803f02b201fc11780ed02b21cbc03f935d0f4e003cbaa832d011202845318a51149a121432a85df05de1b34ab9408982b21cbc03f807d08762b9457483872ae2177c32a88790462224c365403f8e6e1e9c1de808f0112168405d8ebd015a1cdc01f80e126ba03f42e58acc81fb0ef404780050112168405d8ebd015a0d140038737007e038407682b326ba03f47068193032d03f675e80b105f21d7491c81970196487407e8b28832f172c63a40fd83ea32a47cf872b198903860768ac916aa07d43d3975518e20cb40038cc1026608ac10f8e5301c202c41494089807e03b405683bd0e6e08bc24387a718e22b24baa832d01963304099821f0b9d00fe04483bd0b42023c193806901763af401f8ebf015a1cdc9ae8345000a1b4c0d780fd032e07d45658a632b6629da0d7c0a116562d5c57b97011619065e044848501fa04ccaeb81630e02) (q (ReplayFast.packedGroup 6 0x1d4b76407d852a0062018c07d00aa00c400f803f0a0901f601495a10062007c39b8027180e295411c8b6312ba4f4c0ba80d917f101ce196834b023e02f2018c03100e61cdc52a4073806200a4ad0808f003e009c0698073000a003c03e8c070472257418587330ce25c2c40c9759003202f41968bef070e177c108813300023014a0f86ab2802214c10285c10b8e12d2039c031003e00a401380731032006419685df011202dc1228c24816f032c01385cf0eca21fc4914089805200c4ad0801f004e301c437823880e7034c00f802701da401c01f8c0704720c2c0f380fc8063007c014802700aa03b401881f5007e08e43d380db00d60064602902712460a5426086ab10ee001c439846f017900c602a8088803f01cc01880bd26ba00a4ad0801d01da007cbd88483022607a40b08a5d183202e40b5819f0f0a46e49ab8018803f00a4018801d04ee03b403980bd26ba009c0f480b702262dac51e8b692b1a212c40b895302262dacac6884f105a007c5af810f2b42000c3818b67079255d4ae882d9175a24b418a9088816f008c0148031003a09dc076935d23da01ccad087b500060d3405b861f291e03cc56a844b248a5dc4220876281e73b4c3818b670172296205bc01d006200a413b80030e7202f49ae87b5224652e405b8cd5269e14aa05bc1e90062008c0398ad5016d01ce39c80312fe207ec00e8073069902de9ae87b5055e1e2c8cd851f0a4e1ad414c4073a6ba1ed490084e30046185431a864317d627ec1d0403192be0074076935d23da1ce401495a10f6a009c07984832b1a0444425885110ae46e400c85df006228f4528890714a6098c26a8a5b22062962018c161004e177c1c3923905b6032cc0194d51106081c04b8215072a02dc9ec80730f5600c4097874b02da2d82079d35d16d6008c9ae8a5d0172058401495a10f6a009c21580190196039c3ae875f247248cc92a825f0d9e001c1688bfb02d245e4187814b0292068a06cc9590031035e1a280bc81930dec0758ba71222290a062c73d00c2090a05acd1506822d3a045c647017900a601487b500322bc404580270142008c4868acf09c606ec084408b804e00a457880770032177c4378af6810f13b4050402981421cfc9ae8019004e2bdc2d1920f159d0066014801880eb0d6433986791bc603e201ac00302a606aa014c0350052015400e807518e6046c6378b0d0e66407c5c08819065a0d241d196b5188e08e46318133042231a425d93f1237e233408780b1019a543cba88c5a80eb00a402a8075006a021c5848b070b9601dc086886f11e6131c387884f06be1f5c30f8a0315f6022c568901f27d2073c189408b80ea00a40438b090b9601545838077098e0d7c30f8a0310de1c2426987b510325c2c05e80c906ee2bf2043c029003a01543da873d00ea00d403d808b018a172c05a808703f62064b858349017a032462582fd06ee4cec02096d8819307ec0bb8137245e031cb5289451daa27fa063c27904e23c9c4ff4087816a00a402a803500f6022c062801d16f6050404381f7017a241c1a58c41066a06aa05ac035005201ec04580c50b9607d403a886f11e6131c80f91bd119a1c3c384884f06be02dc05a81cf0192134c3eb861f1406031c5ba8335062208249f840c790325c2c19680bd05b24fc2062c1f500aa31ac39682f503922df4427885110321ddc8dc832d094647a4b5a81cf18ae317c0ad9751021e2342045c02900aa10aa014c035005231c4585807b03ea022c636935d18ea1cac2e5962d18b2108c01f8c50811700a40458c750e7200d46388b0b00f6407c5bf850d0276319c25d91bd119a02c40e793f1021e22b2045c035005231c458581f500f6266c086886f11e6131c80f85cb007e071c2bf85830e1e175c2ec9261109e212c8de88cd16fe0d7c3bb882d107a02c405b80b5018a072c0e780c902ba31841d2842107be4c9c5cf8c6680eb00d4014857d00de31c4585807518da022c0868c74811700a403d8c7109e2086203ac02900de4d7463a8035161601ec2d08c710afa03cc03a87a7065a097203ac02926ba31d439f800506f6483c5bf4035805229d4050805514e201dc01a8074810754cc05e4075805229d400e8a7700aa29c453985cb10de23cc263835f0e1e1c2442788510c3e134c3eb887b2d4601bc5348a0314ce04cc19a831103560b041a580bc806b00a453a801d00aa29c403b80a114e6046c2e5886f0e1e23cc263835f00de213c428861f0fae21ec50185f714ce04cc189402981ae10a433880d700ea2b64014808b00f604e42c38481021a046c03b80d903d22c14976884b107a01fc57f806b0e5e0e94b6b82d3006a187ca5c91b715fa020c23440758052022c03d81390b0e035c240810d023601dc06c94e10e1e07a458292ed109e224c98285c90bb6176438488f700f201d439796fd254a04ec08a80b9042a125c1f980c729b1036625c84bb07561adc58240d7805201fc045807b15fe035c2118b0081af00a409c808b00f6066c4dd8ad101b62c12045c06b005204e4397858700fe02845348341011612049ae8a770b96035c2fa887911260364b84810314da299c9e383d5231903669ae8a7708fa29b4211843714d65bb453740d78bba108c535408b80ee5634241884f2d16224c3914087830e31bc0eb8140805304643388029007e) (ReplayFast.packedGroup 6 0x432401c89d902f20a0439082652c9201f41a2845105fd01f610980bd2c82237a03ad57704a60cb4038800f059202f43d380752a6601e60c9801901ea56ac02c80fa80eb0cb4a8b8949008a1e0438c95350b1901ce3999372806320a42494013865a006400f85df0e6613dc3da807700020284065935325da00c443f88750eca48e4c0180e911064954127825f0972004c81e4031803e028400c800100ee1ccc9a992ed287a00c43e187650812600a018c01f0142000400c8733243e50f403b935325da12e406585df09ee1ed44419255243a093c12f803104fe01040d44031805a007c0508019000201dc399935300e6008c018407380ee13dc00e8349060e2caa018c07709ee0c1c5ac401f805a00040188b55003e0cb403980bd065e07645934073865a096a00fc02d00622d5400f80bd0696096a00fc031005a2d5400e8b570e7a007c00c800100e6068c40c8adf06f601bcae3926714325af2039c01d16ae02845a08349164e033c3ed885300e6116c56f407380ee0844a0f8b488063007c016801900ee00040188ac906022ad400e80751596000c039834b0692292405e8a95019e1f6c108885309ea2af2018c01900ee000403d8031003a01d40d1834900f901d6000832d0676096c05e40318032007c016807709ee00046838b2d026a00c419682770326241c669807517865fc42d89341092501d6065838700ee05a40e9875d092500c600f84f7165a00b40008d07026a006403d807702c61de48dc8492803f01d43308031003201dc000801d0e7a483403c805b069602f403e8acb152a01bc396822b0d3653aca79801f149256a4089813115425d4c55e401f869602f400e8acb04222af41ab8aa1003e04da03ec493237221440ff81c9198501e6196805a80eb00640168031000201dc56484930ec21f5c3ae923900ea205c27b93c70732104c67e83a506460c7c0174075959200040c984751981016e330806f0e7a1a8a018c02d16aa198427b805b005e00c4214405b80320284065802d16aa01dc000807f01d246e4428801d0e7a2d5ca0f93d300de2d2456f82110d4500c60168b5500320004ba883a52dae04b40ee8b270142032c03b873d00de0e3c196821f276100b6013801900ee000401683411f0a563442891b909262a540188aaf00b62ad49e396d707320f4c017405bab1a213c416873107925ad4a7b95d1033a00ba018cf85152a563442588172472213c449848306821cc497e841307324f1c55a86532ee65ad2016c0270e6219c400c84f700020284065847f005e00b40188b2d0c125bcc0c98b27031e08ac21484f7165a02843da83a507624b8410a8adf076604a2018c02d0142000400c80cb08fe009c48c873100ee579c001884f1096214419e82d3105a224c91c91b9017a182410e97ed01d22d0405880790496095c32992fd05160a1434085e10bca025c05c8adf2fe22d5c31186210f1e201c0be874b08be10bc5a4402d89ee10a419680270142000400c80cb08fe00bc33884f70f6a01dc0188b2d074a5b5c9708b27069a08ac003805b04fe0e24149825f050a1efc3e187d70eca340c074812d00e228141d8802d0156014202dc0190142032c013873100ee0004058802301ce4f9c5ab821f097a04b44858b4880630cb401380a100020064065847f005e1cc427b87b500ee579c427884b10a2224c91c91b92fda03a4058807100620a2c38786890afa0702018c0770456093c59394f72dae2d02013c0770032177c000858709ee1ed4324968b29c221fc43a84830eca48e405092551106600c02c825f0496004c25c87b52079000600080cd005201d4ad08089004d007e39e806f0cc21a6c0bb93a103f625cc22587c88003009c066872b016e00a403a95a10f6a00c400f8a5d16d607ec02d970b0e7a20640379759017a00641968bf1070e177c099800100fa009c00c85df17e202f433889690e561ed41de8bfb25620bf41bb828f2786003c609817121aa41bc2e085c704664eaa02dc0b700ea2dac066801f005203b402d80c725622974013872b00320364093834512123fc409e871926f6523206cc0270032177c5fd8383017a06d43368c12818f07ec52e80270e5656843da8177120e3fc400c80bd07e209dca1e935b052a21e4058821304e21f44170828d12e5016e03a8029003e033405b8b6b01da2974ad087b5004e036402d807d818e01f206cc1fb14ba009c39595a1024e3fc406c92d3187a006206cc1611fe2049c5f880270e562fec95880d91502187c17f828d2ba61f6443d943d0031036632a80270e56227c10d85df0031033600f8075184a05840138a6300324bb4428887b0e6654f4203943c816f007c05b807514c6009c612890d003102de013872b0b9601d401495a1016e009c52e8089924a006203ac031077a007c014802700aa03b495b84df09a201ac211807503de022479e85cb004e1cbc60f8c11094a254c208816b019a1c1c38686af103620840898537039a224c0a5814d0d09022600f805501da4adc26f803109a201ac21180750972009c0448a63183e304405c881112a5022600f805501da4adc26f803109a201ac2118075004e1cbc06c80db01120d6206dc027016e296a06cc02714ae02de9c8801881131aac39785dd05065bb4105883f0ce6075408b4075804e1cbc5b88b6916ca172c35585dd0726)))) (q (q (ReplayFast.packedGroup 6 0x41a696a500fe01ac1ee806701861472033d48b0a2a5aec222836723ee1074033406b80665a5413381230862093c16c8f728027001c159806b013601ac00382b304f20a84000809f06920074138809d08aa51042a980150026592c8f096d3089e18ccab080972a49004e95b80130852462471e409f800e0a84035809f0df22fac78d87632136158c321836912d5027e00082b304f24adc138809d005a58dc551406b8542000403596a480ff00ccb4a90a12c520afc03f409da13210145cc402d973a00b4664409ba48a040203fce13049e3dca03ecb4f0b0e2d42034c03320c202748314061806640d42038ee2800f001c000405d806601fc8174007806602f4003805d06960e2401f806100d209cc0d894851de101a60c380bd000e09fc05f8945035a115417380332d0201a496d80f10136100c80b406980660f047c14061817a001c02e8061071201a4139807d05ca024a03ec0bd000e01f4173809380665614778407d817a001c1a2808f2516252417f8555020e02ac019928b00fa10a47768fd3014e3bc203ec0330846024a034c0bd000e01742c6827e8027004c0bd4065a92a0bfa030c061078d017605e800700ca00cc05e805d05e60b9400380692d4a5a541869629127a10c2034c05d017a001c13f804b017e0e2422c977880bb02f4003805d00cb09cc05480cc80bb00cc05e834507160e24003805d05ce5a042d280650c8e01f44b982fd00d101f6019805d017a001c13f82e72d021694032946f078e01a6186962906a201a4b52844500d7100c7284069806610d42d283970fea1f1c07b88d880cb00cc8178289201a01fc963405d80ba0194002405d817a001c13f80bd000e0bfc1a583450032066402e4065806602f417f80071c8238fc71d8e431c5a19e436985a7093618a42bf8885111626b43f78e39068a027c1bf405d91ea0384218802300ba00cc7fe915104562caa02ec5b90cf22d62019c06b00ca00cc02e821300d2002c8d0406980020194019805d00d2032c063800e80cb02f403e8213006601741564033806602f41a582690067000402e803304260acc05c831d04fe033c0108275016e061412382c5265e15bc8f38065002209bc1c489d9139d033e10982b301720c7413f805d0066561410640cdad4a101c46340b980ba3eac05c802104aa54fa063c251018d01a6019825304aa01a2065c033000a0b2403440c7857a431a05cc05d0066001416a82bd1c2d02de02e82d70ab5025e38f837480ff0adc002405d80fe017405d8213012e03fc05b852302e609fa05bc07f00ba025c07f87a503320e2c05e80bb0426029405b80b92a0646bc0b9800104fe0d943928033042623d4225844903c63c6c95b91f704d502e6019861300010296ae380a4812f01740cc807f017a00cc1098097001601bc2b8803f05124c044fe822c812f01740cc807f017a00cc1098097016e0b5498081f104aa2cca05bc03304265a54000409780fe02f402e8199012e0e240198213077a00fc9e895c7084e1074b2c40978066084c04b85712d2a4c0204bc0330ae2590a03fc05d06960acc134405d80fe025c019821300ba1e9c40c8001017202dc5fa40b9810a034a05bc03304260fa42388b3480bb084c11b800b00b902ae08383ed293101fe019821300fe1e9c04b80b7235e002cae3800101562fd205bc07f012e1e9c0358033042607cc05b806f136a561ca82860929722654000826b265e5b0c02186d3036502de10981f30f4e1a84055c0330426265400080d108e208fcb1f823a812f0acc04b80ab00fe0bb415980330002034411e923b04d102ae03f82b3012e0bb41598a0304d1025e4d880d281134a048db965680ff084c11b800b00fa017601980bd00ba01a402b82d5001e0f3c10993b31ef901f6159864104d1017e03789b480bb0b2414d403987fe150a019c00100660acc4d8808e806702f4047928b006601c4109803905920b5415e81a307160e2402285710016017402f87a500a653b4367807586ca0d8c39281eb083e58bc4fb405f83a254fa02ec08f02164a2c7738ec7080e3ea2022c38907164a2c4c592a91daa017c02e8063026e12441cf86b08073023c085803300723b547a04039817a023c085803300e255dc01c81a304a60b3c64e4039817a023c085928b129200cc1c583891e820a2479d83d705860114465803929e101163a28f1680731e9402991d7096d00ce047807500e206ac1c5858d00724c2c022803302f2432400c816729fa545c03e800b0162084c214807f012e0224b6a82890342053c0a682dd06a9022603a8071011e06aca7e858d00720e2c985807d0852025c058807f008a00cc0bc81770032187c04480ab016e2b0c66780e503fe0ddc06b8cbc816f177c39585cb0bf221fc43b876510e60d0c1aa9609153d02ae00c8077124a007a044c07500e2023c0d594fd0b1a00e41c5930b00fa002c2148097016201fc022803302f200640b3928b1292022403b801f005a1ccc2ef96b50156124c56683c3157102ae39991b90eca214443f9251080617e2044cd17158e032c04480e4812f06ec0dc826081131d9443f875d107a48e47a9824907de17dc1fe8403138e12640dd8d0e80ff0064050801301ca2d3c3b285df10fe24dc49180e280fb01d4038808f03562524022821325160e2ca7e80330712017c02e80630b1a) (ReplayFast.packedGroup 6 0xb2c007402d80824cc4298808d2ee20362008c03d000e00041508e2b0036033c008855304e2042c1ee802d0e7a1a8c10b823500b6197cbd688b1099d00b6003803d00020a8471583dd0036033c00a82791bf61e9c138802d2502076c93c809d122e03040a28062805b000471585530a9e028c9318917005a0304b5f401b800200f471582791bf6042c00d81ab00ae5af416c8407226d006e01d81e4801b00c40e2943e800f00f400c80830f4e042c1de80070116000400d8041008e007c00681c50c1200c42cf939f127e0a940aa826b12aa265c36b817b032a54f2018c94900824cc4a8b851f027d00360209681003e4a2c0388001287e02045fb859f273e24fc152872b02aa01e44c786d70142021c03e800d091d006e01e8001000e006c1508917012e38aa00dc03d0002001c00c87a7129e38ac13c80011bf6022c04183dd028a004c000806303ca2fdc143872b00c2093412580f5034e06ba003c019007a020c3d3810b019602b405b8237012201fc000801b013601b494087390df2030c37981c3011207b40ed81df097203440638229015e0f7c0038001003e177c05a8031110601cc05e40b58d4e028452283410c02233c562401f8002007c05a40078006001c4aa8b2d132e177c441890d017b01f40d3406d807a02dc00d809b0092000405680830f4e042c05e80a71bf6012403182cd03ca054436997d10d2a065403640bd807a0124150401b807a08dc04880b70f4e042c00d873929721bcc0e186b3031a43f42f5401b807a1e9c0418019015a042c00d8001009237ec05e81ab2d7a015c0ca801302fe001c050808700e62b7205ec001059a07945fb86d302a1018e0d580570006001cb5e819512a9006e01e87a7046e01fc05b80cb047608f400d85210aee0efc0c694cb24821db2030c5df070e523401888830d9a037c09540138002056400f8013035500f60858008806b013c1fe8062801f00d4144800f007a018201cc2b30071019603280bc81c7154405e408585660212070c2b3032d02661598276806700cc04c40db856614fa06cc2b305bd034626a80bc819f0acca2040cd80661bfa00bc0170179032e36c80bc819300cc81840c78aea02f2026c2b30099030e13180bc81830acc19940b985664b3205bc2fb017902b6bc080bc81570acca4540a980663bc2053d5b50179029610080bc81470acca91409f806655ea04ec2b329d9026e14e80bc812f0bac05e409585d202f2048c2250179023e17280bc80ff088c05e4075806640a2035c03304b101a6019902c80c700cc821406180663fca02ac0331c85014e0198e40809f00cc82b40458066412a01fc033208100d6019902e805f00cc81a401385562d3a003c03500ad0016004808f000a00fc02a8736800b0024002838b06050016002935d0025001600c8045000e0acc0028349259e0154004823904f200bc02784b90192027a027c019000e0acc022800506924b3c0008055001208e413c802f013a12a41bd96d3125e290c5d388ed07f500160048239008a00bc00382710002013c00780ad0009013e000802f056612a411380eb0c4a161cb1b8ebe808b011402784df0025013e00492b708550116004842b006600249ae823900aa00bc1c58389000e0acc283804515aa112c03497fd0b96018482b90650cf2089a022c02f0b9600cc720906120ae40d47c1837b0145004e21580098026010400382b3009e4a2c004817300890026945821107120acc00494fd128a018c0d695252f5e0992004c949008227fca8787ed037a138c1c58389056609fc09f935f101613f4004404f8026001c15992e900261634009838b0712010400382b304fe013c049928b00a6592c18c807529d9013e94580410566237c64083192c820c5c03a403183ea00c2009c0070566004c02788910712025c035861100a61f4a035c007002601ac05f809104f201fc0004091842202fc1c483dd257e09040df831b1ff2457c082404f802601ac05f8279000e237c0cc804e80d7004c1c5920f00d60f74000809113b644fc11f801c81230f741388429231212ac1d48ffb22ad01ae009838b241e0e2403580910136049422587bd235a025204dd50f00a2156404ac02508510246048812508964afc3de409180a24afc2ac406b80260e2c9078007056601ac1ee8091085212ac20d816e81231a3c000406b80260e2400382b30332237c09283dd257e1d4c0df959480cf00cc048404f80d6000201cc3312dc1004e00382b30712019c009804f24d2273c25595d4803b1f3415480388027019c1ee800700260a8404d80550692007400080950aa613942148181074e0a448c1409f86b6000204ac2b308ca025204dc06707ba0e2c009800705660d3404d944104e2004404f81650181027e2a9923f0186152204dc0070542019c00082b304f20e2c1c4809504e2026c04f912329720d9c2558658813f0acc1a6809f2996114c92096d705660b8c75d409f856600b4211865881370004033827905420d6a04ac6a90136163c04a82d91776093c70b409b800a093c5e0909080cf0e2c00982a1000e019c04d80a50002112c347409b80ce0e2c1c480130542001c1598001132a0d34223844b23ee1a3c938950906ce12acb17406787120a8400382b300ce01541a4800100fe01acb2c8097895610a2033c38b0712004c15080070566)) (q (ReplayFast.packedGroup 5 0x19f43698d19002a01640fe40138bbe069c441401180de15f412f8011008624e433e801301f6029c4cb4013834e4952008c56f265e08f40e2826e800700240858011001e00641388009000e01bc3018095122e1e9c00985df00020e1c7ee96c5012206ac3e7857d0216000c090801b002a4a0439c86f903da07741d683050972538435392952c6a0d8200dc0030bbe15b40d5806f0afa1b448e2887910fe111c3d78765122601ac4cb822b00f6035200ac00103fa083c03d8077004e1b14039400f801e0024003805f00de0aec11b854d2a1a3f74138801501c23b3406e81e103ba00aa00bc2870001003e00480cb000e002403782370c0601fc04882792d8a1f3c02f87a70216006c0688017014a02241cd813d001d006e15d842908aa4d3c032845306d652e44ff97a90165004603a80330405003eaa193be8013001c1ed800700de001c00482f72a1a0054301838b075a153492387cf0042119ca5483528013002400780070042042c19f827f0a46561482f400f8012003c05f804b000e038c047800101ae0e24010810b264a09b4a4f977928de52c40a380230022027c2148157088e1c84b0c401188ae4a5c1de84f7256e0f54223801b0022032403d80370ff6219400e802500ce013a012c3fd0b96011423d803e803b2b2c55083791491006e06480370ff620dc2448034801f042c13f8009011e024a004c009000e008446f89b50f9e0e241c58467062e0c64007827311be114c1ea804c801f001c085827f00a200e415385e306d60d942b487248013001c01087cf0712002427883c50f924a8406b838b04221154907806505e20a5c38e83be8013003c13980b1000e0064010827b01ae26d43e7810b293e0ac41a78189086a4a5c1de801b00ba0e5c3ff87ef06fe00740048052803b03340a9803480374a5c00d80cd01de4a9a00dd2970142033400889850322062c16e4011805e0ff4034400f821609fc0038021225e02a2004c6d300a9001e08580070012003c01e804700024aac2854009800e003c0858009255600044a48041264a1b6a007c03d00020a8471582790f4e042c21491890039003611f9325085251bcb50928c800f042c01e800710320004007804700924a2c285802d0019003e01e80072a6a1c6c00081fb10325fc43d3810b001e004429880ab003638ac13c89db23560a7a00dc23f278a0c242144011801e00f400395350e36006c11b823f01b609e44ed81bd0612560a007c007001e09e403f85592a1e06f415080252b05003e01e84710001001e01e8011008e01040038029018a003c0004029807a004402480470082001c085809900524a2c016800f8b3e) (q (ReplayFast.packedGroup 2 0x3c0018009000e021405c805f00de042c3d396e70b661424000860929720d1c135932f0086250c36996c28007000c00487a7001e001c037857d0032000400f800d0c06025448b801700f2092c009400d801e002400381210f4e00640378003003e00043e7857d0216004413f8023001a010c4a196c31272) (ReplayFast.packedGroup 0 0x9101000202ec06980048003001c1ed80070016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34715 : (runProg 6 (evenMask 217) (s34715,get4 s34715 0) p34715).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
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
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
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
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h34 h38 h76 h84 h86 h88 h94 h96 h98 h102 h104 h106 h108
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u86 Z1210 86) 88) 96)
  have u72 := (R u96 (R u88 (R u86 Z1222 86) 88) 96)
  have u120 := (R u96 (R u88 (R u86 Z1223 86) 88) 96)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s34715 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3642,Z7187,(R u1 Z3 1)⟩,⟨Z811,Z4696,Z811,Z811⟩,⟨(R u38 Z1934 38),(R Z5257 u84 84),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u49 Z2914 49),Z6719,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z161,Z3832,Z7340,Z161⟩,⟨Z1141,(R Z4820 u72 72),Z1141,Z1141⟩,⟨Z2260,Z5522,Z2260,Z2260⟩,⟨Z3092,(R Z6824 u108 108),Z3092,Z3092⟩⟩,⟨⟨(R u65 Z441 65),(R Z4070 u76 76),Z7631,(R u65 Z441 65)⟩,⟨(R Z1340 u94 94),(R (R Z4958 u76 76) u87 87),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2479 u40 40),(R Z5857 u120 120),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3234 63),Z6929,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4322 u87 87),Z7816,(R u79 Z659 79)⟩,⟨(R (R Z1526 u22 22) u32 32),(R Z5101 u87 87),(R (R Z1526 u22 22) u32 32),(R (R Z1526 u22 22) u32 32)⟩,⟨Z2658,Z6227,Z2658,Z2658⟩,⟨Z3452,Z7050,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3688,Z7230,(R u65 Z27 65)⟩,⟨(R Z889 u22 22),(R (R Z4733 u72 72) u76 76),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z2029,(R (R Z5307 u84 84) u120 120),Z2029,Z2029⟩,⟨Z2966,(R Z6743 u108 108),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z226 65),Z3874,Z7392,(R u65 Z226 65)⟩,⟨Z1265,(R (R Z4846 u72 72) u120 120),Z1265,Z1265⟩,⟨Z2329,Z5582,Z2329,Z2329⟩,⟨(R Z3121 u108 108),Z6855,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4116 u76 76),Z7665,(R u106 Z492 106)⟩,⟨Z1383,(R Z4985 u76 76),Z1383,Z1383⟩,⟨(R u113 Z2531 113),Z5963,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3257 127),Z6967,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z694,(R Z4366 u87 87),Z694,Z694⟩,⟨(R Z1789 u33 33),Z5136,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R (R Z2698 u84 84) u120 120),(R Z6451 u94 94),(R (R Z2698 u84 84) u120 120),(R (R Z2698 u84 84) u120 120)⟩,⟨Z3496,Z7099,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3738,Z7266,(R u34 (R u1 Z44 1) 34)⟩,⟨(R Z967 u84 84),(R Z4754 u72 72),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2125,(R Z5439 u87 87),Z2125,Z2125⟩,⟨(R u106 Z3007 106),Z6762,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u86 Z290 86),(R Z3980 u72 72),(R Z7567 u94 94),(R u86 Z290 86)⟩,⟨Z1295,(R Z4897 u72 72),Z1295,Z1295⟩,⟨(R u38 Z2356 38),(R Z5650 u120 120),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3165 127),Z6883,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4178 u120 120),(R Z7709 u94 94),(R u79 Z555 79)⟩,⟨Z1414,(R (R Z5044 u76 76) u120 120),Z1414,Z1414⟩,⟨(R u49 Z2548 49),Z6039,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3317,(R Z6988 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z726 15),Z4462,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u34 Z1821 34),Z5189,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨Z2755,Z6587,Z2755,Z2755⟩,⟨Z3540,(R (R Z7123 u94 94) u108 108),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3773,Z7290,(R u65 Z117 65)⟩,⟨Z1037,(R (R Z4782 u72 72) u84 84),Z1037,Z1037⟩,⟨Z2212,(R Z5497 u87 87),Z2212,Z2212⟩,⟨(R u127 Z3050 127),Z6791,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4036 u72 72),Z7603,(R Z374 u24 24)⟩,⟨Z1312,(R Z4919 u76 76),Z1312,Z1312⟩,⟨Z2390,(R Z5776 u120 120),Z2390,Z2390⟩,⟨Z3203,Z6905,Z3203,Z3203⟩⟩,⟨⟨Z589,(R Z4224 u84 84),Z7775,Z589⟩,⟨Z1471,(R Z5061 u84 84),Z1471,Z1471⟩,⟨(R u49 Z2607 49),Z6123,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3394,(R Z7028 u108 108),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z747 79),Z4628,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1873 38),(R Z5225 u84 84),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u63 Z2821 63),(R Z6679 u108 108),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3589,(R Z7165 u108 108),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3651,Z7200,(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4704,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1944 38),(R (R Z5274 u84 84) u120 120),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2935,(R Z6726 u108 108),Z2935,Z2935⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3848,(R (R Z7348 u94 94) u108 108),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R Z1153 u24 24),(R Z4824 u72 72),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2264 u42 42),Z5547,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3096,Z6828,Z3096,Z3096⟩⟩,⟨⟨(R u65 Z450 65),(R Z4084 u76 76),(R Z7637 u94 94),(R u65 Z450 65)⟩,⟨Z1356,(R (R (R Z4963 u76 76) u87 87) u120 120),Z1356,Z1356⟩,⟨(R u49 Z2509 49),Z5862,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3238 63),Z6934,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z676,(R Z4340 u87 87),(R Z7844 u108 108),Z676⟩,⟨(R u96 (R u88 Z1649 88) 96),Z5109,(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨Z2666,Z6279,Z2666,Z2666⟩,⟨Z3458,Z7056,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3706,Z7236,(R u65 Z31 65)⟩,⟨Z917,(R (R Z4738 u72 72) u76 76),Z917,Z917⟩,⟨(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120),(R (R Z5311 u84 84) u120 120),(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120)⟩,⟨(R Z2988 u42 42),Z6747,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u65 Z237 65),Z3878,Z7397,(R u65 Z237 65)⟩,⟨Z1282,(R Z4866 u72 72),Z1282,Z1282⟩,⟨Z2339,Z5586,Z2339,Z2339⟩,⟨(R u63 Z3125 63),Z6861,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4130 u87 87),(R Z7679 u108 108),(R u106 Z505 106)⟩,⟨(R Z1392 u95 95),(R Z4989 u76 76),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u113 Z2535 113),Z5983,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3265 63),(R Z6971 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z702,Z4402,Z702,Z702⟩,⟨Z1798,(R Z5154 u120 120),Z1798,Z1798⟩,⟨(R u49 Z2719 49),Z6491,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3503,Z7105,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3756,Z7270,(R u65 Z64 65)⟩,⟨Z974,(R (R Z4765 u72 72) u120 120),Z974,Z974⟩,⟨(R u106 Z2172 106),(R Z5448 u87 87),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u106 Z3011 106),Z6767,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z3992 u72 72) u87 87),Z7577,(R u15 Z305 15)⟩,⟨Z1299,(R (R Z4901 u72 72) u120 120),Z1299,Z1299⟩,⟨(R u38 Z2363 38),Z5671,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3182,Z6889,Z3182,Z3182⟩⟩,⟨⟨Z567,Z4188,(R Z7721 u94 94),Z567⟩,⟨(R u96 Z1427 96),(R (R Z5048 u76 76) u120 120),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u113 Z2568 113),(R Z6059 u94 94),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3324,Z7001,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z731 15),Z4490,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1828,(R (R Z5209 u84 84) u87 87),Z1828,Z1828⟩,⟨(R u38 Z2765 38),Z6607,(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3557,(R Z7127 u94 94),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3794,(R Z7296 u94 94),(R u65 Z128 65)⟩,⟨(R u86 Z1057 86),(R (R Z4803 u72 72) u87 87),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2236 u108 108),(R Z5502 u87 87),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3061 127),Z6809,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4044 u72 72),Z7611,(R (R Z378 u24 24) u40 40)⟩,⟨Z1322,(R (R Z4924 u76 76) u84 84),Z1322,Z1322⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5780 u120 120),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3214,Z6911,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z621 15),(R Z4237 u84 84),Z7795,(R u15 Z621 15)⟩,⟨Z1493,(R Z5068 u84 84),Z1493,Z1493⟩,⟨(R u113 Z2621 113),(R Z6151 u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3405,Z7032,Z3405,Z3405⟩⟩,⟨⟨(R u79 Z753 79),Z4644,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1897 u33 33),(R (R Z5232 u84 84) u120 120),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u127 Z2846 127),Z6691,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3596,Z7171,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3672,Z7219,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4714,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2001 u40 40),(R Z5291 u84 84),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2947 113),Z6730,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3859,(R Z7352 u94 94),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1238,(R Z4833 u72 72),Z1238,Z1238⟩,⟨Z2295,Z5573,Z2295,Z2295⟩,⟨Z3106,(R (R Z6834 u94 94) u108 108),Z3106,Z3106⟩⟩,⟨⟨Z465,(R Z4102 u76 76),(R Z7641 u94 94),Z465⟩,⟨Z1364,(R Z4969 u76 76),Z1364,Z1364⟩,⟨(R u49 Z2518 49),(R Z5866 u120 120),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3244 63),Z6944,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z683,(R Z4352 u87 87),(R Z7848 u108 108),Z683⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5113,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2670,Z6339,Z2670,Z2670⟩,⟨Z3464,Z7065,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3724,(R Z7244 u94 94),(R u1 Z36 1)⟩,⟨Z934,(R (R Z4745 u72 72) u76 76),Z934,Z934⟩,⟨(R (R Z2104 u33 33) u42 42),(R Z5421 u87 87),(R (R Z2104 u33 33) u42 42),(R (R Z2104 u33 33) u42 42)⟩,⟨Z2992,Z6752,Z2992,Z2992⟩⟩,⟨⟨Z247,Z3882,(R Z7429 u108 108),Z247⟩,⟨Z1287,(R Z4889 u72 72),Z1287,Z1287⟩,⟨Z2343,(R Z5614 u120 120),Z2343,Z2343⟩,⟨(R u63 Z3140 63),(R Z6875 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4152,Z7683,(R u15 Z517 15)⟩,⟨Z1397,(R (R Z4999 u76 76) u120 120),Z1397,Z1397⟩,⟨(R u113 Z2540 113),Z6007,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3270 63),Z6978,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z710,Z4420,Z710,Z710⟩,⟨Z1809,(R Z5169 u120 120),Z1809,Z1809⟩,⟨(R u113 Z2733 113),(R Z6519 u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3517,Z7110,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3761,Z7281,(R Z87 u98 98)⟩,⟨Z984,(R (R Z4771 u72 72) u84 84),Z984,Z984⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z5471 u87 87),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u63 Z3023 63),Z6775,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4002 u72 72),(R Z7584 u94 94),(R u15 Z317 15)⟩,⟨Z1303,(R (R Z4906 u76 76) u87 87),Z1303,Z1303⟩,⟨(R u106 Z2375 106),Z5704,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3194,Z6895,Z3194,Z3194⟩⟩,⟨⟨Z579,(R Z4197 u84 84),(R (R Z7726 u94 94) u108 108),Z579⟩,⟨Z1452,(R Z5052 u76 76),Z1452,Z1452⟩,⟨(R u113 Z2574 113),(R Z6083 u108 108),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3335,(R Z7011 u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u15 Z736 15),Z4500,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1838,(R (R Z5216 u84 84) u87 87),Z1838,Z1838⟩,⟨(R u86 Z2788 86),Z6623,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3566,Z7144,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z141,Z3814,Z7324,Z141⟩,⟨(R u88 (R u86 Z1103 86) 88),(R (R Z4809 u72 72) u87 87),(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨Z2241,(R (R Z5506 u87 87) u120 120),Z2241,Z2241⟩,⟨Z3071,Z6814,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z414 1),(R Z4052 u76 76),Z7622,(R u1 Z414 1)⟩,⟨Z1329,(R (R Z4933 u76 76) u84 84),Z1329,Z1329⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5785,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3224,Z6915,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4242 u84 84) u120 120),Z7807,(R u15 Z634 15)⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z5072 u84 84),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u113 Z2632 113),Z6183,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3418,Z7036,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z760 15),Z4678,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1917,(R Z5243 u84 84),Z1917,Z1917⟩,⟨Z2870,Z6703,Z2870,Z2870⟩,⟨Z3613,Z7176,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3682,Z7224,(R u65 Z23 65)⟩,⟨(R Z885 u22 22),(R Z4722 u120 120),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u104 Z2007 104),(R Z5303 u84 84),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2956 113),Z6736,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3863,Z7376,(R u1 Z211 1)⟩,⟨Z1259,(R Z4837 u72 72),Z1259,Z1259⟩,⟨Z2319,(R Z5578 u120 120),Z2319,Z2319⟩,⟨Z3115,(R Z6838 u94 94),Z3115,Z3115⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4109 u76 76) u120 120),Z7658,(R Z483 u42 42)⟩,⟨Z1371,(R (R Z4976 u76 76) u120 120),Z1371,Z1371⟩,⟨(R u113 Z2527 113),Z5871,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3249 127),Z6962,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z690,(R (R Z4360 u87 87) u120 120),Z7852,Z690⟩,⟨Z1765,Z5125,Z1765,Z1765⟩,⟨(R Z2694 u120 120),(R Z6431 u108 108),(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3489,Z7081,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3730,Z7257,(R u1 Z40 1)⟩,⟨Z963,(R (R Z4749 u72 72) u76 76),Z963,Z963⟩,⟨(R u106 Z2110 106),(R Z5427 u87 87),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3002,Z6758,Z3002,Z3002⟩⟩,⟨⟨(R u38 Z262 38),Z3886,(R Z7480 u108 108),(R u38 Z262 38)⟩,⟨Z1291,(R Z4893 u72 72),Z1291,Z1291⟩,⟨Z2348,Z5641,Z2348,Z2348⟩,⟨(R u127 Z3154 127),Z6879,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z529 15),Z4172,(R Z7697 u94 94),(R u15 Z529 15)⟩,⟨Z1404,(R (R Z5018 u76 76) u120 120),Z1404,Z1404⟩,⟨(R u49 (R u34 Z2544 34) 49),Z6023,(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z6983 u94 94),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R Z720 u94 94),Z4454,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1815,Z5185,Z1815,Z1815⟩,⟨(R u113 Z2744 113),(R Z6531 u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3525,Z7116,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3765,(R Z7286 u108 108),(R u1 Z104 1)⟩,⟨(R Z992 u24 24),(R (R Z4778 u72 72) u84 84),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z2191,(R Z5486 u87 87),Z2191,Z2191⟩,⟨(R u63 Z3036 63),Z6781,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4028 u72 72),Z7597,(R u79 Z344 79)⟩,⟨Z1307,(R Z4915 u76 76),Z1307,Z1307⟩,⟨(R u106 Z2381 106),Z5763,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3198,Z6900,Z3198,Z3198⟩⟩,⟨⟨Z585,(R Z4204 u84 84),(R Z7730 u94 94),Z585⟩,⟨Z1464,(R Z5056 u76 76),Z1464,Z1464⟩,⟨(R u49 Z2595 49),Z6099,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3357,Z7015,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z741 15),Z4568,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1854,(R (R Z5220 u84 84) u87 87),Z1854,Z1854⟩,⟨(R u63 Z2808 63),Z6663,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3577,Z7151,Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z153,Z3828,Z7331,Z153⟩,⟨(R u88 (R u86 Z1114 86) 88),(R Z4813 u72 72),(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨Z2250,Z5511,Z2250,Z2250⟩,⟨Z3085,(R Z6818 u94 94),Z3085,Z3085⟩⟩,⟨⟨Z429,(R (R Z4062 u76 76) u87 87),Z7627,Z429⟩,⟨(R Z1336 u94 94),(R (R Z4952 u76 76) u87 87),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2475 u40 40),Z5823,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R Z3228 u94 94),(R Z6921 u94 94),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4250 u84 84),(R Z7811 u108 108),(R u79 Z648 79)⟩,⟨Z1510,(R Z5094 u87 87),Z1510,Z1510⟩,⟨(R u113 Z2636 113),Z6211,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3436,(R Z7042 u94 94),Z3436,Z3436⟩⟩,⟨⟨(R u15 Z767 15),Z4686,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1922 u102 102),(R Z5248 u84 84),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6714,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3635,(R Z7183 u108 108),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,(R Z7191 u94 94),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4698 u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 (R u34 Z1941 34) 38),(R Z5271 u84 84),(R u38 (R u34 Z1941 34) 38),(R u38 (R u34 Z1941 34) 38)⟩,⟨(R u49 Z2920 49),(R Z6720 u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z163,Z3841,Z7341,Z163⟩,⟨Z1142,(R Z4821 u72 72),Z1142,Z1142⟩,⟨Z2261,Z5528,Z2261,Z2261⟩,⟨Z3093,Z6825,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z446 65),(R Z4072 u76 76),Z7632,(R u65 Z446 65)⟩,⟨Z1341,(R (R Z4960 u76 76) u87 87),Z1341,Z1341⟩,⟨(R u104 Z2494 104),Z5858,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3235 63),Z6930,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4330 u87 87),Z7817,(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5102,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2660,Z6231,Z2660,Z2660⟩,⟨Z3454,Z7051,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3697,(R Z7233 u108 108),(R u65 Z28 65)⟩,⟨(R u86 Z907 86),(R (R (R Z4734 u72 72) u76 76) u84 84),(R u86 Z907 86),(R u86 Z907 86)⟩,⟨(R u104 Z2061 104),(R Z5308 u84 84),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z2976,Z6744,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z227 65),Z3875,Z7393,(R u65 Z227 65)⟩,⟨Z1267,(R Z4847 u72 72),Z1267,Z1267⟩,⟨Z2330,Z5583,Z2330,Z2330⟩,⟨(R Z3122 u108 108),Z6857,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4118 u76 76),(R Z7673 u108 108),(R u106 Z495 106)⟩,⟨(R Z1388 u95 95),(R Z4986 u76 76),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u113 Z2532 113),Z5967,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3260 127),Z6968,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z695,(R Z4368 u87 87),Z695,Z695⟩,⟨(R Z1791 u33 33),Z5151,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R (R Z2699 u84 84) u120 120),Z6459,(R (R Z2699 u84 84) u120 120),(R (R Z2699 u84 84) u120 120)⟩,⟨Z3498,Z7101,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3739,(R Z7267 u108 108),(R u34 (R u1 Z45 1) 34)⟩,⟨(R Z969 u87 87),(R Z4758 u72 72),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2135,(R (R Z5440 u87 87) u120 120),Z2135,Z2135⟩,⟨(R u106 Z3008 106),Z6763,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z3982 u72 72) u84 84),(R Z7573 u108 108),(R (R Z295 u72 72) u102 102)⟩,⟨Z1296,(R (R Z4898 u72 72) u120 120),Z1296,Z1296⟩,⟨(R u38 Z2357 38),(R Z5651 u120 120),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3166 127),Z6884,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4180 u120 120),(R Z7710 u94 94),(R u79 Z556 79)⟩,⟨(R Z1416 u32 32),(R Z5045 u76 76),(R Z1416 u32 32),(R Z1416 u32 32)⟩,⟨(R u49 (R u34 Z2549 34) 49),Z6043,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨Z3318,(R Z6989 u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z727 15),Z4464,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u34 Z1822 34),(R Z5190 u120 120),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u38 Z2756 38),Z6591,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3542,(R Z7124 u94 94),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3774,Z7291,(R u65 Z118 65)⟩,⟨Z1038,(R (R Z4783 u72 72) u84 84),Z1038,Z1038⟩,⟨Z2214,(R Z5498 u87 87),Z2214,Z2214⟩,⟨(R u127 Z3051 127),Z6792,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z4038 u72 72) u120 120),Z7604,(R Z375 u40 40)⟩,⟨Z1316,(R Z4920 u76 76),Z1316,Z1316⟩,⟨(R u106 Z2393 106),Z5777,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3208,(R Z6906 u94 94),Z3208,Z3208⟩⟩,⟨⟨Z590,(R Z4230 u84 84),(R Z7788 u108 108),Z590⟩,⟨Z1490,(R Z5063 u84 84),Z1490,Z1490⟩,⟨(R u49 Z2608 49),Z6135,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3395,(R Z7029 u108 108),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z748 79),Z4632,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1874 38),(R Z5227 u84 84),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u63 Z2823 63),(R Z6681 u108 108),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3591,(R Z7166 u108 108),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3656,Z7215,(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4708,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R u38 Z1948 38) u40 40),(R Z5275 u84 84),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u113 Z2940 113),Z6727,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3849,(R Z7349 u94 94),(R (R Z189 u72 72) u76 76)⟩,⟨(R Z1154 u24 24),(R Z4825 u72 72),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2265 u42 42),(R Z5548 u120 120),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨Z3097,(R Z6830 u94 94),Z3097,Z3097⟩⟩,⟨⟨(R u65 Z452 65),(R Z4092 u76 76),(R (R Z7638 u94 94) u108 108),(R u65 Z452 65)⟩,⟨Z1357,(R (R Z4964 u76 76) u87 87),Z1357,Z1357⟩,⟨(R u49 Z2510 49),(R Z5863 u120 120),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3239 63),(R Z6935 u94 94),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z677,(R Z4346 u87 87),(R Z7845 u108 108),Z677⟩,⟨(R u96 (R u88 Z1650 88) 96),Z5110,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨Z2667,Z6283,Z2667,Z2667⟩,⟨Z3460,(R Z7057 u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3716,Z7237,(R u65 Z32 65)⟩,⟨Z922,(R (R Z4739 u72 72) u76 76),Z922,Z922⟩,⟨(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120),(R Z5312 u84 84),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120)⟩,⟨(R Z2989 u42 42),Z6748,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u65 Z238 65),Z3879,Z7421,(R u65 Z238 65)⟩,⟨Z1283,(R Z4867 u72 72),Z1283,Z1283⟩,⟨Z2340,Z5592,Z2340,Z2340⟩,⟨(R u63 Z3127 63),Z6862,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z506 u76 76),Z4138,(R Z7680 u108 108),(R Z506 u76 76)⟩,⟨(R Z1393 u95 95),(R Z4990 u76 76),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u113 Z2536 113),(R Z5987 u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3266 63),Z6974,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z704,Z4406,Z704,Z704⟩,⟨Z1799,Z5155,Z1799,Z1799⟩,⟨(R u113 Z2727 113),(R Z6499 u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3505,Z7106,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3758,Z7271,(R u65 Z66 65)⟩,⟨Z978,(R Z4766 u72 72),Z978,Z978⟩,⟨(R u106 Z2181 106),(R Z5450 u87 87),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3013,(R Z6768 u94 94),Z3013,Z3013⟩⟩,⟨⟨(R u15 Z308 15),(R Z3994 u72 72),(R Z7579 u94 94),(R u15 Z308 15)⟩,⟨Z1300,(R (R Z4902 u72 72) u120 120),Z1300,Z1300⟩,⟨Z2364,Z5697,Z2364,Z2364⟩,⟨Z3184,(R Z6890 u94 94),Z3184,Z3184⟩⟩,⟨⟨Z568,(R (R Z4193 u84 84) u87 87),(R (R Z7723 u94 94) u108 108),Z568⟩,⟨(R u96 Z1433 96),(R Z5049 u76 76),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u113 Z2569 113),Z6067,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3325,Z7007,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z732 15),Z4492,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u34 Z1832 34),(R (R Z5210 u84 84) u87 87),(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u38 Z2767 38),(R Z6611 u108 108),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3559,Z7137,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3799,Z7303,(R u65 Z129 65)⟩,⟨(R u86 Z1058 86),(R (R Z4805 u72 72) u87 87),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2237 u108 108),(R (R Z5503 u87 87) u120 120),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3062 127),Z6810,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4046 u72 72),(R Z7618 u108 108),(R (R Z379 u24 24) u40 40)⟩,⟨Z1323,(R (R Z4925 u76 76) u84 84),Z1323,Z1323⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5782,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3215,(R Z6912 u108 108),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z622 15),(R Z4238 u84 84),Z7796,(R u15 Z622 15)⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z5069 u84 84),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u113 Z2622 113),Z6155,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3412,Z7033,Z3412,Z3412⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4648,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1911,(R Z5233 u84 84),Z1911,Z1911⟩,⟨(R u127 Z2849 127),Z6693,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3602,Z7172,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3677,Z7221,(R u65 Z20 65)⟩,⟨Z864,Z4716,Z864,Z864⟩,⟨(R Z2002 u40 40),(R Z5299 u84 84),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2952 113),Z6731,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z194,Z3860,Z7369,Z194⟩,⟨Z1239,(R Z4834 u72 72),Z1239,Z1239⟩,⟨Z2313,(R Z5574 u120 120),Z2313,Z2313⟩,⟨Z3108,(R Z6835 u94 94),Z3108,Z3108⟩⟩,⟨⟨Z471,(R Z4104 u76 76),(R Z7642 u94 94),Z471⟩,⟨Z1366,(R Z4971 u76 76),Z1366,Z1366⟩,⟨(R u49 (R Z2524 u33 33) 49),Z5868,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨(R u63 Z3245 63),Z6945,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨Z685,(R Z4354 u87 87),Z7849,Z685⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5114,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2671,Z6347,Z2671,Z2671⟩,⟨Z3465,Z7066,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3725,(R Z7245 u94 94),(R u1 Z37 1)⟩,⟨Z935,(R (R Z4746 u72 72) u76 76),Z935,Z935⟩,⟨(R (R Z2105 u33 33) u42 42),(R Z5423 u87 87),(R (R Z2105 u33 33) u42 42),(R (R Z2105 u33 33) u42 42)⟩,⟨(R u106 Z2994 106),(R Z6753 u94 94),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z249,Z3883,Z7430,Z249⟩,⟨Z1288,(R Z4890 u72 72),Z1288,Z1288⟩,⟨Z2344,Z5616,Z2344,Z2344⟩,⟨(R u127 Z3151 127),(R Z6876 u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4160,Z7684,(R u15 Z518 15)⟩,⟨Z1398,(R Z5001 u76 76),Z1398,Z1398⟩,⟨Z2541,(R Z6011 u108 108),Z2541,Z2541⟩,⟨(R u63 Z3272 63),Z6979,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z712,Z4422,Z712,Z712⟩,⟨Z1812,Z5179,Z1812,Z1812⟩,⟨(R u113 Z2738 113),(R Z6523 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3519,(R Z7113 u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z88,Z3762,(R Z7283 u108 108),Z88⟩,⟨Z985,(R (R Z4772 u72 72) u84 84),Z985,Z985⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),(R Z5472 u87 87),(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨(R u63 Z3024 63),Z6776,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4012 u72 72),(R Z7585 u94 94),(R u15 Z318 15)⟩,⟨Z1304,(R Z4907 u76 76),Z1304,Z1304⟩,⟨Z2377,(R Z5705 u120 120),Z2377,Z2377⟩,⟨Z3195,(R Z6896 u108 108),Z3195,Z3195⟩⟩,⟨⟨Z580,(R Z4198 u84 84),(R Z7727 u94 94),Z580⟩,⟨Z1454,(R Z5053 u76 76),Z1454,Z1454⟩,⟨(R u113 Z2576 113),Z6087,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3341,Z7012,Z3341,Z3341⟩⟩,⟨⟨(R u15 Z737 15),(R Z4502 u120 120),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1843 u40 40),(R (R Z5217 u84 84) u87 87),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u86 Z2797 86),Z6627,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3572,Z7146,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z146,Z3823,(R Z7327 u108 108),Z146⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R (R Z4810 u72 72) u87 87) u120 120),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2247,(R (R Z5507 u87 87) u120 120),Z2247,Z2247⟩,⟨Z3073,Z6815,Z3073,Z3073⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4054 u76 76) u84 84),(R Z7624 u108 108),(R u1 Z415 1)⟩,⟨Z1330,(R (R (R Z4934 u76 76) u84 84) u120 120),Z1330,Z1330⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5786 u120 120),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3225 u94 94),Z6916,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4244 u84 84) u120 120),(R Z7808 u108 108),(R u79 Z645 79)⟩,⟨(R Z1499 u95 95),(R Z5088 u87 87),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2633 113),Z6187,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3420,Z7037,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z762 15),Z4680,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1918 u102 102),(R (R Z5244 u84 84) u120 120),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2880 u40 40),Z6707,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3620,(R Z7177 u94 94),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3683,Z7225,(R u65 Z24 65)⟩,⟨(R Z886 u22 22),(R Z4724 u120 120),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R u104 Z2009 104),(R (R Z5304 u84 84) u120 120),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2958 113),(R Z6737 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3866,(R Z7389 u108 108),(R u1 Z213 1)⟩,⟨Z1260,(R Z4843 u72 72),Z1260,Z1260⟩,⟨Z2326,Z5579,Z2326,Z2326⟩,⟨(R Z3118 u108 108),(R Z6851 u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4110 u76 76) u120 120),(R Z7662 u108 108),(R Z484 u42 42)⟩,⟨Z1375,(R Z4978 u76 76),Z1375,Z1375⟩,⟨(R u113 Z2528 113),(R Z5872 u120 120),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3250 127),Z6963,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z691,(R Z4361 u87 87),Z691,Z691⟩,⟨(R Z1786 u33 33),Z5128,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R (R Z2695 u84 84) u120 120),Z6439,(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩,⟨Z3491,Z7095,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3732,Z7261,(R u1 Z41 1)⟩,⟨(R (R Z964 u84 84) u87 87),(R (R Z4750 u72 72) u76 76),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u106 Z2112 106),(R (R Z5428 u87 87) u120 120),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u106 Z3003 106),(R Z6759 u108 108),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u38 Z265 38),(R (R Z3974 u72 72) u76 76),(R Z7481 u108 108),(R u38 Z265 38)⟩,⟨Z1292,(R Z4894 u72 72),Z1292,Z1292⟩,⟨(R u38 Z2350 38),Z5643,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3162 127),Z6880,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4173,(R (R Z7700 u94 94) u108 108),(R u15 Z531 15)⟩,⟨Z1408,(R Z5019 u76 76),Z1408,Z1408⟩,⟨(R u49 Z2545 49),Z6027,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3296 127),(R Z6984 u94 94),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R Z721 u94 94),Z4456,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1817,Z5186,Z1817,Z1817⟩,⟨(R u113 Z2745 113),Z6571,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3536,Z7117,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z113,Z3767,Z7287,Z113⟩,⟨(R Z995 u24 24),(R (R Z4779 u72 72) u84 84),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2193,(R Z5487 u87 87),Z2193,Z2193⟩,⟨(R u63 Z3037 63),(R Z6782 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4030 u72 72),Z7599,(R (R Z349 u72 72) u87 87)⟩,⟨Z1308,(R Z4916 u76 76),Z1308,Z1308⟩,⟨Z2384,Z5767,Z2384,Z2384⟩,⟨Z3199,Z6901,Z3199,Z3199⟩⟩,⟨⟨Z586,(R Z4206 u84 84),(R Z7731 u94 94),Z586⟩,⟨Z1465,(R (R Z5058 u84 84) u87 87),Z1465,Z1465⟩,⟨(R u49 Z2596 49),Z6103,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3375,Z7025,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z742 79),Z4576,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 Z1863 104),(R (R Z5221 u84 84) u87 87),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u63 Z2811 63),Z6667,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3578,Z7161,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z158,Z3829,(R Z7332 u94 94),Z158⟩,⟨(R u88 (R u86 Z1115 86) 88),(R Z4814 u72 72),(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨Z2251,Z5517,Z2251,Z2251⟩,⟨Z3086,Z6820,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4064 u76 76) u87 87),Z7628,(R u65 Z434 65)⟩,⟨(R Z1337 u94 94),(R (R Z4953 u76 76) u87 87),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2476 u40 40),Z5828,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R Z3229 u94 94),Z6924,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4314 u87 87),Z7812,(R u79 Z656 79)⟩,⟨Z1519,(R Z5098 u87 87),Z1519,Z1519⟩,⟨Z2645,(R Z6215 u108 108),Z2645,Z2645⟩,⟨Z3437,Z7045,Z3437,Z3437⟩⟩,⟨⟨(R u96 (R u79 Z787 79) 96),Z4688,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u38 (R u34 Z1929 34) 38),(R Z5254 u84 84),(R u38 (R u34 Z1929 34) 38),(R u38 (R u34 Z1929 34) 38)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6715,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3637,Z7184,Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3647,(R Z7197 u108 108),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4700 u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 (R u34 Z1942 34) 38),(R Z5272 u84 84),(R u38 (R u34 Z1942 34) 38),(R u38 (R u34 Z1942 34) 38)⟩,⟨(R u49 Z2921 49),Z6723,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z164,Z3842,Z7342,Z164⟩,⟨(R Z1150 u24 24),(R Z4822 u72 72),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2262,(R Z5529 u120 120),Z2262,Z2262⟩,⟨Z3094,Z6826,Z3094,Z3094⟩⟩,⟨⟨(R u65 Z447 65),(R Z4074 u76 76),(R Z7634 u94 94),(R u65 Z447 65)⟩,⟨Z1343,(R (R Z4961 u76 76) u87 87),Z1343,Z1343⟩,⟨(R u104 Z2495 104),Z5859,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3236 63),Z6931,(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨Z669,(R Z4332 u87 87),(R Z7835 u108 108),Z669⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5105,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2664,Z6243,Z2664,Z2664⟩,⟨Z3455,Z7052,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3699,Z7234,(R u65 Z29 65)⟩,⟨(R u86 Z908 86),(R (R (R Z4736 u72 72) u76 76) u87 87),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u104 (R (R Z2078 u72 72) u102 102) 104),(R Z5309 u84 84),(R u104 (R (R Z2078 u72 72) u102 102) 104),(R u104 (R (R Z2078 u72 72) u102 102) 104)⟩,⟨Z2978,Z6745,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z232 65),Z3876,Z7395,(R u65 Z232 65)⟩,⟨Z1268,(R Z4863 u72 72),Z1268,Z1268⟩,⟨Z2331,(R Z5584 u120 120),Z2331,Z2331⟩,⟨(R Z3123 u108 108),(R Z6858 u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4120 u76 76),Z7676,(R u106 Z503 106)⟩,⟨(R Z1389 u95 95),(R Z4987 u76 76),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u113 Z2533 113),Z5971,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z6969,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z696,Z4370,Z696,Z696⟩,⟨Z1796,Z5152,Z1796,Z1796⟩,⟨Z2700,Z6463,Z2700,Z2700⟩,⟨Z3500,(R Z7102 u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3741,Z7268,(R u65 Z62 65)⟩,⟨Z972,(R Z4763 u72 72),Z972,Z972⟩,⟨(R u106 Z2168 106),(R Z5441 u87 87),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3009,Z6764,Z3009,Z3009⟩⟩,⟨⟨Z300,(R (R Z3984 u72 72) u84 84),Z7574,Z300⟩,⟨Z1297,(R Z4899 u72 72),Z1297,Z1297⟩,⟨Z2358,Z5652,Z2358,Z2358⟩,⟨Z3175,Z6886,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z557 79),Z4182,(R Z7711 u94 94),(R u79 Z557 79)⟩,⟨(R u96 Z1421 96),(R Z5046 u76 76),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u49 Z2550 49),Z6051,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3320,(R Z6990 u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z728 15),Z4466,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1826,Z5192,Z1826,Z1826⟩,⟨(R u38 Z2761 38),Z6595,(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3543,(R Z7125 u94 94),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3792,Z7292,(R u65 Z126 65)⟩,⟨(R Z1046 u22 22),(R (R Z4799 u72 72) u87 87),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2229,(R (R Z5500 u87 87) u120 120),Z2229,Z2229⟩,⟨(R u127 Z3056 127),Z6806,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4040 u72 72) u120 120),Z7609,(R (R Z376 u24 24) u40 40)⟩,⟨Z1317,(R (R (R Z4922 u76 76) u84 84) u87 87),Z1317,Z1317⟩,⟨(R Z2398 u102 102),Z5778,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3209,Z6908,Z3209,Z3209⟩⟩,⟨⟨Z591,(R Z4232 u84 84),(R Z7789 u108 108),Z591⟩,⟨Z1491,(R Z5065 u84 84),Z1491,Z1491⟩,⟨(R u49 Z2610 49),Z6139,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3397,(R Z7030 u108 108),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z750 79),Z4636,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1879 38),(R Z5230 u84 84),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u63 Z2824 63),(R Z6683 u108 108),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3593,Z7168,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3661,(R Z7216 u94 94),(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4710 u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1977,(R Z5276 u84 84),Z1977,Z1977⟩,⟨(R u113 Z2943 113),Z6728,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3854,(R Z7350 u94 94),(R (R Z190 u72 72) u84 84)⟩,⟨Z1235,(R Z4828 u72 72),Z1235,Z1235⟩,⟨(R Z2266 u42 42),Z5550,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3099,(R Z6831 u94 94),Z3099,Z3099⟩⟩,⟨⟨Z455,(R Z4098 u76 76),(R Z7639 u94 94),Z455⟩,⟨Z1362,(R (R Z4965 u76 76) u87 87),Z1362,Z1362⟩,⟨(R u49 Z2511 49),Z5864,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3240 63),Z6938,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z679,(R Z4348 u87 87),(R Z7846 u108 108),Z679⟩,⟨(R u96 (R u88 Z1652 88) 96),Z5111,(R u96 (R u88 Z1652 88) 96),(R u96 (R u88 Z1652 88) 96)⟩,⟨Z2668,Z6291,Z2668,Z2668⟩,⟨Z3462,(R Z7063 u108 108),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3719,(R Z7240 u94 94),(R u65 Z34 65)⟩,⟨Z925,(R (R Z4741 u72 72) u76 76),Z925,Z925⟩,⟨Z2083,(R Z5418 u87 87),Z2083,Z2083⟩,⟨(R Z2990 u42 42),Z6749,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u65 Z239 65),Z3880,Z7422,(R u65 Z239 65)⟩,⟨Z1285,(R Z4879 u72 72),Z1285,Z1285⟩,⟨Z2341,Z5594,Z2341,Z2341⟩,⟨(R u63 Z3128 63),(R Z6869 u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z512,Z4140,(R Z7681 u108 108),Z512⟩,⟨Z1394,(R Z4996 u76 76),Z1394,Z1394⟩,⟨(R u113 Z2537 113),Z5995,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3267 63),Z6976,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z706,Z4408,Z706,Z706⟩,⟨Z1800,Z5156,Z1800,Z1800⟩,⟨(R u113 Z2731 113),(R Z6503 u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3508,(R Z7107 u94 94),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3759,(R Z7278 u108 108),(R u65 Z67 65)⟩,⟨Z979,(R (R (R Z4769 u72 72) u84 84) u87 87),Z979,Z979⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),(R Z5469 u87 87),(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨Z3018,Z6771,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z309 15),(R Z3998 u72 72),(R Z7580 u94 94),(R u15 Z309 15)⟩,⟨Z1301,(R Z4903 u72 72),Z1301,Z1301⟩,⟨(R u38 Z2368 38),Z5700,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3186,Z6892,Z3186,Z3186⟩⟩,⟨⟨Z569,(R (R Z4194 u84 84) u87 87),(R (R Z7724 u94 94) u108 108),Z569⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5050 u76 76),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2571 113),Z6071,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3326,Z7008,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z734 15),Z4496,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u34 Z1833 34),(R (R Z5212 u84 84) u87 87),(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u38 Z2770 38),Z6615,(R u38 Z2770 38),(R u38 Z2770 38)⟩,⟨Z3560,Z7142,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3800,Z7304,(R u65 Z130 65)⟩,⟨(R u86 Z1059 86),(R (R Z4807 u72 72) u87 87),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R Z2238 u108 108),(R Z5504 u87 87),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3063 127),Z6812,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z406,(R Z4048 u72 72),Z7620,Z406⟩,⟨Z1324,(R (R Z4927 u76 76) u84 84),Z1324,Z1324⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5783 u120 120),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3217,Z6913,Z3217,Z3217⟩⟩,⟨⟨(R u15 Z630 15),(R Z4240 u84 84),Z7805,(R u15 Z630 15)⟩,⟨(R (R Z1495 u94 94) u95 95),(R (R Z5070 u84 84) u120 120),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u113 Z2623 113),Z6159,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3413,Z7034,Z3413,Z3413⟩⟩,⟨⟨Z758,Z4674,Z758,Z758⟩,⟨Z1912,(R Z5234 u84 84),Z1912,Z1912⟩,⟨(R (R Z2855 u87 87) u120 120),Z6695,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3603,Z7173,Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3679,(R Z7222 u108 108),(R u65 Z21 65)⟩,⟨Z878,Z4718,Z878,Z878⟩,⟨(R u104 Z2004 104),(R (R Z5300 u84 84) u120 120),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2953 113),Z6732,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3861,Z7371,(R u1 Z199 1)⟩,⟨Z1247,(R (R Z4835 u72 72) u120 120),Z1247,Z1247⟩,⟨Z2317,Z5576,Z2317,Z2317⟩,⟨Z3110,(R Z6836 u94 94),Z3110,Z3110⟩⟩,⟨⟨(R Z481 u42 42),(R Z4106 u76 76),(R Z7655 u108 108),(R Z481 u42 42)⟩,⟨Z1369,(R Z4973 u76 76),Z1369,Z1369⟩,⟨(R u113 Z2525 113),(R Z5869 u120 120),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3247 63),Z6959,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z688,(R Z4356 u87 87),Z7850,Z688⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5117,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2681,(R Z6405 u94 94),Z2681,Z2681⟩,⟨Z3467,Z7067,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3726,(R Z7246 u94 94),(R u1 Z38 1)⟩,⟨Z940,(R (R Z4747 u72 72) u76 76),Z940,Z940⟩,⟨(R (R Z2107 u33 33) u42 42),(R Z5425 u87 87),(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,⟨(R u106 Z2997 106),Z6755,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u38 Z251 38),Z3884,Z7459,(R u38 Z251 38)⟩,⟨Z1289,(R (R Z4891 u72 72) u120 120),Z1289,Z1289⟩,⟨Z2345,Z5626,Z2345,Z2345⟩,⟨(R u127 Z3152 127),(R Z6877 u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4166,Z7685,(R u15 Z519 15)⟩,⟨Z1402,(R Z5015 u76 76),Z1402,Z1402⟩,⟨(R u49 Z2542 49),Z6015,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3291 127),Z6980,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z715,Z4448,Z715,Z715⟩,⟨Z1813,Z5183,Z1813,Z1813⟩,⟨(R u113 Z2739 113),(R Z6525 u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3521,Z7114,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3763,(R Z7284 u108 108),(R u1 Z91 1)⟩,⟨Z986,(R (R Z4774 u72 72) u84 84),Z986,Z986⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),(R Z5484 u87 87),(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨(R u63 Z3025 63),Z6777,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4020 u72 72),(R Z7586 u94 94),(R u15 Z320 15)⟩,⟨Z1305,(R Z4908 u76 76),Z1305,Z1305⟩,⟨Z2378,Z5707,Z2378,Z2378⟩,⟨Z3196,Z6898,Z3196,Z3196⟩⟩,⟨⟨Z581,(R Z4200 u84 84),(R Z7728 u94 94),Z581⟩,⟨Z1455,(R (R Z5054 u76 76) u120 120),Z1455,Z1455⟩,⟨(R Z2593 u98 98),Z6091,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3345,Z7013,Z3345,Z3345⟩⟩,⟨⟨(R u15 Z738 15),Z4506,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u104 Z1850 104),(R (R Z5218 u84 84) u87 87),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z6655 u108 108),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3574,Z7149,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z147,Z3826,Z7329,Z147⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z4811 u72 72) u87 87),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2248,(R Z5508 u87 87),Z2248,Z2248⟩,⟨Z3075,Z6816,Z3075,Z3075⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4056 u76 76) u84 84),(R Z7625 u108 108),(R u1 Z424 1)⟩,⟨Z1334,(R (R Z4935 u76 76) u84 84),Z1334,Z1334⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5787 u120 120),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3226 u94 94),Z6919,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4245 u84 84),(R Z7809 u108 108),(R u79 Z646 79)⟩,⟨Z1506,(R Z5089 u87 87),Z1506,Z1506⟩,⟨(R u113 Z2634 113),(R Z6191 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3432,Z7040,Z3432,Z3432⟩⟩,⟨⟨(R u15 Z763 15),(R Z4682 u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1919 u102 102),(R Z5245 u84 84),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2881 u24 24),Z6711,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3632,Z7180,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3684,Z7226,(R u65 Z25 65)⟩,⟨(R Z887 u22 22),(R Z4726 u120 120),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u104 Z2010 104),(R Z5305 u84 84),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2961,Z6739,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z221 65),Z3868,(R Z7390 u108 108),(R u65 Z221 65)⟩,⟨Z1262,(R Z4844 u72 72),Z1262,Z1262⟩,⟨Z2327,Z5580,Z2327,Z2327⟩,⟨Z3119,Z6853,Z3119,Z3119⟩⟩,⟨⟨(R Z485 u42 42),(R (R Z4112 u76 76) u120 120),Z7663,(R Z485 u42 42)⟩,⟨Z1376,(R Z4979 u76 76),Z1376,Z1376⟩,⟨(R u113 Z2529 113),Z5955,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3253 127),Z6965,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z692,(R Z4362 u87 87),Z692,Z692⟩,⟨(R Z1787 u33 33),Z5134,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R (R Z2696 u84 84) u120 120),Z6445,(R (R Z2696 u84 84) u120 120),(R (R Z2696 u84 84) u120 120)⟩,⟨Z3493,(R Z7096 u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3733,Z7262,(R u34 (R u1 Z42 1) 34)⟩,⟨(R (R Z965 u84 84) u87 87),(R (R Z4751 u72 72) u84 84),(R (R Z965 u84 84) u87 87),(R (R Z965 u84 84) u87 87)⟩,⟨(R u106 Z2113 106),(R Z5429 u87 87),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3004,Z6760,Z3004,Z3004⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z3976 u72 72) u76 76),Z7486,(R Z268 u22 22)⟩,⟨Z1293,(R (R Z4895 u72 72) u120 120),Z1293,Z1293⟩,⟨Z2351,(R Z5647 u120 120),Z2351,Z2351⟩,⟨(R u127 Z3163 127),Z6881,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4174,(R Z7702 u94 94),(R u79 Z550 79)⟩,⟨Z1409,(R Z5020 u76 76),Z1409,Z1409⟩,⟨(R u49 Z2546 49),Z6031,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z6986 u94 94),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R Z722 u94 94),(R Z4458 u120 120),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1818,(R Z5187 u120 120),Z1818,Z1818⟩,⟨Z2750,Z6579,Z2750,Z2750⟩,⟨Z3538,(R Z7119 u94 94),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3769,Z7288,(R u65 Z115 65)⟩,⟨(R Z996 u24 24),(R (R Z4780 u72 72) u84 84),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z2204,(R Z5495 u87 87),Z2204,Z2204⟩,⟨(R u127 Z3045 127),Z6785,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z354,(R Z4032 u72 72),(R Z7600 u108 108),Z354⟩,⟨Z1310,(R Z4917 u76 76),Z1310,Z1310⟩,⟨(R u106 Z2386 106),Z5774,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3200,Z6902,Z3200,Z3200⟩⟩,⟨⟨Z587,(R Z4213 u84 84),(R Z7732 u94 94),Z587⟩,⟨Z1469,(R Z5059 u84 84),Z1469,Z1469⟩,⟨(R u49 Z2597 49),Z6107,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3392,Z7026,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z743 79),(R Z4580 u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5222 u84 84),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u63 Z2814 63),Z6671,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3579,(R Z7163 u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z159,Z3830,(R Z7338 u108 108),Z159⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4816 u72 72),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2252,(R Z5518 u120 120),Z2252,Z2252⟩,⟨Z3087,Z6821,Z3087,Z3087⟩⟩,⟨⟨(R u65 Z437 65),(R Z4066 u76 76),Z7629,(R u65 Z437 65)⟩,⟨Z1338,(R (R Z4954 u76 76) u87 87),Z1338,Z1338⟩,⟨Z2477,(R Z5835 u120 120),Z2477,Z2477⟩,⟨(R u63 Z3232 63),(R Z6927 u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4318 u87 87),Z7813,(R u79 Z657 79)⟩,⟨(R (R Z1521 u22 22) u32 32),(R (R Z5099 u87 87) u120 120),(R (R Z1521 u22 22) u32 32),(R (R Z1521 u22 22) u32 32)⟩,⟨Z2647,Z6219,Z2647,Z2647⟩,⟨Z3439,(R Z7048 u108 108),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z788 79),Z4690,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 (R u34 Z1930 34) 38),(R (R Z5255 u84 84) u120 120),(R u38 (R u34 Z1930 34) 38),(R u38 (R u34 Z1930 34) 38)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6716,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3639,Z7185,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3649,Z7199,(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4702,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 (R u34 Z1943 34) 38),(R Z5273 u84 84),(R u38 (R u34 Z1943 34) 38),(R u38 (R u34 Z1943 34) 38)⟩,⟨(R u49 Z2932 49),Z6725,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z165,Z3847,(R Z7344 u94 94),Z165⟩,⟨(R Z1151 u24 24),(R (R Z4823 u72 72) u120 120),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2263 u42 42),Z5546,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3095,Z6827,Z3095,Z3095⟩⟩,⟨⟨(R u65 Z449 65),(R Z4076 u76 76),(R Z7635 u94 94),(R u65 Z449 65)⟩,⟨Z1355,(R (R Z4962 u76 76) u87 87),Z1355,Z1355⟩,⟨(R Z2503 u108 108),(R Z5860 u120 120),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3237 63),Z6933,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z671,(R Z4338 u87 87),(R Z7843 u108 108),Z671⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5107,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2665,(R Z6275 u108 108),Z2665,Z2665⟩,⟨Z3456,Z7055,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3703,Z7235,(R u65 Z30 65)⟩,⟨(R Z914 u84 84),(R (R Z4737 u72 72) u76 76),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120),(R (R Z5310 u84 84) u120 120),(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120)⟩,⟨(R Z2986 u42 42),Z6746,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z233 65),Z3877,Z7396,(R u65 Z233 65)⟩,⟨Z1273,(R (R Z4865 u72 72) u120 120),Z1273,Z1273⟩,⟨Z2338,(R Z5585 u120 120),Z2338,Z2338⟩,⟨Z3124,Z6860,Z3124,Z3124⟩⟩,⟨⟨(R u106 Z504 106),(R Z4122 u84 84),(R Z7678 u108 108),(R u106 Z504 106)⟩,⟨(R Z1390 u95 95),(R (R Z4988 u76 76) u120 120),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u113 Z2534 113),Z5979,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3264,Z6970,Z3264,Z3264⟩⟩,⟨⟨Z697,Z4400,Z697,Z697⟩,⟨Z1797,Z5153,Z1797,Z1797⟩,⟨(R u49 Z2707 49),Z6483,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3501,Z7104,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3749,Z7269,(R u65 Z63 65)⟩,⟨Z973,(R Z4764 u72 72),Z973,Z973⟩,⟨(R u106 Z2169 106),(R Z5442 u87 87),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u106 Z3010 106),Z6766,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z3990 u72 72) u87 87),Z7575,(R u15 Z302 15)⟩,⟨Z1298,(R Z4900 u72 72),Z1298,Z1298⟩,⟨(R u38 Z2362 38),(R Z5669 u120 120),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3177,Z6888,Z3177,Z3177⟩⟩,⟨⟨(R Z562 u76 76),Z4184,(R Z7720 u94 94),(R Z562 u76 76)⟩,⟨Z1424,(R Z5047 u76 76),Z1424,Z1424⟩,⟨(R u49 (R u34 Z2551 34) 49),Z6055,(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨Z3323,(R Z6991 u94 94),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z730 15),Z4468,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1827,(R (R Z5208 u84 84) u87 87),Z1827,Z1827⟩,⟨Z2764,Z6599,Z2764,Z2764⟩,⟨Z3553,(R Z7126 u94 94),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3793,Z7294,(R u65 Z127 65)⟩,⟨(R Z1048 u22 22),(R (R Z4800 u72 72) u87 87),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2235,(R Z5501 u87 87),Z2235,Z2235⟩,⟨(R u127 Z3057 127),(R Z6807 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4042 u72 72),Z7610,(R (R Z377 u24 24) u40 40)⟩,⟨Z1318,(R (R Z4923 u76 76) u84 84),Z1318,Z1318⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5779,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3211,Z6909,Z3211,Z3211⟩⟩,⟨⟨Z618,(R Z4234 u84 84),(R Z7790 u108 108),Z618⟩,⟨Z1492,(R Z5067 u84 84),Z1492,Z1492⟩,⟨Z2619,Z6147,Z2619,Z2619⟩,⟨Z3399,Z7031,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z751 79),(R Z4640 u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1880 38),(R Z5231 u84 84),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u63 Z2826 63),(R Z6687 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3595,Z7170,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3666,Z7218,(R (R u1 Z18 1) u33 33)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4712 u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1999 u40 40),(R (R Z5289 u84 84) u120 120),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2946 113),Z6729,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3858,(R Z7351 u94 94),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1236,(R Z4832 u72 72),Z1236,Z1236⟩,⟨(R Z2268 u42 42),(R Z5563 u120 120),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3101,(R Z6833 u94 94),Z3101,Z3101⟩⟩,⟨⟨Z459,(R Z4100 u76 76),(R Z7640 u94 94),Z459⟩,⟨Z1363,(R Z4966 u76 76),Z1363,Z1363⟩,⟨(R u49 Z2515 49),Z5865,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3241 63),(R Z6941 u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z682,(R Z4350 u87 87),(R Z7847 u108 108),Z682⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),(R Z5112 u120 120),(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨Z2669,(R Z6307 u94 94),Z2669,Z2669⟩,⟨Z3463,Z7064,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z35,Z3722,(R (R Z7243 u94 94) u108 108),Z35⟩,⟨Z926,(R (R Z4743 u72 72) u76 76),Z926,Z926⟩,⟨Z2096,(R Z5419 u87 87),Z2096,Z2096⟩,⟨(R Z2991 u42 42),Z6751,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z244,Z3881,(R Z7423 u94 94),Z244⟩,⟨Z1286,(R (R Z4880 u72 72) u120 120),Z1286,Z1286⟩,⟨Z2342,Z5596,Z2342,Z2342⟩,⟨(R u63 Z3136 63),Z6872,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4149,Z7682,(R u15 Z513 15)⟩,⟨Z1396,(R Z4998 u76 76),Z1396,Z1396⟩,⟨(R u113 Z2538 113),Z5999,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3269 63),(R Z6977 u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z708,(R Z4410 u120 120),Z708,Z708⟩,⟨Z1808,Z5168,Z1808,Z1808⟩,⟨(R u113 Z2732 113),(R (R Z6515 u94 94) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3510,Z7109,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3760,Z7280,(R u65 Z69 65)⟩,⟨Z980,(R (R Z4770 u72 72) u84 84),Z980,Z980⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R Z5470 u87 87) u120 120),(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨(R u63 Z3019 63),(R Z6774 u108 108),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4000 u72 72),(R (R Z7583 u94 94) u108 108),(R u15 Z315 15)⟩,⟨Z1302,(R (R Z4904 u76 76) u84 84),Z1302,Z1302⟩,⟨(R Z2371 u42 42),(R Z5702 u120 120),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3188,Z6893,Z3188,Z3188⟩⟩,⟨⟨Z578,(R (R Z4196 u84 84) u87 87),(R (R Z7725 u94 94) u108 108),Z578⟩,⟨Z1447,(R (R Z5051 u76 76) u120 120),Z1447,Z1447⟩,⟨(R u113 Z2572 113),Z6079,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3327,Z7010,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z735 15),Z4498,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u34 Z1834 34),(R (R Z5214 u84 84) u87 87),(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R Z2775 u22 22),Z6619,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3563,Z7143,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z139,Z3813,(R Z7321 u94 94),Z139⟩,⟨(R Z1075 u87 87),(R (R Z4808 u72 72) u87 87),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R Z2240 u108 108),(R Z5505 u87 87),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3068,(R Z6813 u108 108),Z3068,Z3068⟩⟩,⟨⟨(R u1 Z408 1),(R Z4050 u76 76),Z7621,(R u1 Z408 1)⟩,⟨Z1328,(R (R Z4931 u76 76) u84 84),Z1328,Z1328⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5784,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3220,Z6914,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4241 u84 84) u120 120),Z7806,(R u15 Z632 15)⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5071 u84 84),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u113 Z2624 113),Z6163,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3417,Z7035,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z759 15),Z4676,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1913,(R Z5237 u84 84),Z1913,Z1913⟩,⟨Z2860,Z6699,Z2860,Z2860⟩,⟨Z3604,Z7175,Z3604,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3680,Z7223,(R u65 Z22 65)⟩,⟨Z879,Z4720,Z879,Z879⟩,⟨(R u104 Z2006 104),(R Z5301 u84 84),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2955 113),Z6735,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3862,Z7375,(R u1 Z200 1)⟩,⟨Z1248,(R Z4836 u72 72),Z1248,Z1248⟩,⟨Z2318,Z5577,Z2318,Z2318⟩,⟨Z3112,(R Z6837 u94 94),Z3112,Z3112⟩⟩,⟨⟨(R Z482 u42 42),(R Z4108 u76 76),Z7657,(R Z482 u42 42)⟩,⟨Z1370,(R Z4975 u76 76),Z1370,Z1370⟩,⟨(R u113 Z2526 113),(R Z5870 u120 120),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3248 127),(R Z6960 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z689,(R (R Z4358 u87 87) u120 120),Z7851,Z689⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u42 42),Z5123,(R (R u34 (R Z1736 u33 33) 34) u42 42),(R (R u34 (R Z1736 u33 33) 34) u42 42)⟩,⟨Z2687,(R Z6407 u94 94),Z2687,Z2687⟩,⟨Z3488,Z7080,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3729,(R Z7247 u94 94),(R u34 (R u1 Z39 1) 34)⟩,⟨Z941,(R (R (R Z4748 u72 72) u76 76) u120 120),Z941,Z941⟩,⟨(R (R Z2108 u33 33) u42 42),(R Z5426 u87 87),(R (R Z2108 u33 33) u42 42),(R (R Z2108 u33 33) u42 42)⟩,⟨(R u106 Z3001 106),Z6756,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u38 Z260 38),Z3885,Z7466,(R u38 Z260 38)⟩,⟨Z1290,(R Z4892 u72 72),Z1290,Z1290⟩,⟨Z2347,Z5639,Z2347,Z2347⟩,⟨(R u127 Z3153 127),Z6878,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4168,Z7687,(R u15 Z524 15)⟩,⟨Z1403,(R Z5017 u76 76),Z1403,Z1403⟩,⟨(R u49 Z2543 49),Z6019,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3293 127),Z6981,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z718 u94 94),Z4450,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1814,(R Z5184 u120 120),Z1814,Z1814⟩,⟨(R u113 Z2743 113),(R Z6527 u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3524,Z7115,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3764,(R Z7285 u108 108),(R u1 Z92 1)⟩,⟨Z990,(R (R Z4776 u72 72) u84 84),Z990,Z990⟩,⟨Z2189,(R (R Z5485 u87 87) u120 120),Z2189,Z2189⟩,⟨(R u63 Z3031 63),Z6778,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4026 u72 72),(R Z7587 u94 94),(R u79 Z341 79)⟩,⟨Z1306,(R Z4911 u76 76),Z1306,Z1306⟩,⟨(R u106 Z2380 106),Z5762,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3197,Z6899,Z3197,Z3197⟩⟩,⟨⟨Z583,(R Z4202 u84 84),(R Z7729 u94 94),Z583⟩,⟨Z1456,(R (R Z5055 u76 76) u120 120),Z1456,Z1456⟩,⟨Z2594,Z6095,Z2594,Z2594⟩,⟨Z3352,Z7014,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z739 15),Z4508,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u104 Z1851 104),(R (R (R Z5219 u84 84) u87 87) u120 120),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2806,Z6659,Z2806,Z2806⟩,⟨Z3575,Z7150,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z152,Z3827,Z7330,Z152⟩,⟨(R u86 Z1108 86),(R (R Z4812 u72 72) u87 87),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2249,Z5509,Z2249,Z2249⟩,⟨Z3084,Z6817,Z3084,Z3084⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4061 u76 76) u87 87),(R Z7626 u108 108),(R u1 Z426 1)⟩,⟨(R Z1335 u94 94),(R (R Z4936 u76 76) u84 84),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2454,Z5788,Z2454,Z2454⟩,⟨(R Z3227 u94 94),Z6920,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4246 u84 84),(R Z7810 u108 108),(R u79 Z647 79)⟩,⟨Z1507,(R Z5092 u87 87),Z1507,Z1507⟩,⟨(R u113 Z2635 113),Z6199,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3434,Z7041,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z765 15),(R Z4684 u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1920 u102 102),(R Z5246 u84 84),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6713,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3633,Z7182,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3686,(R Z7227 u94 94),(R u65 Z26 65)⟩,⟨Z888,Z4732,Z888,Z888⟩,⟨(R u104 Z2013 104),(R Z5306 u84 84),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2965,Z6742,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z225 65),Z3873,(R Z7391 u108 108),(R u65 Z225 65)⟩,⟨Z1264,(R Z4845 u72 72),Z1264,Z1264⟩,⟨Z2328,(R Z5581 u120 120),Z2328,Z2328⟩,⟨(R Z3120 u108 108),Z6854,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z491,(R Z4114 u76 76),Z7664,Z491⟩,⟨Z1377,(R Z4981 u76 76),Z1377,Z1377⟩,⟨(R u113 Z2530 113),Z5959,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3254 127),(R Z6966 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z693,(R Z4364 u87 87),Z693,Z693⟩,⟨(R Z1788 u33 33),(R Z5135 u120 120),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R Z2697 u84 84),Z6447,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3495,Z7098,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3735,Z7263,(R u1 Z43 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z4753 u72 72) u87 87),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u106 Z2115 106),(R Z5430 u87 87),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u106 Z3005 106),Z6761,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u86 Z281 86),(R Z3978 u72 72),Z7488,(R u86 Z281 86)⟩,⟨Z1294,(R Z4896 u72 72),Z1294,Z1294⟩,⟨Z2352,Z5648,Z2352,Z2352⟩,⟨(R u127 Z3164 127),Z6882,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4176,(R Z7706 u94 94),(R u79 Z551 79)⟩,⟨Z1410,(R Z5043 u76 76),Z1410,Z1410⟩,⟨(R u49 (R u34 Z2547 34) 49),Z6035,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R (R Z6987 u94 94) u108 108),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R Z723 u94 94),(R Z4460 u120 120),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u34 Z1820 34),Z5188,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨Z2753,(R Z6583 u108 108),Z2753,Z2753⟩,⟨Z3539,(R Z7120 u94 94),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3771,Z7289,(R u65 Z116 65)⟩,⟨Z1023,(R (R (R Z4781 u72 72) u84 84) u120 120),Z1023,Z1023⟩,⟨Z2210,(R (R Z5496 u87 87) u120 120),Z2210,Z2210⟩,⟨(R u127 Z3049 127),Z6790,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z364,(R Z4034 u72 72),Z7601,Z364⟩,⟨Z1311,(R (R Z4918 u76 76) u120 120),Z1311,Z1311⟩,⟨(R u106 Z2387 106),Z5775,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3201,Z6904,Z3201,Z3201⟩⟩,⟨⟨Z588,(R Z4216 u84 84),Z7774,Z588⟩,⟨Z1470,(R Z5060 u84 84),Z1470,Z1470⟩,⟨(R u49 Z2598 49),Z6119,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3393,(R Z7027 u108 108),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z744 79),Z4588,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1871,(R Z5223 u84 84),Z1871,Z1871⟩,⟨(R u63 Z2815 63),(R Z6675 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3585,(R Z7164 u108 108),Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z160,Z3831,Z7339,Z160⟩,⟨(R (R u86 Z1127 86) u94 94),(R Z4818 u72 72),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨Z2259,Z5520,Z2259,Z2259⟩,⟨Z3091,Z6823,Z3091,Z3091⟩⟩,⟨⟨(R u65 Z440 65),(R Z4068 u76 76),Z7630,(R u65 Z440 65)⟩,⟨(R Z1339 u94 94),(R (R Z4956 u76 76) u87 87),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2478 u40 40),Z5853,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3233 63),Z6928,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4320 u87 87),Z7815,(R u79 Z658 79)⟩,⟨(R (R Z1522 u22 22) u32 32),(R Z5100 u87 87),(R (R Z1522 u22 22) u32 32),(R (R Z1522 u22 22) u32 32)⟩,⟨Z2654,Z6223,Z2654,Z2654⟩,⟨Z3451,Z7049,Z3451,Z3451⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4692,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u38 (R u34 Z1931 34) 38),(R Z5256 u84 84),(R u38 (R u34 Z1931 34) 38),(R u38 (R u34 Z1931 34) 38)⟩,⟨Z2912,Z6718,Z2912,Z2912⟩,⟨Z3641,Z7186,Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34715 ok34715)
