import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s32705 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3408255) (lf 828760195219259442) (lf 155653)) (node (lf 32439284441139) (lf 783712100156768284) (lf 32439284441139) (lf 32439284441139)) (node (lf 66526426882121) (lf 9150593986731289870426) (lf 66526426882121) (lf 66526426882121)) (node (lf 66528305946681) (lf 81371108376588) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1140973579) (lf 10939269160) (lf 7748542345840383574084) (lf 1140973579)) (node (lf 4362543157) (lf 1080962874132037672) (lf 4362543157) (lf 4362543157)) (node (lf 12987084341976450662432) (lf 1004410478975811604) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2056415) (lf 120952453791756) (lf 2056415) (lf 2056415))) (node (node (lf 729109) (lf 102265520652346) (lf 729109) (lf 729109)) (node (lf 1026930679425286276) (lf 9298086850338686091310) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66528037642313) (lf 1098983323579875366) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195173) (lf 909808494495481876) (lf 3195173) (lf 3195173))) (node (node (lf 6510092321) (lf 1135030264486920288) (lf 6510092321) (lf 6510092321)) (node (lf 16040714439) (lf 1008916274136809536) (lf 16040714439) (lf 16040714439)) (node (lf 17248952553) (lf 1099000917779185732) (lf 17248952553) (lf 17248952553)) (node (lf 3424599) (lf 1044950569250865188) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597587) (lf 837759150552727568) (lf 8117477217419641045042) (lf 1597587)) (node (lf 31339638579221) (lf 7600869292068403839004) (lf 31339638579221) (lf 31339638579221)) (node (lf 121510733439131) (lf 6375637004) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153058410315186360) (lf 882796790993436684) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 2214731789) (lf 131954482479144) (lf 7748542346939895201862) (lf 2214731789)) (node (lf 1531963) (lf 117653516058664) (lf 1531963) (lf 1531963)) (node (lf 1876163) (lf 81371108990996) (lf 1876163) (lf 1876163)) (node (lf 8657969217) (lf 945837291111481364) (lf 8657969217) (lf 8657969217))) (node (node (lf 14698111115) (lf 119859854393408) (lf 14698111115) (lf 14698111115)) (node (lf 8486430125394151096454) (lf 981883680853590068) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136905372803273) (lf 882803389875388466) (lf 136905372803273) (lf 136905372803273)) (node (lf 3457327) (lf 801731996492808228) (lf 3457327) (lf 3457327))) (node (node (lf 88255274414891845003001860) (lf 963849490866176016) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1080987069697294480) (lf 1135026961187029056) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16577880275) (lf 122609103208522) (lf 16577880275) (lf 16577880275)) (node (lf 3440993) (lf 7231952430489609371686) (lf 3440993) (lf 3440993)))) (node (node (node (lf 319495) (lf 1116999919636250640) (lf 7305793459875714990136) (lf 319495)) (node (lf 16443154611) (lf 8043681221830785957916) (lf 16443154611) (lf 16443154611)) (node (lf 8389369947) (lf 122609103093772) (lf 8389369947) (lf 8389369947)) (node (lf 9298289549712696230074) (lf 97863783038988) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12013707411) (lf 981891932828155950) (lf 945866978328461386) (lf 12013707411)) (node (lf 16980074653) (lf 1117005965339246632) (lf 16980074653) (lf 16980074653)) (node (lf 7852630117) (lf 111063492804644) (lf 7852630117) (lf 7852630117)) (node (lf 3318163) (lf 909808493555695636) (lf 3318163) (lf 3318163))) (node (node (lf 14832345237) (lf 1135017068199903304) (lf 14832345237) (lf 14832345237)) (node (lf 15638012103) (lf 8265105214304626065460) (lf 15638012103) (lf 15638012103)) (node (lf 8389501035) (lf 1004413779926663224) (lf 8389501035) (lf 8389501035)) (node (lf 3375425) (lf 882803388063301668) (lf 3375425) (lf 3375425))) (node (node (lf 1035927981531652258) (lf 9297969740255699828752) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16443482323) (lf 9150548940839411433544) (lf 16443482323) (lf 16443482323)) (node (lf 16712114419) (lf 120952655151192) (lf 16712114419) (lf 16712114419)) (node (lf 3244397) (lf 1044926379995103270) (lf 3244397) (lf 3244397)))) (node (node (node (lf 598057) (lf 981874339434151964) (lf 945857084065988664) (lf 598057)) (node (lf 135802102669479) (lf 9298167905236374257692) (lf 135802102669479) (lf 135802102669479)) (node (lf 16980353181) (lf 134155384815628) (lf 16980353181) (lf 16980353181)) (node (lf 1056891) (lf 107759387836428) (lf 1056891) (lf 1056891))) (node (node (lf 10537312389) (lf 1008913530995081268) (lf 1044950569519480914) (lf 10537312389)) (node (lf 11806492703664705568800) (lf 8264952088618760306734) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7986798631) (lf 134153237332004) (lf 7986798631) (lf 7986798631)) (node (lf 3178773) (lf 7748461254658811691028) (lf 3178773) (lf 3178773))) (node (node (lf 1237135) (lf 1117010366271782998) (lf 1237135) (lf 1237135)) (node (lf 7315480645) (lf 1116992771199598646) (lf 7315480645) (lf 7315480645)) (node (lf 16040911055) (lf 945863686705791044) (lf 16040911055) (lf 16040911055)) (node (lf 3293511) (lf 909834881834975268) (lf 3293511) (lf 3293511))) (node (node (lf 10994736881380117200906) (lf 8855337954478412857360) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 48934106587159) (lf 8855419053356566134862) (lf 48934106587159) (lf 48934106587159)) (node (lf 7986798647) (lf 127556167499880) (lf 7986798647) (lf 7986798647)) (node (lf 3408249) (lf 909834881834975274) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 548883) (lf 98966985793588) (lf 882803389405626418) (lf 548883)) (node (lf 92487031319405306755432466) (lf 900805692213231644) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 6510288969) (lf 9298240000213807661152) (lf 6510288969) (lf 6510288969)) (node (lf 113643749955258445145505848) (lf 101158828146700) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 5301723143) (lf 109955995164712) (lf 909834884116725828) (lf 5301723143)) (node (lf 4362543145) (lf 900819985864507432) (lf 4362543145) (lf 4362543145)) (node (lf 1153045214564941984) (lf 909808494965243924) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2023615) (lf 1044956066809085964) (lf 2023615) (lf 2023615))) (node (node (lf 10330573028833030750228) (lf 1008908582051905594) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 98531217821735768226848834) (lf 9298140893534214635566) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 108807751488355205487820872) (lf 107758515421226) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3326245) (lf 9002920916466635718676) (lf 3326245) (lf 3326245))) (node (node (lf 123156108116112) (lf 1135043456478969976) (lf 123156108116112) (lf 123156108116112)) (node (lf 13893181585) (lf 963883575726948416) (lf 13893181585) (lf 13893181585)) (node (lf 1990771) (lf 122608834773062) (lf 1990771) (lf 1990771)) (node (lf 3211609) (lf 134148203937828) (lf 3211609) (lf 3211609)))) (node (node (node (lf 172037) (lf 900827137522073616) (lf 8117513246216660074546) (lf 172037)) (node (lf 64324987412501) (lf 9150395794262824747036) (lf 64324987412501) (lf 64324987412501)) (node (lf 138003407855819) (lf 105015306240012) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615707) (lf 1044926379994693644) (lf 8389615707) (lf 8389615707))) (node (node (lf 1204243) (lf 138551552344104) (lf 945864779305205830) (lf 1204243)) (node (lf 11585104751532957909018) (lf 136347495432232) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1892547) (lf 122606686879780) (lf 1892547) (lf 1892547)) (node (lf 17249050849) (lf 81371108507668) (lf 17249050849) (lf 17249050849))) (node (node (lf 15944730714125) (lf 131954482479168) (lf 15944730714125) (lf 15944730714125)) (node (lf 48933166964805) (lf 1135006070465888308) (lf 48933166964805) (lf 48933166964805)) (node (lf 1117020816129425608) (lf 1004418177570586674) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3309875) (lf 945847186716147748) (lf 3309875) (lf 3309875))) (node (node (lf 25841275035655) (lf 1116971880478474256) (lf 25841275035655) (lf 25841275035655)) (node (lf 63227757748243) (lf 1117024657037197376) (lf 63227757748243) (lf 63227757748243)) (node (lf 16309182643) (lf 122609103372362) (lf 16309182643) (lf 16309182643)) (node (lf 3539297) (lf 828753598149492774) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11208351879) (lf 783715955829489692) (lf 8117450199120411656248) (lf 11208351879)) (node (lf 134702591025301) (lf 9298059818845317169180) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510321693) (lf 12818513932) (lf 6510321693) (lf 6510321693)) (node (lf 68727329366109) (lf 909828284765110284) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12013756563) (lf 1116988376039227438) (lf 1044946171204403274) (lf 12013756563)) (node (lf 2072733) (lf 1117010363385823272) (lf 2072733) (lf 2072733)) (node (lf 7852564517) (lf 115455096930340) (lf 7852564517) (lf 7852564517)) (node (lf 3211529) (lf 7231925398996240449556) (lf 3211529) (lf 3211529))) (node (node (lf 221199) (lf 1008919577168183374) (lf 221199) (lf 221199)) (node (lf 6107553867) (lf 8855419039062914973748) (lf 6107553867) (lf 6107553867)) (node (lf 1957999) (lf 122607895248952) (lf 1957999) (lf 1957999)) (node (lf 3506497) (lf 97862440861732) (lf 3506497) (lf 3506497))) (node (node (lf 31338833174565) (lf 900799095143661584) (lf 31338833174565) (lf 31338833174565)) (node (lf 16443400341) (lf 9298140907827865796680) (lf 16443400341) (lf 16443400341)) (node (lf 16712114405) (lf 127558314950744) (lf 16712114405) (lf 16712114405)) (node (lf 3408241) (lf 1044926380263669798) (lf 3408241) (lf 3408241)))) (node (node (node (lf 2885787659) (lf 1080953531236483100) (lf 1098979471933505592) (lf 2885787659)) (node (lf 135801968320663) (lf 95661806960680) (lf 135801968320663) (lf 135801968320663)) (node (lf 778331) (lf 860278798225293332) (lf 778331) (lf 778331)) (node (lf 1007727) (lf 990900775847247884) (lf 1007727) (lf 1007727))) (node (node (lf 1237015) (lf 100066497396790) (lf 127550597431384) (lf 1237015)) (node (lf 581699) (lf 927837185984954414) (lf 581699) (lf 581699)) (node (lf 15638257863) (lf 860288695038050342) (lf 15638257863) (lf 15638257863)) (node (lf 3490073) (lf 828743702544842772) (lf 3490073) (lf 3490073))) (node (node (lf 1826959) (lf 1008926174237950042) (lf 1826959) (lf 1826959)) (node (lf 7315480589) (lf 900822184887844922) (lf 7315480589) (lf 7315480589)) (node (lf 1974385) (lf 107758515585092) (lf 1974385) (lf 1974385)) (node (lf 3359055) (lf 107759387836452) (lf 3359055) (lf 3359055))) (node (node (lf 11142328850567594852366) (lf 8265069165716397735952) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 103367511432038939215151126) (lf 9298167932724164952142) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130791) (lf 1099005860212703327) (lf 16712130791) (lf 16712130791)) (node (lf 3506553) (lf 111056580591658) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1204357) (lf 734172510832263184) (lf 7453376416366379712562) (lf 1204357)) (node (lf 133603213631667) (lf 1008892084880736284) (lf 133603213631667) (lf 133603213631667)) (node (lf 1794139) (lf 122607492390962) (lf 1794139) (lf 1794139)) (node (lf 141303956283625) (lf 115454224138252) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 13892722831) (lf 117658683621416) (lf 1044942872669519940) (lf 13892722831)) (node (lf 94300641436780481776877608) (lf 1135007169977434152) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 942183) (lf 1004418175557320724) (lf 942183) (lf 942183)) (node (lf 8658067577) (lf 134148204101644) (lf 8658067577) (lf 8658067577))) (node (node (lf 3959644179) (lf 1116999922454822970) (lf 3959644179) (lf 3959644179)) (node (lf 98531217821735768159698950) (lf 819754092523339828) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108807751488355205487591464) (lf 111057050353706) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3326247) (lf 81371108933652) (lf 3326247) (lf 3326247))) (node (node (lf 352291) (lf 702640711002193936) (lf 352291) (lf 352291)) (node (lf 16175079625) (lf 1135020364117164096) (lf 16175079625) (lf 16175079625)) (node (lf 7852679219) (lf 108858899685446) (lf 7852679219) (lf 7852679219)) (node (lf 3391835) (lf 1099005860212703268) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2483134469) (lf 963877532305375248) (lf 97863783350322) (lf 2483134469)) (node (lf 64324987297813) (lf 927827290380304412) (lf 64324987297813) (lf 64324987297813)) (node (lf 8191345281055680184474) (lf 122607894986764) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599019) (lf 828760191729549324) (lf 16980599019) (lf 16980599019))) (node (node (lf 3422740499) (lf 837765199141748782) (lf 990900775847395398) (lf 3422740499)) (node (lf 16845856923) (lf 981894675969933352) (lf 16845856923) (lf 16845856923)) (node (lf 1990851) (lf 105015708942372) (lf 1990851) (lf 1990851)) (node (lf 1157563659344281824) (lf 6789149498030877360148) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 85837127537679366701088780) (lf 138551552344128) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 5973286983) (lf 8265042163909842763828) (lf 5973286983) (lf 5973286983)) (node (lf 8255283307) (lf 1044940128856637490) (lf 8255283307) (lf 8255283307)) (node (lf 3408183) (lf 91266713174052) (lf 3408183) (lf 3408183))) (node (node (lf 56628540203047) (lf 6862999522521609830416) (lf 56628540203047) (lf 56628540203047)) (node (lf 12470512451469747699730) (lf 8043708267617806041160) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 68727329415221) (lf 115455096979538) (lf 68727329415221) (lf 68727329415221)) (node (lf 3309923) (lf 882796793678037030) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13356032135) (lf 85766403784732) (lf 891813887195267128) (lf 13356032135)) (node (lf 31339772796967) (lf 8855401011470265925660) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101305051) (lf 122610311200780) (lf 15101305051) (lf 15101305051)) (node (lf 14020102025499227553884) (lf 101162317971468) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1220629) (lf 98966985769012) (lf 990902975944425546) (lf 1220629)) (node (lf 516155) (lf 1135026961187029032) (lf 516155) (lf 516155)) (node (lf 16443547845) (lf 14965997604) (lf 16443547845) (lf 16443547845)) (node (lf 3178765) (lf 801722103438393364) (lf 3178765) (lf 3178765))) (node (node (lf 1319063) (lf 1117005970372755534) (lf 1319063) (lf 1319063)) (node (lf 120410416439435) (lf 9150593965840568942644) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584210991) (lf 122607895412792) (lf 7584210991) (lf 7584210991)) (node (lf 3195205) (lf 891813885987192868) (lf 3195205) (lf 3195205))) (node (node (lf 57728185999399) (lf 1008885487811166224) (lf 57728185999399) (lf 57728185999399)) (node (lf 16443285653) (lf 9150666034429723279432) (lf 16443285653) (lf 16443285653)) (node (lf 16443547829) (lf 134153237332056) (lf 16443547829) (lf 16443547829)) (node (lf 3539313) (lf 909824986230177834) (lf 3539313) (lf 3539313)))) (node (node (node (lf 5033517067) (lf 1134996726765027356) (lf 1044936275868319800) (lf 5033517067)) (node (lf 9076653868811560468630) (lf 1008901980485435432) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827035) (lf 801722101760671764) (lf 1827035) (lf 1827035)) (node (lf 115457138689183988937637950) (lf 111056580591628) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12282159251) (lf 1008906383028650038) (lf 9003056064037875679324) (lf 12282159251)) (node (lf 1630403) (lf 1135002771931004974) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 1004411579695415334) (lf 16577781959) (lf 16577781959)) (node (lf 3490077) (lf 7748515297854340235284) (lf 3490077) (lf 3490077))) (node (node (lf 2214830097) (lf 1117012567442522202) (lf 2214830097) (lf 2214830097)) (node (lf 7315628045) (lf 1135009369000771642) (lf 7315628045) (lf 7315628045)) (node (lf 13577380161132323242088) (lf 1044942878508122180) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3490127) (lf 1044943972181000228) (lf 3490127) (lf 3490127))) (node (node (lf 131403384938639) (lf 9150548910053085855760) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804116066455) (lf 9298140915524447191126) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880247) (lf 81366276538380) (lf 16577880247) (lf 16577880247)) (node (lf 3375485) (lf 1098989367538040874) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1204359) (lf 783715955024183312) (lf 8560181060790966075442) (lf 1204359)) (node (lf 8929061900174174208146) (lf 783712101364776988) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 104576584825608357357961242) (lf 105013292728332) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153058410315284712) (lf 7248052236) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 13892968591) (lf 123156241842216) (lf 990899677409542212) (lf 13892968591)) (node (lf 136351858475188) (lf 1008908577555300392) (lf 136351858475188) (lf 136351858475188)) (node (lf 106994141370981130044981282) (lf 990873288258060308) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034801) (lf 828743699055018004) (lf 8658034801) (lf 8658034801))) (node (node (lf 12550643867) (lf 113260637044800) (lf 12550643867) (lf 12550643867)) (node (lf 127008023109831) (lf 8855274923874838855732) (lf 127008023109831) (lf 127008023109831)) (node (lf 136904835915977) (lf 134153237332010) (lf 136904835915977) (lf 136904835915977)) (node (lf 3309867) (lf 1044916484659019796) (lf 3309867) (lf 3309867))) (node (node (lf 55528894308389) (lf 810727101253877776) (lf 55528894308389) (lf 55528894308389)) (node (lf 131956429406408) (lf 1135024762163740736) (lf 131956429406408) (lf 131956429406408)) (node (lf 16577896691) (lf 1099000917913403462) (lf 16577896691) (lf 16577896691)) (node (lf 3277149) (lf 1044926379994726438) (lf 3277149) (lf 3277149)))) (node (node (node (lf 4630814725) (lf 1008913528579162128) (lf 9003001997752602951730) (lf 4630814725)) (node (lf 12416622771) (lf 1116978477548437532) (lf 12416622771) (lf 12416622771)) (node (lf 1810525) (lf 108864469516300) (lf 1810525) (lf 1810525)) (node (lf 16846315707) (lf 945853783786012684) (lf 16846315707) (lf 16846315707))) (node (node (lf 5570453523) (lf 927848737299611694) (lf 8560280150977884684358) (lf 5570453523)) (node (lf 12550840477) (lf 1135017065582231592) (lf 12550840477) (lf 12550840477)) (node (lf 7315726437) (lf 122608700391460) (lf 7315726437) (lf 7315726437)) (node (lf 3219847) (lf 8560036929110215540756) (lf 3219847) (lf 3219847))) (node (node (lf 10537361557) (lf 1008916278633300040) (lf 10537361557) (lf 10537361557)) (node (lf 7047028805) (lf 8265069185507607035956) (lf 7047028805) (lf 7047028805)) (node (lf 16040943819) (lf 882810542673657912) (lf 16040943819) (lf 16040943819)) (node (lf 3359035) (lf 111055640805412) (lf 3359035) (lf 3359035))) (node (node (lf 88859811120682653817520134) (lf 8043591143241168617488) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16309248211) (lf 9298086864632337252424) (lf 16309248211) (lf 16309248211)) (node (lf 13724918087124272316468) (lf 115455969452114) (lf 13724918087124272316468) (lf 13724918087124272316468)) (node (lf 3260777) (lf 7748542329347709157414) (lf 3260777) (lf 3260777)))) (node (node (node (lf 139269) (lf 927831143905607708) (lf 8117477220718175928376) (lf 139269)) (node (lf 101717107957927) (lf 8855419025868775440412) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832853149) (lf 7248535564) (lf 14832853149) (lf 14832853149)) (node (lf 17249050869) (lf 945863679390810124) (lf 17249050869) (lf 17249050869))) (node (node (lf 3557007381) (lf 963869287243235380) (lf 1098989367538319434) (lf 3557007381)) (node (lf 1564855) (lf 1117024657037197352) (lf 1564855) (lf 1564855)) (node (lf 7047274567) (lf 127556167467044) (lf 7047274567) (lf 7047274567)) (node (lf 3457297) (lf 9002812830075578630164) (lf 3457297) (lf 3457297))) (node (node (lf 1269911) (lf 1008923975214694486) (lf 1269911) (lf 1269911)) (node (lf 1053955576127045770) (lf 9298276004821570879540) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194319) (lf 891820484734795844) (lf 16175194319) (lf 16175194319)) (node (lf 3342661) (lf 1044936275599491108) (lf 3342661) (lf 3342661))) (node (node (lf 7046766629) (lf 7600959357463881646096) (lf 7046766629) (lf 7046766629)) (node (lf 134154513055892) (lf 8265105228598277226574) (lf 134154513055892) (lf 134154513055892)) (node (lf 8121147479) (lf 1044957723861254236) (lf 8121147479) (lf 8121147479)) (node (lf 3342709) (lf 909828284765110314) (lf 3342709) (lf 3342709)))) (node (node (node (lf 1946263563) (lf 98966985670696) (lf 891820484265033796) (lf 1946263563)) (node (lf 4362543159) (lf 927840484519739432) (lf 4362543159) (lf 4362543159)) (node (lf 12987084341976450695256) (lf 828743701672427540) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2105567) (lf 1098989367538040844) (lf 2105567) (lf 2105567))) (node (node (lf 14429905047) (lf 1116992774085738550) (lf 14429905047) (lf 14429905047)) (node (lf 11953940559313576148996) (lf 8855337970971087274030) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1908841) (lf 990896932522786854) (lf 1908841) (lf 1908841)) (node (lf 3473695) (lf 9002893894868871446548) (lf 3473695) (lf 3473695))) (node (node (lf 532513) (lf 1080987068958376032) (lf 532513) (lf 532513)) (node (lf 12322920488879339913230) (lf 9150593969139103825978) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1657395039200706664) (lf 107759388057668) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3277139) (lf 1044946171204288548) (lf 3277139) (lf 3277139))) (node (node (lf 16174669969) (lf 9150593946049359642640) (lf 16174669969) (lf 16174669969)) (node (lf 1108007568553853078) (lf 9150666042126304673878) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9150697582724241866934) (lf 882786895388639244) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 3506557) (lf 7305739413381651562546) (lf 3506557) (lf 3506557)))))) (node (node (node (node (node (lf 155655) (lf 3473791) (lf 7305793456577180106802) (lf 155655)) (node (lf 32439284424723) (lf 810733698323644444) (lf 32439284424723) (lf 32439284424723)) (node (lf 5973401673) (lf 9298167939321234718810) (lf 5973401673) (lf 5973401673)) (node (lf 66527500640313) (lf 1098959680723648524) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3154255887) (lf 4496818216) (lf 909834882774548548) (lf 3154255887)) (node (lf 66524816023605) (lf 1116991671687872552) (lf 66524816023605) (lf 66524816023605)) (node (lf 17248821469) (lf 891817739512496148) (lf 17248821469) (lf 17248821469)) (node (lf 2056383) (lf 127550328864780) (lf 2056383) (lf 2056383))) (node (node (lf 5973155861) (lf 107214866481210) (lf 5973155861) (lf 5973155861)) (node (lf 1630279) (lf 8265105211006091182126) (lf 1630279) (lf 1630279)) (node (lf 66528037642281) (lf 1098969576328912934) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227941) (lf 8117477200926966628372) (lf 3227941) (lf 3227941))) (node (node (lf 10805813393) (lf 1117024659922944112) (lf 10805813393) (lf 10805813393)) (node (lf 8781650092016033906830) (lf 1080973869248479296) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17248952553) (lf 1004413780866187334) (lf 17248952553) (lf 17248952553)) (node (lf 3473751) (lf 120952453791780) (lf 3473751) (lf 3473751)))) (node (node (node (lf 7158066364012550996100) (lf 89619861864464) (lf 8560199075189475590194) (lf 7158066364012550996100)) (node (lf 64325255864371) (lf 8043591149838238384156) (lf 64325255864371) (lf 64325255864371)) (node (lf 138003542139083) (lf 14965571596) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153058410180968632) (lf 891803990382395404) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1224996691971784716) (lf 136350381572136) (lf 8117477228414757322822) (lf 1224996691971784716)) (node (lf 32439015923739) (lf 119852807749672) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876131) (lf 122605479493652) (lf 1876131) (lf 1876131)) (node (lf 8657838145) (lf 81369766330388) (lf 8657838145) (lf 8657838145))) (node (node (lf 14698373275) (lf 123156241842240) (lf 14698373275) (lf 14698373275)) (node (lf 8486466154191170060422) (lf 1008905279020466228) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9150666052579048063176) (lf 1004410480989077554) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3506479) (lf 828753594659684388) (lf 3506479) (lf 3506479))) (node (node (lf 10773348927598900822020) (lf 981863889644093456) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 131956429357200) (lf 1080987063388209216) (lf 131956429357200) (lf 131956429357200)) (node (lf 16577880243) (lf 990902975072010314) (lf 16577880243) (lf 16577880243)) (node (lf 3473761) (lf 828753596807315494) (lf 3473761) (lf 3473761)))) (node (node (node (lf 581639) (lf 1134996725959720976) (lf 7453367412465659838520) (lf 581639)) (node (lf 134702322573461) (lf 8265042150715703230492) (lf 134702322573461) (lf 134702322573461)) (node (lf 6241869853) (lf 115461539381260) (lf 6241869853) (lf 6241869853)) (node (lf 2072701) (lf 1098976173398310924) (lf 2072701) (lf 2072701))) (node (node (lf 14161191059) (lf 1008901984982138926) (lf 8560235117180634153034) (lf 14161191059)) (node (lf 1482909) (lf 1135020364117164072) (lf 1482909) (lf 1482909)) (node (lf 7315693637) (lf 111057050353700) (lf 7315693637) (lf 7315693637)) (node (lf 3326211) (lf 1044916484390076436) (lf 3326211) (lf 3326211))) (node (node (lf 990879889489084564) (lf 963883580894396494) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15638012101) (lf 8855401024664405458996) (lf 15638012101) (lf 15638012101)) (node (lf 68727060930661) (lf 945860937456959544) (lf 68727060930661) (lf 68727060930661)) (node (lf 3408193) (lf 891810587452260388) (lf 3408193) (lf 3408193))) (node (node (lf 1035923583015338118) (lf 819734301314039824) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14832787605) (lf 9298122893429356281928) (lf 14832787605) (lf 14832787605)) (node (lf 16980549875) (lf 122610311200856) (lf 16980549875) (lf 16980549875)) (node (lf 3342701) (lf 1098969576328855590) (lf 3342701) (lf 3342701)))) (node (node (node (lf 9740205152083120275460) (lf 981891931620196380) (lf 990893079266000952) (lf 9740205152083120275460)) (node (lf 135802102669463) (lf 9150666010240467468316) (lf 135802102669463) (lf 135802102669463)) (node (lf 1135030266232520860) (lf 105013292859412) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1056879) (lf 1098986069003108364) (lf 1056879) (lf 1056879))) (node (node (lf 12147990677) (lf 1135006073083625524) (lf 1044956066809086040) (lf 12147990677)) (node (lf 1441222253865320480) (lf 9150395804158429397038) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 6912794663) (lf 134148203995172) (lf 6912794663) (lf 6912794663)) (node (lf 3277077) (lf 828743701202665492) (lf 3277077) (lf 3277077))) (node (node (lf 1564823) (lf 1117010368419266646) (lf 1564823) (lf 1564823)) (node (lf 5033730061) (lf 1135007169977516086) (lf 5033730061) (lf 5033730061)) (node (lf 16040911023) (lf 945863680263340100) (lf 16040911023) (lf 16040911023)) (node (lf 3342663) (lf 107758045659172) (lf 3342663) (lf 3342663))) (node (node (lf 1433647) (lf 9150485859658302554128) (lf 1433647) (lf 1433647)) (node (lf 65426915254343) (lf 9298140911126400680014) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986667575) (lf 127550597431391) (lf 7986667575) (lf 7986667575)) (node (lf 3424633) (lf 1044942872669356074) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 77978150488493595035746308) (lf 100066497421366) (lf 8117450195821876772914) (lf 77978150488493595035746308)) (node (lf 92487031319406406267060242) (lf 927827290380107804) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 8120967257) (lf 9298276029010826690656) (lf 8120967257) (lf 8120967257)) (node (lf 136905775554793) (lf 107756703219724) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5301985295) (lf 109964249595944) (lf 9002920942854914785348) (lf 5301985295)) (node (lf 66524816023593) (lf 1008906378532012072) (lf 66524816023593) (lf 66524816023593)) (node (lf 843877) (lf 1004413777510744084) (lf 843877) (lf 843877)) (node (lf 1958111) (lf 120953527566348) (lf 1958111) (lf 1958111))) (node (node (lf 1269787) (lf 1008913531397734458) (lf 1269787) (lf 1269787)) (node (lf 98530627489893313900199942) (lf 8855446057362144362542) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807751488355205487820840) (lf 122608700391466) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3162407) (lf 8117513229723985657876) (lf 3162407) (lf 3162407))) (node (node (lf 1335331) (lf 1135043458626453624) (lf 1335331) (lf 1335331)) (node (lf 16175079631) (lf 1008919572671742016) (lf 16175079631) (lf 16175079631)) (node (lf 7986913395) (lf 990900776048754758) (lf 7986913395) (lf 7986913395)) (node (lf 3277145) (lf 1044956066809085988) (lf 3277145) (lf 3277145)))) (node (node (node (lf 303109) (lf 927831143100301328) (lf 8560235103986494619698) (lf 303109)) (node (lf 31339638464533) (lf 9297969746852769595420) (lf 31339638464533) (lf 31339638464533)) (node (lf 120410684874907) (lf 97862910623756) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615675) (lf 91266713174028) (lf 8389615675) (lf 8389615675))) (node (node (lf 1812111379) (lf 810743601377476654) (lf 8117513257211776352326) (lf 1812111379)) (node (lf 11585104751532957843482) (lf 138546787123240) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1892515) (lf 12818137124) (lf 1892515) (lf 1892515)) (node (lf 17249018097) (lf 1098959680723779604) (lf 17249018097) (lf 17249018097))) (node (node (lf 18143888187405) (lf 136350381572160) (lf 18143888187405) (lf 18143888187405)) (node (lf 57729259987013) (lf 7600959377255090946100) (lf 57729259987013) (lf 57729259987013)) (node (lf 1117024664621465800) (lf 105015306551346) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3391797) (lf 91265370996772) (lf 3391797) (lf 3391797))) (node (node (lf 56628003282983) (lf 1134986279256391696) (lf 56628003282983) (lf 56628003282983)) (node (lf 63228026183699) (lf 1135039055815114816) (lf 63228026183699) (lf 63228026183699)) (node (lf 9224480056519836713138) (lf 1098989367538212938) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3162467) (lf 7453367402570055188518) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13355835527) (lf 819744752848519196) (lf 8560172056890246201400) (lf 13355835527)) (node (lf 16443154581) (lf 8265069172313467502620) (lf 16443154581) (lf 16443154581)) (node (lf 68725987057693) (lf 6376062988) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672658419804) (lf 101160975794188) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14161240211) (lf 1116999921649516590) (lf 111057922883658) (lf 14161240211)) (node (lf 138550948823196) (lf 1135024762163740712) (lf 138550948823196) (lf 138550948823196)) (node (lf 6778560549) (lf 122609640030244) (lf 6778560549) (lf 6778560549)) (node (lf 3227913) (lf 7305712375291212873748) (lf 3227913) (lf 3227913))) (node (node (lf 188431) (lf 1008919579315667022) (lf 188431) (lf 188431)) (node (lf 58829979639883) (lf 9150566944242804670516) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584211051) (lf 1004423675531460664) (lf 7584211051) (lf 7584211051)) (node (lf 3522881) (lf 1044932977064558628) (lf 3522881) (lf 3522881))) (node (node (lf 2751782949) (lf 927820693310537744) (lf 2751782949) (lf 2751782949)) (node (lf 16443482309) (lf 8855446071655795523656) (lf 16443482309) (lf 16443482309)) (node (lf 16712114357) (lf 12818677848) (lf 16712114357) (lf 16712114357)) (node (lf 3457393) (lf 9003056034351061729318) (lf 3457393) (lf 3457393)))) (node (node (node (lf 5033271307) (lf 1080971123422527516) (lf 8560280143281303289912) (lf 5033271307)) (node (lf 9076653869361651925158) (lf 900815587817930792) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778327) (lf 747678908379611156) (lf 778327) (lf 778327)) (node (lf 974959) (lf 1044943972181000204) (lf 974959) (lf 974959))) (node (node (lf 450583) (lf 107214598045750) (lf 1099005860212703320) (lf 450583)) (node (lf 614467) (lf 1008901980485582894) (lf 614467) (lf 614467)) (node (lf 15638257831) (lf 882810541465698342) (lf 15638257831) (lf 15638257831)) (node (lf 3375389) (lf 9002839851673342902292) (lf 3375389) (lf 3375389))) (node (node (lf 8191210140627507527822) (lf 1008926176385433690) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7315628101) (lf 1008908577555349562) (lf 7315628101) (lf 7315628101)) (node (lf 62129856946281) (lf 122608700555332) (lf 62129856946281) (lf 62129856946281)) (node (lf 3408207) (lf 1098986069003108388) (lf 3408207) (lf 3408207))) (node (node (lf 11142328850567594819598) (lf 8043744265628499492880) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 103367511432038939215052822) (lf 8265123247394833252438) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130775) (lf 134153237332076) (lf 16712130775) (lf 16712130775)) (node (lf 3539321) (lf 990902974870536234) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1335429) (lf 878287698908119056) (lf 7748524321546269409330) (lf 1335429)) (node (lf 6863008549520194945170) (lf 1080949679992406044) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 51133398278219) (lf 107764958093380) (lf 51133398278219) (lf 51133398278219)) (node (lf 141303956283577) (lf 5905874956) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 11745222795) (lf 117660831105064) (lf 107759388000324) (lf 11745222795)) (node (lf 136901614297269) (lf 102258876825640) (lf 136901614297269) (lf 136901614297269)) (node (lf 843843) (lf 105013293285396) (lf 843843) (lf 843843)) (node (lf 8658067569) (lf 747678904554389524) (lf 8658067569) (lf 8658067569))) (node (node (lf 6107389979) (lf 1135009371618508858) (lf 6107389979) (lf 6107389979)) (node (lf 118211393167559) (lf 8855256909476329340980) (lf 118211393167559) (lf 118211393167559)) (node (lf 108807751488355205353373736) (lf 12818513962) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3424553) (lf 1098959680724205588) (lf 3424553) (lf 3424553))) (node (node (lf 417827) (lf 7379400270195359711248) (lf 417827) (lf 417827)) (node (lf 15101141137) (lf 1008923970718318656) (lf 15101141137) (lf 15101141137)) (node (lf 7986896947) (lf 122608834936902) (lf 7986896947) (lf 7986896947)) (node (lf 3473755) (lf 134148204101668) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4630618117) (lf 981874338628845584) (lf 1098976173398622258) (lf 4630618117)) (node (lf 11363446580124630417428) (lf 981870486714056732) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 9224371956933029675162) (lf 107764957872140) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599003) (lf 882803388063301644) (lf 16980599003) (lf 16980599003))) (node (node (lf 5570224147) (lf 95668450885678) (lf 1044943972181147718) (lf 5570224147)) (node (lf 138001260109979) (lf 1008916274136809512) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990819) (lf 122607894986788) (lf 1990819) (lf 1990819)) (node (lf 3162371) (lf 7231871355800711905300) (lf 3162371) (lf 3162371))) (node (node (lf 10478164982626875818004) (lf 927851487487967304) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 7047028807) (lf 8855337974269622157364) (lf 7047028807) (lf 7047028807)) (node (lf 7315742795) (lf 105015306715186) (lf 7315742795) (lf 7315742795)) (node (lf 3424567) (lf 1098969576328445988) (lf 3424567) (lf 3424567))) (node (node (lf 56628003266567) (lf 810727102059282448) (lf 56628003266567) (lf 56628003266567)) (node (lf 12470512453668770955282) (lf 8265069196502723313736) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 68727597867061) (lf 990907373118521426) (lf 68727597867061) (lf 68727597867061)) (node (lf 3342691) (lf 9002893904764476096550) (lf 3342691) (lf 3342691)))) (node (node (node (lf 891803995751956615) (lf 107212853215260) (lf 8560181064089500958776) (lf 891803995751956615)) (node (lf 65424633258023) (lf 9150548916650155622428) (lf 65424633258023) (lf 65424633258023)) (node (lf 139103322218715) (lf 127556167467020) (lf 139103322218715) (lf 139103322218715)) (node (lf 14020102025498824900700) (lf 1098979471933243404) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 1946329107) (lf 107214463828020) (lf 9003002010946742485066) (lf 1946329107)) (node (lf 516151) (lf 1080987063388209192) (lf 516151) (lf 516151)) (node (lf 134155989721284) (lf 120959097602084) (lf 134155989721284) (lf 134155989721284)) (node (lf 3244301) (lf 8117369114535909539860) (lf 3244301) (lf 3244301))) (node (node (lf 1319055) (lf 1135020366734786638) (lf 1319055) (lf 1319055)) (node (lf 129207314768011) (lf 9298167918430513791028) (lf 129207314768011) (lf 129207314768011)) (node (lf 7449731119) (lf 1098983324787834936) (lf 7449731119) (lf 7449731119)) (node (lf 3227973) (lf 945857082320945188) (lf 3227973) (lf 3227973))) (node (node (lf 7046766631) (lf 1080943082922835984) (lf 7046766631) (lf 7046766631)) (node (lf 134155184259268) (lf 9298239987019668127816) (lf 134155184259268) (lf 134155184259268)) (node (lf 9298276040563618513076) (lf 134148203995224) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3178869) (lf 1044932977064558634) (lf 3178869) (lf 3178869)))) (node (node (node (lf 13624270987) (lf 1134992876326379548) (lf 9003056044246666379320) (lf 13624270987)) (node (lf 1515577) (lf 819754091852234792) (lf 1515577) (lf 1515577)) (node (lf 1827031) (lf 801722103908155412) (lf 1827031) (lf 1827031)) (node (lf 2105595) (lf 990902974870536204) (lf 2105595) (lf 2105595))) (node (node (lf 14429642899) (lf 1008913531129298998) (lf 1099005860212736104) (lf 14429642899)) (node (lf 1663171) (lf 7600959373956556062766) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 945847187588923430) (lf 16577781927) (lf 16577781927)) (node (lf 3522845) (lf 882786896731209748) (lf 3522845) (lf 3522845))) (node (node (lf 4362346525) (lf 1135026965952036954) (lf 4362346525) (lf 4362346525)) (node (lf 1495254456089526284) (lf 8265123232001670463546) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 1657386792662171752) (lf 1044942872669577284) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3539279) (lf 1098987168514752548) (lf 3539279) (lf 3539279))) (node (node (lf 1071961176664227982) (lf 9298122862643030704144) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1108007568553951430) (lf 8855446079352376918102) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577781975) (lf 747678904554258444) (lf 16577781975) (lf 16577781975)) (node (lf 3391869) (lf 127550328864810) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1204363) (lf 878297594512916496) (lf 9002902918560800620594) (lf 1204363)) (node (lf 8929061901273685835922) (lf 8264925057125391384604) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825608357357895706) (lf 81370235961356) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445854497302812360888) (lf 134148203511820) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 7600842263877932630150) (lf 123151745310760) (lf 1044942872938086468) (lf 7600842263877932630150)) (node (lf 136351858475188) (lf 1080966172666970152) (lf 136351858475188) (lf 136351858475188)) (node (lf 1892581) (lf 1004423673115541524) (lf 1892581) (lf 1892581)) (node (lf 8658034785) (lf 882786895388770324) (lf 8658034785) (lf 8658034785))) (node (node (lf 14698127515) (lf 113262784528448) (lf 14698127515) (lf 14698127515)) (node (lf 118211393151111) (lf 9150422829054728552500) (lf 118211393151111) (lf 118211393151111)) (node (lf 136905372803301) (lf 860288695843356722) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326251) (lf 9003056024455457079316) (lf 3326251) (lf 3326251))) (node (node (lf 10773132748219717271556) (lf 79169132494864) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 123159128375440) (lf 1008926169741606976) (lf 123159128375440) (lf 123159128375440)) (node (lf 16846332147) (lf 945866978798223434) (lf 16846332147) (lf 16846332147)) (node (lf 3318163) (lf 7231925408891845099558) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221666949) (lf 1080953530431176720) (lf 1044932977333436466) (lf 13221666949)) (node (lf 101716973740181) (lf 1134992876326354972) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510321755) (lf 108858027065356) (lf 6510321755) (lf 6510321755)) (node (lf 16846250203) (lf 97862440861708) (lf 16846250203) (lf 16846250203))) (node (node (lf 82814444134824463330082835) (lf 963865988708352046) (lf 990900776921169990) (lf 82814444134824463330082835)) (node (lf 16980074677) (lf 981897974504865832) (lf 16980074677) (lf 16980074677)) (node (lf 7852597349) (lf 108864469516324) (lf 7852597349) (lf 7852597349)) (node (lf 3260675) (lf 747678909252026388) (lf 3260675) (lf 3260675))) (node (node (lf 14832345243) (lf 1080973872671359048) (lf 14832345243) (lf 14832345243)) (node (lf 7047159881) (lf 8855364995867386429492) (lf 7047159881) (lf 7047159881)) (node (lf 16846250187) (lf 882806688410271800) (lf 16846250187) (lf 16846250187)) (node (lf 3391803) (lf 127550328487972) (lf 3391803) (lf 3391803))) (node (node (lf 100617059360903) (lf 8264952072126085890064) (lf 100617059360903) (lf 100617059360903)) (node (lf 14698569875) (lf 8043744296414825070664) (lf 14698569875) (lf 14698569875)) (node (lf 13724936101522781798452) (lf 122609640243282) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 3309929) (lf 8560199068592405823526) (lf 3309929) (lf 3309929)))) (node (node (node (lf 335889) (lf 927848736091652124) (lf 909828287046959160) (lf 335889)) (node (lf 101717107957911) (lf 9298140883638609985564) (lf 101717107957911) (lf 101717107957911)) (node (lf 16980386013) (lf 14966161420) (lf 16980386013) (lf 16980386013)) (node (lf 17249050845) (lf 107758045659148) (lf 17249050845) (lf 17249050845))) (node (node (lf 10182836931262867980292) (lf 963877534721294388) (lf 1044950569250914386) (lf 10182836931262867980292)) (node (lf 1564847) (lf 1135039055815114792) (lf 1564847) (lf 1564847)) (node (lf 7047274535) (lf 12818677796) (lf 7047274535) (lf 7047274535)) (node (lf 3490065) (lf 7231952420594004721684) (lf 3490065) (lf 3490065))) (node (node (lf 1269903) (lf 1008923977362178134) (lf 1269903) (lf 1269903)) (node (lf 1053962173196812426) (lf 900819985864589366) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194287) (lf 1004411581708681284) (lf 16175194287) (lf 16175194287)) (node (lf 3162439) (lf 101162317971492) (lf 3162439) (lf 3162439))) (node (node (lf 7046897705) (lf 7896107262643771342864) (lf 7046897705) (lf 7046897705)) (node (lf 134155184144532) (lf 8855401038958056620110) (lf 134155184144532) (lf 134155184144532)) (node (lf 8121147447) (lf 120953527591004) (lf 8121147447) (lf 8121147447)) (node (lf 3252619) (lf 101160975794218) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1946296333) (lf 100066497314856) (lf 8560181070686570725444) (lf 1946296333)) (node (lf 3825655849) (lf 963869282075574312) (lf 3825655849) (lf 3825655849)) (node (lf 12986944728738600517664) (lf 1004403881905946644) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 2105535) (lf 115454627168268) (lf 2105535) (lf 2105535))) (node (node (lf 963870385950048390) (lf 1116999922186387510) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 15369576645) (lf 9298059828740921819182) (lf 15369576645) (lf 15369576645)) (node (lf 66528037642341) (lf 1004423674323501094) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490079) (lf 8117459186528457113620) (lf 3490079) (lf 3490079))) (node (node (lf 794657) (lf 1117015863829921888) (lf 794657) (lf 794657)) (node (lf 13893198023) (lf 927851479636181056) (lf 13893198023) (lf 13893198023)) (node (lf 16175194345) (lf 122608700719172) (lf 16175194345) (lf 16175194345)) (node (lf 3293523) (lf 111057922768932) (lf 3293523) (lf 3293523))) (node (node (lf 1974417) (lf 9298167898639304491024) (lf 1974417) (lf 1974417)) (node (lf 9076798001593970114710) (lf 9298239994716249522262) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2039929) (lf 909808493555515404) (lf 2039929) (lf 2039929)) (node (lf 3539325) (lf 7453313365971596410930) (lf 3539325) (lf 3539325)))))) (node (node (node (node (node (lf 155659) (lf 3506559) (lf 7453367409167124955186) (lf 155659)) (node (lf 63225878470707) (lf 819740897712603164) (lf 63225878470707) (lf 63225878470707)) (node (lf 8120901719) (lf 9298276025712291807322) (lf 8120901719) (lf 8120901719)) (node (lf 113643749955258445950943288) (lf 91262015537164) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5301739535) (lf 13086752808) (lf 8117477227315245695044) (lf 5301739535)) (node (lf 3825639465) (lf 1135006070465789992) (lf 3825639465) (lf 3825639465)) (node (lf 15101304993) (lf 891794096455729172) (lf 15101304993) (lf 15101304993)) (node (lf 2023663) (lf 7248478220) (lf 2023663) (lf 2023663))) (node (node (lf 729121) (lf 927843788759089210) (lf 729121) (lf 729121)) (node (lf 47834058006599) (lf 9150548926545760272430) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129453998121) (lf 1099000915765919782) (lf 62129453998121) (lf 62129453998121)) (node (lf 3260709) (lf 8560199058696801173524) (lf 3260709) (lf 3260709))) (node (node (lf 15100813469) (lf 1117024662070427760) (lf 15100813469) (lf 15100813469)) (node (lf 15101190345) (lf 1117002666804314176) (lf 15101190345) (lf 15101190345)) (node (lf 1974505) (lf 945864779774967878) (lf 1974505) (lf 1974505)) (node (lf 3490135) (lf 127550328864804) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1089541) (lf 107212047908880) (lf 9002920932959310135346) (lf 1089541)) (node (lf 29140480991253) (lf 8264952078723155656732) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510733373595) (lf 105014500835340) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056315) (lf 909818389160312844) (lf 2056315) (lf 2056315))) (node (node (lf 1187983) (lf 138549404860456) (lf 8560199086184591867974) (lf 1187983)) (node (lf 67623924949035) (lf 123151745286184) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925351) (lf 1099000914557960212) (lf 1925351) (lf 1925351)) (node (lf 17249050873) (lf 990873288056274964) (lf 17249050873) (lf 17249050873))) (node (node (lf 8043618171440365453450) (lf 123158389325888) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8486466157489704943750) (lf 1080962874132135988) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117024664621465828) (lf 891817741525762098) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3162419) (lf 882796790993436708) (lf 3162419) (lf 3162419))) (node (node (lf 1368103) (lf 1008885487810969616) (lf 1368103) (lf 1368103)) (node (lf 1728595) (lf 1117015860944044096) (lf 1728595) (lf 1728595)) (node (lf 16846315731) (lf 1004423676739420234) (lf 16846315731) (lf 16846315731)) (node (lf 3490145) (lf 8117396146029278461990) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2617434119) (lf 89620666974236) (lf 7748515317645549535288) (lf 2617434119)) (node (lf 12416622741) (lf 8855337961075482624028) (lf 12416622741) (lf 12416622741)) (node (lf 68725718605853) (lf 115455096930316) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727732084845) (lf 882806686598234124) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12013723795) (lf 1008913530592428078) (lf 945866979670638666) (lf 12013723795)) (node (lf 2072757) (lf 1008923970718318632) (lf 2072757) (lf 2072757)) (node (lf 7315693605) (lf 122609103093796) (lf 7315693605) (lf 7315693605)) (node (lf 3350935) (lf 1098959680723828756) (lf 3350935) (lf 3350935))) (node (node (lf 270359) (lf 963883583041880142) (lf 270359) (lf 270359)) (node (lf 127556839325892) (lf 9298122882434240004148) (lf 127556839325892) (lf 127556839325892)) (node (lf 8389533805) (lf 101160975851576) (lf 8389533805) (lf 8389533805)) (node (lf 3440961) (lf 909824986230177828) (lf 3440961) (lf 3440961))) (node (node (lf 1035927981061849222) (lf 837748699823554576) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16443400389) (lf 8265123239698251857992) (lf 16443400389) (lf 16443400389)) (node (lf 16443662517) (lf 127556167467096) (lf 16443662517) (lf 16443662517)) (node (lf 3285391) (lf 8560280133385698639910) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1138699) (lf 1008895937198424092) (lf 1044936275599753272) (lf 1138699)) (node (lf 100617327796375) (lf 9298275991627431346204) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826911) (lf 81370236092436) (lf 1826911) (lf 1826911)) (node (lf 1056863) (lf 909835981346619404) (lf 1056863) (lf 1056863))) (node (node (lf 12147925125) (lf 1135014320561684532) (lf 120953527566424) (lf 12147925125)) (node (lf 1597507) (lf 837765192497971246) (lf 1597507) (lf 1597507)) (node (lf 16040927463) (lf 134155384815652) (lf 16040927463) (lf 16040927463)) (node (lf 3293461) (lf 8117396136133673811988) (lf 3293461) (lf 3293461))) (node (node (lf 1826967) (lf 1135024764781297750) (lf 1826967) (lf 1826967)) (node (lf 7315628107) (lf 8265123229802647207990) (lf 7315628107) (lf 7315628107)) (node (lf 16040714415) (lf 1004418178778546244) (lf 16040714415) (lf 16040714415)) (node (lf 3162443) (lf 990899676335603748) (lf 3162443) (lf 3162443))) (node (node (lf 25841409253391) (lf 9298059812248247402512) (lf 25841409253391) (lf 25841409253391)) (node (lf 48934106488855) (lf 8855446074954330406990) (lf 48934106488855) (lf 48934106488855)) (node (lf 113038991888536552793096246) (lf 127558314983528) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (node (lf 3449251) (lf 909835981346619434) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1106053) (lf 131952334995523) (lf 8560172053591711318066) (lf 1106053)) (node (lf 102816619602099) (lf 963856087935942684) (lf 102816619602099) (lf 102816619602099)) (node (lf 8120901705) (lf 9298276037806919712880) (lf 8120901705) (lf 8120901705)) (node (lf 136905775554745) (lf 108856349065228) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 9731956875) (lf 113260637044776) (lf 945863681135755332) (lf 9731956875)) (node (lf 8120705081) (lf 1080963973643681832) (lf 8120705081) (lf 8120705081)) (node (lf 942181) (lf 945860935041040404) (lf 942181) (lf 942181)) (node (lf 9445859000902036996286) (lf 127550597431308) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 3959660571) (lf 1080966176089964602) (lf 3959660571) (lf 3959660571)) (node (lf 98531217785703672605851654) (lf 9150593962542034059310) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807456308923179341512744) (lf 111055640977450) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3211559) (lf 990873288056700948) (lf 3211559) (lf 3211559))) (node (node (lf 303139) (lf 702640709391581200) (lf 303139) (lf 303139)) (node (lf 15101190289) (lf 1080977167783411776) (lf 15101190289) (lf 15101190289)) (node (lf 8255348851) (lf 1004423676470984774) (lf 8255348851) (lf 8255348851)) (node (lf 3293529) (lf 120953527566372) (lf 3293529) (lf 3293529)))) (node (node (node (lf 565253) (lf 927848735286345744) (lf 990889780731117618) (lf 565253)) (node (lf 64325255864357) (lf 819740898383806492) (lf 64325255864357) (lf 64325255864357)) (node (lf 138003407790235) (lf 122607492284428) (lf 138003407790235) (lf 138003407790235)) (node (lf 8255135803) (lf 1098969576328445964) (lf 8255135803) (lf 8255135803))) (node (node (lf 3422724115) (lf 819750800632234030) (lf 8560235114981610897478) (lf 3422724115)) (node (lf 12550824091) (lf 927851479636181032) (lf 12550824091) (lf 12550824091)) (node (lf 1990891) (lf 105015306240036) (lf 1990891) (lf 1990891)) (node (lf 17249018081) (lf 747678904822841364) (lf 17249018081) (lf 17249018081))) (node (node (lf 51129237020685) (lf 136352529055808) (lf 51129237020685) (lf 51129237020685)) (node (lf 4899528773) (lf 7896107282434980642868) (lf 4899528773) (lf 4899528773)) (node (lf 1117024664621449416) (lf 122607492595762) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3424565) (lf 990883183660941348) (lf 3424565) (lf 3424565))) (node (node (lf 56628540153895) (lf 7379481334988652527632) (lf 56628540153895) (lf 56628540153895)) (node (lf 12470512453668972421186) (lf 1135043453861691456) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2007157) (lf 1099000918181838922) (lf 2007157) (lf 2007157)) (node (lf 3195235) (lf 882796792335859750) (lf 3195235) (lf 3195235)))) (node (node (node (lf 11208417415) (lf 878301993364799516) (lf 882806689282687032) (lf 11208417415)) (node (lf 1098979476296319124) (lf 8043744272225569259548) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8389369885) (lf 14965997580) (lf 8389369885) (lf 8389369885)) (node (lf 14020102025499227619436) (lf 990893079265738764) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14161436819) (lf 1135002774548742190) (lf 1098989367538155594) (lf 14161436819)) (node (lf 1564735) (lf 1008926169741606952) (lf 1564735) (lf 1564735)) (node (lf 16443580645) (lf 12818513956) (lf 16443580645) (lf 16443580645)) (node (lf 3293449) (lf 7453286327881157722132) (lf 3293449) (lf 3293449))) (node (node (lf 86441664369572614215221262) (lf 1080977171206242382) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 99740291233317385788735498) (lf 9298140896832749518900) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211047) (lf 1044940129259290680) (lf 7584211047) (lf 7584211047)) (node (lf 3547567) (lf 97863783039012) (lf 3547567) (lf 3547567))) (node (node (lf 57727112241189) (lf 963849490866372624) (lf 57727112241189) (lf 57727112241189)) (node (lf 14832672917) (lf 9150593976835685220424) (lf 14832672917) (lf 14832672917)) (node (lf 16980549861) (lf 7248535640) (lf 16980549861) (lf 16980549861)) (node (lf 3482023) (lf 1098969576329019430) (lf 3482023) (lf 3482023)))) (node (node (node (lf 5033287691) (lf 1116982328255512604) (lf 990893080339775544) (lf 5033287691)) (node (lf 9076653869361651925142) (lf 927837185984806952) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778319) (lf 1004393986301149204) (lf 778319) (lf 778319)) (node (lf 909407) (lf 108858899480588) (lf 909407) (lf 909407))) (node (node (lf 712727) (lf 900819991971561526) (lf 134148204101720) (lf 712727)) (node (lf 680003) (lf 1080959575597252654) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 882796792805621798) (lf 16040911047) (lf 16040911047)) (node (lf 3391773) (lf 7305793440084505690132) (lf 3391773) (lf 3391773))) (node (node (lf 1318945) (lf 1080983768276009050) (lf 1318945) (lf 1318945)) (node (lf 6241689613) (lf 1080966172667019322) (lf 6241689613) (lf 6241689613)) (node (lf 70926084186217) (lf 990899676537126980) (lf 70926084186217) (lf 70926084186217)) (node (lf 3440975) (lf 108857557303332) (lf 3440975) (lf 3440975))) (node (node (lf 11745419407) (lf 8265105194513416765456) (lf 11745419407) (lf 11745419407)) (node (lf 135804116164807) (lf 8855419057754612645974) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130743) (lf 134148204101727) (lf 16712130743) (lf 16712130743)) (node (lf 3187075) (lf 1044946171204288554) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597573) (lf 89619861667856) (lf 891810588660383794) (lf 1597573)) (node (lf 8929061901273753084066) (lf 1116978477548240924) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 104576584825608357357961290) (lf 12818571352) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 136905641238713) (lf 120952453365772) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 13892706443) (lf 119857706909736) (lf 1098986069003272260) (lf 13892706443)) (node (lf 12416630964) (lf 900822184887795752) (lf 12416630964) (lf 12416630964)) (node (lf 942187) (lf 81370236518420) (lf 942187) (lf 942187)) (node (lf 8658067553) (lf 81366679322644) (lf 8658067553) (lf 8658067553))) (node (node (lf 10537361555) (lf 109962102112320) (lf 10537361555) (lf 10537361555)) (node (lf 127008023060679) (lf 9150404814656219037748) (lf 127008023060679) (lf 127008023060679)) (node (lf 136905372803303) (lf 122610311200810) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162411) (lf 8560280123490093989908) (lf 3162411) (lf 3162411))) (node (node (lf 1368227) (lf 9150287701274697891856) (lf 1368227) (lf 1368227)) (node (lf 16174882961) (lf 1080981565829988416) (lf 16174882961) (lf 16174882961)) (node (lf 8255332403) (lf 1098987173548294214) (lf 8255332403) (lf 8255332403)) (node (lf 3490139) (lf 882796790993469478) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2483200005) (lf 981891930814890000) (lf 8560280139982768406578) (lf 2483200005)) (node (lf 11363716797751741530132) (lf 1008892084880932892) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 9224371956933029609626) (lf 107758515421196) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980598971) (lf 891810587452260364) (lf 16980598971) (lf 16980598971))) (node (node (lf 3422773267) (lf 107214061174830) (lf 108858899628102) (lf 3422773267)) (node (lf 1126004372998078618) (lf 1080973869248479272) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8929278100447367282850) (lf 107764957872164) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3187075) (lf 7453232284685629177876) (lf 3187075) (lf 3187075))) (node (node (lf 10478164982626875817996) (lf 963880282359513160) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 57730333745221) (lf 9150485879449511854132) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315742763) (lf 122607492759602) (lf 7315742763) (lf 7315742763)) (node (lf 3506487) (lf 97859890659364) (lf 3506487) (lf 3506487))) (node (node (lf 56628540137479) (lf 7379508356586416799760) (lf 56628540137479) (lf 56628540137479)) (node (lf 14698602707) (lf 8855365006862502707272) (lf 14698602707) (lf 14698602707)) (node (lf 68727329300533) (lf 1004423677276291154) (lf 68727329300533) (lf 68727329300533)) (node (lf 3178857) (lf 891803991590617126) (lf 3178857) (lf 3178857)))) (node (node (node (lf 139271) (lf 900809546141335580) (lf 891813888537444408) (lf 139271)) (node (lf 93696104730989123407855638) (lf 9298122869240100470812) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709890977949) (lf 127550328922124) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980599029) (lf 891820483057057804) (lf 16980599029) (lf 16980599029))) (node (node (lf 3556941843) (lf 900818892459933748) (lf 1044946171472969802) (lf 3556941843)) (node (lf 516143) (lf 1117015860944044072) (lf 516143) (lf 516143)) (node (lf 1892455) (lf 120952655151140) (lf 1892455) (lf 1892455)) (node (lf 3293453) (lf 8560090972305744085012) (lf 3293453) (lf 3293453))) (node (node (lf 1564833) (lf 1135020368882270286) (lf 1564833) (lf 1564833)) (node (lf 1053962173398212802) (lf 9150666023434607001652) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194347) (lf 1099000916973879352) (lf 16175194347) (lf 16175194347)) (node (lf 3260741) (lf 101160975794212) (lf 3260741) (lf 3260741))) (node (node (lf 3825541157) (lf 1116971880478670864) (lf 3825541157) (lf 3825541157)) (node (lf 120960373522580) (lf 9298276015816687157320) (lf 120960373522580) (lf 120960373522580)) (node (lf 2023543) (lf 134155384815704) (lf 2023543) (lf 2023543)) (node (lf 3277173) (lf 1098976173398310954) (lf 3277173) (lf 3277173)))) (node (node (node (lf 13624369291) (lf 1135014318951071772) (lf 1098979471933669432) (lf 13624369291)) (node (lf 35737953558581) (lf 98960341893160) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827023) (lf 1004400583371014164) (lf 1827023) (lf 1827023)) (node (lf 2105591) (lf 1044946171204288524) (lf 2105591) (lf 2105591))) (node (node (lf 12282159239) (lf 1080963977066709046) (lf 12282159239) (lf 12282159239)) (node (lf 1728707) (lf 7896107279136445759534) (lf 1728707) (lf 1728707)) (node (lf 15503777959) (lf 1004418176765280294) (lf 15503777959) (lf 15503777959)) (node (lf 3359007) (lf 8560172037099036901396) (lf 3359007) (lf 3359007))) (node (node (lf 6509830173) (lf 1080987066810892384) (lf 6509830173) (lf 6509830173)) (node (lf 1695823) (lf 8855419042361449857082) (lf 1695823) (lf 1695823)) (node (lf 1657395039200723052) (lf 1044957722250641476) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3162451) (lf 111056580591652) (lf 3162451) (lf 3162451))) (node (node (lf 1433745) (lf 8855419019271705673744) (lf 1433745) (lf 1433745)) (node (lf 999917328870719638) (lf 9150593984532266614870) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577781943) (lf 801722100888010764) (lf 16577781943) (lf 16577781943)) (node (lf 3416479) (lf 1099005860212703274) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335435) (lf 819744752043212816) (lf 7748542335944778924082) (lf 1335435)) (node (lf 1482805) (lf 9297942725255005323292) (lf 1482805) (lf 1482805)) (node (lf 121510733439179) (lf 122605478772748) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153058410315284664) (lf 801731996492808204) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1187857) (lf 123158389325864) (lf 9003056050843736145988) (lf 1187857)) (node (lf 16644513974) (lf 109955995140136) (lf 16644513974) (lf 16644513974)) (node (lf 1925349) (lf 1044916484390510612) (lf 1925349) (lf 1925349)) (node (lf 8658034753) (lf 891794094777729044) (lf 8658034753) (lf 8658034753))) (node (node (lf 12550627475) (lf 117658683621440) (lf 12550627475) (lf 12550627475)) (node (lf 8486466157489772093634) (lf 900818886352961588) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 132506789388489) (lf 882803388063408178) (lf 132506789388489) (lf 132506789388489)) (node (lf 3359023) (lf 1098959680724369428) (lf 3359023) (lf 3359023))) (node (node (lf 10773348927599102173218) (lf 900799095143464976) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 131955221397648) (lf 1080983764853276736) (lf 131955221397648) (lf 131955221397648)) (node (lf 16443662547) (lf 1004418179181199434) (lf 16443662547) (lf 16443662547)) (node (lf 3375457) (lf 801731999043043366) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13154549893) (lf 1080971122617221136) (lf 9003056040948131495986) (lf 13154549893)) (node (lf 134702591025331) (lf 7600959364060951412764) (lf 134702591025331) (lf 134702591025331)) (node (lf 68725987057755) (lf 122608834625548) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846250171) (lf 990889780730806284) (lf 16846250171) (lf 16846250171))) (node (node (lf 10134659219) (lf 963877534318641198) (lf 1044943972449714246) (lf 10134659219)) (node (lf 1532061) (lf 1008919572671741992) (lf 1532061) (lf 1532061)) (node (lf 7047258181) (lf 108858027065380) (lf 7047258181) (lf 7047258181)) (node (lf 3285391) (lf 9002758786880050085908) (lf 3285391) (lf 3285391))) (node (node (lf 10805813397) (lf 1117002669690388552) (lf 10805813397) (lf 10805813397)) (node (lf 13490512069) (lf 9150512901047276126260) (lf 13490512069) (lf 13490512069)) (node (lf 137454927306954) (lf 1004410481391730744) (lf 137454927306954) (lf 137454927306954)) (node (lf 3506491) (lf 134148203560996) (lf 3506491) (lf 3506491))) (node (node (lf 127005875364007) (lf 8855247882485865283600) (lf 127005875364007) (lf 127005875364007)) (node (lf 8929206034056095482002) (lf 8265105225299742343240) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724936103172250566708) (lf 1099000918718709842) (lf 13724936103172250566708) (lf 13724936103172250566708)) (node (lf 3342697) (lf 9002920926362240368678) (lf 3342697) (lf 3342697)))) (node (node (node (lf 598033) (lf 963859940924637212) (lf 945857082723811384) (lf 598033)) (node (lf 135802102669491) (lf 8855446047466539712540) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101304989) (lf 134153237331980) (lf 15101304989) (lf 15101304989)) (node (lf 16980549853) (lf 990899676335603724) (lf 16980549853) (lf 16980549853))) (node (node (lf 10537312403) (lf 981891933230809140) (lf 115455969394770) (lf 10537312403)) (node (lf 1441187619047669792) (lf 1135043453861691432) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 7449927751) (lf 7248535588) (lf 7449927751) (lf 7449927751)) (node (lf 3522833) (lf 7305739396888977145876) (lf 3522833) (lf 3522833))) (node (node (lf 1564827) (lf 1080981569252753494) (lf 1564827) (lf 1564827)) (node (lf 8634058124478159274122) (lf 1008906378532094006) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943823) (lf 909834883244310596) (lf 16040943823) (lf 16040943823)) (node (lf 3211591) (lf 1098979471933243428) (lf 3211591) (lf 3211591))) (node (node (lf 10920940896786378440740) (lf 8043681215233716191248) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1761367) (lf 9150548944137946316878) (lf 1761367) (lf 1761367)) (node (lf 7986896951) (lf 122610311331932) (lf 7986896951) (lf 7986896951)) (node (lf 3277175) (lf 1044936275599491114) (lf 3277175) (lf 3277175)))) (node (node (node (lf 9887580933094851559428) (lf 102265520603176) (lf 891820485607211076) (lf 9887580933094851559428)) (node (lf 8120639543) (lf 981883680853491752) (lf 8120639543) (lf 8120639543)) (node (lf 106390194929471084095537184) (lf 882810540257738772) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2056439) (lf 1044950569250865164) (lf 2056439) (lf 2056439))) (node (node (lf 3825475605) (lf 1135007172595253302) (lf 3825475605) (lf 3825475605)) (node (lf 13490495621) (lf 8265069182209072152622) (lf 13490495621) (lf 13490495621)) (node (lf 62129454227529) (lf 105014501408806) (lf 62129454227529) (lf 62129454227529)) (node (lf 3522847) (lf 8560181044298291658772) (lf 3522847) (lf 3522847))) (node (node (lf 4362346513) (lf 1117015865977405536) (lf 4362346513) (lf 4362346513)) (node (lf 16040714443) (lf 963880277192015936) (lf 16040714443) (lf 16040714443)) (node (lf 16175194345) (lf 1098986074036666436) (lf 16175194345) (lf 16175194345)) (node (lf 3342675) (lf 1098989367538040868) (lf 3342675) (lf 3342675))) (node (node (lf 16107552912) (lf 9150666003643397701648) (lf 16107552912) (lf 16107552912)) (node (lf 66526963769431) (lf 9298276023513268551766) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528306077785) (lf 81369766199308) (lf 66528306077785) (lf 66528306077785)) (node (lf 3359103) (lf 8117396152626348228658) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 286739) (lf 95668450910254) (lf 7748515314347014651954) (lf 286739)) (node (lf 92487031301390908245950482) (lf 85766202261532) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 66526963769417) (lf 9150666047623862812768) (lf 66526963769417) (lf 66526963769417)) (node (lf 113643749955258445950812216) (lf 97859890610188) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5301723147) (lf 109955994943523) (lf 8560199085085080240196) (lf 5301723147)) (node (lf 8120639541) (lf 100059853537320) (lf 8120639541) (lf 8120639541)) (node (lf 17248821409) (lf 1004411578487455764) (lf 17248821409) (lf 17248821409)) (node (lf 2023647) (lf 134148203937804) (lf 2023647) (lf 2023647))) (node (node (lf 729145) (lf 963877535123947578) (lf 729145) (lf 729145)) (node (lf 56630687883271) (lf 9298122879135705120814) (lf 56630687883271) (lf 56630687883271)) (node (lf 66527500509225) (lf 107764957872170) (lf 66527500509225) (lf 66527500509225)) (node (lf 3309861) (lf 909808495837659156) (lf 3309861) (lf 3309861))) (node (node (lf 15100813457) (lf 1135039058432458864) (lf 15100813457) (lf 15100813457)) (node (lf 16174932169) (lf 1135017065582231616) (lf 16174932169) (lf 16174932169)) (node (lf 2105585) (lf 108858027212870) (lf 2105585) (lf 2105585)) (node (lf 3178841) (lf 7248478244) (lf 3178841) (lf 3178841)))) (node (node (node (lf 106501) (lf 900809545336029200) (lf 945853784188928050) (lf 106501)) (node (lf 64324987412517) (lf 8855247889082935050268) (lf 64324987412517) (lf 64324987412517)) (node (lf 138003542139035) (lf 122606686879756) (lf 138003542139035) (lf 138003542139035)) (node (lf 8389615731) (lf 990883183660941324) (lf 8389615731) (lf 8389615731))) (node (node (lf 1319057) (lf 138546787147816) (lf 909835983628353606) (lf 1319057)) (node (lf 67623924949019) (lf 131948912050216) (lf 67623924949019) (lf 67623924949019)) (node (lf 1990887) (lf 105014500835364) (lf 1990887) (lf 1990887)) (node (lf 17249050865) (lf 1044916484390027284) (lf 17249050865) (lf 17249050865))) (node (node (lf 1286173) (lf 131952334995520) (lf 1286173) (lf 1286173)) (node (lf 1646665) (lf 1116991671687970868) (lf 1646665) (lf 1646665)) (node (lf 1080992019110461640) (lf 1004411580500721714) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3277107) (lf 909818389160312868) (lf 3277107) (lf 3277107))) (node (node (lf 30239724216359) (lf 1080943082922639376) (lf 30239724216359) (lf 30239724216359)) (node (lf 50033618214931) (lf 1135030259721961536) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846315699) (lf 111057922941002) (lf 16846315699) (lf 16846315699)) (node (lf 3514795) (lf 8560118003799113007142) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4765048839) (lf 85766403588124) (lf 882806687940509752) (lf 4765048839)) (node (lf 16443187381) (lf 9150485866255372320796) (lf 16443187381) (lf 16443187381)) (node (lf 8389402717) (lf 122609640030220) (lf 8389402717) (lf 8389402717)) (node (lf 70926889558125) (lf 891813885987192844) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14161207443) (lf 1080959579020197934) (lf 990902974870650954) (lf 14161207443)) (node (lf 16980025501) (lf 1080981565829988392) (lf 16980025501) (lf 16980025501)) (node (lf 7852564549) (lf 115461539381284) (lf 7852564549) (lf 7852564549)) (node (lf 3178761) (lf 6789203541226405904404) (lf 3178761) (lf 3178761))) (node (node (lf 221207) (lf 981897979403911246) (lf 221207) (lf 221207)) (node (lf 1663051) (lf 8265123228703135580212) (lf 1663051) (lf 1663051)) (node (lf 13429788193594314408036) (lf 105015709204536) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3473729) (lf 945853783786012708) (lf 3473729) (lf 3473729))) (node (node (lf 8486322024707295297670) (lf 7379535378184181071888) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14161584277) (lf 8855419050058031251528) (lf 14161584277) (lf 14161584277)) (node (lf 16980582645) (lf 127550328922200) (lf 16980582645) (lf 16980582645)) (node (lf 3375473) (lf 9003001991155533185062) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1812045835) (lf 1008913529384468508) (lf 101162318233656) (lf 1812045835)) (node (lf 135801968418983) (lf 810743593928343592) (lf 135801968418983) (lf 135801968418983)) (node (lf 794719) (lf 122605478903828) (lf 794719) (lf 794719)) (node (lf 1007735) (lf 108857557303308) (lf 1007735) (lf 1007735))) (node (node (lf 810733704834072708) (lf 837769597188259894) (lf 1098999263142838360) (lf 810733704834072708)) (node (lf 565315) (lf 900815587818078254) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 860285396503117862) (lf 16577798375) (lf 16577798375)) (node (lf 3424537) (lf 8560117993903508357140) (lf 3424537) (lf 3424537))) (node (node (lf 1564815) (lf 1135024766928781398) (lf 1564815) (lf 1564815)) (node (lf 6241738765) (lf 8855446061760190873654) (lf 6241738765) (lf 6241738765)) (node (lf 8855513644349823500462) (lf 107764958036036) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3391821) (lf 1044942872669356068) (lf 3391821) (lf 3391821))) (node (node (lf 61026049810471) (lf 7896134284241535614992) (lf 61026049810471) (lf 61026049810471)) (node (lf 47834326425623) (lf 9150593980134220103758) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130803) (lf 1099005865245966440) (lf 16712130803) (lf 16712130803)) (node (lf 3473785) (lf 945866977925742634) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1138821) (lf 138549404860483) (lf 9002893911361545863218) (lf 1138821)) (node (lf 102816619585683) (lf 981870486713860124) (lf 102816619585683) (lf 102816619585683)) (node (lf 12691900407449987498056) (lf 12818571276) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 136905775456441) (lf 111055640756236) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 9731956871) (lf 113262784528424) (lf 990899676335767620) (lf 9731956871)) (node (lf 8120639529) (lf 1116992771199516712) (lf 8120639529) (lf 8120639529)) (node (lf 876647) (lf 945837291984273428) (lf 876647) (lf 876647)) (node (lf 2105473) (lf 1099005860212703244) (lf 2105473) (lf 2105473))) (node (node (lf 6107144219) (lf 1116994973108994106) (lf 6107144219) (lf 6107144219)) (node (lf 98531217821732469624815622) (lf 9298167915131978907694) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807751456828358694338600) (lf 111063492804650) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3309863) (lf 1044916484390453268) (lf 3309863) (lf 3309863))) (node (node (lf 319523) (lf 6641530507245635469328) (lf 319523) (lf 319523)) (node (lf 16174932113) (lf 1117005965339246656) (lf 16174932113) (lf 16174932113)) (node (lf 7852679251) (lf 1044943972181205062) (lf 7852679251) (lf 7852679251)) (node (lf 3359067) (lf 127550597431332) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1409392645) (lf 963859940119330832) (lf 1044932977064869938) (lf 1409392645)) (node (lf 64325255864341) (lf 900805692213428252) (lf 64325255864341) (lf 64325255864341)) (node (lf 9224371956933029675210) (lf 105015708942348) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599027) (lf 111055640805388) (lf 16980599027) (lf 16980599027))) (node (node (lf 5570207763) (lf 878301994572759086) (lf 945864780647383110) (lf 5570207763)) (node (lf 16845856947) (lf 963880277192015912) (lf 16845856947) (lf 16845856947)) (node (lf 1925283) (lf 122607492284452) (lf 1925283) (lf 1925283)) (node (lf 17248952545) (lf 6567788569145960087572) (lf 17248952545) (lf 17248952545))) (node (node (lf 10477894764999764770828) (lf 138549404860480) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 57730333745223) (lf 8043681235024925491252) (lf 57730333745223) (lf 57730333745223)) (node (lf 1925227) (lf 1004423675128807474) (lf 1925227) (lf 1925227)) (node (lf 3359031) (lf 1044926379994693668) (lf 3359031) (lf 3359031))) (node (node (lf 30239724199943) (lf 8264925050528321617936) (lf 30239724199943) (lf 30239724199943)) (node (lf 12470404365078690807826) (lf 7896134315027861192776) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 68727597867123) (lf 115461539430482) (lf 68727597867123) (lf 68727597867123)) (node (lf 3260771) (lf 8117450189224807006246) (lf 3260771) (lf 3260771)))) (node (node (node (lf 13355901063) (lf 89620667170844) (lf 9002893914660080746552) (lf 13355901063)) (node (lf 1499191) (lf 8265105201110486532124) (lf 1499191) (lf 1499191)) (node (lf 12839492374438441861148) (lf 120952655151116) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 14020102025499227619420) (lf 1044936275599491084) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 7748434236364146507923) (lf 819754099167117364) (lf 8560280153176907939914) (lf 7748434236364146507923)) (node (lf 532543) (lf 1080983764853276712) (lf 532543) (lf 532543)) (node (lf 15638241477) (lf 6376063012) (lf 15638241477) (lf 15638241477)) (node (lf 3326217) (lf 7748434233061047418900) (lf 3326217) (lf 3326217))) (node (node (lf 1319067) (lf 1080977173353726030) (lf 1319067) (lf 1319067)) (node (lf 129207314800843) (lf 8855446060660679245876) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211023) (lf 105015709368376) (lf 7584211023) (lf 7584211023)) (node (lf 3178821) (lf 882806686598234148) (lf 3178821) (lf 3178821))) (node (node (lf 3825541159) (lf 981863889644290064) (lf 3825541159) (lf 3825541159)) (node (lf 16443482261) (lf 9298167929425630068808) (lf 16443482261) (lf 16443482261)) (node (lf 16980549813) (lf 14966161496) (lf 16980549813) (lf 16980549813)) (node (lf 3506545) (lf 882803388063301674) (lf 3506545) (lf 3506545)))) (node (node (node (lf 2885902347) (lf 1116999920441557020) (lf 9003002001051137835064) (lf 2885902347)) (node (lf 9076653869361651826838) (lf 963865983540641832) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843423) (lf 122605478952980) (lf 1843423) (lf 1843423)) (node (lf 909375) (lf 945866977925742604) (lf 909375) (lf 909375))) (node (node (lf 5838921751) (lf 900827140072210486) (lf 1044956067077619804) (lf 5838921751)) (node (lf 1614019) (lf 1116988373153087534) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 1004410480183771174) (lf 16040911015) (lf 16040911015)) (node (lf 3440925) (lf 7453367392674450538516) (lf 3440925) (lf 3440925))) (node (node (lf 270365) (lf 1080983770423492698) (lf 270365) (lf 270365)) (node (lf 7315431437) (lf 1116994970222854202) (lf 7315431437) (lf 7315431437)) (node (lf 13577380161132323242088) (lf 1004423676336767044) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3457359) (lf 990900775847247908) (lf 3457359) (lf 3457359))) (node (node (lf 16040452263) (lf 8855401004873196158992) (lf 16040452263) (lf 16040452263)) (node (lf 118211661586583) (lf 9150566962934502342742) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880279) (lf 134155384815724) (lf 16577880279) (lf 16577880279)) (node (lf 3219847) (lf 111057922768938) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138823) (lf 107212047712272) (lf 8117459203021131530290) (lf 1138823)) (node (lf 8929043885775664726162) (lf 1134992876326158364) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 104575551798932480008470554) (lf 134153237332063) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 141303956185273) (lf 127550328438796) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 11745222791) (lf 123151745089571) (lf 8560280149878373056580) (lf 11745222791)) (node (lf 136351858475188) (lf 927843783054671912) (lf 136351858475188) (lf 136351858475188)) (node (lf 942147) (lf 122605479329812) (lf 942147) (lf 942147)) (node (lf 8658067521) (lf 801722100888141844) (lf 8658067521) (lf 8658067521))) (node (node (lf 10537361547) (lf 109964249595968) (lf 10537361547) (lf 10537361547)) (node (lf 118210990497927) (lf 9297978767246163886132) (lf 118210990497927) (lf 118210990497927)) (node (lf 132506789404873) (lf 14966161450) (lf 132506789404873) (lf 132506789404873)) (node (lf 3260715) (lf 990873289130475540) (lf 3260715) (lf 3260715))) (node (node (lf 1466531) (lf 783705503087001616) (lf 1466531) (lf 1466531)) (node (lf 16175079569) (lf 1117010363385823296) (lf 16175079569) (lf 16175079569)) (node (lf 7718199347) (lf 1098987168514957382) (lf 7718199347) (lf 7718199347)) (node (lf 3539291) (lf 909818389160345638) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4630683653) (lf 1008895936393117712) (lf 990889781804892210) (lf 4630683653)) (node (lf 11363716797751741415444) (lf 1080949679992602652) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 9224371956382669815962) (lf 122608700391436) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315739) (lf 909824986230177804) (lf 16846315739) (lf 16846315739))) (node (node (lf 5570256915) (lf 900827139535339566) (lf 1098987168514900038) (lf 5570256915)) (node (lf 1532085) (lf 1117002666804314152) (lf 1532085) (lf 1532085)) (node (lf 1876069) (lf 107758515421220) (lf 1876069) (lf 1876069)) (node (lf 3195139) (lf 7748380189865518874644) (lf 3195139) (lf 3195139))) (node (node (lf 10478164982626875768844) (lf 981894683016511560) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 5973286981) (lf 9298059832039456702516) (lf 5973286981) (lf 5973286981)) (node (lf 7181262891) (lf 1099000916571226162) (lf 7181262891) (lf 7181262891)) (node (lf 3277113) (lf 101158828195876) (lf 3277113) (lf 3277113))) (node (node (lf 88859811084653856798556166) (lf 7600869285471334072336) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16309215443) (lf 9150512912042392404040) (lf 16309215443) (lf 16309215443)) (node (lf 13724936103172250681444) (lf 1044950569250971730) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3211625) (lf 891803992932794406) (lf 3211625) (lf 3211625)))) (node (node (node (lf 335879) (lf 900827138327379996) (lf 909828285704781880) (lf 335879)) (node (lf 93696104730989123407757334) (lf 8265123215508996046876) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16980353243) (lf 127558314950668) (lf 16980353243) (lf 16980353243)) (node (lf 16980599005) (lf 909834881834975244) (lf 16980599005) (lf 16980599005))) (node (node (lf 1946329093) (lf 927840490224205876) (lf 9003056054142271029322) (lf 1946329093)) (node (lf 1564859) (lf 1135030259721961512) (lf 1564859) (lf 1564859)) (node (lf 7986815079) (lf 122610311200804) (lf 7986815079) (lf 7986815079)) (node (lf 3375377) (lf 801722104780570644) (lf 3375377) (lf 3375377))) (node (node (lf 1826977) (lf 981902379597906006) (lf 1826977) (lf 1826977)) (node (lf 981897982089117834) (lf 9298239976024551850036) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194343) (lf 891820491177246788) (lf 16175194343) (lf 16175194343)) (node (lf 3293509) (lf 990893079265738788) (lf 3293509) (lf 3293509))) (node (node (lf 57728185999397) (lf 1134986279256588304) (lf 57728185999397) (lf 57728185999397)) (node (lf 134155184259220) (lf 8043744299713359953998) (lf 134155184259220) (lf 134155184259220)) (node (lf 8121147507) (lf 1044956066809110620) (lf 8121147507) (lf 8121147507)) (node (lf 3309941) (lf 882806686598234154) (lf 3309941) (lf 3309941)))) (node (node (node (lf 111061010333835) (lf 95668450738216) (lf 7453376426261984362564) (lf 111061010333835)) (node (lf 3825655861) (lf 900818886352863272) (lf 3825655861) (lf 3825655861)) (node (lf 1843297) (lf 860288693830090772) (lf 1843297) (lf 1843297)) (node (lf 2105583) (lf 111057922768908) (lf 2105583) (lf 2105583))) (node (node (lf 14429642887) (lf 1080971125167358006) (lf 14429642887) (lf 14429642887)) (node (lf 1613893) (lf 8265042160611307880494) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266164902) (lf 122606687289382) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440927) (lf 882786898073387028) (lf 3440927) (lf 3440927))) (node (node (lf 270353) (lf 1080987063388209219) (lf 270353) (lf 270353)) (node (lf 12322920488879339945998) (lf 8855446063959214129210) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1657395039200723048) (lf 107764958199876) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3195219) (lf 990902974870536228) (lf 3195219) (lf 3195219))) (node (node (lf 1974447) (lf 8855446040869469945872) (lf 1974447) (lf 1974447)) (node (lf 1108007568553951382) (lf 9298167937122211463254) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577650871) (lf 828743699054886924) (lf 16577650871) (lf 16577650871)) (node (lf 3473789) (lf 7231952437086679138354) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1335443) (lf 878301992559493136) (lf 909824987169898546) (lf 1335443)) (node (lf 31339638579237) (lf 7379508363183486566428) (lf 31339638579237) (lf 31339638579237)) (node (lf 138003542139091) (lf 12818087948) (lf 138003542139091) (lf 138003542139091)) (node (lf 1121531563521933496) (lf 828753594659684364) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1140973581) (lf 131952334995496) (lf 1098986069003436100) (lf 1140973581)) (node (lf 16644513972) (lf 113254932676648) (lf 16644513972) (lf 16644513972)) (node (lf 1990885) (lf 1044957719029415956) (lf 1990885) (lf 1990885)) (node (lf 8657969249) (lf 909808493555646484) (lf 8657969249) (lf 8657969249))) (node (node (lf 14698111123) (lf 119857706909760) (lf 14698111123) (lf 14698111123)) (node (lf 7896134315035445444742) (lf 927840484519837748) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835899593) (lf 882810542271004722) (lf 136904835899593) (lf 136904835899593)) (node (lf 3440943) (lf 91262283989028) (lf 3440943) (lf 3440943))) (node (node (lf 10773348921001831055364) (lf 927820693310341136) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 131956429406352) (lf 1117012562409111616) (lf 131956429406352) (lf 131956429406352)) (node (lf 16443662515) (lf 111057050468426) (lf 16443662515) (lf 16443662515)) (node (lf 3408225) (lf 801732000385220646) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1105927) (lf 1116982327450206224) (lf 1098976173398786098) (lf 1105927)) (node (lf 12148170901) (lf 7896107269240841109532) (lf 12148170901) (lf 12148170901)) (node (lf 53332555816989) (lf 111057050353676) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846119099) (lf 1044932977064558604) (lf 16846119099) (lf 16846119099))) (node (node (lf 10403094675) (lf 981880387217866798) (lf 9003056051943247773766) (lf 10403094675)) (node (lf 2072763) (lf 1080977167783411752) (lf 2072763) (lf 2072763)) (node (lf 7047258149) (lf 122608834625572) (lf 7047258149) (lf 7047258149)) (node (lf 3293443) (lf 801722100888190996) (lf 3293443) (lf 3293443))) (node (node (lf 14832378013) (lf 1117002671837872200) (lf 14832378013) (lf 14832378013)) (node (lf 128106595147973) (lf 9298086853637220974644) (lf 128106595147973) (lf 128106595147973)) (node (lf 68727060930667) (lf 891817741928415288) (lf 68727060930667) (lf 68727060930667)) (node (lf 3350935) (lf 828760191729549348) (lf 3350935) (lf 3350935))) (node (node (lf 819750800901554310) (lf 9150395787665754980368) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14832787653) (lf 8855401035659521736776) (lf 14832787653) (lf 14832787653)) (node (lf 139104933028083) (lf 120959097602136) (lf 139104933028083) (lf 139104933028083)) (node (lf 3178861) (lf 9002956955159259398182) (lf 3178861) (lf 3178861)))) (node (node (node (lf 4899282961) (lf 963877533110681628) (lf 8117513249515194957880) (lf 4899282961)) (node (lf 101717107859607) (lf 9150593952646429409308) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103322218653) (lf 134148203995148) (lf 139103322218653) (lf 139103322218653)) (node (lf 1153060609606975708) (lf 1044942872669356044) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12147925139) (lf 1008905283517022260) (lf 8560280157574954451026) (lf 12147925139)) (node (lf 1441222253865320504) (lf 7379508373079091216430) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 7986798663) (lf 14966161444) (lf 7986798663) (lf 7986798663)) (node (lf 3424531) (lf 7453313349478921994260) (lf 3424531) (lf 3424531))) (node (node (lf 1826971) (lf 1080981571400237142) (lf 1826971) (lf 1826971)) (node (lf 6241738821) (lf 1080963973643763766) (lf 6241738821) (lf 6241738821)) (node (lf 16040943791) (lf 1004413780731969604) (lf 16040943791) (lf 16040943791)) (node (lf 3260743) (lf 891820483057057828) (lf 3260743) (lf 3260743))) (node (node (lf 10994736874783047434250) (lf 8265042144118633463824) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 48934106587207) (lf 9298122896727891165262) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986798679) (lf 1099000919389798492) (lf 7986798679) (lf 7986798679)) (node (lf 3375481) (lf 891820483057057834) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1171471) (lf 4295295011) (lf 9002902928456405270596) (lf 1171471)) (node (lf 35737953542185) (lf 1008905279020367912) (lf 35737953542185) (lf 35737953542185)) (node (lf 12987084341976450695200) (lf 882786897200971796) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056431) (lf 115455969345548) (lf 2056431) (lf 2056431))) (node (node (lf 466965) (lf 1135014320695902262) (lf 466965) (lf 466965)) (node (lf 15369543813) (lf 9150512897748741242926) (lf 15369543813) (lf 15369543813)) (node (lf 62129454227497) (lf 122606687453222) (lf 62129454227497) (lf 62129454227497)) (node (lf 3178789) (lf 9002902902068126203924) (lf 3178789) (lf 3178789))) (node (node (lf 6509830161) (lf 1135030262339436640) (lf 6509830161) (lf 6509830161)) (node (lf 13893197967) (lf 981894675969933376) (lf 13893197967) (lf 13893197967)) (node (lf 1974511) (lf 1098986069003329604) (lf 1974511) (lf 1974511)) (node (lf 3359063) (lf 990907372917112868) (lf 3359063) (lf 3359063))) (node (node (lf 1466419) (lf 9298275985030361579536) (lf 1466419) (lf 1466419)) (node (lf 6510288983) (lf 8855446081551400173658) (lf 6510288983) (lf 6510288983)) (node (lf 66528306077753) (lf 1044916484389896204) (lf 66528306077753) (lf 66528306077753)) (node (lf 3383707) (lf 8560118010396182773810) (lf 3383707) (lf 3383707)))))))
set_option maxRecDepth 524288 in
private def p32705 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd56179835484d70b64135426f85b209ba138c2d904e10ad616b82b4838b06540e241c1832a07020e3c195038d084e0cb8212842f065c10b43bd85ea0ef20dfc195037d0c8e178832287f711cc1fd43f988e60fe21fbc47307ed09b616c826c8437065c10d4215832e085210cc19704310c96178832486430bc4190431d85e20c7218fc2f1063d0d66179835886b70bcc1ad43f388e60fca1fac47307e912262378488886f11c421b443388e210ca218c471086110d62388434a2070bcc88151df85e2477a898c4732261453e0cb914ea27b0b6489e5129832a44a28f6c4cd0ba546560568207232a036a8f5c1090f421b9e3f286e6a3d344240e284eb0689479e266852523cb129c2e947138fca1c4a3c2c7a70f091cce3f28732a227444c10347d78b720be43ab87d6a3c713cc275861aa3c301441a241f18d1a07c40b551df80a213d41924097812e024c01142f985ce0be28eec4670d4611f28edc45b09112d6e5ad828904f22a225adcb5b04f62a728ecc17323af043409951d582ea1ea409986f38e9a1bca8e0c181238112062338480a3a7155c2aa84b4a3a31e843f1c7e50fc5473e147828d04fa2a1a8e6c4eb0a4939e61b0836f1cf1472e33a867d0cbd472617a82ef07b1471e23985f3062a0fe28e2c05b13c5470e1a2837b0649470623386a308fa457417151bf8a6a01a424c81df0f661c6e39f871a951f46fc1448279151d46fe554827b16c146f627984ef0d19081e0c98206a3771eec366c79b0d9946e644782891235447e0ca84eb03811c7688f871ca36f13842c98253093206e436287b2a36b1a442d9864ea36712f428751a18ac6157c25a5079832201a40f04e8b868a0e041924e779cee424419990789cef0ce419690b29ce710345de4e61880a0ffc2018bcc96972d545a591a116b139767398e611cba0d847454e619ce639dc1af8e60a3630ce425e82f89cef0d94739ce771ce60dac72b4b15a20e46c4588828d162946c613c827d164d46be33e86730c4146b6349864ea3570d9c1b190988eaf1e6c3ab46e58f361b922c1c5830afa1a323bcc4c9031a1de43ba87c50fda1c143e981a123530a3c2dc51a7894a129c320510989ea44228d2c6830cfe19f40de827102c207ca8d1c55105aa020c0f451a18d2618a42a284410ca2467e2ba919d8fe61fd43e4519b8d2e0b828ccc4670d3e11fa8cbc4c50a6a0644034914703be1c5437f51958e4a1b828c9d1710d4a1a328c8c2f108ea11cc192518f820e040476d518d8c1e185c346518b80e2077a392c7ed0e4946268c481d5039e3c928c4cfa103963d3a8c3d1870992131484f51879ed213047b55185819a0ef212ac2d304a9460e3648750a1eb0b3c87a518184b244228bfc11b022e0d5a8bec74122f71ffc38e51798f3e1bb63fa86eca2ef1a7c233854f06f245d62bb9173a23e1da28b8c6310c5e12d28b7c5390acd070e0ca81c2a2130654884516d8a760d641aa801d0c6e12d28b5c4cd0c2a14928b4c1490145459e087841aa2cb15442bb51638aa2069c0f551618c6e0ee4219515f88ce060487a847f22bb1d243d2c7a70f49456e31681130551456616b863d0aaa1a328abc46f08ba12228aac47105ae18fc346515380760c028a8c5190c31453e2d480cd042d453625f81a0a297138c023830ea283072c89fc19f2277018c38086c98fde1b2235ac6b520ca133c360d13b20cd1ad636086b52272415a31ac74f05f1188e31a868c8c3f188c33a861e8d8300ac7aa46b58d82128424e86b505d241441bd83588eb71a9c32f46b58d8212dc250849d1eaa07641ac819f0dfe1ad43ad913f06f60ccc82846c1a0ce1b0489dd141208d1b0672580271fb6064400b86c120d212dc250849b1eaa419c0ec8535033e1bfc35a87ab06e2418c1df905d05da163c24c84d920a20cf489d514986da392a0cec18d0339451e0c6803103451d4e3a987c18fb61f02360c6c11eaa13448238039096e45160ec819ea2870ce4823514186de392a89fc37506f6414426c804306191b0638386c10eae3d54268904700720b9c2669065096e0ce417c513d8bee03e4136513b86f60c8289cce4b06d2419a89bc5a70c7e086289ac0af01b544ce2648231034544c62fb80f907ed44be176858f015e0eca371c0db0e0a1f14371512d8c16184434646e98dd21e9c3f4472f85a603ac2ed82570c121cbc3ff87dea25718cc219512989d6097c02681c4a24f039c892c0bf017a05aa891c4cf1f1d444e39287ed0fa51c2e28791130e15448623a8565070544160cb824322091c463da850e8d8b1b1438847618f361d8288fc7ff0f8d1d963f68764a23b1ad43ad51138fda1ed238ac7ed0e291af635e87788f6f136418646b98d721eda393c6bd0e4d1d7635c875c804b00b40158027004a444c70591191c2d1c363f7870ca237133c88cc2ef06860c0288bc5850a4d445634c8606a227382c2678e16a2231fb4385510f8f461b663e686d8a21b03cc07b8022a21703d40788022a21301440e242e3859e0b8a883c287050209dc5b051058182167c10b5043a08641241b19058a0870d9c1b69042a207045c08d835aa203440482d836f208544061b48363209943fe12c8298833f06340cf50fd832a129c10881c6a1f70124026816aa1f300a4013802b1be143de87b8e8506da439287bc36f06d63a0287ac18105c1) (ReplayFast.packedGroup 6 0x49be3c8879ea4db0b8c935c13524d31bc43a45267810a028a932c56903f9498e3ac82f8a4831514920477f8efe1e7424046bb8e4e1aea8b1c55122c61c742ba4117822a045c01152618b0e455a92fc265042d49760b5826503e51bde36c86f6a4b706941375259a2e60dda92bc7910ed51f1e3b487c70ae949561a492538ed20dda928c5ef0d19493e1a4924d8aa60dda2d1c5a30d1907a62a981e8a497143c924c6b90e01491e8818382a48b1d24921c7a509011fbe35487eea483020c2a886dca47f043409a51f3a3e6028a91ec083014548ee22592398d2a11fa2f2c10d0c560aaa24cc5e5093148de34b923585c648ce32892318f8a1d0a917c181236148b68ff8574a4570d1c1bb52198d424862914c14924351d663848758a44f443c24052258c5a0d2420d522381160de290bc173242d488631f8436a43f0ed421b52098a9e482290ec08324370b8c90880a2a433470c905d2050ae92c6e2a28693089a043c31483490ca22c6c20d4b518ca22c9e37987fa9453044c31682aa8af32c9c164857916a2482c51451bf8b86197a593c57916a246fc5935217889646c28b4c11308352cd68ed847e950745a409a49bf89d6070a2bcc57915060e5c1c889bf00be2cd290ac69705c5484e08d843496b3153c1bb4b5589ea0c8a5a5c10f088a2cf6314841a8af315e459e8b5124261ac259ec5790d1e2d5454186a916b22c9c2a28b4b137e05f417187470f9615cc2ba85050a9e2cd41c28b3c96972a0c5aa85790d522c9c5ac854507262cd428285730fa21d2c0bc915e96371cfc3fc4ae3824618fc21a457996962c6c90a8a8316aa2cd42828b270d42470c3a387cb22ca2b8c0fa805f137d15ce2bc86630ae52c6e5418b5516962cd42828b590d2615142bc87cf0f4a2c6c5a8844708fe06045934b1b96962cd45418b550a0a2d642a286930af21f243e287d10e96485c51481850d260af458d862b0ca210e4244521796aa2c9c8e1c17322bd2d2e5aa8b4b16a2470c5ac9213a42a482e0ba84492415470e34f8545088e470c0bd847ea3871e7c3d187c50f96484a5a5cb551696470c90ac2c91451470e90089bf02e201ec8e186d90e8e2c9c8afc6a105c52d2e5a5915ea42719443348574a4231b6c3a4520f8d460b8a906c7a50e45482e59391b18d4646c2904c08506ed481e3e58576a1eb1a8c87a5179826a45e423f51c3870a470c05152058e961f42901c187091148060c387eea3ff47d424051fd830a122287ac28921e947ee22e8142a3f3153c2bb51f788fe47d63d287cea3e71da436b51f18aa607aa8f4c6bd0ea910663148418a3b719448e7c7c50f3d457e5ac915f145146fe5ac8447237d470e0428b3ca37f1a5c0bc8a83051246de8d582e0969706145a551b185c646ae3a4919b8f4a11fa8c5c7ad0f3945b635f86f8969712241c2839108aa2d2a8b3c14d0f5d457e1c2839107262cf45aa89bf010a153c03d85450d2605c436ec0a30aea1b743e85151898e1f5a8a6c6290f994506225847ca2671f2c2ba4b4b967a2d542a78b4a951f03342d48218900b193c26086508c6b131c31a41f185b607c2401c2f3238520060c891be8fff06548f447fd831e46da3bcc22d0ef11fd601591408e5f09f439747f3859e457a3f7c46f23b51fb61b491aa8fcb00b48d847dda39e2a3a3edc2cf23351f5629b918a8f9b11a48b347b785d21eda3d3c03522651e6e0c6914c8f2b0bcc8b6474d8bd245420cdc18d033507a616a81e883c306440f041df8322077a1a6c2eb069911fe233847e86130ba4184430f85d20c3a12bc2d304ad06e60c781b8836f063c0db41eb85aa07aa0d0c18d0341068e0c681a28417064c105420983260822170c2cf05c10b7e16782de85bb0b3c16e43b185da0ec2185c2e906150c36174830c86230ba418843ad85da0eb21d7c2ed075d105e2348416883711a420d437788da0dda20ac46908291bd63a686f48e971d343a546dd8e9a1b720a6c7a702991bc63d386f08ee31e9c3b8473f8f4e1e5236dc7a70db5002e39f800a8e131cfc38446cf8e7e1b3a35fc79b0d7d1e363cd878c8dab1e6c36a477b8f361dea3e5c7cd0f951dbe3e6876e8e431f3439040bb8fca02ea396c7e50e591e063f287808f8b1fd43f947918fea1e423b3c7f50ecd1cee3fa873a8e571fd439547ad8ffe1eb2361c7ff0d851e3e3ff878e8eff1ffc3bf47698ffe1da239cc7ff0e7117963e285e48f671f143ea47998f8a1e623c5c7c50f151cde3e287368da71f6c36947898fde1e2237ec7ed0df91ace3f686b28eeb1fb43ba4671900619c23d8c8010ce11ebe40286708f5b1ff433845e58fba179224cc7af09311eae3d684988dfb1eac24c46fb8f66126237cc7b10931053637d814c8def1be40a646f58dfa053236fc6f702991b0e37a814c81771b7c05d400b8d86002a35fc6bf00151aee35d800a8d6f1adc00546b38d66002a154c2d105510aae16882aa883311a420c43e988d60fa21f5c46b07d50de6236837887670bb41d9447d88ce11f223cc46708f111ee233847aa3bb06048ee512b88e244aa8c0c4f5230147be35190f4a2ff0bcc8bf51858b5246128a3c4c5228d455e0c29156a26f065c89b515b85a2456a8a5c2e92295454e1779152a2c311c48b041f385b607ca1c1c47507050c061778300885f11c4217435d85e60d721abc2f306ad)) (q (ReplayFast.packedGroup 6 0xb6c3db8d571ae232d426c80430666076401581a10e0e1c0436686b900c649942864c17a492142a3dbc03f1bce4ca460b87b71976076498a47b7982e1edc66d8039065607646f547b7982e0cac26c859103260b9c16c82db2656010c0df81c1002e1294655853506c21be466087610f6e0d62995c1d926554ca6994932d1a6115062a086fca6534cb49944d9580723652996c2d705b20b6c99681bea65700e41958d95a4c6068201fc2d705b20b6c01f8d9526524cac996c0190436129c0e0532b85b20b6c0df53299bce347c6928cad1a6734cc01c81d9264334640cf51f385ae0b6416d82150426129c00c81c69bc30b5c16c8d7d2622347a01fc03f1b2b35c460bcde106de314a3dbc375061900fe0c98de705b20b6c60b81d9037e070465a8cbb19c2336c01f8017094a13541738339195614d41b08cc106b20dd43db875d23e61eaa60bcde7182e36546ab8cbb262b0ce4973c0391bd7498c0cf4d959b2a32d466d84d905d2064c65585351bd61be48f9c597198e0dac1e08cd29bd700b4199875705f13466016836f06c234626cac4d90666010c0158d95033e1bfc380911d0d720c3c28784051acd365601582e90eb21f9268cc4d90666010c37f87070e02447436686b90f6e018c2868177010a15ac8f94c17859a35f46ca8c1719c237ac17380390672346426c8043032614d40cf86ff0e02447437e86b90f6e0c3c2cb85950b261434287854f25821a643c287ae98ef309463b82db05b2126c0e0527fa4fe143a921d2490a19350e29a86fc9a7f087414a4d1b894a0d6239ad2430e6931de6128de705ae19ec16c868905b64c541808327068606fc0e09319007e006425384d50c42086c3ee8d1b1a7e351c63b8d432642165c9734c77878e040463b52e7861e1d7c35e810118ee0f1c9738d42994f12ec1148ca6a64f0ec4992c6bd0ebd492e25f924b0f354c8e1ff8c00a64334fc1ef8d42a63f101420589eca63b27c41ff89f8a63319ec16c868926314c6e236808b02994c6614e82950b96186298bc707033d4c5616c82db001a06fa653c591194d4bde3bd8706a5c31afc3834de785b20b6c27a8051038d354e6a98de71ba217fc6e24de78c0618046f34d539a8e35342fe8d529a030b6416d911e99fb148430c4cf9899e0d0c8a94ce986520be2673c58507310c2626c8308994f17f42dc4c25994e30942628cfc984b309497b8d00984b329c970821d184a00d40d187050f6633a467c8ce70b224b8410e82d90b7217ec14e4cf984724b82674cc2501fe33a2675c2d705b231a606685a9043530966128c6919fa0dc46758cf8a6270b6c97751a98b2202b413d82070e4a1f4c8d453118b3e0852675c36f079a33aa987c53520f14c362c892e2a6170cdc17c53098bf60a62983c33309b24c16021830ea60719ec3448620a60300e495f52ff89d20c8a97ec59725cf02e41d852e3a5f60682970c2d925ce4bf467392e1162229cc14492e2a5fb329c973867b05b21a2497b8d01044e2c4453992eb19d20a2c30e8578a5f716e497cc7b30e094bde6128cfd06de0dc467583cb19f14ba69748296a5cf0b6414a92e6a5eb16442dc52f389921644978c5b90fb21c240d15265813a4992977c58503f94b9e9738ce925db09ec13c8a74a5d70b6414a52e98cf61a2430c52e7994e4b8467382d9043e4b8a972c5c705954b8e14a8ce8a5c30b5c16c82152526167c6348d010462329a960c40525814b7e168862b0f594b76350921b82fa486a3acc759033d168e2d385a2a5b718ac32852d980f605c409a52d78cea0fe28cdd19b0f5d4936045924ca3670cd48d952d582f6042437387a109014b4e091863f08654b4635285c70c394a3e34a928ea59f1ab430e52cd88ba4b2e35691fca423484417052c9821a18ac15452c78bea09c2962c695087a11fa961c17f090103be2f180ef04ad4b0607685d907d12d462268b508df71c2437d52bf89960be28e7d1cf0ca54af6304866b0add2ff620583ff17f94aee2a78574a57309f407585db04ad39ce73990710c0243ca739c5fd0c0641d2730ce611ce62fd2959c40925654ade2808adca3f3140c8fc43fb81f20fea95ac62916694ace1ff840b178143462ec8606a10b39743f6908506de4342063c0cb018e05aa958c3bb08c5432e8658e8506c6424a52dc447089210ec52d50f7876a0fca847d0f7211d2dd6315862916e9497e0bc869705020b82920c2d7023205aa87ed0fd24bd48ee09e912485570aac39dc73b0e85483e0c0920ea26711342a2869302ea48ec8998b348a5b05c4349807b248114ae295849b0a592a0e0b886db0de22a0a957c07b02e248ec956d10f01454aae07785e3029a1cd412a46f78dee028a954c3b507ed4a6e94d811f04254a9e02081b8a537453c94d8214a54b03640b78132a54705d491d52a18c521942941d28302654a7e223844d14bd4a7610c91370b5210ca94dc5a708654a663b787a2a52f045406e8142a52b03b40a652938182084a948c0f907f14a3e23e928da39e193a59ac69516694a2e17a82f308614a2600c80e6a50f1bd43b95285964e04d2941c6f10e792d46086862b16a204d2899c7a30cd244ca940c04109b645b2915c54f245549fe35c87aaa4fb0ed4898527b8d7e1c6293cc6b90ea149de8e7847ca4eb1b9c3a282e0a4e71aa490052718f021e828f9d1f306ed) (ReplayFast.packedGroup 6 0x377c9c48db50b1e0bb437d91449a1700c425f818d1ab6104c6b282e91a16345637f91449a1714d438a86fd261e165c2c782a11a464dfc6c04c6f98de345c1b8836f1a2a0f346854d41a486067a662c0c101cd0eae93c82f886970d2c1d58cc506d23682662d1dd1b4233141e783c31b3a315c25c8d410cf21a1c1228619053d35066d6858f18ae35040eb85ff045a4b8a943c4db0082074c0db51dd806200cc1e68cb8a28b12fc8a24da19b4236a26f2c4bf033d36861e68de49b0708b42bc4bf589b613645f7cca923be32fa299c1810d460b848ae91dc87570d2c64583ab0a660d8c640453398ae19e434383cb194a325c30c85fd077e4e2c1ef8c908757322c1a58c57190e2fbc5fa8c81194611d423991df18da01040e98027077e32440c7806b05d62f0425c853307561bfc0cf8c6687571acc1d586fc97eb0d8c6454bef98ae19e423784730d0e11c464b836319020f2c65286190bfa4c8a1a5c34b27012f06239847509b6136463691df190d1f5e35b875d26750d2e3eb936d06960d9c62b8dad17de2f042fe8da097df19e434386189783315c6d083c71b3a2fbc19d846f08e62f341ff8bc097df11bc2398471067a360c1ef8bef08762fd28c2d28706ed357e3b88376882711cc23a84db09b233bc8ef8d5a86971f5c9b68c570cf211cc34384750c324e4c6af8d811ad617f48c28cef272a104c1a58d65064e0cbc9ad8d5b094e0c729cad3951ad50d2e26d818f0bfa12ec17584131aca4d6c1a585890f561ae428781cd197146166c08d6b0bfa12ec175847308e211d48ef8d5b09b24e542098d6505ea46149ad8d23069616240c986fd0fa616e41138cb8a72b11bc239847126474c8c5f7539386da1f5a9c8d39103b233429c8c043065612f42378475073602746ab538f88e611d467b91df1b112f9e67f91df1b252f7623984751a0a477c6cc434b88de11cc23a834b17ce0ffc5ee535b88e611c49ad538d818208623ebd36d18ae11cc2388da51bbe01ac25d8027271a35bc9c78db505ea46146978dc30b220cd42fe87d7044e335a9c7cda526da01ac013938d074a0f4a9c6cc571bbe12ec33c8687078e36d430c8dc30bfa0cec9c482eb08de11cc238847527160f7c6c691df19f6063c02081d30a1e1ed435983a726454e2e239847108ea2fbc1a48bdca71311cc23a84db09b24e1e67d91df1b194e168fa8574a707028437a536da6da4e0664d836719154db61e8936d07a20dc41b78d6ea6ff167c060824304314db66d48de586c635ea6ecc259220935d68f49264993f011c271830c98af315c9b68d7498af315c6f28371193e37626e4c40b17b9327e1e68c9f020237229bed1d10c1147ae076817b07fe1a548f5847ca6f711cc238847506ae0d5400d9379895a0ef29bbc59f04314dd6239847126ad07a604581e8a6e705d49b8d36708fd4dbe3c48750a6db315c1b78de4a6d71a842a7817d26d3481c1705367a3ea15da9b2c6a105bd481e9038746a6c71f6c9b0d2310c9d4d7e19c83331ad6362418f831d26bb003424d8300a6b7030c1de535984b20a525a0c40516814d5e17a9184a6ab08c40d0526d987a477c613445f8d52117c8fe5229889a01ec0b88693245249b29a9c5d901da1a7414682e1263f1d143c087e307d60ccc30452358d2e18a491a515b8452456a5aac05116a91a9e35586208c471a9c311531da63e4c729a8c77b080a0ec29a7c047036d4d362759336a69713a419046e38dc6451a370c7750dc11ca63bd8728a6934c941d653478bfa103a9a2c633085d4d0e2db93418a8a142299fd249033d4cf617680b700ce1aca99dc4d90666010c1865339866642d299bc25903894cd626d92a6a6671364199850e8e1b1c3435b533184b2085a1fdc5f707f54cbe24e849b06f60c84996c01706b14cae2068a5ea653132c01c81a2a62b13242c881a125db081c39286fea5d305cc93652658172165c1d951f3a6361eba3f5c74b0fd5460e34e86070fd637ae3a582e09acf1a741704d318d661b82036cc1f03fe01b426584c91bc235f411e82431a7231f40818d66981f129c24f85288dcb0be48f483b080db37ac60c806d02063122036cc331bd634c460c803f007233ac0c78c0f188630bc3728c5d046201b43d346e585ae0b642cf823d042901b62c780af05da00fc0c782cd0dfe1c1c38287750dca1ecc1d883b3226a16e42dd84050bb203b43148445021e05bc34886090fd2010439f814d0d6601b420d4deb85ae0b6411f92929bcf07ec29346dd8a8a1b72291c5850a4534c601f82d705b2073461980391bce441469892930b12087411d879b0e0a1ecc62e8c2f0bfe16e26f3cc191866379c01c803f039a1e6c383875705ce1f926f3c2d705b2087411882150b3e3172663c4d90a19309616c829c807f3094680803e995b02b40578cad19d6331a6b8c0691a0d355e01682f92306018a63bd11d0e9e0be203cc0790d6500fe63b803f1aae12fc25e8cb49aaf35c42658cd8807f31dc01f8c248dbf1ccc36f47838ede1e0a699c0b90d6534c616b82d90182086a374c0ed21a21ba40844d258ad2143230dc5cb0c3533069768a72995717ec58a82991a711ede25685d2807f00fc3db821d23e632ac6608cd9044e34c2660c21d23e616b416c8cc1195a088c9748cb0998308748f98de7044e34cc6924cab996a089c68f47b79bce))) (q (q (ReplayFast.packedGroup 6 0x5bc23e87a10f3e1b9c376814702111fc696f862b0fe2193a3d8c7910f6150d62728524a5074b240869282a6b715849ad54338e8a1cb411a543187724e7a5e0c179178150be33f8685076e17142d54bc181b22f02a16c3f707e603dc190542b85ea0bc41f95429832e0bd42d484b4a84f08a47a45425809e09c2a11c4c5033d50860808e92a83f0edc1f951ab83021a8c22391ab04fe1f6a23cc69508f146de0c091b688f3111c23c541d86e2396aa0dd299244950660899417a4ae4892593c629021e193c5938132a4ef49dc96d540d8fc61f14a0653c1851a4f02a06c5b32819505607c8270a82740f41998f72a81719dc3428618a5731ba44d051d5a3aa11fa81ed03d2572502c7c8541187fe2b22a07c043260e3674031540d8c9a199c303540b845208c47a553c9a7924d3aa04c14f0865501e2258532a80b116c1ed540381d64e8a8dbc449236d1cd634d8734a80317641f547e18f8a1f8239ac17b0e694ffe34f8480a7271a7c23c52b9a07a3a9a7b9d3931ee51cd695c840b0e694ff658d8b2ea7f710242058b84a7f30bec2e884d2a7ef03240b553f5a202394472283611c914fce1b190a68b1b163437e431189c60c429f8c0af07614fbe01587e50666010c89d53ed81f209ba9a7c4e3269d1cbe206872ea7d74354746836321354fa675782271d794f3e06493cea7cf05cc3ed53e5a1d23a0c1b79090a7c71e443a152a1821e4a1495053e1a7c241f41989092a7c30cb419b90b4828f051c0994e41844e39025fccc0707fe2fe29efc04d03894f76553827915194f6e1148e949ee73dcc74e82291e854f6654782709ef73da470c83631ef54f5e56c8405158d4ed609182b486bf4ed47bd8f6906be3e329eac05103854f0e02693c2a7a70dac70553d185c21fac30453bd8cfe19dc9de53cf855a0862377c72d0ddd4f3634d817b081612029e5ce9304523c829e4c70f0ec2452a9e1c25f03893d7e9e18331066e3d7a9e3c36906ed4f160c093bea7873d8c1968f6ca78305e420593bea763030410b47e7a7621f9a9dfc6a3248b49148f751bba376018a9dec45b0cbd4eee2ff90eca77311741cf53b7818e0ef29bed37d09014ed69da8f6506ca3d829dac36106d63dda9d9c7a327631f2c2b750d9a1b23d841b48e0aa1b30dbc1b08e0ea13f427c86c83631d214ebe26c8800a6a702b483c46358fbe181a173c2e70c691b8e01886e2a35308bc8d446e9880a1ba2955c46b255510062009352a62b089c98a4d198986346295ac43d256943f602690fca43b05f490e5243897e490a3bfc3fd0efd4eb6018819e97eb08a45fa462385ae188a98dc24925d5493e16a931aa44b022c92741138226489291ec17d247946c60bf91b0a66b074c99a521582e648523eac1910fa91e9e0c687a6a75701a429a81dea753131c98553a7883a0d6a948c5f725214e9627284e70d194e8622c93a0a747176c12a437988fe4a641bc53a1876a4e7a8e7c69f0a8a473c951539f823610ca9cec04f063d4e6e0ac815102854e662768320a72f012c0b55395852607029c9d393044e089477f53939d9608c480d503da72640f41188ed4a727089c1128f1aa0ff41fc1139002a72300fc0e681c91a994e3e2d18218a71711d4048816aa71305e4084538192c20ffc4bd536d840208d29adc55d09691fce35187f2a66f15a41d0532380ea10941ad53178cee19fc32f52e38d4a186293cc5cb0c3d46ce0ba8132a22705cc91f50798b22081a3bfc69b02f61dfc9604d41846208a465741d783ae350462683cb1b860dc46e74d4189f2075c1e881011a851b96237847308e2293421d8a4e83af13e4889834b189a075c27c91131a860f241a59079097a2f9c6a08c2d188e308c2cb80b907be00e43724c6f8eea0ec21d5c3df25f9075e27c91131a862f9c6a0834b20f231bc8828259189a12f42098c23186200e40eb8603075646ca936c23d042d45161128cd0a2272f9c18184f9068a41e4080939117cd41e66b5810109f20d2c61b4da18b3e174a66fc247053d31be6378cf6994f0d245dd4c6f89f2309c080834a97eb02b42c89113194d2fbe239847517dd2f9e27c8da102024e3a3f2c02b2289104e20981d917e9104e66f810108251d6612c821700324cda209c4d909b6122c27c8d4317ea00ac3ac8bdd262e124c3ab87e507a2104a3acc4f917ea00ac5f38d4319be122c24884930bfa1d643f28413033e1c143d98c6f20f11d662458758a48707640d051dda5f206826d0c34b1b4141e61e693889b4311cc23a926c97eb11cc23a8bf49b3b1b3c3b14b4188162d026a1c34b18393506197832b1ad534d62a285b69a2f064425c8d429a2b0a045e0d27502110d2e1a58c6717820d2c68a837119ad34561e6836f197114fe29f850899bf136c26c938e98df19242db4bc18696337a37dc58f0b710d2e1a58c5718de1bec6518be717824dec6dd4be788e611d426d84d917cd2f0668a84bf031a11c423a8bc10a5e0d5268ac0311a29342e00d80e697830bb438a86fd20f2165c2c782a11a6a4dfc6f746fb8696315c37d8bc1006212fc237847108ea0d5c1aa8017094a342c2b481fb03ee0e6c0e1832718da07346a04d0b88de11d41cf8399013a07d419381c318da1fd602087f48df731bc1a58c5708e211d49bd835706aa005c25291910a6a00c425f818d06e20dbc68583d1079a) (ReplayFast.packedGroup 6 0x17a42f384b4aa9b17642028608aa9717b407c93ed07ee09c41498a8eaa9317ac30c540181da1014a005547a3fe4592aa1c5192a854b0e34f92c2aa8b0d441c155438a3e45c2aa0c6a50cbd54fe3358576a7b737c41148e069e6b4f6c79a553d807e33340e68dc4aa7717ac1fc5539863a516ca9bc4f10d191c76045871caa6b153c2a88af2a917522c84a55338d5a1222a98c19503e554be0be94eeaa5b012c18f552b82fa0b8a38ec5510aea1c740f555198aa64934a8c81eaa423484405147e18fc21932a94c54f29dd549e34b936124bd549629d8354aa4719cc33e861ca913522489e53d981f24a4489893d527b1548614f913caa3f171c971551d8a3614548b8551b83d24934a8cc7710e45075e0eb8c56a4171a8490582deaa2f06340e5804125c34b840cd53738d3e4dcaa8ac3490a9e1a4c2a284410c5215bc3e7873f0ee2106ca89c14906ed54468758333216d543e05780ad200d543634f86951755537e2828572a61700a498550fd818a43f2a55c4cb29bd520634d9480a92b05dca4a43b78bde0edaa36c69928d9500e13e9402a83f17bca0f52238aa6488a9d4c02d2751490e0159242a86318dca1853ed8bee4fb29eac4f527a946162369184a6a302bc9a8516385aa458a92ec2db24b93a2ea558e8aa97f52fc9ff539987024e62a85c0331c114e061f783bc92b34e04205840512b1139627284cf0a4d54263898744aa0f14e41aa550595aa1014562550386264a42a80c1590865533603a842b0249532e74d8eb3039a3bd27d7cfaf1eca073484b5393a99653329c2c6990dd13f1634f938527253cb679681d903963f12a7fc17b23ed13be27781c0a9fb0ffc5ca54fb84f62d7aa5cd4b9174947de34f91f70ae953e654e828d156d50462059410a9d753aca3c53b38d3e4ecc23f54f7953a1fcc55954f5897e0ccc02181a0a9e708f413854f1a9e653c47ad54f3a9e2072c7d454f183aa073c79854e7a9ce3f240e58f8ea9cf0764a7354efa9d6457aa76c18102ea281a200c179080153ae90294b6a9d3385c0e58e28a2db011c8b653299c2e074c7024f2d9f16074c7965263a652132c01c926292bb25741ff89749e4f3de40e98f26a9cf3cc40e98f8ea9cb1ecc38b54e3897e43caa70d4e11e5f076c0e781d51e5d53867d38f2303a63d627d3c1d903963e9aa6fc4c3097a3e3aa6ec4bf098a132c84d54db89de070a925c4db039a492aa6cc02d22a153260e594c88b7716442dd54d79ece074c79254d58b1e16eaa62c1cb2989534e2829206a9a33d540e58fa2a6e31a7c9b854cf9f46074c83254cd956e102c55954cb8812103456a4f999f32074c0ec8f1e9f333cec0e58f98a99301040d054c78972130c84854c58082530e26281a0a2773a8c07f8f54834300ac89d81a09de73bcc07f90469c47010c0208e22806f00dc8a854c18986461a496c179125952fe34f9366a40f1a8490391c2a5334a6492654bd821a4ba2a2ec179051a51e2496c17b28b923ae475892ca367043c21f91b2a97723cc4a58867121625ac2ed84430c5952e62028b9291d70a3447554b78d4215d2a5ac32d1cd548b634f922ca967102c2068b80a2bb0604351848122ba483aa58c6a10ae252be902915ea95b102c52154ab85e20bbc1a254a9819a0f62a53d2a908c551ce08f9472a94b10e496c5179888e11fa866c53906fa0d52844c4570cbd42160bf91789cbb3a1c1b490cc8fdb397484287ed06e20db484454a3a7c6044a6afcd5f0e9145e603d844922f152862068e76a93f2a3c1fd549d808e06e28a0c691081645025e0c4051781459e2ec9166a937151496d549982a21222909c4552425520634e9480826f036409b54978b661a440be82830fb61fac868549582f205bc4c8549383021202a48c7c50c9546de35191b6a6fb1a6c2ec83fd26f9523e229865ea91b5234140828713a952362bc828d13650c460238310a9170cb485b5489951e44c2582c3ff16092c0e20584051605030e06183d2a90f2a3c9bf83d4a90b399c1998e82a37f19fc33b91bea9070cac66354818d222e9aa11c031284551fe82890650656411a496c92d04f223ea93bc44b24ed51f678a8f8b044a40d2a3dd0711c9e0dbc82554798d420b82a3bc40b081a24e2a3ac93d081225ea2b3c4ab095e159a5fccbf9081610145f94ef786c63bdaa39c3bb086d51c62a28b349e9b3aa41148f4ca8df167c10b546d8d361a745d14ed7844e3b5a9e8c69d27a151ae0159314a8d3009c0148dfca27f00ac89f5467805644ec0cd5465966e2cc421e8b2ea8c74a44730545b89da0c72959c49b28b539869598e60a8c342c419990e2a8bf511c3ed545d82de28d25e0c0ed17813a2e74584ed068904dea219269026d516e24e8566a8b3173498b545782e6510c934812ea8ab05cc9359442a8a714e41ac5451801a003c04d50e78bfe439aa27c197123e4ed4480544d851a102c22485328f630a343d84b738c522dcaa18c459286123ae13e88eaa89709f440f54498cee1a1467e54478ee21d22a22c4e50a4d510e0b982e0a63f129c25685668f6303b42ec840d02f21a7498f87da8c5b11b4089862d0f6151061408578a87f0d9c926543da5be1d0207ac26d04d603d40e1543ba87609c21dbc3b707ed1f9e34c85b30a8a1f9c302543b82b20ad2a1cc3a5258150de18983f2828f06540cb826a8213)) (q (ReplayFast.packedGroup 6 0x32aa0cdcc7d07960112004cccd007e05540ae816302ce00241228d47039209441258dd1099231f4022821d033a1bfc392907901720f1c6d740099892324c0568ccd006a087460a803f05b20b1416181cb03361bfc38a91111b96344c0349197261e545c0f38493001209449534cab9a8e18743ee4c7d9b960dbc6244c338462089c64992931a55304e239925094e71a4c36e43bb962a1f6a08fc11f077610c2516c4eb114f07b40e1487387e20c92428c6990e8a1d1c3f187cb2a7e1822423c2d301d61bd23fec697021e111497447f1810a4b723efc43b0692106e23f926f08350aae8e1810d05551f060e781d30c111cde349949a8e1b010425e83391aad1c0e2f686208c8f15442c9c69f26ce4b0a270c4a5095a086407a44978bb24b7c3ef954c859b0a34a2042a582f249d2151c0b92add0a4625f819c84a7556480782251df1081e26584bf209507861448ba8836f129424e8524836712ac2518524836344c488441afa5224f549f640fd85b203c49fb80b18bda09b2036c70d036d0026018819b0e0e1bfc38a818f27560a94004806d0406094c0d786bf114e0dc43f88697110501b65028a9106e22a1c0b987db0d2e4d82004c03103361bfc38a93ab0a6a1314383818f06e2164400486fd036606c426d84e10d7e02b4502803103361c0c3e0806d0c8e4b7c37591d9150d01b62628b63240e151a004c03103360dc437f87070daa1c94004907904a6081c03688a70c8e4b7c37591d9110501b6439807d10a2191c96f817d0e821f6a022c2d9059a00fc609818f196a01b410e82c3058a341c6198d771ae200c429a9147232e1bfc38381e70e2a1c940f080451afa03f40588d39048a31f4056907904a606bc0d386bf040f211c44188a702560b74323943c816314d48a386ff0e2a078438187c10e0a1cdc38386d50e4a465c0f281e7098a00c40e480b081fb32d4619806d043a00c46b8803f05ae0b6468f8c6919f635841769516816314d415182a50b2209441038009000602c43fe829102de01f40be8a2c808b341c6bb8535186635c465a806d043a451c37f871503c21c0c3e087050e6e1c9401f919703ca079c2628031058a063c60982cd05b2090412582471a3e31f469c82a3054a02b40e48251040e125c2c986b3008a03f4148c14d0e921ebc1488b6322be151a148c6970d220a42036c06d196a29cc1128227043e31f46be931b1a7129ce0368cb5007e0b649758d3903920944539406d996a0b5c16c8d1f1bc201b49498215006231f42c4823119564bc267dc0a905ae0b646348213047e35840578c7c99af0dec1ac4c51832201a435943a1831e45b20ebc1d719ad0bae2398475067e565a0ebcc51006234bc6ef84c92b5a0bac6d281d7033e1c1c3ab83a11ade56bc17c43a18062067c37f818d08e211d41aa937b06ae14bc24e8db5001e0bb418086fd0686104c62b41d78062075c1d08d6f099e11c423a8357001e44621d0c36f1bb90bae6978ddf0992314401882eb03ae072c67d84eb07420d8c6b74c9b8b0a0e7a1d0c4cf0686445a175c06b05d63634018818d08de11d40cf83630dfe1c1c6b786b30d9a56ac64d834b099e370c04e83a09b87018c19391529a5f34bc6c6c47308ea010402193869a5f31446978da506d23772697c03108e211d41aa937b06ae3774252849d1b6a003c0328017098a0dbc8c882ed1a5e35bc6c6876306020d0c6e18dd998ae352e1ef9306874316141a183a09a5f0634384800b033e56ac05c81cb03aa326c6978cfb1bb2352aad7c32708e611d419c832d18ae565c6c651dd89924774a6a55ab815e02b4ad541d798ae07340eb8ddf2b5a56bc11892f10bfa370aad7c34b18a156b62c8858f2b5734bc9ba8db4a81b1a5c14187db0e8a50343a153c9a006401c19893c8a49312fc0ec87e524924cca2b8c64d0cd215c2ad4c5eb07e5569e2c28620ab4b17242e084b4ab470b6c2b1868cab2f13a418e41218242565aacdd59b0c994a16942864eab43290c06c8b30ab3f18dc25a834f086956762cd859d273d566e3fd874b05c504de14081368fd71fac3024599aaa616742cc959982c60fdaacbc11f004556560fa8afca83f0ed4a0f90f707ea19f42f98159221a12d41a98436a46748cc1705593a4d20b82ac8c15b086d488609192208c6f18dc31d84b4a5ef4bdc0d1558f97e607ec4f65325a64a0c2aac0c4c72b01563627385ef0969562e0fa93d4aaf355e4abe55898d565522ac3c6ad2a914d1e383878d1ad211ac2339346a6df0be49b7840eab0b0f0c6225583a3d20be2ac0c2f923d255f2abfc58f075955f62c7846908d60eb2abdc77d0e121e9aabac6bd2ae955e63ba8786aaef1e2c3af430988da11ac184557588d211ac05783aeaae74474983557180860c2a037c71500de078408886b2aadf165c103556d804e018aab5c37b067a0142ab4c6ff0fc949c63b187090fc90fae9ff927107d554660459518aacf0b642f6868caabf0fbc9c5405180a2557aab2c51b0a2a12d287dd0fb038d5566aac8231044e3b22ab1c05d1331558602d89b4aabf13d4190555d8be60fe2aadc3311ee5556674d82291e814f261ef93c8a5e31324978555780b628222d0c5a50b421a32aaac4eb0389554e2cd85990d1947c606e80e1012d352604591f09a8f35246a3816aaaa31bb43a182dca48b1a840c09244aa9f) (q (ReplayFast.packedGroup 6 0xdbc1b49005075201cc03a8017008a348c1b8900b02d60444801837b2732142c19083f1094a0d54211868d0906161c1cc411180f20dbc65a8f9b06d240141d4807500e60114691816b01d240247e780b31a3a0dc4805830319f617f480783c1200e0f7c0884cfb85d2074c02080270a6a064425c9333020a1ed438a911d00de4eac99d81e503ce461265ac07906de02cc1b49005034a1b8c8018f4124e255a499d87151925142e1bd939c875302cc03c836f07523e6c0e984db0972402419d850b196a10142874cb58a1601e41b780b320120cec1d48f9b03a601040138fcf0a6a063c68e87b50e2a44449d5933503ca041c08292ab111201ba285c07906de02cc804833b07523e6c0e984db0972142c80785fd0a1e32d43de450b80f20dbc059900907523e6c1b4900506e2402c7e7850b078204441bd86c5873607ec1cc450b86de01e41b8900b07820dc41b78079201640241b4900501660ea47cd8fcf02220dec228835682230dbc03c900705da0cec0e98041004e01a40c784b91a3a348480193c9260e503c0f28763223a028438d86c500161ed498793350222142c99943a9816601e41b78369200a1b8c80181a519f61c643b084d905d212e41b8836f00f2402c1b49005004e010c99d930706ea54641ab8fcf083a06440348801200e0ea435f4cfb834a324c03c836f06d2401437190030166335e99d8763196b1c24655c7e51e81324e1b4836f00f254646494c4980f20dbc6244c93a7563f3a638c36f00f2005c0e18c499f9e078c9d54c158a76108c1ad46e386f60142059c36f00f202cc764810120111b7e039837f06ad02ce1b78079016640322a0c4232a49148e2c2852a81670dbc03c837120160f0c1e7900f06d240142a080b320060dec274831d285a17ac29140b386e20dbc03c900b07860f3c8078541200e163c8048f4106620dbc03c8d1d0166072c63e8f9a8a830dbc03c90070b1e13048048d1d06d2401424e932f1e82400c1ef80430662150405987d3039607547cd8ff7225216141fa852b177e17ec69a407986e21b8c60a8c4906e201e43718c150dbe31c476a8ed31d2e133c1e583bf1da23b6476783310b1e02cc0e58eaf18fb13ac88b4c49a2a60f342679034982b1b7c03c8371189230541e6832f2059312625c8ed307960efc76c8ed11d9e0cbc29f4c1589720f441e683c7207240b429f90288dc70d0c19386df00f20dc43718ed51da63b4425c8c151d9e14fc1e58ed8982b01e41b883bf1da51b8e1a183270dbe0dc41e883cd207240d481684c10a7e0f1c8144541a23a1dd418583ad06ea10441aa40b387be010c018818d06d2508c37f8707223a1dd499e86cd061e0c2c1d8806309ba02cc082809f230914fe1ef84d905d217f42c78541000e000c187875f223a1d743d987b50f5614fc2db46df80f20da41b886df067a1b8a36fc6df060e1b8e76583cd202d1b7e81083cd1d990c1e997837b060200340078d1b064101e61b48c49001e01e418386df0602133c80c932f20451b7e1a1833d20310c1e03c8307067a040480a430786e20da4624800f00f20c1c01780d106021344371932f19f640547a18f730dbd1b8e017901f182a3d1236fc5fd0b7b163c9784307860e0c0437183bf20264cbc80e4307860e0efc36f4307867a404a03cc079060d15062c784d909820f7c2fe83b10eee1dd435c87d3268501e663e8cab077e3124007802f031a08c43d380790dfe1c1419387b30602133c2a08c93205e163c20692f08a830ba426c832f0a82409a183c1011e9101e663e8cab077e0ba4624800f031a08c43d386ff0e0a1c043ba87b30d7216f464980af0b1e01e42a083070761324e88d902a8b7b130417484d90a8216f481345418982163c2a094d498fb32ac1e58101206516f62fe85bc98930dc462483bf18f9312665a81011892010c1b8902d1e920f2c03c90329893040480a8c4906e20da40808d071926335a683c49d094a33ec19e8301001a0c841bd901e99f7405c1e5901a99af1274252833d06023d140068ccd86f60c82624cc4919560efc65ac101204d32ae1b88c7d820240b2624c36906e202bc624902106b60d64208837506f6405c8168c3380860cc41ef8c3298930f2c624836918fa324c8128cd72035324e1b48079008204047ce901f2ad6405263ecf4519ae3d0a624c0af06d2010c63e80791e8a31247a44c7d808640948198c4986b60d641ef833108220dd4619d325075d1b8e810932f202d01e605782ed005e063411887a70dc601e437f4c15a04a163c2fe823125e11b7e19e90168b7b4d042de4653899a133c807450b81d61b7ca0144938b66194a128c27929d5072622292a08337527c89e416783b24fba004cc490392372c6898069199a0944018819b0e0e1b5403e809d0e021ae42628009007e058c0b3815502ba0b6416d81fd0ad216146e284db0a1617ec14b8b151a8d07266898069199a0944018819b0e0e1b5403e809d05b64bbca9e419b999a372c004803f02c6059c0aa815d05b2066ca118dd1039254f46a38615052d09466e58c4904a20dc46df419b8336451a128c1271892002416b82cb0cba37446e584c10c8631f40228ccd0062066c0d187050f660efca6a8dae8337002416b82d9186500260048d2b19d6066c120823f07ad066e0048d2b02c6059c33d815502ba0b64344819b0472) (ReplayFast.packedGroup 6 0x24941958853087210f46b8438f9b1a0cac4298dd1116a372c22c89210a8a24a43fb8825071e246ca0d83948fef34e449286950fee05fc6efd28d08fd363669c8925088e363449486950fee476c1ca44798f8a19421cacd39124a111c34a847908fe10240bf8917072a20926eec17f255a11fa6c6cd39124a363421c8dd1116a1544a7f4d8d9a7224940bd8d39124a0cac4298d2f124210f46e888b50aa247da69cc32b10a611746e547f785e60bd43158d3886571fdc6c68ddd06560e3c4944ddd924a05d434a844d1ba222d417982f5123611fc3ce879f0ed21bb43e29225249a24849108903247e0da496d4d8d8fee24940ba8695089a049c32182ef05e60bd441287ed08fe118c3cf92210dda35dc481432b8fee24940ba8695089a049c3218dd1116a0bbc17882f305ea15442968545233220949d9879f07121f1448b92db1206488423190bb065642623fbc7f712520e2c48d82ef05e60e5c412807b0fda36341a4845112411fde6e888b50a5a20943fb838d12351fde6e888b50a5a20942a285510d26113417782f305ea2c6c490922112061cdc3fc87f70ee21f2c911856f0726245c195832f212537460fa88849b970bbc17987ec9b8b09840e24dc382fe47da6dfd32903b253a26dacdb512fa1a7c4c24db58d321a6c4bc4d6f8962128417782f507aa35bc1e94daf80420bbc00a82f507aa0f4c2e580e69b4b0bcc17a93449b2b2d6492b87cc9b1b0bbc17882f31cca395c1c88917065239c26bec6af23f935de03d923e9ae334bc4904d6f81c6174a6b0c08506c60dbc5ac91732575355e2f5942a9a6b159469a4d39920618a491089209a6b0bc4179809907052216412805b110934be08d928a9a5702648904d1f8bda09ac8f180f49a3b15148fb4d1ba1b23dea689c175087e475259ac44b02ea2cd2683cd071c1e00cc7b04d07806200e472b406faab201ba13bc28104ee2a1a67dc28714e9335e26592e6996b3c4c75182271da132ae33985aa993f17b496847b7893a1eda649d4fd17451db63b6827904ee2c92638c0f307c9312634286770c413056a6e94ab1ed212e47b34b139f0a17fc7c44a2da77643a23ffc67507ed1eae508840b14291e0ea0895048ef717ac2fb829a8edb2c4c1408b5e8e3717b41384711883a118a37cc463083a0f62369c24501cd1b2e048808d06b1194e7ac85fd1eb90fc607c832487cf132c6ca43e58bd60fda1d9c175087e11fa1d3c6b50a4a4192129d5a52a9106c6282869f0812551a0c8d1f522c902ce2ec840501da153c04283770f060fa203cc5f7282901be1298f6a800f01bc1f880b306de01e40228d2306e2402c1b49005000e401c20e86df018e0d141bd835706aa01d4256938102d5001e03c806f01660d1403c836f000e403c17683a5004e01bc806837120160da4802837b1f9e02dc0c880691f3601040d886b32a1e0e6e1e78ec883631bfc655400785da0e941b7807900de403425c80b3064e0da4802858f000e400c1bd90091f9e17f405b8f9b09b6074c68b8710816f06c48ef40078b1e0dbc03c806f201a001c02184d905da009c25c836f00f23f3c0c880690a6a1eac37c875d0d7e0e9c983400780f20dbc037900d008613642c782ed004e12e405983271a3a34841b480bb07ce001c99d8fcf032201a429a8d1710021be4363951903ca493435f81d30ee602dc9c18062800f163c17684b90ebe1d8435e83b3000e1be429a8fce81774d24983406f80f20dbc1b8900b06d240147e7858500de027405d839b083a433436f8110873701e41b780b30682400c7e780bb1f36138c037809d0b0a010c8048327200e0f7c18787630e364eac095c1e303f902ee1b780790b0a01a40c880b30682400c1748043004e40241f880451a460dc48058369200a02ec38c87610ef61afc054812b03de0f94208841d0846401c1cd83df2afd0f9627585850682400c0219009064e0f943ff93df002e0d5c1ad8375095a06dc185953b07be0ef480343e59a4601142c2812b03de07b480483e52252041c7fb43e582d601d49918c15036e4634058412b89d6447c0e18017009a012460a816b084a4c8c86681b72ace185c05840bb80de02742c28c4903f901be29a8069032201e41b780b30682400c1748043004e40241938d1d06e2402c1b49005145a1b1c3658715223a01bc35986d327564c3c054807d03c60a8409380bb1f36324c275911f18e20c2c94880f507be17c432990068177327c8a581e503ce49341f283df230a1db409580ba98e30fc41b78079008a348c1b8900b06d24014275912918e232d40e14a2d86de01e42c280b30682400c021802720120fc419380451a460dc48058369200a018c0838ff71e82072c7cd912919ae06dc991816b009228b266bc07906de02cc80483412006010c0138327020e3fdc03181011d923d040e58f9b09d601a40c882e91a460dc48058369200a185c66b87190e2a1b5435f86ff00fa02a48a38127043a039c006800f052a070c60a81ef2acd335e275836f00f21614691837120160da48028c4918e2447c60a956706fa45ba65ac04902d610940924653883a0ef21f8c07906de029c1b8900b090a0ea609f818887370114691900f0ca644b48e6411183e607f2059c36f00f20dc48058369200a02cc08884850752400c053839b06ea335a1d4c48506f6029c1cd411180f2))))) (q (q (q (ReplayFast.packedGroup 6 0x10dc6ab83fb087225f4437897112a205ec23088af0692262c3ce87a90ed21e3c3a5924d0226232c4888dd105720eea42bcd5707221e44206883188ba21ba3c8c45d10ad1bbe48386ef12c622f44b3869108720bbc17982f508ba114442f89570c52043c3c8883102e201ec94285ad0c0216cc1ec93f5048a236a3c8c967072e257c58d838d12891bbe483896708721bbc4ad845d08a2217c4ab8791021e25141a48b1b229a257c3cb83970de64b6441846ef8736241c21c82ef05ea0cac45485cb11ee0f6442f80d10dde1bb43a190f5112522a6195818112ce10e417782f511b6246c4ab88a90b5a088c11483d90fb605043a4885f0de246ca483c43905de0bd432e846108b6115c1ec885f12b6255c0688175021e4754351832a92074a94934925e91ff488423148f781c6172c8e448ef8d2e192a472c2f105e60bd486283df214d0f8608783e0917b102c4ad47919a6a0e341c588bd106214b44af476ba1020f7c83b43e186920b54912855301161dac8c2879107c2105a457c17b08c24b144c5484d9ace374240fc349229916e617882f5285619d46ab83fb11f6103420588ef11e60e441c9915708b623dc40f884d11fe48a42968dd1115d0e6e17782f50b7208741cd8d5711ca240c32e83d8920712c425082ef05ea174c1ec439b8b720874010801512060e6a377c2f305ea476409989072442255a099c173021e04ca1cdc39b0b7247242d6865d0ddd23ae31486970c9d1bbe139821d08720cac48d88a90dde117449088eb07fe2602490c3ff12d5246e17982f52442116416548eb887216f2377c8eb10ea25cc06c810f046a1bbc95248ebaa4e18a443180d928664f9a454c95712ce16f63149526873716e410e84390962128447291c90b5a19742e9839b07fe22a4966845912d616f44c048a9843a2394454891b11d60bc417a8ecf07be3b2a475c2f302063312454c21d11ca4724258865d0b5a10e401082f305ea086491088a901b2218c2de88749153087447291c90cba16b417782f311d622a414293f491d70cac92f828128652396010801512050e6e2dc821d087212c401082f305ea0e6c10b8219193e488446ec96712ae16f6314952706550e6e2dc82ef0b7a3d047fb900f04560e6a2dec5b90b7a217c966814108b2256c4ab817b08c2259c46e8e311bea08ac70348dd86de4ad22dec21d0042005409380d901ce3b1c14288928b730bbc17988dd11ca050441e823f0b7240947218363201d16e64728141124a20f412288eb01a2217c494823f05de0bd42dc8f411c66401c01885bc8b730bc449084c71ac2163c2dc91510fa60004637492982de10e417782f30816256c228845b12ae259c3488b270c024fd2475c8e5028220f4122823f125223aa662ce3106c63fea475cd5705e20bd41fd8cc511d6498c79f4cc59aae0bc417a83fb05de23ac7fb492986620bc417783372005249600a8925047e3312492c2f51236249449483df1a7124a617889289ac30bd469cd2631e8d24a69318f42924b246c178892185e60ca4490901092370bbc17882f5200e0f7c80148e591ba472239dc73b2591237621c84b10042128417982f50b5a19741e789290ba6239448d821924422374314892504e60cac498c69702f24d8a492cd5711b60bc449283df126234e47a881031d3934e66ab88db0806498a498c2ef05e241040818eec924b0bd41778925208a040c778492585ea24949318f5302063a82492cd570806236a48dc925123524a612382411235249625884a105de0bcc17a82470ba6355c46d892507be401c71c83632039249617782f105e64044801892186c638d248dc2ef12363b240818ff692372484194891b24c63a5a48dc91b02063cfa490c2f11d96040c7fc491b8652498a48bc15f0d19240e0a080e691a717b413548b5930211044b544a9a19612a484183691cb5228696685d2905344dc21744a986c20dbc738407f80fe128417784a905e220a488b8e76913b3f040e58f84911f07640e98f2a91170f6432e83d49053227403f888b03b220a417793e4905312842548de700b620a241ec021002a039a40bc4cb033d01fe195883d00fe0e4c1c282f105de0d1427c88a1102e016c350882d0a9e05e49b44817911e4dac40b48a185e20bbc1a2883d0d4201fc1c9838509f246e42a785770f9e1b6c3b888a1102e05f404280a306ee35841b490929143075444ec2ef05e63d8c7ba83631c2520f603f839305e20bbc1a28585107a016c450407f86560bc417783450b0a01fc4bc88a1104b1a8ca4987a90e9643d203fc2f105de0d1427c807f104a07d4195889d118a221635091650fa21d2c429c179051251e2412c07f1072016c44e407f8d3e01fc0bd848080ff1a7c17882ef068a13e42c287a30db21f2c2bb85730a9215442a7807f071207d445c407f85de0bc4179839f1a6a0e0c40d807f02fe028c1b4836f21050e56271949c86570cac4988395124a2094204888510a605d4224847b116a248416288d3021e1e7c37692a4916b0cac45a8930910b0cac1648930904b221448b8389065624c44128921116b115c6d24825872a246c492832b1262374445a843b06924894a0c876b0ed2240c3c8879d104a0b0442948258f9a19841d943959b960cac22d8930871f05fc051432b9b960e541c785ad0656214c17782f50fef05041ec43959a72) (ReplayFast.packedGroup 6 0x1d2437891d90872035c16086a90cbd035e46685711092035c09ac8ab026a22fc39582ca826b22cc08784451205035e466857110921fec16088c7056e22c441c88b302e61f6c3a287e30d42065c0ca80d7115a01e414988bb119201fc43b40d7916605cc3ed87410e721794964862b021a1d0c3e287490de21d1439986a1100e062c101820501d620c406b844d026a194440280692756200438c85e10d7e06d412b4831916605cc3ed87490de220c241cc8b302e61f6c3a486f1032e09340688831889a47623fdc8b3032e0654139828d04f21fec46445718ae220b416188aa905b20c44594571905a1d1c3e587430f8a231c46682c3115622cc15e88b10d4221dc2a287370ae2111c46492cd118520b64599365118d0b06463882d10720b0416188488ff7234c45642c1905a23342d688b3058222fc3fd8840858322cc463882d119a16b4350872b116218ac22682c08ff71fec3a59214907323342d688b30966065c25181951156174c41c88c30d5a4b34424883d0e821d0c39c87c5108222fc395845111621224964820102a21c6c4564841888a23aa41cc8cd115616b441c8849057a22c4315883d0e861f1422391ac907b497c45948399166485c466483184fe21da416c82d0592212415f82c50cba196445888ab091220c44614835889248ba416c82d118622cc9e085c7119120c62d688b3032e0654140881b23de1d14373872d05e64db445d8079115920b60c381fc903703642e788aa8e57048c39548138abe07ca39ec18523f512c6258861f0bda0a522b8c5b30a0615c220bc16f2592112c39e92830f4a040c20b47cd8016171c33e954325c50bce1ff82f28f272f3c521844517891e4626d84bf039a143a3c7c89f0a8a22923b7cb310fe62c723b5c44b0fe50e8627183a08e632294421805f12811cae0cb863f05691bce0b9817110451bbe0bc82dc8c5b1a849b445b9898e0be2258c6ab19f91286352920088fb15147e244378bda09ba20bc69508f90eee84f8e7921160da473143b385a21a642a7862c873703648d9432b8fa6535217ace951d7e089c76242f381da4e22178c72704150bbe142828f0af10b069b09214810f1dc439f83492a262cf203fc5032a9900862a991f2802b52443cf400b80fe0084177801505ea002c1e983d501a20bcc17a800b05de021c1ea8d5701c635bc0438d5705e20bd41fd800b05de0f4c16085ad162a0bc417a808707ea50ac07485d51aae0fec19588fb0af22444100839b04a90cae20582f105ea021c1fa8151001650ac33a848901d2355c1fd802105de00544be88f304fa0f4c1ea85ad01a20cac4c085cf01ce2384160890b04024e8c1cdc7310e564db2195c00b05ea0bbc0438d5707a60f5425884a10c86092c2e942e584fe1fca043c00b05ca021c4ad832b08be4b2c6b7432b80160084177801505ea0f4c1ea82f38496039a043c00b05e636bc179800b05de0bd4043832b07a60f542e7883c86570cac2028403127e262c437839107262614914884085e7002c179808708be35ba179c32b001634bc17782f507a64b3447b85ad0b8e25ac47089810c5222d4a9342e587fe002c17a82ef07a616b420589631b5e171c2e58d2f12ce236c4ab843d11b90ae61cc83a303f302441c14087880a25f2005c087001502263508576810f0bbc17882f50112021c0fc836905723962044c2f105ea022447283631cfe0f7c73642b987be39520fcc2ef05e20bcc17a876a810f0dbc1b0808681130bbc17882f5211a0f7c83e408785e20bcc17a8e6507be39ba005c2f10dde50ac34282f305ea0fd40b0838302b219f421b85b905a603a46ab83fb073610e417282ef010e02246da82b9024e05bc23181f912fa25c44a883b306921e74683878f001507e60b7812705e60bd421b82e505de102c4b5894b12f2043c1a4854f1a0e002ca5d879705761bcc95288e08113021c377808908b650ac33a82f105ea0fd434282f302c20e0c0ac867d086e16e416985d51aae20c420687910726455c431885b10d621d4409846906921a4c2a78629010a1ebc3b88b588113116c377839b010e50ac17882f507ea0564179867d086e03a42dc8d5707f610e40fc808912e6105c4b78393106a14b49148dd1118107e6178942b0d0a0bcc17a83f502c20e0c4a7895503f20e4c416852d2452374445c408982de0b4c17282ef05e60d240448d070726002c3c987970ede1d2c92683bb081a09f442688b68777262c58d8984810f1bbc17882f507ea021c1c8839707360eec2dc82d301d2355c1fd843902de07e4044841785e20bd41fa815905e650ac33e84371aae25c4206893681130bbc17983491a0e02220fcc2f128561a1417982f507ea05841c18d57126610344a84089821e11a4172800b0f261e5c3b7874b0dea4934042881b1082512c426408787361bbc1dd82f128561a1417982f507ea05841c181590cfa10dc2dc82d301d2355c21c82e505de05bc043897d12e225441a48d0700161e4c3c7876f0f3a493423f88cb0d463742043c0e905de0bcc205896b12960d24683810f08d205bc16982e500161e4c3cb876f0dea493404288c503f220e2005c10f03261f3420b866901724bf48c2877d010e022400543bb90ae0ae617a8d570962128417782b90816219c23082c30ba61fda15cc2f128561a1417982f507ea05841c181590cfa)) (q (ReplayFast.packedGroup 6 0x35c0d388f6835707940c880d703c60b1416182b703fa079c06b81ab034e06d4139829d07260aaa24bc0d7124e24bc480892b123a154434c850308d6125a155c195032e01e406b82d5109a241c493892f109e24ac48e89230aa21a6443b846b0bb2462c45b41b584e6035c0c585fb072606a4478880b11d223f442588e711ea119c90786a30896501c315855107fe1d040da893105564b7c29a85430b1612620f3c0d703c606440fe82c3058a069c25184ab11d6149443481a911e223a447e9217109507960f281cd03220b0c0f380611229079e06b88e503ce0654a7081a70e620a4c06b88e503ce018449d893d10aa140c903473191da212ca6988f483cb07340c880d7034e0654a7088e503ce079416282c3056e07ec06b82d5032e065447b807905261cc448e892f125622ac43b846b01da525434891668e631cc402d882f104e1ec441f41cd894612ac88b41a9832e065414988d2832306540c881a901ae078c0fe83910946007425780130b0a0e2c180835929ce1fec1b7836921b2073484341a9832221a40c381fb08de06540cb88fb10ae035c0d481e30946062c009829f0bda1ab41c9838d29ce23943fd856700d2559c18084890c32195c1e783c1072e0b2c87c82a106de4c3ca6587192a1e1afc4068545101d06460ca819711f601e406b88b51246246c0fd89270d3e21bc418848103a6064248dc8b51233016c41148b5916a246447d43fd906e20fc41783fd22b924660ca819700f2016c41b882f122f0ffc8ae48b590ae09cc06b81fb10de0b743a387cb116a45744ba81d30111242e15e80e6916b06540cb88fb00f207ec4ae885704e621bc16e87470f96035c04484f90a0a242c45a89389217215c139886f05ba1d243b8890a922344ac165490b832a1feca73838901ae0dc41b487f3249a2522483d15d12ea25ec9b289058a06214247dc29510ad23ce06b807b2479215e42b819511e6538247bc05b103923ce2c288618256035a42bc86101ae069c47488cf04fe0654a7088e903f623d435082df0e8e1f2c06b855110ad23ae0ca94e090c3065c0ca94e10946234c43048e5832a3e62470d55f2695082e2cb820a83a300fc66c81d11961237629085eb0d4d236e0ae89168e37065c0ca871a918305d446048cd82fa0b82465c6972a55207e220881e91931a5c96d40898aa202220d8c17b036116662398598918f18cc84448bf8d3a22fa40bc039102d21ce2788872918b1a8ca864307867a0c1a04bc00b03c6035c04b48c382ea4752460c69524ed0b9e01c82e6917f0a345e0413782f204da45ec447239d22ee0ea8fa691730764a7a48b782de450245ac3ff126922ce37b8197032a03ac076887b00f22242458c273032e065413d828f11d2234c49548af8e921b6c91e48ad8bda547a455c901021a213a42ec197032a01e4427885d07fe4702454c55129dd228611392f291271d2416e48778c4a18a4315944e90eb1a5ca959215102121be0bc817b124521a60fd84a3095621a2435c46b252921a61c9852690cf0e2c1c681fc836b05cc91b40d781ae07d40da4863839e3caa430c4ab10bf1614292485b8a0615da426c197032a01e4426829312b121360cb819500f2234c4ac42038b8e187a0dac20301ae06d4426839e90af13e42bb43e387c620ba426c1f701ad212621f922e907b0b244bf4839821a4212418c92307fe2472416c505103705e4144862c903305f4a3c48078b960a52402c28b0a0618b2101c0d703ee080a3fdc1951b7d1f6e70f81cb1c11080e0fa82028f1f05840f946f3a59a0a7a1cbc4b309462282101c1b5032a080c16482c3072e4b340d986f3053e5382379c88d102a22043c785e08ae3484c22a867323f90e5e41d805b113d0dde3158441069245a2101c4af003a0d641cb883b129a249c434808502fa01ec051921b0dae198c34b8769130e0ddc101834912d90e5e257801d06b20e5c10185711056210c40888230a9e151490c45718ae22164438884f0ca315142f0c17d2a5115c603d81710ae2153c04287f114e624ba2b8c953245224621cbc5e1057e19441cb807b02e215c44a989470ffa2462328c82b108620cc58d88108bc3178441588331022208c41084430de6528c8af45e1872e01ec0b88571128e246448284430d4252f22b8c54f010a1fc4051891f24aa1b5a1cbc85910c2213c2a78085069205f46af915e84071aa422986330fda10bc1e2865e836b02642b29530826b0d246ca40d781ae07ec10188b3036a212440c807b072e233434b8135056e52f44584135919a04d44244397916606d44248173057e0b1445888ab222620b4aa84203836a212406b801f002610e42218449089a22fc46188cd0c661abc1cb82c50cbe206407388ab1036171c03d882d053e37da0dac0d70406230c0da82c1887235f2101c1b50592111c46641b5857a22c416482c3119a22ac416862b116620f43a187c5236a2324966820281af035c0da82c91091080e3f988c2836b035c16288ab01b222cc4558173118e1a8441682e10e821ce43a486f101ae0afc458810d23b2080c1548625036a11244614203916622ac0b988c70d4220b417087490de2035c0cb819523b2080421c88ad0406230c35481b50cfa52641384203832e065403c88bb116605cc46386a1105a0b843a286e705e506d645988ab02e6231c350882d05c2) (ReplayFast.packedGroup 6 0x20dc411846d0aa61a8c8ae920f245e1d243a084390ee2493491183470592210c21e883302361cac2188821076a0f8c96f45718ae2204441e881d0592254a40ec0d70d46487490787490ee250fc9174811859224ba2b8c5711017007c44c4571901a12be223922e803b21842b8801d003e0afc2578845111a21f40b8846d021a01ec06b808305aa22ca257c01f102900762b88391095e00741ac881d08a2204400f880b108a2254406882780f61ff240ec01309460c043f6481181ae204441588431066203ea0b881e8ae349842b8480d803e2202405c01f114915c6257801d05920d6415e883b129a24344c3892711961d2439f857106ee25b2404c5510c591fee02793968f63147c28c81e68e6301ec54146d78d2616cc141864d24624d92331c44723311486051866324a61b5a258c52109611066087841927c64f9a393c3f3252217bc10b471b85620b2a043c4410a9e021a289c18d25c11446228848902a24aa2276c4471a39122e289848b0a21094e27695368017002c129471780165692369c00b2b3d18de00586368d77002ca0f45a580165632090c00b0241165e00591f0822f002c08b458b8016547225ac00b2a9d12660059564892f002c9ad43fd80164682179c00b23a50bc600591928557002c8b842978016442a105c00b2219008e005802283cf002c25a41e58882153c2a286930c52021c3fc864a836b17b49ec41a9968215e20c8d3db1c3501fe2d2841f0779007e0da807f049e007c1238294803f01fc12781b5053a01fc12781b5003e0b0c14a401f836a06440cb801f032a004c0d481e503ce1b4c75741e78bf6007c0ca801303ce1b4c74941e7803e065400988a100621b4c6f941e5836a064400f819500261b4c75e41a9832206540d481011f8506a62fd8191032e06540d481cd9c3a001c7cf41a9832206540c581011e55062e01a88a080ff01fc0c58191032a38ac7988031032e3e7c0da85fb11423f3430a94e6831706540cb81b5032201fc0d4801f0026062c7028e1d039a37cc07382c90282389c0f28e2d0c92089c47141e5836a18543fd41cd832206540cb8e1d1c0a01fc0da81a9052a01e4068822507fa073446c418b80fe06d40c881a9052a1c6c0ca819700f2062c0f281e704160aac9cd83cb052e06541b78eb2855706540cb80790966007c2e382cb05421cac1de82ab1d5e3ab475b930f0172165c17887168557065c14bc225000d082e0cb81951e423a4c056829725ca06540cb8f211e3e12cc00f82a10e564c3c1de87171e521c9c1054297832a4e6c1e5849883cf06d40f28615079e0f441b8819506de3eba0f2c1b5052a1c6c0ca819700f206440f2829703ce036442782c927364b34497843910de20c44918877251e08a40034297832a065c14a8079123a09cc00f801301a2039c37982c91062248c49791eb0c923f0a0f2c1b5052a06540cb807904e6064406b817905ba1d048bd8d4903ca250c02d8061105e0e2449a41e581ae06440da827302f20b743a0917b1a920a5438d81e303ca079c06c8297259a219c42c429781b206d4139817905ba1d0439c891710ca0af4164939b08b224244bf843912d218ac8ad893083cf065c0ca93e91d25079606b8191036a09cc0bc82dd0e8245ec6a487450dce0a5438d80e9003e004c06880e727120bcc02d92cd0806252441b83891271062e03f81b5032206a414a8195032e01e4139801f0026234446c817905ba1d1437381cd0316034407382f3259a237a0e6c0d7032206d4468827302f20b743a0917b1a92235c0ca8615039a223c7e041cd88060ffc46a838511bd062e0c881b500fe06a40ca8197052a01e440485fb031600c48a386ff0e4a0da40e682a325e612cc00f81951f7e3ef41de841d06e23f1a0e6c197000d062e0c881970316065478f8f211d263ccc034802f015a015c35d9078835308740d481cc80ff01fc0c881b5053e337c10e8245092d01fe0da827300fe24ac0f28749032a065c47c807912c211ac06b82d5053e0b1416182b701da05e44c4886d121e04340a68083107e07ec2a2898283cb4d9416e898302fa07ec41f407f836a064403f8297043a07361228247092e07341fe407f836a06440cb819500f201fc155821d05860914123849707fa07940f3837100f6217443243fd832e06547028e1d1be60ff47164497832e06547988f9f1d763f341fec0ad0f4e164497641e581ae078c0fe81950b0a0e2c1c887fb03ca539a155c29f0369079e1fe882283cb0644251801d095e0654009835906020da41b78faa80ff07ec0ca819700f206d4139819101ae0a7c16282c3056e125c155869d05be1d143a087e322f635241c6894d00fe250a0e6c8cf058a0b0c47e884b039a07ec2a288f4839b01ec40e41b5836a07940f381cc89330dbc79241cd832a064479894e1039a0d0c1b7918883cf07540da41e5832206540ea8e04836b06440ca8fa91c3e53840e6834303570dbc7d0419183220adc0d581fb01ae069c0c881b503ca035c16a8197032a0b1416188fd122621c44219495125e01e4086808305ba2594435874883cb0a2445841b5835607ec0c880d7034e0b0c0da81a911d2212c40e88750e921b6c47941b5835607ec48c81ab03f606d402d883e836b06440d581fb058621d43a287e3032e06540da80790d2e079402d882e83cb10142ec87c0836b))) (q (q (ReplayFast.packedGroup 6 0x33d2232c86f066221bc43288b3110211946ec83df10161a040eb847308e2215445b8141105e233c45a804306160d0c65348b7916621bc42a888110ca11940818833043a1a040eb88b711220f34691934d19dd22de459886f10aa2204432846507be202c41788b7119d22d6081847108ea22d41188c6d191623449a648b5901611c423a88b51b5a234600b8356919f202c6c08231190122de1a184cf020611cc51f830101b200349a68c6c88cb202c17b83d90652215410e868103ae050444888b506520f7c01c92bf0e9e1dd42c783b100060c3c2098c57075a1d543c587b310aa132c0818833043a041445b934d1822119426fc5fb053d119618784df09ba1a0423288ce916f22dc61348cf881e16dc3148695233522de1b78cfe916b202c08188331a6e34146a5934d18ad22ce432886f223a1d3c45988b50072132c67448b390de2194405882f1166040465248b38206087411884c911664d6463648b380561d8c38488b2916b1d8c384880b020620cc10e868103ae03440a08891079a360469184c9005630dc1a5934d19de22ce0e5819e90cb21bc440880b0d02075c672884b19960f7c4328cb911661d7c35e83b1015e0f3463348b390de0cc44408ccb106632bc081821d10aa4d64654486590de0cc44408ccb07be20cc657880b19ca212c081821d0d02075c9d4874f223a1dd442a8d4b27e232a462b8c67269a05044484861864e218462b8865066e356a451c8a3184522c66cc8c61114721dc1a5486f906634b44518c970d02075c0a08cd10206087444883cd189a35ac1a58877269a362467b886f1157072c66b48a3901637541188cd0911b087414f4861866a2182405c88d1016228c4558101189922ae1b781011b9d228e0808d6a912b4cfc287480b8d02075c32e83cf020620cc10e8d43101631d2446c6810796075a440c68103ae0e941e083c31099040e0818d51020622046aa8cb3046231ec34081d7079a34f41b78c309103040c4408c7b10bb057c0b4816502ae04046a3483d8d02075c1e78d42906720f40ff8101106520f60ff8103107a31ec6a18857105d20f634081d7079e217441e8ce502820f0c10e8ccb19a2308c1e68cb9098e00cc4488877111a32fa448c00d251121f634083cd03ad20f634081d7079e07fc113887d107922361949583075521f634081d7079e0f346c0836f1bdd21761a5868103ae0f3c0ff883d10b9040e142888d11221a040eb889519ca040c5f783c3199609cc33c84730d0e21f430e83df0c022b2244ac88d11221a040eb8103045a2f7443e83cd1b020ca466b488d910222340838c96911b08ac0808cd0820709cc10e868103ae059434381a504de223444883c1020608ac10f8d43192e324463a859f042e0f2c00c8c8110ee132c01c8c87065231dc42a4103911a33440818c6691232244672822f18cd2246115822d194922361398687110219e430e82730d0e05940d2826f220d220634083cf03ad21f66ea822d19a121ee8f081c490f339846a3487788e611d4274832490eb11bc2398e6090e30a141408a9c90df0cc41968d6a90db0ad4165486b89d6149a434c83f179d0d769bc835c90cf1854291486588e611d4acb4861867635aa42ec34b1845216621e8a0e90af185466f485587be452a427c03125e121362388473105e4d5c4188c908b77132411385ba9097163c2c88ccb26ea32ba421c01b077921062808505142920fe1ff8409178512ce0bc84b2907b31841138c2c9077171c32f483781da4b52419d1451a5920c66de8231199520be4178ca518ce089c63a482f9a8234dc1128ce4905701040218be68d0311d4238868106aa20aa372cd89067a35aa345c58f0b2235949ba8d228d031a2c34086e50a7920ae4158c5b06ce36a2415c37106ca3102372c49d094a11c423a937b06ae20ac00780170602464419386e5105e0dc461e8c61188e13041a18c570a7e3132417c82b0872316c1a1834b01a20f5a372c82b0872055c0af83d1028620bc6e78ca31b76316c6c983df025a1b92417c371189a040460e482b905635ec1b88c3690570dac1b68c5a83a34e440e848279e9a08c476b48238d2e113403d8136902b111c3f9480da7aa4a42393c3ff1b9103ce39380f307e9202e26686151b41193e2238441168d007600f801c872f1a5ca5e401d902a007443c82b710fa0b0c42282c5114a220490a87490de2202a00ec01d0502203200ec01f10c200741cb880d05922294257864e8e57382472982271c610e5e00f8397101a2054422817d05ba1d243a08739104621f439582bf112a209c45248238de205f406b8083003e211410e82d5032e0654150810d0596208c43d8079112211ac0a680e904e252948e54823821a035c0418201055201ec330921a904308c4763481d8bd618721f1c7e50dfe1c0488886b9266a093c1f144b381da34521cbc01f043a035c25984a3102a22041cb85d311460b2434e884500f648721cbc01d10c2205444083970d46193e1c58898872f0874440952b0e861f141cb85c711490e5e44085ad0c862074165887d072e18ac44c84470c9d207639582bd112a210442248118a8a53aa20cc4450831202e0b8844d1aed15c61da83f482571544276401d81ae04ac00e43e3a612143a095c5690255007600e83e3101a48bc00f84491089007600e880a87c7007406b85711056) (ReplayFast.packedGroup 6 0x119406383d8964f12941924a9184823682541c26301f528b614782891471262e147828917090e8617483a093132a748ae8ab284eb29dc54e8275151125fe35586190d1225fa4c3c4d10601261655983ff155d260e56b915d155525fe35586192b1225fa15dc3db05761be24c0c3492a3125fe33e882a92fb06bc730497b83b63e124bcd0e91f0e22e485a497583824d740df407f80fe0f624b9c5eb01f525c65f4924d161d25bea598ba492db0cdc198907e91870434461496b931a017450449699352259e02e8ab692cb17d413849638a7a079a4b0c3ff15410ee61dc84628c7318f431c87b092bf2c0c58648f789d616a447b495d801e11ba4adc6990c11247e34d86911811131e26384cb29823e4a15ac2b50c72247a4acc8310b420f624abc6850cee18724aac4e92ab9254e06f8022929b19f44a64951896a18624a7c40317e5253629e85f4929718fc9da411d823a05ac06282b49293155438b944891eb005c47a49479d0617fc7434945806e0c8a4a1c5a9037d25060c18142901714fc40549198cae246249fcf5d1e7e08a474c492f925e0ce4a5a493d953a4f14559493b8d4a1b9249bc279152124d650b8aab15ba513456b49338a7e07120bac17502e22692497ce550666397a495c261082524a60c4829d04be05aa079d14f01e5033e06780229247248c5d34927982617cc0f348a3996a228ca138f88924b08946fd492387fe2e62490c31509ed247e31e81e6923b39cc516491b9ca239241b28e4c9233196c20949179c9617f472749159dee3c1a489cdf91c020d846fd432184a60c822fac5f50be2079a487c1e301ae158c2af87172815243629d84129213287c59b8b3327fa2caa483c60d0c26104a480cf8506723d8a47ac01b01f51a2e345813d027223d2417c82f170123f627b82aa91f721cc1a248f989e6371247bc1c5022e0a5c0b548f581f605aa0e3c53f038d23ce4798e190972385a479c4bf098a3a3208cc1830232050a478c15b02c2033a476c6a511d70aac32f48e9878a0fd2473c121086510be31b842e91cb08ac1178f8891c71854294829f053a139ca7948df899200d49aa48d991b23b841df8ee491b30f341e3905e91af13142648f1c91ab082c1fa48d18b1e4bea467d577081d22de3c5840e916b168c10b48b388062fda458c57d288922ae31b8434914732d4118822520652206225843d148121f630e85e7042d21e694c92a290ef10249e2463b869e18ecac8838288a71aa4229848890eb025c0f9486f86f6477a2d4c04d009205aa066c0cd0b524cc2432c22926a52186118926290bb0d641ab853b086521360b5811708dd212e2f586208ff744ec08381011d3100de01b87fa84a700dc129483d806e568a07ec03701f920ce01b938e8b4300dc2d04831806e554a415c0372a71202e01b90fa8dcb00dcab3468d806e4e922c1c0370b05188e01b86228b4700dc2d1468b806e48ea343c0372481031e01b80c68d0300dc92e41f1806e07c229fc037237911d601b918c85e300dc1784473806e44b2238c03722b111be01b912688cb00dc8924413806e1a320b5c03702d50f9e0b9959323b10d2e01b85a1276d04a625a861c81b702ac09480da82d3069ca8c4165865e12ec29f415f864e148a081c4a7093e149a01bc037020e040a0abc33902c900de01b810382be055c668846f08ea05a41a581031936315a081c4cb020611bc23a841303b2490c38086b91a4a0e7a1a5c10308de11d46b586e50686315c1cf81d9248612fc2b481d78e021ae4663416982be3344081809d02d235ac37283431172315a0b4c15702d233420afc15719a211bc23a83e7020611bc23a84131056076492184bf03421c0404e86b9266e14320abc47308ea0c9c0ab935f18ad055e1938470806f202c0ab815f08ca00dc34381030d02075c080868b04920d2a345c1030d02075c6338ca507961a2a343c10308de11cc0d4434b879a1a1c67242e7821e344a0afc157101600dc081846f08e606a40ab880b048a0d2c237803708e616b41ec82e702be1e0a1a5c68103ae0f0c1df810126f60d2a345d263190119e624f8524806f17ec23281030cf2185401b802b068620c40b4868b25e120c60818687a4c6360201bc46502063394425803718ce536443e8cb8806f212c2328103006e0d0c65c46798cf21a1c30c81011079202e23286790d0e11c443a86190b96202a417c3ff16f9202e081846f08e62cb41ff8b3088e311bc23a8ce688cb11bc23a832706760f9e6738c5682af21740ab41698206498a0b2c1d907cd057e0ec834318ad055e63d868103ae32cc08183cf079a055c69e832724c5055e0b481650cf211bc239815702be1a1c30e887886973204645836119450bae4df81f72399040e437810305ce040c232888110160d2c23882eb07b111c64058c87046236621a5c10308ca21bc440880b0cf211bc23986870c32350c730823107b20cf46cc42e78202319a081c465043a1a040eb80d10282224408188a3197d040e4378465043a1a040eb83cd10c20504448810310660b9c43b8d271ab64d344558cf085cf21bc232821d0d02075c1e6886102822244068880b020619e43438c570c320d2c5f38299049e4cd48888c3705ce22c2232c86f1102202c0818833043a1a040eb886508ca34a44268831028222441e683311aca311c1a5934d1156)) (q (ReplayFast.packedGroup 6 0x32ba683c2891a0d3bbe7a082231ed53bb67fb8f4f044e413a659c33719653b664a584628ea7130c3a982f89daf498c3fd4e49a5223922769c5cb04ed33066408a4284ef09ec13b8cc0985f30bc0224ed18936454a73cc0191cf10fb61da83ed1add360e1b78fa896c718046c1493796c60a2449b434b9a4a4c7c1a54ecf95722c6c5584ecd8a7e316a278c05109e13b2e2a784ec9d9313a44a24ec59c9e07647044c5198a21bfa75fc1d31f513ade2a791849d5f218ca684ead899e47322fac5f504dd13c69f6831d273a13c41374ea19d42533a749c5651d253a860ed81cf1f8130f661e897b83aa25ea74ed33921d13a561998f6c9d2702640f94e9193520a344cd4e8787b20f6c1f694a6930b26142048403158939e600b81250b5139be2fa826a9ccb03d488f4e63897a130c8384e5d899a149272dd2911c3939660928036916f1d542fe88b69caf302c2028bf69c934f7c1fc4e41a0e207647ad495381ca254a48bc9171ca51f6e1b787da9c73477c1a24e358af2102c53f4b11a0ea3d6c11882271dd24ec480042858402400213dc285051209ec588486383aa218a68ac5511a2938ce2d489be9c4f26fc00c84e09c3b44249ef953a89e744c488483f307ea13cc9ef4e058bda1a9a700c6ab0dc903de0d781bf27aa070407b955c9bf715449164df9899e37be27485269bcf329410c4c71842e453c638496fa7f625ba6bdd47905c251b460342f585ea35ec11282311fa937868168f0d044a3e0a6dac613106236d26afd2d31abd37665c28503170536b69cd8270864736b41914dd5977a2f0c21e8bba9ba33e1c78882252061373e04b881291fb4c5c47e4dcb9d22390470c48f591ea0d626e4c12118c137162a289229b7b0b142314dbb8c3216843d84db58c82241a6d7c25b055a05aa01ac035034536b68d382529b5304fc09d816a88430f6c21083d89b4b05ec0954d998c6e10ca4a6c6851299365624d91e49b27086498f8832994b03146524d8da0c6452482344f78aae13da6c4d073044e3ffa381c6ad0e05360614f82950d5a35f62f686189447288c5158a212a2a289a6bbc11b1aed35ee79a8f3c9aa30ab409d82ca9a5334a46a84d7788b2250201cc03928fd24567738f59044a3ffa13bc28504ed244e489891506d20dbc7774d71969e0ffc5a14895897e2252114ce9f1efa08a47a24d6f921a0d526b5ca75278a29fa6b2cb31278a2c72571cae3151d2d060878902819303240628b410429108621083bc9ac324341ad4d5fa73e0b2a6add31f1061243629c890c99f71e4425f933e997f32fc4388289163907c641e93c303e10b3617782cd19f62aa26abc93b052924ce372893297130ffc5c44d4f818252a2617cc2f06de353a6aad0431c8900e601c904b0652414a01cc32f066a410201ac039006934a62838d29175135466948aa69a8f19a491b4d4382a60e0a697c6ad073d24de49b8b6283c307846978aa683c30a3c0f04d41894a12742934d3d85122eb201ac031006a37e269cc67d0ce6186269bc535074119e625386789a6b01fc23a48419082298c2838a129a5f0a3456c4d2d931653e2694c5050a022aa2460cbab11822db2693d1a70a7d34961ed83d908a20ef2691cf8524c6424241bc3ff106d09460bc825081b700bc06d4c678b4e319a48fc699123d18ee2ae863a90e7167c936404f809e21ca29fc1a50a7d01b60c7806c84a315441284d1d8d3247e268ac44926e5124e34884929a2717dc9ec4d07851e2752682c09b02d520062c8880092c707ec00e896299ff093467ecc6907b133de1ec83db08b20ef267acaa314d22a4ca0c8a9e99e304349524cef99de2c8c1428aa499df0a041448a7e860b2a841828a9e8e53499439482a280432e9c5d286910041332e1368147052d33166658cc499d3252c1654021925a2e4c5758ba516d62e2c51a8ba70bb203b416a802099cf03645174ce5851a281a66cc35506ae1294668c0170385332e144828f17493316552828d15a932fe4388a769973118c21083d8996b3974876488b857e2a3c44547538ea6151a659c331208132be2d083f6995351dca3a4ca79eaa335c8234ca5819205aa609cc1329ed328e52d8b989937280c1408a06992f0da482c4c9182e61a5c91940218c560082645ce1306d23dd2302c6910b661812643c403172532062018a4e98f7118c1e18c778c6e16aa594c42708c52c8658f8b29103e2c8263ad0e31f06059c858496385e6258a03fc07f07b531be22384491475005634a801508fd249e49384128b17162c23a4c6d82f25032633c2af0429318603a835698b716a40e14c578df20f6a626c2af047220ca44ed3d529c100860868020911f223c44e4c478d3a0b7a620c03f039e00fc0e58cb0987b3d540ec9064986351646184c37834a070429fc03f0a7d30c68df82f2983b4e7460e4c2da7aa13a4a128322984f4e6c0708c10984701e49ea83fa983b4f54963831c901b203403c4c1783b2072c7dd49498aae2522440c6970c9a48c492f47938f262204524843f1791304e55c8ab308962822608c15900ee0a5a5f7c43b0892283a5a3c447168d2d8e555827b16c52f9e83581d91ead2f768bd81a68f37305c3cd496192c22a925e0cacb07fe2b5a0d3c1a71a912e66566844314212d1e2268a10924317cc49047f78fee118a5a0c2d702d52cf62e395409657) (q (ReplayFast.packedGroup 6 0x10e43f6489f803a07ec44f43e383a60f8a47bc19511ed309e0b08c2691c7133447148e191c24bfa445c2c51115313633f8c4c923b09cc48e4d0b86820fe2105c15902c2082a06ec00f1a15008e07080dd00453d861f7826c8be3129c2f880f4980f301c9e28ba8959319d4564489d913a0d127a6c341070538d61668e351ad53d2633a94989e8f39a474492491c293d1683790630bfa41aa7a1c6990add3cce1468b24982f305c7934b03889a2c0a18ac31507e53cae7998f2b14753d060f68270998334ac0fe48ff91fe0b2a640cc8119820ffc51f44efa21234ac2774f3da79e050a20cc3a508313c560808f149e6b21042268c869e67110c2268ba09e5711045194b1b867a4a4253ecb1b14f93ca615682ca99a7334c0968c628fab1c5488887d51fbe4d3c7ca4f2584ba0abc2094f2185ae084a38dc2cb05ae1c6a78fd009065a405260ece7903851c6e0b5871b08252c1603c8c1c81870f4c06183bc9607110c601495f92be2c0c58240c381860f6a783c66923ed280603d8a009def29742268c088c0f1a6c3034ed7942a01ec4d449518d5a2542769c1671cd13a8656b8aab27822b72682c5a904be3412748c05b14e1341e3db89650531012e16c831d183a20ac9ce831f094e012c6834e8784b6097468388db02d5398e248884e9cb3072c7e54e39870a38e2640c409190113be9ea81bf09de01241c14dc9906e2df26ded105229e0f526c6cb47130527fe22589fe923f247c34a869f1819360e01584c903464be42dd4b9997de2e62536c5510a9e29b22e1d3230b8535562a8920a9a4f05dc9c2420b80ee082a691c1cb1f71341e0b582b31bcd33fe14b8270994f21449b24a899a4e070a128ca89156a2a741288a6a99473a4c0fe4c87a56e2b6a58fcb1f28f1249e33a892698f7140c2b94c2f8a064592608c64f16a510c608d8430847708ec9ac49278cfa1a1449340cb81965332602cf9103a63cca539c54f14e52c7e9028572959319f43428689124d0326064821692fb076c70b496386c60dbc86a495d93f201ec52f492f851a301247dc579051a2c7a466c1d503b63e2a457ca0700f6266a191c323002e006472c48598c02180c747482f8b3e234a3a9c78f086d1d4618e831f0bdf129499645d19a0e3a42230ccb308c2411a2e2c5cf0eb5170e1bf816a8b331a5cacd452f86f61fb2230c32d20a10fbe0b08c10876f0edc1f7836d06de41b21f7ce5106d639321afc44b10b10d4e41783178812321a04dc317013616140fb93d506a60d7c1f78e771a590fbe1af8585013607dc1a993d501ee0c5c69694a108062e5c1448ac886bf026c0fb93d50b0a0d7c8329067208e414401694c7187a4c847aa43a9a09607647a7435f8b0a026c0fb93d500720d4c07b83171cc232bc1c58e4127ea3b1466c837108a22f9a1a9c6ab189246bc3728c36862f026c2c28345057707dc9ea40df81be450c832419d8b8617340f340e587b20fbc743409b81ca026c3558585189246bc37281579da6187a072c09b0b0a07dc36094e10b0a037c30f81fb01ca0e4454e899d259a172c2e38a0914ee208c55c40e58d56161431085eb0c3e07ec4c28961068a0e1c2e383031782205434b89a514e22af446694472445026e072858501360e443ee8d2d02ae39dc1c584f082af07dc07287dd035e07ec2c2809b07221abc8ab94e11d2234b41c584f1125e01ec2018a0c81cb026c35791570b0a0e440fb94e10d8207ec06f8ab7153a26745358a0900f61a7445788cc813716140fb809b01ca055c3ee8d2d272639dc278837b0951055e750897d0fb903962c28327013607dc2b48c1529c20b343ee821d049e06bc3c18d2301ca143426d8f2b02ae3eb2072c7b50f7a4444384819d266a3caa04dc585013653849c99065208e3d5419c8cd681bf0cdc19d904a8137161419381f7013606bc653409b8b0a037c26980df0b0a0e1c2c38345064e538404d82bb06be0f4c61783ec8137037c04d8585070e161c1a294e10d824fd4617878307da03941ec83a9118e11841ab86df12b903962c283870b0e15fc1a281f703f6007418b892107521e54209892707da23ec3fb842506a6341206fc585064e037c35a94e101ca0edc66b8f5b06d63d5a1afc35f19ae3552072d4e1064e15a41e7947b0ea2463a06fc09b0b0a161c2bf8345064e037c072831529c20aee3c18d8c81cb1614a7082bb01ca20c215dc1fb003a15a42e981e70c8614bc1db8cd72a160aea1dbd04d20920dc472242bb99ae1d4c7ad425384a6258a06fc3cf013616142c3857f29c2037c4ac80e58b321e0c00440df8cba174a04dc585068a0c9c1c38d830136037c1e98587185e0fb43f640df813616141938d8329c2092c2e7821d07aa0ed41618ed71946412204dc5850136134c04d85850afe0c9c6c18921068a0c5c2c381fb003a0aec06f80e501c6008c2e285ef076e0b1463d81630b4517160f393f506a636f215dccff27ea0af415d409b8b0a15fc1938d83124217442e283cf0782026a6c1c585194f53843c18ca68137161419394e10136329c3c186892b311d46731802d05f21d4435c850d09b6360c70f409b83f600740f38585070e161c1a2832729c2329c3c183170752026c48693f4813707dc0fd801d11f64fd401e8dc902d601cc04d43a983f60ea2778c8d304ed32be55b8405155d16964aa81e70b4a) (ReplayFast.packedGroup 6 0x9cc12f826102d62ca480388db204e15245fc835d8c5a371214bc1fb013a1e0c7e08fce84a707ec12989350f062d1c7e090e484a707ec04e81c7202a31d47968f9f12be2fe40d283690a8a54643938be8838f3e6c49681fb14ca3f24a3680211af61d143a487470fc61dc43e581c70a063bda0e3c1fb052e3aec1a38d1d1f85011e05380a5008e20340c5c1fb07321ac41398e61180e3f14623902708c6223c212837d084616a40e34047871a2c140fd880d008e10e47dc845103160d74180849b093a094c60e83551b7e539c1b481d91e4d0d76006800f15120d5c6df8c1729cd094e24d849d183a0d546df94e7111e0da40808f04831707ec04e8ecf208a33d40c5854515ba1004565418b83f62b64032c401158d011e582824f013a0194180800d001e011c0c590151e5a3e7c12f81c302d612945f38fbb06d207647bb418b83f62cdc14b8359094a070c1294047813a38f4007800d03f6027479a829706b212940e1804706e240e481d80ad1e31011e479804680cb2c14127809d0936127425182ff00ca031c0c5851306ba388c63a90151f3e3eec1b480071e062fd48694e69866242fa0c5c09d031638f663a9059195d062e24d81fb013a3cd40c58c5b06ba409c657904506ca39fa0c5c4b7008e0dc47989123208a5322023ce831c7e3a3c6ff8e17008e10340c54065960a093c04e80650a262f9c71190151e163cb47cf8c1d000e10443944e2383f60a5c59bd01d089a2cdc80f8fc6966f141c2828c0c8a27316c4ac4065960a07ec04e806517ce144c80a8fbb166e0da47bb816721452cde7698e148a273cd414bcfb706e20d9473a4065960a093c0fd809d02d6316c14b83ef00ca0d542088513202a3c2c39480071c792cae74483331cd1144e79a901b0a260dc481c80af1e31144e17690f91bfe385c711851286971144595834a960b4f545824b2d96622cdca3291eb165941ce1da8a56995719d4655506fa5aa2e026e5c36d1b95071e2098261038d41ae22684411481417e4a68270a0b30cc419d90b89cff0cc419d90a49c53133c18041a19cfe42341b190c4808f39ac70b8e29008e0682829cb83148a2f1c3fe8bd29f9331bc9e08a649f6f43541b38e8c9e633f2479888b91f6d409e87490271d0539c61b28e70a093040478c4e7b9cf60da4860504592f20cec19890bca0870cc47b85041948e101451f5039a0763e3ca3590f2a06f17ac97150358a8a35c2649c1fb192540ce2548101122523f632f91cb11f940be8dd850ea0532cdc2a28b329e1742ac86f8f7f1e1640a411288b8a05b07ec04e8fcf111e3f0260bc369182d40ae81e81d903a64f2c602502786d24322812ca571e5925b64b68f5ea04713147ef5021a3a2256a80fc50317a9402e10e82ca80eb0df403a900b11b540764208a09148e140c522501ba1be39f41b890e0a03312ac2518526904f209c81f8f93044a3c72263c4c7230d405e0ec8ea8a02b3e3485d88b921dd04ce9348132a0234acca22500f970645745e5500d979e45745c34be780ea0d62466c8cd17cd402e216835a96a7290c8ae8a2e925707bc4954a25944a2d4a804c33700113ee624186b09a2b3ee49178a0714d234545534b6389524fd41dd8b631a35401e2128c6092c7258c1b49086a00b0cec7b34d83844e360a801c46301852c9e00b8b268197032c1e94fff96aa07cc749945a980f301c6234d359a6a397c746836b1d1134d669a909b06da43ba69ac37106de425a1a5c34b07b110ae30a8d3486bb01d4215835c92234b4c4884ffb8c06439a7fcc4c9227d16de25d85b680a709640294fdf9fbe3e3c2608f909fbf12fc25d84b91f252d4e515844916a53f5659287f3169d2ce6570951916713f3e8748f8702ce42d27e5c4750a553eee7dd8e889f8f29142268bd29f8b07ec6238f89180e43a41b890e29f7743bc1b490ce9f7328445388aa51f762b4a603cc07278a3762623c93d1f722b545528ad3188e214628088509f7353b49e28aa1155234a49be4dd99a523762603cfc51f72301a7e2c5070a062f2a7e1d24d16153f067908983278a15145534fbf956a151455c4e9586763a522dbc5fd0b6d3ef62a28aaa94fb29e45428a7d15013b3e5568ab51d9e282279acf35157211345044fbb8aa2481a7dcc50517993c5e7c68f17044a40da7bdc47708923dea7d6c17902ee2742790cad30a8a2b5a222c44508962b324ffc9ff13f112c653a922f14fd039607284b1053d256679682539b7e0dc4a7340e5848a0b0c2c283450b0e15fc98c895909a60e441ec83db058a039495886f900fe094a75dd54d17b1144e05785129be73aec1b78df29243155c49040f3a52203ca5a6c4471699210e421835a916b3c8445a4fab8aca0e7a7d3c13901cd3e7e74481d91c293e764a5825d22a92d165a283ff16a53b6676c82ca9823413c1138ff68c9f193c6084f9b88ce11ac2368bd898ef16cc440420b841654ea5d0c51709ea0d12067c117019d2dce2208b9a969b10ec5d0464f8c9e10ec5a64b038c562dca52dcb4718ee285a52bcb0314b629842208a569f133a0c0ec8e1294cb4a7c532844918152896223844d144931de2248ad68773118c1dc8c769d6b072c75a48f183e623c443a4f7b946a10ec5194f6d87de10da581c449160531363398c4c862b17cc18a491f88ee247a425c6ad1095024e04981f29ed7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc3a0dcceab1e3a331c77c84c30dd215a440b87010b0a1ae478d948319ca06e2663ccc71c05339615d8efe998f161478d8eab1e3a15a40eb8be386d22f8c77f46e98dd207647554be3860e3c22374c5851e350c3e139827d83b2010c015819f227e49240eb81770dfe1a6437495728373380c75e81b91e3a09f41b78ef884fb0c1c1b48f088373074c26d80410056379437f91110372447477f83332492075c187816704fa349a581c21f1c85249e854833321b5242e1b48f0090fb0c64ad4479182b6054c0a1472196aa3a4ca968ffe8327064c699471f8936070a386d1cd036e39ba385cce514291b3e355861c8d9b074c38593348d8f2d3c0fd89ba8ce3089475a4583960624c2289cbe308762fa2286c43b08822b5a26fd10510f9081e1038f591e9e1c347914207840e335c3fa8fa0817f02fc7d343e383963e52064c5a301910cfe060823f12164a4a153d27915090a8e144828f16dd0a6e9bb861e84bb19f433a853f0a25092633a825d116908261e9915307ad053649383f2816f0fbc4a6826e81673ce40fd80b31f2e09247f080b7064e3bdc0a68fec816f02cc7cb80b72b163f9205bc0b7041202cc7cb81d9053502de151821d008600ac104809d00c61b3c3de80b71fda12fc26f9332816f082405980b71f2d0a8e10480b31f2e027445c829b816e3fb2124ce2f06de3fba059c0b3041309247ec40b38412072c02081fb1fe202cc7f6829b064e3fa419b83311fc237e47f240b3829a072c0158041013a02ca104c1cb0056010404e82091fda0534059c06301661b1c36791110f7a4cd43c8824f261108260fd86150a560c9c104429b813a3fe2104c02b008202740e580630d8e44440fd916b09aa06e4127829b043a519a05bc1fb09d645ac7f881f5223e093c12c8fd11e72082437f872510ca02dc7604249820e3fa2104c4c90056068c3d382271d8208ec7e840b79e7238bc018824504123e5c11d829f1fa217ec05b8fed10ae22847f840b7848a08247cb829f0bf60a5412f82611c5e3fbc79c92491fca4f540f6836f1fc20f1c05b83f7067a3c0a104cf391c5e00c47f784c5048a072c0cf86ff0e0e44443ab82091fda136c0a683e28413343c79c82091fa2030462681cb048a215c14a829f1fe2093c2f686170dca3fa41ca858327523f947f0833f09c90826122802b039608247f68857053e3fc42fd84c9044e4c32104c245029a136c25f83e2829b0cec7f440b5805208c40ec91dc8167087492187010d721bfc392911103b200ac25f82731a22343436680b31f2e136c953924b250e143407581770bb61a642a8808323461c7c39187210e6605343388255016a1654153820881671b347f7821d24861c0435c87070eae1bfc392911d03b212fc7e4824f04b20a4c7e882a31fce02cc7f28fe904920cf47f0930b06d63b041e18fea84932adc08085fd049102ce9998cc7267602cc9834fc9843a490c38086b90dfe44740ec84bf22123f949999307080a3fa2366c21d24861c1c36681d9097e22e4a648fe51f2e442412782591fa23fa401580630006040498a82499d8209247f84fc789d20cfc2934fc586ea0e727e1c785029a4cf41f441d7897e07643f2833303ad390e7218007207d3f061a18ef69f7313a488b4fb79f6e0cdc19c90ea9f6f427419d9094966b18ac59a4f9f864e0e8a7c4d3ed27aa066a79ac37b06893cc690691a29e17028c1c78fac91ef07b447b4f039ffe34aa77bc4cf10d53bc62808ca69af731840a14aff8a9e35ea329c54f0aa22bfa301c6530c0618047c84ed3853e3b3e6be82949d77048c4a590fd02d53a1e122814281933a1c0644759893e126c3ac4e85a29e4b4c94d49738dca25ca72ad3e106620cdc83b83691ca939fe24486af073939ee2a28c7a9cd315142b94e3d82f210142ec828d2305388e3498545257537162a78810994f0a346534d7b810a05dc146945d1a3b53ac3a486db0ee24f1c0514cf58d3e47fc68e4ccd8686149a623c341269530762a891650116496260bc14704d6167c0f34c0785b21f725facef105991cee39d9214968f52bc0444b378112481490748c1918228da594c5cf118d1116222908e926b147c0054445926a5074849435f86be284456b8ac5076a11121afc35f089610fc56583b515a10d7e5068a17076a0d7a49ac36d06d63a1247cc4e9068233322c0c6170b0214aa479c45523f9144622883b50a22122433e940891b70c641fc47278806294a299d06b1491144e13081c0826305c403d8130884716a447c4399954e14cc569435da212250c0ac953a86970cec73442979d2a410a129d4ad148d071e17e803c80430b0c010404795322af453894191599008611c829d03ea2034023838907260084269803d03ea0a7416282b7047209cc1a293d504a6007c0e38f2d0df20fbc82f425383f624d43c18fc1168e12a437c90e48317076468d404783ea0a7411c880d004207d416281fb014a029c0c5838d07b63ee41a5402183ea0a7416282b70472087413981fb013a0294053804707260e2419e8b1b125a3e6c129843908c60efc208835d052e25e44af8bf91aaa15448fb8020852f09cc14b843903f60e645fc85450a06248c3f98c0a8733093c1398f89205a001c12f872902d6401c73d435d86ba4124874435d925a09cc0fd8399205a257c5fc855106b90e660fd86b1125a) (ReplayFast.packedGroup 6 0x1b3e08185e70d9d34ce01b934a89af135c12b4d31882618cc61c4b518d262d42694c84d22fa3432693c503103534768368e5119f70d9c82d4ceb881a4102670cf1906763c4249fce130676385a3e1c93f0f86018c410c2251c851f0e11388208f7f1efc3e187150e124eac7ee87e51e6d1f0612c8c66801300243e0402180120082310c0090c410536004814c91ef002447b4cdb80123aea064c0090191334e0048dae86bb00241ae492b801224aa665c0091e49316e0048c5a885700242154cbb80123f2a2e1c0090b85169600485a4864700241914cb180123b321f6c00907d932b60048db4994b00246f34c8d80123b22641c0091cf1318e0048d6098bb00246524c43801236a2620c0091b252436004890c987300246b74c298012356a499c009126530660048dba8b1700242c54919801224624a2c009128924a6004892886430024190480b8012202a483c009120d16a600485a8806f002401b48e180122382419c0091065168600485a090630024418482b801220aa603c00927151a36004868c8b4700242d140c78012031a23ac00908e90bc600482f088e70024239446f801211ba232c00908c9104e004841282d700240b54b13a5520ed4a80495580124c7c2d0421f843e08ac76a4941845a018a40cc17d0a9e021468e881891c748bc64946cda9ee2ae42238ab28d1337646948a9c8cf70a346b34603a2ae0e7a16dc48507b50b66a7292f4841f00441078cca854b2cf42e386330c5e030a129c4cf1f8d07460f789be826b110c09a41558c062c4c7aa404589b61b32020c34309c900fe2ad8faa80130104152803f02aa011416c83cb180e00246a98cb104a635320aac2d900820a940e882db0cf60554004848927250b66152804126050a96020931884a700ac0e5833b19f5058e152938882bb094c204932a8083010416d868902c6057401f81a511c60b641eb4689988201040ae82db02c619ec0aa868919d5057633d815500820114244800902ba4c4c6148941183207ec26782db007e058c2938955190226140e58cd298530f1c0224c19808a133c16d8d2722a63062020c045099e0b6c01f81630d12336c1e583bf060200241fb800d25fe010460c8c5d188630e46148c8280830b6c02284cf060200343448163077e0fdc97f80090796336c01f8c8d0082318c6708cbb195a320e2c784e30662307a020d313008a336c16d83bf099e0024180800d0d12058c1fb92ff191a00fc020809d0396349c641833110aa3674ab64d2782020022646c101191933ae004848907ee2612614c0ad015e30a46758c4299b70f340224c1f87be349a16dc689008a0cf40b183f900120d0c01f82db19b64c0c6038d4d03a61e0c1c98c1e99b701141a19318983f0e440fe4339808200b425e84db067240ba16cc2d9048a0a52022c045183e402466b81cb007d307e0228c1f06de336a680cd011c65349e99393049a2313ac73246218d1a1882686c6a12885321e877833b21c900860fd852b0041314e36280e5073d309661280209287321c55c485baaae264a3e0c25f12851cd69fa80ff12251a6e9e687a10fc6102c34d87350bb61f02426c55103d51f6634c885a87cf04341f3837128ad1a2e8e592e28763014c1b883b10d160f2c85c468b860e0b5a1d8c05305ae0dc4426868b07620c1c1e690b88d170dc416b8c530fb234143454c53860e42e41df90ac909b0c1c85f47d9860e42ca345c3071ee10ec61838efc80a7014c70b42ed898a4bda029cc5305ae0c1c1768dff00760f4474783b1043a089c1168e3f1c9e065c06080f30d060f341e387d9095a1a2c8b08e8511ce05640ad80528d1703040cb86df06b6005c073813d0d16096c42647d981821a0c9d893cf271a10cc36f80e7027a36ba1d8c3071cd63a0c68683d11d1e13141e683c71d1239f4324858f29aa1f4c3ec87750e120ec400081a29a1b0f7c1e38e7c9a0f010c198830c85db040474142d785da0d841b48e5f1a1a341c26282d7079a37fa16bce8305ae0f2c74742d78f4e0b5c1df8e7c9a1f09049bb4d05898a3412686c2ed06ca0da47444d0785da0da470b4963877e3e02176ce7506e2433c4b183cd1e0a39d41b890cf12c63de426282ed0796432486b8d0585ae1e9a490c57f07451beeabd912e85db0efc86142d78e0a1ecc38382310b1e4d4437d419385da064a08ec2d70239108e344842291af1aa446b42498d0a0922453c049114d236e2f988da812b0254aa245178a2e2482626c17b1f591a0e3418c4c8127157c0494ce59b42341a663c2d91a092c4610e8b109827389c88f4be3828e3d82470c03711c12f0e3ce917b0f520b5437a81eb01d2496a47cc18708a254ca46bc633291d205e0a490848e032eac2258a368dd332fc60946c989e24a4206dc0ab1a62036a35cc17f244e3c2a187c231213906e68d78c490a79018e78e80631df20dbc7014063861e0d0c18784cf0602003470186b900c63c4c1988eff11f23c241b48f1c80c70c3c75586c90372018c0208ef71d791b2618784cf0372072c4358ebc80c7380c3748eab21f2018c364870128463c72374c1b9013a0e8a35cc6b91d560c3c70188d7099e06e4435852b1d7a4b340e587f500f6282235cc30f099e06e435c8def1dfd1ae61988f1289872efc2a28bc2861f3c7478d8e03061e3bac0838f12861f3aac5f184b90666)) (q (ReplayFast.packedGroup 6 0x2eea05cc46d08d202e46198c85060e0d9c644412d825a04046e0429b80660f2c268846d08d211ac2338a3d148628fc52084b706320c1c217424380660f3c1214249899a3ee2121c00500660f446bc83711ad900160198249183600141e88c34800b092460d803308d20bfc6228311000a090c6108c2b1aea4c02002c29b18760bb418882ff188a0bdc1248c1b006611b4234846b18424c043a787650eea49941d683af18561254002937f1b7a0d349699131187e0dec5eb429b853644743a7875f0d7a312c1948249183600cc234846b079231141d683af091a000417c4311866e312a17fc24918360f2401942ed8492306c0c9c3cf006501ae2a08483082500ce01982ed00663164035819305fe31142c783cd2afa312c62787750c921f4c2db8cf918a90c26236846b2ae10bfe1e3806b806630d4035803318b20dac627406b806630d403582ed983609260808c4a80d700ccac28033032655f435e87552752312a019c03306de01ac1248033077e0f1c176837119310bb60c98033063a092403583bf029a0e9417688cf0f4e1bfc88e8dc1060e362c236846b00860cc418542ed86e200ca0a6c3711b4501ae124831d0066064c0358d9b2afa1df438483711b460f3464487a7198501ae12480330612064c18383ed066a0fec362835100d60dc40a68d8b03260f5c6e08cf9091d0536235846708b2115c176406b8d8a18ecad4806b07ea0fcc20e81590cfa10cc1e68c951952053417f88d480d736141888cf3032a01ac6db84cf0da101ae0358db087f70c1c1fd84b7a1ee19d428843fb91ae0c24019846d08d60fec5ef8baf0a8a2f6c0fd805d13cd123e0358dd687f711ac1c5838d07f6123c4f9854513dd123e235807b14aa151452843fb88aa06149cf867309110cd6236846908d6119c19a8beb17ae0e2c1c68bed13d6151403d8bf10592293219ac307066a123c1b883fa891f163cabe83f507e6054433a85f309120f3420e8c65190a00c43bc831118f24f0c635441daafa1df4384846d08d21e9c0578ccf186632f21fdcdb3079a323c0808db087db1d8c3af87090d7a55f41b888cf1b661e9c1e68c8e866b0fec2348467178a2d94ad48c01081a01846c383350ec61d7c38486bd284655f466443358cca11ac18893070e5d0bb65fb8a4f0a8a01ecac74249863a35740198309032632dc1b88d6d0492358c20e8d0905da1bfc38a930f05420cd46908c6926ae4a441bd86c509060fb219ac193196e0c24019831d1aba09246b183711ada0bb438287b3083a00c4236846908ce22842dd8545066a2ffc5f0848322ae0e3452c807b13e90cd60c985851ae617f46b442ed8f4e0f0c63f4249806211a4abe86fb0efa1ddc1768c7f0e121e2410e8227045a508c6908d3b01821a0c1248d69066a17ec2fe8d730b0214ac2bd8412866b11ac2338061081d0c761b48032862311b42358310806700cc6e6406b88d6119c197881c806700cc6bc806b1b22064c236846b08ce0cc4021830b0ebe1e2c20785fd0202378c67c8ca080d700cc6bc83071b4e00cc6bc830900d60cec6f184cf063901ae035819308da11a42358467063a12dc2678de319ba17f40ec840f0f0e1e2c3b287b9069a123c287431d8202454c65040338612064c0198dcd066a0d8c6f18da70982364418e8db9066e5602260c193065216e218ec46d08d213a41bd831d066e0ed45d84309861213046bc8033116e364419381930b7316e43a7911d053513060c9833d068636446f18dcd0bfa492466e4309864e064c235846709820cf41a18cd519c62b242fe840f0f0e4474184837118bd2b261e38ac899c711b42358ce30ebe33b4ab88d8e99db11ac23385fd0612103cabc8d8499c711ac23386bd0f1655f420785fd1b6d33566c38dc706121d8c38487e5199d317e1df8d8a8983064c260832708da11ac62f834106de35a46ac804306161d8c3af87090d7a1e2c013846b08ce103cabe86011ac634ec65b81a3275a072c10e822719da03346904c5f98be0dbc6b94c5f86de064c62f87e5196d317e19393469593371c4b1c1011939233e66a83bf199122de1a088b706de378a45bc19300660cd41b78dcc903b17f44678308866b11ac23383348da32b2487b4335866a22dc2dc443789e2354a196c6ad1039064e6f68ce3032635fc1b78c5e853711b42358043065a0c2a0c9cc5f08da11ac0c98de90686133c14d8d97008610dc37f911d06160cc46e94437a846072c63e8d028537064c6f4827b8b0a094a0c9c46d0fca1bfc88e933b06d2365c1838daa827709dc05882cc81fb03f4161827a81fb0af416182ef0bda07d421b818303f609cc07e8d011a22304c09d9103279e1fb41a1810281fb029416182bd05de17b40fa818304e603f40c9829b01e9064e0c182bd058610dc0fa93d5013a049c2538ca51a7a076c13981d5004a3cec7c78f4b1c2e3dc4034837100fa010c46686d10326258a69ec1db03aa3e3c70b836f1ecd02ce034806b0165169e17493ae89c30af4652443784e60b2479781fb030634f421b80f102c217b446981f529e20b0c15e8ca509c22a3c08185a707120d0c6d0835508b24e7a6d0c1d521b134f613994f103f607842a2828f1a7936761448b869b2707ec14494fa9adf43fc0f784749ac33d3c1b78f5a9ab705f49084d539cee353619b8331067641ea18fc037063d) (ReplayFast.packedGroup 6 0x1cfc3a58d0d164114ce03090288a5333041ce42299146556c114882689d3455c15e83a31aee469a114c2cb12960d6c29984e9045229245e48bd3170e043c0b986a1168e18b4a2a8afb0a9e01ec0fa8e9313b108a62a2905306d2001c338822889d32ad455c8a09153a151464843118686133c1808013001a162c274939925fe0c44294458b8686219c1a184cf0602004c00785b90a461a9423a858b118e18c41ad45b986860dac9de89208b17162c15c84a10fde350c1ce42a18462085415045b781fe040483145a183ee26b2286cbe51a922c2a236c50d08da2b422c0c413055e20ca2bdd0af06664382299c57b088614ca2bdd06b1791063e0c792808ae308fc9d844e59aae0a7a271c22d1605130638e8aea8277086409d40bb878a02ea213cfa520da53147ab441f990607121cac41f084e0fcc01b8c46854341a410dc101040b3ba410d8df71dce08142b88edb0796139210dc2050ae23b6c21c8343099e0f2c2c28df710d63a6446c80631dc615ec75884c9275a1bfc88e8ee906d23b7c1838edd06622152102cee51bee08141b68eda840b37dc74c8ee906d23b7c1838edd040a15a42c281d71dcd08167748e991bee13042c083691dbe0c1c76e94230dfe44741028ee702ce4cec04e8fc4840b3ba474c8df7098216041b48edf060e3b7417494230dfe444488e84c5031a133c4358e291d6200449a784e3072a0814a8d8d071dc5081612787150a6a4c3c37e82a1040a162410d8ec68b0316042c2857a8b030764773457b899e1602260cee91d3213142bd832706860cf47738edd1dc6130413e458190d6072c75844e580c61394771457b9db60dbc6fb45719bee0dbc77444e586d20dbc1b88edf1db63b941df83071dc2059476e44c18bfa492225bc60b121a00ca258c287171d125e147828d1555125624d849d1269123e2068850891b0bec475447d89b2307a1c0c3410a550df672a84a886d70dac1c6847c86d707ec33f86770a921a140fa847d2032148c272836b06fa0e0430e84a9091e0d4c7b58e55245e05e42468bca891f4a441058295048a00f2246c4f929622d1c903854514360b24587447d83f607d4808446d888e2b32235c3d30b42030a234c5ed186d119e2bf8412889f0cdc802442f86760cc4735441d81ee53821fec3cd07a2197a1fdd4810c110fd66458f8687db103420189f0869b03fc05790671fb63144a1142f3a0ce418c1b88e4a8457246c68e8371075d08561158940832f29fc10a82c9150a111c0cb421594fe280c22484b0832f2a04533855108f9031612085c7053e0fb42e385cd0b3e09049e7865d0cb219540cb8215078a07ec901912b05e644c416482bf03ea08641668019018a0d342fa81b729c21e0c5cc906287e30d1405380a5071200dc1f8816a87db0afc9bf888a840f538410343ad814e029462e42f384820afc9884215875a167c12082bf042a0fb40c9826705e6328a1d6c59f04820afc10a821907da064c268801b279e1974547819707590fb6268859f04820afc10c81970b8e0ff410a8019018a0a7c34294db04dd0ebe0808ee485e7167c12082bf0432085454784d1279e19740cb82f303260044180801b032e0e1c1d6c85d12990dae266868d0a4d0d3629f81c2866b443c961431d81061ae218cc1e301ae0ff2188c5eb05e10c26a5c83ff08162e5a002c00517850bfe0028fc285f3001442342f7800a4b7a176c0050ded0a6e00286c28487001437a423d800a1eba10bc0050f59064e32c86550825057e2d481c4829b24ac14e412d969a2dcc49140a984b230da019c4cd1062079a002c00500660dbc0548ca102023732054c193015103ce288867501e502ee1f98f4907e902a6019800506de0db46ed4033825a00cc05d80a907a200140a6833b12c5053601983cb1b82371c1b383331b3e0c1c6c3412d806602ec26880a9064e11ac233812d078a38a41e5800f002605342e586150c22182c2e085c718c62434969871709320d64435887d02be2fdc5f98ac50a8a53c20afd2cb059505360af80a8825b02ec0198005025a0f2c1b4814c825b00cc09683cb1bb504b61b38da681e719cc58940bb848602ea054c243015202ee63f81011ad102e622a811b030a050a054c243006611b4234846b08ce134405480b9087203cc09680bb178a2ecc5de89392b3a046c369849702860c646a140bb88724e6c019833d017504b6054939b08da11a423581850286046c096833d070a47f496b8bd6825b00cc234846b17760f143ff915681e702a421c939b006611a4235830701e606140a1917f02360e144748bba81e70c1c0548439273611a4235846701e62f142b88bbc81e70c1c21c939b006602ee47480050cda11ac2338f9b06e20e1c1c48bf313da54bc5c940b9848600cc1e58005193202e46d183691bb502e601983071b160f1405d40a98066001410b833d068602a41e583c5017202ec0808d8681770c24080875f2aea36c205cc03309a211a42358467192a321464e8c99191e0c2405d80b90ebe1624639878b0f32041c207844f18f217ec321823d0ba502a6002821700660f2c002833d006611b4234846b08ce0f140968c99191e325464280b9186631cc05482411a1e03cc9698beb070a2f5a10bc03309a211a423583cb06020f140088013053604b464c8c8f192a02e463982410b3e343c10b92d32262))) (q (q (ReplayFast.packedGroup 6 0x17a4310447d895611f2299c6a10a6502860c280a08b5f171c2f9459d87260daa2c6c0c51521083e00d820e8b1705e433d43b9894e0ee206dc06701b506ce0d9870c8b1325cc20941f183e232c22b7c4e3182115b61398bf48ac310bca424075921a01d22aec34b2a21113e2278900845f22d413385808447088c1178e968443018c72182210f850fde39584e307ee386a2adc10d28ad14c62b789a9155214c456a855b0ac22b6456e85450aba17842b6456f8a622b541c9855c8ac32aa42988ad508be15742ad8ad90ac226a476b87f10adb0e14560456b9a8e53ba2aec55d12d21586298927315a9157655b8aa90ab62b642988ad515ba05e42a294ef0a9e0174560838d1351156e0fd89a90a622b541c889668a632aa42988835142914e622394708a630b2456e84af155114a634a91788a4f05cc290c44d0a8a351c90c4515934e017455a44e989d2558453b44f78db21d1c16e432186f61b148038541090a120c01b832089b715145a844d3845e08b4754448d98c61fb223ec49b094a06f4737442d953a29dc55c8c77156d0fde1118e06804f17a428a84f6804b1aac6974001a1f20eac1e88027000200ac70d4001804e43e41fb83ab005610b4708858f004a00ac000893f1c2611f4706837b1c1e0f3470c83651c2910b687c83c707550fde02083ab805a00ac0138e0a874f16146a0434da81615742b087168653156c2ab855919a2514a17fc9491c010bb6730806a85d70d54593835685d3474430342b58f0601aa134c33b0951094e2a286930b6609a43f3856f0cce094a134c5b30cd619a43f0860484a74674326423d91a2237a08fc11f10510636a709392816b0ca41d591e92601028622e929680d701ac83280410d8101ae6a2906700d602d42b6856b0d820cf48288e4b1eaa009c26c804305d212e40c687e502ce492437f809f0142447498385d901da0bfc3f4823d21a214c42c640bd810a03b417640b58d8201ac19e905103ae3d52035d06700d63e8c27c8f55187a1f9405a90471a320d8412940b5a0ce13e472582f306d20f2c82b9069017a02d2129d0510dc6415a035d13920ce392c12982690dfe01aa134d05709b64474888928706de411c183905105d24cec68b951a84a71b0417983bf079641742c790688453175c31385af0d22085c31a40b5a0d20f341df820520ba02d47aa40bd860e414402182e9004e192483183cd077e3d5461e8205069a4172035c7e51ea90136262904c806701344df81f71f8244a401984eb009a071413480bd259e01ac132824d137e07d40fb80f101f2093c102825302b206541d1851f193e0ad41658029024e33dc2c491951c62001c80040bd80d600cc275804d038a03c407c89bf03ee3ab433c8d252252013412989bf03ee13ac0e280f904ca01ac019824d09f206a41d3403384520134aaa804d03a200ca04ac59d07820ef40f38539115500ce266804d00661844175403384d213ac0ca8033121a0fbc01e806b89d601340e289bf03de44a40ca81f700d6397430884b707de00ec9fa406b809a13ac4df81f722520714132826900d619e430e8cab078e44a4275804d038a09a44df81f700d619e4967849f032a07bc1788265076e05041dc406ba25208a49fa8229225202f403583c3076d01ae894804d09d6071407c86b5137e07d40fb826903de094c0ca83b7123221bc1fb851f00d606a41cf87f7012a254a035c38500d50fde29592cf074502f602684eb137e07d40fb8229038a099413480f903de02f489481950e1a079c17892cf073e0d3c1de87f7076d0aae70481f71eb60dbc7e08f4e84a713ac02681c504ca09a44df912902c205440ca81ef04a613340fa81f705d6149c30884b71e9a0aac1e79533073d0aae0e38be284a744a4275804d038a09943e1822902b226fc13481ef04a60edc10e80dd123221b416586732a46252c6318b6284a705041db422989d601344df84cf03ee33320cec139027a05aa088c07b02fa0214290921a8177067422d80bb0fde05448e38111018a173c2e39521162a0a641db40bb8fde05448e3819d0222116c19e80ba833b06743f78151238e0e4c00e845b0d52173c47591cb1a164fe20cec7ef02a2471c1c9801d08be03cc1c280dd11220d5c11485cd0792067415583f70d0a14f2114c7ef02a2471c1c9801d08b61aa41c288eb23960bec1fc8c4709a504461c9801d08b61aa4246940481e7114407940418b0a08a41a184cf0b16094c3568301002601046a0886b096a4b3c1e595332406054c08842538b1608a41a184cf0602004c008800f001a13e41d186c506d6094c6a0886b03f212d41ad85b90b7607d42fa83cb078a11cc30885cb21ee4b4c2168529253a39bc07d45f5a2a60e8c6bb85f31b1a34522f9c6a5118d16ee26783430452162c129886b0602004c6a084b5001e1b141d1836b03f20d6c75785b9a2a643dc4c283530512086a2c5c3430a5514ce34e869718190c466758727208108a61a182290a4509ee2c880ad1a6d08a613d86170c1e18541888343099e0c048a984f90b0a21ac0208d410a4e08a423a44e980c2558a114c6250022003434184e904520adc14991a721ee03ec2948ca3073914a605380a511f205ac3628075057108a6139800f0596252c1ad82b9045214a41c69203144629f421c89090a66162c5ab8c911649162ea6f87cf0fa2) (ReplayFast.packedGroup 6 0x1174569854b0731023e07182c9011a4f745468183057a2a6c161929715020a5410982011ff9023656d869702f20af454d889f0ab60b8c3a087390e8a1b9c315818305862a040fa808d011e03446bb8acf22b6038ca93408f95020a0454d808f02d6042c15481ff0b1612cc56381b52a41162e27d880d27ad023e07480f9271213ec9eb408d8306056c046808f0046050a2adc43908ba2b4c8e0854b881614c427dc54b072613ea2a5c55b15a513ee553854b150213ec356858a89f7152c5408aa705022ad4569840909f601aa2c5d2cd094223e49018a1315b62b3c21c8b408a972a9c2e58ab50ab62b4c356854b07d20cb430f838d2a464f74020882b08c1156e071922e892b0a742988ab50a56103424a454b89f609cc1c98ad301c61fca27dc2730a960e3455f84fb0f2e1ab4966920111f2284c56d881f159d152e55a8ad3081209cc9e28ad289f705e43a582e123de1a5c56984a115b5136e2dd84c58c3e14c224bc4c529c512562f9815700d5114e0ce8890885b07544be405380a63a32201c62b12610ba62268730844709646338d6e84431f0c110822d04450a9e72c8c04851705c403d84da82c70a2c281880505c219ac3f540e382de0b2415380e3088e05bc0b182e9154a1a5c4d2952b0e921b6c3b881f714e248f41b3924d157a01741c38ab285d32a9434b89a502fa226c44b8f2115a60b0c53f952b29de1d1c334854b0a9a1f2c36b85990ae616c42da8f9f24fd0a9e071844102c605bc96682a705d20c5455180f3058614c4550840506670a7c035431585d24b34298869105860ccc0bc831501a2100c4d1899901e616cc95c440382f21514966853100ba2064a7586690dae10b41c28a78862b4b3419980b91346017440c8314866714c44d38acf150203cc56393d7292d0c56558838515750ba696682c185860b32153c2c102dd038e0b1816f1356038c96685311556125c153926115b50a9e02e8819157205d61c28ac281c705bc236843902c626ac56b8aab02ea2b6c15380e305d22b5c5e08409081649f455c8531052a2372071cad701c60c545e0840b076a14c42e583d6854f0a9c5554315862a0a9e139828d0b0a0a041538530862b26ac174c17f277d05d64d58ea113062aac56b8bc108120ed493e85eb157224dca1b88191585058e0b7816308da05d44528ad705d22aac4c193c1178214c41da93a1062a19cc24a863685d32b5c55c8409130505d60b1816f088e07ec5698f21058633bc5528d5509f5058e0fd816f07264b34298816315b62aac55c894304a5058e0b792cd0a620e4c0fd8127088205d4344828d02c603cc2c587450dce1e043f182e91f7e2abc55a8caf18da03b42ec92c1222a4e2401491350dc244ba174c58b0e8a1e042808ac7066650020b1c163156105d69668531072607ec0ba8ab1159e2a8c129c40d194d05d69668531072607ec07982530d22162c14681750e8a1d1c5578ac70fc61f2c20685452579094e0fd8aa7058614c4166825314e905d620285d902f20a349e8416f828a296c0ba81fb072605bc220844d141e18545098a07141223e42018841194e14c20b7c14514b605d41c981fb142e2aac221816f15a2182447c85310bb2101424b894327a105d60a28175142e1104507814514b605d4503845305d20a0413c8a0307d22812174c98d0ab60ba4509455b872225aa229c4110c2a2634298832b14260e442008a0886570a34174c05d103228241c28a0a82eb051452d844d135601ec55589ab02ea2b0c02e87f115720e4456d417593560e1402e8ab8828b10e41748621028a2e64552832b134a01ec0ba845315a64b748e181490e921bc409780d9058a29fa229caa50c6616bc2e28531198a0afc53f869d153203642ad432b82de16bc2988cc506560e2455e81fb15a62a9435082e10e8a1d243c0877108a64d141a3924d09f707d45384453874a0ed49608ac4865714c40fd8ad3154a2acc9c98ef0828b49cc0a24039859a00e2032c1fb00ca2a9a0b1c501159d051621c86210886114c31680f305d218d432186550c3a2ad44ce888711122abc350807b01da16bc29886071a5a51742ec88bf1c7a329c6ad81630e9213ec02c80550102034c0a286b3065518763108453088618b432a85af0a620a34206861c8c6b18d432ac99b00ba2a7231ac62d0c661aa441d8531051a18d4035840d0c0d18d62e2829e8c5b268c02e8ab088a7110c21c842307220e4c5678aa3070a268c55d807b0fe1108e31986a908a6053c46b912b0176108c59483c90a620b3414f861d040a101406c8a7a8c4f091c46b462185d2284431092730a6225ac1c88393070a284c503898d15fe282a310c2e9142221143108a090f9a108a310c2e91422128402e898c8c3b1aa40358b29053d0ba621c847708922fbc3198b3d0f5605ec1748a1327fe1ea43a58b3d0a62517450342e9967a14c4422875b0b8a30c42d681931406175414382e92799185650680f3141d182656880f31595181e5598caf01e62ac2302d21527c62d2a2fec695102e4aba1f4c5ed0b960a4c96741458f0a1b6c1f4814b028a028a2fac44d24d64f9a2f9c7dd053a01aa2f0c1d91ef9175e0ec8ea280db01b412b45cd830205fc4ea45bb9ce62474035442388b62cf20f8c42303e1128e31e853c892b128c24a45b98d3230ba19cc1d3067100260ac80088957)) (q (ReplayFast.packedGroup 6 0x682016c38d030e0084356953311f2059c08292cd094207d41c981fb095204d419d8577005a0686415831f05620c8a0b3c541200e0d5c86686df02d6005c00d8588805b07d41c980210bf609cc1c6847703f602742548135005a3efc2a281d3170e2ee457d851d149100b60d08167005a12f49b783df27e639b20b3cf6902ce41f209ac2d727d5041601088f9259a128413981f507260e340fd809d09f2167442b8d41008211d4acb83550c4a131c1be84a91a361fd42bb95350b16041409a84b6820b2b9c57d81051b89162e5bd881b155904d60458d29026a2dfa2bbcbb5148a2f1c57c880f17a5008614f8245048e00822b1ce95052e3e122adc1791b89152e1e5920280430e4c010829e8a4b15142b5451d811634a2124d59704920cb228dc0650a8a4f8228acaad0692181a27dcad708122ae2273c245053d12ee31b88e6852312ec97d8290899f48bc1ff8dd4899b215c33f857d0b560c640fe44cb8076091405f83d125c634e443644b793022902258c1790ad512560fd806488e701a493d93aa84d712541354397821a0e5a230cb230d8e22a4570442d896223ea1d3cf771f1a0da470a4321889a110c49741ab9c3e06ac7d44033876e4fd41d39323016a161404a9523064200cc36581f502d63404216833707a910b6241838d065a1b9447a4033876e0c841d393f5016a0e742e180330326335c19bc7db29e10c860538485074502d605a8e4504df0cdc03540b5864e0edc05a910084db10b4762420f80c201920d9c05b14fd064e6b08e0881e3016c032409581e2092c2c28095099a50d429291e709ce064a078c095099a16340788857028f086c03540f18b0a025442b84cd03661f7204ac5850129035e02d89fa816341b464b8e4c812b02542e5827710ae01ac0208101040a0f3c1db409590ae184430580b101ae146407a81470b3e1ec42e5890d099a07f41c480951882304c078826e812b03d42cf93cf018a051c0fe81af041e128c15e8095244204fc0538c5a827f0e4c0a38f6d05fa118c3f640d78c16215c266886b04de03c446986111162172c2c040b18c16215c266826d01ae02c4435878f04dd035e18c81ef105d02de04c8f4c816309b428c846110ae07d43058611068602dc1358be30162229c0f7803d02a23d341e784ca816f1844266860b03c6035c28c832108c2215c2cf82410f620c642c093cf0946004400d9487059602dc09f88f688c3078c06b860b0c22215c26684b7121a07bc60b426d83c6035c42b846104da18e4046847284db133430581e301ae118428c83210c22133c0f795551c3a11cc41880190c6e0ef4aaa851927be229c2e584530596310c13644cf88c2215c266860b03c6035c28c832103ea18442e58717011a4c44749881302a6133c27d8597059513ee0e388f0899f0f04265c489073d1186266886b03ea3a4c1ce43d581c653da190c5bf06320bc2155c731112509b61a183d48403153c10042618a9e45d45ac4219810a1ae2100c6990aed02d61908460809b132c0264049809202d4162829f0a36147c0fe836b00920b1414f80b5137e0b244488019099e447c15f8d13085502d61628049093e12740ca80b50f620a7a05ac04903ee02d40f78cbb0c66012429582611232133c27587ed0d4a4cbc724846a816b0b1414a8049840200cc1628219016a26fc0248452816b0afc24f82c504324e3427d83270402190c05a84cf0556498c7fb8d83209d02d61368219093e0afc162938d040213ec1e183f7099e3bb4155806b06820dbc82a9061016a4002136c4cf04020eda10cc201099e13ac10c8515038a07bc136851d044109b610c81ef09d614540e2820109f60b14267826d0a3b099c28e426d832a127c24e87b1064e09b489e91cb00d6116c0d445158432080426781ef0a2a147648c83b68a2b08640ca849f093a13ec3d881bb002e080427591cb0bf2133c24e84f3274e4fd210cc20109f614740ca849f093a1ec416282bf137e447c7c48019043208840fe8393035201aa27dc585058a14ac27d81f5074614ac22d855a84030b1424e84eb0b0a145429184fb03ea07bc2a5855b0d4a195c24286e504020e722add1cb259d152e16285850a2a148c27d81f50745145624f849d032a1452136c49f093a06541368033197e14563d882cc89f7127c35289bf223e347c00c82bf043112ce16682ec892b00cc1364423810e1f3c95d4419889237721ccd439273d0e5e03d85f4862b091c0c982ca859f21a441f88b285532b9c9e28af684272a946aa8a70840313bc9ef85c2836b12e4287415b8a0a2022089c463204902f63f98a10811f056c923408d8abe255c2b1871680cb023c56d8065134e0234569817f0a521ea43a580bd1426485455340bd954e01944d3808d15a605fc0478adb0a521ea43a580bd05862a0205ec08f24be2b6a047c08d15a62a9c3518065134e0b2415f8a1310722a6a046c0e300ca269c28a8aa7011a284c22f8adb070a0c5455f82bd1536044c9f188ca811b023c0328515154e0b3c4d38177011a01ec21180bb070a2b3c5638abf021e02f2047c45d08b6284c046cadb00ca2a9c4d3808d1502023c15b8a9a811f01ec1cb408d80ca269c4118aa680cb2a9c0468a13011e13ec1c9853103c22ad424a806524e603cc56d8acf083244c2047cad30a96038c8e0408d81c60b2404693dd011e) (q (ReplayFast.packedGroup 6 0x15144b840b3804224b40fd806517822584197856a8123010401081fb119a01945e0852512c100460fa800d09a216b4005833d07120c9c020802103f6027435883c519be30a42e9821d07960244008913109e610743ee8a5b084d024604e8c75187a05ba008c021125a07ec5fc83090f061a840b18a6511990036268800b071200840fd800d0d6207d41618c290ba5003609380a707a2002c19e838900820f2c1e28d770b82172c0a1929702324e6c6bd8f3d021607d4006813b04560bca006d5a90bf616b401082730c1a0a5413881a500fa00340088305025a198416f874122f619a4010812d03f605e404894eb0a1a2dd41ff8bfa81230dc41b28e37124a383a03ec021013a31d41828dd106e239c2008c021001a11b4182812d004207ec0bc82dd0e821d0c8bd87c5002214341ff91ab17f50046350801100fa1514326407d8a262c3c3ef8b08802322a46a485450a25003687c809d1e8e02cc03e86d50e0e3c5408087e51d49002e02080210d8a02440ab837d022618341e583c509a20f442e585c70c260c04006801100260d3405380c90016050c08c939b1aee01d40fa82951512417a005c0210d8a0d343098091014e032448385c70c1a045407d887d001618f418a40fb84e6008407d825f0306223c6b58a5b1bc1060e01083931309045601086c50122029c06483e5180e01d41c18b5504e20a52089c18303f20df40ab8113052a17b40208d39281613941398021022a0e4c94880f92262529c839958b1e590e4e0108393059d0456053818303f2055c020837d1a72502c08984e5052a09cc01086c5012207ec1ca8353059e205408a825f04b6539c6df83710a8a3cb45a783cd2055045601086c50122055c089829500820df4a0580a7072a060c00f8c070d0e045409c8c4307ad045608d8115077a2a3c256849f12ca562c047439581f20eba0c1c1f902ae044c14a80210d8a02444c280f9072a060c1d7c68703ea344a1cac39503f3055c020837d1a72502c08984e504e600840fd81f91ad6038c1978f8721da439411883cd1e2107e60ab804102260a5413980210d8a0244447825f04b2029c60380611aca228c01d813908dd044e0ab837d00820a4c08983af03f2223a1d7c15703f60194020837d02260b14010821d0bf609cc49e80e3065e321c8748f8721da0f3427e8ce1047a0efc86e4113858a0ebc0ab82730042044c16782c3072700841a9881503f624b46408393089a15ac137c0611795044e1d7837d02ae0a4c02080210bd60b0c089953b07ca529c88490731e59044e16183af06fa055c14980411a720084362815902260efc839826e822756a4279837b243e044a1d7c2c3072b055c139802106fa01044c290370d9a17ac1ee81fb00ca34e41d783df07e60efc1ca43df82b21b141bd921f09f6118c52b8545190d0ebe2f583dd07ca529c1cac35f065e321a1c9c02103f615143b5894f17950df60ab804106fa0e3614f84e718490df666f8156865f01942a28f210fe62aaa18fcdbf00a609640ec8190860b28946bb864e84df3cb40fcc1f512e9055e020802102ae07e49c98e61049307d420e41f982ae010401086c50c3e31248d783cb078a13441e885cb0b8e0c04006800f049253840fa958b038607e42528d5f06b509264c280e3226209dc1d74157808230f40ab861f01c60f2c1e885b71e19055e0208c3d00d6038c0fd8065008234b419190e3079a03fc787404d818e3492016c45102cd0086137815704ee07ec1c9802d071a0084295804104920134162893727c2146c2a28d9282af07ec1c9802d00420684295402d84de013401081f507260e340fd8157063e00b461e85f3035e078429884f1064642cc1468304863f09bc026802107260e3418f84370fb90c8e28085050a610c7e026802107260e34356884b1aa646bc415415784de01340108393071a0c7c6a984f102ae1f7218fc26f009a00841c9838d005a1f7427882b103aa0a5a158c40d0a6100b601086ad005909be158831f0562013419d826e863f0084026818705670cec19883b120e10ac6010806a84df0084026818704de412a0c3c041016901360fd8393009a14ac026802103ea061c1c9838d03f634b403582b1083a1fbc1598b8517a22edc2ad8bd4856710145d78af516fa2efc2a98d26856334b40c3847703f614c40328a9d155a29ac28a869902f2022c6e282610fde250a148cf8d1c320db47b44251898e025460a404d809a00841c98b5b03431c0c2f68095259d0136356802103ea061c1c681fb013a06841db93f503261504803804d095645bc3fa86e5101606aa0d0c6ad00420104016c54b0c3d00860fa818707260e34010802d0342167423a8251052a344c9488b05056634ca128c187004254cc0fd83930342040c01685eb071a167423a83951a821fbc15b8640834300840c39533005a561c1e09131100d00b61c680210d5a061ca99802d077e0f0c47c8167206504160c58134805b061c010953308721ab42fd81f507260e340fd809d09424b3447c810502ce068401683cb1b0218646be821d04ba0a442bb82511f7e15144478b8702f20ac4524425183ea0e4c0fd94e704a10ac6261854517722bec1f08bc8852315742b082b1124e25e444790270b1e0a4464542b1852e213c2c7857b05ae0da419790a08343008447c92cd09421ab40c38393071a) (ReplayFast.packedGroup 6 0x2e94281816f07122e2c2a78545089a3d0c3e487c525b60adc5b5416f8042058e552815780c22e020a1c2c300fa03ec0108cc5125a2044010892d198a51e42a78551028607d458641438e8e1f2c07d8021198a050c0ab8ab3272621420abc7470f9639ea0a1c021071239ec55e40fb804233144968ad714c22e9c6058d0d100a24142a7840d17d20e245e7407d804207ec5d181fb00ca0a2407d802103f60b0c52e8c09071201f415b8b7680fb11349f387430f8a1d24378911311920da40fa807c81f700840fd826f00c902464968b530f9e1f443d2874b27fe470c5c040439f1a38541b78f64803f029c05281fb075a334c620401186d6502a006c1fb00c22e0a005d0171e31000e00f80430022000c006800b067a0e24020802103f602449488bf901660c240898273102a03ea089c0210b7607d4329817929d613b46624091853a1f7472084da803f010c008800b067a0e240208021003e2c6ca9d81510122050c0fa835d29ce2aac5528a6d0225050e020800b001a004400f8b1b067a54ec0a880910712187c13981f506ba539c536920a812307ec03294e703ea0d7200fc0410016003400180110086187c13983890122007ca73413b97122e2a089c17b09d9007e0d280a7014a187c139802103ea002412e816b0c321a3c0898c931246007c2ba87cf0f4a04b40bd8528825b13045c5401f9926153c5c4801e8227044c01081192416153c2a88b00823307ec5fd83ff1811044e085802103f6205407d8bf3161614345f280ed0e4605e492740fb8042007c9054091871200840fd806512c22f0407187f30ab62af2021c00d0082010c30f940b1a720242021c0fb0a62010c07d85310022000c0058389004207ec5fc82c9125a0c2414494eb03ea194a07dc01100060034005833d008200840fd85fb1ce6247414e92910f062fe428186990ae60c2414f82c70fa224b46f540118006002c19e8389004207ec00880fb02262c6c298806505fa0bec07181150232226455e8a8b0d76176c56683b3057e2a6208cc40b0a6104560fd840b1e41044e07d8011000600843c140fb8022000c0068041004207ec30f940b1a72019407d854501222f0207dc00b001a010430f827300220cf401081fb07ba2c6ca9d90372b5205640a88295065e10e4743835e8023002c19e8041002203ecad481131b7e0dc41df8f2c8227002c19e801101f656a41c481951cb6129417e83b506aa082a07dc0430023008400181fb00222fe42a280b306120b24496828926ca1d243d280fb08160ffc8cc844914a503ee010800303f600445fc830905124d943a387cb00160e2407d84050a0608045ec40fb8042000c0fd8bf90a8a02cc18486a10592297c16281a9057e03641f38b7881672ff472b4011801a010430f8d3928160244020800b001a187c1398003071200840088545124605e4a3c87490e821e943b8917b01660ffc8cc8bdf06ca49340fa8b06816715140058389008200845f481f5161e25c46a48369034a36fa008c02100060104005800d0022187c649817903f602cc1ff8c090d2e09cc17087410e7245ec3a487710de21d14399897707122f9407690231a720cf407d811305260b0c15b8b6714ba2ddc2f1825704aa069c22684030bca48fc0d68800822700840fd800b07122f94001800d008235c414a81f5063e2c2c1b4924c81f71d2439f87450e5a07ec604827301a209141e383cd1ae2357c11b8bff0c8a19241a484151f1605947b740b3801a010430f8273004207ec5fd8bf3088e1fcc5ca401183b20042021c00b00822c6c14e82488023000c006800b0712010401081fb0022187ca058d3904e6010c029837106d207d4048807d19262bb45c68b1b02d22d7a03ec02103f61fcc5858be5181205e4a2f924c80870104005800d1a72502c30f838900421514029837106d2010c03e869f03ea02445788c1d172101f60488ba6808709cc1c480210fe6206c00fc54f0aa25652008c003001a01041c6802103f653840fa80f712be2fe444283088007003402080110bf6000c1c68c3c8007010400680110bf6000c1c681548007002c0068041067a0c9c04e800321d642cc0218ff880070104005833d001a004400f85fb064e0274015807d298a22e4a6190b71f6a000c2ff806b053a399c1278259262a001a03ec0110bf62234143806a803f17ec04e85bb111a25e2008c00b067a010400890e9216a49247c340118082003400f8d3928160044035802103f601f4447806501223c849e28fbc81230b14272407d83ea007c05380a5001600340208389002201ac004816b00fa08e49ca8245094a43e45f38c8b196a22840038e3a80fb0034020800b03ea01ac12e92e3014e002419e83890042027414a825900fa132c76c88a3060a31d203ec0a5014e05ac621917f033a01f200fc00d008200441c6806a802309cc4bd84c4801b003416483d100820b1432e8021125a07d42e3829f059a01ac1028011083a38d406c87aa802300840fd878317f20c244af826d119a0dc4454400d802217ec1e881f50042003449680a7014a002c19e83890082027417e83cb078a172cad482cb25a6295c7a38c75012209cc3068613052a334c61c80b3003e3cb41f781a50e3615241c4802103f6027407d8923192615142768f1708c103ee91782dd0e921d043a3877122f61f2c28694b706d2))))) (q (q (q (ReplayFast.packedGroup 6 0x4cc064880c811f05bc0fa8005028a0a544068183053e502c2f6827300060f6c21c80a5014e04ac06380210d8a062c67b84a7095a06540ac808f2b1609c20cac94518b6354ca7b902b0edd062e0028145053e34e400183db0022008465c886c830700140a2829f1a720a542f68003014a029c09580c703ea00441a2958b02de2034138815907e2129c67b886c82df00140a2829500060f6c09580a7014a00440108a8f04b60af465c816a828b00140a28277028d051605280a70256031c0fa8003035e05146bb8cf726ae17c20a2c00307b6004401086f900061cd2099c00307b60294053812b018e004401081fb02060dac2108cf711c21be415c412b80060f6208cd5a1023232fc3f94011800a0044099829e8023001409982cd0256197400841338b8e00460028011059a04cc0088273193d04ce008800504ed004616482bf002104666738b1c802304cc08c8389002207ec0b78183145e2da45c18ce7089205120c1c16f026600440c18011000a17ec20383328307060c010892d081211ec3cf86ed00c22a4c6788a0683073dec22485af147105be099800502320e2458e806114e904ce008800500061fcc21c83d3057e2a3c0fa83b7052a0a7c40682a48233046400281330d4a05bc14a85ed118e30e20b7c6a50b5e04ac05381668267004408c8005053e0b2415f81fb026604ac2a090070cb6115c1aa81b729c207d40538cb0828b1a7c4614119800a046414a829f0bda0afc352801100061fb404587f303ea001401082c91232007c099892d0a92062c9b880f5101a324a099c021125a00140fd8065028a46643f9879f152629d450386ed19e1004600880d10266000c8194133800a000c09985af08ae0a7c1db41338022034416480050006433409984e50cae0f6a099c133057e000c1db8439004207d466c804702b70cdc8c44133800a000c0108389016a5682008c021059224b4002800303f6004410280dd00d64fd41db843908ae0d5c1c4837b19662f2c5c08a43178a04cca3c401185920014001809d052a0a7c2f685fb0d4a16bc0ad86e5219a05bc4488ed300220eec193838903ea074426383ab1a36007c45087f5039905be001891282b716bc352865707b60374246415780ea2f9a0a1c281236d04b601081fb154a2b5c07184b100c9001616280048257000c1db411980064fd207dc5ff0a6103d600184a88117000c7b5407d856e2a4a002c0f500fa022c00282c3155644cc50340f581ea12bc03e40f5800a0b0c50b883500f9022e24a800583ea0012014cc6f08fe4dc43d1854f0f9639a45c8400d8a8a2eb2002c07d05860034002802901161fcc9e0802114c9022e34f8021125a31bc23f87a10f461f8c3e5808b004203d40958aee81eb102c28183fb0cd61f62045cbad0b722bc2014c2c300fa00340028289004224b4516828f175a03d415b82a2800b00a4144802905860084496800d00fa03ec2a882b709da15441398021125a1a7c49b8a3b16e217b40d8810d1b3a0e245c88c6f0116001423f40fb80520b0c010892d001a01f450c8af101ea0adc57240f5a5461e7c3e286ed08962cd4315841723ae46b42a191a8805301f400680f50fe600a41c482c3004224b407d8af11d962ba207dc07d001a03d43f9869f05860084496847f0f461f2c3ce917b00520e2419385fb22ca011627f855109da2e440d380451a9103d61618021125a003403e8003087231bc2e591ef278a0f6c1e987490e8e41cc3d287cb01ea022427c824524f103d61ff8663160d00a6161807d001a00a43f980f500c22e1a07ac021125a1fcc030812b15cd00a62238449005101c60d88409248a2bc2014ca1d03622922006c07d058600a403880f5245e003207ac1fb0e020a2443b402980fa0b0c0018119005210e46378289076d00a608c80f507120b0c0108029125a01f40fd812d1b26234c9f681ff041a238c07d412d800607ec3f98109068e4fd208cc0f5071201f40fd8029118a0b0c010892d000609cc1498119012a04b423f87f30f3a2d7c5768bdd171904b621c824507b504660fd94e71b7e0da408483710fe504265d58aed146e21e45c640f58052000cac5834505860084496807d03f6146488f8e5b272a17b407a82b703fe03ec08c84af192503ee462848122ba1e745d58a3716da1ce4964407183f62f4c5228b8305121daa014c1fb00520e2403e82c303c203ec096800c805301f40fd82c303c203ec0968ba9081601ac161807d03f607840968ba9279a1e748bd8b8d123e00844968aed0aa628dc225808b06f20b54205822910f2000c576808b0aa628dc0f481eb0a6e01c415b824702122304a60802901a60e82096c76b2782298a07dcbab2782303203ec02102862a9403e838902ad01f6010814300fa2e9c3498aa501f607d40ad8545039e04b20adc02117162bac04586930bf6000c04e815b0a8a4134728812d06720d8c130415b80422e2c575808b0d260a4c5ae854522c5050e0fa802102862b5c03e88530e8e1f2c3a0917b058624b41448b0f02b602245e7838917d2074c6a4414380fa00840fd814302de07d4790821282df008413982c30286284407d807d03f648543a387cb1e4215cc27c9278828701f41618021125a050c144802129d62c7c2a785510a0a07d457e838915ed050e2a2807c81f701f416180fb0d2600840a18aa5146a) (ReplayFast.packedGroup 6 0x7c014811b02d600140fa800900260254001801129ce36fc1b7837108b23eba008c1fb00ca001413980130b5a004401080e3065e04b43f98014800b004c2d68011000a00840fd803300ca011467780e3245e00560718aab0a8a0052022c029003e000c22c83b68067007c0098095000603f41368d6103b251ea014c1f5000a00cc02280f727da09dc014803303ea011400980950839011600f8013012a029c0528005000601141a2958b009e15b42cf84e0809f000c0098095008a0d14ac5803329c200a2022c033003e004c04a80a7014a00140018021008a354cac582bd09661704652856d00d653844c240458066007c00985ad002200140108cbf00d60d4c16782bd099e2f142208582806f183430990cd121a32b2019c005053e004c3068613003e0044019808b219a243415e8cac806709cc01480130b5a001401081fb00661fcc01b80451faa16f45ff40458a8a4d940bc874329d61f1433488ee806f07d4008802103f6300c6048b0f0aa24d944168749179e1dc41c4922517d100ce1398029000a0a7c2fd81f5002200840fd8033174e2eac57888c502f601c42a8847f170e4dc43ce838922f60112019c0130b5a07d4008802103f600cc5ce8ba30c5223140bd8dde80671514349801515d600cc5cd401582f60052019c6290aa2467c32540159e0e0052014c1f5002200840fd806508da0cbc09687f314d23694555401f802602540fa80a7014a00440028003004200a400f803307120d14027803708c6022414f861318721fb2044c00300420014008803708c6022413b83b6811300dc0108003000a004405280a703ea004c04a8029003e00cc1c48345009e562c0ac80f907e20bac09f8d94806f000c00980950042001400880a5014e07d4014801f00660d14ac582cb03f6027431f894b023a51bc12d889d00ca081c6778c9b106a44cc555403385961ba4019863f1296336c08e946f04b65382019c6e90f26118c46680091e59007e0148159002200141658003002602540538021064e354c227958b006e4e6401988bb053e0a543098f9d003d00ce0018013012a354c19380290022001416580a7014a0084019863f12960474a3780f9130a142c07a40338022000c010801e8053000c00880050596004c04a80a7014a00840b582ad024600cc01480890dd2007c6a94089802200141658123055a000c010838918c23b643f640338022001416580a7014a05ac091810b0042004c04a81f50006562c1a28d530dd21e4c65f876f0232022401980f70ef60fe2044c013012a027403f83cf18e901fe2eb8f0e80670d4c1678903190100a6a70829f052a1834138401f8d8a118c2974013800a00a414a807f053e17b4048803301f202240098d7d0d1e007c06881f5004207eca738065042620dc0bd8aa1115229ba048c00500520a54009829f1afa1a3c00f807f01a207d405380a50022000c010958b047600241a28d53252205ac085819d0dd20b2c4a58793165a02445c08bcf1206290a048c2e51b91022604480050026007c008802103f6038c1974033814e02940088005006502260028029053e0a542f6807f014e02940088033000a00a414a80131b7e01fc008802104b6023c1b88f2c806705ac0ce8f2904e100a60028013003e07d4010806b0c3e00a407b818d0026001400f81f5005203dc019861f00d6000c44e8011004204542984033a0e23afc26d40298026187c002801f00d6004401081fb09660c240598bf907121514089401f84e6187c166401383ea00140fd80130a56007c014827304ee15b42f68d108053007c00281f50052203414a8033000602d2019c00503ea007c014880d052a07ec009852b06d6000c27c802100662ccc5988b1d166e2b7a019c0331dd900a600f81fb002614ac2fd8003000a01fc1d584f901a207d40528011004200a403582950c1e30b404482a9201a403c34991650fa202443a5819d26ca03a483740899e3e522c4508f5e805300a4009801100420b3c00f81fb0a5600140fa8003030e0a543078c2d12da40d49f040298042004c1a98011059e1a5c0fd84f903ea05e417087470f9620545e5808915ed007e0fd80130206001403f81f5014e0294001802127623294156816b1a0203e412d801f00d6056c4c2401f814e001403f81fb0026040c0528ca5055a4ec40b580f9191a07d46808003004232fc7af801f10c6522c1168196803f32fc2048cee8027004c1c481f5000a00a4063829f052a185c00f4029800a0e2403f84f90006008467780290193041c2224029802207ec46281f5000a008421c8141078648bc49688ff00520d1c08440c7800a004c193800304a207d40538011013a0edc0c98d510fea34040d540138006001403f80110042004c14a8277076e023e0a08ed880270d04948801303ea17c403f80a7002200140018021011e04e40a08d010ada0eda009c00500fe029c052846500220a7c30b85ed018e104c06480e7002618e416540c9800a0a7c30b85ed018e104c28c851f07121e54001807f02821fb2063c51906824a441c4800500fe07d40528011000600840fd856722de4c7c0478141184e0672047cce9200501fe0fa80a7014a0044002800303f604ac0638145053e0a54047861701920e241a0895502de4a4467b807f084221b2064c005028a0a7c0478617052a07d405380a506d6)) (q (ReplayFast.packedGroup 6 0x5c0e184d5137e00240df825900e62f9c0b58cd91296104412e82bb065206941398347053e17ec3558d310a7e0b2c2a08429030a04f461186c5064e2e841128b3904021fcc9e28447168908962b48225080a3d1ca3e8f17000e12e428487b50f7a1dd438492650fca3dfa202c0e3080a0dc4005c1010015101602981d9020237c2112cde100ff3744071837100fe384c1128e3a88070a7c14a86ab1af9011e298840b008d0ece1d98d34838307aca8c8a0b00f607320dfc1c10bde06fa1fdc1e70fe6061a1f9c347034e05dca7b8a9d03ee0e2c5358aad249a1dcc3a582dc87e31aac1498c3687df081c02d8a8487db37f44858f1087cf10e407e8cfb12350f9619d806a87c3241c3db43df86620c1c85e43dd87960d9a1ded47b05670acc03541659eb23d747a881651ea50eee118820487730f4410d41a980f615140d443b383b60eda1b3c2d700a63eec1b390d484d32ae45049229153904d61348134875f021475b43ad84c22cf21d5c59327fe19ac81043a5810a29ca100c20100b629d2154c2c505520c9c1d280a485530aa42e386a511ae1fbc9de845b02a2472c32f86190c62012614a8049008211aa154c5c70c3e161419385c70d4a548c32f845b0149012615f86a505520124aa543a5858a16142e386a51d9e187a1d1c2810fe507ae50081ea839f3a440e7403382e200ca0abc90d02ad02de2b280b680130544004431d88ee0c72023c0e3008d0bae24f82ea81b7030426f402f805e036a1d0c6cf181d0e3e2c38466866b0cd41c7439f83de08ba1cec8e5042a3a8a158c2b1195d06f60de81fc872f245c42c8946872b3d147fd90f10c02438a1c9c1491bb9047e571811e871b166c31e81d0871307bc0fe427d84fa3bea1bec2d7217a0cc481340a3834e282453b8171056e0b1454a8a9d072e2ae2001c0030145013e001804e803b007425d40cf803a033a10cc00304310dae001865486cb00746cc40d78006035a1b1c0030999023600e808c86bf000c274435d8006173217fc01d05fd0096001802482530074094434d80060fb218ec00306390d2600e88fc8673000ca4a403f800600fa19bc0030c050cce0018c52865b000c73f431f803a33fa182c01d11d50bce00e88ec85e3000c62642ed800627fa175c01d0771008e00e802285cb007467242df8006257216ac01d12a10ae60018cc6855300742d242a5800622ba151c00323890a8600185d0850f007460c428380064c7213bc01d0c7109c6001892884df00743d84261803a1f3212bc01d0e2d094600e86368493007435d4121803a048211ec01d0b2d045e00e81168477007425a422b803a1262114c0032919085e00194508427000c9dc420d803a0bc20fec00303f9062600181888417000c4d8420780062702100c003136507ee00189b483f3000c4dd41f5800626820f5c003132d07a6001898c83cf000c4cd41e1800627120e8c01d03cd073e00189ae839b000c4cf41b1800627a20d7c003139506b600189f88357000c4e441a9800627920d3c0031339065e00189f6832b000c4e9418d800626da0c5c0031379061e00189a48307000c4c74173800626aa0b7c00313850576001899082b3000c4ca4145800627f209fc003139904e600189d08267000c4ea412d80060e7a095c00313ad048e00189b8823b000c4e7401d8006007208cc8fb050210b200ac231002904567a78231209d044e4358049812a0122084c28d0a61029e053832c81fb246c1b88c9681e308e43e040a984721f0405440e98d561a9c8d781f708d102d683a8227200100a613f82830a61008600180211392016c54e4021800603a407880290716000c07c9495004209cc04e82dd0e921b6c05a409d8006216a014c38b000603e4a4a802104e6264c4ec8029013a0a7c4f18d670e921dc431389dd244a168204ec2730bda0a4c4da82dd0e921bc42bf84e50c4618cc4e389dd088633c2014c9930d5e093c4f29215089a1d2404e86f113ba00a42f68293136a33c44e3857f22a900a64ee899313ca48543a28781053e278c10e851108a2276c96083a50e524b4c01440f981d203e2063c003018d0086074802101f3498407ac00301e100860748003004203c655980c780b6277a05ac03300b62ab2010c38b016a17ec6968003292a359c3a486db00d61b240fb831101e201ec01040b5818e000c05a80f513c502d606380e9016a03d45e640b5816a4b3407540b582fa03a407c8d2d179a0e2c27b80b481f3031c07ac6ab2b4d031e2f68d2d0bee19d400182ed071603ac0359157292a359c3a486db01e2101406340f1880a276a075c003238a14c2074c0e901ea03ac16480f081eb03a407a8585115903d607480f501e303c49e287f308ee11240ae40f5858e0a7a078c2731a5a03ae2c28e0481d3000c05180e91a5a2052074c6ab0bda03a41398cbf0b0a186a074c003102a028e05189e4818f2ebc0198a3e816b291c0198bb68147016c55c40218042028a053c0951095029600183a2812303c4048409d82e61ff430283692469024600189e08117000c1ce408981d6177410b859504a9020e2bf8587059a09dc8d786e480e313442c6404f933648bc4d24045945a1c2a019c07b24cd00a64f289c70e76264a010c083010a2bca00fc4bf0f350056264823c80270a8410240118992125a002d3ed047201e2001c0a7014a) (q (ReplayFast.packedGroup 6 0xa7c35580150b0a0a546be85ad1a26171c165839104e6006c12b855507c21894201800106ce00e40ec83a68073003c14f86ab002a161414a8d7d07a21012013c0010b0a07641b3401b801e0a7c3558585052a35f42e383c5000212942ab83cb086232b200ac00f002a1614000829f053a139c66f821d0472093c81383f507da32d492186ff0e4a219471d8007206100562c28001204e003c1fa801b03b2038c00a827307f601741ea401b8b0a000481383f5097e17ec2b483270056076499f848a802b0e442c28001204e0fd40ec801501c6009a00ac0010b0a409c00784a907ea07641c585fb0ad20f341e583ed28d236044bf8cb5043a007c00a84d9077e42a2007c001001e4fd400d83cd028d006e1f380b0801f026c0008041001e076c08380e300360f2c013d0c71d020da4872401b996a187c07d400f808200041ee82d71f1e075426d40099c4a38ac1b08e2080030024000803880130004004800f00e6026a007c0010136003c00083870716006c07194f7004234b493c82748037003c1c3800129c207dc01089748013000404d800f070e002400d8001079601ac30f82c08037000400783870716006c61e806b13120dec1e585610c3e0424152401b801e0e1c004c38b0002002461e89888013003c0008c3d01c60deca304001801e0dd42c280470bf60dec004821d0002009c6a985610ac6172c00881a30aba1bfc88e82391142213c248858f00a20efc00d8e9d06e2518200dc585001e0e1c023837b004e354c1ba80090002172c2b18011043a068c37f911d047217ec2ae838b003617ac4508561109e12442c78051077e07dc149897512b22612028c9271a0e404a013c00f0b0a0e2c1c38273004e24f40fb888f04ba006a013c0470012003c1c58273070e0b1400186cd003617ac1a98815018d006e023858500121aac12386188013161402386ab00a20a5400483cb1af9002602386ab0b0a003c2ac82950bda01d43728625070e008402881f706fe0dec1c58027001202a40b5801b03120b2403c8083282616b4474856100fe0dc418b8881059d020e007838706bd01e61af947d06763782013c00f0ab2011c35586e50b0a0dec013807880a30a54007858506f60e1c02840798a76095c69c407386760cc41d883de808f003c1bd838b070e0a740109463071609cc1c38047278a013c02f836a809f01840f3404780c201740c3401b833a0622007c58500e6003c02381f700360b1416183470b0e0e440c4804f12b200240df825d02ae089415c40738b0a003c00d82c505860d1c04185410872003c00d82c30672011c1228247047207dc1628273043a0d1c1c8838f08c609749fc80e5038e36fca738f99111e0c1c81180070a6a01a4124807900e6257c8cb81df0bf60b646024079867204ec3f98a4b055606c2039c273249a05a43b987690e961e7416e8923061248e41498b5c801f011c36286af001e0a74039802d890a00b2039c0470036091c2c286c5001e0a74ac3875103ee06fc1a382730586256407183f3165607ac15286ef0e921dc492680b31415003e2c2804700360b0c0fb86c50d5e08e41498021160a354c007807900e6256405e400f84ba24341ac800f002e1c7c18040bd81c614c459582a500ba10040fa4073808e006c2c281f704722c1436280211aa615048038485071e098c039816b093a085c18040b381c61cc40e640478b0a02f4a708585008e02f41c881f700360b14161809b068e06940df8b1b04da30f4074895f05060c24059951900f612bc52540bd80360b141618047068e020e1c8804f81c6013c0418a11154a044455e40478136161400d8347060e02f40d280f7008e00840fb82c3029e066c1de85070381053e2fd805d0541011e02380bc81ef02f42c2801b01d214c40fb82c304da30f420e89750622008403d834c817b1614a7080e30d8a006c10e82c3017a0f2c30f8531072e0a9414681c3014502f6196814f017a187c1ca8530817b261c1e2800f10b900e6020809a8037161401c801b017a03dc0e1802081ef006c07b80bd007207dc4ba94e101c60fcc0e1c3e5077902f62c281c2810748bc50385fd155500e62c2801b010600e2023c1f7037d00e62c280470cfa19d400d8391007207dc07b830700d6066c05e94e119b206fc133894b05960ff410d40bd81c60fec152807b0179066e2b48e471c9e075c70440f78036026a023c0390b0e0e3c61c81570a8210a448840398b0a45fc00d803901365384023808301c60acc1f94047872207dc15e808300d6538404d80470772187a023c783008e145c22c83b505f60d9201cc01b007207dc15d82bd037e066c07b8391038603a415a41c38036020a07bc1f7037e0aec36281c300a3354c010403980721b1407b801b03ee227201cc0f700360e4402881f7037e00840d0803881ef006c07b839103ee070e0c2917f19b2316c76880b881ef03a461e81f701ee016c141401b838609cc14f82950d5617b461c890d06b2003c00d832901ce4b3493e8459286216bc362822b05fe18946be85ad07a22564222840392c22f04071893086530a7c35582950bda24341ac801b1872070c19486e51a6245542c085411b5a0b2a194c29f0d560a542f6890d0aae095c2be840280e70d645f38017003601cc541816a844b01cc0b541c383ee09740e1890d0d560a7a0e1c1f706b2) (ReplayFast.packedGroup 6 0x1461788538808f1cc42a287f9092500ce100803300a21a84a95808280671d2436d8083008e0d7c05d803f00f228ac01980a280f30d7c05d87470f96014402380a51c4601e2052c0512452020a051c385167d01e61c28a2080a3011c04180bb007e0144054921505d21d22023c35f01760e1405d803f008e030c59f404781fa011c051854501c9011e04186510d2e020c0be80bb01fa15e407d82e10e921cfc3a28781057a02941bb804708aa02ec8ab80f30ce60e6403c40fd8176020c965843901fa016c03240fd810605f429240e58106028c0be857902322c7c2818a78818702ec01f805101062bfc40c857904e609e40d08b16810702ec061820102f2020c01f8207259a14840c140c3845208042bc808326ca123c0fd80bb02f200fc1038083070a37140c640bb81ca02ec06181828177080405d80fd01ca02ec90b82070b5e212409140c381ca0af410580e5017608040c082c9040e030c07bc62b0a71039607b8439017604240728127087e28942d782a9075a2cba072c10901ee10e408582a901c9042e07b80bb088e0fba084c201017603f69e0857881ef02ec8d8820081db46bc04a952281cb0b241d68a1e8187030c10040e180f61062061c0bb018603dc4128064818703842bc80bb018616bc93e805101ca2052061c0bb008e10ec06140e1a78202ea061c1090512019205dc1b303f10126342943a807f00fc2e785c7059a012203ac04306e24f4a024c03f0b8e173c14f803f00d60ee422d83b6807f116c354865f0c620b1498b91cb118e12240a8803f259e012400a403f88b61aa4244815302a200fc1c2865f0c5e18c416282bf262e472c463845f03160a7c03a80bb07f20c6ca4481c481772d541c1835b108603741eb40758936236c27a820910860e0a01fc45b0d52197c3178631058a231c0258355017609840618041067a0bec1a48305053e053c58a80fd0b762c442bc402382ca3d6a010c023175a04cc03a80e1147200842968aee8043008c5d6813300ea00845d280e114724a8c3cf8767089602c4006828b00f60dcc5b783470c7e0adc4a58027007e51cc1178e9281c301d40108023175a2e941ae86630f3e1f1422382bd0e6e2dba011c021174a0b2451c82bf00ea1a7c099883916dd00860998075032e2dbc0108a3905162eb416280211472065c1008b6f026601ec0b8810b05a203cc5cb80ed01b204bc375829b010a0432010c11b0e7a065c03a845f001a0b0c0798b9701da046c22a9161026605dc0c2810b16de0b44070938d025a47f433a8673004210d41a3802306a20ebc5c7412d84022d8458a82990509042e099810b021b2e3c1c2805d1709042e03a819716de043451c845f175a1a4c0068455021604cc1ba854f025a19cc21a83470f8e48220cbc2bf00ea00345d68133057a28e4174817100f61f3c1d2857302220e145c74195861e3bd20c5ce93007105a6032854f0d26079c503808502e201ec36e40018002083a0abc0010711053e00081bc822700040894091800202420a3c001065d01960008064828b00047df413b800214ca09ac001070104b6000833682230004344410980023f52081c0011e4103ee0008f3281f3000408140f7800235c2074c0010cf10396000876c818f00040db40bd800251b2059c001042502c600086b08153000451340a580022c62051c0011675026e0008196811700040ca40838002062a03fc001146d01e60008b4280eb00045d4407380020512028c00116ad012e000808a808f00045a44039800207f2018c0010149009e000812c8043005c2d4831e803f28443f98a06803708542698f92802b171c345400f980a07641534001801e006c10e8273004e0e4401c80010586028a000c0390036008401383910b0a0e2c2fd821d002a00042b485cb12fe0d2c14b837d085e00c4731801e8073006c00780210b0a172c69c803903ee0fc2013c01b0042172c01380210b0a006c0fb800f1a720fc401c40278042009c2bf8387002a161400d82c503ee003c17886ab04e6000402395890c322f044b085d50bce17a434b881527f2074417081cf157a128c3a0855305ee2a62023c0210b96006a013c00f004200542c282730002009c000801b001e008414986c509de00e2013c98507aa562402881348043006c00781f7053a008411c880c8043005401386af22ae003c14e81f70b0a011c9ea8391062200841a6807b085d011e013801500720e441584039802a1614000810512b2539c6df83bf079a0f2c16b83690bc23c9c6918d051d69009e00a80270506016c3c14027801e0a7400d92910576001200dc1f70002009c3f6801b004e003c14f86ab002a161414a8d7d078244c4023838b090a00840258d4c8037003c14a829f0bda1aac00d85851afa171c1c8857f22aa00e415e8462807300043f68027801e0a5414f85ed0d56006c23885851afa17ec00083d121f201cc19383cb04ae135401c8367074e009c44a4073801e0a5414f86ab0b0a35f40108051802a161400080728037003c14f86ab002a161414a8d7d0b8e000468982cb003601441a9804701f201ce19d83dc80a3003c14f86ab0b0a0a546be85c722ae0b2a023c0150b0a000408289848037003c14f86ab002a161414a8d7d0b8e344c2d685ed04e600041c8801b071e189408284028037003c14f86ab0b0a0a546be83cb001e)))) (q (q (ReplayFast.packedGroup 6 0x22c34f80d905cd00be004802f008e0b24496804f002e022c0ae93ff058a1e7c01986ed0b5e0e6c08e402f80b200bc02d805502b901660278009005e016c178812b057a0784315853901150156095808b2266013e00480170271011e0178009009e0154023805905e2102c02d8cf5035d011e004802f008e016602d8138808f015400482f1009e011c0178503051e016c34d937d02de540c09f4055805e016c099404f80aa00ba023c047011601740484047805e011c099805f1709011e0048163001202f4178896f02221204a5f87a10cd61f8c4ad80471a590026004802f008e016c0d54047805e017c02740218072055c0a7892b071a0c52006d1971fc500261c2802f00aa00fc017806d007e0084004800d005e151463d87cf002e06bc043811c802f016c017400d975a00345cf8b8f0d26108a004c6ad0042005c00482fb079600e41c284850686059c0444009870a4b34010803f0012011c03d808b025606bc02c811c808f01fc51d8a3100b228ca004c03f259a00240ae807f147628c419c83a480131ab401092cd002e020c3a6802f090a02142f683e91afa059c967803300124f0c023803903da24ac0b5846501ba09dc0924085890a1ab43a68085007200240f7887b083e147c25182770476104a004c0090396346a042c74d200e0d5c1aa815f012600e2041c6ad007e16b41e785cb010a00cc242804782ce0364489401781061ab40109533070a054c01c80170fda541c61c81f308d6182c71c4017807254cc0a98385259a1ab4010832706860cf417d890f008e0d5ca9281f3002e24ca023c039007e3cac0178047011216b42e583d1010a00cc46683a704e6066406c827c8113243c16a8d390a79021603f8a3b146207945194083804200bc2f586ad070a30e405380832b0e02149488806810b0cf40824083814e00e41a088570a32147c2f586ad252254ecad48e5b052a0584409826f285250bc14340818a3e09bc18c853c80fb076469a40478fda01041b34021805e015401f802f00da0084017805b008e0e140d7404782ba11342a286930a9e15d43e787c90de21dc43e292db03c20adc4a58033254a0524228922b023d008622a88f30ce64e7c9658021007e00bca1880f30586011c036c05b0255011e01780470a8a015602d808a808f00cc2d982ef053e00fc023907509f20f1471c94e0808f00cc177829f0b6641d48f69070805f01940178055154a00fc55580e3008e151416185fb053e0b3422e906c808f038c02a8aa5007e2aac032802f03ce281c1458a93056e011c0194067858600ca02ac065005e015415e82b7057e281c0198aab0b6622f202aca9300ca079c0bf8055059203dc55540559526019402a81e6805f079c0bb806500da2a940338aab005e03dc549406d80ca019c55581e7005e2a4c1458a07259a14c2033c02f1526079c032803f154a0b2402ac69f1072281a017c531005e01542d78aaa80ab079c0bb80650d26015455280e3233213b42a2879f0cd211e202ac53106d600bc35688f300a900be0178aa280b3020c711402f80b22a9401782bd140d00be0f3817700ca038c8cc879f0dda1a7c08780e1026203fc0a58101005e01aa02cc1e700ca05dc298803f259a2aac50382a50d2615140e44055870a05a454f402f86d6079c0bd869f08ee00bc02a840b12c214c42f5805900ce038c6ee406788ee25840f38273010a2a7ca81829501c60b140a38dc280b3079c34f86690aa2153c5348a9f286e0c4c1da8d2b15460d1c07183930835015601781e700ba0dac02a805910fe220c0bd82730d3e11dc96a8067066a08640408a9f00da00cc14a80d52a061afc35b8aa10f761d7403e83eb26760c3426e859280fb19ac2ef94bf036a48b2036c0670a62079c96187a30f961e84399879d04e61a7c96a817b05262a1c03680d3015a281c12a82c70cd601f2033c1e7005e09cc34f92d506d6015402c887f110605ec23b85fb053a0cd410c83ab01022a7ca818aa10bb21dfc1f580af0fad00be0f3809f06d6015402c887f110605ec139869f00ce4b0c96a879d0f461ea401787390f9613e432385730b260eac33785490a62090c23a851f0a3202ac13b825108e62a4c5148aa280cf079c04f836b02f61a7c23b840b12c214c42f580670112540c93e9291153e2a8c181917706f213e421e951f1555022623b836b00ce05ec14a82a5058e01f62768aaa80cf25842a78a9f2a060a5416182a4805f027c02e836b00aa016443f888302fe040496187a10f3a1e8c3d487330f9600bc335866f0a9e15341218a9f0156019c03686b72a061d74550830d07d500be08092c30f521e7404f805502fe01f405580d505f200cc5438293005e14c203ec10125861e8c3e5869f0aea1e84399879d013e01540bf806d005e14c42f6951f1f7900be43f88830bf60a7c10e802f05360b4403e406d80aa016443f888302fe09cc14e8a870bf60b4c072809f0536019c35f870f0f760224323806d0b250226169805500b245ec34f805d02fe030c2a880bb1bf6213404485350972063a061c06d0185039602a80590d3e01740bf8335063a020435f870f0f7601b4a5f80c38aea12e494384d70a1d01b6335854d00d902ee79892c2816b3bb42b78eee8153138c05a401b80363d6c1dd9074814b06e412b40a3849a08840194083810e1f3a03cc2c50065) (ReplayFast.packedGroup 6 0x1fc4138063044e001a038c1ed016209c40a681210c8101b61f18fb127563882032cfd31fea2194761405f9f32539c9d58dbe809f003c0ec903c800f001c6fa4035801e088404a8064804b3f5c9d5904c8037003c1fb80a906de02d2009c00f09c63622007c00f0b3e006c2688039063200d41e8804100e20f2c009801f00da30f2009c0c5120e03c415781f30f220b2a007c013006a006c0208039052a0964007803b018221d4a05829e801f004c01a829504b2006c0208025001e007a012c013006a0a5412c8033003601041188025003d004e01a803300360104009803b0072021c0f780c1012e0cfc07380bf027a1a0201ac01b04720874020802f8072078c016801f04da076483891971fb900b60048289003d00660f784eb2aaa387400c842a801b0764006402583b2017a00dc01b047e00b414a802d04b600e400d802f005a006c2738025005a006c11f803904b23a4c06086830c2e1b942af803504de0844165803f004d00d6016803904b23a4c0254025805a006c273801b047e00b4139803301a207fc00486ef0e8a1cb411a85ad0072096474980251af900be11e819c805b006c11f8009005e44142b89293094e127c15f8035009e00b442f404f90f6021a01ac0330742187c01a80290006022c027402f8072002400d823f00660304017807b005a03a4014938d279e0afc04481ed03de024c1cf408982b6007a03dc02f0072006c11f80f90a464e349e781a1011a0af43a981ed03121a02017c039003608fc060807b018a0f248988089010e06ec1cf814f1c7200bc0584089803608fc03d83c92262167c9e7937f055e0f3c21982bd018a16b40198c150072078c004802b01a207fc3908d530122000c350808903da07bc340816d05c61d14396887104690226a70819f19ae282455886ff0faa181203dc039003608fc060861f0112021c0f681ef03760e7c1328267033a01ec15682bf01271a0424380b08113006c11f80350066002430f8029009e00e404381ed03de0994133819d01120afc001808b8b6603aa044ca8f059624641e94087a9c2007a03dca8f29120b2c1e98e8b123100d60198fb7045a037a017c61f014a0f2489888028037006c0178241053e00bc00d8857006a0d148c0818b0072167c12086130c1a01ec4398c6718e2006441e832480f7006c0178857006a0d148c0818b0072184c42b80c50482243c665807a806b00bc00d8241053e00bc00d8241052a00bc00d825903161834309803910ae0314120890f1996160416580a10d8900be00d8095048200cc004801f04da00d401740819e6a009a01ac27f03b20dbc838401b806a006c11c803301120c9c040803919ae072c11180868113006c01a82390066020400f81cb010e1d6463e40879be608c4716836f1f990206041801b006a08e466b81d90396020400788611d71020e030801e806b006c00f8239006607640e58039032a088c01a4081819a0f6201acfb304623aca00dc035042a081400d8231022a0dbc7294035898e007c01a87070eae020403093008103463c779407f8462208203dc2cb0166521a032c21f1229003684d800d1cbd0176000926280ab5424377401f80f60154966805d001205e400f806522be1d24040807f142d0206004817900ca038c292407f81c61cc202ec01f00ba07a403280090a4e05ca02ec055259a01ea02ac05d00aa017400f8173001214c4146807b02f201946e2838503990176032807b001214c4040805d003e0e1415e807f15fe2b0a03fc00900ca51743a187c501c62bfc2a288c9152d0176032800900ba007c55c8179028a01fa040c06500ba007c134801f001201ec298806501022bfc0ba4081801201ec298808124520192040c32b00c901ee040807b006600240bc808304e60a342988031010b00b493c408380ca038c8cc87a90e9651e40044081801205e400f8065020601fc56b407b801205e400f806501c601ec081856b15ad01ee1d18008803f00fc16280330592002414080650d42038c00f8137028601ec0c3407f81c615aa02fcea703963ae2016c0950a32255c1a08039005a54ec72d878e805b00e41a0804100be00b406483b6805b02544ab80ed0a3e0094094853d005a009a02fc07f0082025469580991d260e1402f82c5058602042f6826b01920bac23187110c7609ba040c2c3056e025428c80412aaa4f7c0c4816b19061094065405f8082017c04a851900660fdc05a8083001217b41358cef06da48ba03fc041012a255c076805f018201fc11f808101323a4c1c2839f0d4a0214132819d05960844137834f2005021602f823f0a32020eaaa93df08a5020601380250342036a03fc0b7010200942d1405f80be0adc16180390082025402f80a3058a0d0403f81a119f901fe0138c571a55017e019809500da017a039c545000501b6083821a80bf0e7403540598a060a8a02ac001034d010e02180751b963da2028cf410339013e729907506de413a000c00900c214c4000832304a60002023c07302b206b4176919880270854009402f83aa0ea200bc34321d643a478780391f0a078c7418ff30462465a004c017005e013c00483ff027d0026023804f005e014408e84090356015409580090bd6022c87b831305e23b2c0d7405180aa04ac02780090c5201440454055809e011c164801702ba0b1401985af023a)) (q (ReplayFast.packedGroup 6 0x6a004c009242e0272003c00b001213e41398055003e001400c81a50316012a002c00d008200140168006800b00140068041002605040074013801a0024002802101a2215c13986ef0e8a1cb400b81ff0026183c28c851f002a19fc0ab83631a7e0f0c02482f32015005628f85190c1e083423a82772015004e2738005801a215c02080150a3e14640028013007a34fc12c83d91a9e008ca144015911a00160048005001a215c020801f0c2e183c13984f90dde1d143898019034a062c19983db08a230e400a4005801a215c14e801f008203a4063800904e613e437787450e2600640d2818b000a009c1ec83db08a2210c00a4005800a00ca003c0070325008e6e7803880430914019401d800e3d6200dc0071eb5006600381dc802f001c1194011801209fc00f400d801a002c16482c5007e190c1018007125a002c0048039059a007c16e81e31eb23d6c79b8e090e9212e429a87bf0f4a151c281837123320b7a006c00d0022001c0058009003e09b413f8d608023004400680070016187c1e280090072007c0f1826d04fe30f47ac8f5b1e6e3d4c9d5833d0e323d443b08d4a8023003401c80070016078c00480291eb23d6c79b806b1c124eac38c876106de3d3c19e8f511a963d4c1e387fa801f001c03a8290801b00cc005808500660034125800700161fea006c007001204ec16180390016055429894e104da0ce417187490f4a003411f800f08fa06ec008805b008d004600381550a62538489e8e39007630f400493f9078e0f34466801d067a008c1908044801f001c7ef81e30fba44247ac8f5b1e6e3d7479f8f510b22169a006c0070ff5002e006803100224b34005800d0061002e008800b043a00fc16586ad00720a546c0890f0dca332c2e48062801b003400780271e6a00560038d1a801f003c005821d0de5003600683d1002d0036007801707961e449cd800d05f6002c10e82c905ca005401c4017802e0036007800b043a00e414f829503c617b412c825f00a2003430980768027001c0c8806f06de209a007c0070026003c00f94e71b7e0dbca6b83cb002f00e4749800b043a36040134015921e07ca009c00f12b2007a007c00b001e004c003800902ae034410e82730dde1d143968237046616b40ff829f1a720a546c0893b1db1003e003800b043a09cc00486ef0e8a1cb400883ad00260344119823703fe16b469c886d017e00ec007401380160874008803903c60a5412c85ed001a184c2e48020801b08746c0800c80232234005400f800e16b4021400da07a001c0c8882705ea4eac38c876106de01bc19e8f7326760dd4013400b803e00cc122800b001a004c003836f1d3604047b1400b84e6002416282450016003400983710fe6035c02d85450135002e13982c300121bbc3a28713058a091c12282390016004c041809d001a06a4048400ba1f209cc19e8385001a002c009836906e200540079007090a004200ac0071d3e04047ba4013800e3e1c0808ea88023001c0e98371001e120c2a081f12842223a007c0071f060404752400b800e3f7c7c78f3b00d2002a006c0071be20404709400b800e07747c88f4b1d4e3cec13d8f70800f002c003800d0082025400d400d803e001c00581d9002600d41e883cf0765002e00f800b0082025401c81e30056131c0d186ff0e2a00340419262801b001c0ea80251c89002e0178007800e00cc12290f9048e002c02084c703461bfc38a803903c6007c0068e93001e498c193804a801f072c036400d801600340038033052609140208019007100360038033048a002c020801f048e43e426381a30dfe1c5401e82c30072078c15b82c5000203a40639263039601b40f6829d037601c40748041026a4a441ec82db0099002e01c81e3000e00cc12290f9048e007c00881a30dfe1c5402f800b001a003c14991091aa6498a007c03903c60174006400b800e00cc1618039003e078c12290f9048e00440d186ff0e2a017c383878d0e4a44741398009058a003c1499109010601ec04181d900be069400486ef0e8a1ccc005801701de0054013837500ae04041858efc802b005c2fd8477081d003e01c801f03c6001c01982730586002437787470f960b14000800f0122000c2a2852718f6291a007c01f0066091487c82470022068c37f8715053a093c39281d90017003c00b805300ca4eac0054007843a003c01c8007002a139c14a860f0c2e00dc0a0805123fa097c03f4037802a001c27386170c1e087414a80390012003c01b803f0596013c4958277010601ee04880030a4e0272027ce93287609dc02540378c2e183c10e82950072062403f912903da055c495871b04c2044a00ac007003e005401b83cf00f900de00a821d000e007c00784e71b0234e4a0584e5011e01f200ac21d000e00e4007803b07a2139c14a83cd017e34e4a0585ed002a21b411e805104be07ca003c03710ae001a01bc01f009e021c66f807b057a041401b8081006100de2e380b9006d01ee0278cdf0c1a184c2e3821d052a172403d4087843a007c02784d1052a337c2e386130c1a01ec04383cb2595021e00f821d009e134414a8cdf0b8e184c306807b0072003c018807700ff3a4c0134077878a13440f68157029e06ec12f883103a20bf4486811700ee033a03dc039001e0b2c010943b00c746941c64007801e) (q (ReplayFast.packedGroup 1 0x440308091003600c401f80728003007c0028007000600044c580910a46007c02c801c800701e4003800500ce020c0488003001203d40d08b5b0a8a) (ReplayFast.packedGroup 0 0x1400f80070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32705 : (runProg 6 (evenMask 217) (s32705,get4 s32705 0) p32705).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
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
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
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
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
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
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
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
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6317 := (m.poolC false [20, 36] [30] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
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
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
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
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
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
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h4 h12 h38 h76 h84 h86 h88 h94 h96 h102 h104 h106 h108
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u82 := (R u94 (R u88 (R u86 Z1113 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32705 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3882,(R Z7576 u118 118),(R u1 Z5 1)⟩,⟨Z1236,(R Z5058 u84 84),Z1236,Z1236⟩,⟨Z2250,Z5864,Z2250,Z2250⟩,⟨Z3087,(R (R Z6899 u70 70) u118 118),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4210 u84 84) u96 96),Z7742,(R u15 Z302 15)⟩,⟨(R u12 Z1406 12),(R Z5232 u84 84),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R Z2479 u40 40),Z6132,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3255 127),(R (R Z7027 u70 70) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u12 (R u4 Z580 4) 12),(R Z4470 u96 96),(R u12 (R u4 Z580 4) 12),(R u12 (R u4 Z580 4) 12)⟩,⟨(R Z1761 u102 102),Z5487,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2664,Z6290,Z2664,Z2664⟩,⟨Z3489,(R Z7147 u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z768 15),Z4720,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 Z2009 104),(R Z5713 u96 96),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u104 Z2902 104),Z6568,(R u104 Z2902 104),(R u104 Z2902 104)⟩,⟨Z3719,(R Z7280 u82 82),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4002,Z7608,(R u65 Z32 65)⟩,⟨Z1291,Z5107,Z1291,Z1291⟩,⟨Z2328,(R (R Z6035 u70 70) u82 82),Z2328,Z2328⟩,⟨(R Z3122 u108 108),(R Z6922 u70 70),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u4 Z364 4),(R Z4244 u84 84),Z7770,(R u4 Z364 4)⟩,⟨Z1447,(R (R Z5262 u84 84) u96 96),Z1447,Z1447⟩,⟨(R u113 Z2528 113),(R Z6163 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3273 63),(R Z7047 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4536 u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1814,(R Z5537 u96 96),Z1814,Z1814⟩,⟨Z2690,Z6411,Z2690,Z2690⟩,⟨Z3540,(R Z7175 u82 82),Z3540,Z3540⟩⟩,⟨⟨Z888,(R Z4778 u84 84),Z888,Z888⟩,⟨(R u104 Z2081 104),(R Z5746 u96 96),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u113 Z2952 113),(R Z6612 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3760,Z7333,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4044,Z7643,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u94 Z1321 94),Z5152,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨(R u38 Z2356 38),(R Z6072 u70 70),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3175,(R (R Z6969 u70 70) u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z440 65),Z4352,(R Z7803 u108 108),(R u65 Z440 65)⟩,⟨(R u94 Z1536 94),(R Z5290 u84 84),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2546 49),(R Z6202 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3326,(R Z7074 u85 85),Z3326,Z3326⟩⟩,⟨⟨(R u94 Z716 94),Z4586,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u104 Z1850 104),Z5573,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u38 Z2761 38),Z6464,(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3614,(R Z7217 u82 82),Z3614,Z3614⟩⟩,⟨⟨(R Z965 u84 84),Z4825,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u106 Z2168 106),Z5777,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u106 Z2994 106),(R Z6675 u108 108),(R u106 Z2994 106),(R u106 Z2994 106)⟩,⟨Z3813,(R Z7389 u108 108),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z161 4) 12),Z4170,(R Z7676 u118 118),(R u12 (R u4 Z161 4) 12)⟩,⟨Z1376,Z5189,Z1376,Z1376⟩,⟨(R u106 Z2393 106),(R Z6100 u70 70),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3232 63),(R (R Z6999 u70 70) u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u106 Z503 106),Z4408,(R Z7840 u118 118),(R u106 Z503 106)⟩,⟨(R Z1629 u30 30),Z5427,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2609 49),(R Z6230 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3412,Z7112,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z751 79),Z4686,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1930 38),(R Z5606 u96 96),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u127 Z2849 127),Z6546,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3649,(R Z7249 u82 82),Z3649,Z3649⟩⟩,⟨⟨(R Z1048 u22 22),Z4865,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2193,Z5829,Z2193,Z2193⟩,⟨(R u63 Z3036 63),(R Z6702 u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩,⟨Z3859,(R Z7445 u85 85),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3919,(R Z7592 u108 108),(R u1 Z16 1)⟩,⟨Z1260,(R Z5063 u84 84),Z1260,Z1260⟩,⟨(R u12 Z2260 12),Z5870,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3096,(R (R Z6905 u70 70) u82 82),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z318 15),(R Z4215 u84 84),(R Z7746 u118 118),(R u15 Z318 15)⟩,⟨(R u12 Z1411 12),(R Z5237 u84 84),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨(R Z2503 u108 108),Z6139,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3259 127),(R Z7031 u70 70),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u12 Z588 12),Z4498,(R u12 Z588 12),(R u12 Z588 12)⟩,⟨Z1786,Z5502,Z1786,Z1786⟩,⟨Z2668,(R Z6311 u85 85),Z2668,Z2668⟩,⟨Z3496,Z7151,Z3496,Z3496⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z4730,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u104 Z2063 104),(R Z5726 u96 96),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z2912,(R Z6584 u108 108),Z2912,Z2912⟩,⟨Z3726,(R (R Z7286 u82 82) u108 108),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4012,Z7619,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1298,Z5113,Z1298,Z1298⟩,⟨Z2338,(R Z6050 u70 70),Z2338,Z2338⟩,⟨(R u63 Z3127 63),(R Z6929 u70 70),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z406,(R Z4252 u84 84),(R Z7782 u108 108),Z406⟩,⟨(R Z1470 u30 30),(R (R Z5266 u84 84) u96 96),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2532 113),(R Z6172 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3293 127),(R (R Z7051 u82 82) u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z676,(R Z4544 u96 96),Z676,Z676⟩,⟨Z1820,(R Z5541 u96 96),Z1820,Z1820⟩,⟨(R Z2697 u84 84),Z6428,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3560,(R Z7182 u82 82),Z3560,Z3560⟩⟩,⟨⟨Z923,(R Z4782 u84 84),Z923,Z923⟩,⟨Z2099,(R Z5750 u96 96),Z2099,Z2099⟩,⟨(R u113 Z2958 113),(R Z6624 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3764,(R Z7341 u118 118),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4130,Z7648,(R u65 Z126 65)⟩,⟨Z1330,Z5156,Z1330,Z1330⟩,⟨(R u38 Z2363 38),(R (R Z6082 u70 70) u108 108),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3194,(R Z6974 u70 70),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z449 65),Z4362,(R Z7809 u108 108),(R u65 Z449 65)⟩,⟨(R u94 (R u86 Z1546 86) 94),(R Z5301 u84 84),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u49 Z2550 49),(R Z6211 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3352,Z7097,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z732 15),Z4634,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z1873 38),Z5578,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2806,(R Z6476 u108 108),Z2806,Z2806⟩,⟨Z3618,(R (R Z7222 u82 82) u108 108),Z3618,Z3618⟩⟩,⟨⟨Z972,(R Z4849 u96 96),Z972,Z972⟩,⟨(R u106 Z2172 106),Z5782,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u106 Z3005 106),(R Z6680 u108 108),(R u106 Z3005 106),(R u106 Z3005 106)⟩,⟨Z3827,(R Z7395 u118 118),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4178,(R Z7681 u108 108),(R u1 Z200 1)⟩,⟨Z1387,(R (R Z5211 u84 84) u96 96),Z1387,Z1387⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6106,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3238 63),(R Z7005 u70 70),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z512,(R Z4426 u96 96),(R (R Z7846 u108 108) u118 118),Z512⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5456 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2623 113),Z6246,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3437,(R Z7116 u118 118),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z755 79),Z4694,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u38 Z1934 38),(R Z5653 u96 96),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2859,(R Z6551 u108 108),Z2859,Z2859⟩,⟨Z3680,(R (R Z7255 u82 82) u118 118),Z3680,Z3680⟩⟩,⟨⟨(R Z1153 u24 24),Z4879,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2212,Z5834,Z2212,Z2212⟩,⟨(R u127 Z3049 127),Z6707,(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3863,(R (R Z7463 u85 85) u108 108),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3978,Z7597,(R u65 Z21 65)⟩,⟨Z1274,(R Z5069 u84 84),Z1274,Z1274⟩,⟨Z2295,Z5902,Z2295,Z2295⟩,⟨Z3108,(R (R Z6911 u70 70) u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z335 79),(R Z4230 u84 84),(R Z7760 u108 108),(R u79 Z335 79)⟩,⟨Z1416,(R Z5246 u84 84),Z1416,Z1416⟩,⟨(R u49 Z2515 49),Z6148,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3265 63),(R (R Z7036 u70 70) u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4508,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1791,(R Z5510 u96 96),Z1791,Z1791⟩,⟨Z2672,(R Z6319 u85 85),Z2672,Z2672⟩,⟨Z3506,(R (R Z7165 u108 108) u118 118),Z3506,Z3506⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4757 u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2073 104),(R Z5731 u96 96),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u49 Z2921 49),(R Z6595 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3735,(R Z7291 u82 82),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4028,(R (R Z7625 u108 108) u118 118),(R u1 Z41 1)⟩,⟨Z1308,(R Z5140 u96 96),Z1308,Z1308⟩,⟨Z2343,(R Z6056 u70 70),Z2343,Z2343⟩,⟨(R u127 Z3152 127),(R Z6959 u70 70),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z420 1),Z4322,(R Z7787 u108 108),(R u1 Z420 1)⟩,⟨(R u94 Z1483 94),(R Z5272 u84 84),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2537 113),(R Z6186 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R Z3316 u96 96),Z7056,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨Z693,(R Z4552 u96 96),Z693,Z693⟩,⟨(R u4 Z1827 4),Z5547,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u49 Z2705 49),Z6438,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3574,(R (R Z7186 u82 82) u118 118),Z3574,Z3574⟩⟩,⟨⟨Z935,Z4814,Z935,Z935⟩,⟨(R Z2107 u42 42),Z5763,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2972,(R Z6655 u108 108),Z2972,Z2972⟩,⟨Z3773,(R Z7360 u118 118),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4147 u96 96),(R Z7655 u108 108),(R u65 Z130 65)⟩,⟨Z1343,Z5180,Z1343,Z1343⟩,⟨(R u106 Z2375 106),(R Z6088 u70 70),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R Z3201 u30 30),(R (R Z6980 u70 70) u118 118),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z459,(R Z4378 u96 96),(R Z7813 u118 118),Z459⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5306 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2575 113),(R (R Z6216 u82 82) u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3372,(R Z7102 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z743 79),Z4644,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1912,Z5582,Z1912,Z1912⟩,⟨(R u63 Z2815 63),(R Z6488 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3633,(R Z7229 u82 82),Z3633,Z3633⟩⟩,⟨⟨Z979,(R Z4855 u96 96),Z979,Z979⟩,⟨(R u106 Z2182 106),Z5786,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u106 Z3011 106),(R Z6686 u108 108),(R u106 Z3011 106),(R u106 Z3011 106)⟩,⟨Z3832,(R Z7415 u85 85),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4186,(R Z7685 u118 118),(R u1 Z213 1)⟩,⟨Z1393,(R Z5218 u84 84),Z1393,Z1393⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6117,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3247 63),(R (R Z7011 u70 70) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4454,Z7850,(R u79 Z550 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5463 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2634 113),Z6260,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3456,Z7131,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z760 15),Z4704,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1944 38),(R Z5662 u96 96),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R Z2881 u24 24),Z6558,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3686,(R Z7262 u82 82),Z3686,Z3686⟩⟩,⟨⟨Z1174,Z4892,Z1174,Z1174⟩,⟨Z2235,Z5856,Z2235,Z2235⟩,⟨(R u127 Z3057 127),(R (R Z6884 u70 70) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z3873,(R Z7467 u85 85),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3990,Z7602,(R u65 Z25 65)⟩,⟨Z1286,(R Z5091 u96 96),Z1286,Z1286⟩,⟨Z2318,(R Z6030 u70 70),Z2318,Z2318⟩,⟨(R Z3118 u108 108),(R (R (R Z6915 u70 70) u82 82) u118 118),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4238 u84 84),(R Z7764 u118 118),(R u79 Z346 79)⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z5254 u84 84),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u49 Z2524 49),Z6155,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3269 63),(R Z7041 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4522 u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1808,Z5529,Z1808,Z1808⟩,⟨Z2681,(R Z6346 u85 85),Z2681,Z2681⟩,⟨Z3524,(R Z7170 u118 118),Z3524,Z3524⟩⟩,⟨⟨Z879,(R Z4770 u84 84),Z879,Z879⟩,⟨(R u104 (R Z2077 u102 102) 104),(R Z5742 u96 96),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u113 Z2940 113),Z6600,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3746,(R Z7304 u85 85),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4036,Z7629,(R u1 Z45 1)⟩,⟨(R u94 Z1315 94),(R Z5146 u96 96),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2348,(R Z6066 u70 70),Z2348,Z2348⟩,⟨(R u127 Z3163 127),(R Z6965 u70 70),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4340,Z7791,(R u1 Z426 1)⟩,⟨(R u94 Z1532 94),(R Z5276 u84 84),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u49 Z2542 49),(R Z6196 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3320,Z7065,Z3320,Z3320⟩⟩,⟨⟨(R u94 Z703 94),Z4574,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u4 Z1834 4),Z5562,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u113 Z2738 113),Z6454,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3589,(R (R Z7194 u82 82) u85 85),Z3589,Z3589⟩⟩,⟨⟨Z941,Z4821,Z941,Z941⟩,⟨(R u106 Z2115 106),Z5767,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z2989 u42 42),(R Z6667 u118 118),(R Z2989 u42 42),(R Z2989 u42 42)⟩,⟨Z3797,Z7371,Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z152 4) 12),Z4158,Z7663,(R u12 (R u4 Z152 4) 12)⟩,⟨Z1369,Z5184,Z1369,Z1369⟩,⟨(R u106 Z2381 106),(R (R Z6095 u70 70) u118 118),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u94 Z3216 94),(R Z6995 u70 70),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u12 Z471 12),Z4398,(R Z7817 u118 118),(R u12 Z471 12)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5310 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2597 49),(R Z6222 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3395,Z7106,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z747 79),Z4678,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1920 u102 102),Z5586,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2840 127),Z6535,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3641,(R Z7235 u82 82),Z3641,Z3641⟩⟩,⟨⟨(R u4 Z986 4),Z4860,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R (R u106 Z2186 106) u108 108),Z5824,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u63 Z3024 63),Z6692,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3849,(R Z7426 u85 85),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u38 Z256 38),(R Z4198 u84 84),(R Z7736 u108 108),(R u38 Z256 38)⟩,⟨(R u12 Z1400 12),(R Z5227 u84 84),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R Z2475 u40 40),Z6123,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3251 127),(R Z7015 u70 70),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4462,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1736 u42 42),Z5470,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2647,Z6278,Z2647,Z2647⟩,⟨Z3464,Z7136,Z3464,Z3464⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),Z4712,(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨(R Z2002 u40 40),Z5703,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6563 u118 118),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3703,(R Z7269 u82 82),Z3703,Z3703⟩⟩,⟨⟨(R u88 Z1218 88),Z4899,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2240 u108 108),Z5860,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3068,(R Z6891 u70 70),Z3068,Z3068⟩,⟨Z3878,Z7569,Z3878,Z3878⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3884,Z7588,(R u1 Z9 1)⟩,⟨Z1247,(R Z5059 u84 84),Z1247,Z1247⟩,⟨(R u12 Z2251 12),Z5865,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3091,(R Z6900 u70 70),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4211 u84 84) u96 96),(R Z7743 u108 108),(R u15 Z308 15)⟩,⟨Z1407,(R Z5233 u84 84),Z1407,Z1407⟩,⟨(R u104 Z2494 104),Z6134,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3256 127),(R (R Z7028 u70 70) u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u12 Z581 12),(R Z4472 u96 96),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1765,Z5495,Z1765,Z1765⟩,⟨Z2665,Z6291,Z2665,Z2665⟩,⟨Z3491,Z7148,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z786 79),Z4722,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2029,(R Z5714 u96 96),Z2029,Z2029⟩,⟨(R u88 Z2903 88),Z6572,(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3721,(R (R Z7283 u82 82) u108 108),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4006 u96 96),Z7609,(R u65 Z34 65)⟩,⟨Z1292,Z5110,Z1292,Z1292⟩,⟨Z2329,(R (R Z6036 u70 70) u82 82),Z2329,Z2329⟩,⟨(R Z3123 u108 108),(R Z6923 u70 70),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4246 u84 84),Z7772,(R (R Z377 u24 24) u40 40)⟩,⟨Z1464,(R (R Z5263 u84 84) u96 96),Z1464,Z1464⟩,⟨(R u113 Z2529 113),(R Z6164 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3274 63),(R (R Z7048 u82 82) u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4538 u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1815,(R Z5538 u96 96),Z1815,Z1815⟩,⟨Z2694,Z6412,Z2694,Z2694⟩,⟨Z3542,(R Z7176 u82 82),Z3542,Z3542⟩⟩,⟨⟨(R Z889 u22 22),(R Z4779 u84 84),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u104 (R Z2082 u102 102) 104),(R Z5747 u96 96),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u113 Z2953 113),Z6615,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3761,(R Z7338 u108 108),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4046,Z7644,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1324,Z5153,Z1324,Z1324⟩,⟨(R u38 Z2357 38),(R Z6078 u70 70),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3177,(R Z6970 u70 70),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z441 65),Z4354,Z7805,(R u65 Z441 65)⟩,⟨(R u94 (R u86 Z1543 86) 94),(R Z5291 u84 84),(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨(R u49 Z2547 49),(R Z6203 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3327,(R Z7079 u85 85),Z3327,Z3327⟩⟩,⟨⟨(R Z719 u70 70),Z4626,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u104 Z1856 104),Z5574,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2764,Z6470,Z2764,Z2764⟩,⟨Z3615,(R Z7218 u82 82),Z3615,Z3615⟩⟩,⟨⟨(R Z966 u84 84),(R Z4827 u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u106 Z2169 106),Z5778,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u106 Z2997 106),(R Z6676 u108 108),(R u106 Z2997 106),(R u106 Z2997 106)⟩,⟨Z3817,(R Z7391 u108 108),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u4 Z164 4),Z4172,(R Z7678 u108 108),(R u4 Z164 4)⟩,⟨Z1377,Z5190,Z1377,Z1377⟩,⟨(R Z2398 u102 102),(R Z6102 u82 82),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3234 63),(R Z7000 u70 70),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u106 Z504 106),Z4418,(R Z7843 u108 108),(R u106 Z504 106)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5429,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2610 49),(R Z6231 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3417,(R Z7113 u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z752 79),Z4688,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 Z1931 38),(R Z5607 u96 96),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 Z2850 127),Z6547,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3651,(R (R Z7252 u82 82) u108 108),Z3651,Z3651⟩⟩,⟨⟨Z1129,Z4866,Z1129,Z1129⟩,⟨Z2197,Z5831,Z2197,Z2197⟩,⟨(R u63 Z3037 63),(R Z6703 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3860,(R Z7450 u85 85),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3923,Z7593,(R u1 Z18 1)⟩,⟨Z1261,(R Z5065 u84 84),Z1261,Z1261⟩,⟨(R u12 Z2261 12),Z5871,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3099,(R (R Z6907 u70 70) u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z320 15),(R Z4216 u84 84),Z7747,(R u15 Z320 15)⟩,⟨Z1412,(R Z5243 u84 84),Z1412,Z1412⟩,⟨(R u49 Z2509 49),Z6140,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3260 127),(R (R Z7032 u70 70) u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z618,Z4500,Z618,Z618⟩,⟨Z1787,Z5503,Z1787,Z1787⟩,⟨Z2669,(R Z6312 u85 85),Z2669,Z2669⟩,⟨Z3498,Z7159,Z3498,Z3498⟩⟩,⟨⟨Z811,Z4732,Z811,Z811⟩,⟨(R u104 Z2064 104),(R Z5728 u96 96),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u49 Z2914 49),Z6587,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3729,(R Z7287 u82 82),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4018,Z7620,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1302,Z5114,Z1302,Z1302⟩,⟨Z2339,(R Z6051 u70 70),Z2339,Z2339⟩,⟨(R u63 Z3128 63),(R (R Z6930 u70 70) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z411 1),Z4314,Z7783,(R u1 Z411 1)⟩,⟨(R Z1471 u30 30),(R (R Z5267 u84 84) u96 96),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2533 113),(R (R Z6174 u82 82) u85 85),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3295 127),(R Z7052 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z682,(R Z4546 u96 96),Z682,Z682⟩,⟨Z1821,Z5543,Z1821,Z1821⟩,⟨(R Z2698 u84 84),(R Z6430 u108 108),(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3564,(R (R Z7183 u82 82) u108 108),Z3564,Z3564⟩⟩,⟨⟨Z924,(R Z4783 u84 84),Z924,Z924⟩,⟨Z2102,(R Z5751 u96 96),Z2102,Z2102⟩,⟨Z2961,Z6627,Z2961,Z2961⟩,⟨Z3765,Z7354,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4138,Z7649,(R u65 Z127 65)⟩,⟨(R u94 Z1333 94),Z5168,(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2364,(R (R Z6083 u70 70) u108 108),Z2364,Z2364⟩,⟨Z3198,(R (R Z6977 u70 70) u108 108),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z450 65),Z4364,(R (R Z7810 u108 108) u118 118),(R u65 Z450 65)⟩,⟨(R (R u94 Z1549 94) u96 96),(R Z5302 u84 84),(R (R u94 Z1549 94) u96 96),(R (R u94 Z1549 94) u96 96)⟩,⟨(R u49 Z2551 49),(R Z6212 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3353,Z7098,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z735 15),Z4636,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1885,Z5579,Z1885,Z1885⟩,⟨(R u63 Z2808 63),Z6480,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3619,(R Z7224 u82 82),Z3619,Z3619⟩⟩,⟨⟨(R u4 Z973 4),(R Z4851 u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u106 Z2179 106),Z5783,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u106 Z3007 106),(R (R Z6682 u108 108) u118 118),(R u106 Z3007 106),(R u106 Z3007 106)⟩,⟨Z3829,Z7396,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4180,Z7682,(R u1 Z201 1)⟩,⟨Z1389,(R Z5212 u84 84),Z1389,Z1389⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6107,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3241 63),(R Z7006 u70 70),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R Z4428 u96 96),(R Z7847 u108 108),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5460 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2624 113),Z6254,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3451,Z7117,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z757 79),Z4696,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 Z1941 38),(R Z5659 u96 96),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2860,(R Z6552 u108 108),Z2860,Z2860⟩,⟨Z3682,(R Z7256 u82 82),Z3682,Z3682⟩⟩,⟨⟨(R Z1154 u24 24),Z4889,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2214,Z5853,Z2214,Z2214⟩,⟨(R u127 Z3050 127),(R Z6710 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z3864,(R Z7464 u85 85),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3980,Z7599,(R u65 Z22 65)⟩,⟨Z1282,(R Z5070 u84 84),Z1282,Z1282⟩,⟨Z2300,Z5915,Z2300,Z2300⟩,⟨Z3110,(R (R (R Z6912 u70 70) u82 82) u108 108),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z340 79),(R Z4232 u84 84),(R (R Z7761 u108 108) u118 118),(R u79 Z340 79)⟩,⟨Z1424,(R (R Z5247 u84 84) u96 96),Z1424,Z1424⟩,⟨(R u49 Z2516 49),(R Z6150 u108 108),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3266 63),(R Z7037 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4510,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1796,Z5518,Z1796,Z1796⟩,⟨Z2673,(R (R Z6330 u85 85) u108 108),Z2673,Z2673⟩,⟨Z3510,(R Z7166 u108 108),Z3510,Z3510⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4758,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2074 104),(R Z5739 u96 96),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u49 Z2927 49),(R Z6596 u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3738,(R (R Z7292 u82 82) u118 118),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4030,(R Z7626 u108 108),(R u1 Z42 1)⟩,⟨(R Z1309 u30 30),(R Z5143 u96 96),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨Z2344,(R Z6062 u70 70),Z2344,Z2344⟩,⟨(R u127 Z3153 127),(R Z6961 u70 70),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4326 u96 96),(R Z7788 u108 108),(R u1 Z421 1)⟩,⟨Z1492,(R Z5273 u84 84),Z1492,Z1492⟩,⟨(R u113 Z2538 113),(R Z6188 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3317,Z7058,Z3317,Z3317⟩⟩,⟨⟨(R Z694 u30 30),Z4560,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u4 Z1828 4),Z5548,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u49 Z2706 49),(R Z6442 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3575,(R Z7187 u82 82),Z3575,Z3575⟩⟩,⟨⟨Z936,(R Z4815 u96 96),Z936,Z936⟩,⟨(R Z2108 u42 42),Z5764,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2978,Z6659,Z2978,Z2978⟩,⟨Z3774,Z7361,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4148 u96 96),Z7657,(R Z139 u68 68)⟩,⟨Z1356,Z5181,Z1356,Z1356⟩,⟨Z2377,(R Z6090 u70 70),Z2377,Z2377⟩,⟨(R Z3203 u30 30),(R Z6981 u70 70),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u12 Z460 12),(R Z4380 u96 96),Z7814,(R u12 Z460 12)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5307 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6218 u82 82),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3375,Z7103,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z744 79),Z4646,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1917,Z5583,Z1917,Z1917⟩,⟨(R u63 Z2826 63),Z6490,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3635,(R Z7232 u82 82),Z3635,Z3635⟩⟩,⟨⟨(R u4 Z980 4),(R Z4856 u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R (R u106 Z2183 106) u108 108),Z5787,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z3013,(R Z6687 u108 108),Z3013,Z3013⟩,⟨Z3842,(R Z7420 u85 85),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4187,Z7686,(R u65 Z233 65)⟩,⟨Z1394,(R Z5222 u84 84),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6119,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3248 127),(R Z7012 u70 70),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4456,(R Z7852 u118 118),(R u79 Z551 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5465,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2635 113),Z6271,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3458,(R Z7132 u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z761 15),Z4708,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R u38 Z1948 38) u40 40),Z5698,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6559,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3688,(R Z7264 u82 82),Z3688,Z3688⟩⟩,⟨⟨(R Z1181 u85 85),Z4893,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R Z2236 u108 108),Z5857,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3061 127),(R Z6885 u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z3874,(R (R Z7480 u85 85) u108 108),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3992,Z7604,(R u65 Z28 65)⟩,⟨Z1287,Z5098,Z1287,Z1287⟩,⟨Z2319,(R Z6031 u70 70),Z2319,Z2319⟩,⟨Z3119,(R (R Z6916 u70 70) u82 82),Z3119,Z3119⟩⟩,⟨⟨Z349,(R Z4239 u84 84),(R Z7766 u118 118),Z349⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5255 u84 84),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2525 113),Z6156,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3270 63),(R Z7043 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4524 u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1809,Z5530,Z1809,Z1809⟩,⟨Z2684,Z6402,Z2684,Z2684⟩,⟨Z3525,Z7171,Z3525,Z3525⟩⟩,⟨⟨(R Z885 u22 22),(R (R Z4773 u84 84) u96 96),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u104 (R Z2078 u102 102) 104),(R Z5743 u96 96),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u113 Z2943 113),Z6607,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3756,Z7322,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4038,(R Z7630 u118 118),(R u65 Z70 65)⟩,⟨Z1317,(R Z5147 u96 96),Z1317,Z1317⟩,⟨(R u38 Z2350 38),(R Z6067 u70 70),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3164 127),(R (R Z6966 u70 70) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z429,Z4346,(R Z7792 u118 118),Z429⟩,⟨(R u94 Z1533 94),(R Z5287 u84 84),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u49 Z2543 49),(R Z6198 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3323,(R Z7066 u118 118),Z3323,Z3323⟩⟩,⟨⟨(R u94 Z707 94),Z4578,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u4 Z1838 4),Z5563,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u113 Z2743 113),Z6455,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3591,(R (R Z7199 u82 82) u85 85),Z3591,Z3591⟩⟩,⟨⟨Z960,Z4822,Z960,Z960⟩,⟨(R u106 Z2116 106),Z5774,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z2990 u42 42),(R Z6668 u118 118),(R Z2990 u42 42),(R Z2990 u42 42)⟩,⟨Z3799,Z7374,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z158 4) 12),Z4160,(R Z7665 u118 118),(R u12 (R u4 Z158 4) 12)⟩,⟨Z1370,Z5186,Z1370,Z1370⟩,⟨(R u106 Z2386 106),(R (R Z6096 u70 70) u118 118),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u94 Z3219 94),(R (R Z6996 u70 70) u108 108),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R Z484 u42 42),Z4400,(R Z7834 u108 108),(R Z484 u42 42)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5311 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2598 49),(R (R Z6226 u82 82) u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3397,Z7108,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z748 79),Z4680,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1922 u102 102),(R Z5598 u96 96),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2841 127),Z6536,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3642,(R (R Z7236 u82 82) u118 118),Z3642,Z3642⟩⟩,⟨⟨(R u4 Z990 4),Z4862,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R (R u106 Z2188 106) u108 108),Z5825,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u63 Z3025 63),(R Z6695 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3854,(R (R Z7429 u85 85) u108 108),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u38 Z262 38),(R Z4202 u84 84),Z7738,(R u38 Z262 38)⟩,⟨(R u12 Z1402 12),(R Z5229 u84 84),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R Z2476 u40 40),Z6124,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3252 127),(R (R Z7022 u70 70) u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4464,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u106 Z1752 106),Z5472,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2658,Z6280,Z2658,Z2658⟩,⟨Z3465,Z7141,Z3465,Z3465⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),Z4714,(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R u104 Z2004 104),(R Z5709 u96 96),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u104 Z2891 104),(R Z6564 u118 118),(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3704,(R (R Z7270 u82 82) u118 118),Z3704,Z3704⟩⟩,⟨⟨(R u88 (R u86 Z1224 86) 88),Z4900,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2241,Z5861,Z2241,Z2241⟩,⟨Z3071,(R Z6893 u70 70),Z3071,Z3071⟩,⟨Z3879,Z7570,Z3879,Z3879⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3885,Z7589,(R u1 Z12 1)⟩,⟨Z1248,(R Z5060 u84 84),Z1248,Z1248⟩,⟨(R u12 Z2252 12),Z5868,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3093,(R (R Z6901 u70 70) u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4212 u84 84) u96 96),Z7744,(R u15 Z309 15)⟩,⟨(R u12 Z1408 12),(R Z5234 u84 84),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨(R u104 Z2495 104),Z6135,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3257 127),(R (R (R Z7029 u70 70) u108 108) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u12 (R u4 Z583 4) 12),Z4482,(R u12 (R u4 Z583 4) 12),(R u12 (R u4 Z583 4) 12)⟩,⟨Z1770,Z5497,Z1770,Z1770⟩,⟨Z2666,Z6292,Z2666,Z2666⟩,⟨Z3493,Z7149,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z788 79),Z4724,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 Z2061 104),(R Z5715 u96 96),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6579,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3722,(R (R Z7284 u82 82) u108 108),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z35,(R Z4008 u96 96),Z7611,Z35⟩,⟨Z1296,Z5111,Z1296,Z1296⟩,⟨Z2330,(R Z6038 u70 70),Z2330,Z2330⟩,⟨Z3124,(R Z6924 u70 70),Z3124,Z3124⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4250 u84 84),Z7773,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1465,(R (R Z5264 u84 84) u96 96),Z1465,Z1465⟩,⟨(R u113 Z2530 113),Z6168,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3291 127),(R Z7049 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z669,(R Z4540 u96 96),Z669,Z669⟩,⟨Z1817,(R Z5539 u96 96),Z1817,Z1817⟩,⟨(R Z2695 u84 84),Z6414,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3553,(R Z7178 u82 82),Z3553,Z3553⟩⟩,⟨⟨Z917,(R Z4780 u84 84),Z917,Z917⟩,⟨Z2083,(R Z5748 u96 96),Z2083,Z2083⟩,⟨(R u113 Z2955 113),Z6616,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3762,Z7339,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4122 u84 84),Z7646,(R u1 Z102 1)⟩,⟨(R u94 Z1326 94),Z5154,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2358,(R Z6079 u70 70),Z2358,Z2358⟩,⟨Z3182,(R Z6972 u70 70),Z3182,Z3182⟩⟩,⟨⟨(R u65 Z446 65),Z4356,(R Z7806 u118 118),(R u65 Z446 65)⟩,⟨(R u94 (R u86 Z1544 86) 94),(R Z5299 u84 84),(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨(R u49 Z2548 49),(R Z6204 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3328,(R Z7081 u85 85),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z727 15),Z4628,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1868 u68 68) u108 108),Z5576,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u38 Z2767 38),(R Z6473 u108 108),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3616,(R Z7219 u82 82),Z3616,Z3616⟩⟩,⟨⟨(R Z967 u84 84),(R Z4838 u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u106 Z2170 106),Z5779,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u106 Z3001 106),(R Z6678 u108 108),(R u106 Z3001 106),(R u106 Z3001 106)⟩,⟨Z3823,Z7392,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z194,Z4174,(R Z7679 u108 108),Z194⟩,⟨Z1381,Z5192,Z1381,Z1381⟩,⟨Z2401,(R Z6103 u82 82),Z2401,Z2401⟩,⟨(R u63 Z3235 63),(R Z7001 u70 70),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u106 Z505 106),Z4420,(R (R Z7844 u108 108) u118 118),(R u106 Z505 106)⟩,⟨Z1659,(R Z5443 u96 96),Z1659,Z1659⟩,⟨(R u113 Z2621 113),(R Z6232 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3418,Z7114,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z753 79),Z4690,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 Z1932 38),Z5643,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u127 Z2852 127),Z6548,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3661,(R Z7253 u82 82),Z3661,Z3661⟩⟩,⟨⟨Z1141,Z4867,Z1141,Z1141⟩,⟨Z2198,Z5832,Z2198,Z2198⟩,⟨Z3042,(R Z6704 u118 118),Z3042,Z3042⟩,⟨Z3861,(R Z7453 u85 85),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3963,Z7594,(R u65 Z19 65)⟩,⟨Z1262,(R Z5067 u84 84),Z1262,Z1262⟩,⟨(R u12 Z2262 12),Z5872,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3101,(R (R Z6908 u70 70) u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z328 79),(R Z4222 u84 84),(R Z7757 u118 118),(R u79 Z328 79)⟩,⟨(R u12 Z1413 12),(R Z5244 u84 84),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u49 Z2511 49),Z6146,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3263 127),(R (R Z7034 u70 70) u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4502,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1788,Z5504,Z1788,Z1788⟩,⟨Z2670,(R Z6317 u85 85),Z2670,Z2670⟩,⟨Z3500,(R Z7163 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4751 u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z2065 104),(R Z5729 u96 96),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u49 Z2917 49),Z6588,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3730,(R (R Z7288 u82 82) u118 118),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4020,(R Z7623 u108 108),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1303,(R Z5116 u96 96),Z1303,Z1303⟩,⟨Z2341,(R Z6052 u70 70),Z2341,Z2341⟩,⟨(R u63 Z3140 63),(R Z6931 u70 70),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4318,Z7784,(R u1 Z414 1)⟩,⟨(R u94 Z1479 94),(R Z5269 u84 84),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2534 113),(R Z6182 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3296 127),(R Z7053 u85 85),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z689,(R Z4548 u96 96),Z689,Z689⟩,⟨(R u4 Z1822 4),Z5545,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2699 u84 84),(R Z6432 u108 108),(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3566,(R Z7184 u82 82),Z3566,Z3566⟩⟩,⟨⟨Z926,Z4803,Z926,Z926⟩,⟨(R Z2104 u42 42),(R Z5752 u96 96),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2965,Z6628,Z2965,Z2965⟩,⟨Z3767,(R Z7357 u108 108),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4140,(R Z7650 u118 118),(R u65 Z128 65)⟩,⟨(R Z1338 u82 82),Z5178,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u38 Z2368 38),(R (R Z6084 u70 70) u108 108),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R Z3199 u30 30),(R Z6978 u70 70),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u65 Z452 65),Z4366,(R Z7811 u108 108),(R u65 Z452 65)⟩,⟨Z1553,(R Z5303 u84 84),Z1553,Z1553⟩,⟨(R u113 Z2569 113),(R (R Z6214 u82 82) u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3357,Z7099,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z741 15),Z4638,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1897,Z5580,Z1897,Z1897⟩,⟨(R u63 Z2811 63),Z6482,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3620,(R (R Z7225 u82 82) u118 118),Z3620,Z3620⟩⟩,⟨⟨Z974,(R Z4853 u96 96),Z974,Z974⟩,⟨(R u106 Z2180 106),Z5784,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u106 Z3008 106),(R (R Z6683 u108 108) u118 118),(R u106 Z3008 106),(R u106 Z3008 106)⟩,⟨Z3830,(R Z7397 u118 118),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4182,(R Z7683 u118 118),(R u1 Z207 1)⟩,⟨Z1390,(R Z5214 u84 84),Z1390,Z1390⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6108,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3244 63),(R (R Z7007 u70 70) u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4430,(R (R Z7848 u108 108) u118 118),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5461 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2632 113),Z6255,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3452,Z7128,Z3452,Z3452⟩⟩,⟨⟨Z758,Z4698,Z758,Z758⟩,⟨(R u38 Z1942 38),(R Z5660 u96 96),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2870,Z6555,Z2870,Z2870⟩,⟨Z3683,(R (R Z7260 u82 82) u108 108),Z3683,Z3683⟩⟩,⟨⟨(R u88 Z1161 88),Z4890,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2229,Z5854,Z2229,Z2229⟩,⟨(R u127 Z3051 127),(R Z6711 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z3866,(R Z7465 u85 85),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3982 u84 84),(R Z7600 u108 108),(R u65 Z23 65)⟩,⟨Z1283,(R Z5071 u84 84),Z1283,Z1283⟩,⟨Z2316,(R Z5935 u108 108),Z2316,Z2316⟩,⟨Z3112,(R (R Z6913 u70 70) u82 82),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z341 79),(R Z4234 u84 84),(R Z7762 u108 108),(R u79 Z341 79)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z5248 u84 84),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u49 Z2518 49),(R Z6151 u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3267 63),(R (R Z7038 u82 82) u85 85),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4514 u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1799,Z5519,Z1799,Z1799⟩,⟨Z2678,(R Z6336 u85 85),Z2678,Z2678⟩,⟨Z3517,Z7167,Z3517,Z3517⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4766,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2075 104),(R Z5740 u96 96),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u49 Z2930 49),Z6598,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3739,(R Z7297 u85 85),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4032,Z7627,(R u1 Z43 1)⟩,⟨(R Z1311 u30 30),(R Z5144 u96 96),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2345,(R Z6063 u70 70),Z2345,Z2345⟩,⟨(R u127 Z3154 127),(R Z6962 u70 70),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4328 u96 96),(R (R Z7789 u108 108) u118 118),(R u1 Z423 1)⟩,⟨(R Z1499 u85 85),(R Z5274 u84 84),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u113 Z2540 113),(R Z6194 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3318,Z7060,Z3318,Z3318⟩⟩,⟨⟨(R Z695 u30 30),Z4566,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1832,Z5549,Z1832,Z1832⟩,⟨(R u49 Z2707 49),(R Z6444 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3578,(R (R Z7189 u82 82) u85 85),Z3578,Z3578⟩⟩,⟨⟨Z937,Z4816,Z937,Z937⟩,⟨(R u106 Z2110 106),Z5765,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z2983,Z6660,Z2983,Z2983⟩,⟨Z3793,(R Z7365 u108 108),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z146 4) 12),Z4150,(R Z7658 u118 118),(R u12 (R u4 Z146 4) 12)⟩,⟨Z1364,Z5182,Z1364,Z1364⟩,⟨Z2378,(R Z6091 u70 70),Z2378,Z2378⟩,⟨(R u94 Z3210 94),(R Z6992 u70 70),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u12 Z462 12),Z4382,(R Z7815 u118 118),(R u12 Z462 12)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5308 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2594,(R Z6219 u82 82),Z2594,Z2594⟩,⟨Z3378,Z7104,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z745 79),Z4648,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1918 u102 102),Z5584,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2834 127),Z6492,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3637,(R (R Z7233 u82 82) u108 108),Z3637,Z3637⟩⟩,⟨⟨(R u4 Z984 4),(R Z4857 u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R (R u106 Z2184 106) u108 108),Z5788,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨Z3018,(R Z6688 u108 108),Z3018,Z3018⟩,⟨Z3847,(R Z7422 u85 85),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4188,(R Z7687 u118 118),(R u65 Z238 65)⟩,⟨Z1395,(R (R Z5224 u84 84) u96 96),Z1395,Z1395⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6120,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3249 127),(R Z7013 u70 70),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4458,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5467,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2636 113),Z6272,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3460,Z7134,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z762 15),Z4710,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1977,Z5699,Z1977,Z1977⟩,⟨(R (R Z2883 u24 24) u40 40),Z6560,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3697,(R (R Z7267 u82 82) u108 108),Z3697,Z3697⟩⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),Z4895,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R Z2237 u108 108),Z5858,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3062 127),(R Z6888 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z3875,(R Z7487 u85 85),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3998,Z7606,(R u65 Z29 65)⟩,⟨Z1288,Z5101,Z1288,Z1288⟩,⟨Z2326,(R Z6032 u70 70),Z2326,Z2326⟩,⟨(R Z3120 u108 108),(R Z6919 u70 70),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z353,(R Z4240 u84 84),Z7767,Z353⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R Z5258 u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2526 113),Z6159,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3271 63),(R Z7044 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4530 u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1812,(R Z5532 u96 96),Z1812,Z1812⟩,⟨Z2685,Z6409,Z2685,Z2685⟩,⟨Z3536,(R Z7172 u118 118),Z3536,Z3536⟩⟩,⟨⟨(R Z886 u22 22),(R Z4774 u84 84),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R u104 (R Z2079 u102 102) 104),(R Z5744 u96 96),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u113 Z2946 113),Z6608,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3758,(R Z7327 u108 108),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u70 70) u82 82),Z4040,Z7631,(R (R (R Z87 u68 68) u70 70) u82 82)⟩,⟨Z1318,Z5149,Z1318,Z1318⟩,⟨Z2351,(R Z6068 u70 70),Z2351,Z2351⟩,⟨(R u127 Z3165 127),(R Z6967 u70 70),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4348,(R Z7794 u118 118),(R u65 Z434 65)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R Z5288 u84 84),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u49 Z2544 49),(R Z6199 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3324,Z7067,Z3324,Z3324⟩⟩,⟨⟨(R u94 Z709 94),Z4582,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u104 Z1845 104),Z5564,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R Z2750 u85 85) u118 118),Z6456,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3595,(R (R Z7201 u82 82) u85 85),Z3595,Z3595⟩⟩,⟨⟨Z961,Z4823,Z961,Z961⟩,⟨Z2135,Z5775,Z2135,Z2135⟩,⟨(R Z2991 u42 42),Z6672,(R Z2991 u42 42),(R Z2991 u42 42)⟩,⟨Z3800,Z7376,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z159 4) 12),Z4166,(R Z7673 u108 108),(R u12 (R u4 Z159 4) 12)⟩,⟨Z1371,Z5187,Z1371,Z1371⟩,⟨(R u106 Z2387 106),(R Z6098 u70 70),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u94 Z3222 94),(R Z6997 u70 70),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u106 Z492 106),Z4404,(R (R Z7835 u108 108) u118 118),(R u106 Z492 106)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5312 u84 84),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2606 49),(R (R Z6227 u82 82) u118 118),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3399,Z7109,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z749 79),Z4682,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1923,(R Z5604 u96 96),Z1923,Z1923⟩,⟨(R u127 Z2846 127),Z6539,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3644,(R Z7237 u82 82),Z3644,Z3644⟩⟩,⟨⟨(R Z992 u24 24),Z4863,(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z2189,Z5826,Z2189,Z2189⟩,⟨(R u63 Z3031 63),(R Z6696 u118 118),(R u63 Z3031 63),(R u63 Z3031 63)⟩,⟨Z3855,(R Z7431 u85 85),Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R Z268 u22 22),(R Z4206 u84 84),(R Z7739 u118 118),(R Z268 u22 22)⟩,⟨(R u12 Z1404 12),(R Z5230 u84 84),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2477,Z6130,Z2477,Z2477⟩,⟨(R u127 Z3253 127),(R Z7024 u70 70),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u12 Z577 12),Z4466,(R u12 Z577 12),(R u12 Z577 12)⟩,⟨(R u106 Z1753 106),Z5484,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2659,(R Z6286 u118 118),Z2659,Z2659⟩,⟨Z3467,Z7142,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z766 15),Z4716,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 Z2006 104),(R Z5711 u96 96),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u88 Z2892 88),Z6566,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3706,(R Z7271 u82 82),Z3706,Z3706⟩⟩,⟨⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),Z4901,(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2248,Z5862,Z2248,Z2248⟩,⟨Z3085,(R (R Z6896 u70 70) u108 108),Z3085,Z3085⟩,⟨Z3880,Z7574,Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3915,Z7591,(R u1 Z15 1)⟩,⟨Z1259,(R (R Z5062 u84 84) u96 96),Z1259,Z1259⟩,⟨Z2259,Z5869,Z2259,Z2259⟩,⟨Z3094,(R (R Z6904 u70 70) u82 82),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z315 15),(R Z4213 u84 84),Z7745,(R u15 Z315 15)⟩,⟨(R u12 Z1410 12),(R (R Z5236 u84 84) u96 96),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u104 Z2500 104),Z6136,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨(R u127 Z3258 127),(R (R Z7030 u70 70) u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u12 (R u4 Z585 4) 12),Z4492,(R u12 (R u4 Z585 4) 12),(R u12 (R u4 Z585 4) 12)⟩,⟨Z1785,Z5498,Z1785,Z1785⟩,⟨Z2667,(R Z6310 u85 85),Z2667,Z2667⟩,⟨Z3495,(R Z7150 u118 118),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z793 79),Z4726,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 Z2062 104),(R Z5716 u96 96),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6583 u108 108),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3725,(R (R (R Z7285 u82 82) u108 108) u118 118),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4010,(R Z7618 u108 108),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1297,Z5112,Z1297,Z1297⟩,⟨Z2331,(R Z6040 u70 70),Z2331,Z2331⟩,⟨(R u63 Z3125 63),(R Z6928 u70 70),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4251 u84 84),(R Z7774 u118 118),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1466,(R (R Z5265 u84 84) u96 96),Z1466,Z1466⟩,⟨(R u113 Z2531 113),(R Z6170 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3292 127),(R Z7050 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z671,(R Z4542 u96 96),Z671,Z671⟩,⟨Z1818,(R Z5540 u96 96),Z1818,Z1818⟩,⟨(R Z2696 u84 84),Z6416,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3559,(R Z7180 u82 82),Z3559,Z3559⟩⟩,⟨⟨Z922,(R Z4781 u84 84),Z922,Z922⟩,⟨Z2096,(R Z5749 u96 96),Z2096,Z2096⟩,⟨(R u113 Z2956 113),(R Z6623 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3763,Z7340,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4123 u84 84),(R Z7647 u108 108),(R u1 Z104 1)⟩,⟨(R u94 Z1327 94),Z5155,(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨(R u38 Z2362 38),(R Z6080 u70 70),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3188,(R Z6973 u70 70),Z3188,Z3188⟩⟩,⟨⟨(R u65 Z447 65),Z4358,(R Z7808 u108 108),(R u65 Z447 65)⟩,⟨(R u94 Z1545 94),(R Z5300 u84 84),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u49 Z2549 49),(R Z6210 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3351,Z7095,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z731 15),Z4630,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1871,Z5577,Z1871,Z1871⟩,⟨(R Z2775 u22 22),(R Z6474 u108 108),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3617,(R Z7221 u82 82),Z3617,Z3617⟩⟩,⟨⟨Z969,Z4839,Z969,Z969⟩,⟨(R u106 Z2171 106),Z5780,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u106 Z3003 106),(R Z6679 u108 108),(R u106 Z3003 106),(R u106 Z3003 106)⟩,⟨Z3826,Z7394,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4176,(R (R Z7680 u108 108) u118 118),(R u1 Z199 1)⟩,⟨Z1382,(R Z5208 u84 84),Z1382,Z1382⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6104 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3237 63),(R (R Z7004 u70 70) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z506 u76 76),Z4422,(R Z7845 u108 108),(R Z506 u76 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5454 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2622 113),Z6242,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3434,Z7115,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z754 79),Z4692,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1933 38),Z5647,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2855,(R Z6550 u108 108),Z2855,Z2855⟩,⟨Z3672,(R Z7254 u82 82),Z3672,Z3672⟩⟩,⟨⟨Z1142,Z4877,Z1142,Z1142⟩,⟨Z2204,Z5833,Z2204,Z2204⟩,⟨(R u127 Z3045 127),Z6706,(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3862,(R Z7462 u85 85),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3971,Z7596,(R u65 Z20 65)⟩,⟨Z1273,(R Z5068 u84 84),Z1273,Z1273⟩,⟨(R Z2263 u42 42),(R Z5879 u70 70),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3106,(R (R Z6909 u70 70) u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z331 79),(R Z4224 u84 84),(R Z7759 u108 108),(R u79 Z331 79)⟩,⟨(R u12 Z1414 12),(R Z5245 u84 84),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u49 Z2514 49),Z6147,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3264,(R Z7035 u70 70),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z622 15),Z4506,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1789,Z5505,Z1789,Z1789⟩,⟨Z2671,(R Z6318 u85 85),Z2671,Z2671⟩,⟨Z3505,(R Z7164 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4754,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z2066 104),(R Z5730 u96 96),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u49 Z2920 49),Z6591,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3733,(R (R Z7290 u82 82) u118 118),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4026,(R Z7624 u108 108),(R u1 Z40 1)⟩,⟨Z1304,(R Z5138 u96 96),Z1304,Z1304⟩,⟨Z2342,(R Z6054 u70 70),Z2342,Z2342⟩,⟨(R u127 Z3151 127),(R (R Z6938 u70 70) u85 85),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4320,(R Z7785 u118 118),(R u1 Z415 1)⟩,⟨(R u94 Z1480 94),(R Z5271 u84 84),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2536 113),(R Z6184 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3298 127),Z7055,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4550 u96 96),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1826,Z5546,Z1826,Z1826⟩,⟨Z2700,Z6436,Z2700,Z2700⟩,⟨Z3572,(R Z7185 u82 82),Z3572,Z3572⟩⟩,⟨⟨Z934,Z4809,Z934,Z934⟩,⟨(R Z2105 u42 42),Z5762,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2966,(R Z6654 u108 108),Z2966,Z2966⟩,⟨Z3771,Z7358,Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4146 u96 96),Z7651,(R u65 Z129 65)⟩,⟨Z1341,Z5179,Z1341,Z1341⟩,⟨(R Z2371 u42 42),(R Z6087 u70 70),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R Z3200 u30 30),(R Z6979 u70 70),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z455,Z4370,Z7812,Z455⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5304 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2570 113),(R (R Z6215 u82 82) u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3359,Z7101,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z742 79),Z4640,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1911,Z5581,Z1911,Z1911⟩,⟨(R u63 Z2814 63),(R Z6486 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3632,(R Z7228 u82 82),Z3632,Z3632⟩⟩,⟨⟨(R u4 Z978 4),(R Z4854 u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u106 Z2181 106),Z5785,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u106 Z3010 106),(R (R Z6684 u108 108) u118 118),(R u106 Z3010 106),(R u106 Z3010 106)⟩,⟨Z3831,(R Z7413 u85 85),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4184,Z7684,(R u1 Z211 1)⟩,⟨Z1392,(R Z5216 u84 84),Z1392,Z1392⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6112 u85 85),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3245 63),(R Z7010 u70 70),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4432,(R Z7849 u118 118),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5462 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2633 113),Z6256,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3454,Z7129,Z3454,Z3454⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z4700,(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R u38 Z1943 38),(R Z5661 u96 96),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R Z2880 u40 40),Z6556,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3684,(R Z7261 u82 82),Z3684,Z3684⟩⟩,⟨⟨(R u88 Z1162 88),Z4891,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2230,Z5855,Z2230,Z2230⟩,⟨(R u127 Z3056 127),(R Z6712 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3868,(R (R Z7466 u85 85) u118 118),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3984 u84 84),Z7601,(R u65 Z24 65)⟩,⟨Z1285,(R Z5072 u84 84),Z1285,Z1285⟩,⟨Z2317,Z5951,Z2317,Z2317⟩,⟨Z3115,(R (R Z6914 u70 70) u82 82),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z343 79),(R Z4237 u84 84),Z7763,(R u79 Z343 79)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5250 u84 84),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u49 Z2521 49),(R Z6152 u108 108),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u63 Z3268 63),(R Z7040 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4516 u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1800,Z5520,Z1800,Z1800⟩,⟨Z2679,(R (R Z6344 u85 85) u118 118),Z2679,Z2679⟩,⟨Z3522,(R Z7168 u118 118),Z3522,Z3522⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4769 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2076 104),(R Z5741 u96 96),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u49 Z2932 49),Z6599,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3741,(R Z7299 u85 85),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4034,(R Z7628 u118 118),(R u1 Z44 1)⟩,⟨(R Z1314 u30 30),(R Z5145 u96 96),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2347,(R Z6064 u70 70),Z2347,Z2347⟩,⟨(R u127 Z3162 127),(R Z6963 u70 70),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4332,(R Z7790 u108 108),(R u1 Z424 1)⟩,⟨(R u94 (R u86 Z1531 86) 94),(R Z5275 u84 84),(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨Z2541,(R Z6195 u82 82),Z2541,Z2541⟩,⟨Z3319,Z7062,Z3319,Z3319⟩⟩,⟨⟨(R Z697 u30 30),Z4572,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u4 Z1833 4),Z5550,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u49 Z2719 49),Z6448,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3585,(R (R Z7190 u82 82) u85 85),Z3585,Z3585⟩⟩,⟨⟨Z940,Z4818,Z940,Z940⟩,⟨(R u106 Z2112 106),Z5766,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R Z2986 u42 42),Z6663,(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3794,(R Z7368 u118 118),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z149 4) 12),Z4152,(R Z7662 u108 108),(R u12 (R u4 Z149 4) 12)⟩,⟨Z1366,Z5183,Z1366,Z1366⟩,⟨(R u106 Z2380 106),(R Z6092 u70 70),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u94 Z3213 94),(R Z6993 u70 70),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u12 Z470 12),Z4390,Z7816,(R u12 Z470 12)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5309 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2596 49),(R Z6220 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3392,(R Z7105 u118 118),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z746 79),Z4676,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1919 u102 102),Z5585,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2837 127),Z6534,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3639,(R Z7234 u82 82),Z3639,Z3639⟩⟩,⟨⟨Z985,(R Z4858 u96 96),Z985,Z985⟩,⟨(R (R u106 Z2185 106) u108 108),Z5823,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u63 Z3019 63),Z6691,(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3848,(R Z7424 u85 85),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),(R Z4194 u84 84),Z7733,(R (R Z244 u70 70) u85 85)⟩,⟨(R u12 Z1397 12),(R Z5225 u84 84),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2454,Z6122,Z2454,Z2454⟩,⟨(R u127 Z3250 127),(R (R Z7014 u70 70) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4460,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1712,Z5469,Z1712,Z1712⟩,⟨Z2645,(R Z6276 u108 108),Z2645,Z2645⟩,⟨Z3463,(R Z7135 u118 118),Z3463,Z3463⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z4711,(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R Z2001 u40 40),Z5702,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6562 u118 118),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3699,(R Z7268 u82 82),Z3699,Z3699⟩⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),Z4898,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R Z2238 u108 108),Z5859,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3063 127),(R Z6889 u70 70),(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z3877,Z7568,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4000,(R Z7607 u108 108),(R u65 Z31 65)⟩,⟨Z1290,Z5105,Z1290,Z1290⟩,⟨Z2327,(R (R Z6034 u70 70) u82 82),Z2327,Z2327⟩,⟨(R Z3121 u108 108),(R Z6920 u70 70),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u4 Z354 4),(R Z4242 u84 84),(R Z7768 u118 118),(R u4 Z354 4)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R Z5260 u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2527 113),Z6160,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3272 63),(R Z7045 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4534 u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1813,(R Z5534 u96 96),Z1813,Z1813⟩,⟨Z2687,Z6410,Z2687,Z2687⟩,⟨Z3539,(R (R Z7173 u82 82) u85 85),Z3539,Z3539⟩⟩,⟨⟨(R Z887 u22 22),(R Z4776 u84 84),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5745 u96 96),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u113 Z2947 113),(R Z6611 u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3759,(R Z7330 u118 118),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z88,Z4042,(R Z7632 u118 118),Z88⟩,⟨(R u94 Z1320 94),Z5151,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2352,(R Z6071 u70 70),Z2352,Z2352⟩,⟨(R u127 Z3166 127),(R Z6968 u70 70),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4350,Z7795,(R u65 Z437 65)⟩,⟨(R u94 (R u86 Z1535 86) 94),(R Z5289 u84 84),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u49 Z2545 49),(R Z6200 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3325,(R Z7069 u85 85),Z3325,Z3325⟩⟩,⟨⟨(R u94 Z713 94),Z4584,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1847,Z5565,Z1847,Z1847⟩,⟨Z2755,Z6458,Z2755,Z2755⟩,⟨Z3613,(R Z7215 u82 82),Z3613,Z3613⟩⟩,⟨⟨(R Z964 u84 84),Z4824,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u106 Z2167 106),Z5776,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z2992,(R Z6674 u108 108),Z2992,Z2992⟩,⟨Z3810,Z7387,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),Z4168,Z7674,(R u4 Z160 4)⟩,⟨Z1375,Z5188,Z1375,Z1375⟩,⟨Z2390,(R Z6099 u70 70),Z2390,Z2390⟩,⟨(R Z3224 u118 118),(R Z6998 u70 70),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u106 Z495 106),Z4406,Z7837,(R u106 Z495 106)⟩,⟨(R (R Z1628 u24 24) u30 30),Z5421,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u49 Z2608 49),(R (R Z6228 u82 82) u118 118),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3405,Z7110,Z3405,Z3405⟩⟩,⟨⟨(R u79 Z750 79),Z4684,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1929 38),(R Z5605 u96 96),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u127 Z2847 127),Z6540,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3647,(R Z7248 u82 82),Z3647,Z3647⟩⟩,⟨⟨(R Z1046 u22 22),Z4864,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2191,Z5827,Z2191,Z2191⟩,⟨(R u63 Z3035 63),Z6700,(R u63 Z3035 63),(R u63 Z3035 63)⟩,⟨Z3858,(R Z7444 u85 85),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z300,(R (R Z4209 u84 84) u96 96),Z7740,Z300⟩,⟨Z1405,(R Z5231 u84 84),Z1405,Z1405⟩,⟨(R Z2478 u40 40),Z6131,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3254 127),(R (R Z7025 u70 70) u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u12 (R u4 Z579 4) 12),Z4468,(R u12 (R u4 Z579 4) 12),(R u12 (R u4 Z579 4) 12)⟩,⟨(R u106 Z1758 106),Z5486,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2660,(R Z6288 u118 118),Z2660,Z2660⟩,⟨Z3488,Z7144,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z767 15),Z4718,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z2007 104),(R Z5712 u96 96),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6567,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3716,(R Z7279 u82 82),Z3716,Z3716⟩⟩,⟨⟨Z1235,Z4903,Z1235,Z1235⟩,⟨(R u12 Z2249 12),Z5863,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3086,(R Z6898 u70 70),Z3086,Z3086⟩,⟨Z3881,Z7575,Z3881,Z3881⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32705 ok32705)
