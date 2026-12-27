import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s35266 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473695) (lf 7453286327881157722132) (lf 57349)) (node (lf 221207) (lf 963883583041880142) (lf 990906275016179792) (lf 221207)) (node (lf 96718788228421268288241712) (lf 9298167911833444024360) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 9298167940976811344028) (lf 1062954527366152242) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 1677860873) (lf 3539279) (lf 765703199339659302) (lf 1677860873)) (node (lf 127005875314855) (lf 8855220860888101011472) (lf 127005875314855) (lf 127005875314855)) (node (lf 1053962173196812426) (lf 131956428636256) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7315742795) (lf 950367) (lf 7315742795) (lf 7315742795))) (node (node (lf 26939175854093) (lf 878301992559493136) (lf 945870276460675120) (lf 26939175854093)) (node (lf 62126769446959) (lf 864793387331960856) (lf 62126769446959) (lf 62126769446959)) (node (lf 132506252353681) (lf 1135024762163740748) (lf 132506252353681) (lf 132506252353681)) (node (lf 7852679251) (lf 7674692286165279014920) (lf 7852679251) (lf 7852679251))) (node (node (lf 14429642899) (lf 13825761358) (lf 990893080876646456) (lf 14429642899)) (node (lf 35737953443865) (lf 1116978477548535836) (lf 35737953443865) (lf 35737953443865)) (node (lf 712789) (lf 882810540257738772) (lf 712789) (lf 712789)) (node (lf 139105067049149) (lf 6936777489418304241676) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1597575) (lf 3309867) (lf 882786898610257940) (lf 1597575)) (node (lf 1564815) (lf 1080981571400237142) (lf 1564815) (lf 1564815)) (node (lf 1630403) (lf 131953610063926) (lf 1630403) (lf 1630403)) (node (lf 123709958095056) (lf 882810542942093372) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 5033271307) (lf 3293533) (lf 8707773021182350671910) (lf 5033271307)) (node (lf 26940786647049) (lf 8265105194513416765456) (lf 26940786647049) (lf 26940786647049)) (node (lf 51132727140365) (lf 1008901980485681198) (lf 51132727140365) (lf 51132727140365)) (node (lf 13429734148749317144652) (lf 666607514862911496) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 114909770817677) (lf 107214866432024) (lf 101167015591986) (lf 114909770817677)) (node (lf 12282388627) (lf 954876376337989656) (lf 12282388627) (lf 12282388627)) (node (lf 8929206034056162730178) (lf 9150593983432754987092) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2023543) (lf 111059801817096) (lf 2023543) (lf 2023543))) (node (node (lf 6107389979) (lf 16643981379) (lf 8117504244514963456060) (lf 6107389979)) (node (lf 33539064487979) (lf 11274911784) (lf 33539064487979) (lf 33539064487979)) (node (lf 794649) (lf 882810541331480612) (lf 794649) (lf 794649)) (node (lf 2056431) (lf 7748479264659274694668) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4630683653) (lf 3359035) (lf 9933062164) (lf 4630683653)) (node (lf 15100813469) (lf 702640708586242064) (lf 15100813469) (lf 15100813469)) (node (lf 98531217821735768159698950) (lf 131954281152576) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892547) (lf 13154115652) (lf 1892547) (lf 1892547))) (node (node (lf 42333143932939) (lf 3309933) (lf 108863060230186) (lf 42333143932939)) (node (lf 10994736881380318601250) (lf 864783491727163416) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 131405666967751) (lf 954863182198439990) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584210991) (lf 738665113464373256) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161191059) (lf 138551552344088) (lf 114361155321906) (lf 14161191059)) (node (lf 103366442500260) (lf 1135030259721961496) (lf 103366442500260) (lf 103366442500260)) (node (lf 6241820741) (lf 846751500964691976) (lf 6241820741) (lf 6241820741)) (node (lf 8658034805) (lf 6051198665889813790732) (lf 8658034805) (lf 8658034805))) (node (node (lf 51129237020685) (lf 963877534855512118) (lf 114362363281476) (lf 51129237020685)) (node (lf 9224227824150619963546) (lf 7600878305864728363048) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8191345281055680184474) (lf 945860936517435434) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8657969217) (lf 8707773006888699510796) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4764852231) (lf 3178821) (lf 7674692301558441803812) (lf 4764852231)) (node (lf 10773348921001831055364) (lf 95667175669776) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 663561) (lf 136353267253326) (lf 663561) (lf 663561)) (node (lf 15906676933) (lf 13960208464) (lf 15906676933) (lf 15906676933))) (node (node (lf 5301739535) (lf 3187075) (lf 12616958000) (lf 5301739535)) (node (lf 91276186993368266130636814) (lf 14362001432) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 62128917192783) (lf 9150548936441364922432) (lf 62128917192783) (lf 62128917192783)) (node (lf 70926084186161) (lf 891787497708060680) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 10182981046451145187332) (lf 864783498371137576) (lf 107764488110136) (lf 10182981046451145187332)) (node (lf 101717107859607) (lf 119857237147676) (lf 101717107859607) (lf 101717107859607)) (node (lf 117112082825364) (lf 882810539720867852) (lf 117112082825364) (lf 117112082825364)) (node (lf 16846315707) (lf 738667312487628812) (lf 16846315707) (lf 16846315707))) (node (node (lf 121506840682645) (lf 981890282822516800) (lf 120959567364166) (lf 121506840682645)) (node (lf 16980123837) (lf 954855485617045544) (lf 16980123837) (lf 16980123837)) (node (lf 68725987057693) (lf 115455096930352) (lf 68725987057693) (lf 68725987057693)) (node (lf 3457297) (lf 91269397528596) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 90119) (lf 3195173) (lf 8117396136133673811988) (lf 90119)) (node (lf 86441664369572614215221262) (lf 1080977171206242382) (lf 120960372670546) (lf 86441664369572614215221262)) (node (lf 106115557171361) (lf 11677564974) (lf 106115557171361) (lf 106115557171361)) (node (lf 794719) (lf 882806688410271800) (lf 794719) (lf 794719))) (node (node (lf 92918464454791) (lf 3293523) (lf 846767993437683750) (lf 92918464454791)) (node (lf 8486322024707362447522) (lf 837748700628860944) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 59928820162635) (lf 138554572243056) (lf 59928820162635) (lf 59928820162635)) (node (lf 16846266603) (lf 6272523563778688778248) (lf 16846266603) (lf 16846266603))) (node (node (lf 44533509398541) (lf 1008895936393117712) (lf 114356994572336) (lf 44533509398541)) (node (lf 62125695639569) (lf 1008911876090232856) (lf 62125695639569) (lf 62125695639569)) (node (lf 1080987069898670224) (lf 1080987063388209228) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16577880243) (lf 8707709954294892953608) (lf 16577880243) (lf 16577880243))) (node (node (lf 963870385950048390) (lf 14362632278) (lf 7453367414664683094076) (lf 963870385950048390)) (node (lf 12953526455) (lf 9298122869240100470812) (lf 12953526455) (lf 12953526455)) (node (lf 8120967255) (lf 909832138022010900) (lf 8120967255) (lf 8120967255)) (node (lf 139104999932092) (lf 6936804511016068513804) (lf 139104999932092) (lf 139104999932092)))) (node (node (node (lf 1335443) (lf 3506479) (lf 8707773011286746021908) (lf 1335443)) (node (lf 2214830105) (lf 1008926176385433690) (lf 2214830105) (lf 2214830105)) (node (lf 5704884293) (lf 12482871354) (lf 5704884293) (lf 5704884293)) (node (lf 876645) (lf 990896933999181884) (lf 876645) (lf 876645))) (node (node (lf 9597722763) (lf 3408225) (lf 120957419880486) (lf 9597722763)) (node (lf 101716168335525) (lf 10469212184) (lf 101716168335525) (lf 101716168335525)) (node (lf 59928551661581) (lf 8265069182209072152622) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091627) (lf 8117233999950018412552) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 936836693155233932) (lf 13086851096) (lf 7748515314347014651954) (lf 936836693155233932)) (node (lf 133603213598867) (lf 981901273039798296) (lf 133603213598867) (lf 133603213598867)) (node (lf 8929206034056095482002) (lf 9150593984532266614870) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986667575) (lf 114358336749576) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698127515) (lf 107214061273134) (lf 120958896275516) (lf 14698127515)) (node (lf 94905178124558541550665754) (lf 119858042454056) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1794139) (lf 990882084351082532) (lf 1794139) (lf 1794139)) (node (lf 2023615) (lf 7674728317161321299980) (lf 2023615) (lf 2023615)))) (node (node (node (lf 11074084997) (lf 3522875) (lf 747687705881919524) (lf 11074084997)) (node (lf 303139) (lf 981863889643962384) (lf 303139) (lf 303139)) (node (lf 1035941177349128326) (lf 14227767372) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1925283) (lf 936857586962661446) (lf 1925283) (lf 1925283))) (node (node (lf 86321394720907) (lf 3441009) (lf 846774590507466800) (lf 86321394720907)) (node (lf 129205167055019) (lf 963862685005709336) (lf 129205167055019) (lf 129205167055019)) (node (lf 8191291231262545068174) (lf 9150566947541339553850) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175194343) (lf 765686706665242632) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161240211) (lf 927831143905607708) (lf 990889782341763122) (lf 14161240211)) (node (lf 103366442385556) (lf 6420223628153316507676) (lf 103366442385556) (lf 103366442385556)) (node (lf 5704818709) (lf 945830694914506760) (lf 5704818709) (lf 5704818709)) (node (lf 16712122552) (lf 6789068428839538032652) (lf 16712122552) (lf 16712122552))) (node (node (lf 85837127663781805736280084) (lf 1135007172595253302) (lf 8707809066472044118084) (lf 85837127663781805736280084)) (node (lf 68723839311931) (lf 7084387486198430908456) (lf 68723839311931) (lf 68723839311931)) (node (lf 1810525) (lf 1062954526829281322) (lf 1810525) (lf 1810525)) (node (lf 3195139) (lf 8707800028486463782924) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10134560903) (lf 3342661) (lf 7453367401470543560740) (lf 10134560903)) (node (lf 15369281669) (lf 9664299024) (lf 15369281669) (lf 15369281669)) (node (lf 99740291233317385855918146) (lf 123159530176596) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1892455) (lf 990907373118521426) (lf 1892455) (lf 1892455))) (node (node (lf 5301985295) (lf 3506557) (lf 909834881834975280) (lf 5301985295)) (node (lf 131403384971431) (lf 16643981336) (lf 131403384971431) (lf 131403384971431)) (node (lf 7583965261) (lf 9298276011418640646208) (lf 7583965261) (lf 7583965261)) (node (lf 13577312605488510795824) (lf 74774575710216) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10537312389) (lf 11678277678) (lf 8707755016679445807160) (lf 10537312389)) (node (lf 7010591510958326464662) (lf 138548935098396) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5839151175) (lf 12818939916) (lf 5839151175) (lf 5839151175)) (node (lf 9298289549712696230074) (lf 765688905688498188) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121506572181645) (lf 1116999922857476160) (lf 8117504252211544850506) (lf 121506572181645)) (node (lf 1564735) (lf 1116985074618302504) (lf 1564735) (lf 1564735)) (node (lf 105181121531399715726983196) (lf 129755190755376) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 3195157) (lf 7748398204264028389396) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1106053) (lf 3326245) (lf 103364025614356) (lf 1106053)) (node (lf 1564833) (lf 1135020368882270286) (lf 1062964968565866578) (lf 1564833)) (node (lf 106115624304800) (lf 131953073193006) (lf 106115624304800) (lf 106115624304800)) (node (lf 1843423) (lf 945860937456959544) (lf 1843423) (lf 1843423))) (node (node (lf 756683911430455428) (lf 3391835) (lf 6936777503711955402790) (lf 756683911430455428)) (node (lf 1384489) (lf 954842291477512208) (lf 1384489) (lf 1384489)) (node (lf 42336231399437) (lf 8264961095818015064110) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943787) (lf 7453115184498247565320) (lf 16040943787) (lf 16040943787))) (node (node (lf 82209907429036952849072140) (lf 107212852920344) (lf 14764703792) (lf 82209907429036952849072140)) (node (lf 11216124826914795094032) (lf 113254932774936) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 102158438020456222141603906) (lf 1135039055815114828) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1126035163082014898) (lf 7748515291257270468616) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 1677893641) (lf 15033720928) (lf 8707746011679214305340) (lf 1677893641)) (node (lf 136902151184567) (lf 9298167905236374257692) (lf 136902151184567) (lf 136902151184567)) (node (lf 8120885273) (lf 990873288258060308) (lf 8120885273) (lf 8120885273)) (node (lf 1056879) (lf 7674674273965792755724) (lf 1056879) (lf 1056879)))) (node (node (node (lf 872488965) (lf 3162419) (lf 936830094138802196) (lf 872488965)) (node (lf 2214797329) (lf 1080987066810892384) (lf 2214797329) (lf 2214797329)) (node (lf 116561454579844) (lf 136351925076026) (lf 116561454579844) (lf 116561454579844)) (node (lf 106994141370981130044981282) (lf 1062954528037240892) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11476787339) (lf 3514795) (lf 11408900138) (lf 11476787339)) (node (lf 828755251310133384) (lf 963856087935844376) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1695823) (lf 9150548926545760272430) (lf 1695823) (lf 1695823)) (node (lf 131957302051044) (lf 738665108900970504) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1543675923) (lf 117658683621400) (lf 7453376416366379712562) (lf 1543675923)) (node (lf 12416606357) (lf 1008923970718318616) (lf 12416606357) (lf 12416606357)) (node (lf 7852433491) (lf 9298167939321234718810) (lf 7852433491) (lf 7852433491)) (node (lf 16712130743) (lf 8707809033486695284744) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698111115) (lf 1008913530592428078) (lf 7453376426261984362564) (lf 14698111115)) (node (lf 103916399583387) (lf 138549740404776) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584825608357357895706) (lf 105014367256612) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658067577) (lf 8707745985290935238668) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13221601413) (lf 3350935) (lf 846766893926055972) (lf 13221601413)) (node (lf 1351843) (lf 92368640737296) (lf 1351843) (lf 1351843)) (node (lf 581701) (lf 16107044940) (lf 581701) (lf 581701)) (node (lf 8929278100447367282850) (lf 13288333382) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 79174300680324) (lf 3539313) (lf 846777889042399280) (lf 79174300680324)) (node (lf 1053937981793255562) (lf 1134999473395925016) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1712209) (lf 963875879145537600) (lf 1712209) (lf 1712209)) (node (lf 16040943791) (lf 7674611221371986198536) (lf 16040943791) (lf 16040943791))) (node (node (lf 15944596496403) (lf 981891931620196380) (lf 8117414170323392626744) (lf 15944596496403)) (node (lf 65424633258023) (lf 8855193845887406506012) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327672045589) (lf 1062924286098661384) (lf 64327672045589) (lf 64327672045589)) (node (lf 8389615707) (lf 8117234002149041668108) (lf 8389615707) (lf 8389615707))) (node (node (lf 86322065875085) (lf 1008908582051905594) (lf 990899677946413124) (lf 86322065875085)) (node (lf 1423205656064114716) (lf 864783492532666408) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 51133398294605) (lf 105015977410608) (lf 51133398294605) (lf 51133398294605)) (node (lf 3326211) (lf 8707854071681992327180) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355835527) (lf 3162443) (lf 108862657576996) (lf 13355835527)) (node (lf 56628540153895) (lf 119856431841296) (lf 56628540153895) (lf 56628540153895)) (node (lf 99740291233317385788735498) (lf 119861129461846) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911015) (lf 14765514844) (lf 16040911015) (lf 16040911015))) (node (node (lf 13892722831) (lf 3408255) (lf 13153894448) (lf 13892722831)) (node (lf 1071961176664260774) (lf 963865983540641816) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62127843418129) (lf 963886874261880908) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192107217) (lf 8117369107938839773192) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 954848892909928580) (lf 12483584058) (lf 909828287583830072) (lf 954848892909928580)) (node (lf 9076653868811560468630) (lf 9297978754052024352796) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116164759) (lf 738671709124853780) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727329366109) (lf 828739301008605196) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8117288054694580748428) (lf 117660831105100) (lf 8707809069770579001418) (lf 8117288054694580748428)) (node (lf 516143) (lf 7896161319033439420456) (lf 516143) (lf 516143)) (node (lf 139103053766869) (lf 882810542271004722) (lf 139103053766869) (lf 139103053766869)) (node (lf 3375389) (lf 882786895388868628) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1597573) (lf 3424553) (lf 7748515297854340235284) (lf 1597573)) (node (lf 1564827) (lf 1117009268907638868) (lf 1564827) (lf 1564827)) (node (lf 581699) (lf 105565330604086) (lf 581699) (lf 581699)) (node (lf 1843297) (lf 12819300408) (lf 1843297) (lf 1843297))) (node (node (lf 1138699) (lf 3539291) (lf 103365233573926) (lf 1138699)) (node (lf 31339370061863) (lf 1080943082922934288) (lf 31339370061863) (lf 31339370061863)) (node (lf 51132727140421) (lf 8265006131814288850990) (lf 51132727140421) (lf 51132727140421)) (node (lf 1941613) (lf 76974940848136) (lf 1941613) (lf 1941613))) (node (node (lf 114908697059469) (lf 107214061027352) (lf 950320) (lf 114908697059469)) (node (lf 11289668611578869858322) (lf 123151745384472) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 133605092925651) (lf 8855446074954330406990) (lf 133605092925651) (lf 133605092925651)) (node (lf 13724936103172250681428) (lf 882780301540491272) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 1946378259) (lf 16107044931) (lf 8117477222917199183932) (lf 1946378259)) (node (lf 16711622825) (lf 95668786282536) (lf 16711622825) (lf 16711622825)) (node (lf 991317) (lf 105013293514772) (lf 991317) (lf 991317)) (node (lf 974959) (lf 7231970430594467725324) (lf 974959) (lf 974959)))) (node (node (node (lf 1409392645) (lf 3359031) (lf 120956211920916) (lf 1409392645)) (node (lf 6509830161) (lf 1135030262339436640) (lf 6509830161) (lf 6509830161)) (node (lf 5839118407) (lf 116561118134336) (lf 5839118407) (lf 5839118407)) (node (lf 1876163) (lf 945863680263340100) (lf 1876163) (lf 1876163))) (node (node (lf 13624500363) (lf 3342691) (lf 103365502009386) (lf 13624500363)) (node (lf 101166412513416) (lf 1134992876326060056) (lf 101166412513416) (lf 101166412513416)) (node (lf 100949364644900102929432590) (lf 9298276001523035996206) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1957999) (lf 7748371176069194350600) (lf 1957999) (lf 1957999))) (node (node (lf 5570453523) (lf 123158389325848) (lf 8117477217419641045042) (lf 5570453523)) (node (lf 12685090981) (lf 1008926169741606936) (lf 12685090981) (lf 12685090981)) (node (lf 51132995624981) (lf 105012487651336) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577781943) (lf 990866692597579784) (lf 16577781943) (lf 16577781943))) (node (node (lf 15944730714125) (lf 864791194952532022) (lf 7748542345840383574084) (lf 15944730714125)) (node (lf 138001260044443) (lf 8264925063722461151272) (lf 138001260044443) (lf 138001260044443)) (node (lf 138003542139083) (lf 860285396771553322) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658034801) (lf 7674755338759085572108) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 7231862348606289805445) (lf 3473729) (lf 7231925407792333471780) (lf 7231862348606289805445)) (node (lf 1351717) (lf 7822176171160722800656) (lf 1351717) (lf 1351717)) (node (lf 581641) (lf 117661569302606) (lf 581641) (lf 581641)) (node (lf 7315693605) (lf 990902975072010314) (lf 7315693605) (lf 7315693605))) (node (node (lf 1171471) (lf 3309941) (lf 1062950674377408560) (lf 1171471)) (node (lf 26941189349415) (lf 12885426200) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535523155985) (lf 1135012667535753280) (lf 44535523155985) (lf 44535523155985)) (node (lf 8855513644349823500462) (lf 801715503818473480) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 83418980732527781374738436) (lf 11274616867) (lf 7453367412465659838520) (lf 83418980732527781374738436)) (node (lf 93696104730989123407757334) (lf 105563585773596) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 117112149942421) (lf 860285394758287372) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980599019) (lf 7231862344203410636812) (lf 16980599019) (lf 16980599019))) (node (node (lf 121506572230797) (lf 105564055633984) (lf 111063962566726) (lf 121506572230797)) (node (lf 12685107357) (lf 8265006128515753967656) (lf 12685107357) (lf 12685107357)) (node (lf 53332555767885) (lf 111063492804656) (lf 53332555767885) (lf 53332555767885)) (node (lf 3293453) (lf 7748371182666264117268) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1122313) (lf 3359055) (lf 945846089486581796) (lf 1122313)) (node (lf 100617059377319) (lf 138548129792016) (lf 100617059377319) (lf 100617059377319)) (node (lf 129207314768011) (lf 123159932829786) (lf 129207314768011) (lf 129207314768011)) (node (lf 1108016365720617126) (lf 120959097798748) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 13892706439) (lf 107212047581200) (lf 936859778536783920) (lf 13892706439)) (node (lf 35737416622121) (lf 1135002771930857496) (lf 35737416622121) (lf 35737416622121)) (node (lf 62128917192721) (lf 1135023662652096588) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175169744) (lf 101164197019656) (lf 16175169744) (lf 16175169744))) (node (node (lf 3691192343) (lf 622627) (lf 115461069619256) (lf 3691192343)) (node (lf 66524816023607) (lf 8855301932278463594524) (lf 66524816023607) (lf 66524816023607)) (node (lf 1108007568553951382) (lf 860285395295158292) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 114852675792889672658288700) (lf 936825693676109836) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8117414157133615890572) (lf 136352529055820) (lf 13556940874) (lf 8117414157133615890572)) (node (lf 1564847) (lf 8265105207707556298792) (lf 1564847) (lf 1564847)) (node (lf 123709890928797) (lf 936853737799548978) (lf 123709890928797) (lf 123709890928797)) (node (lf 3522845) (lf 9932505108) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 90117) (lf 3490079) (lf 7674647256766074994708) (lf 90117)) (node (lf 221199) (lf 981897979403911246) (lf 129756331606096) (lf 221199)) (node (lf 96718788228421268288241696) (lf 100067235512366) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1135030266232520860) (lf 105015306780722) (lf 1135030266232520860) (lf 1135030266232520860))) (node (node (lf 2751602697) (lf 3162451) (lf 6936741474914936373286) (lf 2751602697)) (node (lf 100617059360903) (lf 9150368766067990708240) (lf 100617059360903) (lf 100617059360903)) (node (lf 8634058124478159274122) (lf 136354475212896) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742763) (lf 129755190820972) (lf 7315742763) (lf 7315742763))) (node (node (lf 26939175854089) (lf 927831143100301328) (lf 990906273405468720) (lf 26939175854089)) (node (lf 62125695688721) (lf 1135009369000722456) (lf 62125695688721) (lf 62125695688721)) (node (lf 131956429430990) (lf 1008926169741606988) (lf 131956429430990) (lf 131956429430990)) (node (lf 7852679219) (lf 7748479262460251439112) (lf 7852679219) (lf 7852679219))) (node (node (lf 12282159239) (lf 13826023502) (lf 129754720993336) (lf 12282159239)) (node (lf 66524816023593) (lf 9150539909450900865052) (lf 66524816023593) (lf 66524816023593)) (node (lf 8120885333) (lf 882786897200971796) (lf 8120885333) (lf 8120885333)) (node (lf 139104127525053) (lf 7231925394598193938444) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1204363) (lf 3326251) (lf 108861583835156) (lf 1204363)) (node (lf 1826959) (lf 1117010366271782998) (lf 1826959) (lf 1826959)) (node (lf 1663171) (lf 136351656640566) (lf 1663171) (lf 1663171)) (node (lf 123709958095008) (lf 882808887433527356) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 2885804043) (lf 3342685) (lf 114360350015526) (lf 2885804043)) (node (lf 31338833158153) (lf 8855401004873196158992) (lf 31338833158153) (lf 31338833158153)) (node (lf 59928820162573) (lf 1080959575597350958) (lf 59928820162573) (lf 59928820162573)) (node (lf 13429788193594314408012) (lf 6936642379230459625480) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 114909770817673) (lf 105564055535640) (lf 103366038880306) (lf 114909770817673)) (node (lf 16308953267) (lf 981897974504865816) (lf 16308953267) (lf 16308953267)) (node (lf 8043744303020015894674) (lf 9150666041026793046100) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147479) (lf 8707773004689676255240) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537361555) (lf 16644595832) (lf 114361826410556) (lf 10537361555)) (node (lf 67624059232299) (lf 113260972589096) (lf 67624059232299) (lf 67624059232299)) (node (lf 8120967193) (lf 882795693293994020) (lf 8120967193) (lf 8120967193)) (node (lf 2056383) (lf 103363488743436) (lf 2056383) (lf 2056383)))) (node (node (node (lf 4630814725) (lf 3391803) (lf 747687701318516772) (lf 4630814725)) (node (lf 12953329809) (lf 9663873040) (lf 12953329809) (lf 12953329809)) (node (lf 127008023109831) (lf 136352327729216) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892515) (lf 1062957277017636932) (lf 1892515) (lf 1892515))) (node (node (lf 42333143965709) (lf 3342701) (lf 8707755008982864412714) (lf 42333143965709)) (node (lf 10994736874783047434250) (lf 92364077334552) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 131405666967695) (lf 9298113876334496874550) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449927727) (lf 91268592222216) (lf 7449927727) (lf 7449927727))) (node (node (lf 12013723795) (lf 10940022812) (lf 115460666966066) (lf 12013723795)) (node (lf 103366442500244) (lf 1117024657037197336) (lf 103366442500244) (lf 103366442500244)) (node (lf 7852499029) (lf 860290892048072712) (lf 7852499029) (lf 7852499029)) (node (lf 8121131065) (lf 6272559594774731063308) (lf 8121131065) (lf 8121131065))) (node (node (lf 51131384569877) (lf 1008906383028650038) (lf 8707800059272789360708) (lf 51131384569877)) (node (lf 9224227823600260169882) (lf 8264961092519480180776) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029675162) (lf 945849386612178986) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8657838145) (lf 909804098328018956) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4765048839) (lf 3227973) (lf 103365099356196) (lf 4765048839)) (node (lf 1315106069256880132) (lf 100065222246416) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1663051) (lf 138552290541646) (lf 1663051) (lf 1663051)) (node (lf 15906676901) (lf 13959422032) (lf 15906676901) (lf 15906676901))) (node (node (lf 5301723147) (lf 3219847) (lf 1062952873400696880) (lf 5301723147)) (node (lf 91277957943850287122137102) (lf 14630469656) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 53331750412305) (lf 8855446067257749012544) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129722499121) (lf 990866690986606600) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10537312403) (lf 1008898686447255592) (lf 8707746009480191049784) (lf 10537312403)) (node (lf 135802102669479) (lf 123155772080156) (lf 135802102669479) (lf 135802102669479)) (node (lf 990909030104334484) (lf 882782499154460684) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16846250203) (lf 6936723446222775697420) (lf 16846250203) (lf 16846250203))) (node (node (lf 103914654638221) (lf 1008911880586788928) (lf 8707854103567829532742) (lf 103914654638221)) (node (lf 139101174472861) (lf 963862685006004264) (lf 139101174472861) (lf 139101174472861)) (node (lf 68725718556701) (lf 120959097602096) (lf 68725718556701) (lf 68725718556701)) (node (lf 3490065) (lf 7231889370199221420052) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 155655) (lf 3227941) (lf 101165002326036) (lf 155655)) (node (lf 1319067) (lf 1080977173353726030) (lf 990907374527807570) (lf 1319067)) (node (lf 869299194305118368) (lf 113261375242286) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 778331) (lf 891817741928415288) (lf 778331) (lf 778331))) (node (node (lf 92918464454789) (lf 3342675) (lf 936839987327270950) (lf 92918464454789)) (node (lf 8486285992611741450374) (lf 8265006115321614434320) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535388921869) (lf 138555109113976) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906726091) (lf 630578717843881992) (lf 15906726091) (lf 15906726091))) (node (node (lf 44533509398537) (lf 1008913528579162128) (lf 990907372917112880) (lf 44533509398537)) (node (lf 62126769446929) (lf 1080969471201902616) (lf 62126769446929) (lf 62126769446929)) (node (lf 131956429430928) (lf 1117015860944044108) (lf 131956429430928) (lf 131956429430928)) (node (lf 16846315731) (lf 846751504521461768) (lf 16846315731) (lf 16846315731))) (node (node (lf 13745439023113) (lf 14362894422) (lf 7748515319844572790844) (lf 13745439023113)) (node (lf 12416639145) (lf 8265123215508996046876) (lf 12416639145) (lf 12416639145)) (node (lf 6510272537) (lf 909808494965243924) (lf 6510272537) (lf 6510272537)) (node (lf 1139548160517701820) (lf 7231952416195958210572) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1597587) (lf 3178801) (lf 7748569341049868779540) (lf 1597587)) (node (lf 2214830097) (lf 1117012567442522202) (lf 2214830097) (lf 2214830097)) (node (lf 97926681115943859833552900) (lf 116560715481146) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942181) (lf 12616982588) (lf 942181) (lf 942181))) (node (node (lf 10403029131) (lf 3440993) (lf 129753513033766) (lf 10403029131)) (node (lf 92919941079177) (lf 837755296490422296) (lf 92919941079177) (lf 92919941079177)) (node (lf 59929625468941) (lf 9150539919346505515054) (lf 59929625468941) (lf 59929625468941)) (node (lf 139104396091621) (lf 81372987424776) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 936836693155233928) (lf 113262784528408) (lf 107764085456946) (lf 936836693155233928)) (node (lf 8929061901273685835922) (lf 1008922871206674456) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1744981) (lf 9298167937122211463254) (lf 1744981) (lf 1744981)) (node (lf 16712130803) (lf 8707800026287440527368) (lf 16712130803) (lf 16712130803))) (node (node (lf 12550627475) (lf 927848737299611694) (lf 8707854098070271393852) (lf 12550627475)) (node (lf 94905178124558541550600218) (lf 123156577386536) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51133398278219) (lf 11006369828) (lf 51133398278219) (lf 51133398278219)) (node (lf 1958111) (lf 7748515293456293724172) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13221568645) (lf 3178813) (lf 765702099828031524) (lf 13221568645)) (node (lf 319523) (lf 1080943082922508304) (lf 319523) (lf 319523)) (node (lf 1035945575395639430) (lf 14362001484) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990851) (lf 945864779774967878) (lf 1990851) (lf 1990851))) (node (node (lf 86321394720901) (lf 3457393) (lf 882803388063301680) (lf 86321394720901)) (node (lf 129205167022219) (lf 1008898681950502936) (lf 129205167022219) (lf 129205167022219)) (node (lf 8781650092566125297806) (lf 9298239979323086733370) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194319) (lf 6936741458422261956616) (lf 16175194319) (lf 16175194319))) (node (node (lf 14161436819) (lf 927848736091652124) (lf 129754318340146) (lf 14161436819)) (node (lf 1499191) (lf 6862945485923151052828) (lf 1499191) (lf 1499191)) (node (lf 7852433429) (lf 990866691188293640) (lf 7852433429) (lf 7852433429)) (node (lf 16712122552) (lf 7231790286609372577804) (lf 16712122552) (lf 16712122552))) (node (node (lf 85837127663781805736280076) (lf 864793393975787578) (lf 945863681672626244) (lf 85837127663781805736280076)) (node (lf 68723570860061) (lf 7822257249148155150376) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555817037) (lf 105014769909802) (lf 53332555817037) (lf 53332555817037)) (node (lf 3260675) (lf 115458116829196) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208302727) (lf 3162439) (lf 107763145932836) (lf 11208302727)) (node (lf 1026913085091496068) (lf 113259361976336) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 99739700883462732043010058) (lf 131955623329876) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449927719) (lf 14094426194) (lf 7449927719) (lf 7449927719))) (node (node (lf 9731956875) (lf 3539325) (lf 936856480001851440) (lf 9731956875)) (node (lf 131403384971407) (lf 16912449560) (lf 131403384971407) (lf 131403384971407)) (node (lf 5436448785) (lf 954876376337989708) (lf 5436448785) (lf 5436448785)) (node (lf 111225898279995991998988336) (lf 7305712368694143107080) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 117108525670533) (lf 11677491246) (lf 8117477220718175928376) (lf 117108525670533)) (node (lf 9076653869361651925158) (lf 7084333436405832597532) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5839151127) (lf 9396019212) (lf 5839151127) (lf 5839151127)) (node (lf 2072701) (lf 7231889365801174908940) (lf 2072701) (lf 2072701))) (node (node (lf 121508719730837) (lf 1135012670153392192) (lf 114362765934666) (lf 121508719730837)) (node (lf 532543) (lf 1134999473396219944) (lf 532543) (lf 532543)) (node (lf 123709890978005) (lf 12818743344) (lf 123709890978005) (lf 123709890978005)) (node (lf 3277077) (lf 8117333085738890510356) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138821) (lf 3162407) (lf 7305793440084505690132) (lf 1138821)) (node (lf 1826977) (lf 963886881576763476) (lf 129757136912476) (lf 1826977)) (node (lf 106115624272032) (lf 136351119769646) (lf 106115624272032) (lf 106115624272032)) (node (lf 1827035) (lf 945857083193573432) (lf 1827035) (lf 1827035))) (node (node (lf 92368171745412) (lf 3440987) (lf 8117396146029278461990) (lf 92368171745412)) (node (lf 26940786663461) (lf 963849490866470928) (lf 26940786663461) (lf 26940786663461)) (node (lf 59929625469003) (lf 9297978763947629002798) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846250187) (lf 7674476113383164837896) (lf 16846250187) (lf 16846250187))) (node (node (lf 82209907429036952849072136) (lf 1335320) (lf 1062970465587003440) (lf 82209907429036952849072136)) (node (lf 11216124835161333678096) (lf 116553870311448) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 102158438002440724053245970) (lf 8043735292514105196622) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727597867123) (lf 8117450172732132589576) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3825410069) (lf 15033983072) (lf 7453376421863937851452) (lf 3825410069)) (node (lf 136901614297257) (lf 9150666010240467468316) (lf 136901614297257) (lf 136901614297257)) (node (lf 794709) (lf 12819005460) (lf 794709) (lf 794709)) (node (lf 1056863) (lf 8117396131735627300876) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1409359877) (lf 3227955) (lf 8117513229723985657876) (lf 1409359877)) (node (lf 4362346521) (lf 1080987068958376032) (lf 4362346521) (lf 4362346521)) (node (lf 125357547602052) (lf 138550948364346) (lf 125357547602052) (lf 125357547602052)) (node (lf 1892581) (lf 105015977869372) (lf 1892581) (lf 1892581))) (node (node (lf 13624270987) (lf 3539297) (lf 6936777505910978658346) (lf 13624270987)) (node (lf 101166412513444) (lf 981870486713761816) (lf 101166412513444) (lf 101166412513444)) (node (lf 100949364644900102929465414) (lf 8855446057362144362542) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 138554573168874) (lf 7231862342004387381256) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 1812111379) (lf 117660831105048) (lf 7748524321546269409330) (lf 1812111379)) (node (lf 12685041829) (lf 1080981565829988376) (lf 12685041829) (lf 12685041829)) (node (lf 5704933397) (lf 9150666047623862812768) (lf 5704933397) (lf 5704933397)) (node (lf 16577880279) (lf 945830696323792904) (lf 16577880279) (lf 16577880279))) (node (node (lf 14698373275) (lf 1116999921649516590) (lf 108864805060676) (lf 14698373275)) (node (lf 138001394393259) (lf 6715398561528040243240) (lf 138001394393259) (lf 138001394393259)) (node (lf 121510733439179) (lf 945847187588923430) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658067569) (lf 882782500563746828) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 11074183301) (lf 3375425) (lf 936838887815643172) (lf 11074183301)) (node (lf 1368227) (lf 6420223621556246741008) (lf 1368227) (lf 1368227)) (node (lf 4765294601) (lf 16643981388) (lf 4765294601) (lf 4765294601)) (node (lf 1876069) (lf 108864469893190) (lf 1876069) (lf 1876069))) (node (node (lf 85771571798154) (lf 3178869) (lf 882806686598234160) (lf 85771571798154)) (node (lf 1053944578863022218) (lf 11677319192) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5436465229) (lf 1008911876090331200) (lf 5436465229) (lf 5436465229)) (node (lf 16040911055) (lf 93467615510536) (lf 16040911055) (lf 16040911055))) (node (node (lf 15944596496389) (lf 1008913529384468508) (lf 103366441533496) (lf 15944596496389)) (node (lf 93694038668630720082395158) (lf 9297915703657241051164) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327135043605) (lf 105012488208392) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389615675) (lf 81373255860236) (lf 8389615675) (lf 8389615675))) (node (node (lf 103914386186389) (lf 1008913531397734458) (lf 129755526299716) (lf 103914386186389)) (node (lf 1423205656265465884) (lf 7600923341861002149928) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 68725718605901) (lf 103360468844592) (lf 68725718605901) (lf 68725718605901)) (node (lf 3358983) (lf 129751768203276) (lf 3358983) (lf 3358983)))) (node (node (node (lf 11208417415) (lf 3244363) (lf 111061680865316) (lf 11208417415)) (node (lf 30239724199943) (lf 123154966773776) (lf 30239724199943) (lf 30239724199943)) (node (lf 129207314800843) (lf 123159664394326) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577781959) (lf 14764728412) (lf 16577781959) (lf 16577781959))) (node (node (lf 11745222795) (lf 3441023) (lf 1062957271447273520) (lf 11745222795)) (node (lf 1071961176664260750) (lf 1008901980485435416) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7584096337) (lf 1008922871206674508) (lf 7584096337) (lf 7584096337)) (node (lf 16175186156) (lf 97865662087176) (lf 16175186156) (lf 16175186156))) (node (node (lf 1237015) (lf 13087752250) (lf 8117504242315940200504) (lf 1237015)) (node (lf 1515577) (lf 9150422815860589019164) (lf 1515577) (lf 1515577)) (node (lf 135804116066455) (lf 747678908379611156) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329366077) (lf 846753699786522636) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8117414157133615939732) (lf 119859854393420) (lf 120959835799626) (lf 8117414157133615939732)) (node (lf 1581247) (lf 8265096200508301541416) (lf 1581247) (lf 1581247)) (node (lf 121510733455517) (lf 882803389875388466) (lf 121510733455517) (lf 121510733455517)) (node (lf 3391773) (lf 936830091722620948) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138823) (lf 3162411) (lf 8117450179329202356244) (lf 1138823)) (node (lf 1826971) (lf 981902379597906006) (lf 1826971) (lf 1826971)) (node (lf 614467) (lf 12214435894) (lf 614467) (lf 614467)) (node (lf 6510321745) (lf 12348809272) (lf 6510321745) (lf 6510321745))) (node (node (lf 1006739467) (lf 3178845) (lf 107763280150566) (lf 1006739467)) (node (lf 26940786663433) (lf 1116971880478769168) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928820162629) (lf 8855301942174068244526) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727060930667) (lf 8707493781512778776584) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 114908697059465) (lf 100066497314840) (lf 129750157590576) (lf 114908697059465)) (node (lf 11289920813158002606098) (lf 131948912148504) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 118211795902611) (lf 8265105231896812109908) (lf 118211795902611) (lf 118211795902611)) (node (lf 13724918087124272316500) (lf 108860778528776) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1946378251) (lf 16107724912) (lf 111063291478076) (lf 1946378251)) (node (lf 136902151184553) (lf 100066832859176) (lf 136902151184553) (lf 136902151184553)) (node (lf 696345) (lf 765702102982148132) (lf 696345) (lf 696345)) (node (lf 909407) (lf 7305757406889440149516) (lf 909407) (lf 909407)))) (node (node (node (lf 2483134469) (lf 3424567) (lf 8707854076080038838292) (lf 2483134469)) (node (lf 6510092321) (lf 1117024662070427760) (lf 6510092321) (lf 6510092321)) (node (lf 6912860231) (lf 117660629778496) (lf 6912860231) (lf 6912860231)) (node (lf 1876131) (lf 990899676537126980) (lf 1876131) (lf 1876131))) (node (node (lf 7453250302387237781643) (lf 3178861) (lf 7453367404769078444074) (lf 7453250302387237781643)) (node (lf 101166412497032) (lf 11274616856) (lf 101166412497032) (lf 101166412497032)) (node (lf 114912858300615) (lf 9297996782744185028662) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584211051) (lf 8117306057544056471560) (lf 7584211051) (lf 7584211051))) (node (node (lf 10134659219) (lf 131954482479128) (lf 111062620389426) (lf 10134659219)) (node (lf 12685090965) (lf 1080983764853276696) (lf 12685090965) (lf 12685090965)) (node (lf 64327135158341) (lf 74773166424072) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577650871) (lf 129751499767816) (lf 16577650871) (lf 16577650871))) (node (node (lf 33537051025429) (lf 878307492667850806) (lf 8117477227315245695044) (lf 33537051025429)) (node (lf 7010609527555859234970) (lf 8855220874082240544808) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 121510733373595) (lf 860288695306485802) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658034785) (lf 7748542315054057996300) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1105927) (lf 3506497) (lf 7305712384087305895972) (lf 1105927)) (node (lf 1315073083908046852) (lf 8264898028930557345808) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 663621) (lf 119860592590926) (lf 663621) (lf 663621)) (node (lf 7852564549) (lf 13557555274) (lf 7852564549) (lf 7852564549))) (node (node (lf 1140973579) (lf 3342709) (lf 882808885621522480) (lf 1140973579)) (node (lf 26941189316623) (lf 622616) (lf 26941189316623) (lf 26941189316623)) (node (lf 6510223439) (lf 9150539929242110165056) (lf 6510223439) (lf 6510223439)) (node (lf 1974385) (lf 828737101985349640) (lf 1974385) (lf 1974385))) (node (node (lf 10182981046451145187346) (lf 11275624488) (lf 7674728341350577111096) (lf 10182981046451145187346)) (node (lf 101717107957927) (lf 10469605404) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510330671253) (lf 860288693293219852) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980599003) (lf 7453223273088327909388) (lf 16980599003) (lf 16980599003))) (node (node (lf 121508719730843) (lf 927847087293972544) (lf 8707773038774536716358) (lf 121508719730843)) (node (lf 16980091067) (lf 8855301938875533361192) (lf 16980091067) (lf 16980091067)) (node (lf 68725987057749) (lf 111057050353712) (lf 68725987057749) (lf 68725987057749)) (node (lf 3326221) (lf 90169885884436) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1677795335) (lf 3408207) (lf 120957285662756) (lf 1677795335)) (node (lf 96218610196615) (lf 7084333429808762830864) (lf 96218610196615) (lf 96218610196615)) (node (lf 1053962173398212802) (lf 131956025983066) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1925227) (lf 15839256684) (lf 1925227) (lf 1925227))) (node (node (lf 13892968591) (lf 10939924496) (lf 990902974870536240) (lf 13892968591)) (node (lf 26941189333009) (lf 864791188308672536) (lf 26941189333009) (lf 26941189333009)) (node (lf 132506252353743) (lf 1008923970718318668) (lf 132506252353743) (lf 132506252353743)) (node (lf 1990771) (lf 7231970428395444469768) (lf 1990771) (lf 1990771))) (node (node (lf 5838675991) (lf 1335372) (lf 945857084602859576) (lf 5838675991)) (node (lf 31339772715033) (lf 9150449837458353291292) (lf 31339772715033) (lf 31339772715033)) (node (lf 1108007568553853078) (lf 860288693830090772) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 114852675792889672121417788) (lf 990868890009862156) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 270363) (lf 138549404860492) (lf 115462680232016) (lf 270363)) (node (lf 1581121) (lf 9150548923247225389096) (lf 1581121) (lf 1581121)) (node (lf 139103322218653) (lf 945860937054306354) (lf 139103322218653) (lf 139103322218653)) (node (lf 3359007) (lf 81371645476884) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 155653) (lf 3522847) (lf 97866467393556) (lf 155653)) (node (lf 188431) (lf 1008919577168183374) (lf 13959594064) (lf 188431)) (node (lf 96718788228421268288176160) (lf 102266258800686) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1135028616763703452) (lf 860290895269298232) (lf 1135028616763703452) (lf 1135028616763703452))) (node (node (lf 2751668233) (lf 3227987) (lf 8707628905994274553894) (lf 2751668233)) (node (lf 127005875364007) (lf 9297942718657935556624) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388921925) (lf 138553498501216) (lf 44535388921925) (lf 44535388921925)) (node (lf 7181262891) (lf 5460866824533992112136) (lf 7181262891) (lf 7181262891))) (node (node (lf 26939175837705) (lf 954870333050617872) (lf 13959299120) (lf 26939175837705)) (node (lf 35737416572945) (lf 105558217064472) (lf 35737416572945) (lf 35737416572945)) (node (lf 123159329751184) (lf 1117012562409111628) (lf 123159329751184) (lf 123159329751184)) (node (lf 7718199347) (lf 8117414143935113560072) (lf 7718199347) (lf 7718199347))) (node (node (lf 14429642887) (lf 14228414548) (lf 12348981304) (lf 14429642887)) (node (lf 66524816023577) (lf 8265105201110486532124) (lf 66524816023577) (lf 66524816023577)) (node (lf 5839167513) (lf 891817739512496148) (lf 5839167513) (lf 5839167513)) (node (lf 139105000063196) (lf 7305712370893166362636) (lf 139105000063196) (lf 139105000063196)))) (node (node (node (lf 1335435) (lf 3359023) (lf 8117477200926966628372) (lf 1335435)) (node (lf 8191210140627507527822) (lf 1117010368419266646) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1728707) (lf 138550679928886) (lf 1728707) (lf 1728707)) (node (lf 1013431976714698912) (lf 909832140706365500) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 2885902347) (lf 3318163) (lf 8707800042780114944038) (lf 2885902347)) (node (lf 31339370061833) (lf 9298122862643030704144) (lf 31339370061833) (lf 31339370061833)) (node (lf 59929625468997) (lf 1116988373153185838) (lf 59929625468997) (lf 59929625468997)) (node (lf 13429788191944845590604) (lf 7231790284410349322248) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 720655664502898824) (lf 107215269134360) (lf 7305793456577180106802) (lf 720655664502898824)) (node (lf 12550824083) (lf 1008919572671741976) (lf 12550824083) (lf 12550824083)) (node (lf 8929188018558074372242) (lf 9298239993616737894484) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121147447) (lf 909801899304763400) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537361547) (lf 16912769148) (lf 8707800054874742849596) (lf 10537361547)) (node (lf 32439015923739) (lf 116559507521576) (lf 32439015923739) (lf 32439015923739)) (node (lf 991257) (lf 909817291058266148) (lf 991257) (lf 991257)) (node (lf 2023663) (lf 8707709956493916209164) (lf 2023663) (lf 2023663)))) (node (node (node (lf 9463472261) (lf 3440955) (lf 6936723459416915230756) (lf 9463472261)) (node (lf 15100813457) (lf 783705503086870544) (lf 15100813457) (lf 15100813457)) (node (lf 1035945575865442498) (lf 138551351017536) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1990891) (lf 1062957271447494724) (lf 1990891) (lf 1990891))) (node (node (lf 9887797105876965343236) (lf 3285391) (lf 114360618450986) (lf 9887797105876965343236)) (node (lf 10994736881380117200906) (lf 927833887449874456) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 131405532717255) (lf 9150449853951027707962) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449731119) (lf 8707610875103090622472) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161207443) (lf 13087506460) (lf 945853786067976242) (lf 14161207443)) (node (lf 101167016476820) (lf 1135039055815114776) (lf 101167016476820) (lf 101167016476820)) (node (lf 6241820693) (lf 846751503112175624) (lf 6241820693) (lf 6241820693)) (node (lf 2040054) (lf 666609713886167052) (lf 2040054) (lf 2040054))) (node (node (lf 51131384569869) (lf 1008913531129298998) (lf 8117513256112264724548) (lf 51131384569869)) (node (lf 1548349) (lf 8855256902879259574312) (lf 1548349) (lf 1548349)) (node (lf 9224371956933029609626) (lf 990896932791222314) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162371) (lf 8117504218126684389388) (lf 3162371) (lf 3162371)))) (node (node (node (lf 79187223900077411688054791) (lf 3260741) (lf 8707709969688055742500) (lf 79187223900077411688054791)) (node (lf 11342749829) (lf 102264245534736) (lf 11342749829) (lf 11342749829)) (node (lf 50033081294923) (lf 117661971955796) (lf 50033081294923) (lf 50033081294923)) (node (lf 15369543845) (lf 114362028032080) (lf 15369543845) (lf 15369543845))) (node (node (lf 3154239495) (lf 3391869) (lf 103361878130736) (lf 3154239495)) (node (lf 91277957943849737030778894) (lf 15033171992) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62127843434513) (lf 9150593972437638709312) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577380161132323242064) (lf 9127198728) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 117108525670547) (lf 1134999476013858856) (lf 882806689819557944) (lf 117108525670547)) (node (lf 135801968418983) (lf 131951865233436) (lf 135801968418983) (lf 135801968418983)) (node (lf 120960574849172) (lf 945860934504169484) (lf 120960574849172) (lf 120960574849172)) (node (lf 16846250171) (lf 7674593209172499939340) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506840682637) (lf 1080969474624847936) (lf 129755660517446) (lf 121506840682637)) (node (lf 16980091037) (lf 1008898681950797864) (lf 16980091037) (lf 16980091037)) (node (lf 68725718491165) (lf 1564720) (lf 68725718491165) (lf 68725718491165)) (node (lf 3522833) (lf 7305676346494193844244) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 155659) (lf 3260709) (lf 8707691946493453205524) (lf 155659)) (node (lf 1319063) (lf 1117005970372755534) (lf 129756465823826) (lf 1319063)) (node (lf 106115624304824) (lf 116559910174766) (lf 106115624304824) (lf 106115624304824)) (node (lf 778327) (lf 909832140437930040) (lf 778327) (lf 778327))) (node (node (lf 756683911430455428) (lf 3293529) (lf 11140464678) (lf 756683911430455428)) (node (lf 8486322021408760414342) (lf 8855301925681393827856) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 51132458688581) (lf 7084369475098456277038) (lf 51132458688581) (lf 51132458688581)) (node (lf 15906726059) (lf 6936606350433440595976) (lf 15906726059) (lf 15906726059))) (node (node (lf 82209907356971112272592904) (lf 1080953530431176720) (lf 14093533232) (lf 82209907356971112272592904)) (node (lf 11215908654132681310224) (lf 1116998268757737496) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1728595) (lf 1135030259721961548) (lf 1728595) (lf 1728595)) (node (lf 16846315699) (lf 7453367386077380771848) (lf 16846315699) (lf 16846315699))) (node (node (lf 1677910037) (lf 14631067738) (lf 8117450201319434911804) (lf 1677910037)) (node (lf 16711622839) (lf 9150566931048665137180) (lf 16711622839) (lf 16711622839)) (node (lf 991319) (lf 936853735786283028) (lf 991319) (lf 991319)) (node (lf 139104060407996) (lf 7305739392490930634764) (lf 139104060407996) (lf 139104060407996)))) (node (node (node (lf 7158066364012550996100) (lf 3211569) (lf 8117504222524730900500) (lf 7158066364012550996100)) (node (lf 4362346525) (lf 1135026963804553306) (lf 4362346525) (lf 4362346525)) (node (lf 125908377182341) (lf 123157785346106) (lf 125908377182341) (lf 125908377182341)) (node (lf 942183) (lf 12819333180) (lf 942183) (lf 942183))) (node (node (lf 11476770955) (lf 3473761) (lf 846770192460939306) (lf 11476770955)) (node (lf 101716168335497) (lf 864776894657298456) (lf 101716168335497) (lf 101716168335497)) (node (lf 100344827939109294114947084) (lf 9298113871936450363438) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135039063399416036) (lf 8707529810309797806088) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 936836693155217544) (lf 116553870237720) (lf 8707746006181656166450) (lf 936836693155217544)) (node (lf 12685090995) (lf 1117009263874179096) (lf 12685090995) (lf 12685090995)) (node (lf 6241820755) (lf 9150666042126304673878) (lf 6241820755) (lf 6241820755)) (node (lf 16712130791) (lf 936823497069035528) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698111123) (lf 963877534318641198) (lf 129754989428796) (lf 14698111123)) (node (lf 103916399648939) (lf 131952670539816) (lf 103916399648939) (lf 103916399648939)) (node (lf 104575551798932480008470554) (lf 12819136548) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1958079) (lf 8117450174931155845132) (lf 1958079) (lf 1958079)))) (node (node (node (lf 10000375941) (lf 3244349) (lf 93469494558756) (lf 10000375941)) (node (lf 352291) (lf 85771570872336) (lf 352291) (lf 352291)) (node (lf 8486466157489704943750) (lf 14630469708) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1990819) (lf 990900776048754758) (lf 1990819) (lf 1990819))) (node (node (lf 702640716170477700) (lf 3482023) (lf 936846584397054000) (lf 702640716170477700)) (node (lf 837765199679471754) (lf 1080956277062172696) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8781650092566125265038) (lf 9298276008120105762874) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194287) (lf 7231889363602151653384) (lf 16175194287) (lf 16175194287))) (node (node (lf 7748434236364146507923) (lf 954870333855924252) (lf 11946328114) (lf 7748434236364146507923)) (node (lf 31339772796967) (lf 7084306414808068325404) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327672045637) (lf 12818907144) (lf 64327672045637) (lf 64327672045637)) (node (lf 2039992) (lf 7453151215494289850380) (lf 2039992) (lf 2039992))) (node (node (lf 85837127663780156267462668) (lf 927843788759089210) (lf 120959433146436) (lf 85837127663780156267462668)) (node (lf 68723839311901) (lf 8264979106917989695528) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725987057755) (lf 105015306240048) (lf 68725987057755) (lf 68725987057755)) (node (lf 3285391) (lf 945832895347048460) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355786375) (lf 3260743) (lf 8707745998485074772004) (lf 13355786375)) (node (lf 1368103) (lf 116557896908816) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 136353669906516) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 6912794663) (lf 14093639762) (lf 6912794663) (lf 6912794663))) (node (node (lf 9731956871) (lf 3359103) (lf 945863679390810160) (lf 9731956871)) (node (lf 131403384938639) (lf 864786790262095896) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192781) (lf 1008919572671742028) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577380161132323012656) (lf 7453286321284087955464) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 14295474325) (lf 12215148598) (lf 111063023042616) (lf 14295474325)) (node (lf 9076653869361651925142) (lf 8855220867485170778140) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116164807) (lf 1062954524816015372) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727732084845) (lf 7674611223571009454092) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 121508719730829) (lf 113262784528460) (lf 8707800062571324244042) (lf 121508719730829)) (node (lf 516155) (lf 8265069178910537269288) (lf 516155) (lf 516155)) (node (lf 139103322218715) (lf 860288695843356722) (lf 139103322218715) (lf 139103322218715)) (node (lf 3293461) (lf 93468420816916) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1204357) (lf 3211559) (lf 7453367392674450538516) (lf 1204357)) (node (lf 1269911) (lf 981901280086278228) (lf 14764900444) (lf 1269911)) (node (lf 1597507) (lf 138550143057966) (lf 1597507) (lf 1597507)) (node (lf 1827031) (lf 990896933730746424) (lf 1827031) (lf 1827031))) (node (node (lf 92368641532038) (lf 3473755) (lf 101166210285606) (lf 92368641532038)) (node (lf 31338833174565) (lf 981863889644388368) (lf 31338833174565) (lf 31338833174565)) (node (lf 51132458688525) (lf 9297996778346138517550) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846250155) (lf 7748263089678137262088) (lf 16846250155) (lf 16846250155))) (node (node (lf 82209907429036952849055752) (lf 548888) (lf 120954064437296) (lf 82209907429036952849055752)) (node (lf 1466419) (lf 117653516156952) (lf 1466419) (lf 1466419)) (node (lf 102158438020455122562727954) (lf 8265096221399022469198) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727597867093) (lf 107761266884616) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3825410057) (lf 16107044899) (lf 108864268189756) (lf 3825410057)) (node (lf 12953526441) (lf 9298239962830412316700) (lf 12953526441) (lf 12953526441)) (node (lf 8120967253) (lf 9932890132) (lf 8120967253) (lf 8120967253)) (node (lf 1056831) (lf 101164465455116) (lf 1056831) (lf 1056831)))) (node (node (node (lf 2483101701) (lf 3277107) (lf 115458653700116) (lf 2483101701)) (node (lf 6509830169) (lf 1117015863829921888) (lf 6509830169) (lf 6509830169)) (node (lf 1026937276495052932) (lf 12885524544) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925349) (lf 891820484734795844) (lf 1925349) (lf 1925349))) (node (node (lf 11476885643) (lf 3162467) (lf 101166478721066) (lf 11476885643)) (node (lf 92919873962120) (lf 1008892084880637976) (lf 92919873962120) (lf 92919873962120)) (node (lf 100948774286038799349235726) (lf 9150593962542034059310) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 138554371817700) (lf 7305649318299359805448) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 3422724115) (lf 119859854393368) (lf 8117459203021131530290) (lf 3422724115)) (node (lf 12685041813) (lf 1117010363385823256) (lf 12685041813) (lf 12685041813)) (node (lf 51132995625029) (lf 12818743391) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880247) (lf 120955406614536) (lf 16577880247) (lf 16577880247))) (node (node (lf 8043618171440365453450) (lf 1135014320159031342) (lf 8707755023276515573828) (lf 8043618171440365453450)) (node (lf 102816351084699) (lf 7084333443002902364200) (lf 102816351084699) (lf 102816351084699)) (node (lf 138003542139091) (lf 12819152934) (lf 138003542139091) (lf 138003542139091)) (node (lf 8658067553) (lf 7453376395475658784780) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13221666949) (lf 3408193) (lf 990882084149395492) (lf 13221666949)) (node (lf 1400995) (lf 7084306408210998558736) (lf 1400995) (lf 1400995)) (node (lf 663623) (lf 16912449612) (lf 663623) (lf 663623)) (node (lf 7852630117) (lf 945866978798223434) (lf 7852630117) (lf 7852630117))) (node (node (lf 85771370446980) (lf 3228021) (lf 936849882931986480) (lf 85771370446980)) (node (lf 8633913991695749628042) (lf 12214255640) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 53331750412365) (lf 1080969471202000960) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040911023) (lf 8707628889501600137224) (lf 16040911023) (lf 16040911023))) (node (node (lf 46731190542357) (lf 1116999920441557020) (lf 8707709980683172020280) (lf 46731190542357)) (node (lf 93696104730989123407855654) (lf 95667980976156) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510330785989) (lf 860268902083624972) (lf 121510330785989) (lf 121510330785989)) (node (lf 8255135803) (lf 8707529812508821061644) (lf 8255135803) (lf 8255135803))) (node (node (lf 121506572230805) (lf 1080966176089964602) (lf 13154287684) (lf 121506572230805)) (node (lf 12953559227) (lf 7822284270745919422504) (lf 12953559227) (lf 12953559227)) (node (lf 51133398229021) (lf 107764957872176) (lf 51133398229021) (lf 51133398229021)) (node (lf 3211529) (lf 9396191244) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355901063) (lf 3342667) (lf 114360215797796) (lf 13355901063)) (node (lf 56628540137479) (lf 131951059927056) (lf 56628540137479) (lf 56628540137479)) (node (lf 120410416439435) (lf 131955757547606) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577781927) (lf 1062970471157170268) (lf 16577781927) (lf 16577781927))) (node (node (lf 13892706443) (lf 3506559) (lf 107759924707376) (lf 13892706443)) (node (lf 1071961176664227982) (lf 1080959575597105176) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6510223377) (lf 1080980466318344268) (lf 6510223377) (lf 6510223377)) (node (lf 132507124990160) (lf 801715508247674888) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1677910035) (lf 12886237248) (lf 114361557975096) (lf 1677910035)) (node (lf 35737953558569) (lf 864776895462899740) (lf 35737953558569) (lf 35737953558569)) (node (lf 1108007568553951430) (lf 860280997248581652) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727329235005) (lf 882782497342357516) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 8117414157133615939724) (lf 123158389325900) (lf 8707854105766852788298) (lf 8117414157133615939724)) (node (lf 1564859) (lf 9150539916047970631720) (lf 1564859) (lf 1564859)) (node (lf 139103053766813) (lf 891817741525762098) (lf 139103053766813) (lf 139103053766813)) (node (lf 3440925) (lf 945837291111579668) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1204359) (lf 3244331) (lf 107762072190996) (lf 1204359)) (node (lf 1237135) (lf 1008923975214694486) (lf 1237135) (lf 1237135)) (node (lf 680003) (lf 116560447045686) (lf 680003) (lf 680003)) (node (lf 106390194929471084095471648) (lf 1062954527768805432) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 1812045835) (lf 3244381) (lf 7748542329347709157414) (lf 1812045835)) (node (lf 31338833174537) (lf 1134986279256686608) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535388872717) (lf 954858784151928878) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727060930637) (lf 630578722407284744) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 88520417976457) (lf 107214597963800) (lf 7231952437086679138354) (lf 88520417976457)) (node (lf 11289920815357025861650) (lf 136347495530520) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 133605361361107) (lf 9150548947436481200212) (lf 133605361361107) (lf 133605361361107)) (node (lf 13724936101522781798484) (lf 8707754990291166740488) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 3959660571) (lf 16643981347) (lf 8707773033276978577468) (lf 3959660571)) (node (lf 1116998273120780456) (lf 102265856147496) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 8120868889) (lf 105014366699556) (lf 8120868889) (lf 8120868889)) (node (lf 115457138689183988937637950) (lf 7453331359479384997900) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4630618117) (lf 3506487) (lf 990873289667346452) (lf 4630618117)) (node (lf 10805813393) (lf 1135039058432458864) (lf 10805813393) (lf 10805813393)) (node (lf 5302181895) (lf 119859653066816) (lf 5302181895) (lf 5302181895)) (node (lf 1925351) (lf 13153894463) (lf 1925351) (lf 1925351))) (node (node (lf 1155085) (lf 3244397) (lf 107763548586026) (lf 1155085)) (node (lf 1400875) (lf 783718697226534936) (lf 1400875) (lf 1400875)) (node (lf 131405666967755) (lf 9150449851752004452406) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584211047) (lf 90169080578056) (lf 7584211047) (lf 7584211047))) (node (node (lf 10403094675) (lf 136350381572120) (lf 909824989048946738) (lf 10403094675)) (node (lf 12416491669) (lf 1080987063388209176) (lf 12416491669) (lf 12416491669)) (node (lf 46734814781461) (lf 860285394489851912) (lf 46734814781461) (lf 46734814781461)) (node (lf 9150697582724241866934) (lf 9127755784) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 33537319477269) (lf 100066497495094) (lf 111063828348996) (lf 33537319477269)) (node (lf 9224227824150620029098) (lf 9150368779262130241576) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138003407790235) (lf 860290894329774122) (lf 138003407790235) (lf 138003407790235)) (node (lf 8658034753) (lf 8117477196528920117260) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 2617319431) (lf 3522881) (lf 97867541135396) (lf 2617319431)) (node (lf 1315106069458231330) (lf 8855193839290336739344) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 5436383241) (lf 123159127523406) (lf 5436383241) (lf 5436383241)) (node (lf 7852564517) (lf 13556768842) (lf 7852564517) (lf 7852564517))) (node (node (lf 1140973575) (lf 3252619) (lf 909830483788398640) (lf 1140973575)) (node (lf 25841409253391) (lf 13825064984) (lf 25841409253391) (lf 25841409253391)) (node (lf 7583965263) (lf 9298113881832055013440) (lf 7583965263) (lf 7583965263)) (node (lf 62129856946225) (lf 846751500763267080) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10182981044251920580612) (lf 11274838056) (lf 7748515317645549535288) (lf 10182981044251920580612)) (node (lf 101717107957911) (lf 116558702215196) (lf 101717107957911) (lf 101717107957911)) (node (lf 120960574963908) (lf 860290892316508172) (lf 120960574963908) (lf 120960574963908)) (node (lf 16980598971) (lf 7674584201973245181964) (lf 16980598971) (lf 16980598971))) (node (node (lf 88521223348365) (lf 954868685058244672) (lf 114362497499206) (lf 88521223348365)) (node (lf 139100906021021) (lf 9150449844055423057960) (lf 139100906021021) (lf 139100906021021)) (node (lf 68725987057741) (lf 114355585286192) (lf 68725987057741) (lf 68725987057741)) (node (lf 3375377) (lf 738671710534139924) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1140924421) (lf 3457359) (lf 129753378816036) (lf 1140924421)) (node (lf 127005338443943) (lf 783705505100316688) (lf 127005338443943) (lf 127005338443943)) (node (lf 981897982089117834) (lf 136354072559706) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7449976939) (lf 15838576735) (lf 7449976939) (lf 7449976939))) (node (node (lf 7600842263877932630150) (lf 13087408144) (lf 13556596784) (lf 7600842263877932630150)) (node (lf 62125695688745) (lf 1008906378532012056) (lf 62125695688745) (lf 62125695688745)) (node (lf 123709085573265) (lf 1080981565829988428) (lf 123709085573265) (lf 123709085573265)) (node (lf 7986913395) (lf 7305757404690416893960) (lf 7986913395) (lf 7986913395))) (node (node (lf 5838921751) (lf 622659) (lf 120958627840056) (lf 5838921751)) (node (lf 66524279136297) (lf 9298023790048298139676) (lf 66524279136297) (lf 66524279136297)) (node (lf 9076798001593970114710) (lf 828743701672427540) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067180253) (lf 9395634188) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 270351) (lf 138551552344140) (lf 120960238452816) (lf 270351)) (node (lf 35738222010417) (lf 8855446054063609479208) (lf 35738222010417) (lf 35738222010417)) (node (lf 139103053717661) (lf 990896933328093234) (lf 139103053717661) (lf 139103053717661)) (node (lf 3408159) (lf 7231925398996240449556) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 286725) (lf 3178789) (lf 6936804515414115024916) (lf 286725)) (node (lf 778255) (lf 1008919579315667022) (lf 1062963869054238800) (lf 778255)) (node (lf 96718788228421268019740704) (lf 105564793733166) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1135030266232471708) (lf 882810542673657912) (lf 1135030266232471708) (lf 1135030266232471708))) (node (node (lf 79790579942186610048679940) (lf 3277139) (lf 801731996492890150) (lf 79790579942186610048679940)) (node (lf 6715398561535624495238) (lf 9150404794865009737744) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 51132727140427) (lf 136355548954736) (lf 51132727140427) (lf 51132727140427)) (node (lf 16040960235) (lf 6051162634893771505672) (lf 16040960235) (lf 16040960235))) (node (node (lf 44531361882121) (lf 963877532305375248) (lf 1062963868517138480) (lf 44531361882121)) (node (lf 62126769446953) (lf 963875879145439256) (lf 62126769446953) (lf 62126769446953)) (node (lf 131955422773392) (lf 1135026961187029068) (lf 131955422773392) (lf 131955422773392)) (node (lf 16577880275) (lf 103363220307976) (lf 16577880275) (lf 16577880275))) (node (node (lf 14429905047) (lf 14228676692) (lf 7305793462074738245692) (lf 14429905047)) (node (lf 66524279021593) (lf 8855401011470265925660) (lf 66524279021593) (lf 66524279021593)) (node (lf 794711) (lf 891794096455729172) (lf 794711) (lf 794711)) (node (lf 139105000063164) (lf 97865930522636) (lf 139105000063164) (lf 139105000063164)))) (node (node (node (lf 1597579) (lf 3457327) (lf 111060607123476) (lf 1597579)) (node (lf 1318945) (lf 1135024766928781398) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 105565599039546) (lf 1613893) (lf 1613893)) (node (lf 123709957996704) (lf 945860937725395004) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 5033517067) (lf 3375457) (lf 115459861659686) (lf 5033517067)) (node (lf 10920724719606218145800) (lf 8855446040869469945872) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 51132458639373) (lf 1135002771931103278) (lf 51132458639373) (lf 51132458639373)) (node (lf 13429788193594314358860) (lf 7748299118475156291592) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 936828446616682632) (lf 10939367448) (lf 7453367409167124955186) (lf 936828446616682632)) (node (lf 16308986035) (lf 963886874261880856) (lf 16308986035) (lf 16308986035)) (node (lf 8929206032956583854226) (lf 8855446079352376918102) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7986798647) (lf 8117504215927661133832) (lf 7986798647) (lf 7986798647))) (node (node (lf 12550643867) (lf 16913031292) (lf 936852084371357756) (lf 12550643867)) (node (lf 67623924949035) (lf 117659019165736) (lf 67623924949035) (lf 67623924949035)) (node (lf 12691900407449786155032) (lf 945846088077295652) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 2023647) (lf 7453367388276404027404) (lf 2023647) (lf 2023647)))) (node (node (node (lf 10000343173) (lf 3506491) (lf 91270471270436) (lf 10000343173)) (node (lf 15101075617) (lf 864770297587499024) (lf 15101075617) (lf 15101075617)) (node (lf 963883583311200390) (lf 13825065036) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1925315) (lf 107764958265412) (lf 1925315) (lf 1925315))) (node (node (lf 9887797112474035109892) (lf 3375473) (lf 129753781469226) (lf 9887797112474035109892)) (node (lf 102816082649227) (lf 954855485616750616) (lf 102816082649227) (lf 102816082649227)) (node (lf 8781650092566125297862) (lf 1135009369000869946) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194347) (lf 747672312719130632) (lf 16175194347) (lf 16175194347))) (node (node (lf 12013756563) (lf 107212853313564) (lf 120958225186866) (lf 12013756563)) (node (lf 103366039732372) (lf 92369446043676) (lf 103366039732372) (lf 103366039732372)) (node (lf 7852433477) (lf 882780300131205128) (lf 7852433477) (lf 7852433477)) (node (lf 16712122552) (lf 6567707499954620760076) (lf 16712122552) (lf 16712122552))) (node (node (lf 85837127537679366701088780) (lf 1116999922186387510) (lf 115461874925636) (lf 85837127537679366701088780)) (node (lf 35738222026781) (lf 9150404808059149271080) (lf 35738222026781) (lf 35738222026781)) (node (lf 9224371956382669815962) (lf 12819185706) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3187075) (lf 114358605185036) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9597689991) (lf 3293509) (lf 7305793448880598712356) (lf 9597689991)) (node (lf 15369314469) (lf 105562780467216) (lf 15369314469) (lf 15369314469)) (node (lf 58829979623499) (lf 119860995244116) (lf 58829979623499) (lf 58829979623499)) (node (lf 129757741613220) (lf 990907379560972370) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 5301723143) (lf 3416479) (lf 891820483057057840) (lf 5301723143)) (node (lf 96218744414351) (lf 16107044888) (lf 96218744414351) (lf 96218744414351)) (node (lf 6510223437) (lf 9298239982621621616704) (lf 6510223437) (lf 6510223437)) (node (lf 13577380161132323242032) (lf 1062924286098276360) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 14295408787) (lf 11677319203) (lf 108863999754296) (lf 14295408787)) (node (lf 135801968320663) (lf 136349911810076) (lf 135801968320663) (lf 135801968320663)) (node (lf 1761367) (lf 9395757068) (lf 1761367) (lf 1761367)) (node (lf 16846119099) (lf 91268860657676) (lf 16846119099) (lf 16846119099))) (node (node (lf 103914386137229) (lf 1116998271643877440) (lf 13288505414) (lf 103914386137229)) (node (lf 1135012671898730652) (lf 1080956277062467624) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 105181121531399715726983244) (lf 778288) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 3178773) (lf 7674611227969055965204) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309861) (lf 828743703081713684) (lf 77978150488493595035746308)) (node (lf 1319055) (lf 1135020366734786638) (lf 14093811794) (lf 1319055)) (node (lf 869299194305118368) (lf 123156980039726) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 778319) (lf 936853738202202168) (lf 778319) (lf 778319))) (node (node (lf 79174032212100) (lf 3359067) (lf 91267250126886) (lf 79174032212100)) (node (lf 8486322024707295297670) (lf 927820693310636048) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928551710789) (lf 819750794793762862) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943819) (lf 7231754255613330292744) (lf 16040943819) (lf 16040943819))) (node (node (lf 82209907429028706310520840) (lf 1116999919636250640) (lf 115456506216496) (lf 82209907429028706310520840)) (node (lf 11216124835161333678120) (lf 1135012667535654936) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 50033618231379) (lf 1117024657037197388) (lf 50033618231379) (lf 50033618231379)) (node (lf 16309182643) (lf 7674728314962298044424) (lf 16309182643) (lf 16309182643))) (node (node (lf 31337759285257) (lf 14631329882) (lf 107764756545596) (lf 31337759285257)) (node (lf 106115288719529) (lf 9150593952646429409308) (lf 106115288719529) (lf 106115288719529)) (node (lf 712729) (lf 945837291984273428) (lf 712729) (lf 712729)) (node (lf 1056891) (lf 7453313345080875483148) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1089541) (lf 3244337) (lf 114359142055956) (lf 1089541)) (node (lf 6509830173) (lf 1135026965952036954) (lf 6509830173) (lf 6509830173)) (node (lf 125358554259650) (lf 131953878499386) (lf 125358554259650) (lf 125358554259650)) (node (lf 942187) (lf 12617244732) (lf 942187) (lf 942187))) (node (node (lf 13624254603) (lf 3490145) (lf 936842186350526506) (lf 13624254603)) (node (lf 101716168319113) (lf 85767007469592) (lf 101716168319113) (lf 101716168319113)) (node (lf 100344827939109294114897932) (lf 8265105211006091182126) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1135039063399416036) (lf 666607519426314248) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1204243) (lf 116561319460888) (lf 882803391284674610) (lf 1204243)) (node (lf 12416606373) (lf 1135023662652096536) (lf 12416606373) (lf 12416606373)) (node (lf 5704933445) (lf 9150593986731289870426) (lf 5704933445) (lf 5704933445)) (node (lf 16712130775) (lf 115457848393736) (lf 16712130775) (lf 16712130775))) (node (node (lf 12550627467) (lf 981891932828155950) (lf 12617416764) (lf 12550627467)) (node (lf 138001394393267) (lf 136350717116456) (lf 138001394393267) (lf 138001394393267)) (node (lf 104576584825608357357961242) (lf 11006631972) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1126035162746568894) (lf 107761535320076) (lf 1126035162746568894) (lf 1126035162746568894)))) (node (node (node (lf 11074117765) (lf 3277117) (lf 801730896981262372) (lf 11074117765)) (node (lf 417827) (lf 7084252365015470014480) (lf 417827) (lf 417827)) (node (lf 5436399685) (lf 15033172044) (lf 5436399685) (lf 5436399685)) (node (lf 1597603) (lf 13289119814) (lf 1597603) (lf 1597603))) (node (node (lf 702640716170477700) (lf 3506545) (lf 11945787440) (lf 702640716170477700)) (node (lf 1053944579064422562) (lf 1116985074618007576) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8781650092016033906830) (lf 954868679756578880) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943823) (lf 7453250292487068925960) (lf 16040943823) (lf 16040943823))) (node (node (lf 1220629) (lf 963877533110681628) (lf 7453331383668640809016) (lf 1220629)) (node (lf 30239992635415) (lf 8264898035527627112476) (lf 30239992635415) (lf 30239992635415)) (node (lf 51132995510293) (lf 9127583752) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056315) (lf 7748299120674179547148) (lf 2056315) (lf 2056315))) (node (node (lf 85837127663781805736230924) (lf 963877535123947578) (lf 8707854102468317904964) (lf 85837127663781805736230924)) (node (lf 1423205656265465914) (lf 9297996775047603634216) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 53332555816989) (lf 105015708942384) (lf 53332555816989) (lf 53332555816989)) (node (lf 3293443) (lf 120955675049996) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208351879) (lf 3342663) (lf 882795694703280164) (lf 11208351879)) (node (lf 30239724216359) (lf 117657408552976) (lf 30239724216359) (lf 30239724216359)) (node (lf 99740291233316286277107722) (lf 138552693194836) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040911047) (lf 115461539659858) (lf 16040911047) (lf 16040911047))) (node (node (lf 11745239183) (lf 3383707) (lf 990899676335603760) (lf 11745239183)) (node (lf 855780147877691534) (lf 95662612267032) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53331750395921) (lf 1080977167783411788) (lf 53331750395921) (lf 53331750395921)) (node (lf 13577380161132188794928) (lf 7748434226463977652232) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 14295408773) (lf 13087719478) (lf 8707773031077955321912) (lf 14295408773)) (node (lf 9076653869361651826838) (lf 9297942725255005323292) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 118211661586583) (lf 105012756643852) (lf 118211661586583) (lf 118211661586583)) (node (lf 70926889558125) (lf 93467883945996) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 6936696433977169445004) (lf 116561319460940) (lf 115462277578826) (lf 6936696433977169445004)) (node (lf 516151) (lf 8855364989270316662824) (lf 516151) (lf 516151)) (node (lf 123709890977949) (lf 860290894866645042) (lf 123709890977949) (lf 123709890977949)) (node (lf 3326229) (lf 846758097833033748) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 7674728321559367811092) (lf 1335429)) (node (lf 1269903) (lf 1008922877850550356) (lf 15838642284) (lf 1269903)) (node (lf 565315) (lf 102266795671606) (lf 565315) (lf 565315)) (node (lf 1827023) (lf 12348547128) (lf 1827023) (lf 1827023))) (node (node (lf 92368641532036) (lf 3490139) (lf 7453331373773036159014) (lf 92368641532036)) (node (lf 22542605918217) (lf 1008885487811264528) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551710733) (lf 864786791067549742) (lf 59928551710733) (lf 59928551710733)) (node (lf 15772246187) (lf 8117197971152999383048) (lf 15772246187) (lf 15772246187))) (node (node (lf 79724190736521) (lf 1597464) (lf 15838576688) (lf 79724190736521)) (node (lf 32439284424723) (lf 119852807847960) (lf 32439284424723) (lf 32439284424723)) (node (lf 120410953392339) (lf 9298113889528636407886) (lf 120410953392339) (lf 120410953392339)) (node (lf 13724936103172250681444) (lf 8707745983091911983112) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1269787) (lf 16107462768) (lf 7748542341442337062972) (lf 1269787)) (node (lf 16711688377) (lf 9298275991627431346204) (lf 16711688377) (lf 16711688377)) (node (lf 6510256153) (lf 1062954525352886292) (lf 6510256153) (lf 6510256153)) (node (lf 1007727) (lf 8707691942095406694412) (lf 1007727) (lf 1007727)))) (node (node (node (lf 4630585349) (lf 3309875) (lf 945837293393559572) (lf 4630585349)) (node (lf 4362346513) (lf 1117015865977405536) (lf 4362346513) (lf 4362346513)) (node (lf 1630279) (lf 113262583201856) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 909834883244310596) (lf 1990885) (lf 1990885))) (node (node (lf 13624369291) (lf 3195235) (lf 7453331375972059414570) (lf 13624369291)) (node (lf 828755251310133384) (lf 1080949679992307736) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 100949364644900102929465358) (lf 9298167915131978907694) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 138554573168868) (lf 7453223270889304653832) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 5570207763) (lf 123156241842200) (lf 891810590539431986) (lf 5570207763)) (node (lf 12013838485) (lf 1135024762163740696) (lf 12013838485) (lf 12013838485)) (node (lf 64327672045651) (lf 860277697908342792) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577781975) (lf 8707854069482969071624) (lf 16577781975) (lf 16577781975))) (node (node (lf 1286173) (lf 837769597188259894) (lf 7674755369545411149892) (lf 1286173)) (node (lf 138001260109995) (lf 783718699239850024) (lf 138001260109995) (lf 138001260109995)) (node (lf 121510733439131) (lf 105014769352746) (lf 121510733439131) (lf 121510733439131)) (node (lf 8658067521) (lf 108861046964236) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13221798021) (lf 3440961) (lf 11006246948) (lf 13221798021)) (node (lf 1466531) (lf 756683907336044560) (lf 1466531) (lf 1466531)) (node (lf 5436399625) (lf 116562057658446) (lf 5436399625) (lf 5436399625)) (node (lf 7315693637) (lf 990902981514461258) (lf 7315693637) (lf 7315693637))) (node (node (lf 85771571798148) (lf 3277173) (lf 12348489776) (lf 85771571798148)) (node (lf 1433647) (lf 12482723864) (lf 1433647) (lf 1433647)) (node (lf 62127843434573) (lf 1116998268757835840) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040714415) (lf 765686711228645384) (lf 16040714415) (lf 16040714415))) (node (node (lf 10182728842672787832836) (lf 1134996726765027356) (lf 7305793459875714990136) (lf 10182728842672787832836)) (node (lf 93696104730989123407855638) (lf 102265050841116) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510330785941) (lf 105012756086796) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980599027) (lf 666609718449569804) (lf 16980599027) (lf 16980599027))) (node (node (lf 103914386186381) (lf 1116999922454822970) (lf 1062957271984472132) (lf 103914386186381)) (node (lf 139101174472891) (lf 7896071247040891846696) (lf 139101174472891) (lf 139101174472891)) (node (lf 68725718605853) (lf 107758515421232) (lf 68725718605853) (lf 68725718605853)) (node (lf 3244301) (lf 7231862348601457147924) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13356032135) (lf 3391821) (lf 115459727441956) (lf 13356032135)) (node (lf 88859811084653856798556166) (lf 136349106503696) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129206509461643) (lf 136353804124246) (lf 129206509461643) (lf 129206509461643)) (node (lf 15503777959) (lf 1062970465587028060) (lf 15503777959) (lf 15503777959))) (node (node (lf 11745222791) (lf 3539327) (lf 13288128560) (lf 11745222791)) (node (lf 8781505959233624260750) (lf 1116988373152940056) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7583965201) (lf 1117009263874179148) (lf 7583965201) (lf 7583965201)) (node (lf 16175186128) (lf 7231952413996934955016) (lf 16175186128) (lf 16175186128))) (node (node (lf 1677910023) (lf 13087801408) (lf 8117513249515194957880) (lf 1677910023)) (node (lf 35737953558553) (lf 8265006121918684200988) (lf 35737953558553) (lf 35737953558553)) (node (lf 999917328870719638) (lf 105013292957716) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 68726792364093) (lf 909804095509233676) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8117414155484147122316) (lf 131954482479180) (lf 129755928952906) (lf 8117414155484147122316)) (node (lf 1564855) (lf 9298113868637915480104) (lf 1564855) (lf 1564855)) (node (lf 139103322218709) (lf 909832140035276850) (lf 139103322218709) (lf 139103322218709)) (node (lf 3490077) (lf 990873288056373268) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335431) (lf 3260715) (lf 8707745989688981749780) (lf 1335431)) (node (lf 1564823) (lf 1008923977362178134) (lf 1564823) (lf 1564823)) (node (lf 1614019) (lf 123157516910646) (lf 1614019) (lf 1614019)) (node (lf 123709890896033) (lf 105015709433912) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 2885787659) (lf 3277149) (lf 111061815083046) (lf 2885787659)) (node (lf 31339370061861) (lf 8265069165716397735952) (lf 31339370061861) (lf 31339370061861)) (node (lf 59929625501773) (lf 963865983540887598) (lf 59929625501773) (lf 59929625501773)) (node (lf 13429788193594314408036) (lf 6051198663690790535176) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 114908697043081) (lf 102265520603160) (lf 7305739413381651562546) (lf 114908697043081)) (node (lf 12550856883) (lf 138546787221528) (lf 12550856883) (lf 12550856883)) (node (lf 133605361377491) (lf 9298122900026426048596) (lf 133605361377491) (lf 133605361377491)) (node (lf 13724936103172250566740) (lf 7748542312855034740744) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 6107144219) (lf 16644333688) (lf 7748569363040101335100) (lf 6107144219)) (node (lf 1531963) (lf 105564391079976) (lf 1531963) (lf 1531963)) (node (lf 991329) (lf 860288694903832612) (lf 991329) (lf 991329)) (node (lf 2056439) (lf 7674692288364302270476) (lf 2056439) (lf 2056439)))) (node (node (node (lf 2483200005) (lf 3522871) (lf 129752305074196) (lf 2483200005)) (node (lf 12953329821) (lf 1135043458626453624) (lf 12953329821) (lf 12953329821)) (node (lf 6912925767) (lf 123158187999296) (lf 6912925767) (lf 6912925767)) (node (lf 1990887) (lf 13154902084) (lf 1990887) (lf 1990887))) (node (node (lf 15944059559947) (lf 3260781) (lf 8707746001783609655338) (lf 15944059559947)) (node (lf 32438747488267) (lf 819747494782369816) (lf 32438747488267) (lf 32438747488267)) (node (lf 114912858300559) (lf 9298023804341949300790) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584211023) (lf 8707601867903835865096) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013707411) (lf 136352529055768) (lf 8117504239017405317170) (lf 12013707411)) (node (lf 12684927125) (lf 1117015860944044056) (lf 12684927125) (lf 12684927125)) (node (lf 64327135158293) (lf 860288693024784392) (lf 64327135158293) (lf 64327135158293)) (node (lf 2039929) (lf 1062924286635638792) (lf 2039929) (lf 2039929))) (node (node (lf 33537050976269) (lf 927841589735833654) (lf 8707773037675025088580) (lf 33537050976269)) (node (lf 9224227824150620029082) (lf 7084369471799921393704) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029675210) (lf 882810541734133802) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8657969249) (lf 111060070252556) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4764803079) (lf 3547567) (lf 101166076067876) (lf 4764803079)) (node (lf 10773348921001831055364) (lf 9150341744470226436112) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 565257) (lf 131955220676686) (lf 565257) (lf 565257)) (node (lf 6778560549) (lf 111063493148746) (lf 6778560549) (lf 6778560549))) (node (node (lf 3154255887) (lf 3449251) (lf 990895278289027120) (lf 3154255887)) (node (lf 61026049810471) (lf 14227767320) (lf 61026049810471) (lf 61026049810471)) (node (lf 5436465169) (lf 8265105220901695832128) (lf 5436465169) (lf 5436465169)) (node (lf 70926084186193) (lf 882780298319101960) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 10182981046450943836164) (lf 13087604776) (lf 8117450199120411656248) (lf 10182981046450943836164)) (node (lf 135802102669491) (lf 117658213859356) (lf 135802102669491) (lf 135802102669491)) (node (lf 120960574963860) (lf 846753702135431180) (lf 120960574963860) (lf 120960574963860)) (node (lf 16846315739) (lf 90169349013516) (lf 16846315739) (lf 16846315739))) (node (node (lf 103914654638229) (lf 963875884313002048) (lf 115462009143366) (lf 103914654638229)) (node (lf 12953559197) (lf 9298023796645367906344) (lf 12953559197) (lf 12953559197)) (node (lf 53332555702301) (lf 115461539381296) (lf 53332555702301) (lf 53332555702301)) (node (lf 3408145) (lf 7231871355800711905300) (lf 3408145) (lf 3408145)))) (node (node (node (lf 22541666230281) (lf 3490127) (lf 11006804004) (lf 22541666230281)) (node (lf 100616656707719) (lf 8264925050528321617936) (lf 100616656707719) (lf 100616656707719)) (node (lf 1053955576127045770) (lf 138553095848026) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8255283307) (lf 1564788) (lf 8255283307) (lf 8255283307))) (node (node (lf 1187857) (lf 878297594512916496) (lf 1062960569982206000) (lf 1187857)) (node (lf 35737416622097) (lf 1116992771199516696) (lf 35737416622097) (lf 35737416622097)) (node (lf 132505178595473) (lf 1117010363385823308) (lf 132505178595473) (lf 132505178595473)) (node (lf 8255348851) (lf 7453331357280361742344) (lf 8255348851) (lf 8255348851))) (node (node (lf 12282159251) (lf 1597516) (lf 8707854095871248138296) (lf 12282159251)) (node (lf 66524279136281) (lf 1008892084881031196) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510272597) (lf 860290892853379092) (lf 6510272597) (lf 6510272597)) (node (lf 139105067180221) (lf 1062926485121531916) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 778273) (lf 954876383787122766) (lf 8707854109065387671632) (lf 778273)) (node (lf 96716463925156082222497824) (lf 9150593959243499175976) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1008927827197329564) (lf 12819251250) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3440927) (lf 7305712375291212873748) (lf 3440927) (lf 3440927)))))))
set_option maxRecDepth 524288 in
private def p35266 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15da206c3f30819102e1f9840a8c47184431145c78c26171a2e1c6130b85170630985c08b8b184c2e246218c221882312c6110c494b9633192ac997b0954972464f8c9e32f21f1c23f07c5498630a9260a4db0fdc93653298d9a1bda179c287051a19c417948df81de02323fec7fd0411206646f88189077237c41d532780de0892992d3210e354c8e36686f2a643219c46c531f847e104298ec7ed11b14c6e3308434a6331aa4355865085db1ebc1768224a62f095c3ae875706554c5607b80f300594c4e2fb8622a6233fdc86f81bf1ef54c3e298854b0a8e4062986c75b0bea1e22292c4250a494c2e1fc80ef24ad4c2611683c7260f06740e453058a7e4712754c22f11663a8e0e487f990be1fe2287c1a10eaa143c2d74b318eba0ef257dc59d0b2a160c5984ac18d921b1c3284abf95f63a8c5608379157d3a8e1c2837f177d2bee1c3837d07062bea742cea31d52070c0e28e849d533aa40df8e969d473a8c74681c11e094b3633292cca607408429991caa60340f48e8853d24152f1e3cf87848a4b1c3c2924aff978e2bfa97fc425083e158297cd2f916cd4bf687a8ffb0a7a443a292c14b0a494bee21186970ca14be662183c7186132f6320802105190efe1fa83be91730124035808c90471a0c04f8631058622e44288822978f32f41c08377178d32f65ee837b19792bfe57f8acf06ea2c3297bc1410a4d4bd697792f0a5e70cac01682c7035e0f02978c06b05194bbe33a86710f5d0c6e127831aa5db10940a08524a5d71d741df48c7884a1492412c8c710494ba606f82e287830fd41e052e787ea1d741e052e58d2e02e416952e38bf6142a17ac3f905e94b861f9823f08154b7e1788fd18daa1b443284fbd849a027c1624fad9f7a4b7c7d6848f1fa14b7e7de92df091a3ec296fc4931f7b3f047de84a51f4d4b763cf874aa5b7125424891cea5b300f496a52d7849a029c16252d58cae10aa433c8a510cd4b4e09b803f0a7e498c443d25d02b91fb645287ec84c31974124888711062314470880d11a60984968c3870e354b3e43487ef90a21fba966c05701ad4b2e25284a71d353f2633b8fc88997184427e80f10995103e1f98247081d4b261238410a58f03bc09443e387c61042962c7b708054b0e30487bf09f21872960c24308214afe32a803524f14af632a87730d494aee32c8683049a027c93d82c32573492440352b790621f9a135c24504d54ad60c8854b02b941be05382c290632384418412d989e1a746424127825a083c0934a7b85fa0c1c53d46278c22091c313506da0da195483752b3829614a21abc3ef06ad4a761f5929ca563108403880fb08994abe1ad8fc8a55b013c06b52ab815e11f2954c1a9034a11f2953c6150d6e00b40d18224a54b23bc41252318c1218740e391ed91521fce47387f2a3871d643ab865084d703bc09540d784a209aa069c0d30026035a145c253051546de057847e9f93094c9184fb9a20e123c87c4fa99f72470c7d491b69f733ee4248848f1f913ee68f684a91f71104e1f98412a547067c2d84fa9892e123c7d4524d8c2e03ec9264f2b815e1202787c75f0a3a170a749cf0f1e5612a474952a18c1208ec94e861d253f216c457c8b1115d4a7611d8406a5370134929802ca53318442fc8622886701542195297848e104a0fcc0ef048604920fbc1f7041607e293fc63124fe1a9294ac553026a057a949c8090fab238c3ea5291823e033a947c5a90ed61812946c249100e0982945c75d0f5d4a260f680d4a50f22f440552858ee212ac35252838f061aca940c6390c66112293fc8bb11c222d293ec7710aa21c7293dc2490076098a93cc24904c549de34186a0a4eb0ec4112527390c622f646e88bca4e3078c08e80cca4df1dcc38e47cd8f9a235c38e526d8e76061c1b6487190e22384430526b804e004c21952698cb601042a9842aa4cf192c31b8434a4cb14fc09b815ea4c7197413152618e76061c2bc525f82be497640687eb918a1faa92dc05108654966107820d05ea1e941b752578d9a0bd204bc75b0b85025604b801101291a9e30886268d47108c92b46298d4e18a435152578d2e02e423f52558eca0ef2929c13d02760892928c66120f9493e20f86610865493636b84caa4970fe417952458c2e1b5c267523f8c2e132a40dd23f1035231e47788c690d7238443847c78f8e21aa003c007000a4912924c8e11035491e3e68886a48b0e84381831c906b1f3441a5243883e1994219487390e6237444252418d4a21c491fc8e1117520564718814a47b199433191d285df0fe4177523b883e10ca409c8e1102548e6419881d91ba207291bc8ad0fc323343f046b78302061401646b38d6e18d43595235830605fc016441187e61042919c75b0352170a918c077051910161f58404a45f0224045802ca45b094c17382cca457165c2ca857f166948a63719182a2d7083410a81f4a2b345648af849122d5456624a84a722b133fe58e8d0b0b1633fa8b7d22922de12a48ac5229892e12448b1522789524622912c20f042e07d28bdc54d0a6a45ea12fc24904bd488e8d686e321c1487e90f922189d213cc26e8ceca43f2a7c68484f515312a7e27384eb09a62a7a90ec06f00e6089290dc52f0a8240ca7a0d21b243a00c401a8f40a43b486c74f803b1d09486e0198039007e3a1a90cc23b0805) (ReplayFast.packedGroup 6 0x11949dbc6c5096d4ed63b083bf27671c243d753b1807a031a9d7c06d011d4eb69d684a7092a43a29d6d0ef092243ea3b2c76507814eae3ad85ed0f154ea63e2880724f14e9e06f86c125a54e960ce83c703954e8e1e687b708094e86115939f07961b0a9cfc5e10f6a18729cec7a107814e6e0ce83ab8ea60eaa9ccc68d059d4e5e3db9395880a1dec9c9c8d710a94e460408112a5d31efc97492c2a71f0144218538d85de0bd436882d2a7171d5423285b0a71348d41b7538781d212e29c2c7670b8d4a162e385c50a2e181a361c753033a0fb42f087b5045e182445388a910821fcc46b83ab075207240e5877b0ef24a1404f86830e0604d406186a111764924418880105860c6c39386c310054e0e27c830b26a54e06418880106361c9c35e8802a6ff013406743298ec206ac19483c2a6fb1b04180936126861baa474c69d0f6617940cf875108ca1dec47485b0a6f71fcc3fe53798ef623ae3fc88eaa6ef06842d8537580d60a2a9b9d2e90c394dc6330842ea6df09042fd8624a6db0904353536b835217129b4c6bf096d4d9e33b844aa6cb067c2eb87510b6123a642888e8a6c7196493d9287a50e1a929aac22f26a91e460d987670b891bbe3d2857a8dd31bbc3c886e8a6c308b49afc7c108094d763f1885aa467185428b9232a6b703bc92553598bf64cf29abc7c308094d5696191ed03954d4e3e18405253f4a7c30e535180360b4a9a7c8cb0dd94d36022934b815e03529a4c49b1ee94d1e0e591ed0c394d163ad85c4a68721744685341848a188a99fc2450d4d4cf61208622a6774b6404853398c3a22bc46747e58fca2262962d2c502254cde43c87dca66b1b3492553338dae492a989c6c505c54bf698792fca607044c96286eca5eb491c43252f38ea216ba974c77b11ae22a296fd23702254a5e1f99296a5b708fc20952d980ce01a411252d5841222d2969c1110dd64b163f288d0a56b006c04652a38ea22372950c6cb0ded4a5636682f09093212445952858ef219543bd527d84ae4bca176c3f905d9208e126882285e7094c179527187f24b7a931c25325e948c61179230a4b34c3c981521980664ad2837c65524f92bfe32e926e94f7195494248f787d64a8247ac6112625143e305850e91e7125c96d48f189524b62477c3f125d123b655f8afe91cf0c2453d48e587d64b12471c24925a5238620b92d48d0b1a1483748dd8c164a8a466c21124b122c601f9262914b197493c4897808a49c242fc04125290c66127831884b7092412d440787d6101a160c24d05810b1612682c4858709341614471883611c230ec6090c390d661f7835884ef092c13b42e387e20b8a170c3f105c111b620d846c86ab0fbc1aa435387de0d4a172c3f105c90976124825c863b093c18e451387d64862201c3eb080510061f5840087ff0fac1ff442b882e10aa20ec41d0a25110620c84408a23107428845ad8c1616b22d8c60b0b6112de30784b68ff7217c3fd485d90be2172424c85f109120fe42f883e8fcb217c3f24209916208223fbc8b10fed21fe458887e90a322c444b47e391621f8a007c851001d204642888108fb721443ed47cf914a1f3a450c8a511412236452888c8fb322943ec4889914a2222465c8cd119521f6466887c904f233441348d791ce2392448c8e7112121de47388769087239c421480391de200a3e8c8ef0fa101964778064911f23bc447487991de21e2420c8ef108120e64778838918b231446b489f918a227a427c8c5109d227646e889c909b2374426482f91ba20ba3ebc8dd0fad20b6471882c9003238440047c591c21f12441c8e111051e7647b879c916f23c43ce48b591ea1e72402c8f30f39200e476879c8c6322dc3184801916a18c2104c80304111ffe40082088ff7201410447d38ffe08223e8c7fb041101963e98064801f1f4400747cf8f9e003a3e5c7cb001d1f263e4800e8f8b1f14007426384921954131533180aa156c21a43a987da0ea21d5c3ed075516be30585ae896b183c25a44b38c1e12ca25cc60f097111ae20d846a88df106c2374469883611a228ac41d0a29486e2a4921aa637107c98d4b3187ea2cc204bc613012d22e615588b8a5e3094c97852fb84aa4bea975c3f525d54bde21292f6a55f19dc95752c384724b0a94ec7c325394b5e34292d6a65f090c96352a988464aa2955c42325554ace38792b29e57108c7955269882e49a293dc65924f54cb61209298a65701b494051b7884646da933c05124cd10ce20f8432a4b7107c92d4f0f8c263c3a92bc3f924ad49561fa9254a4a3199492852338bea48ca178c3f905e10bde1fc82f6899f185c26742cd84aa0b32168c25505a10b3e12a82ce8b7f184c2df4431883e10c221ac41f086910be20f842e8907108c241447d884611f223dc42308f5132630b84c8898f185c26344cd8c2e13321b5c3f706d50dbe1fb836e86e30fdc1b84521884a14821e1c3f507850ef61fa83bc87770fd41dd428d84a60a32144c25305110a3e129828e85a70954169522d816248b2294c4250a51148e2128522850f094c143444b8842112a2bec6150af915ee30a857a8af318542bc436987ee0da21b6c3f706d90cae12b832a85ab095416a444d88421132224c421089111162108444888f1084223447f884611fa240c4230901149e21285268aeb18542ba45778c2a)) (q (ReplayFast.packedGroup 6 0x528216ac3f507f20b52729d49b1cce538c37d871b00f2013422d84511cca4ebc7294e678a8e14bc7374abf809a538c37d813f29362afca7d852b29fe14ec2a694fd1ccd53fea7d852b009a39bc29a8e7929fb07a40b854fb8e3639fa55fc33104b22afa969c69d25a52afe6da826d07ee0fcc70c82b7157d39966a9811f1cc953e616c8dd4a9ef0fd41fc868d05a929ee3418a7aa9eb201c435846c95db0c0c1858aeca9e70ddc53154f1808600dc69b54ef83ce0352a76c37f070a3062a75c63d0d6953a600880d6a9870fd41fb83f9059e530c16654e787f20fcca14cb9905fe2e7a727c63d0d5936d66da94291c9d5396319863d0d61538e1fa83f729c304fc19554cb8d1646da727ce4f1c7d0b5605682d49c9f532c2288e4ea9bf0fd41fc94d18d2e02e416a54299b6a53441fc83f70c660a3c0359428a99f201c12e5429a996533a67fccff19f650a458a54dd87321d2a946c7c5251933fe2b38cff0b12164458c54db8c7a11faa68cdb529a248eaa6cc569026e1c0420e54d78cba097aa69c3f70f520fcca6954d58c1e03a410454d38e8a0e72a68d4cb0096533e72784591a995336444880ea9970fdc1fc94c98cee01dc14754c79c321d0c73f54c588f611f4a61c63d00360a3aa60c68b1e5552fe3308432a97b023ca5dc01b019d52e6021865f085621a44089278a96f4f1c0e454b58142203c3ec80c6a96712ec35154b180aa156c21854af80aa10c2a56c5b31e5552ae036844aa94f1fb4a5354a98f0607b41f354a783260572a52c1b70ed60f9aa51c3cb184d1c5e40688c50e2d52861fb83f907e632341bf8aeca93f1c6ca4ec5910839526e1fa83f72933052c387832aa92f1d0c38d5495917a1a7a3ebc7d70189524e1fa83f9290d524602b86650869523e6218377184552361fa83f92731522e381813525a20c6c41b88310fda234c0ae83850e354b461bc837729110df6381813506fa0c6c41b88310fda234c968815c86fb0dec1be948982ba4c7438d4fbd8d063ef23ebc7d7101500260048086a90f02b41665485807e057492e825ea9071c1409c841ca9031ea43a4547fa4f21c6ca3ec8c5101951ee025923aa8f31c0c38d54778f521d12a3ac3f707f251ce0358286a8e313ec353546f87da1d4c401546d9072214aa35c25504a60bc29d9c70d276551a63a9877a84b700fc12d5467818608ac0e55465848a14043125463848a140435354618d1a1ab29dbc0e9276d517e3d286f2a8bb22bc428861d03f616c2a2dc1b30ece170aa2cc0eb01da00b29aed35d080d0306060819b03950ea60ce87530751515e1238624a8ab1ce41b854538f6a173430e51e98b96119426a91e8a8a3141c353417d8e5205f41ac543b8736104aa0cc3cb185d0bce12183f301de5064a1d82ef0822104c1ef839505e551262f081caa0cb419478482a121c550fe2f29378a877090c208824301de5064056943f286650eca26539b8ea60fb43d98b4f17862fb49cd8725289150ee1ef83d5071250eaa24c8430c1e5122a27d1171e760a8483e544d8486104aa25c2a320ad512635f88b6a88f0e5c209537987964de2a22c24307be1042a21cef920be0a8486b5441a46a00b4190836ca87f10441ea938ca87b1adc2bd543b85a618f4146801101a950e62d18c8aa53702b412a929aa86f02b406a5435825a3202a19c243282d5066121941728312ce62d28b38a8630dfc0bc872506b150be8c18743242d346e2c8859d1a3531fe64185a515c92d865b08c7f0b9e2da25b0c5cd0bc22d8259ac5a1166950b60c3857c966b167c2c38b34a857068c0f751bb9f5a23cc8dd84a923e950a62d18cfe828b05240a28224a84f162c63b54258d3a2ec2a11c69d191550860258092a83f2bac34e8ae6963f145c2ba4aaf963e17742f08aae963f2c7c2ef8ab8a83b2ba42ca8adea833090c07781f92832104420983d50712507417a806b25e218f416980130125507607782e9271a506e009801b0125506692582ef0daa104c1ca838925e1505e1ca8412a82b0f8496042f387120bcca09c01100360352a08c1a7281f0f640f7540d87ea069c112540b834e0f02a04c6d701f61332a03c0ad280b1a3416848c387ba230a9abc23b26ad4dde3aa9376a74f08ac3d980c3274d5006061822b09de5002a01c0e10456138ca00d39f246e04429ffc44b099d4ff607b828305e91ffe3ff8110a7f7145c2bc53f98a0e4f9636b93e4a7ef0bbc10e8370a7eb1a5416953f38cca4cc29f8c22f09da4e7a9f7c7510ef54fb6023808ea7d7061c2bd53e986122eba41fc83f0f394dce3da9372a7cf4c5417a45c1884a108c2e053e581f60bd29f1c1a703e54f869268cbd266522063fd8880a7bf06b411253dd871e104a9edc8eb03954de60ce875326f2072a96fc07f25bd11be23784b6a66703ec99948218f9e20829ecc2410c494f5e05c82d0a7ab014498d53b587ea4ed29e9c04725b200b29e8c21702554f3e0258430a79b19cc225535384764d4a7dccfb921d54f2e44888a8a79310140e593c78fee216a9d3c69d274d4f1610786a68e131c2439e41a583460694917417781964a9a0bac17702ea0c6c41a87ca875706741d553c38346069401643ab87960eaa3ffc7e10ffd4f06448887aa607020c98148c3834e4b9a3edc7db11854efe7bd8f75091a3dda9dec49121e54eee39987aea773) (q (ReplayFast.packedGroup 6 0x32b666e8d25060232b2921c057248552861f28786a93f038c07387c49af7010c6bd549d894e10aaa46c15d263b4c7438e542d86da0dbc19182810ca14f26203934fa69e21629c9d3930ef14efe008863324754eb6408825ea567109495953958d1611ea9bdc06d088d4d9e3b381b307812c061e683cb16014b463db875127291a8634086570d414ade9d693bea51b094c12882b2a48301dc9b34e6f87b64baa729c1350e060574701d2b7063935966b2805700963af26b2ce6f1ca6391c701924091131fb44448d649c07197429582490e02380a937c06304ed490602580551d5539be02a804b026e3aaa732c31d24723ef2729c04b1e79391e6b7842e8b7f1d6c2df4e0391c6380c4584e438d1a1ad2713c68d0d6138860df925f24f13836345847e9c07201c4068883118a527a700c2d10c7a0a2a6fdc697090137de408927a9adf0144025805700aa19846b78d789beb028424b80c49b2f02843408d968df71bec0df88d90fda49926f8c35b051936fe3f792189b6313f422447c9902a1f2203dc07b02b9365e24b846c9b030cb415d4d798ca618cc01780111af240fc8208fdb1ea636042b3844b0ad2408a6c0c70124f6201c4068883118a107438d8aff02721d0c8089005065a402a6bccd810896159c6d88d791e76365c90b4db19faa3a646cbc1911b2d35e609b8db1032235e26d8c1371b2e41fc6ccc88724f5365e09b8701083a36364458d898fde05726c0cd8120e2479c78d8d858322238a6c0c1370ad211646bccf3d1d7a1c04124841d299a22c26b7c5330a6241026b0c73b2859356631a8633097611246aac01b08fd34d60508681092e49042364c1d807600d474743e982720c746d89278862f008c06a42738526097a0c5c5b325ed028e16a80a3068d029618e885f07961c72051cdad04e614ac16a80a31ab235546b78703026a36d4a818e0c814736b46b0827305aa028c2b283f507e652a2051d4930cbe010c20b852b1b6a092c10f87a9014635e46ba8d971b321a0c3819279100e203c40088670cd219b42158d850936123c6c68d89015e12ec23e93fb0889028ea4983c50cbe010c20b852b1b6a092c1f48d81026a0c5c6e58d351d0649e4403880f0fda219c0af815d085606dc11484a50936307402e818b0f8a028c052937b01810c5e32f8043062e49e26c0c65f008614ac6da824b1c02380c458926f101e37ec433842b094a126c2478dfd1bf237dc2d992ab097611446fa4d6184e614ac6d682d51be236041a381351b6a391c38194a11c1909ce1398d609b6320c44034d619ac236c46df83f9181936fea498dbf29f236d2706c03f0cba383412f4db19b02152c72342739b6236b416a82731aaa15246b782d51ab204d432f80431b6a1c0c706950304bd38763e8885284e709cc2a485471b31384611693c884e7524c1398d75292636e409a865f008636d46e587031c1a097c1498db69c1b0fd41f9880f101a1fb4462815f294a1c72139c2731bfd30766a98e6529790c5e3818135101e20343f688c5057f05742d2871a84e730746da83f507f230ac6068317057e197c0218417049609bc139928c983b0fdc60e4d7b9af6097a705c11f2979381e09c87050a29377ea6a88b49b9315240af4dc1891e1a043524db185aa0d1a6d0c00d063935fe34586b49af7203c433842a9adb231445f484b9062212a6adc86724d10b5616a8d5b1b593596a4e815c9abb06dc06a4d5b9ada0cdc6d0949b1b6a092c199832f1b6235747038d7b1c22356c70284170aa61c0409b94930df636ec46988d90d06220c4008867083a19a433692690ace382c24d848f088a383c25d8e0c9abb36c41998d6d066e3684a4d8d5d1ac23884a498e6f1b7d35766ae8d551afe524c6ba8dd51aed357634c87a30f0e35946e481370aa601046e08d5c9b930fcca498dc91b7a36dc3b983fd1889372609b87010aa601046da83f907e637246e882d91bbe4b446034ddf87ee0fe46014dc9826e154c0208dc18df6529c46c4d659aca389ca498ddf1baa37026d8c32f066635bc7198e1f292637246e54d6d85aa35b46d84dc99baa37aa6b6ce431ca635b41978e1d066638c4a498dc91baa37a2729d48d29360cdc199832f1b8e36d41fa83f907e6394c6bd8e050aa6373c16c8c0d180e30142b183c9078e30542fe8b549ca738b46ea8de49c87390ca468dbf06660cbc7108e6f1c0d37566da83f907e6394a6d0c2d51b6a0fe41f994e30cb619546d08e4306660cbca468dd51c42381c7298dbea9c70b5472386571b6336d41fc83f31b623a0c199832f291a38cc70f8deb1ca6372a16ac2d50cbe197472342d59c7e0b54a7155038526355aa71d49b1b6a364c7358e7f29c60a4c6f254e38086538aa80c023002a0342a7fc01b01a152f602294bca4e7005401180ce957f2afc6da46a1885649cc35054fb95fe51f413154e3a4de097aa50c2931ba949be380853f026e201c407880d11061fb4462841d02ba164438d46fb8a7e1c0493742d5a9c6191419883350df6358470382d51b7e3884737cdb507f20fcc6ea8e5385b20ff460346fb866236d402186fb11b6204412f8abf85260a546e746fb8662538c37d949b157e35946b78d5b0a76525a55fc3350662538c3228abf1ca60b5473f8e6f0e8636ea737ce6f0e863812737d4a11cde3862a50c7431b9d39be6da83fd05b2) (ReplayFast.packedGroup 6 0xd740a18331053607bc76080cb25b249f27b0c7a127361dccad88411263e082c12180d3012a3d84760810514a255c414d83c12af64122ad8d3512735565e19881eeab2b09a48315573861630d29cdcbb110d20c1c9608c44a703126c62853518d3a42e2717ce2f14ce0c1c52851238b4629ca85ccc35060e2e8284cc5a1157538be184830b173d09a63d0878704ce09a238dc745190d09a619e86650c6a1e8413495b10e3656541838c8928320f34acb8b649c57069c1df471ba35e463c80880410aa61c6c5d686a105f2466c60886d7236e3e8c2548c508e370c1c138cbb10d3a2e82134c7a10822082c13495952b1655ca134c4110486083c10586350f421eac8d78271175a2b9c53a807f05f63c1c6088269065e0e24931808d077e4d441774271867a4044332918f0822090c1058227263e4b2432986b90dc61b84434869d0ee21db4934886110ca2314ad9869b217255ec84c824b106219948c7833d2022154c20b8e2f1c5618d432987a1065e0e2489183bf0e0604d49c082cf10021c6ca97831d114e1b5c138861d273556ce19e90111c5e38ac1978101224521a65d8830914f1040609a87030d06093437086e30aa6010420b869d0ee21db4934886110d220c49c088010fde54bc18e88a70fe21c9c42f815d074a187445a8179039608240808a72ab63310462295ad8d3a30d26add1ad1ab610348c183fd0f4a1d1ca178c429ab7356c133907cab5756b4a0595ab16aa0f3460a55adab5a56bc60a83c9180956be07782eeab5b29e41e48a64ab570f0410b82ee9ab746b46ad907cab534b24ac7cc8115ce0e5cab7c5a3190d55a645688cb0dc9356e3d08787242e356c6449419065e0efc10581a708222d941e68c409ab70cf481f9595247a18d43d0830705fa0c24ab490ab05363cec197914b1ab61044ab795729ab7301c53386d701de30dc1778d5b1fa630d4351849123ed356e09a87032a6e047c1cf9203063a135c6ad8836aad35654abd958f218e55a4ab98c270742452aad3c2ff18213e765cf8bb107922e727cccf9d091e3e62ad2c0ef047a04aaad1c4911f49568605680d0aafb006c04755798f420144abe9578ab3f082c10b8124aaf30f04a0581af01a955deabb9578ab3b0114068559b847a07baaccc4bd236d565e0d3958aab2b1e845d89595173a562c5d89595173a082c0d384112b0156561e483cb173e4c7c5a3559380da1122ac8c703026a0c72ac7c635065e55e2ac6c4c1265555ee31a86332af5562e19783beab1300340635587847a0492ac2c1352a5d560e9648baaab032ec45a383cd173d55fe1828c40aafb0ba4a875419991230bca0c83c9263e3102abdc2e90516006c16855798f420ef41df82e9016a0b42abbc35b24c555d617482ceaae7104498f94190612090cab8ca4d14ca0f2c53c556f84160efaa0ccb6528323222ab4c6370c660d6c6f8801d0655466601a9198a69f13dc9a752658a7e49921f4c70507d1366601d8d98a8eb1e8437b4e218076388237dc6550df51a8624786a0a89308bca2453a789e24e9a9bec7c126f9498ea3a9262aa8f55a447d5543aa8e550a59fcafb167d54d62e79534a9ab00ec12f4d89807a3622945c3f52515527601e949c9b83195c6e053b987e253529c5c0e927714e0e0d0938a84ff08e49c14183830609fa60ec04318390ea61e583a8a74708b49d1539f845e4e7a478c41711e11a1612686849163092445845138f86144aab6d0c505b2428aab5c20b042e04a2ab4c2fb12b5559e4ba82f912b55596028934aaa6314fca985563a8860a7c75e5561813e1a0c161555f8b6612029d6c0430a5610ac046886905224eb2aaed38d05994fae39d93eaaab7178497455598e4a0d5aaabc0ad0152492aaaac023002a04840f280ceaaa71e943d087111581554603a8446aa9f19bc2244ced8f5a1e9430a81850af62a7e0388224952f2a7caa78a9709be33b2aa7c4f509b62a3aaa6d54d09ea13cc2738a98aa9b553455384e9152d553627b84eb1a1109fe13f836ea8970a94a25554b847a03b41125545aa8a550c78a5549855e0252aa2d5472a8a4702aa3c45d08a64772aa2c4572365550e794844f1e3548ae198832d03e5466614b8086a31b36d414b82931a7124ce30b80f1044924c649889330ca1290611682370466290251ac89d1109288e511858b146934a669484a5091e4662694d18d0926462259fd22b167e48ac2c28d28aa831a5c05c85f509014d3e35f934eaa7f1bdc15a86c9051d54f6367865091ef1f0c47b553b848e188aa9cc0b70b761202949c03b05420414043c25f2526021aa9bc0ad05a54f7e3d087848c27184c9ef5535833e54ce11781caa74b08b49d25531807e4992a97c703063554b6441841caa5715a4a41552980d6023a92fc03f24be097aa93c2af0125549695c92d6aa474974a8b552187ca034aa8fc2ab0092035aa8ec0490125546e29f871aaa3351f412f5517807e0572a8ac2ad25e1544e32286370d69544612682d90d09543e05682d0aa1b05b4069479d8ff21e72a85cbab174e162c55d550982720c72a83c68d05a52e065c085cf1a15220644084b6aa0b011c156950380d6024aa7cc0552635346e2d18d1aa4cb1c0498e9264a9d7491c3e554e38c2a185c9bd47cd8f9a2192a54c63329d5529e330925aa94b19849984d89892210aa692cd8910d1)))) (q (q (ReplayFast.packedGroup 6 0x57f464395fb0d722b9c118960187aa0f841ef8389185e32245b28c2107da06743a987b12bff1c940bc92d4abfb0e5cafdcd5b0f4a0e7419686670096024c035806906e152ee00894baabe30024afb95f0abf317243c255f7873257d664395f38b4a2b9aaf8c009175a018457380851d7957be2c48ae0abdb29cc1848baaabd7508c62955e98b2231caa13cae9284e320aaf3cba5061229b2af2c1e701a5578e0eb80ccaba3574417e830914c1578627e8626abbf2b4c17e8abaabbb16845d555db8b3e29caaecc30301022b4a93ac075271a49d417755d78126205e3d687ab00364b6440b95aeabab0d8414655d194a20c0c5cc5067a0fa1b8c83a4eb5a0ce3acc2288eb4a0cf116422f9066ab9341c4228906aaaeb130403b8448a93f02ac0eb80d4902f0ec49c6400980c209a41e28009102e0f541f083df252e5134aba949eaafb004cabe55bf95a6168c60755b195ca167c57455758576556e159806b011e012c3334dab94862b5c5758aa91b562b92a4fc869012a417c75e82a5173a2d1c5d58a51033a178408293549b571d4caad4817801201846d58816a7031634570525195b20c04569514b8b3e30fa890c58118d941264118c429c370c046044e17a86251b42014dab902a417c6d58ae90e8641fa6d5d05f056641fc3a1899598860c041bb8c1304f2308a48ac37915a9208e1808c12902f018400488152ba656e4ae7905e902b1e943a447e982020c1c61b8439187504060808ba28dc30ddc1bd8b9e80130184134833b065a00241ca83d507c20e243708abb05fa0c2456987d585e6290a370c6350ca61e843d586670dc2498c92886e320ea41fc82e90472b1a5084138870320e2006c04a82fd083219b4169811f209a208c7af46e19c2e3f6a004c26900c2002233fc5a5188518c612286350c6609acadf409d80663aca004c3c506760cb435c8dab20fa36bc83f8fdb20ba1b8c127813520ea356c4ca8291071618c4abc8ad9122a2b5407f830115a61b5c56e8009055a563408f904720e23d7c031834f0cda00e413b88170fda1f643e781571bea027404d822d110100261488ebd056a00cc174904d0d0648643f387e924921f5400482c28c630a4483e86e320ea41fc3818daf1b560dcc32986b91c2e0ab4ac6904720e2018c20c866d0b4a093c3708c4318460c04119840306a209dc4298803102a19fc3184e1783223af24cacd5b065a417419d8fdb20fe194cae995b9026a1c0c1ce834b063620c446990b90d3a167438e46a187620b4a080c439174d0186134810100c21e9419c8747252e0df691e8c8680c304041be8269188219941e287a504ce0ce419f8333175a1d1c17c8c8718221ef48a586d7230a4584805912118be154c63580610806144c1168c81265a2d92030c0410aa61a844ca89990d72216c9c0887f0fee04d43818553008212dc259806101c6527c3e787e710c2234c41b815f11e241bc9d2831c82030df413495b12092104c1068227289a4a5c3d287470cca0f14133833f06660f541f093e906da21a40808e170e27290c1848aba82031a7434d86350ca61ae48c29161201644840808713082e0104934824f026a55d41698861212a026441888010f8a09d418d4e1786fe0e1c5cd41019c2e461470d91612016448408090b4a09356c41be82692b921e943a386e30cca099c19f95b92ba24124ae795d2a09345848248f94aba31e943a395b92ba2574e55d830715b15746ae791752b9a047c77c55cf870a0e1c5cf55cd8322402aae5cc19060e2e6aae4c2671c5d571e05682eeab8b1d14adb557995b20c2c52153e9a7d229daa45d48b06020c1c5cc548b973e0bf4603523d9902168c573437d84d21e9419c874723060df4643957922970e1c573437d86721e943a39217247a194c13391832b8a513419f8333207e452c020855306fa522c5cf55c58f4a38bc209820d23060cfc199903f22960db4020855306fa2e6c5d7837f1575570e536830b18713d867b095c1843a0492adfc12b2b7b03c436c55bb8bee1e12adccc43060e2ebaadbcc432b6b0c2c53b55b394ee0c0c60955b1867209a2ad6d5ad06060c0453355ad980e0c2c53055ab83da034aad4cc452b2b0c2c53c5573828a14a28facc37187a30d42e9846523e9356e3d2874484d3356c134840d2ae65654620906307fa417aacad06304d210343d0905f07fa56543c38c44ab2b417c1fe840d2b5955ce20687a10f4a1e1c3a3957318823224643959507fa1dcc8c25595a2a60e0cabcc267175955ce206957304ce4e6aab9c69d04ce42e2ab8c3091499412625490b89ec318d431987ad2b3e049449980ef0db11806ab98a68874714ac30042698f421e1c13495950746412464443a38f421e1c13495951ec20e8c1cd92c92092322c57585a3190941263b9907e87471e843c382692b2a3d8483f8773074530ce2d28aea87471e843c38c450602305436b830b14f21b8c333907507460ab408f95ab1ebe3154351849720e50e8e6228301182a0c2c53c80ef0f420ad4174904d07460494acf823d07822da41e38c32874731141808c1504f2309413686d718c6183c1f586e10c6a1ae4abc8c55073230cca118aeb074650c4392883e9ec33d8464494190ee64124ad48c40a0932eb431c86370f5a1e843d583cd060a0be45b28a751822502c0d3823d01de55ec11283bf2092) (ReplayFast.packedGroup 6 0x30f23cec6350c621e7485151f5a67e047c9a8906491931ecca4586d7186e03bc31c86350f5a1eac35c80c9019658bc85c91b72b961a7426b86e5119220ec0be8c3b0d6e08940ec81a923e9299600481cf053e201453295331882320417c823b0f86304436b8c5f22ab58841e2840310b622bcafc9154aa6702f4183948b187e1b5c3df8c3709c258841e2916925772d6411790b90bbe187445487f32a6606741ed8c2694cb00240e78293053e20145328c411902322417c823b0f86304436b8c5f201a0f14201885b115e45a4826cb65209a4e7a8b4c6332c61403617c8c110dae317c3e1823b191218e48068b65079a1784201885b115e455630e904d89aa3142806c2f918221b5c62f80ef0f8608ec64487ab047a0324065962f18a2308426a85dd0c3a22ac459883b10ba05f42898c7528321adca064a6585260a7c31c8307187e31143708b590d72522c36b8c3709c21efc3f4d39f115a232cb19479d8f421eacabb46e1a9161b5c61b84e10f7e03bc35c87a5047a0324065962f2172572c34e85dd0dca2324467883b115e21fc0be861d187607f435b92ba839f02f44028009175a1e74a26948b0dae2e8c0e786e121724d64b108b472bf22e7c1ed93df173a17b4b1c8ba90fe2223c9c146e1900a00245d6879d289a073c122948b0dae2e8c07786390c6e18d431987ad0f421eac5d887e9168e560453283e7217246dc34e88e9175206cc2e385c5044a05142f58ba5118e06140c395d3051a572c0aa95af0dc24a6c8064a65975a2994a4586d7174642e434e88e923562ea42f58ba50b36574a3f4cbb1048a5134a4586d701de18e431987ad0f560324065962f2172572c34e963522aa075c112960d0d6e574c82687e90dc245a2b1ac245291603bc5cf86390c660ff47ce940d0d6e11143f49168a2ab5134a4580ef01960324b1795cb22aa1b84ae941cfa9161b5c5d18b9f0f8202f45d5823b039e58ec5a395f92c6a22a43f993a5173a58f61ed9620ac77522c07786390c661eb43d5823d0192032cb17962103ae0f7411281fbac1a4e320e7cbab04b22ec4a4586d7174613845cf823b0f8202f485c869d0bba18744548877095e109c33341cd839a07ec0e74a658bca2e823cec80514ca51143ce55f98f4257e23cec0bd168e090c20883c5175a18d431986b9282a0e5c1c482f307aa2ec45d78b9b0db22e743d9872507de06743a9879d2bc22eaa3cec6090f3a5122532cbad29161b5c5d18b9f0f820dcc05e88050c661ae453283c52c622d1c116840310b621643fb88cb2172135cb1c8b9d07b62ec434e86e4ac731e841cf93a52bf20f9ab1ac4e10c3a4e7c2e493df176158c6077823d0192075c1ec961b271929965328bab100a2eb4b10939b173e1f041b99631168e5604116840310b2232cb1a9637848a13443535635973e1f0435c9633a6a21b92b18cbad2c56574ab17c7ad0f5648d4a068225271a068c141802cac574cb4b12c59b174958863d0878694cb2eb453290b8ac03168cadc4a65a9161b5c5d184e1173e08ec3e087a10d721e1c9cd869d0bba55a430e480580122014abf86d71c5e092453a8c5f14ca103494b8413190208fc2718b65078a29d44cc83d507c230bc64492e98d864e7a532c80514ea55fc36b8c5f01c2183c71786b92c4a2d941158a64a577588425c4a65872e2b9c64396010b464b246404805a5d255fc36b82d71c5e0c2453596252ae220142069297082629cc11384e1078a0f541f08a6510d206743a985e1273e4dcc45388a910821fcc1d592bb289120161848a6b0c1e0a4c35c8804ac4f1724a9d4805872e0e2438993e914c61ee41f787250b4650c4539883b259220141ea83e114ca1d4c43456259c5e58661ef931ea5d355fc36b8e2f2c4a103494b8413047e4ba29aac0c317414ba61e2957f05ae38bc1ea83e1175a55c4528961917562e7443485e1273e06743a988a726aa4ba442092bb07555896b1296272c5558b64748ba8ac5738bc1cb838907aa0f845d6957f0dae1ae4ab88a51174621a45ce8abb175e2e6c115860f01c21ecc1f69629833a1d4caff5627ac4a0f7c71756259c5e588e964961eac4310dc2bd561f872e58765d58abb0b462ebab0dc7a10f561e94aea82eca3db17849cf91ed039d586652884e51745585e09a9218aba3154ca5c5571aae22d1aabfd5d1175a29d417d8c109c5f38bc5d6957f14e9585622480f705dd584eaf880770dae553a696c58b1a5956f631a8633258e56f21d6c3ad068958460d5922eac1f0a648235229a45245d2b06c0730519582e77c829b21292f165668bdb06ee2f12b04c3d901a94cbe31a8633265e56f6ade8128ac0f17aca9d55e38156578ab02c0af01a1580e025808eabfb527c96c55d781de1024a8195d6abf706cc1e155f780a2527aaf8c0770515575603995d4ab8f014406a55bbab564cf4069541d81e6571a70bc7bd0466385a958c7a12b7549d62d0941ca09b1b5c3d687ab089a4ac400d927486270c4c817481789fa18c2189c6e3207d09a611e85030255018612285028013002403088152be9018600495f704d2018400495f12bfa57ec31a8633062630449ba904705b24134a0d82d0862741f407f840907f60b5c36b80ef062620ac9249603102e575caa7804b2b91580eabd9503209a0114ab08f5eabfb29d45d682fb18221b5c62f80e10c1e)) (q (ReplayFast.packedGroup 6 0x424e342906588b24762762ced31e421a14924880704be00bc021803f1e2a3aac21885030ab6188a25cc63109721f7660785a115a512e612c82b5052218d432986d705d23b1221dc00900ca1f7425c843b20ca1b5c53a8c1104b2556c17f83951881419621d8a750dae304417f8c4115ce096415d839b1da316946434805830e0dba25cc507001201943ee9065087629d462f84df0c6a18cc36c82910ca612e47e394d5100e4924409880489730b5c03282910012096432982bb056a0ba425c94d5020a201c76892492ac112e61ca84b8a0cb10ec53a8c5f09be4552531d2970a15201631a86330db2564c16b91dd2ac243141748805214520be1ca9296887720bc21d82590cce012c047806b072a0aca417c43b07f60a4412c86350ca618cc15d82b5071e0e6c53186e32456201c405924910d620bc83290930db20a3cad984b100b6365c84c8653097a16949498f20a1270b5c174830d2ac2041476950659d324aec36b909294c7096421d82bb073645a45318f3b1fa61b5c0829064a2d3096415a8633240655d4852cf3b08b2479221dd2370c6645a4ad686d72b26298c85282d70522194c8da932f29aa201c4098507214610ec8ee532fab5a1b5c53192baa36b56b436b8a6305ae0a4417491b4a577141c7e3526f9ece10ec7db5237ab5a1b5c5319154887b0074047443b887a10ec13b522b84be53548fac0351d3147b61858a68a2d356b436b8a6305ae0a4412c8653056a0ba48b491b58a0e3f1c86294d5257255828b4c6d722ab141c90150a5986e0c2c535500d84b20e5415d47dda01a1f72850d5db060656fa84cc2bb1e520e6c849d5d920cb56cc826c5a514854036b0c80d29e3b3c843429249299d3b1679490c5006a097c40392490d0a46dc8f54c3da46e0432402c66d24dd1f764028c4114ea0bfc6088a750dae02f428384b98dae317c6208ae709be038411b86b9010204343ee8879097210dc21c8c750f4a16842bd8c81184308343534a6583da4f7a531c4f709ba29aa402cd5b2b6e073e2d29578833730641858a6280cb002440280650336073a472c3972899066e472829304863d8499786350c66066c17986d926ea12f45328c508337239414982431ec24cbc31982fd03361b5c25e8c0926ea29968558f67092e427a0cdc6350c66066a4ccd1f71fa612448e948e584864cbc7b086350ca618cc47286d909fa577455d48e584861044a2683fb01fe0b5caeb830d005e1fa6416880904bd073e03288050012073c6208bad05f20a7c60886d701de317c030869b1902091409487e915cd232611683cd11c91fa6ac68c510f4a08cc2cd858f0c4631ac63a85c90bf217ac2fb857516ca31ec644850d033e11941e688e50dc216b20e7c1cf060e0024149880500ca574ca4586d701de018461b90b90c6a1e843d587e902525634281859b0b1e188c61c8c3b0bd617dc9f5847b187a311493184650d3a42823f4c2450f3b168461f4061824a018409341cf839e574c1b987a52b9e1d24adc41cf900a42645d582452ba642e4a4586d71746135c5cf87c10d7208ccb1581cf080621642cd88cb0c462e9437285f72849073e1e281ce8dc3224442a469b8b422b9a237c1450a4d07eea458bac839f5884ac041cd833e4f6c9f740c181823c742288f168183117c22c91b480cb201431a863300ca0304af0819b85e61b62060c065100a5134060958e833355bc57340c180ca2014a0a81cf05fa019440286b9288a0bcc5aa8c15181e30243d9869d27e213b4ab440658012073c14f880504b2019406082452886047c35340c180ca00240e7829f100a03046208c8105f208ec3e18c110dae317c8aa8c4105f2304436b8c5f05260a7c644900d078a144c42d88af209a03bc31c86330f5a1eac11e80c90196075c0f682252c5e3144b0685dd21250306149829f017a0c1ca458c3f0dae1efc61b84e101820f140cc92bb01de18e431987ad0f5608f406480cb03ae0f74112962f03f506661e2948b0dae30dc27087bf017a18e432986b9188a1b845ac822f273e47b445388a9115a00fc43c87f3119649e4a9a94490dca201c101819b0d3a1a6c435846e81830c1ca4586d7186e13843df8293053e18e435c9621188a1b843f48b5880cb00240e782a105260a7c4028a650f3a310417c8c11119245a47628c4116ca08b41e286d718be266405e82490ca63224472885b10a61fdc62885e5018207340e5803f040608040cc9279100e1f1421e806491935884402879d039e310417c8c1101de2994122800905260a7c05e87ad0f421eac64488c916ca08b41e688e510ae216c41d87f718a217949d281cb185e08040cb83bf044a0c541ae8353184123263ce81cf18820be460886d7100a03bc532824500120a8412c86390c6a1eb43d580c9019631448db88c90bf2076463582250d6e2b9c2c28c74919309143d08625023e2324a0c81a724560efa464d0651dfe124c782479d94ca00240e782a105262014183948b2c6e1e748b488c91d8b091431a863307b64f7ca9b85ed2b5e586c055949f002a06d2464cb59078a522c36b8c37048a18cc62283e721721a744748c3d0366586c852811f1d891e763ce962127351e764028009039e29941839637048a0a84149829f04b223245ac830729161b5c61b863523ea0f2c613879d023e566485c869d1d8a3c8cabd846526ce) (q (ReplayFast.packedGroup 6 0x722588c4e709b62c425e1c011003608f406a4b4f8b4a32d225cc3f117da2ffc30787b12c320e241ea8b4f178656345e642278012089ca3195bf2a6612e4abb8ae8897355dc25c553380121b34a9995cf2b322b62ae7c0090d9a54ccaee85a12b8b303c17c8c3eaa6756fc3d295330e8a2ba2a99d5bf2a6642d2676d593088a112400880712b8a33b2ae5c2931d855716a4f8124ab7f089c00494630cfd311e6238c5d09a6313a623c4e7188d56e6aba95930569569e1e68b628e5309bc3a98728ab332aec17c8ad2988f136c623467f8cfe1cfc2d18c7eab1f41d414990a2ab1b03a41149628a127168c56d504785360a848234227844e290c84995770b4a29da113d093044e002436691230b4a0024366958d05fe55dc621558d982655de1cc8814aadb17d49b552e9986a0bfc604512395a60bfc56c4b69987e0bfc6074227a1260e6c1138a4314ee0e5494b912296af0dcc15d42278012424c36586cd0c661e9497482672c3254cc1ca840d252e104c15d82b3078a0f541f08227041a09b4035828f06da0c545ab956d18ba13646274b5780f2037cabb8b572af62bac9cf8aa896af01e406f86cb0db61ae445388a9115a4a9446b87e105ca0434282824d0df21a64ac680c316d22d5c2ee94690f622d9aac6c97d16b630a43618c54aaf7168c645939f16cd55de5b18c4f190a30b406183a9021a1f8c423556d89c613bc6235337a66e04321cdc7a507361d2a974d09300121b2c3668c0b12d6259c36d8c0909b258641ca8b55081a4a5c1e283d507c2303c60292e91829424e00486cd212650a6a14956d14ce0be4530556d94a250a6a14830505f6301aab4c31f24d9556e0c38370a12700243669533039e424c2d2871aa127169455d4dab94e60bec607471b94860bec56941cf975e29dc17d8c1280131c6c84981cf00121a64aad8713072a103494b83c507aa0f841ef8daaaab751341799535872a577aa2bc78328ad5116a0e938ca127002435981cf21264b24a228008aa671e94a7ac3970e8d53662e78ba89d533aa430e54cf84f20aca1c8c3910e8d522ea0a86b2a88b1e0ca9d483f87c61aca394c3ef0e5220fc0be45c38416170aa12c23d1265073e0e7871b8f4a57cc38d54198bfa1e229f8c38b06914f6e2d18baaa7af17dc2b2516fab721694ae941cf8f4a45bcae2916f039d4a7e9ac86b2a2df4a7c00487a50d661d14122916f15d2166431185f715bd4e6e26e84e9188d45be122916ea6eb06042935351848a4b1c9b7941d01a94cbe2d28ad8a57709e41c582b2a53f1e943a28808a527167c63f526f863e39ba91ed06b05423c5291bc31f1cde48ae10a8370a3b3177c68745138f864a7c28951b58bda17128b7c5a50b36188c2fb8c6c982356b453a95a7188107ee0fd948b18820be4608515595b22b4c1808ae6a1271e943a284b89beb2b9c4cac5a1190120ae2d085a51a6510ee9298188862313f499f430d8b2e168c63640098f4a1d140048c87001257ca032c1470449002631d8065132a0e6431d843b001201941888995061a204c12283fb04b218cc3d2882b24a22ba436b95930b1a16643118ae11bea2b7a415c63b087600240328311132a204c12282590c661e9441586d72b2616942cd858f0c4631b463b8df58aea1554333482d8b1e31da415c63b087601944ca8813048a18d4319909290270e64404c4b92b6119fe2cf8ae4861b0c4431d8065132a0ab421d80890522002433f839b15b2168461f82451bea03fc31c86530c660b5c36b80ef2b5e0c34ac98c37105620b4409880904be00fc01d926f0f5a1eac08f929b062519fe31d8065132a0e5433f4df58c7610ec12286350c661b6460384fd2b7a543cab686e321560b6486349958f4a1d2431d8065001210eca26831101fe2654914811f04b20acc148867f060237d285ac5a1190537d631a865323063e54a6a803b100e203c92487d92ac237d485a916d05d24f5a4cac63b00ca002412c82b3087651344ca867ea1271b6427e86a6932b26549288ae904f2245233fc67f15b1205e351846da2de3e5c7c5848f1f1d0c4631d806522aa0e642368c87247a11b431d843b01fe019414880090c6a194c31988170db20b5c188882d10120972318cf3b1e42125c74c446d8c62134431d843b08da1b5c077909300c111b631d806522aa0e64318863b0876002403284d108da3d8412190490c7610ec12186350c661b6440b914b060245a62d28ad2a2ab18ec004825905760192852c301181d18c631d843b00ca00240938631214a11b24cac3851329429626e84f318ba1b5c0788c0f02560c041218c3ea13319b4220509380120194236843a9e3b151c762c48f11c136160d981ab0a4d12e62d08c7e88db0a4412c86350ca618cc15a84b905ae0c0436c950f0962205c76295752b3242946c28ed31e363c8434180a71e3a3c5402884311e7a14ac849880710d6220c23684931e6a156c2aa8eab29b23cba849c65304b93c76021848f29ea097a6c2d0652132194c01a825f100e21ac34180a708da123c2498f1d00a210c422c91e123ce156c2aa90231b0a477a78ec45923653b16078812b04861e763ce8ad88973096415a82910c6a194c31984b9024255d4acc8ec52a1e424c78e8ed2a127194c8494ec58c6a566431995750ca61b5c1748ec5212700d412f88072492424c84cc4592181) (ReplayFast.packedGroup 6 0x1e241e283db080630b442d819d27711f4e62786cb18ba183c4c989910b9217c463c819f08ca1ff43e98891107616b4aac850d062a554a425c99113262b0419187112bd11c8e2f88f0e87a3212c1e846c7a55a035c024812685cb073c1cd819b044e1ae43d285a3190230fc4c889932bae321436386cb0f7a0e141198ac118ba183c17283c1185a0f24201885328de1c943918c1f18e60e2c0c395f285cb183c61f8233070a1ef46428c0f0f421ae45b183cd0806215c42d885310764a941728c1f02f21c94aac93b928de0c540cb819f185a31e41e182d10172171c28e87e485cb03a43d086b90f4a0e2c19195f306d605cc10a826d27720b940ce82bd078630b21e0c1a707b20f02394d5d9187112e60d782d0839f073ca0a84b915d22b943dd8609044e245c1cd8ae712262b040cd8ad3039e090c208944d06e61ae45758dab15aa1f941ca8c37065a1c4455d8ad70e522b8225cc1cf097231dca0a8c8a98ef12e46d58c231906182411389a30736321c4cf8ac10336304c0e78243082251341b986b90f6a165c6368395186e0cb43888baf18621ca463b44b9839e0e6c0cd82270b4632046d59415183e1b2c62e860f132626445608c0f04861044a2683730d7232143d887e5072a30dc1968711097230b43948c72a4a308740954dabaa7a073a4d0c21d0251073e0cd81cf086f1b0c21b899da246290a361d5d3188510de2d18b68839f0e6c0cd8227086e073c64389a1133a29dc5748c830d96318427183950826103411f83c516ce30dc1f08c3119161b0cabd44378736066c11386b90f4a10dc6408a73181e26444c98ae51b561b2c11883f115823174307839508261034106823f16c630dc1f08c2d190a06743d887532be6307c0bc87251bbd428628c8578886f58643f285a3086d30de1ea83c115bb082c20843c18d8e1e841df83c104ae0c9c1688027158110de3dd86090736066c1138ae714862b4c489891715521b2c11c80df15822b7427195ef0a3210dc453861d0bbe2b6a21bc3f10d721e9443c93872c7e10dc3e881730af91f963f28ae9061b0c3464147e58fca58c4634471b8e362aea1cdc19b186e0e6c9285049842a025a1cdc19b073630dca9a944c986f1b6c0cd87a520924284a6e81fa9817302c61b5651848a29bc026808b00c1593e32386d8a1434124472839aa093066c85085a5209142861cd819b289a16941ca90a0ac9b1a1c3574c0b8602302ab25c1a707b20c7c1df564984a6095c1b554a18f425282b22c891116d590e1998786ac832eac17e8c0eabf30c045aa55b7981a0c0461c55b38d0e1ac2a9ec3892899428660982fd175d0e6e0cd86db2afe56b41cd90a103361b6cad6882f2afd42860cd90a12b651c4e369953c83371b340cd82270e262b9c366899713363f4436b86d52b6e57ae2c78c74ab6f1e94b1c47138d9a066c63587132aee1b340cd95b715cd570e19383beab6f1b340cd859d190d568e5b283cd191151b656f858115c146768ce95a3232146ae00c802701a930961bb8c2494df1eb43d5925302e1066e38995772c821b5c113819b048a29bc3119379265a17dc2f591ab0b4a2b645548aeb079a51b28d5c6cd0da21ac436a86d718c258b462992b12bd64cb46458c4316ce0f3447485e518fa17ac78791ab03660f9aad4c3d9077d51b656e8adb2c8a2aa29bcd37915d2166c63653798b4a5922537c2f303351806214901c8337590cabc96432b6e1ee411386d50da257e4b2087130d9a1e942ce85912b864cb435886012c76066ca4792b102f256a49bc8a6714de29341198711079a0c54201946d2ab14de634e830b046230ec5ac8711018617941939379184d59262cc8adeac8b59145755647834e39bab22c8e915c558ee1c5963aac8759044178712ac831b4436a86d7044e1e94b20962b15ca163c2cd8c732c7231a2b20c6d10daa1b5c11387a50b42164c2c38ae12c5e58e456f563f8f421ae41018197033e12dc57184630a3e171ab1dc2792c751c463d087a50a321c42ac5c3392b1558ee191836aabf357e4185897512ee1942b1cc5190af215d40c28448a9db10942108574a91f53b4a47563784ae10943878650a7bb163c63948cd871e4f7413c88ccac6b0e54b19c3e1081958c63f2830d15bd58be48989170ca158b64cf89a30ca158ae4c889930ca158a6008801b2c37076406a55f386460db2389c7131ab61b34afa516f808a024a389cd5b0e2645baa13d5dd284d57862c38c76abbb167c2c68c72a24357742c69120abbb31942cc8c76aae31684634471385e61c4a434c25504a656ba3f2c59d0b2a2b92389c6cd0dae1c4caf0824725920f14aee88f5265a54ec31385c90bd61344af9886914ea317c6288c8916ca31ec118807f01c21d44061846511ba1f940864869861221a4ab88a6b14d223a453855f3975a2e8c5d08bb12c5a2d1aaeed5e1252e0e5c36693e92bba167438955e18f4a53d436695f32bc157e647e88fb0ca157ce36695ed8e26168c9f455e78a3215d2389c71315cd5786af68c80a7d34fa46435563aac60a94a2155ddabce31aaaecc2f91819575eae28baaaba729dc17f8c1296d32da45394dab9b562eaaae7c2fb14d156fe2c98ae4a6eb15ec9ba8574ab3302c4168558d8b4a342aa99cc5d189e30b463c93c1a7062fb69e0938a969f16845a74bcd8ea2067c3bc88eb91d6))))) (q (q (q (ReplayFast.packedGroup 6 0xc34588451f8d56035401286cb0d92564cabb851f27ee509a28fc7a123561aac06a802515821e2405586870d9646dc36485ff2b62171c28f963715e60abc1a1568da8c61b9aaded10921f243ac7f9855307812cce37395770de21b2cb468ce1024e099406a801b2ca6553c12288d18dde509a373c8d107ca1b9c34387a10f4a1ac431b965d2aee13f4260930d0f1217f465748d18dce50cc34386b12cba55dc00484fd166623445864b338dce1a1c358965d09fa0024abb943307165a3c58646e78d0e1b9c35883e5047a2ccc3d687a10f5618ec133965d2b7a03c43c480c903b207a40958225245e050c1a346e78f4a5374373568b827e05c2ae7c9e70b46248a373c6e728664cfc58646e78d0e1ac4133819b28661a6435c87a5267e33345c995cf2cfa574cb4588591196167c3738c80ab9f2e4c66686b906e6167c3de840710b2232c37395cead1b0ad415d81270716504caf4514b9d323ebc2298fb6961b452c58648d189a21a6435c87a5199a2e4cb4795d30b3e2342b45c7bd080e10141c2968d2d1523463de8c810dd6234442e8407080a0e14b468ab4ad1f1a645c98afd199a134434c86b917261ef4203885911961bac2cf95cf90562cf25c9cccd0d721e945c98d32964f2c9c5b146e78f821b9a68ecd1d0b162cb268dc3c7185d2c9e1e38c2c95f7346c57d8b27165550b61c5964928592bf61c2837915f947660da822489732cc425c92ea9727216446596912b9e1f0c5c984f30dd52e4e8ec8b929a673334b4783732d26574c97c935726be34cab49d48f15d15a4642d8859115e232cae78b438f861874279882b1685573e6998d0b0f82573ab47c4070f82321ab46c3c715ad5a2e2cf8ab495fb167c57e55cf89d21baa666d441046608b455a414b82961582475c59b14311dee475877a972f0cac1a34849a73e21241d54b0dab9e2c324f4c9e9127d2dce5cb83c9079a2dca5cbcb97078e333228ec51d0c0d4d1e34784bd08f546ee2f887849f5b08e49a348f39f5a46ec47984ab094e46fa8b8d59722e15a262f7933ca68f030c2ef9346ad0f05b40fb5685841a188a9b5c5ef26d55a0e15d836105695a063d0967f8bee1e22527c2330452293ab3ec2bb056601acaf453278f5a1eacb369327051d30f661e861ca133052c2934af58bda1e12576c06321312a9e022808e9517082c3124a4b9516292c1858af495172a2c5534a4b99c60bfc6594a4594962bb4523830114892bd61818c9894972c2c52582ff15e92a2e53f830115150c362d2830cacf705042ae55098e0654229fbc7a50aea53b49fb565ba8c6509a592d65b09b6139c4f64b1196222c942698b1898cf0e2c633567986fe0de448e49e993d20ddc4e35677891a129c7df56758f064d02acbc1a72b2e0efab27c34700cb1eb43d5814300c958460d79610a74b091407884fd025134b615782ab06dd32d63fb93a4996315e4a134cafa6ea509a599c4212c9d2bce3d085c715e614941a38af7828205c2579c7a10be21e221a9c17906a52bc65788af7195e2bcc2c48b3295ef2bc465a8d2d15ed2bc66588caf15e61624583830115e132be2d18591195d32c665a8af70b1632c2b39c491203d59c679486e31e75593e211964f2cdf03c4264566d80e657a2a20c23b045e08d4556418383065102b35c57b284d59a68c7845f1e0d599e93a8cb50b4a2bcab32d3eb284d598e9a08502acc319bc22255c1841a570257bcaf716855976319965c95ef2c341808af6acab01dcaa74af3967a2c241808af2ab1b563458c543da84e4946a76943c99c308349284b77961208a45bb4cb199620c046704cafacaa32bab2fc6710569597631a86d89993067c0ce8cc8acb727d42698a06acb317942eb8d02ac9f1904b2755e98f5a1e843d595e8acaf1a3c23f4ce581e2140a65acd3319ca0c0465a56559a4e0c0466f56538f5a1eacb22c0ab01520892b1fc0710891586e055961aac631a4416855f3824a03bc0fd4bff97fe161c5fd55ef816a0892af4d2ef051d576633882b8abaf074406a4b278b122c9aa9fc2bb071654fa9e8c20b27a1574e18f8e6f042a0db2ae7c5a119c956c602680d52af7008c0b85575842e0f0aaacc24511e9554e1ea92c8aa7b17eca3255358bee51924d0c20d13414fde28c8ac0a70f05cc1b852e9872a103285ac01b01ee4e32787c6cd2b6538ae1f092c89b57177c918492587b224924ddc32d06660aea492c3271c550dfe492837f13752406480837f11f131de12a825304ae4fda633c7a5030649b40c3954f2c6e15f262ec397252d066e6ad819a986f166c63549a38cde55d24c9c01f0891212e093871ba4b655121cdd2e914d1073e12982510561066e425839b15ce073c0cd871b28c6267238dc1cf10961c6c1cd946315cd1c6e42581cf252e066c1ca871a909716949bc839b190e1b2c11389a3133e2b0436487a52c7220b23fed5cf18111e2e2fd83e50f151f4e31f86450db11d561ef92c887d7183c9c187552c890f0662b8c4908ca319a172cc39181a0bfc53641cfab6242d40e7839b0336089c17285a31902575c61f8c0f0fa62d8c3658c5d01d2183c4c88993158208cc3de83eb0f421ae43d28c4f07ca0f049868789185a31e42e481a127061d5444c8851116a1fec3928173183e0e2caf947d38d9631740748233070a1ef41f587a10fca212c60f81790fa6) (ReplayFast.packedGroup 6 0x34d4ade8065102a066c9ba95d90f161e94ae0836d1ec323b486b4d35801234d4958824528324dd43c580651ec2049421780ef28db07ec4e94d359a6a506440a80652c393196a36858f0b363192a0cd4152b7234d6a0c819b00ca57843c5876b0f421eac3d2959f2b822f0c69a8245024a0bb40768eae9a6b415c7be85030cb212c425e8d3521f956e60cd80090f1656e412292b11ec210bc4e955b9a83213440cd806500124f7c2e483732b7158f656f96378b1e3192af0c0090336445aaeecb9f15760e145d755d98f42590aae5d4152b7156f63d083390f0d56e65cf88f717555636855907d052e3ceaa9fc5650fc91b6633784c10db154ce2cf8b27964e30faa50c6e726bd5106b2e95b2a87b114c8f346e7a6861b9aa0ec5330a8a482a819c54b0a8614c48194a6f94de3102615cc3916ba0f1c61554198f16049a9fbcf5f052e3d9a9bac24307c2102a9a8c6612b65411e82395cb1d7947268e4839ca64f196c83f527595862fa41c28bd0a4230d24b458340a3af0d248e4c35b068d466632e911aa133195c83e50938cb2197c8e94eaf8ce20a2a753c7010e063bba699cd331d4a3a9c29d8eae9a6734cc2a9853d1e6534ce78c853f1e21346e381871c99c743d42a58ff0999b01342ab8af697873b9482b829721190c5e00a831696231c0438e478b83361e2a425c1b31cdd1e2e425878b0df2140426886cd0d962f0c3d087a513a64e3cb1087850be215541ed85c90e8a15d458895dd2bc12f0e36596212a9e0f94a09478b8336212c5e187a10f4a1e2c4e9938f0f0a4ac42aa87450aea509a3c5c4c10a06553c3c59412978733b4670884b0f421e949c78785256215543a28cb090971eb400486c90d961bc4355884b199a2f0caa74009ab66002468d4c9999c60bf464c4bb997fa0c045dc4d1b8cc2274a676d1051dca11748784ccd99c24f4409589332c7d319e02e919897ff2ffc2c6859f17f12dde1ce832d2ab526ee3678f2b2cdd1c3e7949075052e428a36ac6d523ae14c48e446d58a5e151c908467f8e1e426228cc03f1d4909a632c825e80cb019413486cb0d921464ac994632aee066c3d087a50f0a509c3f285750aaa32d228cc26928c61b34abb86cb0d92019428c81272b821e843d28787137619fc15c82bb251a0db4b2a95e904ca006ca1e467f8f4a0ce4adc966a8a331464090826928c61b34abb80650f4252843c3941318ce26ec15c95e924da509a28cc2690d96518cabb806519c21e94a50941316ed09a63d294dd04d219fc36b86d52b2621a40328ccd0f421e1495887a5284e53b42ba85190aaa27a47e84ccd84d2022c218819b0cfe1b5c36a9593196b43dc22890f084d31e94a6e826893d3099c333426993d219fc07786d70f4a09a40308503282633845bbd54f2cd527a633f8065256203bc36b8061271e066c4e9cee508be43c233fc7a529ba19fa468c489093643a233fc19b2866019433f88d100ca4ac404487a10f4a1e142f6933f09fa1f4caa789d2889f4414878844f21ed23463d294dd00ca2344388878b0fc923465bb89e90a060194a19819b13d22ddc26096212c7a13443d087a50f0a234405e95c12cd523462e483c50f4a2c34468935310b630b465a8b6295fb333457e49e996ee019412292b109fa4d042f68d1b18ce576467689e898cf0e2c19c8c669a370194b104c67acbe0ad4af493272826567a5bbd33f033650cc032867fac424f7c1e285c90cfd2d0e1c28b188cff19fc5864b33a91e2b6248ad48f122a2ba2592d09318a52c46a998c0e95fb51045bb4af3878e30a2537cd1b16c927d600b802501a919fe3f287110f4a3334468885b115e19fc5a18c828f171e843c549e98f4a1f4c4e9d3752241271611d8233126d23466668d330f7a10121bfc37f13d10c364e28a0712a627d44e98a290e4a17541f540658d0e0c34366851f00ca1ac41f2823d01de21a436b86cd0f4218e43c485fb0a0609a49638089011603240f4964f0059147e13386b086671f0420340658f4a0c3436695770dae1b5419980ef00c2564c032850311a1019618686cd0dae0ccc07780610116022434386b1257618e431b82452cea1e84b408a6f068e019493e437facf20e141bf4333861a1b3434386b106660c3436686d70a061b5431b82672aee56e4aac85032b6259d428f46e78f821baa28fc7a10f4a1e241a385ed213215d48904333861a1b34a1986870666022c28f86b10d9a1a6413395770336035495d941d161a0ab45c98afd21ad147e199811d061a03bc36b86cd0d0e18942fb96510f061ac4045826706920ab49a843338d0e0c34366826b19c21ac436b87a504ce55dc15a96552cd50c3618687110dce1bc49b795770d961b243d2851f2b260ccc468c9a12cd51c461f287a128310cce3d0830d07ca1e2437395770de20c349b787a10d0e1b2c8db956d01921aac28f81170d92564ca3d808b07ca08f40cd87a503d20ccc1a395bd04ae0194592922e8a3f08f437886cb0d921eb43d587a527a23384093812b2a96594c065963f2a7e0cce128943c861b1b9cabb86f10d961b2459995932d1a0c344d088d0861b5a3437386cb0d922ccc355947b01160224abb819b0de21a1c08e91b72356035401180252ca62b0428f8783061a2bcca13871118ce0cccb3e4af387160cb43888188861b0c3487c90eb2206123493a958c861b)) (q (ReplayFast.packedGroup 6 0xb2b54c20d0aed5a9e0f3934a86371c1418d42738cbe09ca13fc5e1079a09fab52c7bf0c395a8e3b986550d3d144e11d8512ad430fdc39887aead3f1c843d2835904da0bd252ec3050f8229726fdc0b91bf55a5e03b9696ad3b0f943c6569b8e5e1d1ab4cc2270ded487690e828ead2f19dc22452b9a57249e2b4ac6cd26464b2494b8389072a0f841ea94a92d26541cb4a547f8e6e15ea9fac3b327e91fa636692570fd20bc2770c4511dc140ee32e947ea03f40ec80f848d20515a56178924b01ee0a32b49c01b01e60a3492b56918d465a0423f568f8e161c1c3d7568d8e661ebc385857cad0303cc925567d8aaa4dc23f4c0f305a50c3e3f4830eacf3058c0b49314a62703a498956618e5a1cac328565fa6321cac3a34113846e044ab2ec5f70c414d76397874482274d74089565b86160ccab2ac4fb2541594e05e81eeaca308f4acd878303e1593e0128480ac7f13fc9504d9f87ee0e744768abf1b3d58ee0f880bd0145584e2b780750895502e397857a97b7196c42f870326392eee1ec940a94bb1b0406f817494a7294c5dd8a5d05fe2f6aaf8d1150a8243d2ac7d58f21ad579e2229661176b19cc3d74a53976a0c2c1808a52976b2ed41818a54abc3490417a86d72cc14256a35802d262a01ac17a429f85260a7c84a55b984a60bdaab8c017003e0242ab6c2370809209611b87c1269e1012171c6c105c62094376c7b90dd9497692e8156aa6329b461c830b18d5264e3218992a83318fcb1f53adab7243bc88a85531fed393e3198e4ea74f0244033806d0999339e349847a96a30c1c35f84dd0dd9233e3d086f282c31e7c3a2415b82c200140ad46e5841e495a25bc4650d7e1ecc34e85d30ea21b94467885110fe16c410184b696932d245a8830116992d2e1e48b4a97bf07040e28fee97932d345ef83cb179132663df87b519cd2ee664c8bb8a6a31974a9846fb80721bea981c303274d47763789350a133197c84c4ccd83d23332527c231149d428639990a0a36b1d6c8da4fc18e6a58ea7b0c7332bcd287632c94d4924b1d8449248898eb655b2402c73b1009220633b95f08f5705bc9d6478b8c1e2202388c137111105d627b930280cb05e40ba4009943a55c400480650f4a506ca9987110096024c0369251102a3f049e7471183360024388831123b91c4603280091726506c50e8815033655c49ba87ad0f421eaca0c878b02361f94a1387110f0e1e141ed85f1036a08940c38f608f175064004878b143a20543d687a5134255ac499942724b215eaa0cc0650012287440a819b2ae21e9410681230df2509c2bd806d098a553c36b86cf283157661c08c34a37f011408f91beab1f423414a90568ce319c4b0955718012066cab8946306224d448ee5571943a01949ba881503361e9486b957111da2014a13557191da19c4aec52758982553a910c783069146fe9b780d49f630c1c1808bb69f533ea47c8cfb10936128c2448fa6963b49d47c88b1d19ad3e461c183871609189612286249a0b129c24c8f9097032e046824d218e86446258ec381163934760cd8cb4943b1e943a28a1c9727005400e8092943b1e8450e878717261b3403280092bc250543d28b772cb528765c986c900121b2cac986f10d5651ec50e4a23809256f250ec19b089d24de68e8d208b131624511893c8b13162449b8591143916262d185891261121e24c848721d12e4e8df831100ca00245c986d72bc21e843d2878707c21d1491054198db201b40498045271a3ea44688fb0a71b2b6c2d08c4ea56355c456f522196ee509a8eed259196946fe8df80650012012c3d08b930f0e0f843d2809300d601a43a29418a37f1e845c9878707c2002492c8065237e07ec65a51bf8012496403280090f422e4c3c383db01de1eaca0d938d24c60e349f593791f834ac4a134ce399c6151c2a48ffa90331944b17962b0b162622153c2a71032215a5adc68f08f52bce61a8af316b53ec67d8848b093a46fa7d8cfb1090a3f0268cd1c108a24772684d58f2209136e68492211a32136c6775533802e007c049525980da553a5c9d4150f4a1d145c98711246f4d643f24b9380120194b2786d724b20c44af087a50e8a1a641ce92370f4a1d140cd8b0d21c254cc5c9564fab66496400486332b261e940328745073a4facb2796812241593e3d296438e8a509a92cd5b30cc21e0c19d856524b14c3e228845b23b949663c193410f4a411a81bd259261e15242979036ac534bdc2fa8af69a13488468c8d0897fb13a45fe4ca385f2328a68cd22109ce134c68c55fd8cc251ea262c66f098a564aaf0c06b1d5d572e44e88629f5714fc7d555bd8cc6035aadcd5b91ff615347f855b98aa2153c87a478b801204743d687ab00ca011404992d90f421e2cb1487888f1700240328045012604743d687ab2bf9002603287a50f1600243a29463282a5704adc95bd06de23b40cd90d6ab7b1e943a286cd0d92584cb328cb2ab7350543c580092b721e943a295bd03364f7c2e4837328c61b24032839d2b965766b099664a83350641ce55cb824e2f0c26895caab731bc409354198f421e941b8832d0f0d4ce60778124a1533cd483d82972151411e3a287e4996719c41444c9999320be41838cb28dd71efc99c86ea9787411c5e14d358aaa52425dccbb917b11b9e373833297f316145fc40098012) (q (ReplayFast.packedGroup 6 0x5d449d28baaaea35d445d557538efe52a2ba8c06d089218f4339863f0c66583c0cd95331102538c21085012e720fcc3d792c9282a0f543b4960726f1140628096dcae9f4e94b0e574da74a509aba2ce7b095235a2b9fc59f18254a4e17c929318254a169428602a6e730245d082fd18a141a62f0822f26e53d6eb9f8f5b007a41a2b9fc03b00863e9ab91c6730e5e52aab07d7452e7e048ca2381fa853f0a7cb079722ae9716d43b45749951a2a0424897479ece0a4c7af5745ae7e13fc9ae937a8e535d0c5468729085230d417c8c08ae872eacba0cabb0b2e2e92b9fd73f11ca07eab9fc6f72e7b1b2c92c573b8d0e1a243d75739ae7207ea64dcc9b08215ce6717973783365c6ab9acfd10ca21a3492557338d165c0ab98c6870d1a4d6ab97c1e927b1424e9f2965721252c965928c4ea1334fd43d750938d460bc223bc0f508ed41b6849909920d956d662195b5190d488e9f286a2a157488c8d15021a042150c80d444d8ce61cbc2264f6d85b23db2651cca31fa6328c8558fc6ae5b126cb9650ab9946126c7d7507da0fa0a4c855572d891246f2b95c6070c065ca62d98560ae3b1a34b8e4a8da0d60a4c84d4a81a0e60a4c84f48e791ce2a345404c9b841e0bd2546c2fb05f22a32540ca81060a326ab93c0f101d611fab92d175090a45b2b91c29f20bd5c860cd86f69b432e8461a830514d106eeaab80d4826706ec099815e831b1e9437b4131831a04c4a8b47118a661c42162c3a11b420b12b8fc2d907423012b8ed507059e02c417a447788ee48fab8dc0ef05e95c6604780490565391e7238430ae2f08bc2e7861c896f135c25b57158d1a54dab73c19b0de5556eaad8a51010a290aaadc08301022aea8a4c73b2ab5450e1128123012916e634985b9090144fe25d9696a27337ec999847c9adf12a46b7912a816702cc25f847ca26b15a489250038b72339a7ffc531225d35e602395029adf12ac24b8d791ade11647ff4d6f9ade40142ad91469fff35e42518497095644e47ff913d227e52c48014fff9ffe52c489a5139a27252c4800513d9ab212ec91d80110026536c224505d8e0240ea6bccd79248641726bcd14d1af245242aa852b0072450c38088e391c63bc62d2903a9b1b3634b734d799af23bbe00a84309af344f47788eef00f252440a78699017a10bc2188d7922853bc68a48ef1092e3bb489d51498956451a89ecef1092e12ac2a58533228a4524776913c9de318dc2174eef892e12ac6b74eed8b66149a6b7c42f279e10c431a8ef11dda004c6b7955f1ddd5c4e13c82f4ae230f1c9b0570f86ee0c04373481b8d4a206c96b570d833a0f2c0e541cd8bae0732b85c2d92ac154be2a6949c84eb20c41258703026a20043e282752a5d4eee30a93baa5d30f549745709a7660caa969c7b325a55c1e10e8576ae0b198c15d57038aca557c2b054898e0204dca4456ab87ca07f611e81f2822b011cb55410f821e07f408a570187de05e43fd4ffb8a8a150c7fd56ff9b6a34dc14d8d9cadfb08541df4e118f6e067c2eb8e10adf71cd41918370a79718749e585b0abdf515c96455c38ec2570a7d6c4ef1f593ec63bf87ae88df03ecb47846e99ab0b3405895ee92530e5c3a649279252249c016431b82720c6a651cca3093a12a49014ca3a3a6128c8e04c978d16120221dc43b04492cce5998bd1192e0bf466a4b339f62328c5f34915922a2ccab7cd4ed0af208940a09458adef195c32d9216adeb508c64346ad8c8e18e435656f38c66112aadcc2552b715bc61908368addf1e841df47c9a78607ba13bc7c904ed031608280c4818f00e40df80c6addb306c61a837918a55bae1fc8c08aca70cc4b2982d49ee70cec159491587f624525efcbdf1e8a070c7b9424d849a027c3e2526b8c6a49aaa8cc65d2a322c42a77c04d29dd5a9627696a4add304dc29f96e78e021452b72c5052d2a141ab71c88101f65a5ab70c1a9048217bc0f956df8e5e15d2b6ecac10ded5b6e1ca840e836317b431041ad836206b2b5bc0452d6d5b66936867f24c15b5e121840a910f096c01f8135110d533610886a69ec306cc3b383be963f152c6ca41ad835a00b251ac543299911e628b8f61163e15dc3cf8737042a1adc32884790b8d0afe15f8a3528f611846a74b39967234bab6ad3c70805593eb278650ada751ec09356d1842e171a9c2c1b3270946d628b85f10b7d2a2e2f68a8b23691d7e3af87630ca15b3e365923ead9b197429b877516215b2e07884ccad93015421a56c790222872b62c0b7090155ee009957aad87150c71d55278866157aa66c54b1b2137cea6696ba8fdf37cc1988e088bcf0124a9342bf9d0228d43308e7d0cca194c3198daf08c211546a78e51295611846a7860b0c1213449e782bf1cda155428b8e73093e188468142bf8a561c042f396bb1ce6222c441855b0fde234c6ca803f026e0afab56c4692d5a5ad22f3c49f0bcd5b060368092ad7f00740b856a7809a5a9ab58c60f0c165ac2b5ec55725ed062e2ab818aad6b182c30496b4ad77182c30687010a2128d622d8e408bcf182c30687010a6e179c51a8510ad730a4412e45e78c1618243b885370bcd5ade057802ca5eb182c306853b0e024bd447056b58ee2179a97ad2f50a215ace05480af247d11a6307860b0d0211a2b58c0a108d55abe2958430ad5b21ac44d56ab8282) (ReplayFast.packedGroup 6 0x1194951491d884210948a18d61123a16944e3497386e625ca466c8af10a2233261eca0b179b192c31c86470c82168cb154a0ba28624fc2cf89389337450c4cd859b139f166449f499ba2861eae50c85a5125d0a4e14b82931db107262118425261207244e7938514350726116819f03911dee20f842114160cd43bd912f08a244da3bdca0b03d6266c61e833b0f560f140a78d7b0c8e190431c864b1262253c3bd8335083e10945e690591f0644a401d905c979b10846f884511f0a12444f847b191a60014a96477b8452172420f84230b46287c2f585f713e2286c513819f0ea21ec43bd8bcd0d321d0c23647ab941607ac6bd833b066a10842128577041a450c6b0841f0f56114488e841306fd1eae6f89143084210946b08021083e0064892905b1f0a447c22f865f09220dfc77587ab2866024a6f8c41f0842108c8938451226130f619a8c3c9af700ac00c8170987b30f42108423084a1634228913120b644cc7c291370cbe1c049928d88987b107c2108425226a44a2505d2ff130e266e4cd85470a5e107c2129037066a45124cdc41f084a40dc19a841f084a3ffc894421b84361eba4c7c73106d50c761d0831d24724b5a4c1c1ed252125ce205837e92df197c6bd495f80124d6a4a2c31f06d60da43cf96fc922f1e7c3c3429f853e563a47ec5cb2781233646e878f2e2d1b962fe878c8c9f108421186cb09f6131a109c21305e625da109c977042658644a242ed86c60a32111c23f2875084e4bb82ed0426088a2dfc60f1255088e47e822b248a192c31c86470c82260c4d3860f01c2088c466896f105e58ac271939f116616fcb8089168b7f108c212819f033a263c9c28972844723f42e48223018625fa111c95f248a260c07089a70456192c31c86470c82088c184899b2d2a58ac27187b5187a01fc48b4223a48a260c07089a70456192c31c86470c82500cb1596951336139435f92d312fd084e4bb82ed11fa282c0db8213248a58d432086470c72192cb15899b045617244af83090dca192c31c86470c82260c4cd962f12be038496f92c28427009c32382130826103410783d705a64cd2109d635004e191c2118425042610441eb878105a6088cb68933484271b341fc820f042616fc92b87af06c6193a505c1b711fa49140138019019e17dc2f6841f084610944c1898f130e3e9c4bf49f78416102a176c97713ee0bb24fec9fd146e1efc51d49fd8f721eec51949f787c618e40138647083e006421180d10d6a5472176c977004e006406782ec8deb107c212855c8dcb138c27c8a0a8b7f009c32387a10eba0b4c92542ed93fa1bd431c864725d616fc35880210c8227dc11183d715ba10342088df10dc9088e0158021004e191c32087e905a606d41469335041e088c10e841306c60bb24fbc0270c8e1d743bf82d313ee10422dfc423084a16fa975c6390c8e1ad24fec41f0846547237ad245083e108c4fe86f50c72191cb1a86b493ef083c99a46f591e627dc36696e50de927f6aa786db0c72191c35889fc95bb0f5c56e92ea93fb107c21188f32c6a27f2aa7c6db0c72191c20f84230ed61abca8ec8f312fd538e061970ca8d30af44245293863e0d022e0c5ef0b813eee1e594689f4f11940618fbb0a5e3e9a922c6d70842108c07d84cea3b3085410681f2a2871cbca764d9f8b26166c49c45c1835217026bcc5a30b1635e450c872f142535e62c594ed14252dde07d9244966b068c0b181f28a431c2c290479da71e52bc0f8467189da1a7437545019f924f921d6c3ad06910666338819926461402338c1990a025cf46bc83f929c601b43ce868d2e461ebc33893e52e3a2cd42244671ae7a35e433883f929c62dda6bcd2952dc6492a5bbd6e31f92061ca0d82d328ea0ee48a1479d83321404b9e94e30f3a18f433986770fd22cd694594a8949b2d641828a4c8f3b1404a71973d0332564c9f28fc926661a3433880fb28360b4c0c383f900da1e741d88d79228648fc049804b2e664de23cec1992b264ccc9f28fc90ce2506c511879d2a0a475a3cec68d2ad20b4a338d24127ca4dea280c06d03320254077879d1f9219c41c6916f2d2e2cd4280974f012919c60cc809501de5784036879d1f923ec4b4b93330ce2506c1fc94e32ad20b4c34a87ae966b01b4a8e479da7ca553c17a45018a021e74b4b809500da45bc9d28df48f3b0664b4b809500da45bc9d2830705e61e72540c77d0f5d14060cc83f929c601b49f2954f05ea085c10780ef2676012c54685070a011ca625d8e0c8a03116c68441998332025227fd68f0a4d066628086192c1e5874b07819b0a0213fc379819905fa5cfa27fd60f0a022cd427f960f110201b40498049053e140430c819b283645bc540839d1f62367cb9c804b1726538c0c3914916ee0c7ca5487af0dee1df43ad812302361ca4b4391d889ff583c440806d01260124280861903362a04b9c959309fe3424273929318693ec6339873b29552a0603680930096011c8b783f3150219cca55856d18ff15843f24a818486538c5408fb118fe18ccac980f1025213fc3594fb1a9c65cea63fc6b515033ec4960450180da024c024804b2a6645bcb07888108425d445468a81089218cc31f8c7f0a0257148b4d1691825571617e95f495032204ba380f1274a2a0409482432b892a0625d8a810922313aba8c06d22de)))) (q (q (ReplayFast.packedGroup 6 0xfac1bc85bf036e08a4301830d146e28ac5068a3b09da5c5c23288a71eb6223c073430d836e108c21285c7062a168c5038a330d7e39bc18643eba2861652109c13901d2107c212821307d61ab426c8911127625042fc869d0daa24ba26cd14309b2169446644d98d5a107c212859d147e26ac51d43eba6b217dc488859b1299084e0748139228612cc18a83eb0b3620f407484b3062a04e41f5859b084210942bb820d0d4e05cc48e91430b9216b43c5822909a20fbc20a841f084611947ad80e7112a21f49db85a5147e26cc51d88e9079a084a1f5c1b7084253b43d28423084a15dc10e84cf042a1e7c2e3891d07de1c848a185c90056107c00c893f126a24ac49d87b90d7e0fac49083bf078a23a44a085f7125e05c481b4139884203a4a7687a5084610942bb821d099e08543cf85c7123a0fbc10681732286358425985c90ea204e4353946309a2215447f892f126a24ac47c85f70456136247fc0e9084210942bb820d0272215435384d128c612cc3a8891d07de05cc8a18d610b9208a42d6878b09b220f62fb85a514311e2e21084250aee085421194ed0f3e171c8a185a51455136620f842308ca3d6c26c45ad884253b43d28423084a15dc10e84cf2286169450644d9833e182c20a80e7112a226443e885d0ff64edc07088ff121e24044d34139896603a43a881b7084253b43d28423084a15dc10e84cf042a1e7c2e3891d07de05cc8a185c9082a107c2ff852b0b7e08a409c8a371456283426a84651eb6039c44a888f10fa229c9db861d13661f0c109413982e6107c21185a31452281c2328f5b0272134426c89a1121504e60cf860b04520fbc20a80e71126225444c883b10fa1feca1893b701c209b44d8930b1215039e0cf824f11ba16b43cb813929061e2c44580e301ce003a2dfc24f082a107c2118939127e24d449585bf0f7608bc0cf84d508ca5c5c7ad88a7111e1f442d680e301ce04e4a7594828ea3450c48383790b2b166c49c8595127d0de621094ed0f4a108c2128577043a133c10a879f0b8e24741f781730e42450c2e4895512722444497893f126a24ac2df87bb0bfa135423289410ea2517441e88b50d8a246410983792d3d255618a8bcd12a9261e32586390c8e1904b154955884253b43d28423084a15dc10e84cf042a1e7c2e391430b9228dc4aa8a2b141a26a4453888f270656a44eb4953a286282c2d085a5146d241e8a18855119a169448885f9125d233650c85f912a921562cd9143139d03a6074898a90730cec3a640e981d220e451383c50b9221e450f85f90bd6253c4f88a1b0ef6067c500846511d24a8c510889928c61fe4a33890690730f142e4841f084610943c185fd0bee17c42b0894f143e286c4f8814f045e067c7c88ea90f860f844bb41c9879a08b43de85c90b460e1450f88c90bd6216c42a89f114361fdc42888d7033e072c951849727dd03a64c3894f096617242108423107225dc0e48a270bee17c450f8a1b13e203a43e18a01119a241c0788009099d072618a83cd083e10942b08341029e0dcc0e493c7119120e643c92c9143d12ce41c84b312a6253c4d6c987131526ae34e86d49317284c32586390c8e19044b9c59b1261254e2598973135612cc4b989531316162c49784b312e6261c4a9498b942e261e0b692fe92a7254c2c5891092e725cc2b5497f8b022852475c4210846109447549738bf2163c48848eba3e215a48ed48cd8be2286c0cf85c9018613bc918814f25fd12ce41c84b313151dee92283110c9e26b44839303144112ce259856b8b02261a259c4b311d61dec2fb89b50b1e15aa259c77b096623344b9849112fd26ae2bf85851271266e8dc8569236125ce20f8421084a462c2b4918691d720e44758a1f128f163c49c48eb907221ea466c421084a3e6c2b48fa0912352dcab6487b8b0e21e632586390c8e19042d089308ad70f344a044b38842108c21291930ad2465a074c19f045e2334325802b004218e401386470c820064498892708ca1354074891904261f0c30e93cb114e1e5c43c888f096615a42d640e988ca0fc49c586c501d221ec3c588910ad616b2466c58b131520e63bd85c90842108c2128d6129da15dc8a187210f3e1e940b98215041a08742e384cf12e624741ab883d1072214c4a3893f1456283447589550452067c9dc89b30426232451f899b13f228dc23284d5119923ae8a18421084a15dc10e842329da1e942678a0d042a1e7c2e38a2b127e1c840b9891d06ae20f445789a9146e17e447549a98b2e08d46bc85fd13f228fc26a9452928f1dec61e94ed0e4210842128d61228615dc106897302e624741ab883d10a2087421187a5099e08543cf85c70b92266c4d48947135618142d2892f126a250449593830e2a11948b88920935717e42d28910928f26bc4d585f9128d26be0158021004e006449349ab8b3a27ba4d4d4ed084210942bb820d0e4235848a1897302e624741ab883910a620f410a84230f3e171c10e87a51356108421184cf005600840138019124e27cc4f68229033e269c9dc89a8933717dc4cd49aba9da10842128577041a1a9c26887211ac2450c4b98173123a0d5c41c8853107a21fc428821d0f4a08543cf85c90842108c26784250b8e269c4d589af119226d69648976935f28449c58a2e934f084c46489a6935726d44d589af138f) (q (ReplayFast.packedGroup 6 0xe84843400789c2256c17c80070e0a1934128863b0c92094c32189a512e216c43db90891ba6414414a840110b6214c2b582332c5d16fe4e289e3046a248a2d8c83d12e915ae27083f104ae094c12a9089215a432413782df05ba0e944b6946f04120cce3909386832f0e041ba891a800f1c14270825704aa15ac1de83bb104a1d3c0cb820b034e16fc4f58965139228b44ab82f906ea08b41378007066616c42ea89fa8667138444a8899104e2174989929d0666283c51c94711479001e2df8965104a27241cf84e104de1c144f582f904ae094412982552112410c840908725ae207c9248835100e001c84745bf84ae09541dd81a70b7e250a003c007114916fe38285bf079a25d22dfc4e110f616fc137895a90f720944b645bf84a60944822825704aa420c1dd81a7077a1d3c2b5839f0e0a1384ab3897512b626344a183750bae08b470885bf25a200ec32e92b91f79209612b825304aa0ef41dd879f24550e3e4cf89130b4626421b4c25704a60e3c1b4877b841a102a382d2c913221bd638286f50b46267a382c64d0c761924321962e811b007c1288253002e4144844808d052e3b72270c96904a60954ad784e08deb095c12883970681162632682570c761924129864322921ae41c685888d73095c12991490c9a18ec3248643131e16222e6c98f1279138e12882531785138627089690e0a1bd4466850889c325a447485cd10d213843bd84e3119a24322e6c9690b9a21a447d45cd90f6256c4b488e90b9a1ae494683992b9d1ae612a825305de083ca0b45cd91d218244b4870504a609542e688eb11fe2094a3582ef0f4a1ae406c8c7711ce26fa47fc9690b9a23ac18588f8869f095c1298173069e25b41c5836891f3095c12a90cd074242ba475c8cd132d17364b488e90b9a095c129825528d64a5417787a12aea27523bdc70504a6095494a8a088b9b1c1412b830b0ef64d4c41289cd0ad6280c2e785cd1292591c5074825861620923bdc3c50ef625c2474c6f512d21c14502887b12c6233451886bf0c1e095c129825510d251ac177890909c21e943d080d9042e083c63b83c313862744473941713c5239e1f7825704a6095418587c1046e4334857908b074a0d461d3834f06a24b52466c25304aa4a5243dc96904a6095494a887a90fb1c841b8487b92d21c14434887b10fa138448684e3141121f612982511a1121ee4b488690dea09441298a3109c23422272c9e31246162c4ef44e18dea25a438284e509c22422272c6f512d21c1427c84e5140921e647d84f913211386270890290ab17849a9483d879225c23d5c233070212ca212c2370f8210923c5c943078e25c23bdc25704aa0eec1de82170f4256e23a8d3f71d311c1607d86d72b711bd64b4886904a64f9412a929505de083ca2846d58eb61e22362c4ed0bbe4d4a2b5c1b30ad5044e3e1830502251ab612085f903e1193e3cf83d513ee0efa325d2232b5d191e1df83bb0d2a543a320c39525b518e6057937e8b833fec7fb4091809602422dfc7b727261002243c5bf090e43ec24290ee8b7f43e4881848d21d516b67538ef50e0a3cca2ccc5470a624712296c5430a8214b48e5459597be4c422b5c25704aa1d9c1e144d991ce294a25acf7721d212a487f44b38f824f22212d34f2cb5108e3d0878888431cc41b7441f893a14ec7e14415a2b23e4a1f5c79f0f110dfe8e68faf092a46f2010c60f00410de6818853b202d0c36004971a84275aa431141c98d961bca0bac0ef2e2504e6184817480570f649f1402787964c1a010c6c51bbd00662108425004200642bb820d0c46254a00cc02110f6009c50f933d0042107c212855d004e253c32386410c72192c49880210056107c00c8425142605c40aa80e9a436406c2969018804f008437a856a804304e40e48587004204e44a381c8804300840749463004e084c1864027804e00642fc80ce861b04e41f581c8842704e40e4858101d2518c3278021017a009c00c80cf036e07b40f285f90b824db42088213061a2414268897708ca038421c823706f212d422f933681d304e407481c8827304e40db890712a507264d68139a35600860108587004221e401085a12286008430c8c3d127d039e281850b01e2133a010c415130e12cc01085eb0bee17e4073864b0c72191c20f8641084610942b0833d081e25dc26c813922861d24498894f13e2286c3bd8731079a28044e0846506ee453a09cc5f70042039c212841f0ac20cf4259840f09b225dc2fc86390c8e108421181c91ac204e41bf86b508d9136651389412286169451f41c98c9618e432386411262253c0e48a248967039c20f8425067e158220ac4150042192c31c86470c8212cc8a18973142512ce3d5859910aa289220acd9f142d039e25980e7082a251a259c58701cd105601080e687d716044f74379883e1084211842513350c364ff85f91295084e4a885f912fd0086210842301d2193ca31856b0bf217ac010858f122224d449588f9087211940618fb481d315ac2fc85f70bd61ab4010858f127624444a089350d3a23ac232892b248a0c4448c930311f100860158021004e00642c7892681cf03a40738139805600840138019124e450c2d289f881cf108407494ed0f4a108c2128577043a133c10a879f0b8e24741f781732286358425985c9082a107c09c821313fa) (ReplayFast.packedGroup 6 0x643e4487d80325b7243dc019212905de00c817690f300649e1483d8032597a413c0192cc1209600c9678903300649c447bd803250b23ccc0192c21069600c81a4830700640c1471380321c4a3c5c01928b11c8600c929a8e0b00647e846f580324f4a35cc01926311ade00c8ac08ca3006493e464d803249c2314c019254d174600c91c28b9b006491a45bf80321ada2d8c019245d00b600c802c8b33006432845898d4644e45ad96808ad71c2c2da852889cb1dc431444d7807e1356381903a88ef095c129838d131d10968a4839c8437086410d441f86161092201c5430b3110062e989c687ff01144c143ef879a38421b4c75b237509ce021827286ab08dc52e41138e66044a1a8d18d2dfd0d3e32d952e8667197c993417f82fe5bc2170c7c319310b7e05693f485bb1b3c23b42bf857e377216dc2bf1cc50a5600c82d709c24c52149c3ef2bfd08ee1178ea880cb093c03241a18aae58a20cbc9bb2d9505ce1ec9596822718fcb1c408d8a965072012c3771c2d001e00c81730226023400384e10c9a18ec3248643004a58fc170899112f623ec277931f12ea0bfc9a985d90b9626144c6923310310096003808d0c92009423f888902261384129825512f626044c68465216e425c16c90dc82e7265c0d08113032e25d40b9899126ae216c457823b0c761924358897b2d4a172c149898c82e705cc046899703420a5408980070c760094324801726de13f4358897b08fe48ec69490e2852b001c04685fb0b92065c0898975132e25ec4c881a109da4d4a149c08d000e17d43c64197a58205ce046800707c6044c200872109c20fc412b825304aa23ec4cb897501be1b0418182370f824d7c85690891ba6214c1d283a70fa20d44401817310fa25b2089c97b011a001c0cb84d126de264408984ed09aa265cb1f89808343023400384e106020f8c4ba419784ae09540038b3112e213840cb8113011a094412981a105260e8416e811f07c625d418082951d92412c14b82da85bb006412b8255000e2cc44b88293074225ec324863b032e1b6c358808d0c9a190c00b878d0bfa17d421a89852c9e10a47b590bf092e42ea149c97b0c9218ec0cb86db0d62095c003808d002e0a4c3c685fd086a2614214912d1ade3e0a149c1a1032e095c12a8007166225c4089808d09c20944129811f07c625d4180904f052a0a4c16dc2b512b5068612b8255000e2cc44b88197011a13841f188f9060225d20cbc113011a095c12a800716621384012864912e2265ca9e963f1322260423f897b111223f44c6417b81e248fa089c72111f6044c0cb82db0c16068411b84e101be0fc412b825312b60b74489899f0f7a0e1416f885b041205e40bd896d2292262216dc007011a4c344c6419782261c1439082db12c2065c4f182dd2b9d065e003808d09c20094324936f09f62764268847f13b622244f093c10ba24cb44ee411391f61c1439084e105f6044c0cb834f13710b8627d936e832f095c129914902261c14046800726b21392089c25704a6044c1b98381070617340cb41138e4223ec27082fb01be09441298333253a215c429883b254a0b841aa811300f22f0a1aac61911f613bc2c489bc85c30bec06f826f05c223bc1d0879906a90d3e137829486670234003935913210b7e17f840685b7023400383e305b50b7612b825107320d0216dc00704ae095459884e105b627544f2890d05fe095c12a90cf074242c216dc08d000e4d6427082dd06020b6a16ec9e31246168c272935d13cd0b6e046800726b216fc12b82551662433c85883a10b12272c4db891f06ee13843608879096502364a182dd11f60b6c046825704aa001c59884e10c9a00a431d80250c92005c4fa897112ea25ec3c593a5130211fc16f953528ca261421a85c90bda263429384652782462420f919685bf25ec12b8255000e2cc44b884e10c76192435889972756135c4c685d527810b7604692c905be1c8416e896d02f2244a16ec975033a0b7c27082ff05ba08ac06f80ff07e2095c0128253002e03344b6897b01863e047b18d5f069a15aa16fc97505ba08ac12b825322920ccc1a782df0c1a26221a7c98902f6244a199c00704ae0954598819d12e10b7e27082ff01be0fc412b82530fa2214cab683ff0f7a0dcc4c7899e85bb0b6c16e83c712e90b7612b8255000e2cc416d878b13950b6e964808d85b6095c12a800716621384129840312e2250c4c8819d045e16c42009089074e0b7c16e834f12da0ccc4ba92c106d202344ad434f89c20b7416f860907e209bc1a8895b0f860d3a2d8c25704aa001c598878b0dea25d2199c60909c20fc412b82530f864d5c42d885304120ccc401440389c2264420188fb2582559c326863b0c92190c48985a32c5a0e649464403800e138407f82ff2a8e0d3eb1a897485b7001c2708025002e0b6c96088fb019a0d3cb1a9546869f250c12a8f69018625ea16dc2db04ae09540038b3109c225d4ab385b085b72644390860904ae09540038b3109c20fc4129897512861e2c11d87c3033a420c85990ad05b60d3c104885b08060dcc1a686b912d91c8612b8255000e2cc44b845b18f1642b22b5ce1d07fd001e2b580070c9a18ec32486432c5e0e642d2899e8ad74a34003440189c2095c12982552166432416c9090800f1c140038974852b095c12982552102))) (q (ReplayFast.packedGroup 6 0x3b4e94193409d93163c6934177819205da756c7672bf53aa61ca8c109d4f269c3b44ea3930e035251fc01b147d1cce337844b0e661ae2731cac12ea6112270ec2110442049270bcbc32c393846308844a959b577c5664df193660a1a6efc7810f5d374ea61820f1ba5377609081190449374eacc863d12fd367e35486ab0efe35ee39a87ae9af30fe4178924b00de346a6b6c06f051927fe00d89fe933f004456044098812267a500c0cb1401357e398838d0e9534a616b84e107f21ebc17a87350cea0a32600c3730e992b4656885a118013496b8187e49a3725841464d0986c61eba683c54f01d133560748553260132fe19683c293ff00444ff4c99a7761cdc2cc491192223eba63bc5a515bd158e4c28562987b15942b086030a2e509a5fcc04f03752fb60ca81931d592f7e02795a08a7b14f42a98fcc979b26140a288c6976b3d2c7ab853b1e9d2d6e19f8564967f1d343f24b01ace640a257dcf4b1eaa123c7a64acb828a07b42af45458a92152c2a291d0958319bc2244abfa03a3aac22990228e73198c71347358e721cd42cc4aab85a6191419546938d261eba54fc3e705921662540c6352a6d2976b8e82f094a71a342cc4a3f80460622492c2c7124928f63d783c312da1cf2492c2d709c20fe416985bf124928ee1d880b52a0d24961d8822491bf1dfc3d742278c6a4ab206bc04901ae089c45782f5003a237a368c6d10e0a24941694a39801259324e2c075138928de1088221025528ce2d8878b017528c68a98743235d28beabe80d0945b463c515c451232928a698e815e944f16fcaa84a258bfa1f92510d0bd2182114c7694a1f8d6a1d5c2cc4747904e1d1a50dd23f14335a5caa24a1782c61e2a50ac9a7134a1ad2509c73d13492846acf959a941f1a8c7d44a0d815a191c1664a0b966249544df4a09800e085c107882503dd0bb633a82ec940f09b46da896d06ca269c2cc49f58cc627d2502c00704ce252a501cb270b464be2500c28d10f2173411249ff803a21ea4fec1e503b208924fdc9f32e6224da473c12111cd27e64b683469357011c1a4412f825e497a473c04d1356239c4d949f78cc21ad24fad7310d6127ce02880d093e3258c04749ef851e25fc0d3941293db0ad44f5d4a9051d279e121812893cb0e2ca6449e392c20a3a4f0c98701a1277e3b8877721c927762e8878484b7548c12d49db8422088409449d9828606224ebd499068927563bb8775240d274645088c08b7b16fc2bb44838b7a120a4e7c58f1a55120e349848287730ee4169481b8d06206a4e6c3fd197d1d7e3af85c4939319544e449cb8f2214a24e4c77109ca35b438f47a781421e9a4e3c1ab005927162b993cc938725cca0949c19eea43ac24590e8889f113c92c8cec937f099c35a49bda94e1984b6948d19f72234487f848521e526ee9b3867e8ec75b2c9d3447388e61d8cb6884ce8c9f0c7c1ea864e93730b1c0d7939d249526de3308018936b44641508f3c8b6b15b42da85b70f5e184493a49b380e601bc11249b1876a08924cfc3f306c60d844cf89af816a08921c8c731072126b61cc874c83070e2c0c149ab82421c824d4c7a50ce605ec224490b8cb20972308c6111215248e30889228cdf184433749a78c225cea27fc61109fd26963088a80933f184484c443b8c2210ea4cdc61119a9263e30896f893171844b8449898c225a324c3c6112c892616308968e93071844af3497f8c2248724bbc6112d4125ce308954a92e31844945496d8c224eca4b4c61128191c863088720828b18440a246f58c221bd24b2c6112769258e30892d892c3184497749578c22498a4aac61124a51ebe30887ae844b1844112495386e6512cab18ee492a308b41e396d5261120f6308968f2ae5162e3a5879f0e5a20f43c3457f8afe25445f9858b17e125462cb8bf88aff2b1c564857f1595253e308890b08911f5e1e685128f4f49ec01d87d68c2b19b440046118c2218543d39642929b1d24a13494bab8616624a4c02305a50a8e01a82a32a31251e01d903a9287197468d4941a4d20104692493f8602528249ec58f19f524ee2e785e11a0d24e632286370d6124de33086b0926b0044a7f493187ea18443ae866e8c2f10c42178011250111be36b861707f211ba497c5cb2d4924ae55f8dac8ef72c0455583c9155905fe95d82791f820994133817f0e0a22ba327c3890c9e1dec1b645938b26166c58c492780264ad2491c0452675248644093ea91c35c6404a42c58e0619543b986830e3a234c924883105891f3632d854d094a1dc43e688e0923f0cac1969366923b1b04338491b895643ca47cc4ef0bba4d4a2f2c5d711f1138e11585e529c5007e28b8576802f138c00f825104a6005c04782b489c755c4271895a9233356c37b491188a23eda200cbed0801243e10c82112c75243657d8b3f126d242e03a8a9e9213466c24991a8920f02e434b82d0920b069c1ee81fc920703e401649018196566a47fd413024923f628b93fb0be2412247dc19f079a4bcc47c889903263a8a47cc19f25e61b8446448eb833e08bc9e5415da8fa0972000c00100160572474c04d11cf02acaeb48cd8bd6188c10693fa8ce3177433846ed8462020496286ec8cdf19bc5da401980325cd2457c01927cd045600c8114914b0064b5b475f80321d7a23cc01908f106b600c81ac8f93) (q (ReplayFast.packedGroup 6 0x506c14f89c122ae3834ab5893304860e747bb806d1f62131404985e7008e1acc46f8b189af70fdc6bd4a0f833607ec507935a902f066c0fd8383102e492a507d409141d2d365a683831abe0dd2425c31f1095424e84990daa0fb12447e34a8da0fa2a34254974697d33d846fd4b6b96d64ef47bf4b6b891e2fa2280c50128112d260cd935a85f30be45b5830716913dc600489a496331acc00486b307ee2c641a3835f13492fa624b8f749633338c2b2859503ee2d7258acadb2bb22e821bdd333197a2dda1bac375213d0a7e5f4874d053e490c1bd429f86f6012c5f49503053d0dee5f4837b289a02524fad29710110dee7bb89f506f524f658a893d16310dee5f48cb506f65c8c3a545938b263dc42d08cf286f72c7486b437586ea30641bd8ad89eaf0d247ab8344a15f1a549fa917305a52fa68578bd3072e2fa206bc0d703f542be857804b210e44745e951b18f42002465f511d812601a4a058adb1897163c62550afa15e44742f350afa316011c85751ab95b6166c624518b812644760368cb4a15f338c857477798aa1ddc47b50db9bf63d84a684b79a592202217cc2f916f1279e3c589e69fdf43947f7855321b52f4e62985a515b52f06629858d18952ece5348ba10612314255ec30117660ddc55e4ac5958a2f041bb8bd297972f2c5ea83c917ed3feeaf885470a8643ba2e0cffb0b82152c88a4cc1a5e244747274c9d993a33d46678cc117b62c4a86ec72d0e9542e669090d696db18fc29442f996920be45b64b6b96920bf45b54be99eee27d2561cf770d650a7e14f8be90b4a2b0a857d0f12972415a6e9c5650ac217ac2944d398012237a4fad0b918a126de43489b691d70e1c4fa458b8732162a2e7c5cf11d505fe1c5817e803321a400c4bdb846643723e4c0070f912d4634590ae94730b9c6e94a27870e28e24c9c993144d24ee2ef893a915f51ac45749b98f822d423b0c55317b51936434864c853734e414d46cf8ec2462a239c6cf08e503ce07989b890d321a400b51998b66155431a8481004618dc29349618d561aa41c380170b312246136896084ef08ac448424b849609da010c3f10041465e29f9488a1bb1b04b874061870e01827bbc387012927067bb89c121f212447bc5021a1ba310a67fcfa919fd03f607e822487070e0caee4f638a823d8a2a2c54520413d8e2a38f62a32715842b285f30a512dd666c85e116e946362e385c50aaa181a683c5391a0e472a8abd1571efe4d247bc5157a2ae43ac2549106a2af128c24e90f29033592440c50d5a4860aea69fc45922ad2d4e6828b5309423e2a0d6c1ad0449051e0a382249a7336d414e82991a710a6e6da8dcf053634fa7b8c59316252f3e003878a9793582c86b4b4da1aa434c24e8f7096972d345a54b539a0a457a5a6cbc9079a0f1c5e74b4b96a62d2c5a6518b864e0ef266fcb090b1e337a8c4cab50b1e2e128c3cbc30afd45ce1db8346a2e316fc2bc47a7892e1e9a8a7c1db250a15928a2d1451d22123c74d5145895212447914cd5a602335498280e8a287051427f5139854241ea89bc5dd0bbe2df289acd5b0de52c562c385a116291ae635586b90ba24eea899d13315c940c68188804a267320c1c28c3ea263048c08d82249f7b09b46da82531f79326664c87aea25f222463c512d99160f2461850bfa17e2b6285dd0bb187d410e1449043050d44a61a283db0655449e05b847ca24b26cc145511f8192032c01650b3a1662b62753c1a91d4d244e4c885a1122506160c28176a23b506c4ab875d2a0d0e1e1c3946321934d74856d0ad21922b921bac38106ea2b5287fd2b10b3656fa874c31f097143765b383cd191543363ad87aea19342b49ee50c195d6177456d50bf95d60f2456b50bbab4e3212616c3c9185942de0b18169005942ce57583cd15513a9e10c821b034e3a9a857c6610d6a48ec3ad8013192d42b62c385a115c10e1ea31880887070e0c621838115d10e0e1c1838715b1427e5cf8abb06ee2e6a84cc26d051225866da89609c03554484c43c386b638041e150999102515422249219242452284bc297213d42567da8288a123258c049508f800e07d40fb804710f1422e43c843aa1130d1c2929036835b06b4b624485890a3efa68cc34728220caa2dbc95502e1076e2b2856103b616dc301495392a6510a22acd19261e11548d94989931251fc2cc508780965b02841c7370cf142061fa832a9a0b34148b9849d1f252f8e5f48ac30b222f8a82ec6f720b71b2c2275059873a0a7a043c035010d11768ba8ef908ba4582828c955028a1582827c3bd0369412e2448fbea08b17341ce4457a406479422b8f3a9d5b0f9c1968eac9ca706447294f99a08a3e62824c01b050d411624b9226a08718cca74503da29240c6b4b93eaa053509cb32969722913ffe14493bf050d3f46167926b05993f3696689d29f8715c42b04fc18ef62ae27dec2811f693ee6332925a8e1b1c341a04fb58d521aac2e88d7a9f4f1dfc34486b49f431cbc0c44f9b8c663e4692d89d29eef270424e84851eed3e163c595869f0305b43f24f6b8cb246627b4c11d1ed1390e1ed8e428d4302d435049418aa6250265fccbf07cd147628e86029ed3045c4aa85b09ec7151481e4f5b815e133a7abc31f07cd3d560569609290d3cce0b3802c9deb209c3a24eeb8d16133a583c587160d) (ReplayFast.packedGroup 6 0x334e5ac80c314cd2d0e6698b431a1526c64ec89b097eb1e0c2b24b0799be16845834bf1a2520d225bdcb7b22c12f768b1915f09563e2a563cbf1158e16445fa4bbd868253841a44b7396f634fc77b4b0f97ba0bfc5de4b038d9a22ba3bdc77b1f822c3c1e38b0286472dcc191471f8e9a1c7a7bad4bf13a53d8e47a93789e6752c4311471f8e3e3bb65078aba8e3f325c94b83830e3d39267178cec84e309c45d64e0fa5f6259465e4df9870e56ea683c1e901a530b6b4b8c2c9a0b27142674ce98bbe2e8266ac3870a09331671789d2998309344034c978e9a2022642d35318690dbe39a836e985b201422295510ce60dba5fbc72f08952fce3b2859897df0f5417994868e3f1c7c4a94be78a8e152480742f7842e0bda5ddc14306552d769b38bbb0bfd1c7e12c8b5c8e331c7c315871897af05bc7994bd58ce22e825e2cfc92c1a502a5dfd24124c23f242ba85770cea58325bdc45f1df12d7677c845f20be4b348b04b53802a14a2564cb531a0a456a4e3c3bd077e0b1c4e3402184520082191c323198a0f2c67445459ec61512562c45b231d2af698b878894b314c42a58fd889af154426b47978f2e33424f3c59d15911e5e582859119ad1d8e61c88f718d1165e85f8597190a30b461f4485893a12122becc6f18720f345ae443994b22fdc5ea88f917e50c8e5b98b7a81af0c8c1a340938126011404a95332a060e1c4f383f30872035c5f34439812645bc0368095023e01144f387ad0ec636d41fb87a907f20fcc034838717ce2ccc5f7892b0f2e39247078bc5158a2af421c8bbf17ae0d342be949b1bf12fbea6989e697cf37944f3cbef0126025408e8be7288e279a5fec4e717f92fbe0498095023e4cfc5f3809322de01b404a811f070e01146ad876309b644124f3c09501260e1c4f3916e97cf0254049916f023a258c08f80452c3624763128808846b08d448e4b93870e5cdc0fd4b7983c6075c1124b6b87b20d1a0a3d5df15cd050e0a1814696030e1c35949339c5e495ca1440e999aa03a42a88d068b03166c2c08ac8882b456420a8933091a3e3a416cb01105a2ba2580c58d0b4a2b8257dcafb1602125c2549014969b1a3c23d4b1baabe19147764b198d1e1202566cb1b19fa1644687491b959a3dd448d90ee959b2b3425284a71efd2b3688984a91ef512d65b584b48d275ca42b2414b87e6066c0a5468f8d1e1a4a561cbe709e62f92546c19b26b607ea291c5b30a4527d60cd89a49313470483e91ea8e534deca5586d302f5192e878845b2209052e46f92c0827f04fc0a5451d8a3a158214fc3f70e62269a049c29f012a024c02590871eee26243949421024651ec9e7941b2a0601a431a864b090211fc0fd801f274a511ca134989853e025404990871eee1ca4a10811b279e506c5c9806912ae140c4c489e783f6066c4ff498987e654ec96483d52c3244c42f581b492af066c2674729812a024c84389a112ae4cfc28046ef8dde262214fc9f5012a024c843829f284251eca0d80690c6a502c23f93a521590a7e39489e7053d27d604a87290126421c14f9421283651ec31a8069279e279c240847f003e5d324f3cf7d222e125c87e49db8aee15549a0495793ce276c4ab49e7a486024a4edc0952ad6276c049804b048a42424abc0950126012c84395331726540cb32961d13ce4162394d5fd01250ee67bc90f9092a440a049cf77012a54cc04983b90e520124a81944d01ad24ce8ac8f8a902f45842289166902b17e4b4347298772024c04a8f77289a07ec39483b9012a205c40a971a902f540c02383b9012a1ca4049941b102e4374978481783364d6c1a493f512ed1ca67bb829f012a024c1dc8729102e27d40fd481785e603bc40b93a510111ca60cd941b012a1accb19973903f6540cb98935b008e0eb416943b9812654cc7bb83b90092540c394839701ad1ca61dc80492a060ce404995331eee2de406b43b981263ddc1dc839703f602541dc838d01262e4ca0d819b10f65c6c9ad8047215e255a1dccf770e52024ca0d8095053e0ee4499838928e620249d28ac308fa581c546962515992b0eba48acd141f16945d7493387723ddc0fd809287731ca404981992836025414f8f7707f20bcc1ce819b141e5ce49ad836306c244c43d7869507711ca63948397071a024c04a8f77158600240fd80952e3633049ad479789d2134c5f74729944602547bb948b01260e747bb80952836066c0fd97390e524d6cb9895050d42475a394c19b03f61acc9ad973124de0b4a262c797272d024e04980492315024e262941b053e024c5b584b504370d7465a40939eee1acc65a821b098a506c14f806d0e52024c95b804724411406a0590ac843732d4262941b053e086c5b584b506bb12eca6d9592843701b404980470bce131493a8b9328360a7c7bb8729256e086c1c6972312721acc94189a521020d1a10dc06d0126011c2f384c524ea025414f8f77256e1acc94194150efa0d1c1ce835d06be0fdc10d9130898b0a7c26280951342276ca0d89c122ae3834ab5893304862d32262c09528360a7c4e091571c1a2c642628d5b2d951316a0d829f1382455c7068b19071a140404a89db192e2e4c7bb806d2e46131404985e7008e24e43599405123e237c1a34b19812a26844ed941b053e27048ab8e0d2ad624cc12193a5073a599404a89a113b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x129c7d78fd3094a3f3a253d0e923a6129c90950e9895612a48e64ce5a1023f4a5dcc38719ca049a599c66528f50be617c8b330bbe2ee27b5cf6b20ad2d8e63c8b63189d37c61f9959f03f237c2866c6610d6256cca72924f0d1600449ff50c18d66539486f4ce599ca0492367c6cf0b3140961c395f29f6b3b9422c90f69907310c5b38c8718a61b146414ce7997e3ab46734a87a65651ea541cf070b9711648ca43718c32172c5c041098212166207ec0170b9a03f41b8426f950e09bc5414a5f89363a6a137c26f14bd120e84c84831be135b66b6918e9e4f3cfc2528f389adb475489590bd058a474a64ec4a5091e40925e5cf171e1a125c7474b918046146c8b849e181a607944f04b8b83365c4c6084403aa622dfc2b6840296ff066c60883f90f5d2d8695b8c9c938f430457240f785ea03dc4e345358a9a14d48874ac7a66a35b417849c7938e297255acead0c051ff63fe8ba0955b2e845cc8b9d17464f045d44a41a2c6133a4c4ca411559121624289888b07160c563493ba2723cd2303c891051d174e0c88edc8a3b24ec5b08b7f1722174c5c541098a3a181a083cf270212041a245d10b0a764452242c485091510e65f08bcb087102ee05d8576955f2abc55a4d3187ee3ed2368c2550da1270e4e1893491f7175c47d493b927634c22c5c0070b1505fe434817ea13b1a2484e4a3987e64332348c21714710bae34882eaa12b0e2c0494483816e120a529c25514a5265e00b8387132d280611e8a0087870f0c1434a3d87ea28f2844c253212928ce295908891cf530c47349ef87ea27ba503c08b14651b46368963084af095c50346ed89ee1bb247dc23311f5401e1ed90e88d7b0e1ca904327864e271a35dc6bb0d7a20027c4c57912193d262d18aa899533114aca8c888d7f1afc65440bb842a087405d41c5821607140e18f488217401c8a881c11f11042608581091d2d45968bd9164a3db30d48f68c5096c717545b1521d818629b290dc19b14ba3042905c68d09724e6284bd16f1ec20dea68cd42b1a313c7ea8080d311860caa34ac6950f5d35960cd82f118211b565398c81061630fa2f6c5ed0da934be41e856097f726942b24b8fa446241a175c2eb2b312e365c785d51a5d2b3e8ba87432409172e2ef85cb17191ef639a87bc93cf0cac079828e8b0b012c8398f1f212e35922c1c58317f6161456745838b06279a698d6591a6141e6219842f0bf207da5cbc01500aa2e5a7eed1bb134d296652c90790a663f728fbc4611e0d25460aa8950899348fc26486d3089544069a89100812301ac0484cb39f922ddc6594eafa49a220475751f1984215543104c21984215da7fbc5d12cfd041e77181071ef525268858ff70a7e44520efd697249a44da0e9c1df03a6258a21ec01508790cce4a4833320d547961cc8092a3b7240c26644bf8a5612fa8e8c06d24e91c263398708a39703bc9998060a38b452ca6451c39e42439e22f91bc949716845254ee1a1ce117c77050e79dbe11648734e01a29238028dcc55d237214a28a5d33322951936af080f701f6111a194c64d065246228a5d14b2d2e18ccb0a51bb8422188a698cd0d0baa34c28dcd67b0ac9464e4da907ea31725fc15a5189852a0bba8bfd59f12fd43d6a3f9426a11705a48454fc5a0a2464a793d1031f8a041479350ef86623d82876d0ed21ea14dc877425daa4a09728b9d3e52e36141a8b7d3331bf62dda74fc03700823a7a8b3c38d1f910596acf81652b35458e07c828e897f0d1c25f92fc93cb27944405137a4824984a644b75a26e2dd2757c4c9098e03e475740fd93660d8407e514ba6665a5c326941905dd3e1613c82b482d709b46da416582ca05ac7c2511d852a492a3bdd11d2382117c79443238ef616941914ab1a31216842c38ab0996722041438cb300de133a481c0f512051b664d386d90f5d1c4e389914aa2b7050c4c55159acc6141a8a5c443210544a671f845f1a993e5ea9c8f96a23b118422d8f1483c307840ea8224a13b1df4385974a817702ec2df4f1f9e3e0a5c84e47178cba1c5c93c442586621092245d1bd09163eba872d3590a15437e2e887888a431d6c29050bf837e3f3a4a4c3330cba4752296d14b1d6a251c4a444038a5a100a6c2c39d24c22432297d3670cfe3612201c40323a214bc9054d85877a0eec3858d848dcf08cc36086e68e0b47347e7849123e50bde00386cf07761c1417b509f80225afa849c79f0f4a3262848c0c3021d421e9a186e8a09f15ec00f879f209d26ee3cf87a50f52326225fc9bb293106b634584bf0359420624884a923ed41f6069816903ba27827d5d2cb1e2e12ac74749499e7a50f48ea46958d2a0edc4a4898a97cb0adc38f4bb585724b9229ecbb50a7a3eac7d94a5781863f0227aca5714b613d45f2505994e6030c5b1494f8c2208944a780f500592fce00e844a935f02c44d7496592ca2fca807c68126c53f6656d8c490b3a314a6aac445088e18f46aa4fc19d32117c7d7444d889a1d2a5fbc72d17ed3e5e25f8224984b2bac6128c449f173e2c5214f8f986a0ddc60d4c1f95ca30fc1bb8c1e9f1753cc5334f7f8ee631527bbd0e521c61dc486f470d8e1a2ef27adc4a91e253bde0548f5a9a7f02e48494d0b85721c7a52dc4eb09ce296a66fca6714ee0e145214bdd97ba337c25384a922fd337e7cb84a51f25) (ReplayFast.packedGroup 6 0x9ac3f2437184d61c6cb4b83708e375694093819b037601443bd42c98fca3384164837199c2049c1c39105284e136c00f819685930e1c0cd96cb09b62bc400f860305910ba61b882e889cf139c7e34571a49a4ccc36b95650cce383a2b1c54b1659139e83a915124050dc627384e919010ba662784f318a1042608480ab022633849e881271386049c15a838b051e2794319871a859314748fe410985d202ac15a827b04fa044cad2812710d203bc1a38395062e289c0288563070e09ac09382df2b4a4f4443486b307ce32fc33382c902110ba605583470226049c1c3837101560ad413d827d02265694093886901de0d1c1ca8399062e289c028866705d2158e1ed800927c24d6c3518a1a85d3049c16f826b2b4a4f4443483e7197e0b2417485991932158c48645298aaa10d223cc19106250ed601183252a0d044e089881286e30dc43594113870e044c27e80ab08f20ed4a2094e5048a0e2c1a3852922fe0ad2294c119056a27bc8ad43b581560ad413d8113070e11e449c80ef29ca26dc12293391f0a1acc1cc83470012456c9ad83b513621a546ee85710f4111e608983871da50dc61ed80092e2a4d6a0c4d0210b4a42ca0c0cc131886314c6438b672dea4df2089c39501560ad41cc811300ee19dc6d888088227044c4e98371024204640558181068e050c1c582b500a2496c1298637141a0cac13d80f300590606055811307320e2c1b882b513b206044e983c5024204641298051293e25cc6ee89b312fe10d433a8a03223e062423c85750aaa0e1c5928c8322222d8c2948f4883032764055811307320dc415a825304f6274c090811900a2527c6ee8a270302280c4864a27a93e447c01681bb015a46c24ecc11307160dc409080ab056a27644b98f9093b3044c1c5837101560ad413d82df13a6048408c825300a24e3ca4f8ddd11ea27640c48a0395960c5a4ecc1770b7e02b465f411387320e2c1b880ab022620240908119068e050c0cd82b5070e27648aa8e1b14062836319863713de0caa4ecc12102320d1c0a182b504a609ecaab935b005a0ed40288ddd13b24de47e1869482270e64404839907160dc409080ab056a0e1c08991551c3625cc501d25b01820e1c2d2937927ae5bd24b9c6330cce57dc4bf4113856a066c129827b04fa555c9ad84fd024204644b98145223e00b40288667105a4de408993d7153d25ce3d0938f00a24a242af47a18ac24de2368c45920e10b7e3d082df26b50dc605582b52b3e57041c583991026091427e933912fe5a5c1b84647982a31141808c888c03568c62045fb93ce00b228dc24510110dc6a3f882c82cb377c9a0414d86e22e32055c2510552059402780ab0cc60e2c1cc839506720cbc513814d27a2146c30094a70bf518061c381fd0bfa1aca2fdd71b27a2191c9a5817b070e1acca728ff719da0e1c8aa84db1406468a28dc16501560ce419782a90cc6289c1c58399072a05349e8804f070e146c0fe86b30bf61f9228dd3d52e363384751824519da0e1cb33414d8cc6289cb8d9407009e0944505814d249e146a294c5df16c5146e1c389390d66048408c8bf31d46035451f8fc317f5053633183870d621a243598a272e36013c1289491029a146c0ec87888a3703241c386b31bba07f42df8a12829b05343688ce3185505361c3852922aa2d6491581550c0102ae0b2804f04a20ce41cc839504ce0cbc05593d1164e488c91d93d119c20e1c6768a0d03fa25cc2fc911f029a146c5784a0d8a564f44506819b19c20e1c75180d5048a5acc26d8d3c964f0aa4077971b288a1e84ac548eb870e136a368cfef11d502ae1978267072a0e6419c8165009e0aa412892232476046436880ab22824382055c0ab0aca03240cd8121023217cc4fe85bf1a5d02aead79155070e2d6406a80ab077659a497c8a6f16aa309c1e58c450f1a17dc2d18b268da302b4aae80d5034e1b44b8d864697e703245b2c56513fa16fc7e24b5996ca2d62475d0e10a530e1c91041658a52059436cc057249d14a60b283870d66488c2b2838702ca198c911877d0bee17c447586b12b661a2c1c394e51272049c5dc8503041e133c2b086d917e614a24efc77513be446a88ad1130ee644520b2d243244605942b2522b870e066cb8d8e1a82cb274c1ca82a903365c6c911825106720594ae0959f024e0e1c70d8399065e45549158693120e02cc1dd82250c3e280c8c790111f4606442548f08a2ab0e1c8aa4e1b986a386c628522f8d2637ea5aac30116aa0f1c602522b9796064457d52278caa4462911c39926f148860cd8c3918d65c6c1808c0c8d1f1a3cb93519d8ada19cc383873ca3170e1c1be502d8a9a40b28b8d3d123152f3e0f58bcf03c1284e49c94e51425458e32c9287143945163ae87868cdf19bc2254bfda04a274a5e5d14517952b0e91e90f08e0b2ff4561437f8e0a59dc1bf51518f4e47aa8a0d0b12232433c87891171ff2154c1624a8d870e2a325b2d5f916c944e6adb8c6aa24f094c03b802c95575bdc32a91d4816f02dc23f43b5816a050c1da8aaa9d6b19348b74a21adee475432a91d28d9f495436744d59c7e53c422f84d484bb3ad4510825d2385442e5c989d2a1d3482ca304d3da40a43149019141058a468a2ddc5bb224d34de840849723791b662b686d889ab34f46a984d51a6d3e667cc919c894f)) (q (ReplayFast.packedGroup 6 0x2c0a07bc0f30732270c1cc838b08061bc427d80f3002e187c09f8663065e0aa41328a150f3e03dc4e986c32cd23f0428d942b265a5b8427f82e5a06e0b9228dc51b0f3e467433989830ac240dc35c857c827f1bc427d801700b20d1c4fc82b51a325a5c4e9813f0d8659a47e0851b957e16940df8aa8827f09f413d9379027e17ea212c3630511100e28580f30d66141c2128e2b0805109635991dd126e4dc434589a70bee23d42af820f219a15b426744038d6603cc9eb84252506188c1078cc50d660f6c941850701e6134434c838b0732146c201819b0dae4eb45b044038d661dfca72893911be100c39e451b997a146a201c4cf0806274a212c507084a198c713851a884b1acc2f680f327ae0d1c33f90372a62274a079c0f3009a568483e8d0701a6581410e851d0de2586499a816d043a0cf499e8505099e27944e282b517861d1421285828a3b034c1d8d29f0a1503ce079852d0a3a1bc4198833b10124d741cb838d02c23dd4a148d790c9a1a341d8452d81e6204a28ec50b01e70cec964851d297e13ec07986f1067a0cc419d955b02ca1cfc9ae838d02c21d147ba89830e5a1caca148ac712c25a4ca838f61077e082c10b81a70c4620f430285ad0a5614b20b2c165073914760798e2f1ee90756aad8ee481e70cf4198833b07160e641ca80f3297e0754283851ba66630444e941d587320cec198833d07160e5407986b30bda37eca5f82d126b21e243ae851b2cd103ce27d82b52d2e52fc07981d505a317dc9bc41d58bda188c1f58789041a15ec3ab91b9224103cea5f82d109f60ad4b4b94a90a3a187c079897f051e08540ea813d0036427c827882c85a30ad400b82d10d56482c13e8ff726f10b4627d82b52d2e52a428e861f035e03ce13d801701e605b49bc40f3a6f22f5c0798a1a835f1a349cc82d1035e25fa28ed33d0c46082c1068a1b077e1e7c2bd882c87671c0c38b43b18a0a0ec484b959887631414267909721b5071e11580c3038d0a0e4d982ec82271b4475e40218042044c5088113000e008411e81670196046406483b10b9a37744b4887905060ecc24192cd070e0e240b3946c8907475c70b43b3870e0e240fd81a909a213f49548fcd23ae2f0c5d089e715590a0e1419444876300840b396190739044e010816707be0ce41ce8113065a561c0788165a07a20b2089c0cb023203245bc83610b9a2f0c4ad402190120084964802102ce0e74089816523ae442a0b2c24513a60e1c0cd81fb17f24092089d2cd068e475c18f8bc31726044c4ec85ed1c8e19fc886411396964382010c80900420f8400483b302ce442c0b3839d06c60592010c0210766044a010c3390766059c12284fd07620e2417983d50042274a1e1c0ed11fd00861c39373028e00845e18ac3010a513c241848f1e410ec61228167073a0f9c1e183b10a3a37745fe451d86c2442a1e1ca8d13a50ece0b383b310120f6c004824507863f440778a8302490f0e27e83e1073a0024196833926b62a3450183c31e823b947be90571ff2433c88b90b121ee49ec09a841900be33021e1c245073a0144ab28ea3271e061c1b085f717862f8c4f391108767059c1e18a170766090c1798bef07aa57044cd43b3870e0ce407f839d07ce0ec41d98a27147e241c565918d0a3a180c55ad055222643ec3d38f7a947f0e1c28193e50dae3422513c19b1a125ce250bc16707860ce450b838905e63ffc70b4a17951a3ab455a851d22210f0e1968245142e28fc1ce83e707620ecc5138acb024a03ac07683c3229220b2565c0511ea9289e07782c72b8e049250bc24509fa289c19c8387142e0e241798fff17862e845d88bad153f1a7488b4a17848a13f4513833901fe0e7454f959f19ce285a54fc24500a23a8c0c3882c944f0e1c0cd8a27147e40940fd8a8380a206ea51fc2f307aa3f42513c19b06720e1c9ad8a8d028e0e241ea8fff178600865d78b9d17362ec45a38b99175a2e8c3dc87250ea606740bc802094370c8cb344a179efa415c87e87a7222d28368f384591e79280e4408e0093f706447fc49ef8592509a4f3d117092643f20b3c39902cd27662fb878c8a370dfc579416f847a07d40b18169179d059e01589d906764de4003816702de1e2c28d812493b3202401589e713b2001c122804d19c204ac50b8ea293cf279c01581190242255419e838b13b2001c0268387056a23a44738ddd136600b40578503238a4cccb3684ce93cf00ac1ca833d0662276447482c9023204844aa8007009a0ad44d9969711ce00b488f83bb2af623d41918a8293b30cec01547979d922cf22c8c79713b232942c88aee93b31e5c64f49c38aca4de24bacc3f214a32024b9c9750602265a47dcc7d11f6322a3cbc387159a0c043cb471b8b4a0602269ccf70b4a2c4a164c24501e213f40954113987a1f92084d39b09a6317a055d6f3247500ae089838b0732042419682c901560e1c11e802b0bfa4dbc3f2402b966a00ac3c6857192720caa055c113024e042408980ab0ae2504c18b838729ca24e4196838b056a279c14789fb0ef515c61648109065a0e2c18b8371a62e1e1a164c109065a0e6408980ab06e215c4164823d056a0e641c589e519c243d48b842c98ae202ac089839902120cb41b882b5072a0e644f282c88ae3044c99f4371870e1acc15a812727a2569413e857106e2) (q (ReplayFast.packedGroup 6 0x20fe07b883e90f3567c36bc1a501250ebe3d28fb1099d0d9618f80f721c90c7e35980f7870e198c36b859901ee011c0edc0932a520aca07bc66110f2158433186d70b321d3435586f10c660d14a4d887b03b60c7c07b87af06ca0eb6159809283b70d240ed83450aca1584a4c83ad07b20ebcb95914f147921ee2cc874d0c6613ec94b932d2b263d5c48a881690f31b5c3a693788daf0e1c1f346cd8c3e15922ccc2bb0e3d0ca636b924d1bf6492a193c19b0de6304217bc2f714461c7a17bc1ab07ce0aa41208a23259a4ccc50c41ab8cc606ac7878a5c835706ac02482f70672342a17bc1ab0092342c331832f04820bda0d5c66306521a340d586cd0d6106ae33183290d1a56f445781ab076a39bc4df430d8cc621a4972804f10f621e4b8a868d015a1d741ed8327061a0342193c27b04fa0c9c2cc487b809e198c43d95570d660e1c068487b8d9a593243cc04f0cc6257ca808f0f223920f64bb8fa09027564c3bd47e998ca4d749bc47bda65a140e66a85028e0f1c1c55447a18d521aac3de479187f21ebc4b885d104fa1fa23b4c26d2e351d961f386f28e731c0c09a8a28880f0c1c1c084068ddb037c36083030dd91c1e383858f16bd1cae16f8df08e0f16949ae8b668da3024c38f46bd8126049a34ac09302551a4619d92c08bf7323c1bb8aee8bcb1cbc85645c3a27245540aa8b588b5b38fc4b78dac870b0e1462245838b1e33c22bec58f187514b6582858f19a1146e04a871e8a1b066c88e942889ff17ac28b88cd0c461e7c2e144838c9a2dda120c73907f20e1c120932888730cec877418d831a0f9c3bd440388061bda0c6c813072a0e641c583e7031a0ab435984390c4227d432544399272539439e843927ca304432544398f4a1acca72957d087a3834ac98a8b2cba13fc610418d87ce51d40c687af0807066c82d43e7848236d413683e72bfa490c15a94d287cf09041f383f307f250a46f243e784820e641f382af22510f9e6da826d043e0fd410883f70f520fcc15a8809105a4de421e932d0c4623d4850857907ce0cac2ab834686674794404430f872a0252172c6f10d71090600c8095073220240b2c01902ca06d60228a2e82e72af41a34165803242540b2809507320e54afe94e52a2a141c9f28c110d6632d403693ed27ae4de20b2c01923ca13ec37895fd212a005c04a843d2afa0ab41ca8e0d02ca090499e932d26b217bca5495130a4e564c0da879f0e7a05cc65a8a5d002e501405d816905c906d64d387af1d4e1da437a940e82cb13ec00c95fd0de2025415691e50db6005c18786ab0d52059417a8a5d041e25c447a89bb2241059636d830f0d560254156957d23ca005ca028165066620b20b2d57d2a9210f484a801700da564c5608e6312624fb43ad81b502c90cce84186b8861f5524199957d012a0ab4148843d23ca42541b994a92a26564c20182d705ea0bc44ff887b043a4fb401790af0f5e1cf42bb8cb50a1a4de428b95c908720c3c57488fb16cd10e6ae485a5061e2aa457185e515d5100ea549593012a0e548f28cb50d8616944ce43c180da4fb2144c4430af506be22f81ae827f4984a1340f393f63b9200cc019294e034c079851d2c3204fcad583391bf21af40f183d903ae159428294a92e2a4ccc1449125071625fa144c2b5178650a46718438827f006407983c1027e0e2c6af92e5090504fe00c80f30a3a0f0428286f1294e540400b828917be4b94197804f14160e64b028903099e04fc3f24289803203cc069851d2c320f0428286f1294e24d41a389f905120e6415a84030d1a501c05686950a3634945bb451ba33a31fa201c93526663c7c4f5428993f20d1c20182ed0d2a0a22201d4a727ca50a44e943c18a3a1bc4a53950101a613ecb70932d299613fc81b83c123850a26659933329820a1c00e891e84bb45bc824848082cb0d1c4fc832b12ca4b9ca54413f8ac203dc8ce87ae81ef159484e85608033006402cd0c91011006620184d109f600641ca83892a765864b4a92c90b921e0c19c83d529520a245e1805926e217ac556405997422d1c52b8a508033100c37884fb01e603dc02c8661249e3e9c00887af158200641768fb528520bc47218a5c803319847d387af26e20ce41c58399056a278c44880190c46157c1078707136d00663c195130031016607b832d0672100c27d80f300b204fc4e994292ab605949ae864d0a362b0c0d7c4511e3504fe19c833305220e2c1cc82b52d2e1e849bc882d17ea4cb42b2851707ce52a430f9395073e09743468691124a06ba07bc4030de213ec079801701ee1984927924326e241e41a3813f0a5a50a4aad857d1d0a29345a3457d8cc228542fb879f06be27dc3468d788a5b1bc427d924f0026383492189f9068e0054330907926e214b42af85950afa0e745cb935d139515f68eb8bc3168d14b6378924f0022490c3308a1506be0bb41ce8bc326ba146e5d3858f157504fe0098e0d248627e41a3801126e219841c58399056a2e5cb4b80190c46157c3c8820b041a4acc377868d0ec90066330967d142a1e7c33a89e30e7a5c1c00c40f788061bc407980f7027e198c19795bd13a60044a14851b142a1d144e1451b8f3e0bb417a8a5d042e0efa09fc0f708061bc40798059068e27e44e99429027e0e749ae8161146635e41da8dd32c7904fe1a391d70642) (ReplayFast.packedGroup 6 0x2f42e282d51c7e0a6c2fd8dad00860be46f58dcd1bc61534a6b896f101a12344628dd912865a9c3ba8dd085f312642fd8dad0b5a079c13783f907e60be46da826d1ee516b6a498db50b8a38fc13988072492371416c86852d4e395a24cc4990b8a09bc71480bd05aa37f473c87a30f12524c3598dc51cea1dcc43d449984de0fe41f989750b8a38fc2d684a509320fcc1fc826f053617ec6d687a30f120fdc2ed85df0bb232b40b68aaf16e22dbc5be8bdb172916b62e28e3f053617ec2a085ac8bb7176c2ee896e90f736d41fa83f9125517ee43d9493017a171416a8db50f460fd41fc833d067e1e242fd8dcf1c3e38146dd8ded0eea24ae16c83a1192917eea498db507ea0fdc2fd8deb1b9a36dc6e8834d07421dd465d45fba92636d41fb83f312560d342fd82d91b9636f43ba89cc925737bc6ea8db88bf70fdc1fc83f31926323464885dd0bf521eea498dc51bc60cf419f8e151baa38a214dc29106a20cf4049829a86a30a4404983508b8b08447999477009a10c410f87a90ab232c2137c3870f5a1bcc37b826f07ce36d413687a304321ea402682b3067e58140698d070f1226fc2e2816d2a263f7497b887a84df1eb437b86f3070e4b941f3892b070e36d41fb87a907f20fcc3a294c704de2c3c4768dce93774d64897454f8386153c4dbc04102be4b3c215416f9422567cae0816e85d70144b0240b181620baa4d5c1670575269632d871c86c706448cb42ed86c60bb4212839d282607e24cfcb5514dd25fe51b8166926f1a2c49b4977845208b456c44258f3e224421249658a2e17aca2d47918e02546a153c08504661f04153840683670fe435486ab070e005c37887912126193499993e51d6a120c1bd827d03660f6c707495f996a564c4e946ef8d561aa477a4605923220b437786050bd64de2302d36d0c0a257c33096990c95257ea5486a70422083c1c380170d6a247c34596cf102648ec4cf91f09027204c22a46ef905a1a9c108820d070e005c35586a90efa5974377972119324dc4b9e89d29263549c2ae4925a12615d248fc689143d243e15680928e5b06fc3834675a12a5452289d50d27a910461209404881b16cc6fd43d7855e288a169c2af02cd0a0e79e845f23a9052e5c99428820f0f8c383814b0506041c1eb96228507052c1f9819b05065c741eb8add0eba4b2464d896d0f5e55fc4b0872d2c39052e96083d702950a0e1f38a5107c61c1c0cd82f11742030c0698b992bde2eac2778f6d1ec9041e52894e703360a0c08382d32496422433a972111be243cac142d38d561aa40cd939905a6249400d8bab1a52243ca3a410783362944a7382832afe10344928bab24961a34a9b82d30036249c17689a5147253640834283842e083c208828311bd052e0a594151725052e0498b9d03361b441b9814b173e2a343469537245a4094ac382450e0e2eac1e38513024d052e1368db52582052c121877f06c60a0c48f90988a2713445cf8ce90a2510365d68b9d03362944717957f29ce0f8c52e8707033a24945d587bf07ce10341e28fad174124969649297048e1dfc46f828306c6247e51d8d78921f134434c8b9d121e2ec41c386a90d5629445d0891f078e2e7c1f39632923f06744ad8fad0f763bd45d7490f8ea60f2c83448ff814237043ed93b091f75b6448648cd9356023a43cd6210de520fe6048c51060629a236bd01f193a406c24990148d430e1c5a48e1a8ca34bdc3ab87848a6b572c215448ba1da14d42454595827637722b9d2dd0f090616003818522d50ede01d94b529a90ed601d80351d150bae9fa82eb0f5d0d9e148809312a50d9610e8d0483eb4874624402b83ea0f9c015431f8b2a1c1a07bc91516e500ae1db802b01ee198c2cc831f2506187c3598341069223d4023968a863f198c2cc8367056601ac0fa93ed076e4a5c1b381f5005603dc33086630c6e134434c856506920d141e28365299e0c7c5f88507076a4cca1dbc1f501ee142a1d7cbbd06820c941db865086cf07d428d43658e9a30447fd90b91956336c691937d170507d633181f50b3203dc35981f50cc60d940b3816b82d60ad21b2d41503ea1984885941503ea00ac319836506c60bb41ce8bc507860914856436584da36d431995d500121d144d28365268259aa1b2c0092d2e3564265880883eb03dc33081f525060d9419d91e50aca4d043f2436581ee1acc3318093056609b46da874d01ee07d494180890116046c091863b0c6e18d431983db1a7245641b2828f0e7a257c1bd86a10ae644c21b2c26d1b6a0d9c0d683ae83eb024c0458123005603dc33181f50e9a484435988f5101107d607b86b30347048c8f28f63101105360a68b80805703dc359802b06ca18ec43c802b0dae0d9411e83e503e900ae36b883f06ca03dc331863b0d66047c06580c90b3200ac47494ef07d61d140d181a98f461e220d1c11f02ce41146ee402b8cc60d9408f859901ee1acc9ac80cb0dae20fc33086370aca243c01596ab0352527c0d183eb0a4e1d146c246d786ca03dc33086630c7618cc35993590bfa1b5c05e81e903b2047c06580c9014637742cc85bf02ce57548c346d786ca03dc35993590bfa17d431b86d72ca25af443d877d250608f431d816302d200243c58f7102de561c4b1883d0fc921ee3d4821f28ee3e2236bc365047a18ec10b86d70249)))) (q (q (ReplayFast.packedGroup 6 0x44ec1fd8597128512e62988b1080170a8c7df86991a6e490c34c82a31f7e34dc25591f3204e41cc32c88e323de15549e78f21007206448fc854b116224b46cc880f001a002c3f684b902b60cb40df919a91c747e42cac711116112e68398249204e44ec09a93a8854712e415191bd094a47cc72d845f08063c8225cc4b923d6047c79082a321cd00060008086827b04f42ca9272854712e48f588e3204e490c839938f0ab247bc2ad91f323f214ac1518f211257047c0b694bc85471dc401a82a322da0cec8cd826328fa5b32471c8fb271e238c49591f3036e47e429587711162203c40687ed118a056c2d28718925706dc2aa81ed23f247bc8cd877326a223ea471c8e311f5248e20e8dbf1115238e25c91eb11c6382c79048e38cb24e3c295819101a603fc87e825b8542021c005825a89735cb426884b911c64e3a47dd24320e51e462aa938e8e232034462880f007e1c04388879091c71224b96849f23e647e42aa91ef0e02156c813852b248641cc01f88e291cf0e1ca0f44b98972128c82544b989723f1a387c26f1ed111de23b870e8163088405844078466101a347c2210d1d2386137907c90fb00545c847a5972624ca390c26f0e410d963d2836490f71cdc14448138d322aaa2c2d5a104170e1c105405780ae1612129c25314011e661fa89b08e671ea43994177847a05da3c4c11911cd1d9612285eb0c451d7e1c590308e8f1d6c57a470f8e62060a386c7650ded1b4e383935514a108b6114822b045a291a105c20b0d5e4cfa105c6d306661b4ca7286af04aa1c3c386820b042e1e6434a470fabfa1a341678cbd249a204a386ce270cc624e4a7286b30da6024c1d6808b011249bc1ed83af051d1b4e3578e270cc21dea357c02b1c4d1a9e05691be838b414c4b790ea821707140858f93037e4022207d457081d110e2bc85770ce61122187c395012503d63308d7e819b03d418780cd08c23b92187c6d3098e110c07a923f041e1a9c33b870f056a542a07ac0cd0c6651ec32540cd8da648fc07a820f098e110c33b817b249a19e4b908c11019a0ad418782b2819b19e4608943b0c7a18cc38682af00924b6cb1a9297019a1abc91d8cfe8e1b19e4608839505711c2647082b88d0b490c3bd4679ae4255fa2fdc52b206e176ea5685b30c8a02cc29395550289147608f851c8bb34b0454645d180964eba2e3c29101251716afe86f88b170114b0244b9892e47aa0d1c3870d66068c0b38e1d294e44a221bd4a92a261ad4529868b238a4ccc520435b86b616b2201caa7297a019c03489fc87270e1c1f38017056a544c331887c86b70e1c1f393290cc248ec008947b24860e2c4f680f781ee490c355947b070e0aec20183e7248651ec15a82bb2476004437b93290d9657a41c9835b0c4240a2201c0f724861aaca3d82b5057648ec00884330efa1e0c1368db5070e4fc41f3932913c503de1c380f70f0617dc2c59635080614140d98437070e03dc3c185f70b161aa435584030efa1bc428281b3097243841f396350bfa42e497c44b9870e005c6bd858b07ea25c425c8c990e1232d207bc0f70b5b0e1c0c683e70a231eb437b40f788061bc42d6877f0eba03dc1598fbd0e1903de2d686ab070e005c2e8879f08061bc407b82ab0cf201b447040f78b5a0e1c00b86ab0d52100c37885d12c6a14446858fbd0cee03da2d6c5ad16b61e222d6c4030de21aac159826d112236d44b08985126114461c380170e8d0c7e0fb831e84af49b412b8804893307dc38343b1a39e3cdc22991e2866f034c19f8337067a07a41d8969d02da524424c8ffb09aa31ba24cd2e1064d0fa699e87e4866f09bc19e81d103ba12640b1816d066e0cfc00b804d104a0fa42888721055644740cd949113a51266491871e87630c340ee81d104de01341d889f109310ec619f81e90b5a0fac026960503a24d14211833d0e9a4b84972851302c605b40ee801704de26cc01680a90b8a30441d88ffb090e134a2e2c16d1f7a450ca648575211516b619e874d009a5814972866302da07740e881e9002e09bc2d682b9136652a499e828f0ebe23ea2d6c1d1009a077413789f08a23058c0ee81d104de013441283e90e42462226acf7713be445224cc33d1769123624691652301123624691770a76457a246d17b0a6e45721f4c9b3216a5bbc45743a3855e4b8217cc68305b20e84160429b83d21e32137c26f1a0e0fa2137c3a305f236b419f8251053609bc026848d0cc60354a72957b1fee1aca246c3a305f236b419f87a30f0e123419e83f329020622246c3a3009a4d2c2e282f91b5a0cfc71f8db504da0fcc7188e25091e48ac6e843e9a3760a6a1d1c211053607a43114323a92636d41fa83f91bd64534b8f8dca85f30e8c12c82f9053602f42e282d51c7e087c1fa82110f520fcc31181e9199a399c2bc83e9224223d41918e2c87d31cfc8f284d48747171412c82f9017a0b541a042f984b217146da826d06760eb4894429b843e1ea414d8ccd0af20be419d894c85f30a6c137821f0f520fe41f98de505f233342bc8af1067a520217cc29b199a36d46f285c51c7e02f46d68273101a23144078867100e220c32f8043053607a416a87a3043239ac17c914d1c660fa41d08dcb29ee537c74187871cbe171c1d18ec485f3197c021853b0e022c4481d876b0c0616a42c685108537) (q (ReplayFast.packedGroup 6 0x1964295855b0ab23f3c7e587710e0212e446988db1106204420e800524f1029e2b385691f96156497686372d9101d6220862d20dd018e000913d1f6e018c9e7800a80c7000489e8fb709a219646b38d6b0a563f544588807101a202c92487c7118a22f403a8fcb0aaa3f3c3b8906f0e3218bc31686ff0dfa1d0c3a0869f1f2a3df436e88b510fe038c22c80a700c63a62071c46309624da49db86a301c60b0c7b7406380c6024c1568f66814f163422040758cb21c42005c4591d310006005848f092e00047d7825b028e1964340807529623d4a03acfd511621c44403880f1f9621ac3f68555279e3a6490c800d026a3e1c33f85a908e212c422c86171f6d00060a382590016123c02d8e3f00ea0134022901d1e2a00044d58ac3005f064455d400180ea00bc0a3800b091e016c026901d23aa0114053918f0cb249e440588bd0d025a8c3b9880d118a203c3f68f150a9606440ad813102662bfc38c81bd0dfe1bf43a08f151c8238f432c825921e22b0c36e800102064b52053d5ab04b501d6005848f00b601d48ea40878a561fa203ac00b091e016c244825b028e01d480e80a71e2a152c09e81b7257e203c3f68086827b002c2478489028e096c02d8075014e38fc12c80d501a602b41c389ab21e22b0c546941504e1029e80e854b2382047c80e8681014e1c0438191c72256034c80e803f036e07b41e9918f04c61dcc407880d101631bc3f688c5117a17e40ad87192d46168c09640a7807e382c0f694fb231d01d6005848f0912016c8e08e3f04b6051c1b18e3f03d204f4a7e85570a563c5422c91b3006a471c380865904b21a048788ac304be201c4069249118a2bfc8c78075217a452c05382c3226e0b6484d405b8016122412d805b240a051c32c938f0ab61554817859523f501d6056928880b7096c0a3865900b652c49c790410aaa483c03a8f3d032214cc09b8075136a521203ace7f06c5016e12d81470492016c9e785550542047c735840280b7092412d805b00ea0a5c3c88f2e852f11649c7855523bd021e0c8815a80eb0a840a3405b8492051c028825b0cb2496c9c786330aaa0ffc920844b00b6006c03880750b2a39ac79790a713fa064414b80cf01fe021a1ffc25b271e155412481470cb2096493082a11cd63cbc0c883ff01fe26ac7e48c67214d0ffe0c8854b081600fc13142a18cb21652124c1470cb2096ca588d9304924e3c2958555206a1c041b18eab054249841ff92bf0e0220344628aff2b5640421ffceab006a364c12c80ff13563f247f08ef118cd0a86755925b0c66364c02882592482112c2228fe1003601c403a829713fa033c4d582c92a1509260a3865904b652c4124800b0d02106c81182a11d564f3c08f852b0aaa40d4380856907fe201c4068801118a19b47f08091055a525c80543ff8e0219641ff901104c61ec457f43ff823e0ffcb5c89268543096ca5884592045096e0058493028e12248fe848f239a125c7e7825b242a0a8c79a8035054206548be833b12124afc3b9880d118a0cc48a387031286167438b42a392564f3a150c00b0926123c8e6825b028e125c7e782a1006a01e490a865904b211649c791e10a561564151920904be1c0440688c515fe57948d442a180f239c412c89ab22220a8455d42a385222efc854425b8016123c24991cd20720a8c9e78f35032248542a5825a854714ac00584932072125c7e7848f239a12248fe82a303223cd408f85d1297a2a9c3de8067099e066c88842a38016124c81c8147007e125c7e7848923fa196412d811f0b8e097c40787ed02b606dca5e425b8016124c0a384971f9e3cd4151865904b600fc12f840b901e1fb42b1815a84b703fc12d911085470a8488841478016123c2498147239a490c83d41bb826a1c0ca4641478016125c244848f054641ac7d791c1028e463c0dd901d066e047c090833d1e2a102c878916107fa065456c43d38bfa17d433f41bb8016123c24b8faf091247040a381bb082645841e98f15031e47548b0874d0e862ba21e9d0f1231e2f7c85e91d522c20f4ca8888b921350f4e87883fd0ee6207c42783d30ac706dc0694413a31e2f7c85e91d5063a0cbc895431d826a1c0c18e41bb891e125c7d784892382047c78a803321e204640908147231e013c1288e3f2c36066c6ee81bb036e03248ea88130ee649948e38145005a01cc45781910ac506ee878819b009e1a6406a8707037602b42098563a5824552209c11f1e2a05540c78d6d065e45820a3c04f1c7e07b4ad580d5023e048408c80ad21e23c540cd924b067e40740a3818f067245820a3c387028e45540b384128547002c24482a30873490c83a42a38016125c0d082a324863af46d68363823e100a151d4b100160a8c9218fda8547125c0d082a30c66194c332845920e241fc9c7855520ee1c0409b854b1b5a01e41b184390ace248a21cc0510156111403a807113fa27bca5d4363a71e155483b907f00661cfc1b142a3892e496c0d0d2431ebd002e34c82a31f7e34dc47d800b05463efc25591f30d3234dc7df916d23f21d343a181a10a5615544a3870123dd06868b68743279e3c840ca94b10ac6409a005c2a31f7e12ac8f986991a6e002c2ad8055266252449e7833b23f2194c31b90731e42466c3b992bf101a231442784b923de2bdc97b81a1036e17bc21c833107a6) (ReplayFast.packedGroup 6 0x26da1dfc1bd24860a0a131c3bd05ee031438186550ee6098c469854b0e39098e1de924305ee06f40cc80c51062220cac8839f06360efc74786fb04c63c421dfc7730e06154c4d2822711aa22f46e08e911bf610342d496e91d290ef692182f7037a066406283391e7e3c2478b83bf1daa0ef43b0885f0eea1f9c3f58f371062220c432959124d20e7c18d8bcb1bf610342d496e91e610efe0cc81bd1e7e03149218f170aa60bdc19c8f0907420684ac88e9b106e013c3f6885f036e0c749a58f22877b06dc0df83931d35098e2068bcb04c63c32120c7730caa0bdc0de80c51e26154412043bbac364d2c1dd8f25091e30a21c9c04f286d0de66a9849b091e3cb42ed8f24864700e40df873886372a0414b42f7a4860cbc0de8ef308be44aa169c1e5015e16cca5685db016619145b242c3809e4aac05782c9019d0abe1e8959084c71a0405092bd0fb6031a124c2a91f9102962a980a484831d8439c80331e29070e12081c303823e8a120d0bf235106a609b8d8c8347195432d9190834306fc01c81350e060e84701815e814b196c09a8703014906661eb92430342198c19c832f04a2068c1ca82a90332098c2d68249243633b20d1c1a10cc61b1c17b82c303425c8467641a187ce068c0628339067a06a49728a2303422844745872d1db906a61f381a3055e353416941a3834609040d4955a8347490c0d18079067a4b941cc82a9063648dc1c986b2863715942fe835b0d6506a61c381a32486031419c832f0d660c6c972830d25820b4c71f8de5035238b419185fd0aa644e218dc1a300f20ce419e8a108347068c12083790346090419c924300f20c6c0d089d286f30e1caad431b87ce490c0d1824100f20bdc161d57f19d909069218079072a0aa412081ab031a16b46088de4855706fc6e84263946e0b4a0d1d2e500f2034c16981a3146d096e1c385c28483387416941998cc60ce4197820b082209041f380b521d24e64a3a83be818b0cf40628199207d09265988e4f0d9d0666331819904ca48ec1ca833d04920f9c0c687a90f4635dc2888b7e84930cf46c982d283330ce419e81991ff2068610585d88333066436c83e705ee19e46764199818a0cf41eb903e82b7186c68640c5867a41040ad8773033206840628547044f195438e932111e1031619e832f044e3d1c0d0904102b603147a185470589031619e832f044e3d1c0d0842703320314820815b0ee60ce46fd8d3f1e8a0aa4124853d0a9a16cc7a842498b52410432a86990e3a234c46a8883117a381c7a785b31ea21e3425284e504922faa0d0c33d248640720ccc33d20820cbc3819004818b089c19e904102b61dcc32a8699065e490c57d80c50c5e1c0c3528f4720023ff4460803d10ce3c72062c33d0d32089c9218afb2082056c3b98655018a1c7446c88d510ce22f435286811e9a23c480a40c5867a490c82080c50a8e4052062c33d0d32089c9218afb2082056c3b98655065e106c34086a5117623043ec825b1e963ff47f880a1049e031493f8ea50cd20abc0cc8675202606847ef425b867a098a062c0310189089e113800104b6089c19e904102b61dcc32a832f0556013c19782972c36315431a8e6f2a6d0aae80290271fda0e8440d425b8672089c19e815b1f72096a14bcbdf29260b4c956425b8d321e3482087730dae3152124c2fd060e0c246538cd905e62a72113c33d2082056c3b9869906720cbc12d949103d6092416182270f1a0aac074852f275a0c6c37186f9052d0c6e8169016852f344466583a1052d089e161831b015e013c11382af12fe0342113c22729590c6e197833903d602bc2dc83bd0586092412d9491067a41040ad877306361a0c16283a125fa1a641bc902b2032126c3c38cc686f3410432a83792a121b8ca4a8832863752448208fe31fce3fa424d853b18910b0e19e904104921c0c127832f067207ac12d949108c6056c3b9865506e60b0c2e483ff058a1c747f18d7511a6105c41888830bb63fa4a84831b1c0e520c2d4937725563cac44984bb0cf620ec7f288010cda05f21ffc33d2082151c19e833902b6096c19781eb04920b0ca488e3f0bf50b0ea4890410d321e342a282ab8ee60b1467c82979fd612947f142638a8e410212dc52b02b60cf48208339065e07ac12482c51fd9092619e832f200907ae34b8be92a6d06f615780928343106430a415b867a0ce4808413d8bca2022099c38d084104c615580928207029c25184ab000204cc098810302b644f48fe93310ab619948cc907523f61c04298927b100e203444188c515fe04f48d1415b800212ac25181330262040c8f093310ab619948cc907123be14c493d870109564784403880d1106231457f9195027b07ac19a8d6f1c0e4a3c4a14131894612ac0008131027a0a840ad913d0871056e78d8b3320e104f60ad913d1e36478409e91de82b747f48fd8f29027b46640258528826304c425580010a9606440ad913d23c2477c69a85b30aaa04f4838415b894612ac00091fd23f634d42d9855520ea04f633f8d99026a35ba099d205227a479a098c53f026e128c00081911b32490c83a913d20e1040e817913d2045029e0d0800100c63f1c24f8fcf014e3f2c071d1990aaa10d400980151635029e7ea80a705423d4a053c0631f8e127ca588fce80c700040318f53227a3edc0538fd5295e))) (q (ReplayFast.packedGroup 6 0x58d462a41b9834206e40d1882f189d06e60dc81a383460e1c3fe41b98c322c940d0822303461b6c1c392e92aee25e44be8a690e0e30a437b84d12741068e41f93732866068661a8c0905fe29a41c38e1a81231e143ad865080c712ec6aa401981360a440318001222e024c00c40638346445c0d090f120ae05c4148809112a606e47fc8433296218cc88895d50956238403141b9834243c40d1911720ae06e488880e3221a0a8488c41b9a0ae068487881a3222e12ac17580628347026c0d090f12bfa00620d0c2910126026c0d09117003300644a941a1884e12a47be89d3015e109c10d41718522024c0b841998a8e15248204157826a06fc0ab4171834206645e18ec3053205c20d0c19917860a940b8419997863b940b8829d211905c602e8bc882d7082c069414b868e01741a140e594d2082c35040c5813601144f080d30b160d949ac8502814b07d438340a38002474a04dc0c502960394052809b1b6a09b405195fd07ce0ac20acc22d149e2622051c0c51bca1e8c3d687a907e6028a062c0c501ca02940b540c5818a0c44a3b8808818b026cafe83f307f23794062821f04221ea40ac857b02e2188ca3d85eb0e8a18d42c8847b000239ea0b8c50302950566543809a829703940628221042253340a5812b011204a40ac88eb1cc1057e9ae880882b3026c02587ad04421ea4266923f24b618ec055887d1149052e6f283f307f21eb437b8a4b148903961fc8db504da0fcc0a58de4818b379404d83f907e6031407284d901264e3c70e40e5814a026c6da826d279e0ad2062c09b0f5a4dc4379409b813638b41fa87ad1b6a09b4062971d0136084410c83f907e637946e38dd505b238646038c0507420f1c6ff96530e0d03166da83f507f2031405e948705aa37946e3971f1bfd031606297451c7d03160728db504da0fcc91580c481cb039404d8e3f1b6a0fd4108821907ee0fe46e88db729a237649cc9493059e0b346f48d570cf619140118657065637340af834d1b9e05c40f781590e0d05c61fa83f3067a0d446ce83b722c60f34a51415f87ea0fdc1f98c1718320f1c1e488fe81cb03946f24159855635da072cdb505b25baa062c3f907e60e6a04dc09b018a0cfc6d640c5813636d413683f707e6096419d82b31c325204476409b813602f46f28e3f1b6a09b41fc83f31b2602946d68273101e219c0a582b31cfe57441a797451ce216b494140a587ee0fcc02e8e1929022452051c6f316fd026e6f28db507ee0fe416a8d691bfe09bca4980a31b8e0b64601834d00ba386204cc43d02e101eeac4815880bb026c22f807b01ca0efc02e81a105ee031404c90f12b2220cc45e884d103a1dcc32a82af036e0e4c1e790bd0d061a7c18082c0813301ec0d080e505ee0e7c1d0831b217901ee07283bf00ba1dcc32a82f7018a026c01994910a56057a02ec1a101ca0bdc0cc805d0cca0a5c03d83a1218d01ee02e94910a560bdc1df80c5013600cc729405d8342013c1df82f7018a068c02e809900f6564441b87ed1aba217a03dc1a105ee03940cc839f07420c6c863405d877e0314072809b00660bdc09a819908a6029402e807b10625614ac8834b074206e41cf831a8373430c124908480f7154c01987e700f5029620b8135049e1f143e587e711a620d405241a38332474a0d0c199034603140de82f701ca0efc9218a2123a63f4c0df81350aa626dc0d080c119464204a5990c6834706649218a2105ee0efc07281bd018a3f043b9854b0645039692180e482bf06440dd40e5837a0ce4b3440cf815e12ec06785032dc211f204dc0c505ee04d40de819906720cbc1b99243077a057c7858d451a82068c77d855301ca0af404d8e8d03d60e4c77f81b7091e26da04dc5530082105c38181350952089c4788941136e1dbc3b6886110ca08a40dc8831118a5614ac8947902f20eac3928845108e210c41d8209116e0d6404d867d04e903960de92430672057c77d83bd1e16031402082f70e061f342a984170332068c6a08d45026a093c1b98ecb0d0607949348941136e21844328863045249244188801118a22f4ac295910e3a51e40bc83a7074a1dbc12081cb049a49dcab080e50d760a4a120c7270fea1fc441d88030cd60d620f2c3bd0672057c0de8ecb0d06490c77d8f0b018a010417b87030f9a3c140cc81a3093612a42478f011d1a3bfc02782411e064d2c7858efb0aa6105c3818d43049e06dc0f281d910be1f9c4418801290619a42b3843f1c223bf2120c04f037a057c19c92431df60ef478580c500820bdc38187cd1e0a350c19e825105a64d2a0afc3bd2486031417b8135037a066419c832f067a09041318f1907ae3b5c02083a10d060b0c1628ee9063a057c3f3924910620be416083191d8e0b5c1a582a920850c7678c84a91d3a14ac1bc8d32858b06f419e8339018a0bdc1de824104c6490c78c8199026a0cbc161865707a10b0e1318ed70742490c78c813507ae06dc0df8e9d009e0eea131d2430e0619543b982630082154c3b082c5064626940db8e8911b2013c4338ec526963b3a131c7730e0604d476682c507420c7429585511a6639941578f0d1e2616cc74781b7058617fa120c3bd2486031417b8135037a066419c833d04c60f5c3b983ff0ec209021ffc1b707263a121ebcf191e723c9c32b854e84c7098c1df43d18a92) (q (ReplayFast.packedGroup 6 0x4e42818475040e33ec2558e730c1a18242f985f1057d081e281847303fe5b7c1c78319085a16f209cc4ff027107fe7238e6c827302843a3814107ae3a04307860d18b2490c30684fb09fa5a2409c8a93154a1a7455141398f3607fc10387930c1a09846808cf119fa1dc42f581391cd236a46f98a1c84c3030c5c4869d170d0856305860d18e237ec89e860f0c160fcc1308b230c1644f41f983f5248602f427d84fd07ee52c42bb821516522c5c52486ad01862aca1fbc79b0c1607fc10387931cd236a4b5d8b3b1492222c09c96c687eb12ac58b426184c2370c1fa8a7b13a20f42130d2430e025aec44588110aee15d410687370c4652c41ff8d711b0e00ec1308a1d07ee35f414895d51ae50ffeb5d888b102222c46d743f59ac239a472594b107ee363c2ba8db30322064c39b8d492a2a384a1e7d24310de21b44089247113e5aec1e883cf1cd222c4a588d8e87e7182c30496df16710afe6958b850d3a030c69383871541090667c85171a01062e1208cf2820f0f5c24b818b020d0906305860d0c1233ec28b8d028317183c6cb8875102249ec9218dae82833a0429583f30282151c51a94af1c75050629583d71d020afc2a38b1f296205041fa8e370b66062c29193470e1609021fac60f0d02125c6cb886b11760fd46d1833f257a388a1facd971bee21d215fc3f50a8e0afa1fac52b2962152c1fa43f9804a37821fbc60f0c1a2bb21face471b1d0fce2a18e8087af028473e43d189565ad21e7cda51b52038c6d34107804a375a050c3cf0142041c7408e410cb6151c1e48d6a879f0f4472e40a185b63a0408383d107ae35ac9218daf11621984307860b100e21ac6f38e5d079e028433d847087af19842198d9487a30b6c6f3868b00560f3e0cd860f0c1a182435886b50db6265c1e7875b0552316427d8c72879f183c305860918b613ec63c43c989225ac44388d88863b114472642bf8a6238e20b5c8111145041e1e4816b0c120f44083868b29961ac433182bf26660c7416d42bf857e0f44a53811f13a50c7608f84fd063a5904640410787a205ac1e486b3294e041c6eb819b079e0f5c9ad95b11b06505412d43d7aab2182c306860918e646d463c410787a20b6c090811f1d0205ac1e486b30c120f5c47a85032666379c4ba8c81181e4dd417e8167020d0f5e307854707ae13f462b43d78c1231a21e8c3c902d6379c35983d129964ccc06983e318210f4606983cf8c1618244dd43c99bce0f241c3816b0c120f3c281933301a658645b443cf879213eca6583871d02183c305860d01a6316c62c8889265a4d746318c570e2a31821e4d721057d05ae6f3820b0c120f241e78c8114e60c2c0b586b307c630fa1e7d29f02d50f26346971504160954307860b079e034c1e884fb29960f2462d43d18336182c306860918e631e43b3802b05510f3e994940687931d9c9b543bf891e11a21dec11f0b150eee1dd879f208d0eee35486ab070e1b2c0f780170552209c89043a7873a1c7a1d2c09306e61c7a0a3c14713310e863b88543128507ae2f881ea873f0004901439b807e497493c4379804a274a0d7c1af2366116478a436384de111a1a8c88102e10a9e18382a6868f0d1c1a88ba5070e31ac3e08adf080e216446589b90b42315c1888c6886a32b7c2d28c6d07322b7c2d28c6d2d3658da0a1c23d216e24040a5814300590d3e4798024869b12a401242c183de1d6c160434b8f6650fa1a3cc77068e239461c434799b60bcc65543438c0e0ad219cc94906723fd429b9040867b066c9258c10811b023481990408673252429c8551221d026e04d8362865f026c5dd432b81365092191c09b0b6d0c7604d89aa82df026c0b741d38136074a18dc09b135d0c6604d8924830b026c0c242e581360b920b3c09b02cd0c0604d866e831b026c0c640218136008217fc09b14250be604d89e085ef026c89240fd813603f2178c09b1b3d078604d81e0835b026c0d642d981363e5a16ac09b13f90b4e04d894e859b026c58c42c5813641420a1c09b028505de04d81768587026c5bc42c181362d32158c09b22850abe04d86b88557026c46f42a981363262152c09b1bbd094e04d8252853b026c6ee429981362b0214bc09b1a350a4e04d85b484eb026c4d9427381362852137c09b0c21098e04d89a684a3026c21d424f8136266a126c09b131d092604d898a8483026c9dd422d8136261a113c09b1309089604d89828447026c3094221813625b20a2c09b0289087e04d86f48437026c4b14219813618a2108c09b12a907be04d87ae83cb026c11241a381362f320d0c09b03a242dc0ee861082cb231c04d87d3130903961189390804b07bc629816503ca306c0fa819b0346068456d80e5072a30d48f68769004907be0f781f482cb07d40d1839901360e1c0fa81a1164a5b9c0b2932883cb07940fa420985e225c4b8e932283eb2f4c56d874b0e5e312a0f7c399034507ae8b7850283cb0e2c0d140e581ca068c1cc8bd281cb0f140f281eb01fe5b5c5798707186a03941e6914518a907ae9c6932d235507968f6929703460684b1a864103362b6caa68c4f18aa1c1c2d18c532876083c974924b28d230a20dec02b0d6906ee27b84dd151d06e62f087d68347068c6d081a103725a549c641b99766068e5d083870342314418382f3186906860d181b90342) (ReplayFast.packedGroup 6 0x52c03781f707a6017400e83e326b21dac0db8e2f2a9a4b8c04b406f87ca00741f1806f00e200540228051009a013c0a58349262e04cc3c38e2f07ce33b2099c06f00e200541f2804d02964c5c027834900a200741f1878707ce065482e407180de0f8c36880710266041c1ce413387ca21e2038c3e500e204cc2fe86d100ba0dcc037801d07c64d642e4814b2b4238bc78f954d24ce12fc3b1413387ca01c4368805d00de007406b40fd8b0a24e478f40d7aa0205ca04bd0531fe6440488440718da201bc00e83e302da051404983e727aa0e7448c8e4880df0f9400e8017012e085c107821d026601c403782f903e501be05483e503d242dc1f5806f103101c609980970152083c10b83e5003a005c03881e902c60cc441283eb120603f2038c38d00ba04cc04b80a9041e085c1f2801d002e4d640a580d703e60d7c19085f50bfa00b40388cae8267025c10e820f042e0f941f19359009a013c0a591d703e60d241e981330bfa361204bc6d1071a025c00e83e326b2050c0f4804d02c6051428981dd0e42581428683e7090e2c920a1d09500ba0f941f191d70f4a00740ea4097926a00761c3823d012e065c06580c9023200741f28007028624140ec878d02960fac1a48939065e060c97241d9832e025c08f816707c600740a183e5047a2cd40ec805d26b247240b8961c83b301741c681728287065c1f28007047a007459a911f012e047c1f181d102da09d40a181670f1a2e4c9ea89d28287065c1f28007012e074411e801d166a447c13a811f1a1500760cb80c9019607b4003809702320b542e685fd03d207641c393590286052c10f801d262e082c5ae8570843f025c0cb81ed03d20324065800702320b542e681d90286052c00e8370832f065c10cc5fd042b4d6487f41a58a0220220cbc1a5032e561a0d2c23d012602241f2908e825325cc2704097a6b2025c2fe90fe812f08f404b8129032f0f94912414583ce0a6a04bc19701de032c04b81450f160694a4383252c8d06960cb80ed012e0e1c1f181a5089219dc319863d29ca05c492d9727022e2e8454688d0822f045c0fec2b500ba0ae20d2c197022e55149c794a70bfa5a720cbc23d0d2a04ac04480970192032c0a28219088e069438783e503fa17f42188454828b4d643248007236e07b4444898d12f626448f48980812f08f49ac80f10d2a04ac489821503ae07b404480f10192032c11e85b1043205142648097032d085604480f10192032c11e80070e1e069410c81fd099217d40cbcf2b032e18f4a5540b78de202dc36580f503ff066c22740b78d160e1c00b86ab0dee066c36586b708f6595c05b8723002610d422741a981861c1a0cac19b0e1a38ba0c5cbab19020c1c61f416b870e2b9c0cd8ad922aa0c1c0ba8aba829f098c35a41419dee140a083c38712320f9c3a640a19866322a03ac85b0fc6039202fc5bb2006187c137829880b712ac0124033820e35ac02f80512d5e017c028843100be00cc2aa82db00be02847408e7d1ce6062c72e913d1ca211641de8d4e8067016c740860b00ea36547368033032206a203ac05b0abe0b6c04d8d4e80b70b6c02f82a31a9e0b6c02f80a11cfa379c012805b227a1164728405f9d0205ac02f80752d8504e6026960480bf017c03ac45f0271017e0a7816b020e0284740860b0c12358c7228e3b0ee2017c44d807480bf041c6b18e81014239140b58e3b0ee2053c305860900be01d62b185e880bf3a040508e45020e358c09c814f1146228440888d900be0cdc1c7405f9d021f1c16d80a11c8a05ac71d818b1c6e1dc409c860f0c1618246c1805f1c6a12ec2b28d151a261d1c68b405f8c1e183402f80748273053c0b5810701423a0409c8d631c8a38ec6a381410316162c71b418b89265ab20a0c13902d6090209cce810a8e04e40a7801702d602840c58e771a9606546c883371b52010c0a08e59015e18e40e881dd02c6087a0cac0a102d639dc16d804102823964057835d0639062e0508e81032a01040c58e7c832b053c09c80a11cfa3a040c580431b2a0cdc6d7414f82d6053c0ff813905b6028410a414f829e117c6c1826101423914740816b1c761dc432a82bf11b2236c4468811032a0efc70441958c1a18243a181950b4d0efe0508e451d0201741c7d2bf1b450afe38e87190e061d0c3f7426182d6117c120d6c31d01062e32d818a842b047c69d82150049062e25285352d69053e0a7816b05b6041c05086090a8a15940c58191268233cc0ff8215023e35aa10acd4b094a35420ffc2db020e358c08f8d468317183c3048b2b09fa2c820b5ce4102d6117c6a7416b8272026c16d4141877e21c476241399ad6041e16d8e8107ae041c01e84a925ea0fe474083d70282041c01e8655095210ac432889f07a239cc74083d70282041c32a84a9079204e40128dda8273182c2d98c4c820f04e4720810702820f5c740924303fe081c0b58d711b220f446fb88a282d73a041eb8141020e3904921813903fe081c0b58e7302820f5c0508e810c1a18243b884ab07a2228c44f8811117e22c453d8d9b1bf609043a3818a82d7369472c8d8b07a205ac45842078ab252ba0ffc0e31cb904e6720810702820f5c74081391caa5aec4458885102222741e88e592962490c6c588b11b4904e6720810702820f5c740860d0c1244f41e7821503fe))))) (q (q (q (ReplayFast.packedGroup 6 0x4de4996803d0216038494b809302e2091c0cd83c305da07bc1c492c9048e1cac143410b80fe1b6c2d293e881c300f494b92c9175e03845d88abb021a2e9438a810b06764102085c03d02aa042a086c09301c22ec403f803d02720b245d18025096e043209ccabb01c22ec403f8baf0f7200f496483c50db62944118932d0e0e54ec2f5802504e206a40e68ba8821b581c5d440e19c5600f203fc07f1576283c0fb803c80ff01fc01e955301c101fe01e807f02175864383407f821601fc01e81ff2e42134407082472d2a51c431193790bd600942fb813905f645a2070c03d03fe202203fcae7021629d401e81ff00fe0384313882a81c329d4abf803d033605a492582f5197a0df494b92c9081232cc62f80e1021905a601e80d906fa0436617819d25920f142688a7504560094061810d0fbe1fccb139466821706dc01e81ff070e090c0498ae70216320494b8169024a07e40768171004a0bb4042828b0d1e53943184169870e042c640803d25924a5c0db817128260e240f9410b870e2b9c01e81ff2add00f601e8b93070e07ec54682e70126066c38f810b073a4ff4142836102d209141649697063640940d78253150505a601e83870316024c38f810b073a05acb00837c821700f4049871f1726459c085803d0126409412295c10349042e01e8a8d02d254dc31a925b021505a601e8093070e07ec0cd81692b4a2a0c0804169807a024c38f819b172601741c381fb2aae2a3417381290242042c02887891506069c4b4827506c216fc3cc8b6a821700f4049871f1726459c0d7410181261dea01ec2171c5e50a4094819b0de61aa4355803d1a620a1439a8208807b00f410b819511da38bc0cd86f3004a05a400e94290252042c157864d02024bc41468b730022493a080c64d27ca05c4080410b83361bcc3548169003a1c1c08593e5041205c439b8673020304043698f8c82173f24448877f0eba1df41bd810b2d2252fc20a403d842e38bc094803c842f08646af82171c5e08640cd86f3005650a409494a90de62b1c3468ef484333bb410c932f060a413210cca77060a310a10bd7211c5d08560158436807b1bbc89a4037807a00dc0218e8683ff0a440fbc093072e1c7a0f9c29705be0a1a0ecc25d19650756402828104ad07160e282ba80eb0dcc96d838718020e940ea817f00ea1b0c66f85a5224501d669081f30d320e1c1b992db1802337c1d281d5003a07640bf8ae91916310c618912d04621d4c9cb85c900ea4f6489988f918a507ce37c83a503aa00741b992db180207640bf8d2100eb13441c38cdf15d2322c6218c13225a08c43db840501be01d20ecc1d503b2233cb2541d9834e07541d2837307b2592c4a292930d120a0450241d586e64b6c6008914838b490c0d741b3a3fe1dcc90041ab84164d6a0cbc3e70a35060e083913482e7157411391b882d30e1c08a4163a3a6117c79d40959012058c04a89ad070e17443a68d5f26ba01747e487512a15025640489ad070e0254005c00b1f6d058e40483871f820254488972329b9051603384ce81fb0e1c07e8708827329e45308a71080229aa099c191110d045600e80d281af00d428c40c5aafa011455395e3112e086a05bc4a912dd025e448828a806700cc3ff407180661f42037c0330ff5014e1d68be4803b086404b8053003a0f941a4401dad3a0f94029806f018a035c00e842303ee052ca80824880df014c062809700de007400b83e32d3a198c05b80711822066c7de86a905e247641b740d791860f74a0381f6816f0f94a5381f680e35a74029806f003a005c9ac83e507d647643d08d2d0a1633b2029d69d07ca108c06280b700e2025c037801d01ae0454029801b05ba1ac49f69704822b133426381392449014e00b805305660aeca64924100ee0454930405380a6058c85b912701fb01b415c40d7803a01c487240b782da01c4a7c801d018a0f8c60893590a12487ca20806f0522005c1f283eb2212440c875854d21820b043318487038901c6037935900e21bdc37980f70776140a038c06f05224d640db819b27be108c05b86f10d960cfc0f38c4700e10316062806f003a005c1f2969d01ae099c0d5827d21bd035e04b806f018a0f94211801d002e0d2441282f504f642dcabe82ba818b007406b83e5018a01ba06bc3e501ae025c037924d265203f4b1086870a3e0d24a5281fe81fb007403783e5012e005c07e8349068220940b481e104420bd4925807304f20eba07ec0d7249a00749ac806f2652487c1f285fd0ed606dca4880fd04ce04cc5048e27249504ce7d4802521f243ac88388ff1ef103f60279501061a2f7c14a96212495035e2fa954126661622062d35925c6140c0d98878812f0f94062813303ee17f404b9236818b0174099806f003a0f941c580fd018a035a07ec13307ca052c037838b003a05cc028814501fa1b920b9d359012e289404b813326b254fa0a2c0512b42499c78f40c5828a01bc07b93d5003a24d435486ab00ba005c9ac85f50efa3cac0b986f704e60aa46bd80c50a0a120c1a1417383361bc482e414590f22994379414380d24fb2099d3591f02025e1cc806e80e30ee488490531ef243e432e83b680df1b44037816d042901be1f2807110f201c4037805d003a0f9c1f2814b03ee0f4c00e93590ed606dc37b819b0d962a5c04b407187ca) (ReplayFast.packedGroup 6 0x21f20c0d0210301099e17f86b284cb0fec4cf4261907a07ba12ec79f0e65061610e818484af18cc389425394b613d2124c1670739091e0d48a7684831314a50423193a6185c7da4223828a5132109c50b220908063608233096507ae5fb8744834f3abc0b8417d8cba1964903405f8976017c281416b8d3a0d2a022c0452696034c1c3811f02d605f4a53925b034e18ccac9831105d105f608f864b023e00940be811f267e0cca0bed72522c105ae08f966f070e05aca5381a7267e136a0b5c11f08a900ee1c3816a806f049cab58a06806b44fc0d7403182fa3042002c79f066a0db2001c005006a000c7af400583f23a64001c1f903d612c40028037295e00c401d8ec129623aeca5f8ebf095614ac2ac8eb900063adc89e811280071c04001400583f2084c1004003800a000c2d5851510e611aa109c03b23e908060fc8ebd006211847ae4037806e307475980311eb103ee07d832883f347943a641eb8e9a47947a041bb837633bc26f8a988173321cada8c430172208a0e5c387017225d20d5c1150426068e01e839502fb045401e817d073256d20bec1150daa168c0bad57915cd045605c801d01de066cb8d803d022a09140ba955902fa022c48793cf0646068a0bec01d02ce09020bac0b9022a00f40bb8245003a066c9ad971b02ea06ac48a87471bf6132cb4b817d2672059c5418b7282fb02e408a819b26b600f40d587471bf605d40bb8915004a0914b8d890f0d4e05f49634115807a04540b380b9003a4dd408a803d03365c6c13e827b26b605d40d582bb039624549218b7308ba112425d8025072611b20e5c115007a0aec05c819b2e3609f40d588690396099c13290ff13ba48ec0f5954483975a6c920411583365c6c05ec90f192d02e6179803d0172059c05c8231017a066c01e8175291e5c6c13e827b101209ac6d890d516e502e60cd971b121e00f411880bd02ea523c9ad81ab1012091408a831b015a02e44d0802502fb07cc236411590d200f40cd81ab01de5c6c11880bd02ea523c487827d04f64d6c1c38245042204549148ed0822b36c408a8816817b08c40cd971b007a05d40d580bd121e0bcc48a918311ce009205ec2f3017905de0a29296817b08c457581f9017a088c574872503364d6c15e803d2e3609ec13680ef02ea21a448a817d02ee4e020becad915d61c1c85989771192215c42d885310761fdc420817d06b20eac570820115ae072ca2485e30bae2b9456f896515c507e6077819b007a05d40fc81252b0e049c48a8ad9048a1c1c26881b915c90906122935b26720e4c15d4231807a08c40b3874c8463066cb8d890f0e99084610887210b6204920d1c2d7068e09140cd80ef2d36068c81b42278d3a2fb2111c19b007a05d41118c230e9a0e6401e4223833600f40ba85a515a9084e0cd870c82f730d453384f11881051602e8068823b024c04485e681a300947da406984860c3c034829117860e24b0c82f307860a1a034c395007a2aec34880f2803f01a4068801f0ba24f3c2ac81430aee05ea00fd3cf01a2156c2ac801f012602240a28443023a26840fbc38722b1047608e811f234505160bd80688273479484a873c81a3438403480d1121e024cafe801f023a468c0cd971b0096047c04481230f920e1c28181f72592479438d9154823b007c268933f11d5034600f95fd01a21be48d190e102120092068d0e12bfa007cb73850680d31d3492193cf00fe156c2ac882d00d2084c404407fa4860d22034c01f2d2e0eb200fd47b0c6a047406893cf00fe0a8c08f8aa7297a1744abe8069028a120400f96e10a16060ca13407f812601fc92195fd0096088c1a482ad02720c7c9f2808f0ba201a40d2953b064d088e0498223274a04e464b4223840e490c025808f0ba2050c0358577056605ee8f2882c80ff490c08e93cf0ab60d2403f947b0c6a012c09c808f0ba255f40348145090217ac0d24139a74a0cca03fd3cf0ab6034409c807e82b70094870411d81a212f426184c112ae4382068c0d103364382068c15b2d66012c003947b0c6a089c036818b005a16fc06880f102f604741118f2a81a3012c0684227800e5b2c21e91da82b7490cafe93cf0b8a056c2ad85552022089c17491a5234e4184150919e844f4f3c0ad855b069217143138093055a4e949f28c1121c1056eafe878d044e46a4310815b093e12847d2415ba35e46b43b8815a844f46948d08f9f095600948824221807a441210fc03d21c10516036814484331624a6242178a564eb497b848a84130aa4a1341ff8e9a0b4464b41fba2ea116c8b041f793b210c20f9c06b022a52c43a6947b0c66081cb0188091b62084c416409d80863a7a020c041007e02720f8cb370b0e2d020edc03d063d029e25180a6839b42dc0f841c189ee29a20d3d105073e00920cac0012425062ea3d8633295505ae00e86b280f71f643f681c1095601ea0b4d3eb24c20a4c33f892108de40f209cc555279d04568c2900b022a51ec9e785550ca6490c82f803f24f21c448bc41158e9a04349a08808821b490c085c04b03b5038608a86b280ff4f3c04d855e807b00f40fb80e1021a2eac03f86db021657b2086c07f0db6042c9f480e10612576a085c07f007a0bccaef80e102164f6c5d7410b80fe577c07082fd169d0386085810d00fe038418487d500790436aef807e8217)) (q (ReplayFast.packedGroup 6 0x67e00e87470bee10c419182b1032e40dc0b540bd829a0024049808901160e1c8b9811504fa02f42fb8db1086232d205ec387001202f48b9414d84161e341ed8cbd01262f1ca6e8009003a047c091838701fe4d04073819f22e60454326890f026242e455a8b3f11fa05320cfc78d07b632f47e8824f059e27a41a788f30c7a3fec0b596131261065e25a825b15f506360cb818c80c310545ee868b2e4e065c0308ac8832f10545648197033e07dc564419f97ba2b2420a818f032f12ec40b418faafa38320c6c4151592342c89f8b7280c3018425d8b72831348148fd853f205d04e62928340808301047eb40cda3ee468a05dc1f10b42273a034c0bb00d216b403480bb06b64dc205dc189017604e4066803104f5062609c80bb0a1504e605d80690666059a05dc139017619840c68068828313ac0dd40bb8d6601a40b38009028259d405d4141a6b2132c9a693a481770504034813902ce022c10586b30bda00241c583990c7618ccac99395268202ec1334141aab21aca09cd5b30d621a2c0c484cb00d2050400394e5123e1acc0f78e271272059cb3f85ed0116564c09c80bba67e091408d811f056202ea0c4c3e70d621a2c359814126b2034c00394e5123e59fc9b88189220a27040e0802e831305049648e27278a0cf20a0c6b30f061884359878326820f9a066c39500d301a41f380cd0282597401e93710c95050635980cd02821814310418784c606f20a0c06907cd033601e8069019a05020c2c06d0601040649d9110819b134408080692a9a311c365805d09a2005c33081850d52033477a8208819b198448f8b51019906160c48c4709a203d40d34069830a024c1c38127030e01a20c4c253070e1c12034c05d00d2082c26883730d3256bc0b8802f007a2aec5cf86e71731061e049959f2b82082ca7291cb05ee220412281a4830b529c0498179807a274a0b6ccb32c1a0b620b5c4d315b605b41cc816a82db5a6c2c1416b8b263f645f0802501262b6c62e8ccf02d62a441c382c9068e33d467586c109ba1eaa0b5c02518ba333c0b58cf52caa08c20b5c38106aa095c20f8c0d04da4f946754169834600f20a0c3e7220904ee13c8ada826f196490b41118d8224fa083c1c30931036e7478a5f1d2500be57395eb15ce2654017932d186d00be3838229005e322406d8c410c0230dc34d8c81020e03649d1885b10a20fbc2eb92d126ca125c628410789fe31ea06dc0db252e0e5c76840db86fa1cbca7a402f8e0e3b446fa873f2d360e648f2859b01b231ac2fb84ff2ab200bc63d955b1dce3b8c77485d51391036606c8ae7007a0e6476840d995ce163c63a85a52d36321a061d6f518a502b66358c6f0d3a312203ec1af00be051a019c22b018605aa017d341032e1882007cbab001e2e8427784ed14a20e1c5d6400f801e1c1c5d5803d0b9200bc5cf935311ee0f1cac08b9d10960dd2017c00f175600bc2f89740805f1c1c5d58bb1273e22b43f088a90fe622ac41d87b5005e2944007895d007a2e84369940109c64244101820501ba037c06d807d173a36ac1ea864f1ec22e6c18a8abb031e05441ab83530e4e092a017c00f0e0e2eac117803d070e2eb40178bb105e62e643608bd4805f17c4ba1400f8e0e2eac11785c91752180c0078a51070e2eb45d084ed125e22cc42e802f2c3e4dd2017c03d173e23dcb88837307060dd45ce87312ba5003e2ff80ff0c061c1c5d4819f175608bc01e85c917421b4c277800f0f1e1e543e187bb0f7e2e7c5d78bad0066237444a88990fc21fe4087802f038d00ce0cf803d08c611945d18391173632cc056803302f22aea056c0d901be495c5cc400f97562e8427780ff1752067c117803d0b923eb4918861d078a229c45488ad111e21dc3f08111021e037406d807d220a041c0568ba108ce14ac3b585c90d32003c2d7874f0f0d003e4ac8bab12ba04dc3e7800f1182222c28586db0d3e18ac2c3841c820f08bc30e88a910ee173c256874f0d321e1a056c45f095d02a6054818901261c7c99f8093070e1acc10f833b004102a6122933f11ea4d04049912102d20e9a026cfab050900b60f481dd0c4601340ee81d104ea079c00390b7005a01340ee81d104ea0ab409d8337020e02a4056822d2d06142c99a94c92bd20502026c13b03a20774026816d0436023a0b6c13b066e0ad4016413b805a041c08f8166805b041c0f3800703d207440ee804d030a061c14e813b0b7e00b413a933d02e205b42bf4187830e041c0c181e9267a142a0c3c1e9030e54ec7c04187830a07740e881e7000e07a4026839d208a05b485b818704ea5bec976933d1b09061608381e9030a05b41f4418581924cf40c1850a820f05b408381e7263d041e14581e7000e041c319863d1de9041e1458d5b051a041cb9781e7000e07a40e881dd009a0a543978185043a0a1ca05421d843a0a4c608827a830b001c0c2824c852b07740e8828d2e5e0a5417b81710afd0a561458d5b03ba074414681e7000e2094149c1e52baa0bd2146c39905175cbc3f24107820e1be20c3c1e7000e07749f58187050f08b40d04107ae5e041c3f242859d2e3d6c79b427baa9a44120d1c1a31d5109e66288a6918121bb462941d383a6427a0bac26b02e909ce135899c84af0e041534185841a061206bc64304ad010e02180d684d704548aa40298052) (q (ReplayFast.packedGroup 6 0x4ca1a85a101cd008e009838700c2008c01d801d01ce50d413883990b46030a01dc02300d2006c05a8162804700ec00e8061002602d41c392db1602018c01180cb0192014c04b807d02ea271c889407d80764b6c00e8b010046032c0648097016a018403180530036004c0548c1f184a3e3c03e85dd03420ec2054c0c90196007458080b50b9a0a744748bec812f0e1c017801d00c2004c0738271012e11dc59294230d3a0e1204bc0971849014e06480cb02320e1c017801d03d20b542e68c2500a6039c04bc69d1f1d014e00e8b01003602d41c3807d02ea014a03ec0b517d9008e05a8061007600745808063070e00bc96d823d00261344ac3816f2b3e03bc07580ed01e20f140e690b70b92008c08d8175044e0092011c07d012e04b40114097a6a62b646038235188901f66428c4e80c7073c4ad4053a1e6117c773403ba5b600741c3802f00a600ec031811b004a01ce34e918280c700ec1c3802f003a006c00984d121b2434ca1a806300e61ddc61a40738d3a129447b8c4480c7007401d90d901ce02d476d90d103ce5732030c291007a006c05a89d280a708f400980b51771008e61f802304662b92011c1110d7e5282010c0b5282a092200dc01b016a059c0108013004602d402995c10026140c07895870042006c1c6816102ce05140348373248605c4a278fff1f92502c49e8b071562018405d878707b60dea030c01309a20e1c34e81b90f2d014e010801b071a02d40b380692486004c281812124b618cc31a8053232605c4a278bc502da067c05d87710201014e0098023a6ba542a010c01b00d2004c05a8023004252bc2ac813e8047006c0a280b50491006e05a92430576004c3a683672c39004e05a84fd02ba062c009809700c60184029802324861c7c0058be527d6073c039828f0c6618f4217831909fe1554a62801a80e7004403989db0861018600980230026018cb4d809702ba05dc27e80b50e3e06bcb4b8c2d056e096403e891500c1018e04b801302ba13f405a80a901661c7c0d7969700c60adc12c81468167004c01140a9a486004c05a859880a7490c00984fd2d2e014a04bc01303e9008e1c386b303fe4d02009c0b502ce004a00dc195092a12ac8328f22802702a49ae84fd048a188c0098023070e062c00d8096804708941b181490ad5006e2aa8eef02c9004e12280a90c461cfc034815d09fa02d4009852b0eca006c01180b324860494506800b0226251c3808001241904960c580a90e8a10940bb837309a205c40d140b38046025e05a81ae8047057412284fd016a567c1b1401ba00616ec23e93470166079400d802304c1015e0008998802702a403484fd016a015c0b58097035e10bc72384310c6a4834009847f0001025e0b0822480af09140ae80b500ae03ac092405780ba02a427e80b500ae09143118161206e08940c04057815201a40c5815d09fa52bc217843102c218d4008809708fe015c2c041a3870e068c56d4057816a03fc3a8958d14b21e9c02b41a3804a00bc5e88201176d047e19c816a815305dc034803d01524d6408f91168317057412280b526710606a5881ae82fb02d4034802082bb057401e80b51f6a13f4b4b817102fa01a40ae8119048a05dc1c3818126b2032c064827113260b0c4b48f9d21c5060627e80b528263e6c224417d82ba057e05a871e82bb057405a90d5057213f4b4b81ae82bb02d40b34055831647040af815d00aa2b3c3a68181175e2ccc15c415d80d252bc2ad85590366068c5999075034e05f40ae41a38346015492182b4834f48148fe96cd23f5068e0d1961d034601a40b08787295e156c0d381b3803e03320d3cad113aa06ca0d1d4b10c41015611094af0ab6188402a41698af220b202ac05500d21be4882950502ce05a202ac05508621d34921855b159e2ebc0d382ba831747040af818b03460cec56741a3907252bc2ad81a3034f01ac48e960283470cfc19d8196833f2f1c3a2419785762eba0c5c15f067e0cec0c0c74d159e0acc5d7415f852208820a6d27b2405027e04f88212ac1048e016937e82370e1c08a864681af48a486b40bd8a56488c01e40a3814600f41c58395073200f40128069017a059c05a8ca2817b01a49bc8693245e5b9c6b28c1126660862051c02500d2028c0008ce4814701a405140b5812626b40498123070e20249bc882d02ee13f447a875f0d66047c48a80b5285e02e486c40b59012048c9bc88f5023e0e1c3598177017a06dc05a811b09a2243c17780d6817b1c1c0fc937903f220240919298816b02f40a68093135a02d41058387222e20240bb80b8817b082c0a6942f028a02f20a6c093135a02d408fc38701861694073c8e715b5035e0c080bda22e169413540b581265054105808b023e046c09183870012053405e8907033e039c05a815f031502d61c380bd120e0024091811b023e024c045820b282a05340cf80e70a06007412a808913d2065c1088323016a0c6c2ab8365226e0a9406b81a30596252a0d1c01d0126048c08d811f0116082ca0a8009029a02f4483819f0a06022412a819704220c6c1b294dd070e0a945928f99096a099458640d78c7a18fc06b82cf200e09420cbc387017a241c00481230236047c049808b041650540a6819f01ce007412a8197058a17c42b085b10636584c2b78b6c832f065c0b5802519c5) (ReplayFast.packedGroup 6 0xdc0049105070e156c31282e880b70e1c01782e9274a4e6a023c74d008d008e01b8022808f00ec00f918b008e513401d84e909e62d0a023c03721ad007e00480ba800f001c8a98069235a01fc023800722a601a48d6805b003e3c1c066913d0b9501fe0738fa300fe0bac0768fa280ff001c8a98069235a016e000815a800f056c003805b231e0334254809b1f45001e02d918f019a056c06a8fa3000e12448cd805f1459001e00381072021016e003837300fd001e0038099235a039c19b8fa321c202cc02d91a88167039c19b8fa3069a4fcc8c74007843e001c5ab4099800e52fcb3440078126039c1b980b9000e02648d683371f46007c8c780cd02b628ac24880b3233502661b980b9000e039c19b8fa3003e011e075918e800f0a4400f918f008e039c83180ef1f46001c8d680b70a560262003c29101de3e8c00f918f20c6197ca6a880f10ce014c00f918f008e0334073800721c20acc03580e12352142c30f80250a0e050c24881ad233503be00f80eda31e026c06640b986e6024c07380b9056601ac9f640b986e6024c87083a3003a030c1b9874d146202e2066c0cd003e2b148d140eb8952056a073c03721c10386070865b235d03862a0842700a652747d19669158a14748d1409b884e438401280d5094a026c8d440d5a35a014c00480e08137026cb3440cb80a61bca064c50300e9030e03a80c324860e1c08540c380a61bcc8e88d1c817700dc88240b580a61aca03bc0ff028101d637c805380ea014c03b838700d21d3427d851b01ee1f9203bc0690da202d403480750d9601dc26780f9070e1c2405a80bb00a601d4365807709f6599410a40bb80ea1b2c03b84cf01f22ddc1c380690e964374398828f0e12146a05ac0530d1606f2057c06903fd01d603a805380a601dcafe845480eb014c03b838700d257f440b802b016a140c94b81b5122201d403b8cb5004a01a440b83870352334c1fe8a2d0f0602bc35a40b5abfa01dc65a8025070e063cafe81b506fd014e03b8069038a014a057ccdf053e3e2a03bc38700d2146c0348077185a1b2c05a88050e7602bc7de8186816b490405d40af80d201dc9508c2c80ef02bc1c38017016a19dc03b92412d2e471436582af0d1a01a435a8663119a5c1205dc069057201b4225874d088e5954a5480f7121902ce25d818e815f02ec064806d01860e1c034973d01aa02cc9209697015e5a6cb2a926103be44dc8e280f527c20b1c9f697330fc902ce06580b281ab0e1c00b825d0555032e06486632a3e02d2064c0c300d21a1415d40c380d2030c06480cb24820ae2065d4ab2ea60612064c0c300d2014c920937b030a05c4b2a92dd17fd030e05d86f101860aac0c340c38e6e0e1c00b82e5037a1a34034873b238a03f205dc09300a502d603480fc816701a415940af8ada5a5c36582ab030e4a84b4b40a9acba4dc204bc0690689022e057812280fb197409b4037822a088c1c3802f001201f409380ff011600dc034811d121e3f1c833814d100e492490190a309ce5c2c48390c4806f01f401b808b870e00bc27984dd12ea4e94605403784e6002403e80a9006e11548ba8387005e002409381932bfa0c4a01bc129070e00bc004807d0d7a049c044808b012e48a40fd820b126e4c6c01b8729135200a204bc00900fa1af40938089012e30b42268914812f09cc1c3807d012d02a61398387001201f402a842708aa07ec0548097a74a025a054cc2d0e9a245204bc5a112e901f603e8009012e02a401e81fd2d2e03c40cd923f2aca1dea054c07d044609cc1c3802f03360024b6584552a86302ca5384dd2ce2015423c4097801201f49e88ce104460e1c017803d047a00740128b01065604ac08d81170d3a5a5c22b407d84460e1c017800900fa00740128b01023613a434e920280fb00f4044808b033600241c380d52d6601f44de94e50892115203ec387005e00942748223025200f40448317114a00241cf4063a9224f3c15d406183323c642a58ea48077002499f40238012192a010c21702d5006e02f81ae80272b6c0aa87068013008401d80230012006c00980b50e3e0cec03082a50aca43fa030c0130279014e034871e8043014c010806100d2006c02b805300d2008c48b874500262c92010c02300a601a448b87450046014c034878d002600840318ccd027d018e0be805280c3014c03480230f1a017c01d801b016a00f4770405382be00ee009803b0732325a01dc0131011008e1c3802f00a600ec0118223002642ec57e803d016a13441c386b3286a01845ec8b09010a3b9a030c03d00c1014e01d803d00461c1c0298bb115d6018c6228243288e50e2031caeb09a20e0447b85df18a9014e01d803d00461c1c268939f116621749d188ad1196018c61a870709a24e7c45688cb070e014c0174063870e00bc01e801309a2090ca238b2500a71a74374403ba866004c01d81cb070e16840ba403b80760e1c017403b8026008c02990bb00762bf461f84d100c31f04843840480a7008c01d805300c2004c57e84d100c601f462a85df0dd623dc3608c2502fe305203ec4d10046004c57e803b00a6018403185a11571018e38385e1079a0902030c38705c2004c57e84d116ea187445688cb0dd1014e01180610b42014a030c3870b422d12029c01309a20e1c8598ab7167a2154585403b870e)))) (q (q (ReplayFast.packedGroup 6 0x5ac008801907325a6c00180850132016c01d935f0dc2143a04dc0d3007a088406a9117005e1c1c61480d902d62b6c58a86df12a101b605e808e803305ac00c8ada806b18843c0813b0eba1e7c9ac80d30bee17240d880352af652bc1668fa902d62b6c9648018806b052c33f806d005e13a401a406d81a63f1c0c480a480331c1c0aa802500222bcc2ce80190136332403640f1806a4412077c91502fe029a06ac00122ad019e13680aa8093012403380ad803a2baa033c01d01020352024c0f101ea019c0778ef90b3601249968755003a33741bb8cc30e6202b488b8131029d02b600e932d0159019e0788399265a012400e80f900ce5a6c2c78d1e81f3008c08540f581e24cb4024801d165e03d41cc808900cf5a6c011932d19c603fc08a811b00ce078409c848a81eb00749968b2f00922b6c00084291dbd03c636880efa65a012400e8069222e02b42cd8aea81a3000448d40498eaa00740684035806a0122073c035021d00de01a8036815b00d405640e3806a04a2017c035005d037601a817481b300d409240d1806a048a067c0350239032e01a8118819300d413840c7806a041a061c0350c8d02fe01a82e8814f00d407c409f806a03d2047c03501e1022e01a9138810b00d4047407f806a01fa004c0350011006601a8d0e8003000488b80690111000600f810300022ccc22c8ee480033df482b80a7220a006450e880711060214081800101c644340449119054214c47fc952b0662433a042c01f010a3df201cc08900ba415c01c801f1efa44640448069222e489c93d808b101a231425c910d01c60cc488883a1219d00e600f808900d2445c82b8f7d22323fe407982a11162152c045910d101e00e407191108117000480790fc80a344643b98006803f00d4028801f08624cb406940898112022c04ac2590215022e04482590e9a42e44a981968113490c82b40858956444203bc035003d01162e99010806b011401a803d00eb03dc772405381ce0214044404f97ce01c2025c9ff025d00d601a92430096011415a807501a2268c065404b808a00d403a809f000244f40868fb4806b01141bc8075008a027c03b8053000200d4025801b094d012e03a80290116013c06781ae806b027c0008075008a00d415a404580a60254022809f019659543649259021a257c0258d5b01d6595c07780011781027e029810d222d02560e480c8805b00b406940778186014c03b90d502c501de06190d503ea000403a80c3006a0ae2006c1bf018e00341cd4071a2c201be77c8b3300e245d4037807722da01bc09080a703e901de24481f480e33be40f983ac80df3be4afe918280db1f0413b4049805e13dc024406580da1152008c52d15b616949ae8cd68017178496188a911ae1fcc4538841116613e43da83ed1f760ea40ce970d0ea6212405f87790e060194037807700e1000e001874d135a47940bc40038276000c00e874d0e8a01a48f28bc7012a17dc56d8029086206a400881eb001502564d6874d0276000c00e8adb005213ac0d48221012a002203bc0dd013d000e0c180d90102007409d873f0ed6034c03b800300fd01de0c1813d00ee26b4110413d803a04ec06980d901021cfc3b580038e9a01748f2832d00063ac476c83b31dd1025e6af85f702760f6c9eb855f248652643a28097178d043e268802f26c2216c3f180a5021d03660c1803d01b20c2c1cc969b0af904ee3a6874500d2245a09bc0530d5d02a605480da826301a4b824127881e036a086c0532dcd01ee02995b2807300e403d41099f920762083c10d007903fe0e9811481b702d4029801d01b6007c174800901a600947e381070b3e049a06dc0690e99031603480ab299201a405581d5248102ae1598023057102761898ff880df0fc406f806e8087010c06d84a31e2d010e06d849d1d25010601293ad02d500c604e8043008100a603480292dce02ac01480d303da4cf401840ab87be034a014c029018a274a014c0d303da00b402881d703c61e7492d855f0c6600a40628fb4805309bc055856d0ade00a407f403780fe04248e0401f803e00da045c01f0115042e00f810a825f007cb01412d803e5672095c01f036900c600f80308253007c09d4127803e091a092c01f02f5048e00f8ca88243007c175411d803e3592062c01f0189046e00f81428233007c19e4019803e0062052c01f0149045e00f8158819f007c0674115803e4fb2089c01f0ba1044600f83c0802f005c4ee410d803e2e2a083c01f20b1040600f8cde81ff005c16940fd803e27ca07cc01f182103de00f955a81eb007cada40f1803e54c2077c01724a103b600f95ac81d7007cabe40d3803e034a073c01f14a9038600f8a6c81ab007c53c40cd803e290a05dc01f14c102e600f8a84816f007c53e40b3803e29fa04dc01f1535026600f8a92811f007c54c4089803e291a03fc01f0a0d016e00f8a888093007c534403b803e2a5200bc017003f0e1c00f803b05d1004e009816a808f014c3584023808e008caa48049011e01b40868cb4808f0124011808f00da011c5998454808f008caa480c302624fe401195490186298c608404580a6517a01bd54d04250026004850a8047008c004803700b64412011c037008e01a402e8023279e415ca3d863b0a563dac049808905220dcc03f8ff9008a06dc097911e80ff) (q (ReplayFast.packedGroup 6 0x338c099402b9f66585c7c14011801a028c7f8400d801a01a40089116801b003419d800907320e5402d802780a200e2006c009001a01a479d800d00123aac148890b101a23141ca800900023bcc7728f3d07420a8479a8f2f0aaa01b2010c02902950036148801100023fe4867800d223100461cc839500b500362a581328003002412c8001004209640158009000200148c98069289e0cb40038773007a00e2000c00100124032000c02b000200d401e801e800300d40158001007a0222000c041006a009c015800904b20dcc034833100fa3d040ed803d24f217240009117101e1f6400684d111ee2e846278007232600447bf4041806a002412c832d004100d60158035003e029c0cd955701f900d612c800905760e6402d802b04b2002415d803506620e6400080411fb10036015800100d200bc03e8009215602747be800d03223b92020c001164a2b6c40a80451ff21cb47be403584b200246c0402b806a00ac148800902e24abc0d7402b852200aa01ac035000900ee00482590b3100d612c800905760e641ca805b13a500ce00489d28057002412c802192a6001200cc45f04b20024018906d04be203c433806112de01345e5801700be03044788e98802f010c7494009802e171c002802b084e00644178008803301e40fc8033067657f400c94b100b60044010403380de03bc044402b8b8e0014019882f005500ce01991e5002e044402d8cb48067171c0028017015601ac08a4009801202fc02a402b802e045400480648043135405040198226046c0d240178032005c2e38005005e0e5415691e500d2016c88b807700fe00449f280a10d3a038a00ec5a5013d0066075812d002e171c0028395055a01a400c80d5003a066c02580a6803b03547d48b8f019d005e04a85c7002e004405a812b000a4a5c017874d004205fc48a80a100e60072010c0b5014e00d401d80e2803b5bb42e3807900e2013c4b740178012036c03b802f01ae0c4c0c980168017009488b4005807a002c002802a801f13dc072400b803a002c1f0801101b6003c3c6400b802200bc013801d00160f1401e8ba117561b14383400b802204ecb0e4003804201043ee800300160f54b6d4003980e2b4c01980470022000c2d28cb8808f2d3c001c0330006011c00e85a115f1000e023802f07f602ec383800304fe3052023c04700670fec019404787f6014c01780470172030c65b8ca7046e4d7c27b885b15f21f8c040909100922dba029c011000602ca023c3c502763052019c02f000a302434e803480172b4c0058c1500660044607403392525cfa005c0470016303c11f8021008250ecb9f400b8e0e3014023802f001602cc0198ca080170f2c4b58967001602ea023c021105e0102010c2910082011c0418020808f00f405b800100820d4465a4041812600f45db800113a500ee87884a91ef900d605391168057032488b402780422e7c04180528043024c01e8ee4801706743d984f90bc2002a002c0db000a02d200bcadb002b00bc00a8ae5002202d4575869d222e0374417803c802b186400a80270042186406d8017153e2baa013c0cd002a08e456986c1060619c4056402181ba06ac96d4017803a005630c80cd09e206a406980091f8d002e00581510475004e18186c11052019c477400ba58622a43f982390016054c0134005815e0012008c03b0fd10016002813b00764de2002c005078a00ec00893590c4654ec107802b026e10bc0658ffb0e0e30e456f80e10102039a002c005002e243c311820d00760ceca9d807b005200842178431178e1d1c31b80150a4e02342bc80128043004401d80470081004e3a3800500763ad4014808b0025005e002833b065a005c1f08bc727be00d401d85c1004100d604280b1019d008656f85a518d9005e02e873f0732479401e80f71db23b8c7508ee909ae3ac2009c0d1023d0016002803b26b2004c00b93cf29220adc2b983e101a600f40688b1c802f005c009800500764d641f080d30ae62454402803502d6023c0684017802600141f08335178e0dac3a589148027001401d93590026034c0c693cf292201bc15b80f6802705ac009900b012252bc2464005800a1d1c3c2875700c600ec9ac83e101a6005c13e80a701a20082002c7850eb21d1c002810900f701fc0084005ad0a001200bc9e9002d0016368807b06da1e14002803b0e8e19fc03180e90502005c01d816b002201fc9ac86670046034c02340638076018a03dc7310e7600ec890404791e612ec0d7403b8bee011c311820d06d21e34008807f00760cec366855f00f61e143ab8017247621ec5a9407b8bee4d64023953b00760044311878d06761b3404b820f27be034c3b5863300f6021417a80d101c5021617a80a680f719d401c805b813e169406e403b802201fc2fb80472a76188c107820d0f0a1d745e387490da200ec02d80c70111016e921805b040e05a202dc9d70abd00ee2fb804727be2f1c1b489e90076005a023c0690bee004431181370da200ac107807f2666011c03d80c51dd500ee3118173041a0a2201ac7850a4203a2008c011003300940784011805e4d640088069024e06c400c84e9220a03ec05340198152034c9ca848480234d6406986210bee17240d880350f0e0f141ed83e10136004400c8fc7010e029200cc4e9005d00469ac8117004a) (ReplayFast.packedGroup 3 0x55c2cd8e20801b003488b4011a22e19640048029076a49e440787ed06760014000800904b2464c8678ff90a9604d40799516800b002c002400d80120cec01380328017002c12c80090575002e005800d07320e540349117003a0052005c06900160036008802d004200340348009003201345e5801b002d006600c8291001200344b785470505008622f8019803200b40084019804200340348009003200dc0d784bb00ad0086008802d001a01a46518019801a00948784011802200040104011801a01a414880190012003400880a31dbd00461488259001200340188269101e1fb400080110322033401581052196))) (q (ReplayFast.packedGroup 2 0x12003cb7b0046001a001c17f0005002616b80ec8003000482b40078002417a002ceb10003000412c80690012254c00240018076002c01e8011222e1964002800100120964867800d1ff200fc09a9279101e1fb400380d3003e06dc6e48ac2800f445c32c8ff9007e49e440787ed0002433c09a80071efa) (q (ReplayFast.packedGroup 1 0xc1cc805a8003000c02e80008007000c4d6805b0112001a001c9ad015609b448a8003005e002408084f70026037c3f182e3001e2ba2002c0f70126) (ReplayFast.packedGroup 0 0x4001839500ba00f4002400380b24a5c000c001007a01d404980018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35266 : (runProg 6 (evenMask 217) (s35266,get4 s35266 0) p35266).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6481 := (m.poolC false [27, 51] [30] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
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
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h44 h52 h76 h86 h88 h90 h100 h102 h108 h116 h122 h128
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35266 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3464,Z7099,(R u1 Z3 1)⟩,⟨(R u15 Z731 15),Z4628,(R Z7829 u122 122),(R u15 Z731 15)⟩,⟨Z1628,Z5309,Z1628,Z1628⟩,⟨Z2397,Z6442,Z2397,Z2397⟩⟩,⟨⟨(R u36 Z159 36),Z3688,(R Z7293 u88 88),(R u36 Z159 36)⟩,⟨Z952,Z4810,Z952,Z952⟩,⟨(R Z1922 u102 102),(R (R Z5412 u22 22) u86 86),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2706 49),(R (R (R Z6707 u52 52) u116 116) u122 122),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z356,Z4000,(R Z7546 u88 88),Z356⟩,⟨Z1191,(R Z4991 u76 76),Z1191,Z1191⟩,⟨Z2076,(R Z5806 u102 102),Z2076,Z2076⟩,⟨(R u49 Z2920 49),Z6832,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4282 u22 22) u86 86),(R Z7684 u122 122),(R u79 Z551 79)⟩,⟨Z1411,(R Z5163 u102 102),Z1411,Z1411⟩,⟨(R u44 (R u36 Z2244 36) 44),Z6130,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨Z3213,Z6960,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3524,(R Z7136 u122 122),(R u65 Z27 65)⟩,⟨(R u79 Z754 79),Z4684,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5349 u22 22) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2501 u108 108) u128 128),Z6494,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩⟩,⟨⟨(R u1 Z201 1),Z3747,Z7375,(R u1 Z201 1)⟩,⟨Z982,Z4890,Z982,Z982⟩,⟨Z1939,(R Z5477 u102 102),Z1939,Z1939⟩,⟨(R Z2776 u22 22),(R Z6734 u88 88),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨Z394,(R Z4076 u76 76),(R (R Z7575 u52 52) u116 116),Z394⟩,⟨(R u90 Z1264 90),(R Z5029 u76 76),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2130,Z5848,Z2130,Z2130⟩,⟨Z3018,(R (R Z6860 u52 52) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4307 u22 22) u86 86),Z7714,(R u15 Z634 15)⟩,⟨Z1452,(R (R (R Z5199 u22 22) u86 86) u102 102),Z1452,Z1452⟩,⟨(R u44 (R u36 Z2260 36) 44),Z6194,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨(R u127 Z3254 127),Z6986,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3589,(R (R (R Z7171 u52 52) u116 116) u122 122),(R u1 Z44 1)⟩,⟨(R u79 Z788 79),(R Z4733 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1791,(R (R Z5370 u22 22) u86 86),Z1791,Z1791⟩,⟨(R u113 Z2532 113),(R (R Z6559 u52 52) u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨Z256,Z3816,(R (R Z7458 u52 52) u116 116),Z256⟩,⟨(R Z1045 u22 22),(R Z4926 u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2009,(R Z5618 u102 102),Z2009,Z2009⟩,⟨(R u63 Z2815 63),(R Z6763 u122 122),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4120 u76 76),(R (R Z7615 u52 52) u116 116),(R u65 Z441 65)⟩,⟨(R (R u90 Z1336 90) u122 122),(R Z5053 u76 76),(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨(R u44 Z2147 44),Z5985,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u44 Z3083 44),Z6884,(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨Z689,Z4448,(R (R Z7751 u52 52) u116 116),Z689⟩,⟨Z1497,Z5239,Z1497,Z1497⟩,⟨Z2343,Z6326,Z2343,Z2343⟩,⟨(R u63 Z3273 63),Z7014,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3632,Z7241,(R u1 Z101 1)⟩,⟨(R Z888 u26 26),(R (R Z4784 u22 22) u86 86),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u44 (R u36 Z1836 36) 44),(R (R Z5395 u22 22) u86 86),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u113 Z2573 113),(R (R Z6642 u52 52) u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3866,(R (R (R Z7519 u52 52) u88 88) u116 116),(R u15 Z309 15)⟩,⟨Z1150,(R (R (R Z4946 u22 22) u76 76) u86 86),Z1150,Z1150⟩,⟨Z2038,Z5741,Z2038,Z2038⟩,⟨Z2874,(R Z6797 u88 88),Z2874,Z2874⟩⟩,⟨⟨(R Z485 u26 26),Z4210,(R (R Z7649 u52 52) u116 116),(R Z485 u26 26)⟩,⟨Z1375,(R (R Z5083 u22 22) u86 86),Z1375,Z1375⟩,⟨(R (R Z2186 u108 108) u122 122),Z6062,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u127 Z3163 127),(R Z6916 u122 122),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z710,Z4534,(R (R Z7791 u52 52) u116 116),Z710⟩,⟨(R u90 Z1539 90),(R Z5278 u102 102),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2364,(R Z6379 u88 88),Z2364,Z2364⟩,⟨Z3395,(R (R Z7065 u52 52) u116 116),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3489,Z7114,(R u1 Z8 1)⟩,⟨(R u15 Z741 15),Z4638,(R (R Z7837 u52 52) u116 116),(R u15 Z741 15)⟩,⟨Z1644,(R (R (R Z5318 u22 22) u86 86) u102 102),Z1644,Z1644⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6455,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩⟩,⟨⟨Z173,Z3704,(R Z7309 u88 88),Z173⟩,⟨Z965,(R Z4840 u102 102),Z965,Z965⟩,⟨Z1927,(R (R Z5416 u22 22) u86 86),Z1927,Z1927⟩,⟨(R u113 Z2731 113),Z6716,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z369,Z4034,(R (R Z7551 u88 88) u122 122),Z369⟩,⟨Z1201,(R Z5008 u76 76),Z1201,Z1201⟩,⟨(R Z2080 u102 102),(R Z5811 u102 102),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u113 Z2953 113),Z6837,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4290 u22 22) u86 86),Z7689,(R Z562 u76 76)⟩,⟨(R u90 Z1421 90),Z5182,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u44 Z2248 44),Z6138,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R (R Z3226 u122 122) u128 128),Z6971,(R (R Z3226 u122 122) u128 128),(R (R Z3226 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3542,Z7150,(R u65 Z31 65)⟩,⟨(R u15 Z759 15),Z4696,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u36 Z1723 36),(R (R (R Z5354 u22 22) u86 86) u102 102),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u49 Z2510 49),Z6518,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3759,(R (R Z7392 u52 52) u116 116),(R u65 Z221 65)⟩,⟨Z998,(R (R (R Z4905 u22 22) u76 76) u86 86),Z998,Z998⟩,⟨Z1943,Z5484,Z1943,Z1943⟩,⟨Z2781,Z6744,Z2781,Z2781⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4088 u76 76) u102 102),Z7591,(R Z403 u88 88)⟩,⟨Z1280,(R Z5037 u76 76),Z1280,Z1280⟩,⟨Z2135,Z5858,Z2135,Z2135⟩,⟨(R u63 Z3037 63),(R (R Z6866 u52 52) u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4336 u102 102),(R (R Z7727 u52 52) u116 116),(R u79 Z648 79)⟩,⟨Z1470,(R (R Z5203 u22 22) u86 86),Z1470,Z1470⟩,⟨Z2295,Z6219,Z2295,Z2295⟩,⟨(R u127 Z3259 127),Z6994,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3596,(R Z7187 u122 122),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4746 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1814 u100 100),(R (R (R Z5383 u22 22) u86 86) u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2536 113),Z6574,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z275,Z3828,(R Z7490 u88 88),Z275⟩,⟨Z1064,(R Z4931 u76 76),Z1064,Z1064⟩,⟨Z2025,Z5700,Z2025,Z2025⟩,⟨(R u127 Z2837 127),(R Z6779 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4158,(R Z7629 u122 122),(R u65 Z450 65)⟩,⟨(R (R u90 Z1340 90) u122 122),Z5058,(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,⟨(R u44 Z2151 44),Z6007,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),Z6889,(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z694,Z4466,Z7757,Z694⟩,⟨Z1504,Z5247,Z1504,Z1504⟩,⟨Z2348,Z6342,Z2348,Z2348⟩,⟨Z3319,Z7020,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3641,Z7249,(R u65 Z116 65)⟩,⟨(R u90 Z910 90),(R (R (R Z4790 u22 22) u86 86) u102 102),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1892,(R (R Z5399 u22 22) u86 86),Z1892,Z1892⟩,⟨Z2594,Z6659,Z2594,Z2594⟩⟩,⟨⟨(R u15 Z320 15),Z3878,(R Z7523 u88 88),(R u15 Z320 15)⟩,⟨Z1168,(R (R (R Z4950 u22 22) u76 76) u86 86),Z1168,Z1168⟩,⟨(R u36 Z2042 36),Z5752,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R Z2882 u52 52),(R (R Z6805 u88 88) u122 122),(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z4254 u22 22) u86 86),Z7658,(R u90 Z502 90)⟩,⟨Z1388,(R (R Z5087 u22 22) u86 86),Z1388,Z1388⟩,⟨(R u44 Z2191 44),(R (R Z6090 u52 52) u116 116),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3175,(R Z6932 u88 88),Z3175,Z3175⟩⟩,⟨⟨Z715,Z4548,Z7799,Z715⟩,⟨Z1553,(R Z5283 u102 102),Z1553,Z1553⟩,⟨Z2371,(R Z6394 u88 88),Z2371,Z2371⟩,⟨Z3413,Z7076,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3496,(R (R Z7125 u52 52) u116 116),(R u65 Z19 65)⟩,⟨(R u79 Z745 79),Z4648,(R Z7842 u122 122),(R u79 Z745 79)⟩,⟨(R (R Z1656 u88 88) u128 128),(R (R Z5324 u22 22) u86 86),(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6470,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩⟩,⟨⟨(R Z190 u100 100),Z3735,Z7321,(R Z190 u100 100)⟩,⟨Z970,(R Z4869 u102 102),Z970,Z970⟩,⟨Z1931,Z5439,Z1931,Z1931⟩,⟨(R u113 Z2739 113),Z6723,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z377,(R Z4052 u76 76),(R (R (R Z7561 u52 52) u88 88) u116 116),Z377⟩,⟨(R Z1205 u22 22),(R (R Z5021 u76 76) u102 102),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2104,(R Z5815 u102 102),Z2104,Z2104⟩,⟨(R Z2961 u122 122),Z6842,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4298 u22 22) u86 86),Z7695,(R u44 Z580 44)⟩,⟨Z1427,Z5189,Z1427,Z1427⟩,⟨(R u44 Z2252 44),Z6155,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3234 63),Z6975,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3553,(R Z7157 u122 122),(R u1 Z36 1)⟩,⟨(R u15 Z763 15),Z4710,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5361 u22 22) u86 86),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2524 49),Z6526,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3763,(R (R (R Z7408 u52 52) u88 88) u116 116),(R u65 Z232 65)⟩,⟨(R Z1017 u88 88),(R Z4915 u76 76),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z1977,Z5497,Z1977,Z1977⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6750 u88 88),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4098 u76 76),Z7597,(R u1 Z408 1)⟩,⟨(R u90 Z1317 90),(R Z5043 u76 76),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u44 Z2139 44),Z5865,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u127 Z3051 127),Z6872,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4356,Z7733,(R u79 Z659 79)⟩,⟨Z1481,(R (R Z5207 u22 22) u86 86),Z1481,Z1481⟩,⟨Z2319,(R Z6230 u122 122),Z2319,Z2319⟩,⟨(R u63 Z3265 63),Z6999,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3613,(R Z7204 u88 88),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4768 u22 22) u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u44 (R u36 Z1820 36) 44),(R (R (R Z5387 u22 22) u86 86) u102 102),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u113 Z2540 113),(R (R Z6591 u52 52) u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3832,(R Z7501 u88 88),(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1072 u86 86),(R Z4936 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2030,(R Z5719 u102 102),Z2030,Z2030⟩,⟨(R u127 Z2847 127),Z6786,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z460,Z4172,Z7639,Z460⟩,⟨Z1356,Z5070,Z1356,Z1356⟩,⟨Z2155,Z6023,Z2155,Z2155⟩,⟨(R u63 Z3127 63),Z6897,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z702,Z4498,(R Z7765 u122 122),Z702⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5259 u102 102),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2353,(R Z6358 u88 88),Z2353,Z2353⟩,⟨Z3327,Z7032,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3661,(R (R Z7262 u52 52) u116 116),(R u65 Z127 65)⟩,⟨Z926,(R (R Z4794 u22 22) u86 86),Z926,Z926⟩,⟨Z1897,(R (R Z5403 u22 22) u86 86),Z1897,Z1897⟩,⟨(R u113 Z2633 113),(R (R Z6690 u52 52) u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3882,(R (R (R Z7528 u52 52) u88 88) u116 116),(R u79 Z335 79)⟩,⟨(R Z1177 u88 88),(R Z4960 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2046,(R Z5796 u102 102),Z2046,Z2046⟩,⟨Z2888,Z6814,Z2888,Z2888⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4266 u22 22) u86 86),(R Z7666 u122 122),(R Z507 u76 76)⟩,⟨Z1393,Z5126,Z1393,Z1393⟩,⟨Z2231,Z6103,Z2231,Z2231⟩,⟨Z3194,(R Z6947 u88 88),Z3194,Z3194⟩⟩,⟨⟨Z719,(R Z4600 u102 102),Z7806,Z719⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5292,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2380,Z6410,Z2380,Z2380⟩,⟨Z3451,(R Z7085 u88 88),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3510,Z7131,(R u65 Z23 65)⟩,⟨(R u79 Z749 79),Z4668,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5341 u22 22) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2454,(R (R Z6482 u52 52) u116 116),Z2454,Z2454⟩⟩,⟨⟨Z194,Z3741,(R (R Z7350 u52 52) u116 116),Z194⟩,⟨Z975,(R Z4873 u102 102),Z975,Z975⟩,⟨Z1935,Z5460,Z1935,Z1935⟩,⟨Z2753,(R (R Z6728 u52 52) u116 116),Z2753,Z2753⟩⟩,⟨⟨Z383,(R Z4064 u76 76),(R (R (R (R Z7565 u52 52) u88 88) u116 116) u122 122),Z383⟩,⟨(R Z1256 u26 26),(R (R Z5025 u76 76) u102 102),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2112,Z5832,Z2112,Z2112⟩,⟨(R Z2988 u26 26),(R Z6847 u122 122),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4303 u22 22) u86 86),Z7708,(R u15 Z619 15)⟩,⟨(R u90 Z1435 90),(R (R Z5193 u22 22) u86 86),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u44 (R u36 Z2256 36) 44),(R Z6166 u122 122),(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨(R u63 Z3241 63),Z6982,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3572,(R (R Z7167 u52 52) u116 116),(R u1 Z40 1)⟩,⟨(R u15 Z767 15),Z4718,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u36 Z1770 36),(R (R Z5366 u22 22) u86 86),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2528 113),Z6547,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3774,(R (R Z7441 u52 52) u116 116),(R u65 Z239 65)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z4920 u76 76),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2002,Z5508,Z2002,Z2002⟩,⟨Z2806,Z6758,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z426 1),(R Z4108 u76 76),Z7608,(R u1 Z426 1)⟩,⟨(R u90 Z1325 90),(R Z5047 u76 76),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2143,(R Z5974 u88 88),Z2143,Z2143⟩,⟨(R u127 Z3062 127),(R Z6880 u122 122),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z676,Z4426,Z7742,Z676⟩,⟨Z1493,Z5218,Z1493,Z1493⟩,⟨Z2329,Z6298,Z2329,Z2329⟩,⟨(R u63 Z3269 63),Z7009,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z87,Z3617,Z7217,Z87⟩,⟨Z864,Z4777,Z864,Z864⟩,⟨(R u44 (R u36 Z1827 36) 44),(R (R Z5391 u22 22) u86 86),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u49 Z2548 49),Z6615,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z300,Z3848,(R Z7510 u88 88),Z300⟩,⟨Z1130,(R (R (R Z4941 u22 22) u76 76) u86 86),Z1130,Z1130⟩,⟨Z2034,(R Z5724 u102 102),Z2034,Z2034⟩,⟨Z2855,(R Z6793 u88 88),Z2855,Z2855⟩⟩,⟨⟨Z481,(R (R Z4189 u22 22) u86 86),Z7644,Z481⟩,⟨Z1366,(R (R Z5077 u22 22) u86 86),Z1366,Z1366⟩,⟨Z2171,Z6050,Z2171,Z2171⟩,⟨(R u127 Z3152 127),Z6907,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z706,(R Z4518 u102 102),(R (R Z7773 u52 52) u116 116),Z706⟩,⟨(R u90 Z1532 90),Z5264,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2359,(R Z6370 u88 88),Z2359,Z2359⟩,⟨Z3378,Z7047,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z141,Z3680,(R Z7282 u122 122),Z141⟩,⟨Z948,(R (R Z4798 u22 22) u86 86),Z948,Z948⟩,⟨Z1917,(R (R Z5408 u22 22) u86 86),Z1917,Z1917⟩,⟨(R Z2645 u116 116),(R Z6698 u122 122),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u79 Z344 79),(R Z3976 u76 76),(R Z7539 u88 88),(R u79 Z344 79)⟩,⟨Z1187,(R Z4965 u76 76),Z1187,Z1187⟩,⟨Z2050,(R Z5801 u102 102),Z2050,Z2050⟩,⟨(R (R (R Z2911 u88 88) u116 116) u128 128),(R (R Z6826 u52 52) u116 116),(R (R (R Z2911 u88 88) u116 116) u128 128),(R (R (R Z2911 u88 88) u116 116) u128 128)⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4277 u22 22) u86 86) u102 102),(R (R Z7675 u52 52) u116 116),(R u15 Z518 15)⟩,⟨Z1401,Z5145,Z1401,Z1401⟩,⟨(R Z2238 u108 108),Z6118,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3200,(R Z6952 u88 88),Z3200,Z3200⟩⟩,⟨⟨Z723,(R Z4616 u102 102),(R (R (R Z7816 u52 52) u116 116) u122 122),Z723⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5299,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2387,Z6422,Z2387,Z2387⟩,⟨Z3458,(R (R (R Z7092 u52 52) u88 88) u116 116),Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3465,Z7100,(R u1 Z4 1)⟩,⟨(R u15 Z732 15),Z4630,(R (R Z7830 u52 52) u116 116),(R u15 Z732 15)⟩,⟨Z1629,(R (R Z5314 u22 22) u86 86),Z1629,Z1629⟩,⟨(R Z2398 u102 102),(R Z6446 u122 122),(R Z2398 u102 102),(R Z2398 u102 102)⟩⟩,⟨⟨(R u36 Z160 36),Z3697,Z7296,(R u36 Z160 36)⟩,⟨Z960,Z4811,Z960,Z960⟩,⟨Z1923,(R (R Z5413 u22 22) u86 86),Z1923,Z1923⟩,⟨(R u49 Z2707 49),(R Z6710 u122 122),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z359,Z4018,(R Z7548 u88 88),Z359⟩,⟨Z1192,(R Z5001 u76 76),Z1192,Z1192⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z5807 u102 102),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u49 Z2921 49),Z6833,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4284 u22 22) u86 86),(R (R Z7685 u52 52) u116 116),(R u79 Z555 79)⟩,⟨Z1412,Z5176,Z1412,Z1412⟩,⟨(R u44 Z2245 44),Z6131,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3223,Z6961,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3525,(R (R Z7142 u52 52) u116 116),(R u65 Z28 65)⟩,⟨(R u79 Z755 79),Z4686,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5350 u22 22) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2503 u108 108) u128 128),Z6495,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩⟩,⟨⟨(R u1 Z206 1),Z3749,(R (R Z7380 u52 52) u116 116),(R u1 Z206 1)⟩,⟨Z984,Z4891,Z984,Z984⟩,⟨Z1940,(R Z5478 u102 102),Z1940,Z1940⟩,⟨(R Z2777 u22 22),Z6737,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨Z397,(R Z4078 u76 76),(R (R Z7585 u52 52) u116 116),Z397⟩,⟨(R u90 Z1265 90),(R Z5031 u76 76),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2131,Z5850,Z2131,Z2131⟩,⟨(R u63 Z3024 63),Z6861,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4308 u22 22) u86 86),(R (R Z7715 u52 52) u116 116),(R u79 Z645 79)⟩,⟨Z1456,(R (R Z5200 u22 22) u86 86),Z1456,Z1456⟩,⟨(R u44 Z2261 44),Z6195,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3256 127),(R (R Z6989 u52 52) u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3591,(R Z7174 u88 88),(R u1 Z45 1)⟩,⟨(R u79 Z792 79),(R (R (R Z4735 u22 22) u76 76) u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1808,(R (R Z5371 u22 22) u86 86),Z1808,Z1808⟩,⟨(R u113 Z2533 113),Z6562,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨Z262,Z3817,Z7459,Z262⟩,⟨(R Z1046 u22 22),(R (R Z4928 u76 76) u102 102),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2013,Z5637,Z2013,Z2013⟩,⟨(R u63 Z2824 63),(R (R Z6776 u52 52) u116 116),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4126 u22 22) u86 86),(R (R Z7620 u52 52) u116 116),(R u65 Z446 65)⟩,⟨(R (R u90 Z1337 90) u122 122),(R Z5054 u76 76),(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨(R u44 Z2148 44),Z5986,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u44 Z3087 44),Z6886,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z690,Z4454,Z7752,Z690⟩,⟨Z1499,Z5243,Z1499,Z1499⟩,⟨Z2344,Z6327,Z2344,Z2344⟩,⟨(R u63 Z3274 63),(R Z7015 u122 122),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3635,(R (R Z7245 u52 52) u116 116),(R u1 Z104 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z4786 u22 22) u86 86),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1871,(R (R Z5396 u22 22) u86 86),Z1871,Z1871⟩,⟨(R u113 Z2574 113),(R (R Z6643 u52 52) u116 116),(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3868,(R Z7520 u88 88),(R u15 Z315 15)⟩,⟨Z1154,(R (R (R Z4947 u22 22) u76 76) u86 86),Z1154,Z1154⟩,⟨Z2039,Z5747,Z2039,Z2039⟩,⟨Z2875,(R Z6802 u88 88),Z2875,Z2875⟩⟩,⟨⟨(R u90 Z491 90),Z4238,Z7650,(R u90 Z491 90)⟩,⟨Z1376,(R (R Z5084 u22 22) u86 86),Z1376,Z1376⟩,⟨(R Z2187 u122 122),Z6063,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u127 Z3164 127),Z6921,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z711,Z4538,Z7792,Z711⟩,⟨Z1542,(R Z5279 u102 102),Z1542,Z1542⟩,⟨Z2367,(R Z6386 u88 88),Z2367,Z2367⟩,⟨Z3397,Z7072,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3491,(R (R Z7115 u52 52) u116 116),(R u1 Z9 1)⟩,⟨(R u79 Z742 79),Z4640,(R Z7839 u122 122),(R u79 Z742 79)⟩,⟨(R Z1653 u88 88),(R (R Z5319 u22 22) u86 86),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6458,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨Z179,Z3706,(R Z7313 u88 88),Z179⟩,⟨Z966,Z4855,Z966,Z966⟩,⟨Z1928,(R (R Z5417 u22 22) u86 86),Z1928,Z1928⟩,⟨(R u113 Z2732 113),(R Z6717 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z372,Z4036,(R Z7553 u88 88),Z372⟩,⟨Z1202,(R Z5009 u76 76),Z1202,Z1202⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z5812 u102 102),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u113 Z2955 113),(R Z6838 u122 122),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z567,(R (R Z4292 u22 22) u86 86),Z7691,Z567⟩,⟨(R u90 Z1422 90),Z5183,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u44 Z2249 44),Z6139,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R Z3227 u128 128),Z6972,(R Z3227 u128 128),(R Z3227 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3545,Z7152,(R u65 Z32 65)⟩,⟨(R u15 Z760 15),Z4704,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1737,(R (R Z5356 u22 22) u86 86),Z1737,Z1737⟩,⟨(R u49 Z2511 49),(R (R Z6521 u52 52) u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3760,(R (R Z7395 u52 52) u116 116),(R u65 Z225 65)⟩,⟨Z999,(R Z4909 u76 76),Z999,Z999⟩,⟨Z1944,Z5492,Z1944,Z1944⟩,⟨Z2790,(R (R Z6745 u52 52) u116 116),Z2790,Z2790⟩⟩,⟨⟨(R Z404 u88 88),(R Z4092 u76 76),(R (R Z7594 u52 52) u116 116),(R Z404 u88 88)⟩,⟨Z1287,(R Z5038 u76 76),Z1287,Z1287⟩,⟨Z2136,Z5859,Z2136,Z2136⟩,⟨(R u127 Z3045 127),Z6867,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4340,Z7728,(R u79 Z656 79)⟩,⟨Z1471,(R (R Z5204 u22 22) u86 86),Z1471,Z1471⟩,⟨Z2300,(R (R Z6221 u52 52) u116 116),Z2300,Z2300⟩,⟨(R u127 Z3260 127),Z6995,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3598,(R Z7188 u88 88),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4748 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1815 u100 100),(R (R (R Z5384 u22 22) u86 86) u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2537 113),Z6579,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z284,Z3829,(R Z7491 u88 88),Z284⟩,⟨Z1069,(R Z4933 u76 76),Z1069,Z1069⟩,⟨Z2027,Z5706,Z2027,Z2027⟩,⟨(R u127 Z2840 127),Z6782,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4160,(R (R Z7630 u52 52) u116 116),(R u65 Z452 65)⟩,⟨Z1341,Z5061,Z1341,Z1341⟩,⟨(R u44 Z2152 44),Z6015,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R (R (R Z3122 u108 108) u116 116) u128 128),Z6891,(R (R (R Z3122 u108 108) u116 116) u128 128),(R (R (R Z3122 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z695,Z4470,(R Z7758 u122 122),Z695⟩,⟨Z1510,Z5251,Z1510,Z1510⟩,⟨Z2350,(R Z6346 u122 122),Z2350,Z2350⟩,⟨Z3323,(R (R Z7024 u52 52) u116 116),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3642,(R (R Z7254 u52 52) u116 116),(R u65 Z117 65)⟩,⟨(R Z913 u86 86),(R (R Z4791 u22 22) u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1893,(R (R Z5400 u22 22) u86 86),Z1893,Z1893⟩,⟨(R u49 Z2607 49),(R (R Z6662 u52 52) u116 116),(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3879,(R Z7524 u88 88),(R u79 Z328 79)⟩,⟨Z1171,(R (R (R Z4951 u22 22) u76 76) u86 86),Z1171,Z1171⟩,⟨(R u36 Z2043 36),(R Z5789 u102 102),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨Z2883,Z6809,Z2883,Z2883⟩⟩,⟨⟨Z503,(R (R Z4255 u22 22) u86 86),Z7663,Z503⟩,⟨Z1389,Z5091,Z1389,Z1389⟩,⟨(R u44 Z2193 44),(R (R Z6091 u52 52) u116 116),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3177,Z6936,Z3177,Z3177⟩⟩,⟨⟨Z716,Z4550,(R (R Z7800 u52 52) u116 116),Z716⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5284 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2375,(R (R Z6398 u88 88) u122 122),Z2375,Z2375⟩,⟨Z3417,Z7078,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3498,Z7128,(R u65 Z20 65)⟩,⟨(R u79 Z746 79),Z4652,(R (R Z7849 u52 52) u116 116),(R u79 Z746 79)⟩,⟨(R (R Z1657 u88 88) u128 128),(R (R Z5325 u22 22) u86 86),(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6471,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3737,Z7339,(R (R Z191 u76 76) u100 100)⟩,⟨Z971,(R Z4870 u102 102),Z971,Z971⟩,⟨Z1932,Z5442,Z1932,Z1932⟩,⟨(R u113 Z2743 113),Z6724,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z378,(R (R (R Z4058 u22 22) u76 76) u86 86),(R Z7562 u88 88),Z378⟩,⟨(R Z1206 u22 22),(R (R Z5022 u76 76) u102 102),(R Z1206 u22 22),(R Z1206 u22 22)⟩,⟨Z2107,Z5818,Z2107,Z2107⟩,⟨Z2966,Z6844,Z2966,Z2966⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z4300 u22 22) u86 86),Z7697,(R u44 Z581 44)⟩,⟨Z1429,Z5190,Z1429,Z1429⟩,⟨(R u44 (R u36 Z2253 36) 44),(R (R Z6158 u52 52) u116 116),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨(R u63 Z3235 63),Z6978,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3557,Z7159,(R u1 Z37 1)⟩,⟨(R u15 Z764 15),Z4712,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5362 u22 22) u86 86),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2525 113),(R Z6530 u122 122),(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3764,Z7412,(R u65 Z233 65)⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z4916 u76 76),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z1998,Z5503,Z1998,Z1998⟩,⟨(R (R Z2803 u86 86) u102 102),Z6754,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4100 u76 76),Z7599,(R u1 Z411 1)⟩,⟨(R u90 Z1319 90),(R Z5044 u76 76),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u44 Z2140 44),Z5869,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z3056 127),(R Z6873 u122 122),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4364,(R (R Z7738 u52 52) u116 116),(R u79 Z660 79)⟩,⟨Z1482,Z5209,Z1482,Z1482⟩,⟨Z2326,Z6271,Z2326,Z2326⟩,⟨(R u63 Z3266 63),(R Z7000 u122 122),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3614,(R Z7208 u88 88),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4769,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1822 36),(R (R (R Z5388 u22 22) u86 86) u102 102),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2541,(R Z6598 u122 122),Z2541,Z2541⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3842,(R Z7502 u88 88),(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1074 u86 86),(R (R (R Z4937 u22 22) u76 76) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u36 Z2031 36),(R Z5721 u102 102),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u127 Z2849 127),(R (R Z6790 u52 52) u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z470,Z4176,(R (R Z7640 u52 52) u116 116),Z470⟩,⟨Z1362,Z5072,Z1362,Z1362⟩,⟨Z2156,(R Z6026 u122 122),Z2156,Z2156⟩,⟨(R u63 Z3128 63),(R (R Z6898 u52 52) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z703,Z4500,(R (R Z7766 u52 52) u116 116),Z703⟩,⟨(R (R Z1526 u22 22) u26 26),Z5260,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨Z2356,(R Z6359 u88 88),Z2356,Z2356⟩,⟨Z3340,(R (R Z7034 u52 52) u116 116),Z3340,Z3340⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3665,(R (R Z7269 u52 52) u116 116),(R u65 Z128 65)⟩,⟨Z934,(R (R Z4795 u22 22) u86 86),Z934,Z934⟩,⟨Z1911,(R (R Z5404 u22 22) u86 86),Z1911,Z1911⟩,⟨(R u113 Z2634 113),(R (R Z6691 u52 52) u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3883,(R Z7529 u88 88),(R u79 Z340 79)⟩,⟨(R Z1179 u88 88),(R Z4962 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u36 Z2047 36),(R Z5798 u102 102),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R (R (R Z2907 u88 88) u116 116) u128 128),(R (R Z6815 u52 52) u116 116),(R (R (R Z2907 u88 88) u116 116) u128 128),(R (R (R Z2907 u88 88) u116 116) u128 128)⟩⟩,⟨⟨Z512,(R (R Z4268 u22 22) u86 86),Z7669,Z512⟩,⟨Z1394,Z5136,Z1394,Z1394⟩,⟨Z2235,Z6107,Z2235,Z2235⟩,⟨Z3195,(R Z6948 u88 88),Z3195,Z3195⟩⟩,⟨⟨Z720,(R Z4604 u102 102),(R (R Z7812 u52 52) u116 116),Z720⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5294,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2381,Z6411,Z2381,Z2381⟩,⟨Z3452,(R Z7088 u88 88),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3517,Z7133,(R u65 Z24 65)⟩,⟨(R u79 Z750 79),Z4676,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5343 u22 22) u86 86) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u44 Z2465 44),(R (R Z6483 u52 52) u116 116),(R u44 Z2465 44),(R u44 Z2465 44)⟩⟩,⟨⟨(R u1 Z195 1),Z3742,(R (R Z7359 u52 52) u116 116),(R u1 Z195 1)⟩,⟨Z976,(R Z4874 u102 102),Z976,Z976⟩,⟨Z1936,Z5461,Z1936,Z1936⟩,⟨Z2755,Z6729,Z2755,Z2755⟩⟩,⟨⟨Z386,(R Z4070 u76 76),(R (R Z7566 u88 88) u122 122),Z386⟩,⟨(R Z1259 u26 26),(R (R Z5026 u76 76) u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2113,Z5839,Z2113,Z2113⟩,⟨(R Z2989 u26 26),(R (R Z6853 u52 52) u116 116),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4304 u22 22) u86 86),(R (R Z7709 u52 52) u116 116),(R u15 Z620 15)⟩,⟨Z1438,(R (R Z5195 u22 22) u86 86),Z1438,Z1438⟩,⟨(R u44 (R u36 Z2257 36) 44),Z6175,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨(R u63 Z3244 63),Z6983,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3575,Z7168,(R u1 Z41 1)⟩,⟨(R u15 Z768 15),Z4724,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u36 Z1771 36),(R (R Z5367 u22 22) u86 86),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2529 113),Z6555,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨Z244,Z3810,Z7445,Z244⟩,⟨(R (R Z1022 u88 88) u116 116),(R (R (R Z4921 u22 22) u76 76) u86 86),(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z2004,Z5597,Z2004,Z2004⟩,⟨(R u63 Z2808 63),Z6760,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4112 u76 76),(R (R Z7609 u52 52) u116 116),(R u65 Z434 65)⟩,⟨(R u90 Z1326 90),(R Z5048 u76 76),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2144,(R Z5975 u88 88),Z2144,Z2144⟩,⟨(R u127 Z3063 127),(R (R Z6881 u52 52) u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z677,Z4428,Z7744,Z677⟩,⟨Z1494,Z5219,Z1494,Z1494⟩,⟨Z2330,Z6302,Z2330,Z2330⟩,⟨(R u63 Z3270 63),Z7010,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z88,Z3618,Z7218,Z88⟩,⟨(R (R Z885 u22 22) u26 26),Z4780,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u44 (R u36 Z1829 36) 44),(R (R Z5392 u22 22) u86 86),(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u49 Z2549 49),(R (R Z6618 u52 52) u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3849,(R Z7512 u88 88),(R u15 Z302 15)⟩,⟨Z1135,(R (R (R (R Z4943 u22 22) u76 76) u86 86) u102 102),Z1135,Z1135⟩,⟨(R u36 Z2035 36),Z5736,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2859,(R Z6794 u88 88),Z2859,Z2859⟩⟩,⟨⟨(R Z482 u26 26),(R (R Z4190 u22 22) u86 86),Z7645,(R Z482 u26 26)⟩,⟨Z1369,(R (R (R Z5079 u22 22) u86 86) u102 102),Z1369,Z1369⟩,⟨Z2180,Z6054,Z2180,Z2180⟩,⟨(R u127 Z3153 127),Z6909,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z707,Z4522,Z7774,Z707⟩,⟨(R u90 Z1533 90),Z5265,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2360,(R Z6371 u88 88),Z2360,Z2360⟩,⟨Z3380,(R (R Z7050 u52 52) u116 116),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3682,(R (R Z7287 u52 52) u116 116),(R u36 Z150 36)⟩,⟨Z949,Z4802,Z949,Z949⟩,⟨(R Z1918 u102 102),(R (R Z5409 u22 22) u86 86),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2700,(R (R Z6702 u52 52) u116 116),Z2700,Z2700⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z3986 u22 22) u86 86),(R Z7542 u88 88),(R u79 Z346 79)⟩,⟨Z1188,(R Z4980 u76 76),Z1188,Z1188⟩,⟨Z2064,(R Z5803 u102 102),Z2064,Z2064⟩,⟨Z2912,Z6829,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4278 u22 22) u86 86) u102 102),(R Z7677 u122 122),(R u15 Z519 15)⟩,⟨Z1402,Z5146,Z1402,Z1402⟩,⟨(R Z2240 u108 108),Z6122,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3201,(R Z6955 u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z726 15),(R Z4618 u102 102),(R (R Z7820 u52 52) u116 116),(R u15 Z726 15)⟩,⟨Z1606,Z5301,Z1606,Z1606⟩,⟨Z2390,Z6426,Z2390,Z2390⟩,⟨Z3460,(R (R Z7094 u88 88) u122 122),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3467,(R (R Z7104 u52 52) u116 116),(R u1 Z5 1)⟩,⟨(R u15 Z735 15),Z4634,(R (R (R Z7831 u52 52) u116 116) u122 122),(R u15 Z735 15)⟩,⟨Z1630,(R (R Z5315 u22 22) u86 86),Z1630,Z1630⟩,⟨(R Z2399 u102 102),Z6450,(R Z2399 u102 102),(R Z2399 u102 102)⟩⟩,⟨⟨(R u36 Z161 36),Z3701,Z7305,(R u36 Z161 36)⟩,⟨Z961,Z4812,Z961,Z961⟩,⟨Z1925,(R (R Z5414 u22 22) u86 86),Z1925,Z1925⟩,⟨(R u49 Z2719 49),Z6713,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z365,Z4024,(R (R (R Z7549 u52 52) u88 88) u116 116),Z365⟩,⟨Z1199,(R (R Z5003 u76 76) u102 102),Z1199,Z1199⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z5809 u102 102),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u49 Z2932 49),Z6835,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4286 u22 22) u86 86),(R (R (R Z7686 u52 52) u116 116) u122 122),(R u79 Z556 79)⟩,⟨Z1413,Z5179,Z1413,Z1413⟩,⟨(R u44 Z2246 44),Z6134,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R (R Z3224 u122 122) u128 128),Z6962,(R (R Z3224 u122 122) u128 128),(R (R Z3224 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3536,Z7148,(R u65 Z29 65)⟩,⟨(R u79 Z757 79),Z4688,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5351 u22 22) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2504 u128 128),Z6502,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u1 Z211 1),Z3756,Z7381,(R u1 Z211 1)⟩,⟨Z987,Z4893,Z987,Z987⟩,⟨Z1941,(R Z5479 u102 102),Z1941,Z1941⟩,⟨(R Z2778 u22 22),Z6738,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4080 u76 76),Z7588,(R Z400 u88 88)⟩,⟨(R u90 Z1267 90),(R Z5032 u76 76),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2133,Z5851,Z2133,Z2133⟩,⟨(R u63 Z3025 63),(R Z6862 u122 122),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4310 u22 22) u86 86),Z7716,(R u79 Z646 79)⟩,⟨Z1464,(R (R Z5201 u22 22) u86 86),Z1464,Z1464⟩,⟨(R u44 (R u36 Z2262 36) 44),Z6203,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨(R u127 Z3257 127),Z6990,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3593,Z7177,(R u65 Z62 65)⟩,⟨(R u79 Z793 79),(R Z4736 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1812 u100 100),(R (R Z5372 u22 22) u86 86),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2534 113),Z6563,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3823,(R (R Z7471 u52 52) u116 116),(R Z270 u22 22)⟩,⟨(R Z1048 u22 22),(R Z4929 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2015,Z5661,Z2015,Z2015⟩,⟨(R u63 Z2826 63),Z6777,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4128 u22 22) u86 86),(R Z7622 u122 122),(R u65 Z447 65)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5055 u76 76),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u44 Z2149 44),Z5987,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),(R Z6887 u88 88),(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z691,Z4456,Z7755,Z691⟩,⟨Z1500,Z5244,Z1500,Z1500⟩,⟨Z2345,Z6334,Z2345,Z2345⟩,⟨Z3317,Z7018,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z113,Z3637,Z7246,Z113⟩,⟨(R u90 Z904 90),(R (R Z4787 u22 22) u86 86),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1873,(R (R Z5397 u22 22) u86 86),Z1873,Z1873⟩,⟨(R u113 Z2577 113),(R Z6650 u122 122),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3874,(R (R Z7521 u88 88) u122 122),(R u15 Z317 15)⟩,⟨Z1155,(R (R (R Z4948 u22 22) u76 76) u86 86),Z1155,Z1155⟩,⟨Z2040,Z5748,Z2040,Z2040⟩,⟨(R Z2880 u52 52),(R (R (R Z6803 u52 52) u88 88) u116 116),(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨Z492,Z4250,(R Z7651 u122 122),Z492⟩,⟨Z1382,(R (R Z5085 u22 22) u86 86),Z1382,Z1382⟩,⟨(R (R Z2188 u108 108) u122 122),Z6078,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u127 Z3165 127),Z6925,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z712,Z4542,(R (R Z7794 u52 52) u116 116),Z712⟩,⟨(R u90 Z1545 90),(R Z5281 u102 102),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2368,(R (R (R Z6390 u52 52) u88 88) u116 116),Z2368,Z2368⟩,⟨Z3399,Z7073,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3493,Z7116,(R u1 Z12 1)⟩,⟨(R u79 Z743 79),Z4644,(R (R Z7840 u52 52) u116 116),(R u79 Z743 79)⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z5320 u22 22) u86 86),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6462,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨(R Z188 u76 76),Z3730,(R (R (R Z7317 u52 52) u88 88) u116 116),(R Z188 u76 76)⟩,⟨Z967,Z4856,Z967,Z967⟩,⟨Z1929,Z5432,Z1929,Z1929⟩,⟨(R u113 Z2733 113),Z6720,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z375,Z4038,(R (R (R Z7554 u52 52) u88 88) u116 116),Z375⟩,⟨(R Z1203 u22 22),(R Z5010 u76 76),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2083,(R Z5813 u102 102),Z2083,Z2083⟩,⟨(R u113 Z2956 113),Z6840,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u44 Z569 44),(R (R Z4294 u22 22) u86 86),Z7693,(R u44 Z569 44)⟩,⟨(R u90 Z1424 90),Z5185,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u44 (R u36 Z2250 36) 44),Z6142,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨(R (R Z3229 u122 122) u128 128),Z6973,(R (R Z3229 u122 122) u128 128),(R (R Z3229 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3546,Z7154,(R u65 Z34 65)⟩,⟨(R u15 Z761 15),Z4706,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1758,(R (R Z5359 u22 22) u86 86),Z1758,Z1758⟩,⟨(R u49 Z2515 49),(R (R Z6522 u52 52) u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3761,(R Z7400 u88 88),(R u65 Z226 65)⟩,⟨Z1004,(R Z4910 u76 76),Z1004,Z1004⟩,⟨Z1948,Z5493,Z1948,Z1948⟩,⟨(R Z2800 u102 102),Z6746,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4095 u76 76),Z7595,(R Z405 u88 88)⟩,⟨(R u90 Z1315 90),(R Z5040 u76 76),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u44 Z2137 44),Z5860,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z3049 127),(R Z6868 u122 122),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4348,(R (R Z7730 u52 52) u116 116),(R u79 Z657 79)⟩,⟨Z1478,(R (R Z5205 u22 22) u86 86),Z1478,Z1478⟩,⟨Z2317,(R (R Z6222 u52 52) u116 116),Z2317,Z2317⟩,⟨(R u127 Z3261 127),Z6997,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3601,(R (R Z7199 u52 52) u116 116),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4752 u22 22) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1817,(R (R (R Z5385 u22 22) u86 86) u102 102),Z1817,Z1817⟩,⟨(R u113 Z2538 113),Z6587,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3830,(R Z7494 u88 88),(R Z294 u86 86)⟩,⟨(R Z1070 u86 86),(R Z4934 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2028,Z5707,Z2028,Z2028⟩,⟨(R u127 Z2841 127),Z6783,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z455,Z4164,(R (R (R Z7631 u52 52) u116 116) u122 122),Z455⟩,⟨Z1343,Z5062,Z1343,Z1343⟩,⟨Z2153,(R (R Z6018 u52 52) u116 116),Z2153,Z2153⟩,⟨(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),Z6893,(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z696,Z4482,(R (R Z7763 u52 52) u116 116),Z696⟩,⟨Z1516,Z5254,Z1516,Z1516⟩,⟨Z2351,(R Z6350 u88 88),Z2351,Z2351⟩,⟨Z3324,(R Z7026 u122 122),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3647,Z7255,(R u65 Z118 65)⟩,⟨Z917,(R (R Z4792 u22 22) u86 86),Z917,Z917⟩,⟨Z1894,(R (R Z5401 u22 22) u86 86),Z1894,Z1894⟩,⟨(R u49 Z2610 49),(R (R Z6663 u52 52) u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3880,(R Z7525 u88 88),(R u79 Z331 79)⟩,⟨Z1174,(R Z4955 u76 76),Z1174,Z1174⟩,⟨Z2044,(R Z5792 u102 102),Z2044,Z2044⟩,⟨(R Z2884 u52 52),Z6810,(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨(R u90 Z504 90),(R (R Z4262 u22 22) u86 86),(R (R Z7664 u52 52) u116 116),(R u90 Z504 90)⟩,⟨Z1390,Z5099,Z1390,Z1390⟩,⟨Z2229,Z6094,Z2229,Z2229⟩,⟨Z3182,Z6939,Z3182,Z3182⟩⟩,⟨⟨Z717,(R Z4592 u102 102),Z7801,Z717⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5288,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2377,Z6402,Z2377,Z2377⟩,⟨Z3418,(R (R Z7079 u52 52) u116 116),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3500,Z7129,(R u65 Z21 65)⟩,⟨(R u79 Z747 79),Z4656,(R (R (R Z7850 u52 52) u116 116) u122 122),(R u79 Z747 79)⟩,⟨Z1659,(R (R Z5326 u22 22) u86 86),Z1659,Z1659⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6478,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3738,(R (R Z7340 u52 52) u116 116),(R (R Z192 u76 76) u100 100)⟩,⟨Z972,(R Z4871 u102 102),Z972,Z972⟩,⟨Z1933,Z5453,Z1933,Z1933⟩,⟨(R u113 Z2744 113),Z6725,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z379,(R (R (R Z4059 u22 22) u76 76) u86 86),(R (R Z7563 u88 88) u122 122),Z379⟩,⟨Z1235,(R (R Z5023 u76 76) u102 102),Z1235,Z1235⟩,⟨Z2108,Z5819,Z2108,Z2108⟩,⟨Z2977,(R (R Z6845 u52 52) u116 116),Z2977,Z2977⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4301 u22 22) u86 86),(R (R Z7702 u52 52) u116 116),(R u44 Z585 44)⟩,⟨(R u90 Z1431 90),Z5191,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u44 Z2254 44),(R (R Z6159 u52 52) u116 116),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u63 Z3236 63),(R (R Z6979 u52 52) u116 116),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3559,(R (R Z7160 u52 52) u116 116),(R u1 Z38 1)⟩,⟨(R u15 Z765 15),Z4714,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1763 u102 102),(R (R (R Z5364 u22 22) u86 86) u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2526 113),Z6535,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3765,(R (R Z7431 u52 52) u116 116),(R u65 Z237 65)⟩,⟨(R (R Z1019 u88 88) u116 116),(R Z4917 u76 76),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z1999,Z5504,Z1999,Z1999⟩,⟨(R (R Z2804 u86 86) u102 102),Z6755,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4104 u76 76),Z7601,(R u1 Z414 1)⟩,⟨(R u90 Z1320 90),(R Z5045 u76 76),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2141,(R Z5951 u122 122),Z2141,Z2141⟩,⟨(R u127 Z3057 127),(R (R Z6878 u52 52) u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z669,Z4368,Z7739,Z669⟩,⟨Z1490,Z5211,Z1490,Z1490⟩,⟨Z2327,(R (R Z6282 u52 52) u116 116),Z2327,Z2327⟩,⟨(R u63 Z3267 63),Z7001,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3615,(R Z7211 u88 88),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4773,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u44 (R u36 Z1823 36) 44),(R (R (R Z5389 u22 22) u86 86) u102 102),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u49 Z2546 49),Z6607,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3845,(R Z7505 u88 88),(R (R Z298 u86 86) u102 102)⟩,⟨Z1075,(R (R (R Z4939 u22 22) u76 76) u86 86),Z1075,Z1075⟩,⟨Z2032,(R Z5722 u102 102),Z2032,Z2032⟩,⟨(R u127 Z2850 127),Z6791,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z472,Z4184,Z7641,Z472⟩,⟨Z1363,(R (R Z5073 u22 22) u86 86),Z1363,Z1363⟩,⟨Z2167,Z6030,Z2167,Z2167⟩,⟨(R u63 Z3140 63),Z6899,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z704,Z4502,(R (R (R Z7767 u52 52) u116 116) u122 122),Z704⟩,⟨(R u90 Z1527 90),Z5261,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2357,(R Z6362 u88 88),Z2357,Z2357⟩,⟨Z3352,(R (R (R Z7035 u52 52) u116 116) u122 122),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3670,(R (R Z7275 u52 52) u116 116),(R u65 Z129 65)⟩,⟨Z937,(R (R Z4796 u22 22) u86 86),Z937,Z937⟩,⟨Z1912,(R (R Z5405 u22 22) u86 86),Z1912,Z1912⟩,⟨(R u113 Z2635 113),Z6694,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3885,(R (R Z7530 u88 88) u122 122),(R u79 Z341 79)⟩,⟨(R Z1180 u88 88),(R Z4963 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u36 Z2048 36),(R Z5799 u102 102),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R (R Z2909 u88 88) u128 128),(R Z6817 u122 122),(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4270 u22 22) u86 86),(R (R Z7670 u52 52) u116 116),(R u15 Z513 15)⟩,⟨Z1399,(R Z5139 u102 102),Z1399,Z1399⟩,⟨(R Z2236 u108 108),Z6110,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3196,(R Z6949 u88 88),Z3196,Z3196⟩⟩,⟨⟨Z721,(R Z4608 u102 102),Z7813,Z721⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5296,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2384,Z6414,Z2384,Z2384⟩,⟨Z3454,(R Z7089 u88 88),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3521,(R (R Z7134 u52 52) u116 116),(R u65 Z25 65)⟩,⟨(R u79 Z751 79),Z4678,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5345 u22 22) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2478,Z6486,Z2478,Z2478⟩⟩,⟨⟨(R u1 Z199 1),Z3745,Z7371,(R u1 Z199 1)⟩,⟨Z978,(R Z4875 u102 102),Z978,Z978⟩,⟨Z1937,(R Z5474 u102 102),Z1937,Z1937⟩,⟨Z2767,(R Z6730 u122 122),Z2767,Z2767⟩⟩,⟨⟨Z390,(R Z4072 u76 76),Z7568,Z390⟩,⟨(R Z1260 u26 26),(R (R Z5027 u76 76) u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2115,Z5841,Z2115,Z2115⟩,⟨(R Z2990 u26 26),Z6854,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4305 u22 22) u86 86),Z7710,(R u15 Z621 15)⟩,⟨(R Z1445 u76 76),(R (R Z5196 u22 22) u86 86),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u44 Z2258 44),(R Z6178 u88 88),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u63 Z3247 63),Z6984,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3578,(R Z7169 u122 122),(R u1 Z42 1)⟩,⟨(R u79 Z786 79),Z4726,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u36 Z1772 36),(R (R Z5368 u22 22) u86 86),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2530 113),(R (R Z6557 u52 52) u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z247,Z3813,(R (R Z7450 u52 52) u116 116),Z247⟩,⟨Z1023,(R Z4922 u76 76),Z1023,Z1023⟩,⟨Z2006,Z5606,Z2006,Z2006⟩,⟨(R u63 Z2811 63),(R (R Z6761 u52 52) u116 116),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4114 u76 76),(R Z7611 u122 122),(R u65 Z437 65)⟩,⟨(R u90 Z1328 90),(R Z5051 u76 76),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2145,Z5978,Z2145,Z2145⟩,⟨Z3068,(R (R (R Z6882 u52 52) u116 116) u122 122),Z3068,Z3068⟩⟩,⟨⟨Z683,(R Z4434 u102 102),(R (R Z7745 u52 52) u116 116),Z683⟩,⟨Z1495,Z5220,Z1495,Z1495⟩,⟨Z2341,Z6306,Z2341,Z2341⟩,⟨(R u63 Z3271 63),Z7012,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3619,(R (R Z7224 u52 52) u116 116),(R u1 Z91 1)⟩,⟨(R (R Z886 u22 22) u26 26),Z4781,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R u36 Z1831 36),(R (R Z5393 u22 22) u86 86),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u49 Z2550 49),(R (R Z6619 u52 52) u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3854,(R Z7514 u88 88),(R u15 Z305 15)⟩,⟨Z1141,(R (R (R Z4944 u22 22) u76 76) u86 86),Z1141,Z1141⟩,⟨(R u36 Z2036 36),Z5737,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2863,(R Z6795 u88 88),Z2863,Z2863⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4191 u22 22) u86 86),Z7646,(R Z483 u26 26)⟩,⟨Z1370,(R (R Z5081 u22 22) u86 86),Z1370,Z1370⟩,⟨(R (R Z2183 u108 108) u122 122),Z6058,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u127 Z3154 127),Z6910,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z708,Z4526,(R (R Z7779 u52 52) u116 116),Z708⟩,⟨Z1536,Z5266,Z1536,Z1536⟩,⟨Z2362,(R Z6375 u88 88),Z2362,Z2362⟩,⟨Z3392,(R Z7052 u122 122),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3684,(R (R Z7290 u52 52) u116 116),(R u36 Z154 36)⟩,⟨Z950,(R Z4804 u102 102),Z950,Z950⟩,⟨(R Z1919 u102 102),(R (R Z5410 u22 22) u86 86),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2701 49),(R (R Z6703 u52 52) u116 116),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z349,(R (R Z3988 u22 22) u86 86),(R (R (R Z7543 u52 52) u88 88) u116 116),Z349⟩,⟨Z1189,(R Z4987 u76 76),Z1189,Z1189⟩,⟨Z2065,(R Z5804 u102 102),Z2065,Z2065⟩,⟨(R u49 Z2914 49),Z6830,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4279 u22 22) u86 86) u102 102),(R (R Z7682 u52 52) u116 116),(R u15 Z531 15)⟩,⟨Z1403,Z5147,Z1403,Z1403⟩,⟨Z2241,Z6123,Z2241,Z2241⟩,⟨Z3211,(R (R (R Z6956 u52 52) u88 88) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z728 15),(R Z4620 u102 102),(R (R Z7827 u52 52) u116 116),(R u15 Z728 15)⟩,⟨Z1617,Z5307,Z1617,Z1617⟩,⟨Z2393,Z6434,Z2393,Z2393⟩,⟨Z3462,Z7097,Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3488,Z7107,(R u1 Z6 1)⟩,⟨(R u15 Z739 15),Z4636,(R Z7832 u122 122),(R u15 Z739 15)⟩,⟨Z1631,(R (R Z5316 u22 22) u86 86),Z1631,Z1631⟩,⟨(R Z2400 u102 102),Z6454,(R Z2400 u102 102),(R Z2400 u102 102)⟩⟩,⟨⟨Z162,Z3703,(R Z7307 u88 88),Z162⟩,⟨Z964,Z4836,Z964,Z964⟩,⟨Z1926,(R (R Z5415 u22 22) u86 86),Z1926,Z1926⟩,⟨(R u113 Z2727 113),Z6714,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z366,Z4028,(R Z7550 u88 88),Z366⟩,⟨Z1200,(R Z5006 u76 76),Z1200,Z1200⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z5810 u102 102),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u113 Z2952 113),(R (R Z6836 u52 52) u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4288 u22 22) u86 86),Z7688,(R u79 Z557 79)⟩,⟨Z1414,Z5180,Z1414,Z1414⟩,⟨(R u44 (R u36 Z2247 36) 44),Z6135,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R (R Z3225 u122 122) u128 128),(R (R Z6968 u52 52) u116 116),(R (R Z3225 u122 122) u128 128),(R (R Z3225 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3540,(R (R Z7149 u52 52) u116 116),(R u65 Z30 65)⟩,⟨Z758,Z4692,Z758,Z758⟩,⟨Z1712,(R (R Z5352 u22 22) u86 86),Z1712,Z1712⟩,⟨(R (R Z2505 u108 108) u128 128),Z6510,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩⟩,⟨⟨(R u1 Z213 1),Z3758,(R (R Z7385 u52 52) u116 116),(R u1 Z213 1)⟩,⟨(R Z995 u52 52),Z4898,(R Z995 u52 52),(R Z995 u52 52)⟩,⟨Z1942,(R Z5480 u102 102),Z1942,Z1942⟩,⟨(R Z2779 u22 22),Z6742,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4086 u76 76) u102 102),Z7589,(R Z402 u88 88)⟩,⟨(R u90 Z1268 90),(R Z5036 u76 76),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2134,Z5857,Z2134,Z2134⟩,⟨(R u63 Z3036 63),Z6865,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4312 u22 22) u86 86),(R Z7717 u122 122),(R u79 Z647 79)⟩,⟨Z1465,(R (R Z5202 u22 22) u86 86),Z1465,Z1465⟩,⟨(R u44 Z2265 44),Z6211,(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨(R u127 Z3258 127),Z6993,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3595,(R (R Z7185 u52 52) u116 116),(R u65 Z63 65)⟩,⟨(R u79 Z794 79),(R Z4740 u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1813 u100 100),(R (R (R Z5382 u22 22) u86 86) u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2535 113),(R Z6566 u122 122),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3826,(R (R Z7486 u52 52) u116 116),(R Z272 u22 22)⟩,⟨Z1063,(R Z4930 u76 76),Z1063,Z1063⟩,⟨Z2024,(R Z5679 u102 102),Z2024,Z2024⟩,⟨(R u127 Z2834 127),(R Z6778 u122 122),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4156 u102 102),(R (R Z7627 u52 52) u116 116),(R u65 Z449 65)⟩,⟨(R (R u90 Z1339 90) u122 122),(R (R Z5057 u22 22) u86 86),(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨(R u44 Z2150 44),Z5991,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z6888,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z693,Z4464,(R (R Z7756 u52 52) u116 116),Z693⟩,⟨Z1503,Z5245,Z1503,Z1503⟩,⟨Z2347,(R (R Z6338 u52 52) u116 116),Z2347,Z2347⟩,⟨Z3318,(R (R Z7019 u52 52) u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3639,Z7248,(R u65 Z115 65)⟩,⟨(R u90 Z905 90),(R (R Z4788 u22 22) u86 86),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1879,(R (R Z5398 u22 22) u86 86),Z1879,Z1879⟩,⟨(R (R Z2593 u116 116) u122 122),Z6658,(R (R Z2593 u116 116) u122 122),(R (R Z2593 u116 116) u122 122)⟩⟩,⟨⟨(R u15 Z318 15),Z3875,(R Z7522 u88 88),(R u15 Z318 15)⟩,⟨Z1167,(R (R (R Z4949 u22 22) u76 76) u86 86),Z1167,Z1167⟩,⟨(R u36 Z2041 36),Z5751,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R Z2881 u52 52),(R Z6804 u88 88),(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨(R u90 Z495 90),(R (R Z4253 u22 22) u86 86),(R (R Z7657 u52 52) u116 116),(R u90 Z495 90)⟩,⟨Z1387,(R (R Z5086 u22 22) u86 86),Z1387,Z1387⟩,⟨Z2189,(R (R Z6089 u52 52) u116 116),Z2189,Z2189⟩,⟨(R u127 Z3166 127),(R (R Z6929 u52 52) u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z714,Z4546,(R (R (R Z7795 u52 52) u116 116) u122 122),Z714⟩,⟨(R Z1550 u86 86),(R Z5282 u102 102),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2369,(R (R (R Z6391 u52 52) u88 88) u116 116),Z2369,Z2369⟩,⟨Z3412,Z7075,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3495,(R Z7117 u122 122),(R u1 Z18 1)⟩,⟨(R u79 Z744 79),Z4646,(R (R (R Z7841 u52 52) u116 116) u122 122),(R u79 Z744 79)⟩,⟨(R Z1655 u128 128),(R (R Z5323 u22 22) u86 86),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6466,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3733,(R (R Z7319 u88 88) u122 122),(R (R Z189 u76 76) u100 100)⟩,⟨Z969,(R Z4868 u102 102),Z969,Z969⟩,⟨Z1930,(R Z5434 u102 102),Z1930,Z1930⟩,⟨(R u113 Z2738 113),Z6721,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z376,Z4044,(R (R Z7556 u88 88) u122 122),Z376⟩,⟨(R Z1204 u22 22),(R Z5011 u76 76),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2084,(R Z5814 u102 102),Z2084,Z2084⟩,⟨(R u113 Z2958 113),Z6841,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z579,(R (R Z4296 u22 22) u86 86),(R (R Z7694 u52 52) u116 116),Z579⟩,⟨Z1425,Z5188,Z1425,Z1425⟩,⟨(R u44 (R u36 Z2251 36) 44),Z6147,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R u63 Z3232 63),Z6974,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨Z35,Z3547,(R (R Z7155 u52 52) u116 116),Z35⟩,⟨(R u15 Z762 15),Z4708,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5360 u22 22) u86 86),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2518 49),(R (R Z6523 u52 52) u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3762,(R Z7404 u88 88),(R u65 Z227 65)⟩,⟨Z1010,(R (R Z4912 u76 76) u102 102),Z1010,Z1010⟩,⟨Z1950,Z5495,Z1950,Z1950⟩,⟨(R Z2801 u86 86),(R Z6747 u122 122),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z406,(R Z4096 u76 76),(R Z7596 u122 122),Z406⟩,⟨(R u90 Z1316 90),(R Z5041 u76 76),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u44 Z2138 44),Z5864,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3050 127),(R (R Z6871 u52 52) u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4352,(R (R (R Z7731 u52 52) u116 116) u122 122),(R u79 Z658 79)⟩,⟨Z1480,(R (R Z5206 u22 22) u86 86),Z1480,Z1480⟩,⟨Z2318,(R (R Z6223 u52 52) u116 116),Z2318,Z2318⟩,⟨(R (R u127 Z3263 127) u128 128),(R (R Z6998 u52 52) u116 116),(R (R u127 Z3263 127) u128 128),(R (R u127 Z3263 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3602,(R Z7202 u88 88),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4757,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1819 36),(R (R (R Z5386 u22 22) u86 86) u102 102),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2539 113),(R (R Z6590 u52 52) u116 116),(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3831,(R (R (R Z7498 u52 52) u88 88) u116 116),(R Z295 u102 102)⟩,⟨(R Z1071 u86 86),(R Z4935 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2029,(R Z5718 u102 102),Z2029,Z2029⟩,⟨(R u127 Z2846 127),Z6785,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z459,Z4168,Z7635,Z459⟩,⟨Z1355,Z5069,Z1355,Z1355⟩,⟨Z2154,(R (R Z6019 u52 52) u116 116),Z2154,Z2154⟩,⟨Z3124,Z6895,Z3124,Z3124⟩⟩,⟨⟨Z697,Z4492,Z7764,Z697⟩,⟨(R (R Z1522 u22 22) u26 26),Z5257,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2352,(R Z6354 u88 88),Z2352,Z2352⟩,⟨Z3325,(R (R Z7031 u52 52) u116 116),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3651,(R Z7256 u122 122),(R u65 Z126 65)⟩,⟨Z922,(R (R Z4793 u22 22) u86 86),Z922,Z922⟩,⟨Z1896,(R (R Z5402 u22 22) u86 86),Z1896,Z1896⟩,⟨(R u113 Z2632 113),(R Z6670 u122 122),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3881,(R Z7527 u88 88),(R u79 Z334 79)⟩,⟨(R Z1176 u88 88),(R (R Z4957 u76 76) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2045,(R Z5793 u102 102),Z2045,Z2045⟩,⟨(R Z2885 u52 52),Z6812,(R Z2885 u52 52),(R Z2885 u52 52)⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4264 u22 22) u86 86),Z7665,(R u90 Z505 90)⟩,⟨Z1392,Z5101,Z1392,Z1392⟩,⟨Z2230,(R Z6098 u122 122),Z2230,Z2230⟩,⟨Z3188,(R (R Z6943 u52 52) u116 116),Z3188,Z3188⟩⟩,⟨⟨Z718,(R Z4596 u102 102),(R (R Z7805 u52 52) u116 116),Z718⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5289,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2378,Z6406,Z2378,Z2378⟩,⟨Z3420,(R Z7084 u88 88),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,Z7130,(R u65 Z22 65)⟩,⟨(R u79 Z748 79),Z4660,(R (R (R Z7852 u52 52) u116 116) u122 122),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5340 u22 22) u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6481 u52 52) u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3739,Z7345,(R (R Z193 u76 76) u100 100)⟩,⟨Z973,(R Z4872 u102 102),Z973,Z973⟩,⟨Z1934,(R Z5455 u102 102),Z1934,Z1934⟩,⟨(R u113 Z2745 113),Z6727,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z380,(R (R (R Z4060 u22 22) u76 76) u86 86),(R (R (R Z7564 u52 52) u88 88) u116 116),Z380⟩,⟨Z1247,(R (R Z5024 u76 76) u102 102),Z1247,Z1247⟩,⟨Z2110,Z5822,Z2110,Z2110⟩,⟨(R Z2987 u26 26),Z6846,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z618,(R (R Z4302 u22 22) u86 86),Z7706,Z618⟩,⟨(R u90 Z1433 90),Z5192,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u44 Z2255 44),Z6162,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u63 Z3238 63),Z6980,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3560,(R Z7162 u122 122),(R u1 Z39 1)⟩,⟨(R u15 Z766 15),Z4716,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1765,(R (R Z5365 u22 22) u86 86),Z1765,Z1765⟩,⟨(R u113 Z2527 113),Z6539,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3767,Z7436,(R u65 Z238 65)⟩,⟨(R Z1020 u116 116),(R Z4918 u76 76),(R Z1020 u116 116),(R Z1020 u116 116)⟩,⟨Z2001,Z5505,Z2001,Z2001⟩,⟨(R (R Z2805 u86 86) u102 102),Z6756,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4106 u76 76),(R Z7604 u122 122),(R u1 Z415 1)⟩,⟨(R u90 Z1322 90),(R Z5046 u76 76),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2142,Z5962,Z2142,Z2142⟩,⟨(R u127 Z3061 127),Z6879,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z671,Z4422,Z7741,Z671⟩,⟨Z1491,(R Z5213 u102 102),Z1491,Z1491⟩,⟨Z2328,(R Z6294 u88 88),Z2328,Z2328⟩,⟨(R u63 Z3268 63),(R (R Z7006 u52 52) u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3616,(R (R (R Z7212 u52 52) u88 88) u116 116),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4775 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1825 36),(R (R Z5390 u22 22) u86 86),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u49 Z2547 49),Z6614,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3847,(R (R (R Z7509 u52 52) u88 88) u116 116),(R (R Z299 u86 86) u102 102)⟩,⟨Z1129,(R (R (R Z4940 u22 22) u76 76) u86 86),Z1129,Z1129⟩,⟨Z2033,(R Z5723 u102 102),Z2033,Z2033⟩,⟨(R u127 Z2852 127),(R Z6792 u122 122),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z480 u26 26),Z4186,Z7643,(R Z480 u26 26)⟩,⟨Z1364,(R (R Z5076 u22 22) u86 86),Z1364,Z1364⟩,⟨Z2169,(R Z6046 u88 88),Z2169,Z2169⟩,⟨(R u127 Z3151 127),(R Z6900 u122 122),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z705,Z4508,(R Z7768 u122 122),Z705⟩,⟨Z1530,Z5262,Z1530,Z1530⟩,⟨Z2358,(R Z6363 u88 88),Z2358,Z2358⟩,⟨Z3375,Z7043,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3672,(R (R Z7280 u52 52) u116 116),(R u65 Z130 65)⟩,⟨Z940,(R (R Z4797 u22 22) u86 86),Z940,Z940⟩,⟨Z1913,(R (R Z5406 u22 22) u86 86),Z1913,Z1913⟩,⟨(R u113 Z2636 113),Z6695,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3886,(R (R (R Z7536 u52 52) u88 88) u116 116),(R u79 Z343 79)⟩,⟨Z1181,(R Z4964 u76 76),Z1181,Z1181⟩,⟨(R u36 Z2049 36),(R Z5800 u102 102),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R (R (R Z2910 u88 88) u116 116) u128 128),Z6819,(R (R (R Z2910 u88 88) u116 116) u128 128),(R (R (R Z2910 u88 88) u116 116) u128 128)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4272 u22 22) u86 86),Z7674,(R u15 Z517 15)⟩,⟨Z1400,Z5144,Z1400,Z1400⟩,⟨(R Z2237 u108 108),(R Z6114 u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3197,(R Z6951 u88 88),Z3197,Z3197⟩⟩,⟨⟨Z722,(R Z4612 u102 102),(R (R Z7815 u52 52) u116 116),Z722⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5297,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2386,Z6418,Z2386,Z2386⟩,⟨Z3456,(R Z7091 u88 88),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3522,Z7135,(R u65 Z26 65)⟩,⟨(R u79 Z752 79),Z4680,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5348 u22 22) u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2495,(R Z6490 u122 122),Z2495,Z2495⟩⟩,⟨⟨(R u1 Z200 1),Z3746,(R (R Z7374 u52 52) u116 116),(R u1 Z200 1)⟩,⟨Z981,Z4879,Z981,Z981⟩,⟨Z1938,(R Z5475 u102 102),Z1938,Z1938⟩,⟨(R Z2775 u22 22),Z6731,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z392,(R Z4074 u76 76),Z7569,Z392⟩,⟨(R u90 Z1262 90),(R (R Z5028 u76 76) u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2121,Z5842,Z2121,Z2121⟩,⟨(R Z2991 u26 26),Z6857,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4306 u22 22) u86 86),Z7712,(R u15 Z622 15)⟩,⟨Z1447,(R (R Z5197 u22 22) u86 86),Z1447,Z1447⟩,⟨(R u44 (R u36 Z2259 36) 44),Z6186,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨(R u127 Z3253 127),Z6985,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3579,(R (R Z7170 u52 52) u116 116),(R u1 Z43 1)⟩,⟨(R u79 Z787 79),Z4732,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u36 Z1773 36),(R (R Z5369 u22 22) u86 86),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2531 113),(R (R Z6558 u52 52) u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨Z249,Z3814,Z7451,Z249⟩,⟨Z1037,(R Z4924 u76 76),Z1037,Z1037⟩,⟨Z2007,Z5607,Z2007,Z2007⟩,⟨(R u63 Z2814 63),Z6762,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4116 u76 76),Z7614,(R u65 Z440 65)⟩,⟨(R u90 Z1331 90),(R Z5052 u76 76),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2146,Z5982,Z2146,Z2146⟩,⟨Z3071,(R Z6883 u122 122),Z3071,Z3071⟩⟩,⟨⟨Z688,Z4438,Z7746,Z688⟩,⟨Z1496,Z5236,Z1496,Z1496⟩,⟨Z2342,Z6310,Z2342,Z2342⟩,⟨(R u63 Z3272 63),(R (R Z7013 u52 52) u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3620,(R (R Z7235 u52 52) u116 116),(R u1 Z92 1)⟩,⟨(R Z887 u22 22),Z4782,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u44 (R u36 Z1833 36) 44),(R (R Z5394 u22 22) u86 86),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u49 Z2551 49),(R Z6626 u122 122),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3861,(R Z7518 u88 88),(R u15 Z308 15)⟩,⟨Z1142,(R (R (R Z4945 u22 22) u76 76) u86 86),Z1142,Z1142⟩,⟨(R u36 Z2037 36),Z5739,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2873,(R Z6796 u88 88),Z2873,Z2873⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4192 u22 22) u86 86),Z7648,(R Z484 u26 26)⟩,⟨Z1371,(R (R Z5082 u22 22) u86 86),Z1371,Z1371⟩,⟨(R (R Z2185 u108 108) u122 122),Z6059,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u127 Z3162 127),(R (R Z6914 u52 52) u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z709,Z4530,(R (R Z7784 u52 52) u116 116),Z709⟩,⟨(R u90 Z1538 90),Z5267,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2363,(R Z6378 u88 88),Z2363,Z2363⟩,⟨Z3393,Z7058,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z158,Z3686,(R (R (R Z7291 u52 52) u116 116) u122 122),Z158⟩,⟨Z951,Z4809,Z951,Z951⟩,⟨(R Z1920 u102 102),(R (R Z5411 u22 22) u86 86),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2705 49),(R (R (R Z6706 u52 52) u116 116) u122 122),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z353,Z3992,(R Z7544 u88 88),Z353⟩,⟨Z1190,(R Z4989 u76 76),Z1190,Z1190⟩,⟨Z2066,(R Z5805 u102 102),Z2066,Z2066⟩,⟨(R u49 Z2917 49),Z6831,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4280 u22 22) u86 86) u102 102),Z7683,(R u79 Z550 79)⟩,⟨Z1404,(R Z5161 u102 102),Z1404,Z1404⟩,⟨(R u44 Z2243 44),Z6126,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3212,(R Z6957 u88 88),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z730 15),Z4624,Z7828,(R u15 Z730 15)⟩,⟨Z1627,Z5308,Z1627,Z1627⟩,⟨(R Z2396 u102 102),(R (R Z6438 u52 52) u116 116),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3463,Z7098,Z3463,Z3463⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35266 ok35266)
