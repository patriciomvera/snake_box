import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s25418 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1080953530431176720) (lf 90117) (lf 90117)) (node (lf 96218610196615) (lf 8855220874082240544808) (lf 96218610196615) (lf 96218610196615)) (node (lf 1071971074416623758) (lf 6936804525309719674918) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 16577650871)) (node (node (lf 2885902347) (lf 12483584058) (lf 2885902347) (lf 2885902347)) (node (lf 129754989961356) (lf 123157516910646) (lf 129754989961356) (lf 129754989961356)) (node (lf 15101272279) (lf 9003074085033454960744) (lf 15101272279) (lf 15101272279)) (lf 1720445434587955310)) (node (node (lf 936836693155233928) (lf 756683907872915472) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 4362543145) (lf 7674512142180183867400) (lf 4362543145) (lf 4362543145)) (lf 7449927719) (lf 3326251)) (node (node (lf 14698373275) (lf 131948912050200) (lf 14698373275) (lf 14698373275)) (node (lf 1630403) (lf 7969840197942238478356) (lf 1630403) (lf 1630403)) (lf 16175194287) (lf 3473761))) (node (node (node (lf 7158066364012550996100) (lf 774708756574732316) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1333096278779019272) (lf 8265105207707556298792) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 16174948497) (lf 103366441533496) (lf 16174948497) (lf 16174948497)) (lf 15638143161)) (node (node (lf 86321394720907) (lf 117658683621440) (lf 86321394720907) (lf 86321394720907)) (node (lf 3959873587) (lf 138550948364346) (lf 3959873587) (lf 3959873587)) (lf 1794205) (lf 17249050865)) (node (node (lf 1946361877) (lf 113259361976336) (lf 1946361877) (lf 1946361877)) (node (lf 102816351084699) (lf 7748515291257270468616) (lf 102816351084699) (lf 102816351084699)) (lf 13282160193960349040680) (lf 3506491)) (node (node (lf 103914654638229) (lf 1080987063388209176) (lf 103914654638229) (lf 103914654638229)) (node (lf 127007486173319) (lf 1458226) (lf 127007486173319) (lf 127007486173319)) (lf 132507192107217) (lf 3342701))) (node (node (node (lf 2617319431) (lf 92369916002344) (lf 2617319431) (lf 2617319431)) (node (lf 90068884532266470469812234) (lf 113261241024556) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 48933972369429) (lf 129754989428796) (lf 48933972369429) (lf 48933972369429)) (lf 16980598971)) (node (node (lf 5301739535) (lf 16912769148) (lf 5301739535) (lf 5301739535)) (node (lf 7852154901) (lf 1080983764853276736) (lf 7852154901) (lf 7852154901)) (lf 942183) (lf 3244301)) (node (node (lf 14429642899) (lf 981870486713761816) (lf 14429642899) (lf 14429642899)) (node (lf 33539064438813) (lf 103363488743436) (lf 33539064438813) (lf 33539064438813)) (lf 15906726059) (lf 3211591)) (node (node (lf 1319063) (lf 9297978754052024352796) (lf 1319063) (lf 1319063)) (node (lf 8634058124478159274122) (lf 118759201898546) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 8255332403) (lf 3391869))) (node (node (node (lf 13745036271621) (lf 981879287706239020) (lf 13745036271621) (lf 13745036271621)) (node (lf 33538124898317) (lf 981880382318706734) (lf 33538124898317) (lf 33538124898317)) (node (lf 119311441748167) (lf 6936804531906789441586) (lf 119311441748167) (lf 119311441748167)) (lf 16980599021)) (node (node (lf 10035172900632860393480) (lf 1135026963804553306) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 101717107859607) (lf 123159932829786) (lf 101717107859607) (lf 101717107859607)) (lf 7315726437) (lf 3490077)) (node (node (lf 84628054252200188107194376) (lf 927837185984806936) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 139100905906333) (lf 101165002326036) (lf 139100905906333) (lf 139100905906333)) (lf 16175177957) (lf 3277139)) (node (node (lf 6510092321) (lf 119857237147676) (lf 6510092321) (lf 6510092321)) (node (lf 1613965) (lf 134153572876356) (lf 1613965) (lf 1613965)) (lf 13724936101522781798484) (lf 119857706909763)))) (node (node (node (node (lf 1204357) (lf 92369915805720) (lf 1204357) (lf 1204357)) (node (lf 100617059360903) (lf 113260972589096) (lf 100617059360903) (lf 100617059360903)) (node (lf 53331750412305) (lf 8560226090190170095654) (lf 53331750412305) (lf 53331750412305)) (lf 16577798361)) (node (node (lf 11476885643) (lf 963872585778118714) (lf 11476885643) (lf 11476885643)) (node (lf 1360147563759878158) (lf 1080963973643927606) (lf 1360147563759878158) (lf 1360147563759878158)) (lf 1558312547386998810) (lf 2056439)) (node (node (lf 10134659219) (lf 783705504295010320) (lf 10134659219) (lf 10134659219)) (node (lf 12416639145) (lf 1114120) (lf 12416639145) (lf 12416639145)) (lf 16040927463) (lf 3408175)) (node (node (lf 33537050976269) (lf 14362001432) (lf 33537050976269) (lf 33537050976269)) (node (lf 1459221260487139394) (lf 9002893894868871446548) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 16040911023) (lf 3162467))) (node (node (node (lf 4630585349) (lf 10940022812) (lf 4630585349) (lf 4630585349)) (node (lf 128105521160329) (lf 100067101294636) (lf 128105521160329) (lf 128105521160329)) (node (lf 50033618231379) (lf 114361557975096) (lf 50033618231379) (lf 50033618231379)) (lf 1108019664322756792)) (node (node (lf 86321394720901) (lf 138549404860480) (lf 86321394720901) (lf 86321394720901)) (node (lf 133602945163411) (lf 14362001472) (lf 133602945163411) (lf 133602945163411)) (lf 16980385949) (lf 3162371)) (node (node (lf 85771907383428) (lf 131951059927056) (lf 85771907383428) (lf 85771907383428)) (node (lf 1126003273486450858) (lf 9002956938666584981512) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 16175145191) (lf 3440961)) (node (node (lf 10537312397) (lf 774704902110019612) (lf 10537312397) (lf 10537312397)) (node (lf 1035945575395639430) (lf 1622086) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 9445818464107210014928) (lf 3457393))) (node (node (node (lf 9597689991) (lf 981877088682983464) (lf 9597689991) (lf 9597689991)) (node (lf 102815948431499) (lf 131952938975276) (lf 102815948431499) (lf 102815948431499)) (node (lf 64327403610181) (lf 118760409858116) (lf 64327403610181) (lf 64327403610181)) (lf 16846250171)) (node (node (lf 11745239183) (lf 963883580894396494) (lf 11745239183) (lf 11745239183)) (node (lf 1387172460931514388) (lf 119860592590926) (lf 1387172460931514388) (lf 1387172460931514388)) (lf 1925349) (lf 3440913)) (node (node (lf 963870385950048390) (lf 11274616856) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362575901) (lf 114358605185036) (lf 4362575901) (lf 4362575901)) (lf 16846250155) (lf 3162443)) (node (node (lf 1237135) (lf 8264979100320919928860) (lf 1237135) (lf 1237135)) (node (lf 15906463941) (lf 118759604551736) (lf 15906463941) (lf 15906463941)) (lf 16443662547) (lf 3359103))) (node (node (node (lf 9740061023700435124228) (lf 13087653934) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1351112876580225036) (lf 123156980039726) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 135804116164807) (lf 7969930289725995352120) (lf 135804116164807) (lf 135804116164807)) (lf 17249050861)) (node (node (lf 10035389081661512712200) (lf 783705503086870544) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 828762948696850582) (lf 138553498501216) (lf 828762948696850582) (lf 828762948696850582)) (lf 7315693637) (lf 3440927)) (node (node (lf 6107144219) (lf 100061195714584) (lf 6107144219) (lf 6107144219)) (node (lf 1135011022429847708) (lf 111060607123476) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 16175177901) (lf 3359063)) (node (node (lf 123156108116112) (lf 927827290783072284) (lf 123156108116112) (lf 123156108116112)) (node (lf 1695823) (lf 134154378182736) (lf 1695823) (lf 1695823)) (lf 2023543) (lf 756694357259911184)))) (node (node (node (node (lf 1204359) (lf 10939269144) (lf 1204359) (lf 1204359)) (node (lf 8486285992611741450374) (lf 123156577386536) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15101206735) (lf 118758665027626) (lf 15101206735) (lf 15101206735)) (lf 17248985305)) (node (node (lf 15944059559947) (lf 1135009371618508858) (lf 15944059559947) (lf 15944059559947)) (node (lf 131403384971407) (lf 102260219052090) (lf 131403384971407) (lf 131403384971407)) (lf 16846119115) (lf 2105473)) (node (node (lf 12013723795) (lf 837748699823554576) (lf 12013723795) (lf 12013723795)) (node (lf 67623924949035) (lf 114358336749576) (lf 67623924949035) (lf 67623924949035)) (lf 16040911047) (lf 3522863)) (node (node (lf 10478020867438799962124) (lf 16912449560) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 11953940565910645915652) (lf 9002956945263654748180) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 62129722695761) (lf 3342691))) (node (node (node (lf 9463472261) (lf 85767544659996) (lf 9463472261) (lf 9463472261)) (node (lf 1044936279962468488) (lf 837764094328520748) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 133605092909203) (lf 134152767569976) (lf 133605092909203) (lf 133605092909203)) (lf 8389615723)) (node (node (lf 10537279629) (lf 1597524) (lf 10537279629) (lf 10537279629)) (node (lf 1089971177395601554) (lf 16912449600) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 1585337444088873040) (lf 3285391)) (node (node (lf 85771907383428) (lf 783712100156669976) (lf 85771907383428) (lf 85771907383428)) (node (lf 1548349) (lf 81373255860236) (lf 1548349) (lf 1548349)) (lf 16175145129) (lf 3547567)) (node (node (lf 270363) (lf 783712101364776988) (lf 270363) (lf 270363)) (node (lf 50033081278475) (lf 1769560) (lf 50033081278475) (lf 50033081278475)) (lf 1153054011731804368) (lf 3277173))) (node (node (node (lf 11208351879) (lf 1134999476013858856) (lf 11208351879) (lf 11208351879)) (node (lf 129205167055019) (lf 1008900880974118956) (lf 129205167055019) (lf 129205167055019)) (node (lf 12544182333624451366932) (lf 114362765934666) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 68727329366077)) (node (node (lf 11745222791) (lf 117658683621460) (lf 11745222791) (lf 11745222791)) (node (lf 65424633258007) (lf 14362001492) (lf 65424633258007) (lf 65424633258007)) (lf 1990887) (lf 3375385)) (node (node (lf 48929945329673) (lf 819749693805658136) (lf 48929945329673) (lf 48929945329673)) (node (lf 68723839311901) (lf 97866467393556) (lf 68723839311901) (lf 68723839311901)) (lf 68727060930667) (lf 3359055)) (node (node (lf 2214830097) (lf 85767544635420) (lf 2214830097) (lf 2214830097)) (node (lf 15906463885) (lf 114361826410556) (lf 15906463885) (lf 15906463885)) (lf 16846315731) (lf 3506559))) (node (node (node (lf 79174032212100) (lf 927841589735833654) (lf 79174032212100) (lf 79174032212100)) (node (lf 130304812884139) (lf 9298167915131978907694) (lf 130304812884139) (lf 130304812884139)) (node (lf 1108004270018969750) (lf 9002983988851651575868) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 16980549821)) (node (node (lf 88520417976457) (lf 79170474541072) (lf 88520417976457) (lf 88520417976457)) (node (lf 1107986125593821334) (lf 1008926169741606996) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 15638241477) (lf 3162407)) (node (node (lf 6107389979) (lf 927843783054671896) (lf 6107389979) (lf 6107389979)) (node (lf 11806492703664571351072) (lf 129752305074196) (lf 11806492703664571351072) (lf 11806492703664571351072)) (lf 9298240007368016167084) (lf 3359067)) (node (node (lf 1368227) (lf 1080949679992766492) (lf 1368227) (lf 1368227)) (node (lf 114912858300615) (lf 134155988795496) (lf 114912858300615) (lf 114912858300615)) (lf 2023667) (lf 89619861864464)))) (node (node (node (node (lf 1335435) (lf 123156241842200) (lf 1335435) (lf 1335435)) (node (lf 31338833174537) (lf 963862685006069800) (lf 31338833174537) (lf 31338833174537)) (node (lf 123709085573265) (lf 103366038880306) (lf 123709085573265) (lf 123709085573265)) (lf 16443449529)) (node (node (lf 9887652990688889487364) (lf 1597504) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 130853629149326) (lf 1135009369000771642) (lf 130853629149326) (lf 130853629149326)) (lf 1843419) (lf 8657969249)) (node (node (lf 14161436819) (lf 963849490866372624) (lf 14161436819) (lf 14161436819)) (node (lf 103916399648923) (lf 118756383326216) (lf 103916399648923) (lf 103916399648923)) (lf 15503777959) (lf 3506487)) (node (node (lf 103914386186389) (lf 123151745450008) (lf 103914386186389) (lf 103914386186389)) (node (lf 12027736546106338197510) (lf 103365233573926) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 13577380161132323242064) (lf 3178861))) (node (node (node (lf 13221601413) (lf 1134996726765027356) (lf 13221601413) (lf 13221601413)) (node (lf 25841543503883) (lf 963864884029161516) (lf 25841543503883) (lf 25841543503883)) (node (lf 1089990970752647314) (lf 114361826410556) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 8255135803)) (node (node (lf 6346382602072256233604) (lf 15033983072) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3825623061) (lf 138546787287104) (lf 3825623061) (lf 3825623061)) (lf 12987084341976047943712) (lf 3211529)) (node (node (lf 5838675991) (lf 10469212184) (lf 5838675991) (lf 5838675991)) (node (lf 68723839311931) (lf 107761535320076) (lf 68723839311931) (lf 68723839311931)) (lf 7181262891) (lf 3260741)) (node (node (lf 221199) (lf 6863008536317934354460) (lf 221199) (lf 221199)) (node (lf 15772278987) (lf 101167015591986) (lf 15772278987) (lf 15772278987)) (lf 7852679251) (lf 3449251))) (node (node (node (lf 13356032135) (lf 11544059948) (lf 13356032135) (lf 13356032135)) (node (lf 8633859947400709554314) (lf 837765192497971246) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48934106587207) (lf 134154512400466) (lf 48934106587207) (lf 48934106587207)) (lf 14020102025498824900668)) (node (node (lf 1187857) (lf 981902377450422358) (lf 1187857) (lf 1187857)) (node (lf 11437512781245968597014) (lf 16912449620) (lf 11437512781245968597014) (lf 11437512781245968597014)) (lf 1925283) (lf 3522841)) (node (node (lf 84628054144109948558278664) (lf 963864884028997656) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 68723570745373) (lf 118757188632596) (lf 68723570745373) (lf 68723570745373)) (lf 13429788191944845590572) (lf 3539279)) (node (node (lf 4362346521) (lf 1134992876326354972) (lf 4362346521) (lf 4362346521)) (node (lf 1941713) (lf 115461874925636) (lf 1941713) (lf 1941713)) (lf 2007157) (lf 10939293760))) (node (node (node (lf 92368641532036) (lf 1008906383028650038) (lf 92368641532036) (lf 92368641532036)) (node (lf 129754989961386) (lf 1008906378532094006) (lf 129754989961386) (lf 129754989961386)) (node (lf 48934106603545) (lf 8707908145663846449220) (lf 48934106603545) (lf 48934106603545)) (lf 1056887)) (node (node (lf 720655664502898824) (lf 85771570872336) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 3825655833) (lf 6789032397843495747592) (lf 3825655833) (lf 3825655833)) (lf 1099008067021611204) (lf 3424553)) (node (node (lf 12550627475) (lf 5637668888) (lf 12550627475) (lf 12550627475)) (node (lf 581699) (lf 6936804515414115024916) (lf 581699) (lf 581699)) (lf 7449731119) (lf 3318163)) (node (node (lf 30239724216359) (lf 774711499179786280) (lf 30239724216359) (lf 30239724216359)) (node (lf 131405532684431) (lf 103365233573926) (lf 131405532684431) (lf 131405532684431)) (lf 16577880279) (lf 89619862028304))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1134996725959720976) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005338443943) (lf 100066832859176) (lf 127005338443943) (lf 127005338443943)) (node (lf 1071970524325265550) (lf 7453367402570055188518) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 16577896681)) (node (node (lf 5033517067) (lf 13087752250) (lf 5033517067) (lf 5033517067)) (node (lf 1433647) (lf 131953610063926) (lf 1433647) (lf 1433647)) (lf 15034163414) (lf 2105595)) (node (node (lf 936836693155217544) (lf 8264898028930557345808) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 4362543129) (lf 7748299118475156291592) (lf 4362543129) (lf 4362543129)) (lf 7986798663) (lf 3375405)) (node (node (lf 1286173) (lf 138546787123224) (lf 1286173) (lf 1286173)) (node (lf 1663171) (lf 9002857866071852417044) (lf 1663171) (lf 1663171)) (lf 16040943823) (lf 3490145))) (node (node (node (lf 1089541) (lf 819744752848519196) (lf 1089541) (lf 1089541)) (node (lf 101716168335497) (lf 783720897457799212) (lf 101716168335497) (lf 101716168335497)) (node (lf 132506252353681) (lf 107764488110136) (lf 132506252353681) (lf 132506252353681)) (lf 1153056760913527000)) (node (node (lf 95117487743115) (lf 119857706909760) (lf 95117487743115) (lf 95117487743115)) (node (lf 7718002739) (lf 1008908577555513402) (lf 7718002739) (lf 7718002739)) (lf 16980336797) (lf 2105585)) (node (node (lf 46731190542357) (lf 9664364560) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001260109995) (lf 9002893888271801679880) (lf 138001260109995) (lf 138001260109995)) (lf 1621353597059760168) (lf 3350935)) (node (node (lf 10805813397) (lf 1135030259721961496) (lf 10805813397) (lf 10805813397)) (node (lf 1035945575865442498) (lf 1507384) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 132507192074449) (lf 3285391))) (node (node (node (lf 4764803079) (lf 11275624488) (lf 4764803079) (lf 4764803079)) (node (lf 102816082665643) (lf 11543412780) (lf 102816082665643) (lf 102816082665643)) (node (lf 64327135158341) (lf 134153036005436) (lf 64327135158341) (lf 64327135158341)) (lf 16846315739)) (node (node (lf 5301985295) (lf 16912449603) (lf 5301985295) (lf 5301985295)) (node (lf 7852236857) (lf 1135039055815114816) (lf 7852236857) (lf 7852236857)) (lf 942187) (lf 3293453)) (node (node (lf 12282159239) (lf 1008892084880637976) (lf 12282159239) (lf 12282159239)) (node (lf 68723570860077) (lf 107761535320076) (lf 68723570860077) (lf 68723570860077)) (lf 16040943819) (lf 3227975)) (node (node (lf 1319055) (lf 102265050841116) (lf 1319055) (lf 1319055)) (node (lf 1712331) (lf 134152364916786) (lf 1712331) (lf 1712331)) (lf 7718199347) (lf 3416479))) (node (node (node (lf 22541129293829) (lf 1080958479508570156) (lf 22541129293829) (lf 22541129293829)) (node (lf 59927477723179) (lf 1080959575597252654) (lf 59927477723179) (lf 59927477723179)) (node (lf 119311441748119) (lf 9002857882564526833714) (lf 119311441748119) (lf 119311441748119)) (lf 16980598973)) (node (node (lf 10035389073414974177288) (lf 1080987066810892384) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 135802102669479) (lf 131956025983066) (lf 135802102669479) (lf 135802102669479)) (lf 7852597349) (lf 3522845)) (node (node (lf 1269787) (lf 1008901980485435416) (lf 1269787) (lf 1269787)) (node (lf 103916332482716) (lf 103364025614356) (lf 103916332482716) (lf 103916332482716)) (lf 132507057823917) (lf 3391829)) (node (node (lf 10805813393) (lf 123155772080156) (lf 10805813393) (lf 10805813393)) (node (lf 15906414733) (lf 129755660517446) (lf 15906414733) (lf 15906414733)) (lf 16980549875) (lf 131952334995523)))) (node (node (node (node (lf 1335429) (lf 94568939094040) (lf 1335429) (lf 1335429)) (node (lf 127005875364007) (lf 11274977320) (lf 127005875364007) (lf 127005875364007)) (node (lf 62127843434513) (lf 101166478721066) (lf 62127843434513) (lf 62127843434513)) (lf 16577798329)) (node (node (lf 13624500363) (lf 981886984287633466) (lf 13624500363) (lf 13624500363)) (node (lf 1360147563759845390) (lf 9298122883533751631926) (lf 1360147563759845390) (lf 1360147563759845390)) (lf 14698569931) (lf 2056431)) (node (node (lf 10403094675) (lf 95667175669776) (lf 10403094675) (lf 10403094675)) (node (lf 12416630952) (lf 97865662087176) (lf 12416630952) (lf 12416630952)) (lf 16577798375) (lf 3440943)) (node (node (lf 85835946946058649289785356) (lf 14630469656) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1459212463387459588) (lf 7969903248337021779988) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 16040714415) (lf 3195235))) (node (node (node (lf 1409392645) (lf 13087506460) (lf 1409392645) (lf 1409392645)) (node (lf 101166412513416) (lf 8264961094718503436332) (lf 101166412513416) (lf 101166412513416)) (node (lf 63227757748243) (lf 118759604551736) (lf 63227757748243) (lf 63227757748243)) (lf 1153056760108089528)) (node (node (lf 95117487743109) (lf 13825761358) (lf 95117487743109) (lf 95117487743109)) (node (lf 133603213598867) (lf 14630469696) (lf 133603213598867) (lf 133603213598867)) (lf 2072733) (lf 3187075)) (node (node (lf 85771907383428) (lf 138548129792016) (lf 85771907383428) (lf 85771907383428)) (node (lf 1126003273486450842) (lf 8707836055084459556872) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 15638257833) (lf 3473729)) (node (node (lf 12684861589) (lf 94568469331996) (lf 12684861589) (lf 12684861589)) (node (lf 8486466157489704943750) (lf 1654858) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1153054011731837160) (lf 3482023))) (node (node (node (lf 10134560903) (lf 1008898686447255592) (lf 10134560903) (lf 10134560903)) (node (lf 129205167038635) (lf 138550008840236) (lf 129205167038635) (lf 129205167038635)) (node (lf 48933972254741) (lf 134153572876356) (lf 48933972254741) (lf 48933972254741)) (lf 16846119099)) (node (node (lf 13892722831) (lf 981897979403911246) (lf 13892722831) (lf 13892722831)) (node (lf 31339772796967) (lf 123159127523406) (lf 31339772796967) (lf 31339772796967)) (lf 1990885) (lf 3457297)) (node (node (lf 31337759301641) (lf 92364614205464) (lf 31337759301641) (lf 31337759301641)) (node (lf 8389140541) (lf 118756651761676) (lf 8389140541) (lf 8389140541)) (lf 15772246187) (lf 3195211)) (node (node (lf 87971266216078) (lf 9297996768450533867548) (lf 87971266216078) (lf 87971266216078)) (node (lf 13624713357) (lf 129754720993336) (lf 13624713357) (lf 13624713357)) (lf 16443662515) (lf 3383707))) (node (node (node (lf 9740061028098481635332) (lf 837769597188259894) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11068532865973856059404) (lf 131953073193006) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1108004270019068102) (lf 7969876248729490063420) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 17249050813)) (node (node (lf 79724190736521) (lf 79169132363792) (lf 79724190736521) (lf 79724190736521)) (node (lf 1107986675685277862) (lf 138554572243056) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 7852564549) (lf 3473695)) (node (node (lf 3959644179) (lf 1008906378532012056) (lf 3959644179) (lf 3959644179)) (node (lf 1135011022429847708) (lf 114359142055956) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 16980484325) (lf 3408215)) (node (node (lf 1335331) (lf 963856087936303132) (lf 1335331) (lf 1335331)) (node (lf 44535523139655) (lf 118761349382226) (lf 44535523139655) (lf 44535523139655)) (lf 7986896951) (lf 774708755769425936)))) (node (node (node (node (lf 1335431) (lf 4496818200) (lf 1335431) (lf 1335431)) (node (lf 8486322021408760414342) (lf 131952670539816) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 16174948559) (lf 6936777505910978658346) (lf 16174948559) (lf 16174948559)) (lf 17248985273)) (node (node (lf 15944059559941) (lf 524323) (lf 15944059559941) (lf 15944059559941)) (node (lf 131403384938639) (lf 963872580610555962) (lf 131403384938639) (lf 131403384938639)) (lf 138003407855819) (lf 8658067569)) (node (node (lf 14161207443) (lf 9664200720) (lf 14161207443) (lf 14161207443)) (node (lf 11585104750433446281242) (lf 134149546344456) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 16040911015) (lf 3424565)) (node (node (lf 10478020865789331144716) (lf 113255335444504) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 125357547602052) (lf 8707836061681529323540) (lf 125357547602052) (lf 125357547602052)) (lf 111225898279995991999184976) (lf 3178857))) (node (node (node (lf 10000343173) (lf 963859940924637212) (lf 10000343173) (lf 10000343173)) (node (lf 127555698237576) (lf 9297996777246626889772) (lf 127555698237576) (lf 127555698237576)) (node (lf 1089990970954113218) (lf 107764756545596) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 8389615707)) (node (node (lf 11611021453) (lf 14362894422) (lf 11611021453) (lf 11611021453)) (node (lf 1089973376418857106) (lf 113255335444544) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 1585320401054597152) (lf 3293443)) (node (node (lf 10470203524) (lf 819740897712504856) (lf 10470203524) (lf 10470203524)) (node (lf 4362575931) (lf 1146892) (lf 4362575931) (lf 4362575931)) (lf 1080992019110461608) (lf 3178821)) (node (node (lf 270359) (lf 95667980976156) (lf 270359) (lf 270359)) (node (lf 12175328513094792527882) (lf 1900648) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 1153054011597586640) (lf 3309941))) (node (node (node (lf 13355835527) (lf 819749701120606252) (lf 13355835527) (lf 13355835527)) (node (lf 129205167022219) (lf 1135001672419541036) (lf 129205167022219) (lf 129205167022219)) (node (lf 12544308436063486623764) (lf 118760812511306) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 114852675792889672658419772)) (node (node (lf 13892706439) (lf 119857706909780) (lf 13892706439) (lf 13892706439)) (node (lf 65424633159703) (lf 14630469716) (lf 65424633159703) (lf 65424633159703)) (lf 1892547) (lf 3408153)) (node (node (lf 48932092846101) (lf 94562295316504) (lf 48932092846101) (lf 48932092846101)) (node (lf 4094009373) (lf 103364025614356) (lf 4094009373) (lf 4094009373)) (lf 68727060930661) (lf 3408207)) (node (node (lf 4362346525) (lf 963856087936139292) (lf 4362346525) (lf 4362346525)) (node (lf 1712325) (lf 118759872987196) (lf 1712325) (lf 1712325)) (lf 16846315699) (lf 89619861889040))) (node (node (node (lf 756683911430455428) (lf 100066497560630) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 130303739125901) (lf 7896044233139708969014) (lf 130303739125901) (lf 130303739125901)) (node (lf 1108003719927611542) (lf 7969939303522319876164) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16980484285)) (node (node (lf 114908697043081) (lf 1008885487810838544) (lf 114908697043081) (lf 114908697043081)) (node (lf 1515577) (lf 1080987063388209236) (lf 1515577) (lf 1515577)) (lf 16443613413) (lf 3227943)) (node (node (lf 10537361555) (lf 102260219002904) (lf 10537361555) (lf 10537361555)) (node (lf 1441222253865304096) (lf 134150351650836) (lf 1441222253865304096) (lf 1441222253865304096)) (lf 1957999) (lf 3391835)) (node (node (lf 1400995) (lf 1134992876326518812) (lf 1400995) (lf 1400995)) (node (lf 131405666967751) (lf 134156257230956) (lf 131405666967751) (lf 131405666967751)) (lf 2023655) (lf 10939924496)))) (node (node (node (node (lf 1597579) (lf 131952334995480) (lf 1597579) (lf 1597579)) (node (lf 57728185999399) (lf 1008898681950863400) (lf 57728185999399) (lf 57728185999399)) (node (lf 132505178595473) (lf 114361155321906) (lf 132505178595473) (lf 132505178595473)) (lf 17248887001)) (node (node (lf 9887652997286160605194) (lf 113260637044800) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 130853629116558) (lf 12482936890) (lf 130853629116558) (lf 130853629116558)) (lf 16980386011) (lf 8657969217)) (node (node (lf 7748434236364146507923) (lf 981863889644290064) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138001394393267) (lf 129751499767816) (lf 138001394393267) (lf 138001394393267)) (lf 9076870068535266164902) (lf 3359035)) (node (node (lf 10537361557) (lf 131948912214040) (lf 10537361557) (lf 10537361557)) (node (lf 12027736550504384708614) (lf 114360350015526) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 13577380161132323209296) (lf 3195245))) (node (node (node (lf 13221666949) (lf 774711505823563816) (lf 13221666949) (lf 13221666949)) (node (lf 32438747488267) (lf 981879282807078956) (lf 32438747488267) (lf 32438747488267)) (node (lf 8929206034056095482002) (lf 115461338054716) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16980599027)) (node (node (lf 1171471) (lf 16107462768) (lf 1171471) (lf 1171471)) (node (lf 7852204083) (lf 1008923970718318656) (lf 7852204083) (lf 7852204083)) (lf 15101272273) (lf 3293449)) (node (node (lf 3691175955) (lf 927827290380009496) (lf 3691175955) (lf 3691175955)) (node (lf 4094124077) (lf 108861046964236) (lf 4094124077) (lf 4094124077)) (lf 16040960235) (lf 3293509)) (node (node (lf 188431) (lf 819740898383806492) (lf 188431) (lf 188431)) (node (lf 13893197963) (lf 103366038880306) (lf 13893197963) (lf 13893197963)) (lf 7852679219) (lf 3187075))) (node (node (node (lf 1122313) (lf 13087637548) (lf 1122313) (lf 1122313)) (node (lf 8633913990596238000266) (lf 11677466670) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 65426781003799) (lf 127557845188696) (lf 65426781003799) (lf 65426781003799)) (lf 139105067245805)) (node (node (lf 9346855575561) (lf 1080981569252753494) (lf 9346855575561) (lf 9346855575561)) (node (lf 101717107957927) (lf 123159664394326) (lf 101717107957927) (lf 101717107957927)) (lf 1990851) (lf 3375389)) (node (node (lf 84628054252200188107210772) (lf 1008900880973791256) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 103916399599773) (lf 134150351650836) (lf 103916399599773) (lf 103916399599773)) (lf 16175177963) (lf 3211601)) (node (node (lf 6509830169) (lf 113260167282716) (lf 6509830169) (lf 6509830169)) (node (lf 1712269) (lf 118760409858116) (lf 1712269) (lf 1712269)) (lf 68727329415253) (lf 1335363))) (node (node (node (lf 1138699) (lf 1080963977066709046) (lf 1138699) (lf 1138699)) (node (lf 129753983303820) (lf 1080963973643763766) (lf 129753983303820) (lf 129753983303820)) (node (lf 53332287348761) (lf 9003056050843736145988) (lf 53332287348761) (lf 53332287348761)) (lf 1056879)) (node (node (lf 7674566190327676371080) (lf 702640712344371216) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 35737953558569) (lf 81372987424776) (lf 35737953558569) (lf 35737953558569)) (lf 7986815079) (lf 3162411)) (node (node (lf 14698111123) (lf 117653516058648) (lf 14698111123) (lf 14698111123)) (node (lf 614467) (lf 7674674278363839266836) (lf 614467) (lf 614467)) (lf 16175194347) (lf 3375457)) (node (node (lf 88859811084653856798556166) (lf 94569274638376) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1071971074416656582) (lf 108862791794726) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 16577880247) (lf 963859940119330832))))) (node (node (node (node (node (lf 1106053) (lf 85764256006168) (lf 1106053) (lf 1106053)) (node (lf 100616656707719) (lf 11274813480) (lf 100616656707719) (lf 100616656707719)) (node (lf 1712209) (lf 7674728331454972461094) (lf 1712209) (lf 1712209)) (lf 16577896665)) (node (node (lf 11476770955) (lf 927843788759089210) (lf 11476770955) (lf 11476770955)) (node (lf 25841409253391) (lf 138550679928886) (lf 25841409253391) (lf 25841409253391)) (lf 1794139) (lf 2105591)) (node (node (lf 1204243) (lf 774698305040252944) (lf 1204243) (lf 1204243)) (node (lf 3825541145) (lf 7969660047360073564168) (lf 3825541145) (lf 3825541145)) (lf 7986798631) (lf 3391789)) (node (node (lf 15944730714125) (lf 13825064984) (lf 15944730714125) (lf 15944730714125)) (node (lf 1728707) (lf 7748515297854340235284) (lf 1728707) (lf 1728707)) (lf 16040943791) (lf 3514795))) (node (node (node (lf 872488965) (lf 837759151358033948) (lf 872488965) (lf 872488965)) (node (lf 128105521160359) (lf 95669054717996) (lf 128105521160359) (lf 128105521160359)) (node (lf 1080987069898670224) (lf 108863999754296) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 1153056760913526968)) (node (node (lf 9731940491) (lf 123156241842240) (lf 9731940491) (lf 9731940491)) (node (lf 102816619585683) (lf 13825065024) (lf 102816619585683) (lf 102816619585683)) (lf 2072801) (lf 2105569)) (node (node (lf 5704458261) (lf 119856431841296) (lf 5704458261) (lf 5704458261)) (node (lf 138001260109979) (lf 7969885227341442498568) (lf 138001260109979) (lf 138001260109979)) (lf 1621357445551800360) (lf 3375425)) (node (node (lf 12684894365) (lf 92369446043676) (lf 12684894365) (lf 12684894365)) (node (lf 963883583311200390) (lf 1540156) (lf 963883583311200390) (lf 963883583311200390)) (lf 141303419347177) (lf 3375473))) (node (node (node (lf 2617434119) (lf 13087604776) (lf 2617434119) (lf 2617434119)) (node (lf 96218878664843) (lf 119858310889516) (lf 96218878664843) (lf 96218878664843)) (node (lf 46734814781461) (lf 114362363281476) (lf 46734814781461) (lf 46734814781461)) (lf 16846315707)) (node (node (lf 9731956875) (lf 16913031292) (lf 9731956875) (lf 9731956875)) (node (lf 7852204053) (lf 13825114190) (lf 7852204053) (lf 7852204053)) (lf 106994141370981130044981282) (lf 3326221)) (node (node (lf 14429642887) (lf 1080949679992307736) (lf 14429642887) (lf 14429642887)) (node (lf 68723570860061) (lf 108861046964236) (lf 68723570860061) (lf 68723570860061)) (lf 16040943787) (lf 3260743)) (node (node (lf 1269911) (lf 837755298235498524) (lf 1269911) (lf 1269911)) (node (lf 15906513099) (lf 103366441533496) (lf 15906513099) (lf 15906513099)) (lf 16577896691) (lf 3506557))) (node (node (node (lf 22541666230281) (lf 1135001675037114412) (lf 22541666230281) (lf 22541666230281)) (node (lf 59926403964941) (lf 11677630510) (lf 59926403964941) (lf 59926403964941)) (node (lf 135804250415303) (lf 7674692312553558081592) (lf 135804250415303) (lf 135804250415303)) (lf 17249050869)) (node (node (lf 10035389081661512728588) (lf 1135039058432458864) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 100617327796375) (lf 138553095848026) (lf 100617327796375) (lf 100617327796375)) (lf 7047258181) (lf 3359007)) (node (node (lf 1946378259) (lf 100059853537304) (lf 1946378259) (lf 1946378259)) (node (lf 138551150198956) (lf 107762072190996) (lf 138551150198956) (lf 138551150198956)) (lf 16980517101) (lf 3424597)) (node (node (lf 15100813469) (lf 131951865233436) (lf 15100813469) (lf 15100813469)) (node (lf 1941645) (lf 118761215164496) (lf 1941645) (lf 1941645)) (lf 16980549861) (lf 89619861536784)))) (node (node (node (node (lf 1597573) (lf 100066497314840) (lf 1597573) (lf 1597573)) (node (lf 6715398561535624495238) (lf 117659019165736) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 62128917192721) (lf 103365502009386) (lf 62128917192721) (lf 62128917192721)) (lf 16577667257)) (node (node (lf 7453250302387237781643) (lf 1008908582051905594) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 9298239977124063477814) (lf 96218744414351) (lf 96218744414351)) (lf 16846119123) (lf 2023663)) (node (node (lf 12013707411) (lf 819734301314039824) (lf 12013707411) (lf 12013707411)) (node (lf 1531963) (lf 103363220307976) (lf 1531963) (lf 1531963)) (lf 15638257863) (lf 3457327)) (node (node (lf 10477894764999764770828) (lf 15033171992) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1459221259480481796) (lf 7969930269934786052116) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 8855513644349823500462) (lf 3228003))) (node (node (node (lf 4630618117) (lf 85767544397852) (lf 4630618117) (lf 4630618117)) (node (lf 127555698237606) (lf 837764092986343468) (lf 127555698237606) (lf 127555698237606)) (node (lf 102158438002440724053245970) (lf 127555697705016) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 1153055660596461752)) (node (node (lf 9731940485) (lf 13826023502) (lf 9731940485) (lf 9731940485)) (node (lf 837769598262853778) (lf 15033172032) (lf 837769598262853778) (lf 837769598262853778)) (lf 138553499271324) (lf 3219847)) (node (node (lf 10470203538) (lf 1008885487811330064) (lf 10470203538) (lf 10470203538)) (node (lf 1126003273486385306) (lf 9002983960264349253640) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 16175145189) (lf 3506497)) (node (node (lf 12684861581) (lf 774704903452196892) (lf 12684861581) (lf 12684861581)) (node (lf 1663051) (lf 1704016) (lf 1663051) (lf 1663051)) (lf 1085498367919587536) (lf 3506545))) (node (node (node (lf 11208302727) (lf 1080956280485314600) (lf 11208302727) (lf 11208302727)) (node (lf 129204227498123) (lf 963864884029325356) (lf 129204227498123) (lf 129204227498123)) (node (lf 64327403610133) (lf 118760544075846) (lf 64327403610133) (lf 64327403610133)) (lf 9298289549712696230074)) (node (node (lf 11745222795) (lf 1008919577168183374) (lf 11745222795) (lf 11745222795)) (node (lf 30239992635415) (lf 131955220676686) (lf 30239992635415) (lf 30239992635415)) (lf 1876131) (lf 3490065)) (node (node (lf 48929945346057) (lf 963862685005709336) (lf 48929945346057) (lf 48929945346057)) (node (lf 35738221912093) (lf 127552744914956) (lf 35738221912093) (lf 35738221912093)) (lf 9224444023324234301610) (lf 3244363)) (node (node (lf 1318945) (lf 10469507100) (lf 1318945) (lf 1318945)) (node (lf 1941707) (lf 134152767569976) (lf 1941707) (lf 1941707)) (lf 16577880275) (lf 3408255))) (node (node (node (lf 92918464454791) (lf 100066497396790) (lf 92918464454791) (lf 92918464454791)) (node (lf 1351139265865949196) (lf 138550143057966) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 972895731106496662) (lf 9002893916859104002108) (lf 972895731106496662) (lf 972895731106496662)) (lf 16980549869)) (node (node (lf 114908697059469) (lf 9663873040) (lf 114908697059469) (lf 114908697059469)) (node (lf 1107986675685277846) (lf 9298167932724164952142) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 15906709733) (lf 3490079)) (node (node (lf 6107127827) (lf 1080963973643681816) (lf 6107127827) (lf 6107127827)) (node (lf 138551150084252) (lf 115458653700116) (lf 138551150084252) (lf 138551150084252)) (lf 15906676909) (lf 3424599)) (node (node (lf 319523) (lf 981870486714220572) (lf 319523) (lf 319523)) (node (lf 12322920481182758551566) (lf 134154512400466) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 7986667575) (lf 819744752043212816)))) (node (node (node (node (lf 1597575) (lf 1335320) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 138549740404776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027448465) (lf 6936804527508742930474) (lf 14027448465) (lf 14027448465)) (lf 16443580633)) (node (node (lf 24740957921293) (lf 1335360) (lf 24740957921293) (lf 24740957921293)) (node (lf 96218677297294) (lf 1008908577555349562) (lf 96218677297294) (lf 96218677297294)) (lf 138003407855771) (lf 8658067553)) (node (node (lf 12013756563) (lf 927820693310537744) (lf 12013756563) (lf 12013756563)) (node (lf 11585104750433446215706) (lf 101164197019656) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 16577781959) (lf 3359031)) (node (node (lf 10478020867438799912972) (lf 963883575726948376) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1630279) (lf 9002983966861419020308) (lf 1630279) (lf 1630279)) (lf 13577380161132323242088) (lf 3211625))) (node (node (node (lf 13221568645) (lf 981874339434151964) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 11543248940) (lf 1400875) (lf 1400875)) (node (lf 981902380672499858) (lf 108864268189756) (lf 981902380672499858) (lf 981902380672499858)) (lf 8389615675)) (node (node (lf 11610988677) (lf 14631329882) (lf 11610988677) (lf 11610988677)) (node (lf 8929061901273685835922) (lf 123151745450048) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1585337444088872992) (lf 3318163)) (node (node (lf 1237015) (lf 837755296490422296) (lf 1237015) (lf 1237015)) (node (lf 35738222026797) (lf 101164465455116) (lf 35738222026797) (lf 35738222026797)) (lf 7315742795) (lf 3195205)) (node (node (lf 270351) (lf 783712102706954268) (lf 270351) (lf 270351)) (node (lf 12175328519691862294538) (lf 1933420) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 1990771) (lf 3252619))) (node (node (node (lf 11208417415) (lf 837764099630121004) (lf 11208417415) (lf 11208417415)) (node (lf 6862972516324592599178) (lf 8265105209906579554348) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12544308436063486509076) (lf 118761215164496) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 14020102025499227619388)) (node (node (lf 13892968591) (lf 131952334995540) (lf 13892968591) (lf 13892968591)) (node (lf 11437233557518980268054) (lf 15033172052) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 1892515) (lf 3424537)) (node (node (lf 48932092846089) (lf 11543085080) (lf 48932092846089) (lf 48932092846089)) (node (lf 8389107757) (lf 107762072190996) (lf 8389107757) (lf 8389107757)) (lf 68727060930605) (lf 3457359)) (node (node (lf 6509830173) (lf 1008892084880932892) (lf 6509830173) (lf 6509830173)) (node (lf 15906513093) (lf 127555966140476) (lf 15906513093) (lf 15906513093)) (lf 16309182643) (lf 92369916026920))) (node (node (node (lf 92368171745412) (lf 963870386754863158) (lf 92368171745412) (lf 92368171745412)) (node (lf 130304812884109) (lf 8043618185729653817398) (lf 130304812884109) (lf 130304812884109)) (node (lf 1777753) (lf 9002956971651933814852) (lf 1777753) (lf 1777753)) (lf 9445872513900345131196)) (node (node (lf 114909770817677) (lf 1080943082922508304) (lf 114909770817677) (lf 114909770817677)) (node (lf 4362543159) (lf 1135030259721961556) (lf 4362543159) (lf 4362543159)) (lf 15906676933) (lf 3309863)) (node (node (lf 10537361547) (lf 1080966172666970136) (lf 10537361547) (lf 10537361547)) (node (lf 1441222253865271328) (lf 6936777493816350752788) (lf 1441222253865271328) (lf 1441222253865271328)) (lf 7584211023) (lf 3490139)) (node (node (lf 1466531) (lf 8855446047466539712540) (lf 1466531) (lf 1466531)) (node (lf 114912858267791) (lf 6936741474914936373286) (lf 114912858267791) (lf 114912858267791)) (lf 2023639) (lf 13087408144)))) (node (node (node (node (lf 1335443) (lf 138549404860440) (lf 1335443) (lf 1335443)) (node (lf 57727112241161) (lf 1080956277062533160) (lf 57727112241161) (lf 57727112241161)) (node (lf 16175079633) (lf 115460666966066) (lf 16175079633) (lf 16175079633)) (lf 17248886969)) (node (node (lf 9887652997285959254020) (lf 5637668899) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1071952929991475342) (lf 123157785346106) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 15101288605) (lf 8657838145)) (node (node (lf 1220629) (lf 1008885487811166224) (lf 1220629) (lf 1220629)) (node (lf 103916399583387) (lf 134149546344456) (lf 103916399583387) (lf 103916399583387)) (lf 1908841) (lf 3391803)) (node (node (lf 10537361549) (lf 1080981565829988376) (lf 10537361549) (lf 10537361549)) (node (lf 127008023109831) (lf 1392682) (lf 127008023109831) (lf 127008023109831)) (lf 13577380161132188991568) (lf 3244397))) (node (node (node (lf 882786900221427845) (lf 819747502097350696) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 58827831894059) (lf 1008900880973955116) (lf 58827831894059) (lf 58827831894059)) (node (lf 48933972369477) (lf 118759872987196) (lf 48933972369477) (lf 48933972369477)) (lf 16980599019)) (node (node (lf 1140973575) (lf 16107724912) (lf 1140973575) (lf 1140973575)) (node (lf 4094058517) (lf 1080981565829988416) (lf 4094058517) (lf 4094058517)) (lf 1153045214162190496) (lf 3326217)) (node (node (lf 5838921751) (lf 85767544340504) (lf 5838921751) (lf 5838921751)) (node (lf 4094124061) (lf 91268860657676) (lf 4094124061) (lf 4094124061)) (lf 16846266603) (lf 3342661)) (node (node (lf 1288047087359016974) (lf 819740899725983772) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 14698504331) (lf 107764085456946) (lf 14698504331) (lf 14698504331)) (lf 7986896979) (lf 3219847))) (node (node (node (lf 22541129293831) (lf 927836092177694764) (lf 22541129293831) (lf 22541129293831)) (node (lf 8633913991695749628042) (lf 927837185984954414) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 65426780905495) (lf 134154915053656) (lf 65426780905495) (lf 65426780905495)) (lf 16980599029)) (node (node (lf 44531361882121) (lf 1135024764781297750) (lf 44531361882121) (lf 44531361882121)) (node (lf 101717107957911) (lf 131955757547606) (lf 101717107957911) (lf 101717107957911)) (lf 1990819) (lf 3391773)) (node (node (lf 84628054252196339615170568) (lf 95661806960664) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 139100906021037) (lf 91269397528596) (lf 139100906021037) (lf 139100906021037)) (lf 16980484331) (lf 3244369)) (node (node (lf 4362346513) (lf 10469670940) (lf 4362346513) (lf 4362346513)) (node (lf 15906513037) (lf 127556503011396) (lf 15906513037) (lf 15906513037)) (lf 8389566579) (lf 113260637044803))) (node (node (node (lf 2885787659) (lf 1135007172595253302) (lf 2885787659) (lf 2885787659)) (node (lf 1062952877763674252) (lf 12214501430) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 53332287332377) (lf 9003074065242245660740) (lf 53332287332377) (lf 53332287332377)) (lf 1007735)) (node (node (lf 936828446616682632) (lf 8264843985735028801552) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 35737953558553) (lf 81372987424776) (lf 35737953558553) (lf 35737953558553)) (lf 7047274567) (lf 3244331)) (node (node (lf 12550627467) (lf 119852807749656) (lf 12550627467) (lf 12550627467)) (node (lf 680003) (lf 7748461254658811691028) (lf 680003) (lf 680003)) (lf 16175194343) (lf 3408225)) (node (node (lf 88859811120682653817520134) (lf 8264916056523206393896) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 936862535504150670) (lf 114360350015526) (lf 936862535504150670) (lf 936862535504150670)) (lf 16577781975) (lf 981874338628845584))))) (node (node (node (node (node (lf 1138821) (lf 85766403489816) (lf 1138821) (lf 1138821)) (node (lf 127005875314855) (lf 92364614402088) (lf 127005875314855) (lf 127005875314855)) (node (lf 62128917192783) (lf 8560199068592405823526) (lf 62128917192783) (lf 62128917192783)) (lf 16577896633)) (node (node (lf 11476787339) (lf 102265520816186) (lf 11476787339) (lf 11476787339)) (node (lf 61026049810471) (lf 1008906378532257846) (lf 61026049810471) (lf 61026049810471)) (lf 1558312547387064346) (lf 2105583)) (node (node (lf 5570207763) (lf 94567664025616) (lf 5570207763) (lf 5570207763)) (node (lf 35737953443865) (lf 9002677715489687502856) (lf 35737953443865) (lf 35737953443865)) (lf 6912794663) (lf 3359023)) (node (node (lf 33537051025421) (lf 688152) (lf 33537051025421) (lf 33537051025421)) (node (lf 1613893) (lf 7969876226739257507860) (lf 1613893) (lf 1613893)) (lf 16040911055) (lf 3539297))) (node (node (node (lf 1409359877) (lf 89620667170844) (lf 1409359877) (lf 1409359877)) (node (lf 128104447402121) (lf 819749694476828716) (lf 128104447402121) (lf 128104447402121)) (node (lf 1728595) (lf 111063023042616) (lf 1728595) (lf 1728595)) (lf 1153056760913395896)) (node (node (lf 10537246859) (lf 131952334995520) (lf 10537246859) (lf 10537246859)) (node (lf 133603213631667) (lf 688192) (lf 133603213631667) (lf 133603213631667)) (lf 1843357) (lf 17248952545)) (node (node (lf 5704491029) (lf 123154966773776) (lf 5704491029) (lf 5704491029)) (node (lf 846779546229620890) (lf 7969930263337716285448) (lf 846779546229620890) (lf 846779546229620890)) (lf 1621357445551783976) (lf 3408193)) (node (node (lf 103914386137229) (lf 756690504942682140) (lf 103914386137229) (lf 103914386137229)) (node (lf 1035941177349128326) (lf 1605700) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 132507057856721) (lf 3408241))) (node (node (node (lf 4765048839) (lf 963862690173468712) (lf 4765048839) (lf 4765048839)) (node (lf 129204361732267) (lf 123156845821996) (lf 129204361732267) (lf 129204361732267)) (node (lf 64327135158293) (lf 115461874925636) (lf 64327135158293) (lf 64327135158293)) (lf 16846250203)) (node (node (lf 9731956871) (lf 113260637093966) (lf 9731956871) (lf 9731956871)) (node (lf 7852236821) (lf 117661569302606) (lf 7852236821) (lf 7852236821)) (lf 1892581) (lf 3375377)) (node (node (lf 14429905047) (lf 774711497837576216) (lf 14429905047) (lf 14429905047)) (node (lf 4362575917) (lf 111060070252556) (lf 4362575917) (lf 4362575917)) (lf 16846250187) (lf 3293511)) (node (node (lf 1269903) (lf 7896044218846057807900) (lf 1269903) (lf 1269903)) (node (lf 1663173) (lf 114361557975096) (lf 1663173) (lf 1663173)) (lf 16846332147) (lf 3539325))) (node (node (node (lf 9739988966106397196292) (lf 11678277678) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 59927477723149) (lf 119858445107246) (lf 59927477723149) (lf 59927477723149)) (node (lf 119311441649815) (lf 9002857885863061717048) (lf 119311441649815) (lf 119311441649815)) (lf 141304224719037)) (node (node (lf 10035389081661512728584) (lf 702640708586242064) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 135801968418983) (lf 131956428636256) (lf 135801968418983) (lf 135801968418983)) (lf 7852630117) (lf 3408159)) (node (node (lf 3959660571) (lf 12214255640) (lf 3959660571) (lf 3959660571)) (node (lf 138551150198940) (lf 108861583835156) (lf 138551150198940) (lf 138551150198940)) (lf 139104396091565) (lf 3539285)) (node (node (lf 15100813457) (lf 138548935098396) (lf 15100813457) (lf 15100813457)) (node (lf 1062963874826322060) (lf 127557308317776) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 138554908754148) (lf 734172510832263184)))) (node (node (node (node (lf 1138823) (lf 4295254040) (lf 1138823) (lf 1138823)) (node (lf 8486322024707362447522) (lf 119858042454056) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1513271052884099088) (lf 114360618450986) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 17248985321)) (node (node (lf 1155085) (lf 1080966176089964602) (lf 1155085) (lf 1155085)) (node (lf 131403384971431) (lf 12482773050) (lf 131403384971431) (lf 131403384971431)) (lf 14698569883) (lf 140754267586798)) (node (node (lf 14161191059) (lf 100065222246416) (lf 14161191059) (lf 14161191059)) (node (lf 32439015923739) (lf 107761266884616) (lf 32439015923739) (lf 32439015923739)) (lf 15638257831) (lf 3506479)) (node (node (lf 10478020867438799962132) (lf 16107044888) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 11953940565910645915652) (lf 7969939277134040809492) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1974385) (lf 3309923))) (node (node (node (lf 4630683653) (lf 89620667334684) (lf 4630683653) (lf 4630683653)) (node (lf 127554691580040) (lf 102266124582956) (lf 127554691580040) (lf 127554691580040)) (node (lf 120410953375891) (lf 129754720993336) (lf 120410953375891) (lf 120410953375891)) (lf 2056315)) (node (node (lf 95118293082253) (lf 1335380) (lf 95118293082253) (lf 95118293082253)) (node (lf 1089973376620322978) (lf 16107044928) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 1843297) (lf 3227907)) (node (node (lf 10000416900) (lf 774704900767711256) (lf 10000416900) (lf 10000416900)) (node (lf 1126002723126591642) (lf 81373255860236) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 15638241449) (lf 3522881)) (node (node (lf 6936696433977169445004) (lf 9297933718055750565916) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 58829979639883) (lf 1720402) (lf 58829979639883) (lf 58829979639883)) (lf 1153054011731837136) (lf 3539313))) (node (node (node (lf 13355786375) (lf 1080956277062393896) (lf 13355786375) (lf 13355786375)) (node (lf 102816082649227) (lf 981879282807242796) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327135043605) (lf 134153707094086) (lf 64327135043605) (lf 64327135043605)) (lf 2072701)) (node (node (lf 13892706443) (lf 1080977171206242382) (lf 13892706443) (lf 13892706443)) (node (lf 65424633258023) (lf 138552290541646) (lf 65424633258023) (lf 65424633258023)) (lf 1925351) (lf 3522833)) (node (node (lf 31337759285257) (lf 1008898681950502936) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723839311917) (lf 1212436) (lf 68723839311917) (lf 68723839311917)) (lf 1941613) (lf 3293515)) (node (node (lf 2214830105) (lf 927827290380304412) (lf 2214830105) (lf 2214830105)) (node (lf 1663117) (lf 107764756545596) (lf 1663117) (lf 1663117)) (lf 16577880243) (lf 3473791))) (node (node (node (lf 92918464454789) (lf 13087719478) (lf 92918464454789) (lf 92918464454789)) (node (lf 103915460059277) (lf 8265069182209072152622) (lf 103915460059277) (lf 103915460059277)) (node (lf 1108004270019068054) (lf 7969930291925018607676) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 139104664527037)) (node (node (lf 114908697059465) (lf 927820693310210064) (lf 114908697059465) (lf 114908697059465)) (node (lf 1107986675685179542) (lf 1008923970718318676) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 16443580645) (lf 3522847)) (node (node (lf 6107127819) (lf 102258876825624) (lf 6107127819) (lf 6107127819)) (node (lf 1441187618913452064) (lf 118757188632596) (lf 1441187618913452064) (lf 1441187618913452064)) (lf 16980484269) (lf 3211609)) (node (node (lf 352291) (lf 1008892084881096732) (lf 352291) (lf 352291)) (node (lf 12322920481182758518798) (lf 134154915053656) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 13798700558169410289718) (lf 837759150552727568)))) (node (node (node (node (lf 1204363) (lf 1597464) (lf 1204363) (lf 1204363)) (node (lf 1384489) (lf 8855364989270316662824) (lf 1384489) (lf 1384489)) (node (lf 132506252353743) (lf 7453331375972059414570) (lf 132506252353743) (lf 132506252353743)) (lf 16443580601)) (node (node (lf 9887580933094851559428) (lf 548928) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 130853629149350) (lf 1080966172667019322) (lf 130853629149350) (lf 130853629149350)) (lf 1126020317460381850) (lf 8658067521)) (node (node (lf 14161240211) (lf 79170474868752) (lf 14161240211) (lf 14161240211)) (node (lf 103916399648939) (lf 103363220307976) (lf 103916399648939) (lf 103916399648939)) (lf 16577781927) (lf 3424567)) (node (node (lf 86322065875085) (lf 981897974504865816) (lf 86322065875085) (lf 86322065875085)) (node (lf 12027664488512300269574) (lf 1359910) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 13577312605488510992464) (lf 3309929))) (node (node (node (lf 10000375941) (lf 1080953531236483100) (lf 10000375941) (lf 10000375941)) (node (lf 32438747504683) (lf 94563637657644) (lf 32438747504683) (lf 32438747504683)) (node (lf 1089988771729391762) (lf 111063291478076) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 8255332443)) (node (node (lf 11611119757) (lf 15033720928) (lf 11611119757) (lf 11611119757)) (node (lf 4094107699) (lf 131948912214080) (lf 4094107699) (lf 4094107699)) (lf 1585337444088807456) (lf 3350935)) (node (node (lf 3691192343) (lf 85766202163224) (lf 3691192343) (lf 3691192343)) (node (lf 35738222026781) (lf 103363488743436) (lf 35738222026781) (lf 35738222026781)) (lf 7315742763) (lf 3227973)) (node (node (lf 221207) (lf 8264925057125391384604) (lf 221207) (lf 221207)) (node (lf 14698537163) (lf 1998964) (lf 14698537163) (lf 14698537163)) (lf 7986913395) (lf 3309943))) (node (node (node (lf 13355901063) (lf 94568939257900) (lf 13355901063) (lf 13355901063)) (node (lf 8633913991695816810658) (lf 819750793988456494) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1761367) (lf 127557308317776) (lf 1761367) (lf 1761367)) (lf 14020102025499227553852)) (node (node (lf 7600842263877932630150) (lf 138549404860500) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11437512781245968695318) (lf 16107044948) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 1990891) (lf 3490073)) (node (node (lf 84626873552489231146975240) (lf 94563637493784) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8389107741) (lf 114359142055956) (lf 8389107741) (lf 8389107741)) (lf 13429734148749317144620) (lf 3490127)) (node (node (lf 2214797329) (lf 1080949679992602652) (lf 2214797329) (lf 2214797329)) (node (lf 14027366541) (lf 134153036005436) (lf 14027366541) (lf 14027366541)) (lf 9224480056519836713138) (lf 94568939282476))) (node (node (node (lf 92368641532038) (lf 981884785264377910) (lf 92368641532038) (lf 92368641532038)) (node (lf 103365704237196) (lf 12214337590) (lf 103365704237196) (lf 103365704237196)) (node (lf 53332287348821) (lf 9002983993249698086980) (lf 53332287348821) (lf 53332287348821)) (lf 1056891)) (node (node (lf 114909770817673) (lf 702640711002193936) (lf 114909770817673) (lf 114909770817673)) (node (lf 3825655849) (lf 76974940848136) (lf 3825655849) (lf 3825655849)) (lf 16443547845) (lf 3326247)) (node (node (lf 12550643867) (lf 524312) (lf 12550643867) (lf 12550643867)) (node (lf 565315) (lf 7969795161945964691476) (lf 565315) (lf 565315)) (lf 7584210991) (lf 3539291)) (node (node (lf 1368103) (lf 9298239962830412316700) (lf 1368103) (lf 1368103)) (node (lf 131405532717255) (lf 101166210285606) (lf 131405532717255) (lf 131405532717255)) (lf 2023607) (lf 927831143100301328)))) (node (node (node (node (lf 1597587) (lf 756694358065217564) (lf 1597587) (lf 1597587)) (node (lf 57728185999369) (lf 1134999473396285480) (lf 57728185999369) (lf 57728185999369)) (node (lf 15101206673) (lf 134152364916786) (lf 15101206673) (lf 15101206673)) (lf 17248755897)) (node (node (lf 9887652997286160605188) (lf 5637693504) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1466419) (lf 131953878499386) (lf 1466419) (lf 1466419)) (lf 2072795) (lf 2105597)) (node (node (lf 1946329107) (lf 1080943082922835984) (lf 1946329107) (lf 1946329107)) (node (lf 138001394393259) (lf 7674674271766769500168) (lf 138001394393259) (lf 138001394393259)) (lf 1621357445551800420) (lf 3440955)) (node (node (lf 12684861595) (lf 1080983764853276696) (lf 12684861595) (lf 12684861595)) (node (lf 118211393151111) (lf 108863060230186) (lf 118211393151111) (lf 118211393151111)) (lf 132507192107241) (lf 3309933))) (node (node (node (lf 1105927) (lf 837761900606865448) (lf 1105927) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 1135001672419377196) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 64327403610195) (lf 127555966140476) (lf 64327403610195) (lf 64327403610195)) (lf 16980599003)) (node (node (lf 3154255887) (lf 16912449571) (lf 3154255887) (lf 3154255887)) (node (lf 7852236851) (lf 1008926169741606976) (lf 7852236851) (lf 7852236851)) (lf 843877) (lf 3178765)) (node (node (lf 12282159251) (lf 963856087935844376) (lf 12282159251) (lf 12282159251)) (node (lf 8389107771) (lf 101164465455116) (lf 8389107771) (lf 8389107771)) (lf 15906726091) (lf 3162439)) (node (node (lf 1319067) (lf 7896026204447548293148) (lf 1319067) (lf 1319067)) (node (lf 129206509461643) (lf 114361155321906) (lf 129206509461643) (lf 129206509461643)) (lf 7986896947) (lf 3375485))) (node (node (node (lf 22541666164743) (lf 94568939421740) (lf 22541666164743) (lf 22541666164743)) (node (lf 1417261) (lf 963865983540789294) (lf 1417261) (lf 1417261)) (node (lf 12618104419557713788950) (lf 134155988795496) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 139105067245757)) (node (node (lf 44532435656717) (lf 1080983768276009050) (lf 44532435656717) (lf 44532435656717)) (node (lf 135802102669491) (lf 138552827412566) (lf 135802102669491) (lf 135802102669491)) (lf 8929278100447367282850) (lf 3473693)) (node (node (lf 84628054252200188107210760) (lf 11677319192) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 139100906021021) (lf 6936723450620822208532) (lf 139100906021021) (lf 139100906021021)) (lf 15906726061) (lf 3162451)) (node (node (lf 6509830161) (lf 117658213859356) (lf 6509830161) (lf 6509830161)) (node (lf 1941701) (lf 129755526299716) (lf 1941701) (lf 1941701)) (lf 8389566549) (lf 117658683621443))) (node (node (node (lf 5033271307) (lf 102265520652346) (lf 5033271307) (lf 5033271307)) (node (lf 1062952877763674252) (lf 117659958689846) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1549291054346960920) (lf 9002984000946279481426) (lf 1549291054346960920) (lf 1549291054346960920)) (lf 1007727)) (node (node (lf 936836693155233932) (lf 92368640737296) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 31339772715033) (lf 7231790284410349322248) (lf 31339772715033) (lf 31339772715033)) (lf 7047274535) (lf 3309867)) (node (node (lf 14698111115) (lf 123151745286168) (lf 14698111115) (lf 14698111115)) (node (lf 1614019) (lf 7231970434992514236436) (lf 1614019) (lf 1614019)) (lf 16175194319) (lf 3440993)) (node (node (lf 100617059377319) (lf 95668786282536) (lf 100617059377319) (lf 100617059377319)) (node (lf 1071971074416656526) (lf 118758396592166) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 16577781943) (lf 1008895936393117712))))))
set_option maxRecDepth 524288 in
private def p25418 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c123c5c7cb0f151ace3e586b28ee31f2c3b847698f961da23a8c7cb0ea11c6e3e5871a8e2b1f2c38a47a38f461ec23aec7b50eb91d363da874c8d831ed4360476f8f7a1dba3adc7bd0eb51e263dd87888d531eec354475f8f761d7a340c7cf0d011e463e686808f1f1f44340478b8f921a022f7c7b70bdd13163c584c48f131e2426246ef8f221312376c78f098906f637681bc8dd71bac0de46e98dde06f2372c6e903791ace37281bc80071acc00146af8d5e000a354c6a900051b760ea84b70efa1f0c36e8167031e1f0431a86550ef61f2c38d82c106250ed61bd83b4970b07845c2439386fe0e4a6a3c1f11a8d35360f98d4c9a970e146a54d1383be344a675c69d19d51e3629c878c87230ddc1c84ce186f233826b6c4f1195d09560f9825484b307cc12c425783e6095a1e0c383078132660fa8c9888670e14219421383e2084a107c1f1041d08560f8821484b707cc12d42ad83ea0ab2158c1f5056110ee1c2843a886b0e1421a420d83e208321d4c38107510ad60fa82b4855f07d415742b383ea0aca12ec1f304b90eae1c083aa874f0e041d343a387020e8a1d2c381074910e61c284389a5b07cc6964ce383ea338a660c1f1198135ae2c085b09ad302c468c4d67820201441084d6582b6358e3bf86d58f721b52373c6e703791be63dc86f88e2f1ee438b4d6180a2072a6afc5810b5535760328b149a7705dc0d747b38e761eca149c68f0526072a639c0d1019a00821c7c377071d2e3e269801504212e1634e84b49407280c21f844d08922e12501ca03088e110c5c34a03971e113c63942ff85fe34ec4a482fd140534ee1838d3a85ff25dc53b82ff140910de1c284369ab70d346a74d59819204b26abc1d50f0e063c371c7310dc5353e0f08d4e9aab05c431c8d538852121a63bc64106510e4e01a839298eb15f42bd84de97132e2463b844118e910de2ea84369aa31a842b3867498b3312c5b9844518b110de08c84369a9f1a7425a8cef06e535361c1854b09bd1c0639187009a97043c21c4d499a8a351e02682129a8b145c289868e9a87099c5994d41870a043c21b4d3f8c820caa673c6a119cd34f61c284369a77259c17d89769a7313f4021852300d634de3cb86bb8ef21aea69ac03300e934ce1c0850d074d34c60f8850f041d1ade05f828a8b7f14142df82cf098a07f435b87909a5f19041964d2d8a96022c12d4d2b83c602bc07f4d219a42348a694c4e50a45349e14b8d258b12161426f438b86ee0e2a691c1ef00fa0902690ccb70d7d347e5b08b1502a230aa68ec6890d0618aa64dc5c70b960cba35ac37b0a721ad43c6c1ef0106090239dc7790e751c1e26784d10c991bf626484cb0c991bce28c8c9a8d97049c0c7413b881a077c34c8577017e0c343bd87810f961eac37287070f921b2c3d48d1b0516039407385990b3608d427f804100fa009429b84e104821bfc37e87790f6a1acc3c686f3000613140fe813b0bd606f434081630c5e0cb268dc577017e0a223d3c7c10f861e9a68cc0c901fd345e2bb85550b31345634b83709a271a6420684b699bb01f466e479589ce1e52688ccfb0d3e1a3a67cc1e719f108fe305861d0d1d040e041823e81fb040c0e180fc9a1f032c07d4bdf97be139c5f04d0d80520e3403386b98d721cd2685c029071934261c0805301aa0eaa683c02119420aa41764d05994600840b981ca9a071c94680c7cb0e0d33fe3be8cfd8f861b7267dc63d0c76137a67cc0c9020108460f88210993707c464d448982d2122267bc5770b35322e06a8c8a99eb032407e4cf383c233ac678c4b719df1cb43c1c7850f0533b617d8ceb83c20dd2674c63902e20c4a673c57b0d1d3396325868e99c7175408c82b099b7131466d855899c3141c023839a99bf022426a84d3099e09740bc80208d731ef435c462d8b0216ba314c62d0d0a18a266ec02501ba026266dc7990f761e2266cc3e104f5335e2c885350aad335618e81ca99a70e342ac87370f3b1ed43ce4cd18c02051c17647498e921eec3994ccf801e001c0384ccd81e601c21c8c4eb005e113c1c84ccb8b4a167c3474cc98c02051c2374cc78c06183c3474cc5882604ce2bf85ae825b160414d407982660024096407780f2001403b4cc38c12186c3474cc18a1e08941708055042516ce65c81288b5b16b434385b2997f14d42ac4cbd89be16342e3868e9973042c08481ca8de3148c65c86f09917162c1ff474f8b16100a37bc1f519151ade35b86f68e8f1de43a346fb8e9e1bea39fc7bb0e911aae355873e99771cfc65cc7bb0f2532de3dd86fa8e831d043a547958ca215623b0c01702511ac635887608d5b1ab43ca4cb58a4613042f047418d5a1d0235ac3b30d6a1bfa659c7490e9f1eec3cc46b58d6a1d3a658c7bb0de132be1bf8392995b13fc2914cab821e04c2654c0e9194f1e04652c7ab0d95328e0a08145004132860a1813f0041327e05f80e6993b16bc27685b0993701641094c99821a0ac264bc06d00de008264ac09501c1324e5998bb504ca2e72648c33b1521322e08685cb05612f360f884d1054e08525dccbb919162f32647cbc717a20adc5df4c8b99162f5a5dccbb905860adc5e14c8d97460b0c5db4c8b85762eea5e6cbc517732f3415f8bb8988331042c88c3e9913014402a81ca990f00dc0984c8584c62e72641c1e106e1) (q (ReplayFast.packedGroup 6 0xe9c7594eb583e607c414b4eb3886211ca758c6a30a6216aa2e7c5d30b9d3abe31a86569c8b00846398e449d5b07440c84eab85320a6c123820309bd3aa60f384230d4e12f2703c0c31c0d3a9e342868d0b553a9635c838a9d471a943134ea1818a031c0104e9f9b2e0dd274ec5ff05e1387e0ef84091c3d3a6e2f6813d05b13a6638b871e9b730d146dc4e97880e279274ac415074d19662aa86589d27051c2394de183b6378208bc6331ae1044e08b811303953a4601a80749d1f001c00780749d1b07641a5869706060dc2745c17703953a260bb832c9d0f11f46a74e858d3215547314e2b84b2160c7154e83816203f2740c58b01aa10023d9c4eb071a1ecc2f04e7f82ea369e0678da69ca304f47284db7846e36da73ec1a1197139ee18a83731cf31c743934e77810a39d271ace35071939d62a082589b2707846c94e7386c215bc05b82809a7f05dc69f4e7183ba346c34d8d010e4a0dd2365c1690d9539be06081d1081239b66f98ca7994e0392708ce1101c939ae02081fc9ca7162c7294e69852a399e0e482f09ccb04840e7818e9cc718cc32b4e61806601c272fc13f05d139763aa87809cb70a846744e5985420c4a72bc10d055939560a384709ae31a546b84e5381aa0a6a728c5ed05ad34b66458d2d1af11f3601987cd00e133b634981d10aaa02546764e4f827a17b46854e4d82f6072a725c7c70321392637087209b73059c31a8db903211b9636a86e49c8f00dc05c4e45848a0a62721c169090d131635684c49c7f07fc14b82950d1a38fa720c1ff053638fe0e482ee9c7b146402c83a885ef07e417b8bf69c77090c6bcc0d51af138e604c8e378d8a1cf20b2c2410082000c37f411f823e059271ac5231c671ab439a4d0f88fa2e12638c0b11a1d31ae0198d0d00412e066388b81089e31aa718c1c7020138be1a68e229c5b1b5439483749c57152c1ff4d8b839e048c0b08d8b031936460f08d909c5304340974e1984923862713c1230319389603280e69c470dcc0c88e218dc21cb270fc0c101c932563538c949c3b1a842b3862c9c37082470cc2a5004105ce0b98175192d385e0548d049bdf059c6f74e1582e605d40104def868a37ba709c0b30501384665286ea9c1f1dcc3a94e018aee02fc3ac87510d9e1c443d28e009c1b15dc05f877b0f02340465287a91c03346c70080e48f431b143d04e0b846e3032704c5f90d1d381e2bc83ec9c0b191419585cf8b9e1a3a701c5790511380613285989bff1cb43c184b89bfb00b404e4dfb809e01c26fcc54904b937de324832c9beb0d4434b83729be71a5425b4cf78f021ea4652877b1a0202fc2bb8cf70d6e08740734df18d160cb26f7c6350629378e2c080c90b62378c0804ded89ee32ba6f5c6971bd30dcc6f3c6571bcb1ec43934de3844e04b26c3cd870b31378625c8d6302bd377e356879a9bbb0a5414d858504b5376e68086c6815701bc05580fc9bb30dc436b815e9baf32841774dd581860fba6e9c64b092d05960b2818e99ff075420680951a2633fc3c081b9194a03926e8c0ab014600826e7c5690b5937362068d909b1f15d46c74dcb817e37261b98d9701c937163228dc49b8f031c0804dc582f20aac1974dbf8aee36fa6e1c0c91b83090c14c4dbf9b361ebc2cc4dbd8ee21b6a6ddc3c107cd36e632b87c78dc61f1a6dbc1710c720c5236fc1910dbe03926dac25d04f536ce0648d2a9b6301341084d719ae212da6d7c50f042136b609c815e9b5715d41f64da98e461f1267fc1d519fd369e1dd808c9b4b0edc6454d858c6a1edc2bb82370f4a340438d8d850511368e05880fe9b4306ec0ab4d9f8f5a166a33dc123031d16760ac86d90eed165e2ce867b0b2d36760ea84b69b37074c6ccc69b06e5365e366872c9b2b032414c4d938d3a0dca67fcd1319fe06426bdc0c91af5364634e8cf106e5363e06083ec9b1b1ea42cd47af8e5e1eba6c5ccfd0da53626183836e9b0f35f425c46d78dae1cb26c2c1b90629360e0b486331aa5360624c84329aff12dc6bec7830f5935ee2c082989af3162c14c4d778af20a2a36fcca50dbd35d620f84bc9ae718cc24347a78f4e195a6b8c6570f621df26b7cd131a93329c0734701843a2eca377c7010ddd345e09c815a9a1b012402581ca8ddb000c3764ca9881a32a46894d0b837a1e3a676c0e50b321b3c3d74ce78afe100266ec6330911334e06080e6996b2e9c2758bb6993f110c5b24c958ad218b25c4c581052d1f4608c85d505651f3e00287cd802204c23e5c08f01f91f2632a84e70cad1f0e1bb8cd28f83138c65a45bf83da16fa3dec1f11a911eee1bb8d0c8f73280c5c447b78d26345a3dac1d119291eae31e8ce68d6b020c35a478586ee342a081c53902051de61328cdc8eeb1a74676424183de0902398c1dd193d0e6e1bc839a83fb07b40fe41fb83da07ea1d9c37b07650e361bb838c87130ddc1c4442d86fa10b21cbc379072d0e661bc83988dd31cc4374472f8e621cba388c7310e211b6639886d88d9f1cc436741bd8f0a06f2370c7850dc11d5e3c287568e471e143ba46cd8f0a1b3236bc7850dad1b1639186c48d7b1c8c35e40038ef2000a361c7790d851ea63d587a88eab1eac3aa470d8f561c323b2c7b90ec91c4e3dc87128edb1ee43b647b18f861f023b9c7c30ee51d8e3e187628e3b1f0c38e47058f86) (ReplayFast.packedGroup 6 0x55a0c9c4a506d905860c981b1032905760b081b302b940a60db818e8dbb1a5436e5027874e034414a41fb8a0e011c37a81fa9fe334647f84a83955e2a0c17e898ea04b05e464b5023835a0db2810cbe9058a2d5a80fc05504253fc67f880fe9bb307646ec501d8fa20bc280dc04b08e540664a481211349405e24f8aaaa02b0604197500b80b208427fec05520152c4e0668ffc96172c2c5895013956e34dc5794fff838e3ffc14a501180ae119c1d4500f809a012c1784f47800a3d1a806c30313f11d1e51a830312a91bd637a874719c1402e1708212a01304844d5500780521f0a69bc1e11a6d0fce1f98059074d401638b8e9aa007010c77e5001804e2c3a6bac1e71ae93ffe18e80891bb93ff604282949ff704847fccd6509713fde092815a9feb056c0db818a9fe7072407c4ff1819616326ffcb8519de320a69bc69d1bfe320a034cd3700d13fbe27f8e349fdb005c05c409f81620db204dcf270d8a1cf47e84001813e000404d46b980521ae27f5c04f1a651ae603486b90f093fa60f180b101f13f9e06482948b271e043d4859286ab0d545584fe5946a0d2c5254fe3851e1632519cfe306960ccc5194fe3945a0cfc51f4fe183c604027efc1bf038e03e27eec1e3035d3f6e02783a68a4314841c64fd9821e3eb27ebc3f31f553f560f180f89fa7022412c4e3589ca38d277cc37b1df1391675a8e449d5734947554e1b83ea386a683c4db1a0d1f0e27487c29f3f07747cf4f0989c23c227e8c02d0719196634986589b7f1a6c6df4d85868636126e5c1dd1b951b7619f86dc9f9f13a41c44faf8a123eba7e6c1151f353e3e0ef8f8e9f9700b41c74cbf89d232fa66bc4e119ad37360ef8dcc9b13075c6c44fa782863e9a638c41518e139ae10e8e6a9d6717e47594df583a637d27e4c1d51be5040e0f7810299071a746414e7784e639da673c0cb19cd3f1e0df81c701fd3f167e28fc711220cdc41c4fc786720d444124fc590fe22a41a288269f8707d40f983651f830db40bb832e9f7f13943c24fbd8776033c1fe4fbb806604ba72ac6011ca93ee6284850b0d1d0fbe25b8e5d07dd2b26570892508122b227dbc03500e13ed6346868b0bae31d27d9c05707493ade00881411d6d3ec62a183c09f5f14ec27684de9f5b128421c4fab8a220e9a7d4c05303953e9e10282ee843f087c5d94fa591da11f44914fa395d22b6423e89909f432d6415e8bc09f3f0dbc68186b69f3b078c06381ca9f37173c1594f998196072a7cbc1d902b53e560e981dd03b2239a4bccf95024e04844bc4f95926e04944e84f938b06137a7c8c68b07fd3e3e05f840d194e344a717c1d50d3a38ba679c69d19e53e362aa86930b313e2e060840b0aea0fba7c4c08504b53e1e34f86229f0b079c21180fe98e3078c6384f838aea3cda3c3c1690f0d3e060ea818e8f0f07540c8472f8f0e1cbc6754f7f834e02141378e469efb01340384f7b95a211ec56a4f79800a32ba7bbc08504b13dd60268e909ee70b6c1574ca983be32a27b8c3031edf056c719c6d706e134a67198d289edb1cf4362807c9ed715941b64f69835601e27b3c10d02510e661f583989ecb1e6439f83b29ec7193c2564f618a82096a7afc1e10d3a0dd46778b849ebb00246574f5b8dca05627acc03304463cca7abc4f5195d3d562a085709ea7172c7a8c10d05653c862e58f2095bb2b6c2038adc8733011c28383989e9f359425a4f4d8116152c1e04f4b8ce212b27a4c5cb05653d1e00780b89e8b12ac03c4f439bca194a7a0c31706c93cfe18b83629c07030c7014f3d8d8212da3b7c76f0e693cee34d857503ba102c79ccd8d06e93cde34c840d1a261b066be859a8d5f1b043574d8d9b1a1caa79acde50ca93cce02680749e63013c1d24f2f8c9606041964de98d2e18cc6f44f2d83e208b274bce9713b53cae351862a8a4338cc2904b0b96160b0457d4f2984b2133c1084f2780fe0262792cf230d461a3a791c5f509053c8618b82b2876701fc29a83b29e0b13f47824f1f8a6e09946914e6b89fe39aa78ec2db05613a4e3008e929e371a7425b4e2383a6388a78cc67106cd3c5e3368f1589e6179a789c15100d53c4629b85589d9713cc7654f0f9a521e5c39d8388999b00c46664f0d86a228ca785c01705593c160218f049e1316442904f0780d234dc290452389fa148a782c3eb07313c0e27e85209e0302743d08cbe8e831d041d94eff8dfe1b0c7694efd80520e3c35c80689df70a0413b854104b93be629c86ef0f191af635e806a9def06ac0954ef5800a00440974ef389fa38d2778c2af055a1344777c011042901f603e80989ddb152c045825c9dd71ab429144c5898a148a3a2c53907651ac621686b10e893ba606181bc9dcf146402c82149dcb1184771c04f07513b86041853907693b7e03f809c9dbb12ec2414ccd809e333276dc1190baa0ad276cc03b1ad93b5e21080fe9dab172c1574ed380fa0272768c1a900f13b3e00b812e9bdb00ec6f64ecd8352321a765c5c90cda179a764c4fd00860e6a763c4fd1a5135062308d409d8b118428683a89d87043c0974ec1807632ba75fc4f707253af627883929d7717246a54eb98aee1662673c41b19cd372631a878a959b0cfc1a58a8e92531a6c0ee8dc8924324a44908acb0816249a490c40d080e2482494c929159a10245734eb789a2))) (q (q (ReplayFast.packedGroup 6 0x3162838c5a301f93f8e06480f88ddf144c10741038a721bbc0814d7f8d3235fc2cc4b21964244ea510c4791441164e34c8593096d31762898fe2989741c45244bf1946a33cc5234b2996423662591d0b7131d2c863d78c9e8e8b020c3a246ed808e1bb2583c1f304f1211e2758bf090132024423847b10952c0e289821095ff2c8457f8b0308862c1a590cb21089e11145944b219646111c5904c4798ba113c5b74bd5989631242268b648e032c243808b9697333164223844f188d2c365868bd5043a2e628a9cad7158a101c56a4be790b22f9c45788b708fa20528a8c509229f13b4299514da12a38c40808f9921a13cf64bb8d5b88fa2a9a56dcadb08f226325cdc6991e792c465cd8b1097cf22dc44a8d5b10512e6e5f3821d1735452e14790cca22b07d488a51499f5645040088438a223010c0208bfa981317548884c0798120fac603512f89d22f7a642cc85174928be51789cd146a0d045474c85990a2ed2870d12f21c1451e34c86c09b371a6c6c68d9aa28b340470151439cba381a517d143069a0cdc517514393560cd44e150e1a1da43828a0c68d0a2241dc86c513f83c207644c6513d83b2074c49c4f8182d23e0289ccaad22722aba89dc69b06e929d60b4816714e9327e34d859896db327c5b64d7d9afa165a0acc1d902b144e62038aa49b0f1a646c34e27839e389a89bc1e10d3a12e46778d92a26b0f9407d45958d361654899c7af1b3140f6052903ca26307040e480fa81470914051827aa25f43b40ec81d3128544b605983e68f8f18d40b387c70cad44ae059902c9c930cf46748e490d9543f62a2825d21fa021c0e5512988122a92893c56921bd44960f98276a247333c12e51218fa23a4a0fec04703f9447e16d823294df030405f8a6e832b04840ca511d883a249a88dc1d9039e23da88cc1e10971445e206898ea22b44140104d61a1de358410a5113821a321a888c1190871443e86884729feb00c40384c69839e04847fa4b8d83ca12f2593cb27171a31a2886c3cd07f9442e84982f0a0bf1a2c346905ea21310841f350b7a16e2632883c33d151d4416088903aa2070924046502582fa409220cc1e70196106407f51018d360dc287fc2ed04460bc287ec08921d543ee26a84d90b190b5609b82d4a1f301e408d50f78a220eaa87ac5cb056143ce06583fca1e31a2c137832b21d543be02a90d4a1db07840ea81db126d43ae2a2825c971b053c5c650e983ce12f2873c1e3015e03e2872c6992051436628883a29fe707047f94c67898e43625bccc6716f20b046304a7f827204dc53f4d079f4e341a833d07520cd272e19983490696272a84ac1c12129438e13d828106b60972870c97f039e275286fc1f304f5437605980fc832b0d248528e210329436e13e832b04b94366264858ca1af0d244f346b989d21ae24fbc349069627da86ac68b0d0e4322869c32f06cd3c0e14782911e0542f685e906319a9434602983a6a19f107c07e50cd8a8a0962865c089039512c66be84b0a193351410a50c7824e250a718c1bf1c6143160f981f51146405443f50938382424a861c13505e143060b481bca17f359c17850bd8a8a095a85dc127127142e60908125137942de2038984a16b1a2c34383e50ce939a60f981f103ea39a2859c3490d9542c623e8954a15f216c42c84de9e9f1a547a750ad8cde179a855c071006a0f9a1f9c51107e542a62848532a14f004c1d350a583a60d241b850a383e208aa850c1df081212e284fc3e50b59427626884d70b19360e09181d906a23454394872d0daa1b846c1509b9f5611ca84cc1c108dd425e17682eb028608427e9c3291fa60caa844c695211142560e48100a127072407f508d8d161a34153908d05e1424621080fca11f0d2451a4f4f83b611f40928f4e9ac7358c25a508d838a0cba845c1e3019602c420a80fea11304848145087880a3a0a842c53b0ae1420e0f881f505d542062a28f76a053073c25a877f0efa1b5467e8d83a052056a3c8cd830c661dcc3c8507f894e01e27c9c5871f2541f609184b31ac6056283dc14720f63a4a7b7c3031edd26a61ab89a89edf07647b7507b8baa0bc27fdc13703b60be47fd507983fe0c2481b4f6f82420d247b7507788de11ac0a283a6a0eb0e141c0846aa0e707d41c285d509bd41c65238407148141be0188074a0db0b1c5f7506b85822f02834c05705e140260f981f11fcd24be8048957024e24ba833cca308e141962b09060a08711c4821846aa0c7021c12c5061884216b282fc497038a11ca6b2c1db026e359282ec6550f8f1f1c0c74dd98272376282dc71d0dcd416638b82d6a0af0d2c6ff4d679b62359a0b0c12302c11abe357809ca0ab0c5c12b5053883a16b26b2cd65096541460a382f088bf04f422f504f962637724f8c121024a27c26abcd57096d41360ff822c9207076c0eb8902a0972fa45ab82c1177d368e0f18da2a09310a422f504783c63e62822c0c92081410e0a08438a0830f94816503f838a0bc2678c3471a6d320e34e8cf119053ffe34c84b889631a642584f039ffe072a034c04300d23c0a81ec0ad19411b96372815a9c67076409083491c66057281dc115039540e60c08179087140de0a382ee9efb00d47be50359f7640ce0088070a063074c1a88d14a05f1dcc393502d83ce107c07f502b82d2392c73141b38242) (ReplayFast.packedGroup 6 0x152418f825c9d23013c748525b8afe455a5decbbd17c149660f39172a4af14ec29e868ea4ab13cc2e485e6a4a715b42af84dea4a327c40938944a49f38540f181cb01fe0284650524d8d3e18aa925c53b0a823652924c6a51719491e0a0923ca48b1a34343862a877f033c1df4c6d8bc6179426f4b8183ce03fa5bfcb8118da2dfc2248b8298db112c2268c6ca487096412a85490655490628a85f5075548fe2fb82f0a47b17d423751ed8d4647b28e7c541239d48ee1388e74848f135c1235239805e0e3291bc4e509fe148291ac6a10b6148ce140808504f148c6342868d0b61473e7b08257010e0a6a1dfc3bf07fd43de3e88cd0a18315fc87b505181920a6a6a1cd4317693bfe4fd890700ca2552764c60120a134a66948fbe9d333bfc78f4e51849619241974247848e349a215c33f0542396c74c8e5086fb010c1be86ab0d5210ac76443f187e246ba79dc52d233d365e1098d3100a20a623c6c4f70bcd1bee214867f1c85166606081d322763cec39690c10b31061606087290e5a1b5436681bd02ae061407045998e561ea439687570d9a1a6c0ee85990aea030427083ed01ca14d404a80910ab232cc8e740e39b2e038a131c2630ab21bec3c6522f82ce0d140c85121a2423342916c4c909ae179a915c0c91daf078c0588ed6856b173c15a522981923e14353842307ca16ba2f7c0030bdd489e2058b28a44b032489541b5997204ba074cd3f065619142f340e381c606d40745223826e1ba23b1c4b508aa1d8c3be52218d2e05a4711521f8afe104c2d8521d8cfa0c4a90dc3cd191548668d78e54a42f0b045db52158dde34c42d85213898e13442f34d7d881a35f4689521184aa432e04390caa41f17dc31546c18aee1a648cd840d0d81483634c919b081a3832905cc091d2548260ae8e2d83b238b2903c5310b594816295852f09bd480e1338b34a40341d423781cb021e3a82640c4e909ca13ac640484789ca211a14ec1f3053940ee09f903b23ff17dc17651fd9c2a06ba8fdcc750b5506260158189013947e635185aea3ef32e47dd4fcd83b207744794325864a3f328fac2fb03f22fda670c45919c11bb60f686eca3e738e43c24dbd88b23b22677d19b19de44ea365c6cb1b7a35528f8c5f508d51dae3b9876aa3df162434751ed98ea16c20bfc50d074505ee0bf817a9c97392c32a51eb93c604844c64de59bca0dca8eed1dd0801479e0c08dd3086e479a8f4c18123cf192c1954195860606528f2c50d1dc5478e2c3839d080105ee0bd80209f2307140e48f91092d47861db83fea13345cc2fa90989bcf379c1b851df87f60ff434691dd839211ca8edc63f092d374e0c08dd2a3b3190c32384dea3af032c20051d5819634aa8e9c00b003a04aa3b0c0070ec137ee01a8dfa8eb71d241c6474b8eb61d2a2d4c6a30b51391e2fa8622872f069c88942418352391a0b5c043072d020665b8081048205ac35451d18022081415651cf8a6a0ed28e6c3511b99472e34c84b6820707bc0814c8383c2320a8e4c5e30bca3e4a8e3c5f70d1d47162f4868d05b207dc14d51c38b0245c28e0c41b019204b48d7c059235d46fe296852909bd46f62fa8624a377322410a51af8a320e9a5decb5505822ef214bc581025a46bc14b51b98b9e0aba8dbc9a500ca24e28dac00f019a084c09651b38ba2173434751b18bf21a3c2e88472a35f033412d51ad8a1e084a724c2a11c911d763ae8736a357171c2e2868ea35307441ac80950321469e320832ea34b0d3c1b951a38d4618b26bbc0c31aed46862b385aca33f17cc2f884de8b3315d420585989d3f077474f519d83ba019474fce9f01cd105e20b857f0d4e16c236bc6d72275466e34c81df081a12e28ccc6731fb9465e2f18f86a32b17d42384e33860638ca8c9c0391ad9463e26784d7231d464626384cb20ee410c8c7c43900220e9a8c6cba304372ecc10d8b96a3171454347515f959a457a86cce3d0536162c86c51898e02211214ec1f10539461e0ee8b28a30b07741b9515f95620ccc5504c919d3e0392623c5c9086528c66238347066628c2623cc91146d2f568af8c4717a9429e26a90a69fcb3f941aac34706a9216e42c885b0041460e5198ba4a1a313448685181898e133c2b8517f80e601240278400a2fb0e8c1d4805307fd45ee0e88359012a40aa79ac34b0d2e3cd474651798a7a15c28bbc68b0d0616aa80ec1471caa3324805901ca2eb310461c4e7b8d161a0c2d74d998a5a14a467d41b1866a08dc34d857703620a240da81b91cf506c63848d010e3a1c9418a81b11b3145ce35284bca2e314c48b7c6a30b6145b62868532a2d714f411f5165870245928b4c28f17312b0e34c869515853f462728fd0a28f13a47e84c5d8a8a3172897c54f225d446e0eb911aa0f317dc83c507b8c0241ea6eac5791ba93ade2fc8eb6a06f180481b500b8a32402a759c1411d6534fe1af8d3ea037013c80d4fffa28e3ffa8b3c031212545462cf9150a2cb144426f4f6d805a3db41c6516381e616b28b0c009002201d2526c50909e214ca4abc95714a211ec526515f97aa11242258b7292b311dc23e8958a2bb03cc14046f98df21ca28adc00b002601d28acc4071175455e0278faaa2ab1ee4501844b087a2e4285bc15f18b31b5c1b743f78a220fdc7ed4b99809a2c0a4dac9bd03f226d25b6cb9916da)) (q (ReplayFast.packedGroup 6 0x222c2f688248eef097c4338eb503e207cc5c4829501761a3473487771072239443e81d102ce102c09e8e108eef219c75a868d1cd207cc0f88295017615cc5c486350eee234c46a882f10e605c434981d11c9d1dde4338eb50d1a39a40f881f317121ddc3f0883511be040e0e881028eef35543b581710eee208c3718eac8f231fb43f787fd0ff21dac3fd46cb90e2231c46488850ed6232a22ec8bd08ba208c41288350ed620ba22ec45d111617b64358887111e22442f686930f21117626684d903e6217c2a7857104ee0cc422e887b11be1dac46a445d83a2117446b86cb11c111760b381d10c6a1a4c75787c50f7e1d5c0de878b08ba3e2a42fc1f31926437c430885310be1dae2f6876a917b234446e88891066236c46c8633068a1a4c0b381d10bb522e6346909a916b12f41ed84dd099a136426a81f307b2324c86f90ae91671c041178842916307cc13c82770a9e023c81548ad824201940ae48998a9e437a441ccfd0e4e0dba437c1f503e60d7463b4869816e4492422c1f503e60d6c945482b83e22fe240bc6930aaa194a3fac1f324f91ee60eb806502ad1dd690e82d686ff06041bf4769854a0cba385c50f044e351a372c4611c791b5e2a48f7681c3075c6d080e08a3f0784203857500bd136e30286110d1d11065d88441175d134e2728bb288bf1a3434386228737280c3dc915517290e1600686450c9246fa1c1c57f22dd0e060ea81d303a224721bfc1f503e6192c197421383a607443f8415f86960d244f9414f829e054c58c40739f2a0dba02fc69b1e71007e2398482802b076436b8f96801b36e45d88015001a1264241400d802a36e45d89287003e00341c2805f116622d4458812f102e04942148b7d0c322e442ef84a51189017e00a8db90037120c5d84015803636e400a928707020e0c1c28e9324f6477c43788b1115a22e440b81370d32101c02f401b9b722ec425d801b1171017e0928ff880372264202839a802b205c44c8b8f10de04dc6dc81d9002a057c462401583b22e3c4378137117a0054434807309b6007c158805f105634fc00d83331105057e1a586971ee2049445840738176030c93b88ac80bf4a1c6dc81210dca058c0b491db1169006e5c7886f09b6007c1588d3f0946220c45a817120b6396a00ac05f117a4a1c6dc801f002a006c006889923861014039885b19e249fa039c8bd1786017e45e805f108a00545c784d304262264943838110de1fd46738d59115a21a4061857903f20a2c3858d010e2e1c9474d8775116649ec45c405f971e21bc006801501b201cc02f8b8f250e2c546dc8bb10c3222646dc800d002a03640399287003e0dfc1c28d4903ba22e493d8817116622c453f815f0bda2bfc368812b0ed2127422f88b487374a1c6dc872e80bf2e3c94e805f117a226400a84d304263564422886f23ea21a202fd29d1b722ec400a8b8f09a6084c1c08621117a211440b886f1ab2017c43481f917f62e3c43788bd1ab221a40fc838119ce22b41c184210a3e301c272839a8a3f0dfc1c18c0307d630121cdc1f9250e13f428f87931aee1aac385900507352e3e6dc929b0612226494f8bb10c42187c45e8845253a016c8c48701171e35ac2c08405250e36e445c8cf11b8546269148b8f23114a7e94d8309001a005403a929b061236e45d886190c42211438082db003e00340978b0a8e5f1a74397529d8fea211403288169b8703249438db9003e005400d800d10b622e48738dc31056220c19b8dfea5374a1c5d1527f883a22e293cc5310465100e201842497871a8c2988bc29a931fd40ee8db924fe1a7425c8d490f0222b465292790e6221a2943d287102d428620f90dc9b1b36341b94d49818210246a490a09ad3078c6b452998bee0bba6a8c64106ba35423b5c45f0ed6355294bc1d92275117e214845e997732ec2914f8182423e02397c72f22313fe60ed8ff8a4ff1fd4204840d115a49fc45e522783c602bc7f1520d83be483282cc1df1a911dbe35384230b5d1c7e82c871e88ff15d4913438b88fe1dbc1c552958d2e3a7a949c69b0b3536e66dc881708f222c26dcc8b308ea36e2948c1d302d2063a947c6330d2e1952946c5f705d51d263a483b2a51705dc19352898276103467b52878606226263fc3090561141e274878483fb141c0fe4b95972a111463f52858c4a4a0e3448674a503153c64951db87060e148ed515588ea455293fc41307020e0c93a527d816609da914c581245148be1ed8100a0eb120c79184728ddb14d4376505d83ae3892725c2e30425378623d8de09c1f324c42d4dab8aea361a244cdab1c1e12226dcc5f520e9176e09385df20b9040e1a281670c6a1a4c2ba840b018248bc6dc8e4b0db6154c38d87510f16176c6f78dab1f16140c081527b8bea120483a4eaf868a3aba93cc58b07020e0c06a8402a4ef0e041c1857f080549d62bf83fa9bb7387c6ed8e028e9f03543a751fb898e134429491faa063104c8d74e799cf240c25e1c5691abd2d6e5e18b5b057e2d425e1c2bd058e2f0a939ce531f560a6a249c68f092649b2334c6690cc21a3a938c415079a0ffa937c27106d91d763ae840ea4db46cc21c4d3b86b634ea935cc931075440e0be9102a4d3101c5044d5783aa355a933c0cb225535c60ea8d70a4cb1a7c931c4830c55498620a8fdaa4bf14542fa8ee2a4bb) (ReplayFast.packedGroup 6 0x229c0b38801106e0744081857904fe0cc440d830300e63e7c39686cd0eae3ba43988dd5027204dc03281fc99cf129425384cd09ba179c6734cef845e20ea673c1f523a610748254cbd89e642b252ac4ef0bcd2566276857092af255c4ac895b08f2295202bc0571f51329e34c8d9c9947022c2a5825897af2f5c1608bba9943034c0104c97869a364263ad00b191646ba639c40d03be35ba636cc1b0b5531ae89091af206d306e34686870c491bd629883828a4f00ec76141fd8dea07f2292c50f03e213bc3078cc72356152426f44bf8a4e12fc2924c19804e3c4a60ac5112315003600691ec982700349274c0f801a31b2603c00d24a5301600691fa9807003479d4247801a091a600c00d24092ff600691d882f700340bd4bfb801a47f25fac00d1c2d2f0e0068e14972b00346cc4b91801a467a5c7c00d1bad2e2600691c896fb00348df4b5f801a4452583c00d20792bfe0068e18958700348124173801a05ca53fc00d1f25280e0068fb491c700347d748e1801a391246ec00d1d41236e0068eaa91b3003469248d7801a386a46ac00d18d5234e0068dd091a3003463a48cd801a349a465c00d1a2123260068d04918f003467d48c5801a32f245ec00d194122e60068ca2916b003464b4021801a008226fc00d09bd22c623e8ff68eeb1ca439287170e361dd2452cfc70119228609c869d1bc110ee2e8848d0875226690b8ba09123185c446c21703e2456c380488b86b604a2444c8ab22b222da443c2fb10eb203443a847b10f122160ec90b685970b2c10b915a90ef1a2c2d8487383ea07c491f482b88fa20aa438c577252521ae065927090d30d44910486783c233ba412cf031049208e0428822903b137440e48659f8609fa3b4c1790ed1217e34e911890a707847e6484583ba44ea41ac481213117c62f8919690671a7456143bf8b060efa417c00d0506040c63947c7868a1f1a415c1cf20f919ee0e7867a832b07640ca48258a8a42f2411d0f1210120762fd8d068feb0d5c84447df83de3be2289c5131ac11efe0e990b28597421c1654219972e2e8c10c8b08859710845d6427f859612ac13f479181960ffa3bbc1210fc90b3e187886c859b364c681828a85970b2c13f856f160e0b2e0fa81f304fe31dc1678ba4850b08dc440427f974a0a1413f825f03ea07cc1a783590f224a2c413428584fe07d40f988a9050a0cd41a68891251620e2142c27f020607cc1428851105607e443e87df1c162242142c27f020607d40f98285112208dc60982a10eed0a160f98c0d05960bcc45481f503e60c9c0bb883903a60dbc39687df10fa058c454883903a6040c00e81f1001620740948137024206f41428b5e859709fc08188a903ea07cc165823711220c9c3ef817702c621f441c81d305ea0b34396836e859707d40f881f317ea304c60a82cb0eef0c3c43e433f8c5e18cc31a90c4859b040c0fa81f103e60bd46308c01182a0b3414281bc85a31a5c8c28df50fcd08f6189823d062909fe13f82d1050e2192168c27f003a002c143886910720d24094833910390a1e1a58ba484ff09fc42b828705a221fc4228827003a002c4088129067304845b1430f83ea07c418742d183ea07c4168886d061f0c2494642d1854207d460c428790ae208c42b88a9108a0d5c413427f84fe0a1c454887f067e2e92143c2870fea09fc43287bf17490a1e143827f05a2219442a87eb0f7e1a5c0ee882523090b468928ba5016e3f12143c27f020607d40f881f310a220ec41f83390d2e1fd43f48bf9181a306405f81dd0eee0a1c187872d0e4a06f46e4813505a217a4178883c8e9b1d343a247bf8f7e215a412c72d0e4a040c0fa81f103e62fe46068c1903f20a1c142830f10a637240de85e921850ce64288339107d208e4348fc4903f329c25b427f84fe21443ef887d03ea07cc19381771072040c0fc88a903e20d245fc427f83ea07cc193817704fe207c1a58826903f0d5c13fc10304fe20ac0fc881f107509fe0fa81f3064e05dc194862f0fbe0dfc436885310ee208c0e9827e903f07d40f9832702ee0dfc4208849103e1a5c0e988b084ff488413f8dea8fbf07d40f881f306520c9c344903e84ff153c047827e8b7f133426a8532847b08f42df4311811e2262081c86703e207cc7f38102859f0b3c42a835310490b3e19d833d10410a7605b90de8207219c14e8103059e20bc21242cf90ce0b3c5d690090fbe0c44204882f10010c4614e81f103e62e2446742cf8206219c14e88cd105e238c2ba81f503e207cc8048eb5052a1ffc3ef868d0d1602ec0e38e69065e21e444688a503ea07c40f9869b03ba306c6078bfd061e0c4416682cf1a1520be0f881f317111fee8d383628ff32294408847b11411f7e0818867053a1fe43ef87fe8ff3040c433829d081a102c46647e19b9a36443efc4070fed1efe19c88548f23215c454834310fd11fe0ee847e8eef0ce48c246cb860e467214ec0d50b160a72081c4a7020517b624c83c088bb137426684d909aa42ba081c86720123ad40f88e5303e62e2414a80bb03861a3473481f5038e1a2c19781c90d0e15cc26e801d0026006400588b508ea129424c843911721b2c3c8845d011e02e41f2825f04f20cc42f688d111ba22243ef88330206236a2f6c8671d6a07c40f98b89052a1a3473481f5038e1a2c19785730eee)))) (q (q (ReplayFast.packedGroup 6 0x461439387b1198a153c32986330c6a21241bf883e80e709fc337866719890116039827f0662040c0f98013036219bc0f5884d0fd2210434d8dcb008a023c93541eb8026133426a8533111906c60098073020607d40f881b1111a224428e928d013a21ec3f6887d0aee02fc349859b0f5a1b3482e880c836309fc1988103109a1fa44288577036220ec2aa9187108106c63f4884d008a21020c8c1f10321004e00981f1001601c40c8c22f0c2e08aa072c1df01c902e634c859a810311f46b2407380e6137426684a50bcd01ce202800300e61bd445d87f3081a22da039c1f503e201cc040888d0c2e180c175809d10f61fb42068878813b040c0f882f6810321343f4840d109501ce202800303e2002c2bf86a30b62185c8bf82191085011e1808ba28007011c00187f3094e22ac20488b6808f20a4457801d0016049c0988b4e800709fc198810300e615dc0018047013a02fc0358081230e24a46c982cd0e5a1c9439586cd1a021ea43988d1b10e214dc13284e109fe08742ac8eeb0f3501ae0ef80bf0d3215dc3ac87511c021c4436787a51a360a2c07380e51d72166c02080250a6e138410e85590f321e7c65b8cb10d761b0c78f8e6b00d63b4c0b39222810301cc023809d1136000c0ef81030aee363c7c580b9032235fc08181b1075e0ec41bd80bf03d6344c6398f8f1f061dec012804309c213f43b8855919b61e6431b808106fa121a0d8c3b103be02fc34c85771a36376c3878d010f061b343d28d9d01ce3ae42cd802509c23c020c8c003013a077c03986990362040a05cc09d00e6011c44d8d8f0006077c08186990aee02e438787ad1a363ae42cd84e1032206c670684b683233c446598ee08173077c34c80b8813b02743f8404780e6000c13f8331008e1f843f840478006077c0398103013a011c2bb8d7e808f011c2aa854f02063e3c04780bf18e6016c2bb8f370a3a077c34c8fc919ee07c486f8cee808f040c2bb8699113606446cf8103017e15dc0ef81910e1e0a2c68d85510aa6155434c81f10a3a011c3ac86cf01ce039402d821d008206c411787d4808f040c05f857703221c3c1458d1b0aa2154c2aa86991b1e3e2c1bd8047042606c47c74213820607f605f8c7283631c8413f8331020607ac012821d1d323b4c31a86bf0f1e020411e419183be1e0c6f940b98f0612da04ec073000609fc19887e08007064408180b9017e01cc001857704fe0cc404e88271072461c494854f0aaa023c86f8820813b064413f81b106b6097c05c80730006040c05f857704fe0cc40f588c1112a220440a87db0d26461c49491850c6a1b2c18185530aa21c947388f9f1d3e1c6c6e4823b004a010404e823d01021afa0d8c191020602e405f80730b1e09fc19884cd09b207cc2b8845d1926023c4948894832302e400188290c9e040c05f80730aee09fc198801d002600640f9800b06c20b448c389290a9e023c70740b9800601cc13f81030fce1ffc05c880306be0d8416887ef0fd606c431c849d0ff902e6081857704fe0cc43f880b90fd6155459481d90fc902e63f881030aee02e439587a9193e153c14e40b99d1a1f92001c10300e615dc00180b90fee1ffc3f7819103fa200c34981670206030c13f833103ea07c410987f106e61cb43928ee91a02372409a828b0bd20b4c17887ec83fb1f4c0c181030aee09fc19881f503d6193c10987f123a6366c34d8dbf06e61ddc270872d0e4a1d5c6808e071baa380c29c84fd19b60a8c5a8419182ce040c13f83311b0a08dc4018e030e121c7418a863909361ff205cc073000602e40e88103017e064407286c71a02346c081828508b9064600e80130032002c04a885a817301cc44a8045820602fc2bb827f06620112048c121169d01168c383111251000e001804510de2302022c01d00260064005885b00e6000c02280950032060c00580b9166501160c1827f0662040c00c81f30016200c1ae80b90fd61fc49408dbe800701cc349837f061a040c2bb827f0662000c0c880bf03a233b442e87d703fa05a431986df091202440228f8b1016116c73241918d2609fc19881030ffa1fac31985550f4e1eda001c0730d260dfc18681030aee09fc198825f0426000c3fb87fd0fe2030c0b486331bd20dcc24485530e5a1c9439187571a021e2c6b98dd51c06140c0c84003820602fc349837f061a15dc13f833100061f6444d88a3067e05a424483b1008a3e2c22d8e651021116e34981030aee09fc19886db0dc234043b8878b0f8a346c6b985030f9206462de87de808b05a408180bf04fe0cc40f587530eb21d5467e87730e221ba4340811f032235cc14580450a0a0b4c04985bd08b617ba001c103017e1a4c2bb827f066207ac8c38929230a154404880930e5a1c9437086cd0eae340408f87311a360a2c0208d230dfe000c1bc8f8b0fb9128e67e91a883fb21541bf886080e701cc0fe42d184fe0cc4081889b11520d7c1b0887f10ae08dc701870909461c746db88a283fb22dc44a827f06623642039c4a719ce233c03988e5100220dc0e881030af21f8c13f833106ce229c1bf869705a2237c6e5872d0e4a1c9c319809101261b8439187571a021ec43c586550cae047c3e48cdd1baa35dc28285b70dd901ce6738801094e20dc00c800b00e602e44318095166501ce67388cf094e20dc13f835d111e) (q (ReplayFast.packedGroup 6 0x21dc73b868d0afa14ec40d8ba5145e0d546078f8709522ada66dc99b04be31b4130854119b6088c6ac9063084203fc0f18ba50aca1fba66dc99b18da14c4036827f045a10848b891c32126306c86a91ff09e6172c0064261974a2ccc1308b9c98db350c5d2499b84be31b4298899a98db424466d8d050a62097c037842110ee45c42be853b20ca15941b2836d10ca31b476b4cdb9a0a097c210909322e220940f18cda9a0b14c4830499b8162266a67dcc0b185e099459f4cf1805e2d3a677c99112ee24e4434898a99db075c47e4ce78a7e0ffa66fc5cf16f9336e2b2926e99ab0724660829a996f14b435185290c16232c1c28364852f096c14b850f236904b6733812c996712646dd4cb187ce12647a64cad862e0abc26b8f88993f022412d4c6d89be371446e4bf589da29ea5f9cd0d20dd2f8e294838511960da2275c4eb225e2fca43fc32f0c8a21fa5ebc50f23752e7e1ec80fc96a70a3c11546378aaa18da59dd05115b71a3434386268c9319143248c008a9b1a242a642a5854a0d8a560ccd524210c7673a831d018a072a55ecb910c452ade0508bf509052a5e20f9258951319bc2798a7ba4ae15c24f9c54913e515362a685fe9443029445c464b8c96405246fc8df238d052600781489433334471e49f3863e095a4f8c3bb07fd268e3518c6c933710847b585ac90ef1a0c43b4989a1ee33224a7c4a10c990836644820c929b1a2418d82f0929735148dd49299dde0ac2335c6630cd523960e188e491e303d407681ca91cb418c26791ba91bf1a2418d82ec8d870d9415386c291af015c1d248cf807a0082460c69f238d22de2c0828302061a8c5c8868e915f046c01048ab8a7a191426f45fd9c1217f426f48a993220be454248a796b241ac5f748a389ae096a44dced706d922468de8482911f076c4754883981e306a440cdc5065e21fe32484de90fb122c7a6466b8cd61a3a43dcab713360bf45444879982a0e9a437d0e513a117fe2ff85fb09bd21b634f82830206181c8f78c0e90c7151c347486189560d9242ec6070c261a3a42dc3d922e521462b5885090af0f646b44149802e052242ac67306d9214614181030a820a3c3fe48498506040c12d88b919a90c7618e80891ec10dce1b98aac908727c49288986907f183430f868e9077174c326483994ee0be44bb4837826e3dba414c3a51fb6119c66f81ca904f22d446e808c903709fc561832c80d300a42728068902b2e443124811812a2732406cac1152e29ec3b58abc90073f7c7ee480198363ac23ffc5171c951ff63f185708fef1a7c33a47f38d3a06523aec4e90eba1e123f8c6890d0618923f7c7dd069e0d344f341118fde0d3c1a689f28153032405481771a7e3a2c46b8c89117204423f7cab906b227423f6c5f71f0d1fae02791af24e51fa6345827f006203c40368ac316be0caa3f3c28f0a1e1f8a3f2c2ab09bd1f8e5c888ca8fc313f429047dfa356137a3eec35313991f6e23383a48a43139429047d985b63b9a3ebc04109fe3c1a3eacf2b0c5213cc5c847d3821a00823e4c4210ac2156c5be800c8f8b1f14092812711cd1f16478812111f51f06690807c8f7f135c1574253854a094c01047778eee241a3dbc2c5176d1e9e45c84728f4b4a6417f46ed80961bb403847998d0a1a342d74111822205223c7c5cb18011be637c836e8eef29042048a46813b029445a4073813a01ca3acc5f520ed0d7e2bd835e8eaf39d412c90cd099e47e4299475588f625223a9c5cf05611cc62a383c0892b125434742638a6e098a390c8ff0812282238ed12912251ac64958acf08122ba21c2c3850d1d041e22c81070b721ac467043bd82f60ef4046471182fa0082387cb3b17c609945cf470981fe3f1c08d88dc8dff05f40bc80208ddb02cc84946e98afe42a236fd1a3075d1b6e35684be8837106c09946cfa2863f22363c6a30a62357a361cfc106511afe0f18e8a8d532f5c5a94681942623fc50891d724d1194e09b8f5a8c7335342a083e68c6f05a434983591cc636a46b945ef849e05f46f882988bd313b48b645bd862e1f422dbc1190baa3c722cdc4e31959154e2378141025d141601985b28a07402c773830919a112262bf841307fe322c83141b383a60c0c0d9419781e203ac0cb81ca843f087c584448783a60d2444187be88bb11742438a1b08f62862243c47d144111764a5894d08ee253a0cbc1970b65116e6458e2a888b015c1d3442d8d4a120472343b189a2173417890ff1b610ebe02682271b5d0dfe1a88c8286fb1344265853286f72b6c23b847d13110dce554847b12ed0d7e2ad85ae867f4584159423984721aa2151c4f305450c4600b825a85ef0c5c1b542d3850209ec125836685a30b44182830112ed0b464a4830314090b3e0198128859b143c299429d95d20a744c842a38a8219bc1388570853b11ec56f42858606268a11ec55b0ac2137a11dc55d0ad62e4211bd00b1ca9084e0838445085907ae1c487390e6a1e8c35687c0830306043258f2f0656328c6718dd283630254736409d85f20c0c167407390220bd440640478bea189a009c1691cc9000e001827f03ea00740058bb717420b0477b8b4e8007004c001404583a2025436f400383ea07c4001888d0c2e0114946809d10d901164468617008d000e00180450fd221042ec827f066201cc42886a30d2e) (ReplayFast.packedGroup 6 0x345634b8f431a2935be4f18def153935ae77691088fcb092c3f2832a9ac3272c6ff4d27917211ba682c9fb1a0934862858d0784521692681c06f116a22e40898472980b1a8460285ab0af6303c22f4c9d81120972512c01b0166449a2d2c4210b4927ee2b4801a8a1710842854801822649b22d3d25d04f5169686e801a8a17373c00d43af8bea4932165c1ff1ab10a5e79686a1052d006e00d82cb00d210842b289fa852f3a9c60288010f56303a00dc421003635642c086a32346470c2d885a7052d0ba621080fd21260ebc17782e90d0a1a34285879903ea32742d248659a663fac6e3401b90ca006a37ac0f701de072a00dc4210036341c0fb80690dea25545128a351482292c6bb8d031d19006e683801b084207c435192150b5a21dc918800d1a8a18942e5909693f7481c4fd4d0780360b2c0348865045a27ea00dc421003530e651a8d271a0d17f62fe868e935f2e5411f49a98d46301200dc01b1ac208942d6822317c5006e00d88658a6235823e4c9af135228fa00dc01b045e358200dc01b03ce03dc0f185ad0aca0bcc0348d471a41006e21085ad1ac201bc03686f507ca16b4179806901fe03142b2801b1d52129c61c401b90ee16b42b2886500421f2475b806912ae006a6b0c069059627ea2d2c5a50ab608f42ff85cf05e1346e523872f14692e662c086ee90172e4455e865b0d1d1eee18d82ae8d87322410842fb85e225347cd42cb85f6085c35185f70d8614b42948d1b0f56202c165868b0b02167c2d190710f7638c484a908110e623440d68363054e469a165c2fb0bee346c3d586c30a5214b416587e2901717dc3d585290a5a1a8c747915b10161f8c5ca88d10f7616045cc90cd211a353625583629a371084351821705f61b0c2d3841b0a5217dc03485af0c5a15ec6a680fd212a21cc5be8d1b235e359c6d780b103ce02b4008882106da358484b85cb1ece35966468c210f6e2d8a6b0c62105b604a46aacfa11879346e361821705f6169c35185af0af6353484a887316fa106c2fb82f12532175431091411d52346a6a6c21705f61b0c2d386a30b5e18b42fb8e8f22b62e6492d8d1b1d5218841779167171d346e36182fb0bee01a4410888d05de2c1c849488d8c422ec22d3c5a717c6202e35185f724ae167c2d385290a5a3a3c8ad8b7d17fe173c7b0900f1af60844837910a8d870bec2fb86a300d21b0c3d5888d0b5a16ac8bb8405084615f440587bb1836117c19882f308ea341a446c5650d87108436146bf86da1afc1b2482188ea39544ab46c38d861a8c2d8857f00d235ac07e870103ee02c451a8d271a351b0e35185b100d20bec2d68d6b10ee085c747915b173239d43e4908d0d86460a405c88d181d0b2e00e80690016202c16588210252024217dc2fb00d228d217dc21700d20bec1858ba2987311d461c4d4986da308214bc6a303e248546bd85812346492c6b58c9d17fe0a5a4a8d16111a90bee18382fb12a1351e52190b1148d349e1a489aa868b0d145164337866e3c32692cc09076210e24d7c34b069226ba691c6971c6534864aa8a4b148e1fd44d547fb8ff60db268dca35144a2554520830103b235dc681836e9a2328d489b8a46841f35141074d0ba016143483483a89a0f28d469b8a469873292c4aa8a35135630de6c18a42929f28d47af8a469137292c51a89ab10d2291211bc2371d911f5e1e88741981a30e45fc8c35010630da034c7d706aa01a45d24437886e0e6a1b5c32d02f21d4c194431d917a00840e5811505e105260a481ca813f192c256406980d21d042b2842104be341a034c7410ac2156c2b286a306d601a412f809f063a456c40a836d06ca05dc64d8f14863b1a8c2108d6b0e82156c2b2825f20c6226a04fc7410aca097c04f831c910b04dc442431d86d61a8c2108d6b0e821594034825f10ee16c48498b9906da0d94432830b063a42343e4400d8d4648c400684f30c49087e10f8ba286d3253c1b44d07813e03f266dcb072261314e0178b2e982304e44424a9992922a6409c8a0c86d71d042d3836b17c70f9407e436b8e82167c2d284ed00d2097c5f187d70162156c1b5915b17ff2e441c24be38e82156c3eb85a721263f1c294859f0b4a13b4198854f00d2097c747916122b62e4411e868f17c646ac2e8862f03c6422c253844511aa3af48d88b6d09062a9c5d88fa3227e37aa4dacc4d18aa2ffc608808318a50c763a0825f03c648ac18e47d78aca1d0621087410b591eee13f8c0f0ce91d5e01b85b28e973afc3124745843a1f5a3a0c42100d2097c06c87570a5214b48d1874520161d042bd857f21023eac8ab90a7176a32145cb8005007e00448a68e31161245940f18363195e321c8468c9b174e2d3c8978bb70d72113c3dd812113691d163ab83cf0842468c12f87570b1e03643a0908117522eac5ce840f17591d0621091f8881f0fac207874b0e89020e29c808307d61d041cc4757884201a412f80fd192614b48d18e8f0ead2ade502913714212a6650288851291266e191883e8fb7015c3ed81ca87c748647644341869a0d641a08a9886870f8c5588343151d0f8e1a78335154101a610b899b156e14c4119822f20c20c2466d858f01b20f8c0344cdb9dce47048e1406997662c245d48069174d2ade848899b933609fc12f806d0a621a8c66d80f101e603ac8b18de322e2))) (q (q (ReplayFast.packedGroup 6 0x1afe5538f5f15a90bee168807721263f1c04d8ba30c1a0c2c43982fb1d1e45841d8cf5911aa0bc217dc07717460c2c04d8619212611d402d82fb170212048b080c90d7e2db41d88d3c8d7f2b645538ad1130e0d2c60842fb80ee026c5d18619175a187c23a8aff067e43cc89c8b2305f60e660928b4e85f70bec56c433f88ea458421d8ad9154e0bee82b8ad485273cc477185870f2108868f78ffd0525026e04d925900ed07e6460830a81370bec04d8ebd03f21a7c1108281055219c4314845f16b90aa632f8d208443026c7488ebd03f20bec03b9093232a3dd45d8895708ba31b48c686710fda0c2a0fcc2fb00ee424c04d8e91232a3af40fc822117620aa4185918d08b90aa614090df006a424c2fb82f10552283419f433984860d9a0fcc2fb00ee424c04d8e91232a00d41108bb103f2255c6498c6d0d7e0db41b281ab0386032483184a1062e135c219870883f3040c43987f9101221d40fc830b17ed0aa617882a705521f9217dc3df013508867ba809b97620f9c04d84ed15fe363c03b915122b62e443348571044241441cc9093232a4584747837305a20bec91d8951059e0ce430b8ba286732f540af847b0672261a17dd09304ee2e8c30e830b05f608fa1ccc09b15fe371c8b6409b9762088404d83e7174e2fcc269838d0e661aac03b8aff2126465422e8bad231a153c8b08e8f22b63f1c18583730bee0bc446a83990cda3e1a46ac03311aa3d9a1ccd0f31b960e6204dc3e700ee013c5a4909315fe456c03a80230066315c3c886690135315e288845f1dc63146765923c8137153c1d3809b04be460204dc0d901362eb46e5913896931a343c8924084432ec457f82210a1e371c299422198ea01dc849919521e62bfc02d8f33004600cc1f3854f08ba07dc0f880d906e644fc11089570ade026c6e58c5716923114628807f1c723f426e5d13f16460484092888712a212841988fa30df337a4569409b96ca2cc45b484d30135088616883470df208826e4c5e51195371e27683e69b870ff41fd8e810386072487e4dbf941a0aca6ddc6d50f712d9e2a4854510b92d768e3830a87332d9c5b4839916b936e62fb9256913322645a74db7939e381c4d84db18cfe37aa6d4d19512ad368617f8ba29b3f13f45d4441b899e132420d4d8f899e13242994d59883e0f0c2568d5920bd3616347905124b91a06202868098a700b46294d6b82ee32726acc463091e1bd26a8c04f1fad10ee21d8b6c9a431a2434186229a0f16445da4d058d16175c53f4c159946324a43ec87d07cd23560f188d488773b9460a84610875221e74b89e28ff31fe443988871011202e34f880a93d707cc08c8edb04920082220c441169d11ee4f789eb08f624f266fc9171ebe24b2656c4cb0ae1325653f840097ff236414d4bfb968600ac5b24bf3805a2cca041cc2917ee30946058083184d2cd620a8790846f3324604823695ff006c03b4acd838206ba1c2c6a30709094e0f982529163076c4584a2584fe2fea3e4c7ef0f9123961378cac91b70a3447243b18baa0ec2035c40d00d5091e2648246919b1e6446d47bb8f3223322f7c5d30f75033606685ee9047107464a423d904608f24fdc40b1b1d208e51280028f334024001418583ae06122ccc40b0b311dbe01491f28bb70d5c2ed40e982ee03a236fc01b1fe118e61328e988b4b180480e45678a7645aa285c1f515fd108e0bc850a88432ea45d58b97175a020c5ce441b89ae18e2034d021178d006e03484230036373c00d85690b4a006c75e80b3003601a421186a708361dbc7c280c5225a12647d84069803610840348d848597059c73240698b4a14b429480690bee10843d5801b0ace2cd4165900f20de456c74787e3181e09ec2c08d5121d5108600d856920c227ec21082cb0dbe07140e0909517e6424a36fc0690bee2cd429491a30d4616bc73d801b05e21e6436f81bf03c603f441190d304f1272e4e58acc8f332cd416580690f3242fa5e4c2ed210622f2566cacd1561229601088dd11492cd62108b34971f09ec506825c966b006c0fa80690d4627ec2d785ad0a5a2344153857b23460b2c05980fd04f63a3c12e4a0d84f60c5c140496b8d4607d42cf8cde92a3078c7e380fd1fba3a3c4a847e586ce2374695479f8baa40e43e842cb803615a48308d07003615a416542e9a1062e3a165c01b016601a483082cb05d10a5e2988567052d01a668280688eab0c0c17a896a8e170bd418189668cab0bf454346319502263417e8aac80d3006c05985a50caa1c2c6ac801b00d2159c75e863104f60d746b546558036361403446318ace0a02285c27f0fca0cb2034c0690166006a034c5a5003601a44fd828080d30bfc2858ebd003627ec13d850b0e1635648848eed062e0d6c2a5808b0842424c3cc90df0d4614b45ff841b24b63ec424584731406176430a80688aaf28445068755179101a669080690b1e308c5d8833121c20dcc7d18bcb0d2e0dc427487270f62195431885570f3e1cec8a38b349b3b22645b04d9b934a28541a88a04907b20f417a88409b331a8c31249c993920d2419e8a949393275419989c89b0b10848d04d7b82f2234a6b9c1d9069635ca691cae9131a2ab469189e29aef0ab475b82ae9a2b2ba456a8aad153a44fc31a85df1a2935ce34b8de69a4334841854d6f95d2278c5568e791add) (ReplayFast.packedGroup 6 0x10264f1840913b506c60ef81b097070f6c84f4b7597060b1415d8b7497072e0c15c8c629baf231c33a4da180123fb23fcc7f907cd2b068318ac08bdb376c2b0801b000637546eb86a70ab620542b28da10bda4a326edcdd520a6375a6e8c4a71ba121e6241887908e5375e6ea8da1206e1a8c2fb92629b4337541188da08eab44dc3aa48398e1620e2441c65f09b515f600d80030af615f444148119022244a6e3c3ff10de034c1d449fd8646371a4fcc9fd0e5e27e26eac53111a937463f28c208e3b1c745564d1f83be07544734b7ba36610ca58fc0b50079124e4918ad508122b121bdc37b09252a2e0e4923c94132c7c0a88b7a829f347c545814e88ff23fc5028a0908fe284a6e6c4a51b97129c1b64dc78a9219326d5c55515b11b0e6a286c2874746bc1d14d97a20a0ac26c5c3d922691c863908a109ac707cc5fb4d3d98da2efc1b14c8d991a2e920a7cc2b029e2dba69dc09107cd0e8e81b83a31f6614541774d358a1e365a694cec107cd2a2e0aa815315f929ce27882cc937f425c69840678052019a3e3ca8b137e1f1c5394d238a8a15246634bcb9a462f2a692c98f0aaa2642691d203178932b62aa869322f517762ee878898eb13fc6944c57991236ba32ccceb0e4e1ec41a7865898a71bcc80f919497ef183c30188cb2356295228bc5171c792f6e4a48a1108fa282a28bccc90de611ac2368517203d2f6620a91d6959b15dc6c34abf85762e8255dc0c920c52a5688282b288772fdc21d486f94fe0fea3f2c7e515620d5c4e64731930e25e44374637885218da248c3e709221cc253cc4d719591f961a590d68d532b5456b8aa70d522b120afc15f154d1aa62038cf2887f440c010443994f22afc55d876b152910d651b8cf314a106962038daa833b2f845ed843f17b1065e5ad86a8822304445298a3706a226b20b1c1c5159901d60d2819f0395012e03a906f009601dc018819702c60f8403a416380ea01dc079843924b2305403a807701e241bc686843901e6067492c847502c6012c0188f33011e016c21a9299231a0bfc4a489a51b16282a21ac07500ee03cc21c92590c32120400d916107ca126421a8b6d0fca2eb221cc07500ee02cc6298439182b1884247c6150fc510e603a906f00ee00c4799804b016210e494c82ff182910e66298075006201dc8b08f3320de013c02580f11a1a120c3068473091e10e483d830a98a72ec403a8077003603cc075906f009e03c4686816300964654058895706e62eb404783cf07fa221c1a68e2f1c46313634d8ae6982b2d848c690188ffb495c53d90b50ff922062fb831c82f305e44404bfb8b222dc24a7d1051cbd1536346854c8abb15745a748a18d4a483a400c30b0d4a17dc311479f8ade09ea19cc4f324ae196c2b8432584f60ce4140407580ea00cc8b0812e80eb01d41e983250f3e186446a479f91aa01dc03a8415083e0bcc185840500b6305479888a106f62ec2192c7e300ee01d420f8bfb082a0c2c03a88010906051c37a8325206e33448d784958f3e3a4a192c0751002120c0a386f508ea17dc07b80ef05e6187c1928ec9235e3a4c24a916904f6324c4a743258f3e406c7498fd7064a21e2400c075182a1f8c5ea8075080a016c179880091433954400cad1130e2b544508aa6892b12544004c15828e33241f1879f0de9304688290f497f70f6403a495192a22d3a5fbc3050602254a5dfcc93062e31b25aecc5b189231342698ef296931a7c312407580ea2eb257fc5cb0bcd254615c8ba0928f261c09089dc91ab0b445d14875981e12b2439c3031645218e43e827a80eb0b4403a8ba2907b30ac61187ed88962d823f1c7b71745151e2f38543a13a46aa1d8ce35176502462a1886280eb0c2c2fb807722b63a3c8b08fc721260ec4048862124b2185c03a8ebd1caa2f545d884939ef6261a03ac07700ea0244310830b0bee4584849861d23ca0fdc2a343c184be305219fc97916dd024604883c700e9024603a830b00ee3a3c1e085f722b645847e3909307622bfc19f80911f32078c1db849323ae2e2425645ed8b963c52249c6130c3217dc1fb885d2356124c6648e3d1dc60bc42638f490c82179a048c613164617b42508091110d17b63988fb1238d151e249923c8783496420c85470bd90cfe18585f700ee456c74791611f8e424c1d882f300ea2bfc02d87ed08ea187c2a383c101960edc24191e3067e3a046928472867f456c1fb833f0fc615ac27c47f59a463d7c55889770fea27321e0d13907821284870888706920dbc39486d516462026090815c8ff30edc25647ed95fe01d41e68bd50fcb2ecc6838ad68a8f150c2a3883e8917122c21a47c198a62fea3dec5370f811ede3db8b4e8abb0b1c5db443ba01a251a17dc1e31a75086e15f8bbe813705740ed8d6280eb0b4404d80750c422e8a03ac07505e601dc84982fb006a3ccc94c8da080eb086c03b90931f8e45848ad809b05f63a4401a8caf00ea23742658f9d17022e8c185860d201e0acc5068035195e132c23a84831d2610e44a7849f06da31b217dc3e704370f7c17d869f08760bcc3368c1b0fe223043de855d0ad6086c41e8814887701dc8498fc70876458469a8f9d059d10ee04d843b0c322e8a21dd16100ee3f1c17d91990d3e026c57f8bad094a11d435f843b0ce643cc591888722720494384c34916c5)) (q (ReplayFast.packedGroup 6 0x11bc765845f05251106149851100aa455c1fc871107ee000c6a8853b0d0e013c2b7854f1fea01c4019856d180e117c2e48bef038a07047c884bd10ea1ad41988bb108822a9c7d18ad310a637a21d2c245087d0a4e02a87bb009601bc1d283d90dda31441e68292874b1eec02a804b07b201bc18480b31f8e1bb42af856d24b20e9418c8e1124790e9603c8ec31f76078c00e83a524021a145f7482f8042033c4f847bb80aa15bc025821704460c243dd861313351eee027807100661eec2cdccb5174e2ecc5db859b07111eee708839a8b37166c5cb47699df6305c0bb81e5035d1c462888ee28d6b47dc0d743a59f32235a09acee71af204d2068d0d901a203541d241358f7646bc263902680ab01543108135094e04d4850856f026a0154276825f1c0a09d413886a50abe1ad48a882cd06ce0c2c8e3894d0382216a35ac00309da08942958c0106ce0c344558dc5047e1c442c683e9079a2e7435a8baa8e2310fc7b4803c826b0f9409a42879dda370a09ac0550c4204d418580550bd22d6a09ac0550c2e2e7c09a80550ade14742a782f3050e0d6c5d883311a2a3e940d58d7d17aa2b5a143c3d900f22f5457a8bac826b01542b782770a8209fc27682f30a56305c5d88ba522be22ac0bb832b20e60a1c1bd8fa3247a0d2c09a8aad1e9e25da23fd1bb045d10fe417829488070a3c470429b9fbe46ea104cd090535015602a8e0104ea433c02a856f087e3804459855f04ea153c17982090e2211fc38088ff08062cf4584447f8c0e1a9480584f324263c5410888c51be20f3423f471180aa15bc21f8209045e484c3528f15061231d46f88543079a085423fc05107f9082602a856f087e380445984f304e209d4198854f1af21c44185847f094e1c041b382db0416082443f88ab0ed205f403c88ce8e2309c413a822f0402080c60384a706ce01e464d8dc5007a1c4221fce0104ea01548678e0104ea0cc402a854f05e610fc55e907f0616200423a848117821c0447f8403167a2a6255ec55f0ada15bc45980550a9e383c1798309157a11d42538de316da384667188989c1f3da4700443f9c0209c419880550a9e35e421f847f0e020c2c16d907f113110fe700805504ea15bc459822f0402080c6038f69007a09c413a84a7079a0d9c6e2882f087d38360d588989c1717242e590f89c0f38dc7df4e058ade305a700c56f00aa337e2538c16997b3a2c12e4c178fca2e9257dc07916c52af63528abc933746ac78a46ef83ce3f8a143cad9050e2a9a201c949140a284c20189fe891b00a40178afa843709cc5cf405580aa09cc5cf805504e232f410d82f3046a12343808c170c32337c16d8a910dde266a66fcba517420afc5db4c178e02402c1858b5b9caa0c62246ca05142623fc73889fe843701541388273197a08bc2b7856d0a8207cc66f830918ea2e4430c8483182e0f645d287e502ee086c34590ef065616dc239421b8c32187c41f8e0506462d6c10d848d23ba248266fc05504e209cc65e822f0ade2ec41848c7506f646548f881c50b6e4954690832b182d32f61ec921b166d31d611783091dcd305e77d8ef11bce065a5f2c19b0f9d2a4616d8ef0857b0af45d0405587ca015250fce3d19923b9a398cd370e61219e548833d13a101565cf88670c320152069c3fd07f6034c581486780aa11d41798a1f07b22eb4433822f113216dc5b68cdf179f2ccc5a1c0dd1611219e23a82f31132219c6ff8b6d0b6e1c023ddcd79235e1eec8688294967b037459e8b4d18ea2d0a5e0c2db1131169610a83090421027e0e381c3035d01562b78277013e0d6c50f8bc1179e484c92a85a5045e0c2410a8ee700aa11b418c45a58616169418c4bcf91322ec45e784d117ca08bc18491d104292f9618585a505b61c0422e4bcf8fa23dcc1578701045e332422e4bc1813e489c5e04a0786f6281a50fcf6904ed240611783092375027e2b7827706ce027c92a8cbd1936071491e831986f62ec204fc2770ade0d9c03c803d1166117c04f8217045e0c2418c8ee707632e9c5d98d9f07610c661018201180e3714470409f84ee15bc1b380790616027c16d83190e022e7c480409f84ee027c1b34a1d9a6e2a9a50dc3cd07f5281e4908be4934f0f341ec83fa92030d9c4808bd5193632f2480ca1f143628744808a07239a269a5e0cd79166f10944908bac916707c445943b197e60ec24fbc9f7155d166e39a86ad0b351dbe03f876e80fb2cdc5e7802d166e2f3c60b873d0d8a026403e8bc09bff23fc509840d142132861ce8e54819f033c650440180a210024e1c333138537c6208854297df17f42374beb97d6110c5f74def96ae2fb60ce843d08922fb20d1c21b17a1066e0d1819b0395376e7648ddb1991379e0038ece9bc7277455386bf15b2057c0e984990df1219e56a8aa715ae219c4914de19cae32642e98e8892fb0abc0cb497b89020e922e8c9871416019449143299e5e302419483270ba240e24b2c96512de25f43b5897a880707642bb8b20878b0f14201448d891a352a6edcc091e5e1f42631c433213a2dea60bc8471f952f0603f8c168437086c5f44b5797a62fbc15f8bc08bfb1a2434685fc95eb2b5c4918aef881a2b52215c42b15e90b1e1638bd088572a1c5778aa308562bc2163cbe9058e2d5a188c54906460c4415a449797fa125a4edc00f1ec1) (ReplayFast.packedGroup 6 0xb540c0822f212a16dc91e925906f61f320c0c60d0c3e0c2405987c913e628f404782d5003608bc71883e106223bc40c08929058e216c620871886230a4c1178ce3042e0364188858b162e2db48d785529253131c2658928947b065c4f9c0b306d92536556834d13c5252e1a689dc88ff079c67c847e90b746047aa885a86230c446ca48a389ea00c2412c9f3104a1a3a38ccaaf13ca2b8c4348aea85ab0f6416a471585b6365a14dc29b045d17be16e88a30395154e5e08ba6887f09bc21f42d587b6107c16a8c6d045e0a047ef8fdd1fe6154c10082030e2a3a542f74715880a0bcc23a8c388aa731d42a985efa32a255c3e64553880a0bcc23a8d1a85ab0cc411781f7080a0bcc44c829f05b6154c2f780c91fc63f540e681e706c62efc18b8d9518f2117c23a894d05aa1c6438a87830e4a12cc1b78a3c8bdf226411782db0bde3f7c5f581e70d4a252a5f5c22f113216dc2a98a9118ea2efc7f98beb0c1a007a5f5c46d147f255c5d84553845e09ec51f8a0d06ce47447b9869f0aa6173a51fcfdf03c63f5491380c517d6133c4804a2d867a0d2451649fd8b9e27f43474345868a28fa63cc9531906256a5f6d19506f528761bd8a1c906f34dc34d8a87133220dc4f74beb85f636d223fce3108fd19d6343868b0ce906765f68beb03393146314924d0bcd313627b861316ce1f7a5e9caa719e62b521d5cec91d3a0eaa2d3c0c50b4d270e5e983491385311613f84f91bad305e32087f6943b287456a4bffa41633425f4c36d190928de6258c38935b2af451b834913592f7e5b686be949f294c51b8a4f10d226b2275c4eb17bd216e13f885a97c31fec1934a5194a244dc51b4495892a3342451c0890642228c54a45fd8bfa11ca5c2d10517092f7662e868e89c732042718c7b09ce31e2271c4e109c631f25e9d10713992f4634e8c4c97871f7484789aa8fbb0d1c3ee4bc1a0062ea2033c0291d4a019a5c2cd97213a1d4a5bcc03104f52dd67ef87fa86731a2434183388f7f28343df8b8e911f234c7f9485390a6223a5acc85316b2075c48e4b6b8392046c0674b5990a6223c4bf418580ca061259eca791e292a4e6228a9318a9134e2698ba695db1a8c5764b0d8ce6372a581cb5719321f32447c1df111d2c065188b0c95eb06640944aeda18216c255eca371a6e294254ccf95126d2a4e2258b6a87ab0f540184a7199360d9a515c581160527c62b480308847005c211825c915f2f0c45741498bfa11ba097c25d193a021c0a44109825e3b0c084474f93a60cf454945118e9e14424d4c79917fd05e600e817886870d0c51940a7814e39fa4cdc69723490bee05782fa91b7071c46d499589aa26a2123c799048d0a462a282908fa707d43e948bb8006006c45d484d8006006c4264829809e20a24bec6992511212642482588fcf07c43f340a9814202a2413c06f104d003600685ac8f1f07d43c747e981d61fa2442c2fd1109207640e8207180d25c64ca876b12e125ee29f89588213042423941eb89c611240f5494d944e1cbc515431186221a3a46bc15302aa2c02467c1db1a3d0abe15882af022a34ba148c29120c50afe15f8ba0916707fc81b45fb89a217ec84b45fd8d0a17f2161cbc717d20b0c5e8485b91560cb2423cb7516f11fd61588423055d1f5e88282ac8f9b2f4c8368b588f771a6c1ba86cb0e5206ec6dd417582ea023221cc43915691da61ff83fd0b0e0ea2388c701045e37fa2fcc0112191154e184822f051e4352069cc8b2016034a288c3fb07fa014486a444187be00c221fcdc506cd100e100840282c746bc6458a1e813f17e42a9405591c20852018c055006201c6114804a80630154025843f00e215bc01883d91e2a184c8458d690a8501c602a83f9042e01c404f82751f76110204fc511016e01541fc851107b200c4038861924923eec0b1809f079a46541fe8a068a230f6402a822300e215bc3f2851104e609d43eb451180aa1f3410b807108831f045d38bb31b3e38d2018c03104ea085c03883b0834713f40d1403184fe0154288806f07b200c411180711c0a02bc6958173018a237404f8efb021a0cac344868b0c8a1102288c30900aa10fc388835b0a220fe415688988e2310fc1ec803100aa01c42b7859b199e02dc5d68769013e4434490459b806640d221fc3d900aa01c42b78c1704e2088c21f451b8bea419a288ce6108c306840cc8d0c8883146c603403187b20154111803104e201c421fc3cd084100c602a8223088200c4139843f1fce0fe2220c0550ade09dc12183d9088236cc18483f9055a3eec0cb4441846a088c72982f3088241440648b811ade117c23a82f300f2358489c82c688831f3418483f9055a065a1fcc00920650a4e4238be109c62f720d1c4e51e1d01c602a81a31aa20a4c8ab807123aa0fe423a856f00b60bcc89587f483470a4c30c807100aa0a4c02781a324ce25ea0d1c0550526012c92f822300e24144037856f00b6153c1ec883f10d63f6c26884410c5e02cc23a82f309421c1c17d835b023a38a413b823503462c8c89c815d1ae61b4436a8d010efe2e145388e0315d9110630f807908823394256444186120d9c4be407180aa0a4c0258223042e013c03880330c320c24220846116da166a220c04f00e200cc0048ee309a20ac444c42938526015422087111aa21a34025806f0dda))))) (q (q (q (ReplayFast.packedGroup 6 0x15d4828841512c105e618189a082af012c1148ba2823735947148bb881770f6400e409b803644e400d887280d320e41bd8c2a803b016c0258229044e01cc00e806921264a6400d8839178e2c8c89c9153024a026c0ec8a8115ce04dc34d81570daa1ca474690a515d212ac443409b80362c8c09291390d3a11f404d4069803a012c297801b00d202ec26e827f0f3243ec663865f0bcd02ee025822700e602c403486030c1e185400e8feb0a5e14ac5fb80bb0bc6303c47180911a4605e413c8c851a8e26d205dc0eb009601b4037801b0bce150c589802101761fa40598ddc817710fc1b640698162007402580730452006c0348b2322720c0c5d1406981e203ac2828068813b17d43d3401d809614bc03780cb017603c408d86150c06027400b801d0226349c8f280b1003a032c64a85e301660c463e4812b86da2e9204ec0bb0096027405d80b1017601cc0954179816619c41b6412b81662f9a08dc04b0452046c037908b02561f8a08dc04b019601b405d80f1002e044c037852f003a046c8eb91e51172497c058804b00de01b429780cb01e2005c00e8113023614ac03980f1003a232c72684ac82371a345af8d048177032c025852f0a5601cc1148fc7212603fc0f180bb02f2046c56d801d14fe1a3400b80cb01fe078c7e3804b00da01bc2418eb308620fdc68284970fa60f9c25686731ac9046e0258fc72126032c07f81e3017600748eb91e50622135c21892470c3601e408d43118f220ee46004179803a14bc301860f02f21e448d58091180105e600e8e0b14fd05c613d923304920d9a097c36d1ac902ee025852f0a5601b403780bb004207cc26c84dd025e09ec64990ae825f012c037806d0176008406580ff039a14742a78895117609fc19881030aee165205dc0cb01fe078c8498fc7009614bc036806f045200641df8fbd0776369c4178b9123ca0f9c05d861502560c446b240bb8d0e189c765846e80e7107c03940838d160c7c2e99051251a04ba039c04b0452089c037805b07aa108c20c8b811d7a3fac06292590d4a18240398d3b196501ce00d86a524b2120420c8fe7170214ac29786090932318c25384a508ea424c94c80bb1f8e079c28e854f24ae0f344ac86df04ee330c198862f00e604747b3812b02f2020c21c81710d3610d44b3847f091224f449f89410ed624d2244c57503a6165223fc99312e2265a21ac2fd03b21f1c0ec813902b21b4436986b30f6229d421a89c082e32a9c4b28a7715562a3c0b8876b0ca6073c4e94439803621ec23f880d003610e223fc01b12ea26744cf876b12d910e617e81d91bd62a3221ac6970cad01ce94c811b11ba01cc5d1411b803a046c2e78c0088470294211443389024962211c04b084622d413f80b3094a408a211c3d507ca02cc252842320463212211c0b324b2185425380eb03ce023c1f08113094a1264527840180f22db21eac1e70096089c0f983d5080203ac2119051220a044c34686870d16151487486150bae3002211c401009607cc1ea80170166433436b8cc324b1100602581f307aa10040f38d19002e13b473a923b1df614ac2a08017247639d40f988ab0845100620c8ebd19610f5603788dd116a02145c0431184e219cc2a084891ea90b8e77384010429035e5248907081a291a024c04901ad0b560e38b6a853732243ff407d85c62f7200fc01f17c60f6400fc309003e006c18883d505aa078c6388fe300fa188430e8e1318da2a5c6a38b0316ae4274086875280fb0c4407e82d509560f54709831105aa078c7f18309003e03647ef8fd5045e31b414d88db07a6144c26784d1078612846a58de1064e1934519883f1bde01f21eac01f03560b521b0cadd158d0c4605882d580f2007a01fc54904b1007e00f803f0a5614bc310860b0c3a2a5c16a80fd10060c441ec840504fe0bcc6eb8c6d0f920f4c5bf8d4713590c4600d83d505010b5613f801b01661ff405880b304fe375c3e48ba4858f0f945cf403f807e007c179852b0a5e1884305861d058e19cc252862105e60b5407e840509560f4c1b1889917aa2efc21a42d5894a188404780b107c22f544c38aa715aa1fcc4ee42c78662006c1b6836514f6078c05884a7094231c40bb8fe301fa3fcc22283d3080a20948ca8c9318c6255c1cd8abc807f007c059801b21ba0f5413d90df082a10147f98fdf21420cc4112851d042e0bcc06c852b0a5e1884184860b0c3a0b5416383611196127c87085730a8a0f4c2c680c9062210cc6418aaf06e6164c8ca8d7724e62ef4585803f0d7110ce87089e3087210cc55a443995022a747248ae08867006c5788a8715462bcc4cc8169026e0a843ba91008623006c4538ce31aee0e6c80988370e6210e216ac27b0036283412482431ca216346c242c784f63fcc1b381e31faa489c87e85a7047d08ee13f8f871a4208ec3fb401f85aa007c07e41818c1a187c43c401f8162060434f8309003e02cc11790b507c20b1c0cb8a910ea619042fc42c78d3e006c1018d9510a2311200fc18101660d8c320869f061208bc6a282c711ca007c2f8845f05623654777401f86120b1c472822f0b6e0b540c080b306c6190434f8d4508fe42543068135003d0b1e16a8309030202cc1b186410d3e08bc6a2847f1c620bcc8d38085229620fc34785f10bea127c1f0843306f62f7a0c0c9f3147a) (q (ReplayFast.packedGroup 6 0x150400380331cea0bec12e438783c6003c063814519790a8e2418e7703c60a8c23183871d8628921c3c54104e22b02151cf5709063c8c1ec801d1cee078c2a0908b212603fc2399063235e06020fdc2a309e619b47aa81fb003a0d861ef818085473c5c15181fb009613cc3368f5500de07cc2e485c506c2090c1229225051e46ac3088d2701a22f64010837b10ae272c1ec8c6e86c317142e584d103f6012c279866d1eaa01b4037821521fe0f6437642f784b2005c15841fb89e6086c3368f54839b03244d441818062144a010c361009601b4202801b00de22240c081cd023205740848c4b03f60bdc05280f1004203ac089838708ea02c444382f31646016c89c85150e521b5440442f787820f9a0aec1cd00960c2400d8b232272073417985150e521b54084801b080a0d84025806f111206040e6806d05e62c8c00e805b05ee0e9c7d584c7099e4604405847502ba04948a942f78bea11c423986191d8638420e6c11906c2006c5918405003a016c2fa804b1e5a085c0379139013606040e6847108ea30b46118515184a13943948ec70daa1e5c0ae873b2471073600e81cc8233161c2368393098e3f6c2668ebf006a04241b08405003a17d45a484730baa0bb481b8bff0232013479988dd116a02941de8c130ec20bda2eac01b06c217d400e846d0e9644e475f862908ea1a441c984c71646101402d804b0a2601b410a8d691c66221a2c3c393099a00d41b08405030111b61c984cd006a0d84202818106c217d41c984c71fb63afc01a836108e63b0c02583091c2107368d7851283032884849415981922332084c04b06c217d40c0815900de01b4059840521263afc1c98f57098e09ec7ed8473021227ac44c4181809601b4059840521260d840e6838708da27c413d912d011612440c0446d86c202cc2029093009601b40e68387003a3c8c2398451a35e08b21c3c46f248211b20e6c04b00de02cc20281cd0136006c59191531d8604945b041fb880a0d8406487eb03f507364f8886282b3012c0ac83090745056600d80b3080a424c1b08601009643fc0fa806f00da2c8c02d8e551d2611d421381190baa237407f8c13227207344438587070e3d5c140833122a6048c22887670dc61b640c781b702b1161e4318031180e081c81b43618136006c591805b06c244e41bd81d91b5a1b54394851597a207641ba450d8ec21f4a0d9c1d9069231640d941fb88ae07ec740809b174507ee00d8e8106c2012c6b487990506085c11190511fce1a342868245049e0d8c5178bf903f630d2286c04b00de22d483388b90c3211cc08c8cab11310e8628a858707fe070c1fd839d0a1a14648b983a1162208bc22e8c548743161c1ff81c322e614541fd839d0742143428c87910e21200e4c6911711d91c4657687108cd32ab42068aae8a2b161c1fd83a10f223edc40c880d098e133c2c3879107f614543348031100519a633485709033161c1fd839d07421434576480d8b0e0fec1d087911fea42aa401c0770a32143411647ff9ca614647404769847e235222cc45915a1120624091948a0715fc792405989e6016428c83a908ca0e9c0f8861124ae137c2e385cb1c12162c281441188221da2131c4e904c51bc63858372843b08743788e6a8ffb3fd402685128f9b1a1c346859f17e91f1e00d8d2512a902ee06480ba835f3e2464f81ae810f24b46c88916807f021c148803f047d1ebe1fd829107f91e9e30d860917e9042e0858af48ed7007c11942f785ee35923a4c10d1116395a398c68505be1d4a2cec139039e10fc091859c8e3338f436fce8105c5191629885690c8a006c001855b16f9191646a855b0dbe15942cf864522be11fc5d246df8036000c6018cca8daf46b44ed8d348da7137428782188da30f6413e4657844a29ca329c4f322f2421442e464d8bee2d22283c7490a0d17e600e80768baf088c02545d38fa23a4c6bb455d8aba2e922e7c3d90b6f012c5f145a78162055a071c0e31089165603f8cbf0f4237f22c9c27f0d3e14ac2978dd68acf1a14941455380ee17b2289c22d0095137610b804b043d13666a38a50891308cc46a447f8036000c65b443f82d2354a21cc1f11b9110d62fb8e40884704dc17c88b087ab0c1c1ba431f95ce3d7c557424d86b636d20cec2590ff5055e02580fc8177012c0804083a1060bac2e584de80e7159c4ac401d9d7a0f5402580bb0452089c946830f003a03bc036806f01ee2204079807304f6093460085cb206e4574041852b0a5e41cc12281570036105484e8cc3033a2a9a039c07302ae012c1138229206e007494680bb01ee03bc079804b00de0c7c51a8c6d177e0d9218fc373095616cc241833e82af108c05d8157003a03dc07780f3080a012c03982270a3a006c21c84891032268418f843512b609ec8ae847f066210fc4b144898606055a23fc06d00de09144408630887f44cc438443982ae1474025822700e6007405d8423087e0f5418780ef00da01bc07b8881060603cc202801b131e10e418f895f086a3f9c1228954887303cc20288710aee10e43d6843506621e0c8ae895710bd10fe0258227045240dc2118157003a01cc28e86310606006c5418405063e2e6a21cc8710f5e364a21ac69b1a863632211c073227e108c0398aac884707840ed897687ef09c47aa43d59072055a18fc5730aee) (ReplayFast.packedGroup 6 0x42433a40398662028c01c89c2814703240f19227015e086c35a409d94ca03245538103013a07fc0ac81e3244e02bc10d8d2b00de072c20280c907b2028c45c870b225628720acca65013a080410180c9020607c400e806f0bae0564059823b043a0d9a0acc01d019205645a4862922563c8a10ecdc104861bfc60d827b1936301a0f8ca65013a08040ff82030192040c0f8852f044a233426b821d01661bbc7f98fdf0476091c1b38dc1048621fc2c58fab15b6338c2fe8482848f1f9c3cf421d819214bc4668159065a02cc7ef8a71047507c6532876b02b202cc7ef823b06ce090c64d8f1504f5027653281030856027411782550612185c0a4409d819244ac064829520a2027405981f0813b394c010821d116a41442c48fdb00de01e4064829504861a34123848320f235dc681809d01ee10bc43a904a83e3007422f81f1047510ae53280c9052a090c828868d043a2a9c08181e3244e02bc10d8d2b039601bc18e8405117212ac12a82f31906170c250842a8b87489453242558192414412a8294863b01b4037831c85fb0bf453e45a78caa26622a6c1b5006600dc07c42cb867a0b2a218c5551afd10860a78954881f3df4116431399d20c4c0b389ec874b26ac0e981d112090e5e0b48e2e86f3248c521809513b90d162d6801b0a622814025891312ee0194584433780ca25da196c28f0a490ba60e4910e854b0abc63b4299866e0d12134c8d7164d0876003821c84ab006c2c58c5d16a6007411641598bca178c0ac403981921e6401c42539fea09da11cc1ff1c7e0914174421d802e0e92099c08f15aa04cc0598a43093e2b4c0b48e2f154d04ce56a89230926103456b85650d4204ca0f8c67106da090c78c41ef842e012c380410589da183c301852b24ae303c53d40bb9d02328c3d7403984860a6414a82010d1600e46bd832c815b00c4329406787b61b4201fc4ff043900e61218276804f006c013825f00722aec06480eb1b1e00fc00d825f00722aec0138d8f0392236c11291ff0192097c01c8abb018a236c12a80c700cd00fe01f822a80cf02b4129402784be00e455d84cf019203ac07680c50386071c0478bad176a2ecc2c884e100ce490c01380bb223e236a013c0eb16122ecc06380c501b22e5c3a280ad004e1f4c5a74067818a0324063825f00ce08d4065801b06620414134822f0e0628048a28a16820b2aec26780c90386071c21880ba80cf085c7948700807303ac58482a5019200e48058ba900860de407681f1175a019c5d9801b01b22ed45ce859109c207bc2078bab079602b45d388dd00521e14535810504721cca01cc0eb161203b45d6806717660a94642801b01b21c045cb81ed09fe01045da8b9d0d7216442708f090a6e2e9c427884d0e8a1e4c01c878911ba009c5a78397021e2e842e18bae80cf0a9407680cb0192070c0e38c5700ce21941e5842080cf03ac58482a50192070c0e38c5701da321406380cb01b22e9c2d3854d111a03240e181c718ae097c06c8067169e0e5c3fd406782a2112c0338041172d153610c8d3322221bb2152c21701d62c240768c8504be03240e380d9015a02c42a687111752010c3768ba707960a92388c2330e3208ba2a6c0eb1612031c06580d90e220f845d342a5975a321412f80cb0192070c0e38bb5173a2eac39884f1054a219421042a5819203140e181c703e208945eb88dd0a9a0a945e44731990a097c06c8bb3045e08cc2c8840f17521c663ec87fa8e23085c37680431a662ea2376c6b917691b8e7168f968237046c88d8a988db3484c9304691867a24422a9c01b0aa5180628789be8bff1a6c852426789d21dba0c4c2670a6a01fc3ca87a103111756322916e8b6346dc47c420d85c208322c3c0d31241158e2aa84be8587006416145158c8a1f52054c1e3015102ee05d8d6687ab07641ea450b8d1a1cc2272c309009513365ac84af10a511b62b188a28213006c0844431920208ca1decd511ab10e4e0ef897c86c329fc6e3430589de2fda17bc25f1a790b1e63a82328587003c1de40a983e202a2158c30511590a8e2778d6284e70edc59a423b803608ec14042598746395211dc10904ed086e0b98fde83f714c42d8419785ea243a0c0d0cb04b1057624c8a0e8237073c0e881d311d504262a0810903ce046c0ae8abb1b15057608d90a10211046e0ae804b00de09c40fd856d072600c408d415d8212150455d9040821304240c08f55058e00740ae81fb0ce608ea0c0c54102122aec2b583d90302368c1b641818212057426582c7003a07ec0c0804b04461504184845f1a4241448e782f71fa5060600e86288293007c185410984360f64025806d00de00742b6827304e205740fd854103e6424c0a485ff21fe142c3e88cc907be00c40c0904d058638f477690f3021105261399093003a15b4138815d03f615041b085d7009602ac02682c30212032c0a490d51dce475a0a4c1f30ffe233414788e10e3210c40a4415d82ba41140cb425d88ca03420aec19707b20f941e680fd191605745d64197854611b41ec854104b2005c53c8e7704ba07ec0ab84cd061201e442a82b1032d1336236825d03f601e442a8d6488db07ec12e827107be00c403c8d64870f2f3426f820705610a8e2b7854104b219cc12e81fb0ec2157212ec8571cee2e7c253825d0a82120c1c382a284bb))) (q (q (ReplayFast.packedGroup 6 0x32456d82db052a00e43ac85bd0ab900e6141843700710516033801d0a12006c00f8d8f082a16340a4841f01923fa41be914f05e63fcc34687cf1fae05141788f5105ee283410e8a36828b0a3c1cc8bb080cf051403381159e8a48b2033c41f028a007430a922d0b06151429d84d70d1a0f6c338849f1fbe019c6fb8c852292410c4ab81151aa9051600e801b0d161a1c19a819109de107c284868d09be17240a283c307b63fa47ef849710e9051600d80cb01922312050cff3028a028226cd011094e0502239d1f10b92410a230ca1506962812096cdf913fa04b2215c5310bf10fd62fb820e873309ec64988208413006c00185290a5a1a8c8e38bfd0bee232c298854913fa2df48d98cc91a1638f4104432183560a02174c0331cc2118409442e788e60fd417442b5941a0ad216ecda1190d0abe2f285e311b223020c0c5e50cba06020e6c1210e1106060e686190cda06040f386710956012c03780f11ece31b411d84ab1a8e10aa0e6c619039a06040f384ab00360bcc2e581f501fa0f84889885d14fe1aa45498399164507360c081bf038223c43368671095631b411d8079125e2d3a0c0c66d0b9619c40c08c11152a0b7432081cb0642073440d804a839b060460882dd039648bc7ef4181830202cc0c081c78ce208ea0c0c5cb038e19c40c08d2f1ea60abc16d84d9094a0b9a0c0c1c90b9607345b3818089b319c412f8c85085e2d9c55d442f8bde30420e6c1cd01921c52173c4ab0c3224bc6ed895716dd04562e58f53056604547ee89ab125e28b45b142df85be0b9c115442b925e2dba204c3b910dd0f5620488f8866b13bc7dc8532863b351410842fd8036000c46841038506040c46c404d845a08cc02690c885b3199c32f868e857b217411942a999e22e9a139cba5057a2d3a0fdc58103f509b644c82db0fc509562e88b08848f324c42c421d88ea36a207fc0fd01fe032c010420b8162422c01080fc84071ddc00d8c4a83e310f461d41e189de1f7a0d7ca190269056602586d282af497c315414189422ffc241413393220c1c558411183ba3242080c69111ed03ee6008d1c80af015c69940a380722992050c14111a500e607d80a10072012c0518aa7003648940598cf51fe6101420a830102024144380868d2152086424f862123220c62080cad5235e1cbc23a8bec81f7028401c80a3154e489456a89870d3a032402590e707aa1cb43c18ad913ba3f2420280b302ad028e01c8a0a814300e40508a0a804f009c08040a180362b5c55380a301f60c0405040fb83c207644cc40a1930e006c553803922761cac3d480a31486040c5328ad501f6454c562872f0aea147c23a837b1f1a14742fa8ad91f0e012c05040fb95aa44ec39387b10e5a162c07d8ad90b1609cc56981110956252a088cad50dc212ac7c089dc81f70d3c742827315a5028e5218aa714ca0c0406480a301f607644c340fb930e03ec20f843281f744ec39387050e521b540f38ad1015236b402d841f01f6023c2528fe115b204442aa826c815311d454b40a380362b5a050c5e30bca236446a86170c0e217418588cb055219041058b0080732a9c0818a650072028c05081330bb2032400d8ad7130e290c94b87290e4e1c5c3d880a914fa04dc8e281590c2e18641a3822f03ee080c16c867d102e2b642f885e511b210e20acc1330192006c56b8987252e1ca438b80a1015229f409b91c5148607c42c48585035e303c0ac8c2083e3006c56b8d9520a204241018c2f087236aa0d7ca4315ae1a1c2c485851512303c6d58c2e815307fc184822a8143028427280a8814304cc06481af0bae414414a810903e20cc4521834d066a350c4ee8a9b01421fa20f8c5d720a2161434586871486016c2ec801b15ae29f44c3888508ea35d456a886d0cb22b620d7c1331745064e27d82d882670bcc10081ff04a902a600e904c814700e45328aa7020607c40c980a301520bcc0d78200815303f40548e5300422eb2054c0fd0bae2e8a051c103154e299401c821d014602a40f88193048e07fc00f8133003608048a98c288267438406c8d790212080464583cb07d2023c1b78c29162a30bc611872d0eba1b844ee8ad51486369409985550f0e2b92123c01f04a908760818aa714ca00e40c981f101520324036806f01e216cc10e8e53162600845af904a843b03c412380c9015201bc2d985d7014a22d488282011b39064e0f880a901922e0467c821d0326175c05281e70eae22d48828d9c832733e40648b8120a2413c58981930fd1091e06481ff20a22c4c346831c843b03240f381f1170233e417980a5116a08040ff894e83e3107c0f8420185fa0bd44b441f1814602a420280c903e20bcc00f806f0bae03cc07b9051052a161408484d918da0d8c1278849143907c65d18405035e36442d341af916607fc2418b3a815306bc0548860835f02a40f180c90a9a07c482882950b0a06ba0f8c1e30192153405480a303fe1f5c6b480cd003e211a066c1e302e603cc35a40a981923fa40f180c90a9a02a42eb87e28153078c064829501520c5c2a688988153032414a824f20a21a2c0bb81e30656441445a801f16a5028e19880a901460562054ca31013a0cc406680a902b30d1c1a58a528153078c06480a91a7e3f5488288b4813b0d241a389aa8073299408180390139028e0649051052a) (ReplayFast.packedGroup 6 0x1536082860f0c06495c30b878f094e41fc1ebc7e50a3d0416298856f0cde09fc08243cb87960f5c1fd42c98606177c0928e8d0e521c4c164454382d20d3229fc1d31e35128e2518df4870f132426b853f10dd082600d80030c8a08242a183870d4233143bb8bad0b4626ba2a2c01b0006182c1c245438c8a08242a185310036012c2528eff0f922c5a2a1c4ab070f14c400d8645041201c430b8eff16362c5c58e8651149508266428c6d04be0e1c1048f76870f174464240fb8c86191c07d41f1987a07c461942e987f20ba20ccc1990f9d0aee6ce82bb070d149653c8d808a1b18cc1d044a3a05e33720b2c6b702ca0a220ddc40d105606ec639443f837620aa147c43f0cfa0a3a231c65d095910e637a84631db9069e13c81a704f50d5e0148b0885370c1c21c42218536088215fc2bf17490d0619e854c858710142d3401386ae004a147c479051d03fe20280fe85330d0414c420d838a0832003c0070585125e2a184de887307643dd422184421b0a0d9c30303650e8623c859c873309943de42c583e6313215dc2bb058a2d421c3cb73183e0ae46ce41b19b622ca20c6c1b11f9206e4251877c82b71dfc3be86d519fa056c0db818c86c31f3c005850c869b37d41a88e210cf507561ac81d50aaa10c433f8d70804f009c07e426b869a0254135424d94fe0e841b041ff968e2d3424b8b44832f35341b2413b8fda30aa01dc439169100de0cb8912806704ec689400b806e002c7b48280801700ec126803311aa08ac01b800b0012001c50682ad1b7e07fc1c3424d8066235401b800b04f60a0400383990a8a2d4c1268078873300cc46a8233045600dc005827b0a4a16aa194ca19251905161cc85ec801741fc00580330bde19142f484ed059a086450991510a3a28441948145134a11862558bdb08c22ada194c40d0d0105162a785970f5a1e0c7e4856f1429002e00585ef09da00cc11585f120fe00dc0048007000a2ec45d18839028a0ca22f8c5ef0c2a3da4646432980f20ca41bd45ef806612222e8c5450a9208fa2e1c535200d16ae5d18abf176d13466df838789ae2e3a01dc03b13e105160ff82710a823bec3248387065607148ff403981fa00e40a244c78a6201da19ac335161e009459c4305898e13442f98c50805714ac18240238056008c2d580cb0b7b01e40f181b48b5700ac011903480572ccc0158b4e806b1f241b680348b4f475c010451b8a360dea2c6cad9154e27744348ad285df210c17787c5125e2b4c4ee8cad15b1005609c801486ff292c523837f1469162656188b90395161e34b8de5251d16161ef89f08a9b059c72c440f881e01da299c02112410ff636d879a85ab21bc1fe85c90b960b5201ac0351d7a3d5c1e983e122ea16b463682811491147e5b18bc505722eea1cdc2270735014e6a084d120223b140298be487ff1bac386828886c30ffc545836084d32c9c1348a088a2b07bc2c38bac8a1325e45b144fb80f213665b084b185de251a23fc07912f22d82226d0ed07022752215c66d0ce63d146b243bf8f923522066c0ef01990e6e21582cc873304b46d7432d99822e8a0ccc1990342072a194ccc913120d6c194402f805e400208ccee7065a04d200ccb3307a6006400b8dfb009e00d408c83c90212229208ccdfb018a40b475e8399176a2ecc5d6811907d20eec5d58f6519ad0e666fd80c50096368c8168223009e49cc12f8c93175a31b408c83bf0ec24154160cb4f17420b0475f8bb6820f1134083431b8d1e0c6c7cd413f827e223a143ce81050d0bde71e822a848b1ba41fd42098c4204b61cc84d90a620c2c2c083990036000c26c860b070a26bc32291a307b614c4025812d08fe0d0c6368eff162d04b626c83990a5214b400d80030b0208fc5fe860b070a185c4d78cd50c8a468c29886a305ee0914104812d09620a345bd839b033601e21cdc53100360f4c1cd42f78732191417b91a287370e6c272c04b04a913666ea83998b0245bc35183988963395462944979e0a0fac3a68742887732ec6de420b880a082a21bc1ab10a90e661ec8d5e8723157476a82728123180c04881e0866b00b40148af6863b0f8450642ef824a42ea159c1dd03ae254a006c2f305de006c00186a30566003426884d70996145440a85cb107213648ff400d8036000c17982ef001a0f64159c2f305de3a9c159831d1f4e1a8c2d58f2b0b5a3f5c25d8140863b0bbc17986a31abe45dc02682b385e60bbc02586a3066a16b47539177132a268c6af85ab07b60bfc2bd90970b9617b418e800f0022438c1598bbf08750cd617986a305de0bfc2fb8db91b3213cc1ec85f71b32006c0018877001a22dc2e585fa85ef0f6c13d42ef8a620b42147c1392091062632e86650d1d05160848d94825f00ec2e58f6709561e3205cc3db0071019e62e827a8073107c20a83d9028a00e43108475003a3fcc03384050ae61a3428e801b01720bbc1d18c5d028209ec0c480790cea04ba0c4cf690f6d02e600d8631150612c405c414587b200e4310806707a600740a28b3f162a00941e18c23167e30c406c8c2703123da403c8bcb1842060c328859483132cfc03f8c3116c206241c88c210e7a1b1404c809704be33ec0c18f3f1b3905161ec80390c4230ba01cc01b003a019c56d801f1b1e14247f983d30d1a10542c68149028a00e413682f08073)) (q (ReplayFast.packedGroup 6 0x138c02a838f0e6a1ab439c87a30e7a1b1407b80ef009601bc20a841f03e6085c202801b01b2028c56b84831e46022414185771052340c749807b0132025c0c190e102260334218855506b206c455a4113989e3b1c62f40cd8bc216d42dc85bb1b2e307202ac0ef009601bc0038055011216f45b6408983e6012c07780f7022610e404488b480ab03bc025806f000e16f45ea401781e62cca003c1c7009601bc07780f7003a05c430886050c323cb490981b5245a3b7425d8007019a21d41de8ce523562a544e5851e800f05c425d8edd038e48b4025806f01de03dc909801d0c323cb4302861100da03cc00d84150436340c00b80071e4233441168c5d042a136c8d58055049e0da20b8c04b02ea068c123806f01e6071c1ec8607083e07cc5d8851b06f611cc25081710621091e0e386d88347012c0e3921300da3a540258247107201bc07780f7036a0f4c0258217003a20f46118c2d03463092123c04b00de03bc07b81b5038e484c0ba81f307a601b410b80f3003a0c2481d88a1116a432c0a387c107520dec5ae417587b203cc0ba90df048d05d616c81c7245a012c03780ef01ee06d490980f3003a0b8417988392076228445a80078786001c0ba887485c30f4c1ec80f3080a006c41e8b791926107c5f842d9880a261c5538303083e2f4a0e2c3670389071e2f18f17038d0b564e18b62838f03dc07780f3095614140e3867118da24bc5e18b6284371054025806d01de03dc1d387db083e135402580f30436013c037817b095907164e581c4857f002c76142ad9db6491c15642ab806208ca13bc1f11485098601882810411020e30b8003010616fa12bc257126e0bd4499425786060be44dd424d9712232a105c125218d07ee5838ff2805f00bc5aa41f5859a08620cccdaf033239cc3e787e2833308946d78d3105b639cc3e7889880a301440cc41af8bee34c20cfc32d05d906762988552832f2e2416c418b806210aa06dc0db031506062418c2a81a7077c40f40ad80f2210c5b0407382ce0c0c0e98349026e0a843ba83710cee19e438f8340806300c42c283d90baa034c039801b015a129c2668531070612ac2a784a115921c747f28de90d6102b60188569006215941ec80ac820b0dfc4d540ad80e600c41ef83e506da1f2418486a30a62163c10b81fb186630fc5a0802d0a4248dc27e8bf91dce30d203ac2db04e500c61ef8031015a19b4018c3d9175a0f3401880751242060422083d91916041421b889904da1f642884105806206040398105099613b411783f905d231fc44c4105830211040828437113104160c0844100e6065c11786730209065e01880751242060422083d900060fe4285867310aa29e453d8fad0c3e09320c0c03100ea0f642208bad01ae2e943ee84ab06a900c61ec83e500e60604236803101fa01bc6574181975a01d410581810ad60c420c0c07500e603f41118fc7021200846d3820b1fce067c842853b030206745f0827f057e28bc5c48c42830301bc0fa81811ece22d453f855d0556065a0cfc07501fa21ac010407580ea129420f84a707be0f941e6803123020424039841901fa088c7ed87c910aa1d0203ac3df094a00c424c84a720fe0db43e482ef16c501ce03a84a5033e06bc329819f00ea1a940d7807304ae183453d84f5085a173c29284a70802139212bc80100e906be220819f80ea15a424c83e5094e15942e7854f0f92046c0cf81bf041a06bc7b48ba4841b28d45258de9148906fe4e689e71bd227820d7c11b035e0254408892b1bd224920d7ccef02462cba0cfc3790b1905f61ec8bac81a716845d6407587b22eb413b81af080a01d42b0855b10ee22da03ac1af0b9e0b5439081ef04ee156c0698075033e418c12b8e7502fa07a410681ca833f01d42e782d501a61ddc13b856507ca066e1b6826080eb0b5406985cf0eee09dc2ad83e500ea35ac0cf826080eb06bc2e7872103de09dc202887705ee06fc16d82e1033601d413942f783de070c351822085ab10140d7838304ef06bc11fc40504ed06be20285cf09da191449081af079208fa069c46d080a173c4f88569079224846ff80d3035e07ba13aca2f0c821f2211fc405047e09d413bc2771bfe24840f783cd01a509de20285b684eb129c4f884a50f922c345d2423fa2a219146c7803112b2198411f42458702233c67642278c7a18ec60087f083c31a7c2c99284837f1a8c90a41af8bd209120c8ca7f078a3252082c64500e5020e00e90a28073185c277852b0c06183c92b8039044e020c05ac839174500e629884ef0c2e041430a86030c1e29ec05a80390a56495c001822b0f1e0fdc0d78c010b9211ac1ec85c7032206fc00183df079a06ac58f82d5140d06fe1fb83670006192c43a4191894e12f41b381bf065d00e629884ef020a180c3078a7b016a09d492b852b003a437401c8191082a125a05ac53109de0414301860f14f6495c295827f03c202d400e80b921b9071641c8c20816b1534298860f0c06495c30b878f016a10944908c8e816b0414307860324ae185c277878f016a03a403c83d6816b185c29884ef020a180c3078a7b04fe495c3c781c504a602d413b83d9050d02d61ee80b707a202d403c82d484a7479417b41c584fe30042e485c70c1e14ac0f0861509de47c43ac8cd117de0e7c2c58119038a08ac195912304a5) (ReplayFast.packedGroup 6 0xf64064832100023024023807d03c6001c7ef8ff31f3a411c01580ed235e11141d5921302920c12076c00100fa011c250802907b2437c0418c4711310006023807d083e001c7f980290306097c1e980d908de0dec62d8b4b1892000458c40c9808e01f400384a11fbe3fcc7ce90470052489c015801b1dba032434780cd05f61bf43838547074e18940a485d30b4a0bc2066c04700fa00a41ec83208193011c03e80071dba00a487380c51fbe3fcc7ce922707b21a0c064800b0fa606ac15f90db099e0b9a064c04700fa001c308861f1dba3f7c7f9904700520bec6358d77014320e46ce4047878601f41ec83d300f200a412f800701b202840238b648143101420f802b0fca47ac6c88978808f2bf45988b7104ce2da2015c0470ce20f0c13f80470056181c2f185e5031229fc02384ab00f2101420f802b05e6025c30381890c32178c327802904be0f641e98007093e4524239837b160a2e1c5c985c31715025e8f58cf312f101f605980288057107c0148e7321c2101400d80a10d1a15cc01580ad08fe017c28e80968057011c050868d005600a41ec800700360bfc8418671171201f413c8c5d0f49025e34f862b08ea025c39780ec814300a4739802b083e101405085f705fe032407640a1805239cc023869f083e1a3c31f84628057011c00390a30056071a041c4710052001c050404781060bcc1ec80cd008e078417f404787b203342b3808305e600a420f869f008e189c0da8482819b198c1988083095601e4179841f080a044c460866b1e4617d43788755067d020e04184ab000e1014066833101e603d400d8aaf0d3225e40a485f70cd603bc23a89cd205225da07ac405190503ce641847e819b00a41ec84ab010610140238cf300f225e416a40c999e611fa041c41f0956127c56a8aad13c6121c570407d828604fa023c35d182d00a603e8405019200a41798cf280532e8c1688029095601f40648405008e11d40414047805212ac03e80c9080a011c041cbc3226d011e014841f008e0dea03ec41f00362b9c20a8029083e01f434f808309063c8c06681130d1e19046358631095603b603c91eb16c1033620f807d0106120c20a8029003612ac03c80cd23d62d8431883a318d640dc5ff8c5d0ce23cba066c07d010600a420f84ab00f23c8c241869f082a1a3c441864104ea2d8c6358ed5041618c46308a9d05422a1a041c029083e1a7c46a804706f630ac31885f7061e189c0159264808f1a7c00d83af008e020c015c0b9005501f6014841f00fa12ac03c8a47131a2b543ee81250ce22d8a03ec0290d3e107c00381490bee01f40a384830c4603cc0fd407d80fa001c0a485f707b200a400f82f301921a6c20f840505e212ac1ed90e106ea1cb437080cd03f21fdc077836308ea05d45df89f880fb001c0a483d900521a7c17980c90d36105420f801b05b612ac1ed90e106ea1cb437080cd0fee01f45ba40cd80f200a420f864104ea198c5b1820b153a27bc16589988193107c5568977005212ac06680c9146a076c014864f07b210148e5877f0ef61d9468087511ab603b4198827506760d4c13f87f7118227442ec8b89055e25e422a89cf014626c46db82631c0503b6014849f1ab610140ed80cd019217dc014841f00f203b4284866b0ae63ffc28e8b4905e625e487289cc81db3d2c28440cd80362aba064cd5b0052001c06481490c3212ac03c833e819320e40148097895611fa014c41f0052025c06480cd155a105455881e3003602c4557855512ee0bcc20f81db01da11d41b98259107103b600384051fc6028a066c0cd060600a2066c0c9068e10146c880cc81931d1c014409780521d1c3e4841f21c200a406480ed082a03d404b828481eb107c00d817881db03240bd841f005210143e4841505e644dc23a829d04b222a2064c41f155a006c55780c9080a067a064c01b0346275a04bc555034900a67f283d907a6001c06c80ed185e308c58a83bf184200a4274818303c602c41b281b101f22cfc186873d01920e643628c0b012e328c03f8c2681db0f6420f8405042a0db4082821b01da03d476881f284370db41ec8c6c842b0f6420f8007080a02c47f480c9042a351c688421598da324c7a09063245a38320f9cc8504e610bc2ae41eb806220720eac03109b9071e0038232836b105463541b1a28e1e1457c417b880a05ea0d2c41f080a2ca42ba8aca834710144e68a35033f0754558417b869e36420bac88d03dd05ce573847d063d0006703800082e3212c3978840822702e460d40f78746051c24a81ca81e7006c2df8083003d03be05c845e819b107c4c640a3959a069452e4099a44e0c92046c28114850226192836c80f7002c3e9405593f639746894017833e0baa003c3d9002e03cc13d805508ea005c00380f3003a18a40188c93083e351a02ac04b002e001c07780f7003601542eb8309052a10545d8861f170a47dc44c4055809601bc07780f7036a107c003801d0c52012c796801700da01bc07980ef01ee224434f807b095a0f0c02a817b220a209a03dc483002e012c036806f01e603bc07b817311920f0c0464055800e0aea00bc3d3174e00745d98109002e015403d8089005a001c00e84e3071e1cd4356873d0d8a012c1e1821701b22ed40168bb1175607ac2b18f268113001c5db407b802e00b40038109003a)))) (q (q (ReplayFast.packedGroup 6 0x5a402240ab89562f0a037c06d0b1e22ec2988017052e30141798475090e1afa036cae119e6325c1798297148900362c78035002e1b1c2988099080a10740068a6880b3012493c400d806a005c363800d1366296c1a48d90801b00d400b86c714b60034679403b88f2345a01ac98f006a008c5578303094e02b201ac035131e0c0c557402385e6008c01acad702e6263a011caaf131e00d4179803b00b2279456b848715c6008c24d8aea80b32b5c254835b131e2bac5578a9f0c6a177c79a403b894e279401a8aaf05e62b5c1b6848709362b8a01ac98f155e00d44f2805900762baa02cc2f315ae12a40b9403b83b22b5c2ef834b1d0e2b9c24e84a915c6161c5754035806a0d24557403595ae049c0c18afa803f006400f402393ca008c5718169069a2b5a011c4990c9e27dc5738e8715ad008600080191d05007609b85eb0f16170416b4007800e006601083df004200740258217003200a412f8bb3176a16441fe8cd7078e2eaa010c01d00420a4c5d3804b042e008c00c802904be007406c8bf3071a2ecc59987351eda1ab45ce84bf0212341a011c0b30031008600c80b30046006400e804b1e5a008475f80010a2608ec01a91af23aa106471e8465235e01640cb87f8806b012c10b801d076100860008029006a4964010403580462e8c00c8001009602ac20c801d2126008c7968029248a0b0c3c8925f07760ee441c823925320ca40f58b8e80473afc00c803104f600a4000802319620082011c0310096088c00e81ef0052008c068401980da0f840008019175a01b407f84a5094e00d200cc01b007600c400c8c931492078c0008bad003a01e44978bfb1765006601d804b044600045d681e70042394c0e1806d1c56006405d406d81da000401d8bad009601b40378031003a006c0758fc707ce037c6498a4901de070c06280cb01fe1f4c24884a5094e1fec19589ab05323102077c01b007600c46498a4900023f1c5d6804b00da01bc00e8b811b4600841dd87d30ff631041938a2e81d7012c03780f101d602c42d940ed803a00ec018804b0446085c0008bad0552034206fc03b006200041f38bad0096088c20d8ca31576394c5c0802081a32ecc5cb8bb5174e164491b403b80022eb406f802101960344025801d0002006c7968da300761a343438c1b17121d2c077403b81be008400e82c301da144c000925f0196368c00e80d101be006c28c803b1d7e03be59e87f881db037c01080010586497c06591e11b4600745a484ac81a3012c03780df003a000407880eb014a2eb479688b5004240ec07680d11dce144a076c0df00022eb401083cf21e5037e25384a50621034606580011a5a16240684077a2ea2b5a026ca11140a366c6c84049802e006c03b85311d4e45dc04c8ccf01be1a8c79584130d8e3ac40248d51090601340a081e901ed037e20e801b098e0262066c0170c59032617e80c7802e16ba05cce53166d02be29880a1802e414a04cc5ad002f005c018864502fa10149188f2a802f15a41f280af002e00c42b282d1077d005e1ef80170142163c018800d03aa0262057c01707be02bc01882170142163c0068099967e308c0168098815f15940be80b90f92006c2a78499019202bc06340c991f2244c495892503a637a2063c7c906da2d0205cc01702fa1014050856508ea006c2a783cd24ea0f543bb86b106b21c741c0899b1a9e1cb43938acb124e1b3438280c1012a1ed40ff826a815f1f2406f81bf012a083200bc5310b3e330c02586890a62167c2ad801b000600c42f6896b070a1b5c16880168143028429880ae8143012c0508031235e17b2057c0a100621142050c0a1015e012c2988417082621dc28140af815e14c415540af8afe02bc0508031198614f44b583290de617b2057c031015e402c2f640af814200c412e80d11ca6119c1ce86f305da104c6e78d2d054e08f2050c0b9018e02bc71e80a1079a058a063c0b9206202ba05cc03111a902be018864504590286322846900623caa04ccc25185a1f846114083880a08cc28a8dfe80fb293422f40698f7e09ec1248f0a80af041c5d740478052000400d853321b900f62508aaa8057059c0de402980022eb200fc0b3000f03f4000c001000e182c30485f50bee107c034400780021a343448007003e0af43b5401f805600a4003800100ae171420f801e8053011c000868d0d0a00a41ec83d3000e02bc8738ff321be08ec06280c706b606ac01e88af0bee46e202bc3d907a613e4000802b0052107c00384050bee052417f84dd0c5211d40b88b9100fa0b4a023c029016600ac01483d9000e02640238057000e00042fb81490c5217d476e405780021a24342841f000e17dc2fa86090c16015c10782ff1856086422e4057800217dc671860b0bea0f6401490df000e3f7c2e6802b180239440e280010d1a1a142508b7a808f001c20f802b0002173400fc68d0d12295430384db0bee17d415e84dd05fe155a000c00700fa3f7c7f980471f3a411c014922703c600ac20f801b09420004343868b017242746338fab0bce015c00f822102920bc43118c0920e9015e448862a8003011c03e81e3083e001c2508fdf1fe6411c00080570106185431090750282033460480a08107001c03e8fdf008e078c20f80011fe6411c02b83d90052437c04183188003011c03e84a10052) (q (ReplayFast.packedGroup 6 0x287c2e48142806f00dc0d784ed002e00c42f482cd06fa062494c81c9032106be2fb84ed006214ac7d381b1065206bc1d441b18072005c0c4803115b6269a0d7ccc90abe41ca0d1c621034506964c88a1500ca034a0d1c61b0a6217e42f6850f0b5e160477a8210805f1234017404992f2219c5b140018002012201dc0010075067e000840e833b000440140b9800202e2041c0010105000e00183868333000412241918002000c0c841978006089a0cac00105d103ee00180fa831b000416e4037800200da0c4c001166d060600184088123000c048417b80023dfa0bcc00104a905d600083a48203000408041738002166a06bc00101ad046e000811a82e300042d840878002021a0b2c0010ff9058e00083f8819f000c0674161800237fa0adc0010e41052600087c4828f00041c041438006301a0a0c0011dfd04fe0018bfc82670004120411f80062e5208bc0031721044e0018a7e8213000448141058006280a07fc001124103f600188c681f3000c45e40f78002109207ac00103d103ce00088f481e3000448240ef8006137a076c001121103ae00088ee81c3000448a40df8002248a06cc0011225034e000892a81a3000447f40cb800223b2062c001120d0306000890a8167000447d40a98002245a052c001123d026e00088e8808f0004479402980022432013c00111ed008e00088e68043000447e401f800223aa00dc00112310066000891c800f000448d40038006000600f801b0046007c17980190002001c01084a7004e2ac44c889e70bfe1cb4370849915b22b940b487cb1c4d009e0038499013600a402389cd13c226ac89e8026813702a400340478052007c01087c9000e0bcc0008047014a10cc04d40a592ee262c89e8de881371f240e7809b0df22a9a04dc1cf1b06083455486371555011e0148021003e0bcc2aa87c7186e28d2014c0192142001a013c555069e37a2010c4a5000f007c17980290036009c591913903b244ec3968783000e101c014801b22722c8c6878ac4800f006c0148027000e011c6254007803e00a40138021129a006c44382f322722c8c0ec913b0e5a1b8456a8007011e0582013c001003203f4065801900023f84013869901363cf400f8977139a438404782f3096a25e40ad409b803e0bcc013809b1ebe02cc6a3409b803e02cc05280cb0062000404d83b708b6127c5f4409b803e0bcc0138ceb0e5a1e0c04d89391a1e277204dc08f072e1fcc4c54027811e2ab434d801918e2278c55681951319007e5d18839018a006400088d5061e336c013801f18e247fc18785f706da0d8c34f8197054e237c32685831801009e01080b5018209fc5d180270002026c06585f70d3e034431292650bca478c12640d184fe2354297852b049a10ac0f040c1818200f2062cba3004e026e04d80288183007c3e440bb86f60602058c2d109f5009e000801901fa00040f3801f0032023c1f284a501621264013889a815f185430c822c815700646fd40978032398203fc07f1dbe060c29a87330e6e1cfc3ce83b5197e12147b14095801a00d2040c1af0c0101be35180171e5634746af83f480b7016c5c186a10cba3ee400d800307b60d7c607405b894a016c5c1853109561a8400d801707b6127c6628bad1c3a06640ce82f30e3a124c1ea84871591016e1ed80990036000c298805b0b022e543b4405b803612ac7a38531009636bc2f68621003612ac7a3853100960f846d785ed0c2e0b74024cbd504a901162028bad083a0114024800d175a00a45028913155a01644bb806509562ac434a8413154a334c6528781096d01160148049089a244c0068a05175a25dc032805b19a6011202dc04912ee273455680291226003450286c90daa356c1584049801a00a4037804905e6025408d805b1422249c4c689e300ca0204652872b06920dba04ac04905e601bc0068bad0052016c5088927131a01942098acb01824a542558ae88103334c5d68413159501260378bad00524474037800d0092016c508898d060e3572037c00d05a233ca01dc92b00de2eb43518017003600ec66286b0807707740068a1502660dd439686cd0e521b544c88065094e279c56c812324121ee401d80e108ea04dc56f8095150a292c24c8823046d01be202800d142a104c56780c10d962642036c0b70fc9016e20e8bac80b3075c4bb404588262a92006c0af001a011400b9207080a01641798cf317a62634574834b059100f603c84b116c5003602285310d46487c00d871d155a006c48981df0a621a8c90f8aa5156237cc3c08ca519a6016c006877b1a02380c11a80bf0af20a2c0fb871b0d2a034c03689cd175a0f6c0378a351fca099408b803c80df14c400b823104fa1284184833106b62aac53b8e5b151d01b600d891303be00342bc80bf1562225c44981830d9e3f24737818d0dba01fc3bd877d0f02024c6808cfd194a380c669853902ca1f9408f40458a621a8c90f801b0956127c0368aa715561c7455689cd02d201141798309012e29dc0408976808b003400d8913017e12ac4e68297146a02ac022406d803612ac29886a3243e01b44f183d519e636441798297015501b600d849f0a621a8c90f801700da2b2420284930b5215f4179848680db006c24f800d00de02ec05f806c8177249c64b890680db127c036806f015602ec6c88a468177) (ReplayFast.packedGroup 6 0x16c104806d1749011e35180c6807b00f41ed8b83022a123a01ec3db0bda1a8c00680cd00de14b469880810bee189c2e580c88067129c00680b0805300345154027808a0262012c1a90319008e82a87ab1e81007e08e8c2b0276054400f8c2280432924520840b0189007e58a8ebd033d006e00384ab00f21572003c0070ce212ac01e4007894a001c00f84ab0332012409280330bc6179403582fd0206044c2b986710bb2193c00d834906a60cf489c802109661dfc3bd86d50eda1d943a887710562108c22a8453084e008c5318a5914ae297402a8f8b075a0e546e98e9314c20a3c52f4023817e12cc3c08ca50ef6340435b828901ca039c11a808f0126061c7f786b31736052c52481430159008632785d90956012403585730bca178c089810305fa00cc00f800700360d24556401b83320494443801b13aa26dc53789f506660c0c34d92091ce22c8408880610c71006e09284b30efe1dec3c087650ea2329422a8019139e275c4d880a31b6e387c9068594800f007c01985e30bca01ac17e8103022615cc02484ab0bb2001c0138887004200661818cf2800f066409283490032029489c810101da038434c84b31ff6030c3bf877b00520fbc3b28751072a114c1f68427075a374c749801b000d007e01985e30bca01ac17e8103022615cc02484ab0bb2193c00f81490046026c07580f3067a030c2528b23008e051c25986991b0e1dec3b18d010ea2380c13183ec803f129401985e30bca01ac17e8103022615cc2558b23003e250c4a289311276077c259869903fa3e3c36080bf07de33dc0128d3909c2361a00fc3490bc6179403582fd1302074419e83530692178c2f2806b05fa044c59181030ce2007a03ace25142500ce2528033067a0d4c1a484ab0236178c2f2806b05fa040c0898671227201d400f898080eb00cc1a4804908fa2ab200fc97f003e2574407881312de1a64054403388ea12ac03c85e30bca01ac17e8103022619c40248075094a221c03b8087126e20144038023128624c41a3803302f1021e23e89e280ef251423e89f480eb0bf410b90a9042e1a3462881ef00ea0c2a035c5e50cba1a7c34785f509b621748e38671009212ac035809d06660d2405d89c713720bd4043406b8cba1a7c34785f50be6136c42e91c70ce201242f185e5095601ac05d87f500ee1d3a043cc2b08ee12944e4407780f211fc4bc82b704ae2ddc19e847912dd01ae2f2865d0d3e1a3c08b85f510ba471c33880490bc612ac51782a5046a152c12891e700d60d4c12b847e80d726ac51180f102ea289c51c8a3b017e04f40b486e707fe1dcc37d4049809201ac34f885d238e12ac553807904021362035c5e30bca040c17e8ad714ca044c2b984ab0c9e01dc05984a521c2454c56a8d91010e01ac34c8f37194e35fc67f8ab313f63e2c2708cf70a6a148c6ef8558816712ac4ee40778bc6179417e8ad70206299408984ab066201dc059882d106227444f481dd03021a6c1a3840b015212944f740a9872612da03bc3310bc6179408182fd15ae299408984ab06920d4c44e8867113e02a4559840b094a01dc56a40bba38e1a3c1b5824b022d01de1c98ca68093190425580490302219a024c4ab0cbe2bec25584a500ee1c6c39286410cbe47ac6c9804880ef197c2558077094a062a03bc63f0c82197c31784ab00f201240c080bb16c605240908313057201dc632840d15ae047c43b40778956190432f8049030202ec32d868b0c2e48d403b404980f2012205dc405095601e487684af0c7e190432f862f0d3a06045b180bb02420bcc30c817d06260dc469b829f0e5a1e0c29f85e501fa12ac23d89bd19420f8a05dc07916c60484189817d017642e44b4412192e604844e240bb853e0ae466880ba83172ad44f78079039a26620c0c333069227120bec3411cb627b20bcc4ab02f211f46c88333069224d20bcc4ab226e1cbc1998349060624d20aac04b02f1054e1848434828700c413e4129802e0d1208ac017034501660ee8058816b132405a410d802e3312085c43d08b102d626b81808123183c04840af833e08ca041c4ab022a096c1a18c0c803710a400d404f809e12c403c8b4e809f129c0014037881a41648cd4003806e005c0c5918100061e9c4bd8a790312013c0be840509da02bc0e487cd22fa48f4018819d07ca020c2508fad1a96058c0a74083806e005c0c5800312b215040be819b01ad013e0c58037002e000c4ac818914f213b41ec81808007000c05a804f012e00dc00b818b010613cc842833909b600c41ec8bad17622d3c5d18153033902d60188488810705f405a8031002e0f3404140cf806a2bbc06f40b5806202d2057c0170ae242146734003802e062401b818b00620f64001857109e6306c50d40a78cd2036201bc017006e012c2b680a702c205f2053c017006207d410f4037806e005c0c480a7015e00c430a8233019e05cc07cc9511745033e308856d0b96050c089820702c61d4a053c017031200c40aa800b0b56323408682710252033c3a4810b0342029c07c81ca82ab00c43f140b582e61f8a01bc3d9175a055400b80b509da0e6c0188035174600dc2068631206e0c620aac017175a06740188bb11746055458440b5816a05f400b823e816b00c405a904d0c5206445ad40b5806202d20d7c58b21a90646018822d040e))) (q (q (ReplayFast.packedGroup 6 0x1cf4362802d00fd000e001801102e6005c1f4801f004602145d6821f00b5007e0b98bb507b60f0c1e98bab16122e9c2838b3280233b6430a8173003e0044001801707b60f0c5da83e9196a0cd45d58ba716661d6c1d9401f897605cc008401380263cf40394013807e020401f8013003612ac8708073003e2734259816906621df467e8979031d007e80b801381b200ac0398051007e009c87084b50f023294502801313b22ae401b89828027007c5558027139a01cc028803f004e438425a877d19fa0174009898680bb01cc028803f004e438425a80d900561e046528a0512ee00de03281bb087e01d2015c03f0101009e01f80810306007c0398051140a007406c80351126225c02c8a35010e2aac8cd86330ef61e0467b871b194a296c0158bad004e162c06a805d006e022c6e08235151e457c18a405d81b200d419b8ca8806f06e40b7816d006e018c357401f940a017400f84a11399007e06c803f010200fc0a3807300a212e43c08ca501ce06e4553818300a21f9400f4073807e2ab202ec33701b100fe01f84a7139900fe01a84a5002a1a4c06c805909322aac553863302d2176a01ec1970a9204fc41d402b80ba00f200fc1271aad00760278bb5003a00542aa8034803b12ac2588f45169d00564c8801506062ac200ac03f002a292c3f7812a802b021c574808d006a034c558801f14da005400e8309150a04dc422872503ae02fc359808701262ba200fc015003a0c2454281371562021c57480d3006a129c4f3859900e62b3c71d8aa0802b069450a8ab1010e2ba40698035002a1014047829a802b021c57486a501a600d455888450e5a1b8400a8475171a279c3f281b3036e399200ec0d3006a2ac44228725002a075c0438ae9003a2c540a8814d003e00ac01f89e706da16645678e3b14da02fc359809382d21264572403f810e129c574402b810e3744574401f81a600d455888450e5a021c5748aa122be00ac046401d810e2ba400e915f011e2d840ca8bc4803b058c0438ae9003a2d84167809703ca05dc686401d802a11d400f8ad8802b00540438ae9006a2ac434d808f241100565588035002a15dc06988450e4a340435b87290e2e39c434d806503ae230c45f809300be2c8427084ff0a6e00fc00e84c48127034c01a88450e5a1b8439486d5010e2ba406e8093066231a40464093810e337c5744015956229b400a81a4811f2b64091808c802b00d434d8015150a04dc371812515b1005601a907915be005456c408d894e279a045cd79002d021e55880d3006a10346798ab106062642015c6e102ce036c0154015824a0c0c23c8014810b08cc011c031176a2eb401a8591176500860a78022800300040104075800201d2041c001019d020600080a6806b000401a407d800201f203cc001017101de0008a1280e3000452440678002019a037c00101ad01b6000865680d70004166405b8002058202bc00106f9014e0008d8e80a30004419404780023172022c00101fd003e03c84a7035606a40078045006206a40464045808e06ac02285c91fb1011601886190956181c0d48281199211bc37b8ded038201141a181f0808f06a40078619006206ac1408a3e808b06a494586131bce08d401881ab0502020c02286f7085e0c8c14891c6808b06ac11a8de700620a0404180450956003c30c91e91d763f9413b404589ee04bc074400f8062003a01dc00d00670f7c683402980e21f8a013c00101ed008e000819c802f00040c440118022005c0118f6904f1005e01280168047005c042817b00222ed476c8615079e04cc12f8b09174e01542e18baa802f00445da8bad1db218542758b3316122edc5d380dd0f0a1ccc39e83e70d561b143bc80df173a110c5d7810f00a6122c43e8ba908ae0fa40b54011a0fe000a007cf6918d900361e98bac800b3b642474001804e003401d852d0002011401985a3175a056c09483011746188430b857b0b0214a400b826100522ec40028fab001e34a41e0820304f6002c776808b0fa60d6c6558104801f2edc5cb8899169e2ea48398056800b00cc5d68bb7176215ec2c0868d0002005c0078011000a2e5c44c8b4f09a241cc0118baf020e080c8a0870e800b00440078005175a00cc00080171a520f0410190e3026100a600082610c2e00345cc8029198201441364045808a011a024c14f0432252201dc6a3021900ce353810d0076028431080328077107424c800d0096016c5d684a7094a01b4050804902fe01ac01d8939019626144bb8991131633bc25180dd07d62c9201dc499094e129401d80d915622aa44e68aab00ca143201dc499001a012c25384a5002e0c1c6158617007605c44f389df16562cb434b86511bb100ee0068d83034a00ec56f8ae50cee0e82036ca05129226945058a150a86283a02dc41d0d4e016c063406b930e2a9c0af830715a2261c55389dd01be2b1409c81851b11016e23a80a1001a012c253857b02aa016c76c84b1169d016e20e84a70002003400b8cb3001e1d840a2861717a9012620e86a7097a070424c8001002e120441a8d33231e00140078d6d196500f605e80e680030034025803d170618840968049001a2e0c6d78011000a00f430b8d6d1d9a000202acbb5174a19445db4049809200f45c1805b035a0db41b3826f001a0c2c2968545211a0bf2024c03d1706) (ReplayFast.packedGroup 5 0x2ccc5f991471fde1ccc5cb873f235e0fc41f483b31755005e01a8bb3009e341c5d68bb5004e085c1168233002e05941d8401780460fc40b28bab174e097c5998017228d009e01a8bb300762ecc0018b4f042e2e9c26982a91c6a48e47f784c109fa1ccc5cb8ba90ebe38f4372845704262eba011c6a502ad0086280805e802700bc5a78b0900262e5c5d8873d0082054435e401989ba0012004c00b050208bc00c8008803f0a0c163401b8486002200cc03104f60a342018e7d1972022425280f4801b0034185401580f6432c0d3400d85b60032009c2a9174e2f541c740118aa21772006c1ef000b004425380111292003400a8013134a0764505800502b900460068011142201dc068840d0099004602d8460801b25242558013060601dc25281090036003489d83310e5a1b844d2849f1f02283a006c4a51421002652d800d12be0024060840d0031003600689b314ca29a406081dd0022001424c8a66802300542528a688013002404a89fe8013085c060800914d21294536801303ba00444d9849914ce00145324011801200362538a68801300d400989ff0602004c060840d19e500166fa872d0e461b841a886330b0e4a442238e42800300142528001003a3af41e98bad018a129c24c8b4311350016000801d00de0032000c00500023b6475e80090c2e08ac02440099db2157400f80110012182c30e803100420c2418e800106ce02dc03484a700f1008600284f100fa3d7418d401f9db22262008c0090c1600440028ed900360d7444c801b003e0c2403e866a803f1294156837a80232ec4002c6210009002676c87e280033b64036848f1db201b43f180011c7a46bc278806b00da04641948cc90b96044c60480fb198d00061e98bad09e201b403580011db2185415d8d6500120f8400e83df04f6373403740098c2a143c18b8287007a011c66140018a1e002400882a301220fec5d684f100d600e400e8cd9000100460088e5509e201ac10280091d7a3b6400e806d09e210840358039175a00848b983e1078e070c20880668023002400e8011004e007c011402789e23de40d7401f89e201ac01c919300cd0046278806b001200e428782a301221444008919304f5004676c806d1d7a007400f4009803a00240088e81004700045d640119d7a3b6403684f100d600240088adb0a1e0074171801f800209a44aa40118576007416f82e51d4608745d8400980da2b6c76c82bb1d7a13c4035800902a60b7c5d68ea307be01141e58fbd016a2e3a004c06d15b63b6415d850f175a1b7c02283df1ada1a948c980090569000e00180111765000e00184bb175a013c6838034802f)) (q (ReplayFast.packedGroup 4 0x2e003800b17622ecc5a78035003200c46838bad001a00561e98ba6801b001c22581548017001c004861900310026003800b00022e9c5db800900062ec422481548017013c01a8bb31a0e2eb41e98007000a07bc0278bb30012012c5848bb5176e139c0018bb100162e9c22483891d861ccc5d785170d5636f45d440098fc60bcc5a78009000218840148ba705522f545d88b0902a20e2c2578aa7010633ca004c007113200343f14007802a001c0048617002e000c0058001174e2ec452a85c9013e2ebc129810b1751005600b8003009e2ed4004800104be2e9c5d88bb708920054114835700363da402a401b8f86130c3d94015991a16ac00b800b009e06543a48361045617dc7d381a105ca005200bc009182a14bc00b8617000e2bfc07c4017809e2ed40008ba709d2085c3f18029044a004a004c027042e2ecc5d8801707be2ed42708023061200245d485230f261e5c35586bb00362c24021843b18322ebc2938b4e8037088c5cb8ce1175e338c29382c08013008c1848bb3006a005c0198bad07be009c055822f003e0fcc71e8519026a006c16282ad07c2002444c4023815e005e5d98217174e005c5d483b109fa38d476882a8802f005c18480351766013c6838bad176a2e9c10b8023199a08bc00f813500363b4413783908047) (ReplayFast.packedGroup 3 0x400e804b161200140a04001800a085c00e800905e600c45da800b0002185c1128229174e2edc65a8b9716120d5c02080031762112477e8013056600945e7800503da0ddc28e8071000e008451a4003800a185c5db8001174e00740018b4f089e290a005c00500120bcc00e8071146a031402c895522761ca438b8005003a00c40388bb31a0e2eb406282f3042e0c245148015026e002c030802d01c5002e7f781931c6900265d18005003a1d1a003c4491f9e006c0088732800b001c004800b001e003402b805309de0014077400d8012002c00780070031002e005800700ae0024277805301de185c002c1590009))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25418 : (runProg 6 (evenMask 217) (s25418,get4 s25418 0) p25418).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h24 h26 h36 h76 h82 h88 h90 h96 h100 h102 h106 h110 h124
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6177 u18 18) u24 24) u82 82) u88 88)
  have u95 := (R (R (R (R Z6178 u18 18) u24 24) u82 82) u88 88)
  have u47 := (R (R (R (R Z6179 u18 18) u24 24) u82 82) u88 88)
  have u111 := (R (R (R (R Z6180 u18 18) u24 24) u82 82) u88 88)
  have good : Claims4 f s25418 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4038,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z949,Z5219,Z949,Z949⟩,⟨(R Z2028 u111 111),Z7332,(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R u127 Z3063 127)⟩,⟨⟨(R u1 Z211 1),(R (R Z4474 u36 36) u100 100),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R Z1128 u82 82) u88 88),(R (R Z5613 u36 36) u100 100),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R u124 Z2274 124),Z7852,(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩,⟨⟨(R Z404 u88 88),(R Z4777 u106 106),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u26 Z1405 26),Z6741,(R u26 Z1405 26),(R u26 Z1405 26)⟩,(R u49 Z2607 49),Z3525⟩,⟨⟨(R u79 Z660 79),(R (R Z5009 u76 76) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7123,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u127 Z2841 127),Z3761⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4126,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z991 u18 18) u24 24),Z5299,(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨(R u102 Z2072 102),(R (R Z7501 u24 24) u88 88),(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R u124 Z3117 124)⟩,⟨⟨Z275,(R Z4530 u96 96),Z275,Z275⟩,⟨(R u26 Z1236 26),(R (R Z5671 u36 36) u100 100),(R u26 Z1236 26),(R u26 Z1236 26)⟩,(R u110 (R u102 Z2383 102) 110),(R u127 Z3292 127)⟩,⟨⟨(R u26 Z471 26),(R (R Z4860 u36 36) u100 100),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1490,Z6842,Z1490,Z1490⟩,(R Z2670 u36 36),Z3595⟩,⟨⟨Z709,(R Z5051 u76 76),Z709,Z709⟩,⟨Z1810,(R (R (R (R Z7202 u18 18) u24 24) u82 82) u88 88),Z1810,Z1810⟩,Z2888,Z3817⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4210 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1048,(R (R Z5374 u36 36) u100 100),Z1048,Z1048⟩,⟨Z2140,(R (R Z7520 u24 24) u88 88),Z2140,Z2140⟩,(R u127 Z3154 127)⟩,⟨⟨(R u15 Z309 15),(R (R Z4586 u36 36) u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1298 26),(R Z5744 u96 96),(R u26 Z1298 26),(R u26 Z1298 26)⟩,(R u49 Z2515 49),Z3375⟩,⟨⟨(R u79 Z551 79),(R Z4916 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1508,(R (R Z6948 u24 24) u88 88),Z1508,Z1508⟩,(R u113 Z2733 113),Z3644⟩,⟨⟨(R u79 Z743 79),Z5126,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1923,(R (R Z7222 u18 18) u82 82),Z1923,Z1923⟩,(R u49 Z2930 49),Z3874⟩⟩,⟨⟨⟨Z152,Z4294,Z152,Z152⟩,⟨Z1084,(R Z5459 u96 96),Z1084,Z1084⟩,⟨Z2217,Z7567,Z2217,Z2217⟩,(R u110 Z3211 110)⟩,⟨⟨(R Z374 u24 24),Z4706,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1375,(R (R Z5779 u36 36) u100 100),Z1375,Z1375⟩,(R u49 Z2542 49),Z3456⟩,⟨⟨Z591,(R Z4958 u76 76),Z591,Z591⟩,⟨Z1546,(R (R Z7083 u24 24) u88 88),Z1546,Z1546⟩,(R u102 Z2791 102),Z3703⟩,⟨⟨(R u15 Z768 15),(R (R Z5152 u36 36) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u110 (R u102 Z1968 102) 110),(R (R Z7256 u18 18) u82 82),(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,(R Z2986 u60 60),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4054 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z960,(R (R Z5269 u36 36) u100 100),Z960,Z960⟩,⟨Z2039,Z7380,Z2039,Z2039⟩,(R u124 Z3105 124)⟩,⟨⟨(R u65 Z237 65),Z4490,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1153 u24 24) u31 31),(R Z5635 u106 106),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,(R (R Z2319 u46 46) u47 47),(R u127 Z3253 127)⟩,⟨⟨(R u65 Z434 65),(R Z4802 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u124 Z1429 124),(R (R (R (R Z6750 u18 18) u24 24) u82 82) u88 88),(R u124 Z1429 124),(R u124 Z1429 124)⟩,(R u113 Z2621 113),Z3538⟩,⟨⟨Z688,(R (R (R Z5015 u36 36) u76 76) u100 100),Z688,Z688⟩,⟨(R (R Z1733 u36 36) u38 38),Z7136,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R u127 Z2850 127),Z3765⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4150 u36 36) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1016,(R (R Z5342 u36 36) u100 100),Z1016,Z1016⟩,⟨Z2084,(R (R Z7505 u24 24) u88 88),Z2084,Z2084⟩,(R u124 Z3121 124)⟩,⟨⟨Z284,(R Z4550 u96 96),Z284,Z284⟩,⟨Z1277,(R (R (R Z5711 u36 36) u96 96) u100 100),Z1277,Z1277⟩,(R u110 Z2390 110),Z3317⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4865 u36 36) u100 100),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1495 u95 95),Z6873,(R Z1495 u95 95),(R Z1495 u95 95)⟩,(R u124 Z2678 124),Z3616⟩,⟨⟨(R u110 Z715 110),(R Z5077 u96 96),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R Z1815 u100 100),(R (R (R (R Z7206 u18 18) u24 24) u82 82) u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2906,Z3829⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4234,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1057,(R (R Z5379 u36 36) u100 100),Z1057,Z1057⟩,⟨Z2150,(R (R Z7526 u24 24) u88 88),Z2150,Z2150⟩,(R u127 Z3165 127)⟩,⟨⟨(R u79 Z334 79),Z4626,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 (R Z1314 u18 18) 26),(R (R Z5763 u36 36) u100 100),(R u26 (R Z1314 u18 18) 26),(R u26 (R Z1314 u18 18) 26)⟩,(R u113 Z2526 113),Z3394⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4927 u36 36) u76 76) u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u26 Z1512 26),(R (R Z6952 u24 24) u88 88),(R u26 Z1512 26),(R u26 Z1512 26)⟩,(R u113 Z2744 113),Z3661⟩,⟨⟨(R u79 Z751 79),Z5134,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1956 102),(R (R Z7233 u18 18) u82 82),(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u113 Z2946 113),Z3880⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4332 u36 36) u100 100),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1097 u18 18) u24 24),(R (R Z5469 u36 36) u100 100),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨Z2229,Z7668,Z2229,Z2229⟩,(R u110 Z3217 110)⟩,⟨⟨(R Z379 u24 24),(R Z4736 u76 76),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R Z1388 u95 95),(R (R Z5785 u36 36) u100 100),(R Z1388 u95 95),(R Z1388 u95 95)⟩,(R u49 Z2547 49),Z3463⟩,⟨⟨(R u15 Z622 15),(R (R Z4984 u76 76) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1550 u96 96),(R (R Z7087 u24 24) u88 88),(R Z1550 u96 96),(R Z1550 u96 96)⟩,(R u102 Z2795 102),Z3716⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z5165 u106 106),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1977,(R (R Z7277 u18 18) u82 82),Z1977,Z1977⟩,Z3018,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4078 u76 76) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z966,(R (R Z5273 u36 36) u100 100),Z966,Z966⟩,⟨(R u102 Z2058 102),(R (R Z7406 u24 24) u88 88),(R u102 Z2058 102),(R u102 Z2058 102)⟩,(R u124 Z3109 124)⟩,⟨⟨Z249,Z4510,Z249,Z249⟩,⟨Z1171,(R (R Z5656 u96 96) u106 106),Z1171,Z1171⟩,(R u110 Z2329 110),Z3264⟩,⟨⟨(R u65 Z446 65),(R Z4838 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1465,(R (R Z6757 u18 18) u82 82),Z1465,Z1465⟩,(R u113 Z2632 113),Z3543⟩,⟨⟨(R Z695 u46 46),(R (R (R Z5020 u36 36) u76 76) u100 100),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R Z1737 u38 38),Z7162,(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2871,Z3774⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4163 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1021 u88 88),(R Z5356 u106 106),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2125,(R (R Z7511 u24 24) u88 88),Z2125,Z2125⟩,(R u63 Z3126 63)⟩,⟨⟨(R u102 Z288 102),(R (R (R Z4564 u36 36) u100 100) u106 106),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1285 u90 90),(R (R (R Z5716 u36 36) u96 96) u100 100),(R Z1285 u90 90),(R Z1285 u90 90)⟩,(R (R Z2475 u46 46) u47 47),Z3324⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4906 u76 76),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1500,(R (R Z6887 u24 24) u88 88),Z1500,Z1500⟩,(R u124 Z2691 124),Z3620⟩,⟨⟨(R u15 Z726 15),(R Z5091 u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1886,(R (R (R (R Z7210 u18 18) u24 24) u82 82) u88 88),Z1886,Z1886⟩,(R Z2910 u88 88),Z3847⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4250,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1064,(R Z5399 u106 106),Z1064,Z1064⟩,⟨(R Z2158 u46 46),(R (R Z7539 u24 24) u88 88),(R Z2158 u46 46),(R Z2158 u46 46)⟩,Z3195⟩,⟨⟨(R u79 Z343 79),(R Z4650 u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1357,(R (R (R Z5768 u36 36) u100 100) u106 106),Z1357,Z1357⟩,(R u113 Z2531 113),Z3432⟩,⟨⟨Z580,(R Z4939 u76 76),Z580,Z580⟩,⟨Z1516,(R (R Z7040 u18 18) u82 82),Z1516,Z1516⟩,Z2755,Z3680⟩,⟨⟨(R u15 Z760 15),(R (R Z5141 u96 96) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1960 102),(R (R Z7241 u18 18) u82 82),(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R u113 Z2955 113),Z3885⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4438,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1111,Z5505,Z1111,Z1111⟩,⟨(R Z2240 u111 111),Z7726,(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R u110 Z3222 110)⟩,⟨⟨Z390,(R (R Z4744 u76 76) u106 106),Z390,Z390⟩,⟨(R Z1393 u95 95),(R Z5843 u106 106),(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R u113 Z2570 113),Z3498⟩,⟨⟨(R u15 Z634 15),(R Z4994 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1629 u31 31),(R (R Z7093 u24 24) u88 88),(R Z1629 u31 31),(R Z1629 u31 31)⟩,Z2801,Z3733⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5175 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2004,(R (R Z7291 u18 18) u82 82),Z2004,Z2004⟩,(R u127 (R u124 Z3045 124) 127),(R Z4006 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4106 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z978,(R Z5292 u106 106),Z978,Z978⟩,⟨Z2065,(R (R Z7490 u24 24) u88 88),Z2065,Z2065⟩,(R u124 Z3113 124)⟩,⟨⟨(R Z270 u38 38),(R (R (R Z4516 u36 36) u96 96) u100 100),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z5662 u96 96),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,(R u110 (R u102 Z2376 102) 110),(R u63 Z3272 63)⟩,⟨⟨(R u65 Z452 65),(R Z4853 u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1479,(R (R Z6801 u24 24) u88 88),Z1479,Z1479⟩,(R u113 Z2636 113),Z3578⟩,⟨⟨Z703,(R (R Z5038 u76 76) u106 106),Z703,Z703⟩,⟨(R Z1788 u36 36),(R (R Z7177 u18 18) u82 82),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R Z2883 u24 24),Z3810⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4186,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1026,(R Z5367 u96 96),Z1026,Z1026⟩,⟨(R Z2134 u106 106),(R (R Z7515 u24 24) u88 88),(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u63 Z3140 63)⟩,⟨⟨Z294,(R (R Z4576 u36 36) u100 100),Z294,Z294⟩,⟨(R u26 Z1291 26),(R (R Z5737 u96 96) u106 106),(R u26 Z1291 26),(R u26 Z1291 26)⟩,(R Z2479 u47 47),Z3352⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4911 u36 36) u76 76) u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1504,(R (R Z6907 u18 18) u82 82),Z1504,Z1504⟩,(R u49 Z2719 49),Z3637⟩,⟨⟨(R u15 Z732 15),Z5115,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z1900 102),(R (R Z7215 u18 18) u82 82),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u49 Z2920 49),Z3861⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4274 u36 36) u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1072,(R Z5443 u96 96),Z1072,Z1072⟩,⟨Z2191,(R (R Z7556 u24 24) u88 88),Z2191,Z2191⟩,(R Z3203 u46 46)⟩,⟨⟨Z353,Z4674,Z353,Z353⟩,⟨(R Z1366 u31 31),(R (R (R Z5773 u36 36) u100 100) u106 106),(R Z1366 u31 31),(R Z1366 u31 31)⟩,(R u113 Z2536 113),Z3439⟩,⟨⟨Z587,(R Z4946 u76 76),Z587,Z587⟩,⟨Z1520,(R (R Z7048 u18 18) u82 82),Z1520,Z1520⟩,(R Z2778 u38 38),Z3688⟩,⟨⟨(R u15 Z764 15),(R Z5147 u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u110 (R u102 Z1964 102) 110),(R (R Z7251 u18 18) u82 82),(R u110 (R u102 Z1964 102) 110),(R u110 (R u102 Z1964 102) 110)⟩,Z2965,(R Z3931 u96 96)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4454,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z5604 u96 96),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2246,Z7766,Z2246,Z2246⟩,(R u63 Z3233 63)⟩,⟨⟨(R Z400 u88 88),(R (R Z4758 u36 36) u100 100),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u26 Z1397 26),Z6719,(R u26 Z1397 26),(R u26 Z1397 26)⟩,(R Z2593 u82 82),Z3510⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5005 u76 76) u96 96) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7107,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u63 Z2826 63),Z3756⟩,⟨⟨Z922,(R Z5197 u96 96),Z922,Z922⟩,⟨Z2022,(R (R Z7309 u24 24) u88 88),Z2022,Z2022⟩,(R u127 Z3056 127),(R Z4022 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4046,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z950,(R (R Z5237 u36 36) u100 100),Z950,Z950⟩,⟨(R Z2029 u111 111),Z7354,(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u124 Z3099 124)⟩,⟨⟨(R u1 Z213 1),(R (R Z4476 u36 36) u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1129,(R (R Z5614 u36 36) u100 100),Z1129,Z1129⟩,(R (R (R Z2290 u76 76) u100 100) u106 106),(R u127 Z3248 127)⟩,⟨⟨(R Z405 u88 88),Z4780,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u26 Z1406 26),Z6742,(R u26 Z1406 26),(R u26 Z1406 26)⟩,(R u49 Z2608 49),Z3527⟩,⟨⟨Z671,(R (R Z5011 u76 76) u96 96),Z671,Z671⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7127,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u127 Z2846 127),Z3762⟩⟩,⟨⟨⟨Z35,Z4138,Z35,Z35⟩,⟨Z1004,(R Z5316 u96 96),Z1004,Z1004⟩,⟨Z2076,(R (R Z7502 u24 24) u88 88),Z2076,Z2076⟩,(R u124 Z3118 124)⟩,⟨⟨Z276,(R Z4534 u96 96),Z276,Z276⟩,⟨(R u26 Z1242 26),(R Z5689 u106 106),(R u26 Z1242 26),(R u26 Z1242 26)⟩,(R u110 Z2384 110),(R u127 (R u124 Z3295 124) 127)⟩,⟨⟨Z472,(R (R (R Z4861 u36 36) u100 100) u106 106),Z472,Z472⟩,⟨Z1491,Z6847,Z1491,Z1491⟩,(R (R Z2671 u36 36) u60 60),Z3613⟩,⟨⟨(R u110 Z710 110),(R Z5053 u76 76),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R Z1812 u100 100),(R (R (R (R Z7203 u18 18) u24 24) u82 82) u88 88),(R Z1812 u100 100),(R Z1812 u100 100)⟩,Z2891,Z3823⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4214 u36 36) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1051,(R (R (R Z5375 u36 36) u100 100) u106 106),Z1051,Z1051⟩,⟨Z2144,(R (R Z7521 u24 24) u88 88),Z2144,Z2144⟩,(R u127 Z3162 127)⟩,⟨⟨(R u15 Z320 15),(R (R Z4587 u36 36) u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1301 26),(R Z5751 u96 96),(R u26 Z1301 26),(R u26 Z1301 26)⟩,(R u49 Z2518 49),Z3378⟩,⟨⟨(R u79 Z555 79),(R Z4917 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1509,(R (R Z6949 u24 24) u88 88),Z1509,Z1509⟩,(R u113 Z2738 113),Z3645⟩,⟨⟨(R u79 Z744 79),(R (R Z5128 u36 36) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u110 (R u102 Z1952 102) 110),(R (R Z7226 u18 18) u82 82),(R u110 (R u102 Z1952 102) 110),(R u110 (R u102 Z1952 102) 110)⟩,(R u49 Z2932 49),Z3875⟩⟩,⟨⟨⟨Z153,Z4302,Z153,Z153⟩,⟨Z1085,(R Z5461 u96 96),Z1085,Z1085⟩,⟨Z2219,Z7587,Z2219,Z2219⟩,(R u110 Z3213 110)⟩,⟨⟨(R Z376 u24 24),Z4710,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1376,(R (R Z5780 u36 36) u100 100),Z1376,Z1376⟩,(R u49 Z2543 49),Z3458⟩,⟨⟨Z618,(R Z4962 u76 76),Z618,Z618⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z7084 u24 24) u88 88),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,Z2792,Z3708⟩,⟨⟨(R u79 Z786 79),(R (R Z5153 u36 36) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1969 102),(R (R Z7263 u18 18) u82 82),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u124 Z2992 124),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4058 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z961,(R (R (R Z5270 u36 36) u100 100) u106 106),Z961,Z961⟩,⟨Z2040,(R (R Z7399 u24 24) u88 88),Z2040,Z2040⟩,(R u124 Z3106 124)⟩,⟨⟨(R u65 Z239 65),Z4494,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1154 u24 24) u31 31),Z5642,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,(R u110 Z2326 110),(R u127 Z3254 127)⟩,⟨⟨(R u65 Z437 65),(R (R Z4803 u36 36) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R Z6751 u18 18) u82 82),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,(R u113 Z2622 113),Z3539⟩,⟨⟨Z692,(R (R (R Z5016 u36 36) u76 76) u100 100),Z692,Z692⟩,⟨(R (R Z1734 u36 36) u38 38),Z7147,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u127 Z2852 127),Z3767⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4152 u36 36) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1017 u82 82) u88 88),Z5348,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2099,(R (R Z7507 u24 24) u88 88),Z2099,Z2099⟩,(R u124 Z3122 124)⟩,⟨⟨Z285,(R (R Z4558 u36 36) u100 100),Z285,Z285⟩,⟨Z1280,(R (R (R Z5712 u36 36) u96 96) u100 100),Z1280,Z1280⟩,(R u110 (R u102 Z2394 102) 110),Z3318⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4867 u36 36) u100 100),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R Z1496 u95 95),Z6876,(R Z1496 u95 95),(R Z1496 u95 95)⟩,(R u124 Z2682 124),Z3617⟩,⟨⟨(R u110 Z716 110),(R (R Z5078 u36 36) u100 100),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1817,(R (R (R (R Z7207 u18 18) u24 24) u82 82) u88 88),Z1817,Z1817⟩,(R Z2907 u88 88),Z3830⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4238,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1058,(R (R Z5381 u36 36) u100 100),Z1058,Z1058⟩,⟨Z2151,(R (R Z7530 u24 24) u88 88),Z2151,Z2151⟩,(R u127 Z3166 127)⟩,⟨⟨(R u79 Z335 79),Z4630,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1343,(R (R Z5764 u36 36) u100 100),Z1343,Z1343⟩,(R u113 Z2527 113),Z3395⟩,⟨⟨Z573,(R (R Z4930 u76 76) u106 106),Z573,Z573⟩,⟨(R u26 Z1513 26),(R (R Z6954 u24 24) u88 88),(R u26 Z1513 26),(R u26 Z1513 26)⟩,(R u113 Z2745 113),Z3663⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z5137,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R u102 Z1957 102),(R (R Z7236 u18 18) u82 82),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u113 Z2947 113),Z3881⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4422,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1100 u24 24),(R (R Z5470 u36 36) u100 100),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R Z2236 u111 111),Z7692,(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u110 Z3219 110)⟩,⟨⟨Z380,(R (R Z4740 u76 76) u96 96),Z380,Z380⟩,⟨(R Z1389 u95 95),(R (R Z5787 u36 36) u100 100),(R Z1389 u95 95),(R Z1389 u95 95)⟩,(R u49 Z2549 49),Z3464⟩,⟨⟨(R u15 Z630 15),(R Z4987 u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1551 u90 90),(R (R Z7088 u24 24) u88 88),(R Z1551 u90 90),(R Z1551 u90 90)⟩,(R u102 Z2796 102),Z3718⟩,⟨⟨Z811,(R Z5172 u106 106),Z811,Z811⟩,⟨Z1978,(R (R Z7278 u18 18) u82 82),Z1978,Z1978⟩,(R u63 Z3031 63),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4079 u76 76) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z967,(R (R Z5274 u36 36) u100 100),Z967,Z967⟩,⟨(R u102 Z2059 102),Z7412,(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R u124 Z3110 124)⟩,⟨⟨Z258,(R (R (R Z4513 u36 36) u96 96) u100 100),Z258,Z258⟩,⟨Z1174,(R Z5657 u96 96),Z1174,Z1174⟩,Z2338,(R u63 Z3266 63)⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4849 u36 36) u96 96) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1470 u31 31),(R (R Z6763 u18 18) u82 82),(R Z1470 u31 31),(R Z1470 u31 31)⟩,(R u113 Z2633 113),Z3566⟩,⟨⟨(R Z696 u46 46),(R (R Z5029 u76 76) u106 106),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R (R Z1762 u100 100) u106 106),Z7165,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,Z2880,Z3793⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4166,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1022 u82 82) u88 88),Z5362,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R Z2130 u106 106),(R (R Z7512 u24 24) u88 88),(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u63 Z3127 63)⟩,⟨⟨(R u102 Z289 102),(R (R Z4568 u36 36) u100 100),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1286 u90 90),(R (R Z5725 u96 96) u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,(R (R Z2476 u46 46) u47 47),Z3325⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R Z4908 u76 76),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨(R u26 Z1501 26),(R (R (R (R Z6903 u18 18) u24 24) u82 82) u88 88),(R u26 Z1501 26),(R u26 Z1501 26)⟩,(R Z2696 u100 100),Z3632⟩,⟨⟨(R u15 Z727 15),(R (R Z5092 u36 36) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1894 u38 38),(R (R (R (R Z7212 u18 18) u24 24) u82 82) u88 88),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R Z2911 u88 88),Z3848⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4262,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1069,(R Z5402 u106 106),Z1069,Z1069⟩,⟨(R Z2159 u46 46),(R (R Z7541 u24 24) u88 88),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3199⟩,⟨⟨(R u79 Z344 79),(R Z4654 u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1361,(R (R (R Z5769 u36 36) u100 100) u106 106),Z1361,Z1361⟩,(R u113 Z2532 113),Z3433⟩,⟨⟨Z581,(R (R Z4941 u76 76) u96 96),Z581,Z581⟩,⟨(R u26 Z1517 26),(R (R Z7042 u18 18) u82 82),(R u26 Z1517 26),(R u26 Z1517 26)⟩,Z2764,Z3682⟩,⟨⟨(R u15 Z761 15),(R Z5142 u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u110 (R u102 Z1961 102) 110),(R (R Z7243 u18 18) u82 82),(R u110 (R u102 Z1961 102) 110),(R u110 (R u102 Z1961 102) 110)⟩,(R u113 Z2956 113),Z3895⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4442 u106 106),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1112,Z5592,Z1112,Z1112⟩,⟨(R Z2241 u111 111),Z7754,(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u110 Z3223 110)⟩,⟨⟨Z392,(R Z4747 u76 76),Z392,Z392⟩,⟨Z1394,(R Z5847 u106 106),Z1394,Z1394⟩,(R u113 Z2572 113),Z3501⟩,⟨⟨(R u79 Z645 79),(R (R Z4995 u76 76) u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1630 u24 24) u31 31),(R (R Z7094 u24 24) u88 88),(R (R Z1630 u24 24) u31 31),(R (R Z1630 u24 24) u31 31)⟩,Z2806,Z3735⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5177 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2009,(R (R Z7292 u18 18) u82 82),Z2009,Z2009⟩,(R u127 (R u124 Z3049 124) 127),(R (R Z4010 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4110 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z979,(R Z5294 u106 106),Z979,Z979⟩,⟨Z2066,(R (R Z7494 u24 24) u88 88),Z2066,Z2066⟩,(R u124 Z3114 124)⟩,⟨⟨(R Z271 u38 38),(R Z4522 u96 96),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R (R Z1180 u88 88) u95 95),(R (R (R Z5665 u36 36) u100 100) u106 106),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,(R u110 Z2377 110),(R u63 Z3273 63)⟩,⟨⟨Z455,(R Z4854 u96 96),Z455,Z455⟩,⟨Z1480,(R (R Z6804 u24 24) u88 88),Z1480,Z1480⟩,Z2645,Z3589⟩,⟨⟨(R u110 Z704 110),(R (R Z5039 u76 76) u106 106),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R Z1789 u36 36),(R (R Z7181 u18 18) u82 82),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R Z2884 u24 24),Z3811⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4190,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1037,(R Z5368 u96 96),Z1037,Z1037⟩,⟨Z2135,(R (R Z7516 u24 24) u88 88),Z2135,Z2135⟩,(R u127 Z3151 127)⟩,⟨⟨Z300,(R (R Z4578 u36 36) u100 100),Z300,Z300⟩,⟨(R u26 Z1292 26),(R Z5739 u96 96),(R u26 Z1292 26),(R u26 Z1292 26)⟩,(R u110 Z2491 110),Z3357⟩,⟨⟨(R u15 Z524 15),(R Z4913 u76 76),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u26 Z1505 26),(R (R Z6908 u18 18) u82 82),(R u26 Z1505 26),(R u26 Z1505 26)⟩,(R u113 Z2727 113),Z3639⟩,⟨⟨(R u15 Z735 15),(R Z5116 u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1901 102),(R (R Z7216 u18 18) u82 82),(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R u49 Z2921 49),Z3866⟩⟩,⟨⟨⟨Z141,(R (R Z4276 u36 36) u100 100),Z141,Z141⟩,⟨Z1074,(R (R (R Z5454 u36 36) u96 96) u100 100),Z1074,Z1074⟩,⟨Z2205,(R (R Z7558 u24 24) u88 88),Z2205,Z2205⟩,Z3208⟩,⟨⟨Z354,Z4682,Z354,Z354⟩,⟨Z1369,(R (R Z5775 u36 36) u100 100),Z1369,Z1369⟩,(R u113 Z2537 113),Z3451⟩,⟨⟨Z588,(R Z4948 u76 76),Z588,Z588⟩,⟨Z1534,(R (R Z7052 u18 18) u82 82),Z1534,Z1534⟩,(R u102 Z2782 102),Z3690⟩,⟨⟨(R u15 Z765 15),(R (R Z5149 u36 36) u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u110 (R u102 Z1965 102) 110),(R (R Z7252 u18 18) u82 82),(R u110 (R u102 Z1965 102) 110),(R u110 (R u102 Z1965 102) 110)⟩,Z2971,(R (R Z3935 u36 36) u100 100)⟩⟩,⟨⟨⟨Z194,Z4458,Z194,Z194⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z5605 u96 96),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2249,Z7767,Z2249,Z2249⟩,(R u63 Z3234 63)⟩,⟨⟨Z401,(R Z4761 u106 106),Z401,Z401⟩,⟨Z1399,(R (R Z6731 u18 18) u82 82),Z1399,Z1399⟩,(R u49 Z2596 49),Z3517⟩,⟨⟨(R u79 Z657 79),(R (R Z5006 u76 76) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7111,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u127 Z2834 127),Z3758⟩,⟨⟨Z940,(R (R Z5198 u36 36) u100 100),Z940,Z940⟩,⟨(R Z2024 u111 111),(R (R Z7311 u24 24) u88 88),(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u127 Z3057 127),Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4049 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z951,(R (R (R Z5258 u36 36) u96 96) u100 100),Z951,Z951⟩,⟨Z2030,Z7355,Z2030,Z2030⟩,(R u124 Z3100 124)⟩,⟨⟨(R u65 Z226 65),Z4482,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1141,(R (R Z5616 u36 36) u100 100),Z1141,Z1141⟩,Z2295,(R u127 Z3249 127)⟩,⟨⟨Z406,(R Z4788 u96 96),Z406,Z406⟩,⟨(R u26 Z1408 26),Z6743,(R u26 Z1408 26),(R u26 Z1408 26)⟩,(R u49 Z2609 49),Z3528⟩,⟨⟨Z676,(R (R (R Z5013 u36 36) u76 76) u100 100),Z676,Z676⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7131,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u127 Z2847 127),Z3763⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4142,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1005,(R (R Z5317 u36 36) u100 100),Z1005,Z1005⟩,⟨(R Z2081 u100 100),(R (R Z7503 u24 24) u88 88),(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u124 Z3119 124)⟩,⟨⟨(R u102 Z277 102),(R Z4538 u96 96),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1273,(R (R (R Z5709 u36 36) u96 96) u100 100),Z1273,Z1273⟩,(R u110 (R u102 Z2388 102) 110),(R u127 (R u124 Z3296 124) 127)⟩,⟨⟨(R u26 Z475 26),(R (R Z4863 u36 36) u100 100),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1492,Z6851,Z1492,Z1492⟩,(R (R Z2672 u36 36) u60 60),Z3614⟩,⟨⟨(R u110 Z713 110),(R (R Z5063 u36 36) u100 100),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R Z1813 u100 100),(R (R (R (R Z7204 u18 18) u24 24) u82 82) u88 88),(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2896,Z3826⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4216 u36 36) u100 100),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1052,(R (R Z5377 u36 36) u100 100),Z1052,Z1052⟩,⟨Z2145,(R (R Z7524 u24 24) u88 88),Z2145,Z2145⟩,(R u127 Z3163 127)⟩,⟨⟨(R u79 Z328 79),(R (R Z4588 u36 36) u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1304 26),(R (R (R Z5761 u36 36) u100 100) u106 106),(R u26 Z1304 26),(R u26 Z1304 26)⟩,(R u49 Z2524 49),Z3380⟩,⟨⟨(R u79 Z556 79),(R Z4918 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1510,(R (R Z6950 u24 24) u88 88),Z1510,Z1510⟩,(R u113 Z2739 113),Z3647⟩,⟨⟨(R u79 Z747 79),(R Z5131 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1953 102),(R (R Z7227 u18 18) u82 82),(R u102 Z1953 102),(R u102 Z1953 102)⟩,(R u113 Z2940 113),Z3878⟩⟩,⟨⟨⟨Z158,Z4310,Z158,Z158⟩,⟨Z1086,(R (R (R Z5466 u36 36) u100 100) u106 106),Z1086,Z1086⟩,⟨Z2223,Z7636,Z2223,Z2223⟩,(R u110 Z3215 110)⟩,⟨⟨(R Z377 u24 24),Z4726,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1381,(R (R Z5782 u36 36) u100 100),Z1381,Z1381⟩,(R u49 Z2544 49),Z3460⟩,⟨⟨(R u15 Z619 15),(R (R Z4980 u76 76) u96 96),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z7085 u24 24) u88 88),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,(R u102 Z2793 102),Z3710⟩,⟨⟨(R u79 Z788 79),(R (R Z5154 u36 36) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u110 (R u102 Z1970 102) 110),(R (R Z7273 u18 18) u82 82),(R u110 (R u102 Z1970 102) 110),(R u110 (R u102 Z1970 102) 110)⟩,(R u124 Z3002 124),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4070 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z964,(R (R Z5271 u36 36) u100 100),Z964,Z964⟩,⟨Z2050,(R (R Z7400 u24 24) u88 88),Z2050,Z2050⟩,(R u124 Z3107 124)⟩,⟨⟨Z244,Z4498,Z244,Z244⟩,⟨Z1167,Z5651,Z1167,Z1167⟩,(R u110 Z2327 110),(R u127 Z3257 127)⟩,⟨⟨(R u65 Z440 65),(R Z4827 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1447,(R (R Z6753 u18 18) u82 82),Z1447,Z1447⟩,(R u113 Z2623 113),Z3540⟩,⟨⟨(R Z693 u46 46),(R (R (R Z5017 u36 36) u76 76) u100 100),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R (R Z1735 u36 36) u38 38),Z7153,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,Z2855,Z3769⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4161 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z5352 u96 96),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2107,(R (R Z7509 u24 24) u88 88),Z2107,Z2107⟩,(R u124 Z3123 124)⟩,⟨⟨(R u102 Z286 102),(R (R Z4560 u36 36) u100 100),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1282 u90 90),(R (R (R Z5713 u36 36) u96 96) u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u110 (R Z2397 u106 106) 110),Z3320⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R Z4885 u106 106),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R Z1497 u95 95),Z6877,(R Z1497 u95 95),(R Z1497 u95 95)⟩,(R u124 Z2684 124),Z3618⟩,⟨⟨(R u110 Z717 110),(R Z5081 u106 106),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1871,(R (R (R (R Z7208 u18 18) u24 24) u82 82) u88 88),Z1871,Z1871⟩,(R Z2908 u88 88),Z3831⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4242,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1059,(R Z5397 u106 106),Z1059,Z1059⟩,⟨Z2152,(R (R Z7534 u24 24) u88 88),Z2152,Z2152⟩,Z3175⟩,⟨⟨(R u79 Z340 79),Z4634,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1355,(R (R Z5765 u36 36) u100 100),Z1355,Z1355⟩,(R u113 Z2529 113),Z3397⟩,⟨⟨Z574,(R Z4931 u76 76),Z574,Z574⟩,⟨Z1514,(R (R Z6956 u24 24) u88 88),Z1514,Z1514⟩,Z2750,Z3665⟩,⟨⟨Z758,(R (R (R Z5138 u36 36) u96 96) u100 100),Z758,Z758⟩,⟨(R u110 (R u102 Z1958 102) 110),(R (R Z7237 u18 18) u82 82),(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,(R u113 Z2952 113),Z3882⟩⟩,⟨⟨⟨Z173,(R Z4426 u96 96),Z173,Z173⟩,⟨(R (R Z1102 u18 18) u24 24),(R (R Z5472 u36 36) u100 100),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R Z2237 u111 111),Z7696,(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u110 Z3220 110)⟩,⟨⟨Z383,(R (R (R Z4741 u36 36) u76 76) u100 100),Z383,Z383⟩,⟨(R Z1390 u95 95),Z5834,(R Z1390 u95 95),(R Z1390 u95 95)⟩,(R u113 Z2568 113),Z3465⟩,⟨⟨(R u15 Z631 15),(R Z4988 u76 76),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R Z7089 u24 24) u88 88),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,(R u102 Z2798 102),Z3719⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5173 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2001 u47 47),(R (R Z7282 u18 18) u82 82),(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u63 Z3037 63),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4082 u36 36) u76 76) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z969,(R (R Z5276 u36 36) u100 100),Z969,Z969⟩,⟨(R u102 Z2060 102),Z7423,(R u102 Z2060 102),(R u102 Z2060 102)⟩,(R u124 Z3111 124)⟩,⟨⟨Z261,(R (R (R Z4514 u36 36) u96 96) u100 100),Z261,Z261⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z5659 u96 96),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,Z2340,(R u63 Z3267 63)⟩,⟨⟨(R u65 Z449 65),(R Z4851 u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1471 u31 31),(R (R Z6794 u24 24) u88 88),(R Z1471 u31 31),(R Z1471 u31 31)⟩,(R u113 Z2634 113),Z3572⟩,⟨⟨(R Z697 u46 46),(R Z5030 u76 76),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1765,Z7166,Z1765,Z1765⟩,(R Z2881 u24 24),Z3794⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4170,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,(R (R (R Z5363 u36 36) u96 96) u100 100),Z1023,Z1023⟩,⟨(R Z2131 u106 106),(R (R Z7513 u24 24) u88 88),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u63 Z3128 63)⟩,⟨⟨(R u102 Z292 102),(R (R Z4572 u36 36) u100 100),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1287,(R (R Z5734 u96 96) u106 106),Z1287,Z1287⟩,(R (R Z2477 u46 46) u47 47),Z3326⟩,⟨⟨Z512,(R Z4909 u76 76),Z512,Z512⟩,⟨Z1502,(R (R Z6905 u18 18) u82 82),Z1502,Z1502⟩,(R u49 Z2706 49),Z3633⟩,⟨⟨(R u15 Z728 15),(R Z5095 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1896 u38 38),(R (R (R (R Z7213 u18 18) u24 24) u82 82) u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,Z2912,Z3854⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4266,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1070,Z5404,Z1070,Z1070⟩,⟨(R Z2162 u46 46),(R (R Z7547 u24 24) u88 88),(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R Z3200 u46 46)⟩,⟨⟨(R u79 Z346 79),(R Z4662 u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1362 u31 31),(R (R (R Z5770 u36 36) u100 100) u106 106),(R Z1362 u31 31),(R Z1362 u31 31)⟩,(R u113 Z2533 113),Z3434⟩,⟨⟨Z585,(R (R (R Z4942 u36 36) u76 76) u100 100),Z585,Z585⟩,⟨(R u26 Z1518 26),(R (R Z7043 u18 18) u82 82),(R u26 Z1518 26),(R u26 Z1518 26)⟩,Z2768,Z3684⟩,⟨⟨(R u15 Z762 15),(R Z5144 u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1962 102),(R (R Z7245 u18 18) u82 82),(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u113 Z2958 113),Z3907⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4446,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1122,Z5593,Z1122,Z1122⟩,⟨Z2242,Z7758,Z2242,Z2242⟩,Z3225⟩,⟨⟨Z394,(R Z4748 u76 76),Z394,Z394⟩,⟨(R u26 Z1395 26),(R Z5849 u106 106),(R u26 Z1395 26),(R u26 Z1395 26)⟩,(R u113 Z2573 113),Z3505⟩,⟨⟨(R u79 Z646 79),(R Z4999 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1631 u24 24) u31 31),Z7096,(R (R Z1631 u24 24) u31 31),(R (R Z1631 u24 24) u31 31)⟩,(R u63 Z2814 63),Z3739⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5187,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2010,Z7296,Z2010,Z2010⟩,(R u127 (R u124 Z3050 124) 127),(R (R Z4012 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4118 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z980,(R Z5295 u106 106),Z980,Z980⟩,⟨(R u102 Z2070 102),(R (R Z7495 u24 24) u88 88),(R u102 Z2070 102),(R u102 Z2070 102)⟩,(R u124 Z3115 124)⟩,⟨⟨(R Z272 u38 38),(R (R Z4525 u96 96) u106 106),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1181 u95 95),(R (R Z5668 u36 36) u100 100),(R Z1181 u95 95),(R Z1181 u95 95)⟩,(R u110 Z2378 110),(R u63 Z3274 63)⟩,⟨⟨Z459,(R Z4855 u96 96),Z459,Z459⟩,⟨Z1481,(R (R Z6805 u24 24) u88 88),Z1481,Z1481⟩,Z2647,Z3591⟩,⟨⟨(R u110 Z706 110),(R Z5044 u76 76),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1808,(R (R (R (R Z7188 u18 18) u24 24) u82 82) u88 88),Z1808,Z1808⟩,(R Z2885 u24 24),Z3813⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4202,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1038,(R Z5369 u96 96),Z1038,Z1038⟩,⟨Z2138,(R (R Z7517 u24 24) u88 88),Z2138,Z2138⟩,(R u127 Z3152 127)⟩,⟨⟨(R u15 Z305 15),(R (R Z4580 u36 36) u100 100),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u26 Z1294 26),(R Z5740 u96 96),(R u26 Z1294 26),(R u26 Z1294 26)⟩,(R Z2505 u111 111),Z3359⟩,⟨⟨(R u15 Z531 15),(R (R Z4914 u76 76) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u26 Z1506 26),(R (R Z6918 u24 24) u88 88),(R u26 Z1506 26),(R u26 Z1506 26)⟩,(R u113 Z2731 113),Z3641⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),(R Z5120 u106 106),(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨(R u102 Z1906 102),(R (R Z7217 u18 18) u82 82),(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R u49 Z2926 49),Z3868⟩⟩,⟨⟨⟨Z147,Z4282,Z147,Z147⟩,⟨Z1075,(R Z5456 u96 96),Z1075,Z1075⟩,⟨Z2209,(R (R Z7560 u24 24) u88 88),Z2209,Z2209⟩,(R u110 Z3209 110)⟩,⟨⟨Z366,Z4690,Z366,Z366⟩,⟨Z1370,(R (R Z5776 u36 36) u100 100),Z1370,Z1370⟩,(R u113 Z2538 113),Z3452⟩,⟨⟨Z589,(R (R Z4955 u76 76) u96 96),Z589,Z589⟩,⟨Z1535,(R (R Z7054 u24 24) u88 88),Z1535,Z1535⟩,(R u102 Z2787 102),Z3691⟩,⟨⟨(R u15 Z766 15),(R (R (R Z5150 u36 36) u100 100) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1966 102),(R (R Z7254 u18 18) u82 82),(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R u26 Z2972 26),Z3943⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4466,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1126 u88 88),(R (R (R Z5610 u36 36) u100 100) u106 106),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2255,Z7768,Z2255,Z2255⟩,(R u63 Z3237 63)⟩,⟨⟨(R Z402 u88 88),Z4764,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1400,(R (R Z6734 u24 24) u88 88),Z1400,Z1400⟩,(R u49 Z2597 49),Z3521⟩,⟨⟨(R u79 Z658 79),(R (R Z5007 u76 76) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7112,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u127 Z2837 127),Z3759⟩,⟨⟨Z941,Z5204,Z941,Z941⟩,⟨(R Z2025 u111 111),(R (R Z7313 u24 24) u88 88),(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R u127 Z3061 127),Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4051 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z952,(R (R Z5261 u96 96) u106 106),Z952,Z952⟩,⟨Z2038,Z7374,Z2038,Z2038⟩,(R u124 Z3101 124)⟩,⟨⟨(R u65 Z232 65),(R Z4486 u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1142,(R Z5634 u106 106),Z1142,Z1142⟩,(R (R Z2318 u46 46) u47 47),(R u127 Z3250 127)⟩,⟨⟨(R u1 Z415 1),(R (R Z4789 u36 36) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1411,Z6747,Z1411,Z1411⟩,(R u49 Z2610 49),Z3536⟩,⟨⟨Z679,(R (R (R (R Z5014 u36 36) u76 76) u100 100) u106 106),Z679,Z679⟩,⟨Z1712,Z7132,Z1712,Z1712⟩,(R u127 Z2849 127),Z3764⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4146 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1006,(R Z5341 u96 96),Z1006,Z1006⟩,⟨Z2083,(R (R Z7504 u24 24) u88 88),Z2083,Z2083⟩,(R u124 Z3120 124)⟩,⟨⟨(R u102 Z282 102),(R Z4542 u96 96),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1274,(R (R (R (R Z5710 u36 36) u96 96) u100 100) u106 106),Z1274,Z1274⟩,(R u110 (R u102 Z2389 102) 110),(R u127 Z3298 127)⟩,⟨⟨(R u26 Z478 26),(R (R Z4864 u36 36) u100 100),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R Z1494 u95 95),Z6864,(R Z1494 u95 95),(R Z1494 u95 95)⟩,(R (R Z2673 u36 36) u60 60),Z3615⟩,⟨⟨Z714,(R Z5066 u106 106),Z714,Z714⟩,⟨(R Z1814 u100 100),(R (R (R (R Z7205 u18 18) u24 24) u82 82) u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2897,Z3827⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4230,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1053,(R (R Z5378 u36 36) u100 100),Z1053,Z1053⟩,⟨Z2146,(R (R Z7525 u24 24) u88 88),Z2146,Z2146⟩,(R u127 Z3164 127)⟩,⟨⟨(R u79 Z331 79),(R Z4622 u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1307 26),(R (R Z5762 u36 36) u100 100),(R u26 Z1307 26),(R u26 Z1307 26)⟩,(R u113 Z2525 113),Z3392⟩,⟨⟨(R u79 Z557 79),(R Z4921 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u26 Z1511 26),(R (R Z6951 u24 24) u88 88),(R u26 Z1511 26),(R u26 Z1511 26)⟩,(R u113 Z2743 113),Z3649⟩,⟨⟨(R u79 Z748 79),Z5132,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u110 (R u102 Z1955 102) 110),(R (R Z7231 u18 18) u82 82),(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,(R u113 Z2943 113),Z3879⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4330 u36 36) u100 100),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1096,(R (R Z5468 u36 36) u100 100),Z1096,Z1096⟩,⟨Z2224,Z7642,Z2224,Z2224⟩,Z3216⟩,⟨⟨(R Z378 u24 24),(R Z4733 u76 76),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1382,(R (R Z5783 u36 36) u100 100),Z1382,Z1382⟩,(R u49 Z2546 49),Z3462⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4981 u36 36) u76 76) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z7086 u24 24) u88 88),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,Z2794,Z3715⟩,⟨⟨(R u79 Z793 79),(R (R Z5156 u36 36) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z1973 102),(R (R Z7275 u18 18) u82 82),(R u102 Z1973 102),(R u102 Z1973 102)⟩,(R (R Z3016 u90 90) u106 106),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4077 u76 76) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z965,(R (R Z5272 u36 36) u100 100),Z965,Z965⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z7404 u24 24) u88 88),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,(R u124 Z3108 124)⟩,⟨⟨Z247,Z4502,Z247,Z247⟩,⟨Z1168,(R (R (R Z5653 u36 36) u96 96) u100 100),Z1168,Z1168⟩,(R u110 Z2328 110),(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩,⟨⟨(R u65 Z441 65),(R (R Z4828 u36 36) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1464,(R (R Z6754 u18 18) u82 82),Z1464,Z1464⟩,(R u113 Z2624 113),Z3542⟩,⟨⟨(R Z694 u46 46),(R (R (R Z5018 u36 36) u76 76) u100 100),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R Z1736 u36 36),Z7158,(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2859,Z3773⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4162 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z5353 u36 36) u100 100),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2122,(R (R Z7510 u24 24) u88 88),Z2122,Z2122⟩,Z3124⟩,⟨⟨Z287,(R (R (R Z4562 u36 36) u100 100) u106 106),Z287,Z287⟩,⟨(R Z1283 u90 90),(R (R (R Z5714 u36 36) u96 96) u100 100),(R Z1283 u90 90),(R Z1283 u90 90)⟩,Z2454,Z3321⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R Z4905 u76 76),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R Z1499 u95 95),(R (R Z6884 u18 18) u82 82),(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R u124 Z2688 124),Z3619⟩,⟨⟨Z718,Z5087,Z718,Z718⟩,⟨Z1885,(R (R (R (R Z7209 u18 18) u24 24) u82 82) u88 88),Z1885,Z1885⟩,(R Z2909 u88 88),Z3832⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4243,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1063,(R Z5398 u106 106),Z1063,Z1063⟩,⟨Z2156,(R (R Z7538 u24 24) u88 88),Z2156,Z2156⟩,Z3177⟩,⟨⟨(R u79 Z341 79),Z4638,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1356,(R (R Z5767 u36 36) u100 100),Z1356,Z1356⟩,(R u113 Z2530 113),Z3399⟩,⟨⟨Z579,(R Z4933 u76 76),Z579,Z579⟩,⟨Z1515,(R (R (R (R Z7039 u18 18) u24 24) u82 82) u88 88),Z1515,Z1515⟩,Z2753,Z3668⟩,⟨⟨(R u15 Z759 15),(R Z5140 u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u110 (R u102 Z1959 102) 110),(R (R Z7238 u18 18) u82 82),(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,(R u113 Z2953 113),Z3884⟩⟩,⟨⟨⟨Z179,(R (R Z4432 u36 36) u100 100),Z179,Z179⟩,⟨Z1110,Z5484,Z1110,Z1110⟩,⟨(R Z2238 u111 111),Z7713,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3221⟩,⟨⟨Z386,(R Z4743 u76 76),Z386,Z386⟩,⟨(R Z1392 u95 95),(R Z5839 u106 106),(R Z1392 u95 95),(R Z1392 u95 95)⟩,(R u113 Z2569 113),Z3467⟩,⟨⟨(R u15 Z633 15),(R (R Z4991 u76 76) u96 96),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R (R Z1627 u24 24) u31 31),(R (R Z7090 u24 24) u88 88),(R (R Z1627 u24 24) u31 31),(R (R Z1627 u24 24) u31 31)⟩,(R u102 Z2799 102),Z3726⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5174 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2002 u47 47),(R (R Z7286 u18 18) u82 82),(R Z2002 u47 47),(R Z2002 u47 47)⟩,(R Z3042 u60 60),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4084 u36 36) u76 76) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z970,Z5289,Z970,Z970⟩,⟨Z2064,Z7436,Z2064,Z2064⟩,(R u124 Z3112 124)⟩,⟨⟨(R Z269 u38 38),(R (R (R Z4515 u36 36) u96 96) u100 100),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z5660 u96 96),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,(R Z2347 u111 111),(R u63 Z3268 63)⟩,⟨⟨(R u65 Z450 65),(R (R Z4852 u96 96) u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1478,(R (R Z6795 u24 24) u88 88),Z1478,Z1478⟩,(R u113 Z2635 113),Z3575⟩,⟨⟨Z702,(R Z5031 u76 76),Z702,Z702⟩,⟨(R Z1787 u36 36),(R (R (R (R Z7174 u18 18) u24 24) u82 82) u88 88),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R Z2882 u24 24),Z3799⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4178,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1025,(R (R Z5366 u96 96) u106 106),Z1025,Z1025⟩,⟨(R Z2133 u106 106),(R (R Z7514 u24 24) u88 88),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u63 Z3136 63)⟩,⟨⟨(R u102 Z293 102),(R (R Z4574 u36 36) u100 100),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u26 Z1289 26),(R (R Z5735 u96 96) u106 106),(R u26 Z1289 26),(R u26 Z1289 26)⟩,(R (R Z2478 u46 46) u47 47),Z3328⟩,⟨⟨(R u15 Z518 15),(R (R Z4910 u76 76) u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1503,(R (R Z6906 u18 18) u82 82),Z1503,Z1503⟩,(R u49 Z2707 49),Z3635⟩,⟨⟨(R u15 Z731 15),Z5098,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1899 102),(R (R (R (R Z7214 u18 18) u24 24) u82 82) u88 88),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u49 Z2914 49),Z3856⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4270 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1071,(R Z5432 u96 96),Z1071,Z1071⟩,⟨Z2189,(R (R Z7549 u24 24) u88 88),Z2189,Z2189⟩,(R Z3201 u46 46)⟩,⟨⟨Z349,(R Z4670 u106 106),Z349,Z349⟩,⟨(R Z1364 u31 31),(R (R (R Z5771 u36 36) u100 100) u106 106),(R Z1364 u31 31),(R Z1364 u31 31)⟩,(R u113 Z2534 113),Z3437⟩,⟨⟨Z586,(R (R Z4945 u76 76) u106 106),Z586,Z586⟩,⟨(R u26 Z1519 26),(R (R Z7046 u18 18) u82 82),(R u26 Z1519 26),(R u26 Z1519 26)⟩,(R Z2776 u38 38),Z3686⟩,⟨⟨(R u15 Z763 15),(R Z5145 u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1963 102),(R (R Z7247 u18 18) u82 82),(R u102 Z1963 102),(R u102 Z1963 102)⟩,Z2961,Z3911⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4450,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R (R Z1123 u82 82) u88 88),(R (R (R Z5598 u36 36) u96 96) u100 100),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2243,Z7762,Z2243,Z2243⟩,(R u63 Z3232 63)⟩,⟨⟨Z397,(R Z4757 u96 96),Z397,Z397⟩,⟨(R u26 Z1396 26),(R (R Z6714 u18 18) u82 82),(R u26 Z1396 26),(R u26 Z1396 26)⟩,(R u113 Z2575 113),Z3506⟩,⟨⟨(R u79 Z647 79),(R (R (R (R Z5002 u36 36) u76 76) u96 96) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7102,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u63 Z2815 63),Z3741⟩,⟨⟨Z917,Z5191,Z917,Z917⟩,⟨Z2015,(R (R Z7308 u24 24) u88 88),Z2015,Z2015⟩,(R u127 (R u124 Z3051 124) 127),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4122,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z990,(R Z5297 u106 106),Z990,Z990⟩,⟨(R u102 Z2071 102),(R (R Z7500 u24 24) u88 88),(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R u124 Z3116 124)⟩,⟨⟨(R Z273 u38 38),(R (R Z4527 u96 96) u106 106),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1235,(R (R Z5669 u36 36) u100 100),Z1235,Z1235⟩,(R u110 (R u102 Z2382 102) 110),(R u127 (R u124 Z3291 124) 127)⟩,⟨⟨(R u26 Z465 26),(R Z4856 u96 96),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1482,Z6822,Z1482,Z1482⟩,(R (R Z2668 u36 36) u60 60),Z3593⟩,⟨⟨(R u110 Z707 110),(R Z5048 u76 76),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1809,(R (R Z7193 u18 18) u82 82),Z1809,Z1809⟩,Z2886,Z3816⟩⟩,⟨⟨⟨Z88,Z4206,Z88,Z88⟩,⟨Z1046,(R Z5372 u96 96),Z1046,Z1046⟩,⟨Z2139,(R (R Z7519 u24 24) u88 88),Z2139,Z2139⟩,(R u127 Z3153 127)⟩,⟨⟨(R u15 Z308 15),(R (R Z4585 u36 36) u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1295 26),(R Z5743 u96 96),(R u26 Z1295 26),(R u26 Z1295 26)⟩,(R u49 Z2509 49),Z3372⟩,⟨⟨(R u79 Z550 79),(R Z4915 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u26 Z1507 26),(R (R Z6947 u24 24) u88 88),(R u26 Z1507 26),(R u26 Z1507 26)⟩,(R u113 Z2732 113),Z3642⟩,⟨⟨(R u79 Z742 79),Z5121,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1913,(R (R Z7220 u18 18) u82 82),Z1913,Z1913⟩,(R u49 Z2927 49),Z3873⟩⟩,⟨⟨⟨Z149,(R Z4286 u106 106),Z149,Z149⟩,⟨Z1076,(R Z5458 u96 96),Z1076,Z1076⟩,⟨(R Z2212 u47 47),(R (R Z7565 u24 24) u88 88),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3210⟩,⟨⟨Z368,Z4698,Z368,Z368⟩,⟨Z1371,(R (R Z5778 u36 36) u100 100),Z1371,Z1371⟩,(R u113 Z2540 113),Z3455⟩,⟨⟨Z590,(R (R (R Z4956 u36 36) u76 76) u100 100),Z590,Z590⟩,⟨Z1536,Z7057,Z1536,Z1536⟩,(R u102 Z2789 102),Z3697⟩,⟨⟨(R u15 Z767 15),(R (R Z5151 u36 36) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u110 (R u102 Z1967 102) 110),(R (R Z7255 u18 18) u82 82),(R u110 (R u102 Z1967 102) 110),(R u110 (R u102 Z1967 102) 110)⟩,(R u26 Z2984 26),Z3951⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4470 u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1127 u82 82),(R (R Z5611 u36 36) u100 100),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨(R (R Z2268 u36 36) u60 60),Z7836,(R (R Z2268 u36 36) u60 60),(R (R Z2268 u36 36) u60 60)⟩,(R u63 Z3238 63)⟩,⟨⟨(R Z403 u88 88),(R (R Z4774 u36 36) u100 100),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1402,Z6738,Z1402,Z1402⟩,(R u49 Z2598 49),Z3524⟩,⟨⟨(R u79 Z659 79),(R (R Z5008 u76 76) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7118,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u127 Z2840 127),Z3760⟩,⟨⟨Z948,(R (R Z5212 u36 36) u100 100),Z948,Z948⟩,⟨(R Z2027 u111 111),(R (R Z7315 u24 24) u88 88),(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R u127 Z3062 127),Z4034⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25418 ok25418)
