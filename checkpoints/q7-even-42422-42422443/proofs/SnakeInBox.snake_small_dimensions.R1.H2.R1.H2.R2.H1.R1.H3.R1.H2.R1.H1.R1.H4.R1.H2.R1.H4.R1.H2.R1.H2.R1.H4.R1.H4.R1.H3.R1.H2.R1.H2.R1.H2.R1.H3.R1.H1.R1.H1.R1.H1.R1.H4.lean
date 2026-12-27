import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s30963 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244331) (lf 972888576092618808) (lf 90117)) (node (lf 303139) (lf 7084252365015470014480) (lf 303139) (lf 303139)) (node (lf 860229) (lf 120959097626716) (lf 860229) (lf 860229)) (node (lf 1080992019110461608) (lf 891789697402585100) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10403029131) (lf 3490135) (lf 1044943972181082182) (lf 10403029131)) (node (lf 1400875) (lf 14630469656) (lf 1400875) (lf 1400875)) (node (lf 102158438002440724053245970) (lf 945860936114782244) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 141303419347177) (lf 7748524305053594992660) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12013707411) (lf 10939924496) (lf 12013707411) (lf 12013707411)) (node (lf 16443220133) (lf 117659019165736) (lf 16443220133) (lf 16443220133)) (node (lf 1794139) (lf 1044932977064927282) (lf 1794139) (lf 1794139)) (node (lf 140753864818904) (lf 8707908128071660404772) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 51131384569877) (lf 15033720928) (lf 51131384569877) (lf 51131384569877)) (node (lf 16980091067) (lf 138553498501216) (lf 16980091067) (lf 16980091067)) (node (lf 827459) (lf 118753631862864) (lf 827459) (lf 827459)) (node (lf 1958111) (lf 1062957271447273520) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1597575) (lf 3424567) (lf 1062977062656868408) (lf 1597575)) (node (lf 1026913085091496068) (lf 117657408552976) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 129207314800843) (lf 76972189941772) (lf 129207314800843) (lf 129207314800843)) (node (lf 1941613) (lf 7748371182666264117268) (lf 1941613) (lf 1941613))) (node (node (lf 10537246859) (lf 3375457) (lf 1099005860212703312) (lf 10537246859)) (node (lf 61026049810471) (lf 119852807913496) (lf 61026049810471) (lf 61026049810471)) (node (lf 51132995625029) (lf 909832139229970470) (lf 51132995625029) (lf 51132995625029)) (node (lf 16443662515) (lf 9002983966861419020308) (lf 16443662515) (lf 16443662515))) (node (node (lf 10182981046451145187346) (lf 13086916632) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 93694038668630720082395158) (lf 100067235512366) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332555817045) (lf 882808887433527356) (lf 53332555817045) (lf 53332555817045)) (node (lf 9298289549712696230074) (lf 972868784883367974) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121506840682637) (lf 927848737836482614) (lf 121506840682637) (lf 121506840682637)) (node (lf 1581121) (lf 8265069186607118663734) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 1062964968028889170) (lf 1990851) (lf 1990851)) (node (lf 17248952545) (lf 129749620490288) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4630814725) (lf 3547567) (lf 8560262131081817030716) (lf 4630814725)) (node (lf 6715398561535624495238) (lf 8043708236831480463376) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 129757137682572) (lf 105013293023252) (lf 129757137682572) (lf 129757137682572)) (node (lf 1135039063399416036) (lf 990873288056373268) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13892722831) (lf 3342701) (lf 13892722831) (lf 13892722831)) (node (lf 35737416622097) (lf 105563585773596) (lf 35737416622097) (lf 35737416622097)) (node (lf 102762089264516544363790356) (lf 972870984376451114) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2007283) (lf 1044925280483147812) (lf 2007283) (lf 2007283))) (node (node (lf 14429642887) (lf 1080971123422527516) (lf 14429642887) (lf 14429642887)) (node (lf 1405154423445192728) (lf 123157516910646) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 14832853149) (lf 972885284470063172) (lf 14832853149) (lf 14832853149)) (node (lf 141304224719069) (lf 9002902914162754109482) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 778267) (lf 963883583041880142) (lf 778267) (lf 778267)) (node (lf 1663171) (lf 1080969471202066496) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 1062977068226936936) (lf 15638241477) (lf 15638241477)) (node (lf 3260685) (lf 972875381952938034) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13355901063) (lf 3457359) (lf 1098986069003206724) (lf 13355901063)) (node (lf 31339370061861) (lf 864776894657298456) (lf 31339370061861) (lf 31339370061861)) (node (lf 8781650092016033906830) (lf 1044940126843371540) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040714415) (lf 7453331363877431509012) (lf 16040714415) (lf 16040714415))) (node (node (lf 82209907429036952849072140) (lf 3219847) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12282388627) (lf 927827290783072284) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061472918) (lf 12818448432) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577880247) (lf 7748515306650433257508) (lf 16577880247) (lf 16577880247))) (node (node (lf 6107144219) (lf 12215148598) (lf 6107144219) (lf 6107144219)) (node (lf 138001394393259) (lf 13825114190) (lf 138001394393259) (lf 138001394393259)) (node (lf 1843297) (lf 990900776048754758) (lf 1843297) (lf 1843297)) (node (lf 1056863) (lf 129749620293680) (lf 1056863) (lf 1056863))) (node (node (lf 2214830097) (lf 1008926174237950042) (lf 2214830097) (lf 2214830097)) (node (lf 1035945575395639430) (lf 9298239990318203011150) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257863) (lf 882782497342357516) (lf 15638257863) (lf 15638257863)) (node (lf 3359007) (lf 990895278289027128) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 155655) (lf 3457327) (lf 129749620490296) (lf 155655)) (node (lf 1351843) (lf 9297861653864642740240) (lf 1351843) (lf 1351843)) (node (lf 860249) (lf 860278797688422412) (lf 860249) (lf 860249)) (node (lf 7315742763) (lf 990868890010124300) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624270987) (lf 3359067) (lf 8707836089169320017990) (lf 13624270987)) (node (lf 10994736881380117200906) (lf 819750793317302296) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 120410953375891) (lf 1044940127917113380) (lf 120410953375891) (lf 120410953375891)) (node (lf 140753663541484) (lf 9002902902068126203924) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 12013756563) (lf 927831143100301328) (lf 12013756563) (lf 12013756563)) (node (lf 134153036513444) (lf 138549740404776) (lf 134153036513444) (lf 134153036513444)) (node (lf 104576584825608357357895706) (lf 12818448440) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615675) (lf 846767993437683750) (lf 8389615675) (lf 8389615675))) (node (node (lf 85837127663781805736280084) (lf 16107724912) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139101174472861) (lf 819750795330633774) (lf 139101174472861) (lf 139101174472861)) (node (lf 106994141370981130044981282) (lf 127556167467088) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067553) (lf 972886377069330480) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1597587) (lf 3277113) (lf 7969876248729490063420) (lf 1597587)) (node (lf 30239724199943) (lf 138548129792016) (lf 30239724199943) (lf 30239724199943)) (node (lf 15906463941) (lf 990896930777956364) (lf 15906463941) (lf 15906463941)) (node (lf 13429788193594314408036) (lf 9002749779680795328532) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10537246853) (lf 3490145) (lf 9003002015344788996178) (lf 10537246853)) (node (lf 91277957943849737030778894) (lf 981902372551442456) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 46734814781461) (lf 1098983323579875366) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846315699) (lf 9003074038853966594068) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537312403) (lf 756694358065217564) (lf 10537312403) (lf 10537312403)) (node (lf 100617327796375) (lf 11677630510) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398294557) (lf 972882535489667132) (lf 51133398294557) (lf 51133398294557)) (node (lf 70926889558125) (lf 846770192460939306) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 121508719730837) (lf 963877535123947578) (lf 121508719730837) (lf 121508719730837)) (node (lf 96718788228421268288176160) (lf 8855419040162426601526) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7315726437) (lf 990910671653404760) (lf 7315726437) (lf 7315726437)) (node (lf 3187075) (lf 1062964968028782640) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074183301) (lf 3293509) (lf 9003074060844199149628) (lf 11074183301)) (node (lf 8486322024707295297670) (lf 981863889644453904) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535523139655) (lf 891817739512496148) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584211023) (lf 9002812830075578630164) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892706439) (lf 3457393) (lf 13892706439) (lf 13892706439)) (node (lf 62126769446953) (lf 119857237147676) (lf 62126769446953) (lf 62126769446953)) (node (lf 103366625961301253300994070) (lf 1062954526829281322) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2007269) (lf 90165322645540) (lf 2007269) (lf 2007269))) (node (node (lf 3825410071) (lf 11275624488) (lf 3825410071) (lf 3825410071)) (node (lf 33539064422427) (lf 113262180548666) (lf 33539064422427) (lf 33539064422427)) (node (lf 139103322218653) (lf 1044942872669577284) (lf 139103322218653) (lf 139103322218653)) (node (lf 139104664527069) (lf 846774590507466800) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1319063) (lf 1080977171206242382) (lf 1319063) (lf 1319063)) (node (lf 11953940565910645915652) (lf 963883575726997582) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906676901) (lf 1099008059235991647) (lf 15906676901) (lf 15906676901)) (node (lf 3178773) (lf 9002893911361545863218) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2751668241) (lf 3293521) (lf 9002956971651933814852) (lf 2751668241)) (node (lf 57728185999397) (lf 819747494782369816) (lf 57728185999397) (lf 57728185999397)) (node (lf 62128917192783) (lf 860278799299035172) (lf 62128917192783) (lf 62128917192783)) (node (lf 70926084186217) (lf 8117414150532183326740) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 87970662170764) (lf 3539325) (lf 87970662170764) (lf 87970662170764)) (node (lf 16308920467) (lf 8855364982673246896156) (lf 16308920467) (lf 16308920467)) (node (lf 5973401685) (lf 120959097602096) (lf 5973401685) (lf 5973401685)) (node (lf 16577896681) (lf 9002893903664964468772) (lf 16577896681) (lf 16577896681))) (node (node (lf 12550643867) (lf 12885426211) (lf 12550643867) (lf 12550643867)) (node (lf 7010609527555859234970) (lf 138552290541646) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 106390194929471084095471648) (lf 1098987168514957382) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 115457138689183988937637950) (lf 972880879511109680) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 4362346521) (lf 1080987066810892384) (lf 4362346521) (lf 4362346521)) (node (lf 7047012421) (lf 1080983764853276756) (lf 7047012421) (lf 7047012421)) (node (lf 16577781959) (lf 1062926485121531916) (lf 16577781959) (lf 16577781959)) (node (lf 3490079) (lf 107757508788280) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1106053) (lf 3244337) (lf 1098993765584617528) (lf 1106053)) (node (lf 1351717) (lf 8264898028930557345808) (lf 1351717) (lf 1351717)) (node (lf 12175256455500754599946) (lf 105012756152332) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15906726091) (lf 8117513225325939146764) (lf 15906726091) (lf 15906726091))) (node (node (lf 1155085) (lf 3539291) (lf 990907372917112912) (lf 1155085)) (node (lf 1053944579064422562) (lf 100061195714584) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 981902380672499858) (lf 1098968476817285156) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8255348851) (lf 990873288056635412) (lf 8255348851) (lf 8255348851))) (node (node (lf 1220629) (lf 1080953530431176720) (lf 1220629) (lf 1220629)) (node (lf 134153036398740) (lf 9297996775047603634216) (lf 134153036398740) (lf 134153036398740)) (node (lf 138003542139083) (lf 118760074313784) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599019) (lf 9002812839971183280166) (lf 16980599019) (lf 16980599019))) (node (node (lf 86322065875085) (lf 107214061338670) (lf 86322065875085) (lf 86322065875085)) (node (lf 532543) (lf 8855301942174068244526) (lf 532543) (lf 532543)) (node (lf 1876163) (lf 134153237332048) (lf 1876163) (lf 1876163)) (node (lf 8657838145) (lf 1098987168514752560) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 172037) (lf 3522875) (lf 7748524327043827548220) (lf 172037)) (node (lf 88859811084653856798556166) (lf 8264961079325340647440) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15906463885) (lf 1098983321835044876) (lf 15906463885) (lf 15906463885)) (node (lf 1639378441600868452) (lf 9002776801278559600660) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 3154255887) (lf 3228003) (lf 3154255887) (lf 3154255887)) (node (lf 855780147877691534) (lf 92369446043676) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51133264076821) (lf 860290894329774122) (lf 51133264076821) (lf 51133264076821)) (node (lf 68727329415253) (lf 7231871364596804927524) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1677910035) (lf 837759151358033948) (lf 1677910035) (lf 1677910035)) (node (lf 1107989974220161174) (lf 131953073193006) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 68725987057693) (lf 891820491177246788) (lf 68725987057693) (lf 68725987057693)) (node (lf 68726792364093) (lf 9002812842170206535722) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8117414157133615939732) (lf 1135009371618508858) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1153027620231151776) (lf 8855446063959214129210) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7852630117) (lf 1062968266563772504) (lf 7852630117) (lf 7852630117)) (node (lf 3318163) (lf 1062968266563715120) (lf 3318163) (lf 3318163)))) (node (node (node (lf 319495) (lf 3424585) (lf 8707755023276515573828) (lf 319495)) (node (lf 2751782949) (lf 8043744265628499492880) (lf 2751782949) (lf 2751782949)) (node (lf 131405532717255) (lf 105013293219860) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194347) (lf 81369229623316) (lf 16175194347) (lf 16175194347))) (node (node (lf 26939175854093) (lf 3178869) (lf 26939175854093) (lf 26939175854093)) (node (lf 11216124826914795094032) (lf 6862972507520915324956) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 135804250415315) (lf 6375800880) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986798679) (lf 1062939679261130788) (lf 7986798679) (lf 7986798679))) (node (node (lf 48932092846101) (lf 878297596123529256) (lf 48932092846101) (lf 48932092846101)) (node (lf 94905178124558541550665770) (lf 138550948364346) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 794719) (lf 1098986069003329604) (lf 794719) (lf 794719)) (node (lf 9445872513900345131228) (lf 1098976173398310960) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1269903) (lf 119859854393428) (lf 1269903) (lf 1269903)) (node (lf 47834057990151) (lf 8043744299713359953998) (lf 47834057990151) (lf 47834057990151)) (node (lf 9003074085041038983332) (lf 666609716033650700) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3408153) (lf 1098976173398556722) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9740061028098951397380) (lf 3277139) (lf 9002983993249698086980) (lf 9740061028098951397380)) (node (lf 7046897705) (lf 1134999473395925016) (lf 7046897705) (lf 7046897705)) (node (lf 6510223377) (lf 105014366765092) (lf 6510223377) (lf 6510223377)) (node (lf 62129454063665) (lf 882786896194338836) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1543675923) (lf 3441023) (lf 1543675923) (lf 1543675923)) (node (lf 8929061901273685835922) (lf 8855446047466539712540) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5973401625) (lf 105015306289202) (lf 5973401625) (lf 5973401625)) (node (lf 17248985305) (lf 1044925280483409956) (lf 17248985305) (lf 17248985305))) (node (node (lf 12550627467) (lf 13825761358) (lf 12550627467) (lf 12550627467)) (node (lf 9224227823600260169882) (lf 16912449620) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1153045214564942040) (lf 972888576562495562) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 2105567) (lf 1098981670956531760) (lf 2105567) (lf 2105567))) (node (node (lf 6510092321) (lf 702640708586242064) (lf 6510092321) (lf 6510092321)) (node (lf 663623) (lf 8855446079352376918102) (lf 663623) (lf 663623)) (node (lf 7584161833) (lf 882782497342423052) (lf 7584161833) (lf 7584161833)) (node (lf 3227941) (lf 1044942872669356088) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597573) (lf 3195187) (lf 1098997064119550008) (lf 1597573)) (node (lf 10773348921001831055364) (lf 102264245534736) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14698537163) (lf 882782499154460684) (lf 14698537163) (lf 14698537163)) (node (lf 16846250187) (lf 738671706507608084) (lf 16846250187) (lf 16846250187))) (node (node (lf 1206980094170578948) (lf 3277149) (lf 1098997064119550032) (lf 1206980094170578948)) (node (lf 1433647) (lf 963883575726948376) (lf 1433647) (lf 1433647)) (node (lf 51133264076883) (lf 105014500982822) (lf 51133264076883) (lf 51133264076883)) (node (lf 7718199347) (lf 7969939277134040809492) (lf 7718199347) (lf 7718199347))) (node (node (lf 46731190542357) (lf 1335320) (lf 46731190542357) (lf 46731190542357)) (node (lf 65424767508531) (lf 8265069178910537269288) (lf 65424767508531) (lf 65424767508531)) (node (lf 9224371956933029675162) (lf 127556167467064) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846315707) (lf 972868784883171366) (lf 16846315707) (lf 16846315707))) (node (node (lf 121508719730843) (lf 1080971124630487086) (lf 121508719730843) (lf 121508719730843)) (node (lf 1581247) (lf 9297996782744185028662) (lf 1581247) (lf 1581247)) (node (lf 1892547) (lf 990907379560972370) (lf 1892547) (lf 1892547)) (node (lf 17249050817) (lf 115454224498736) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2483134469) (lf 3440961) (lf 1044938474622943292) (lf 2483134469)) (node (lf 127005338443943) (lf 8265006115321614434320) (lf 127005338443943) (lf 127005338443943)) (node (lf 15906611341) (lf 860278798225293332) (lf 15906611341) (lf 15906611341)) (node (lf 139104396091621) (lf 891794094777827348) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5301985295) (lf 3178861) (lf 5301985295) (lf 5301985295)) (node (lf 8781505959233624260750) (lf 9297915703657241051164) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327672045637) (lf 105014769614890) (lf 64327672045637) (lf 64327672045637)) (node (lf 1675403390463279188) (lf 846766893926055972) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 5838921751) (lf 981874339434151964) (lf 5838921751) (lf 5838921751)) (node (lf 35737953558553) (lf 113261912113206) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101305051) (lf 107764957970500) (lf 15101305051) (lf 15101305051)) (node (lf 139105067180253) (lf 972870983906426922) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 270363) (lf 1080971125838446656) (lf 270363) (lf 270363)) (node (lf 614467) (lf 8043708263219759530048) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 1044956066809110620) (lf 7852564517) (lf 7852564517)) (node (lf 3293449) (lf 1098999263142838320) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4765048839) (lf 3342667) (lf 972885277557784644) (lf 4765048839)) (node (lf 57727649128487) (lf 8855446040869469945872) (lf 57727649128487) (lf 57727649128487)) (node (lf 1071978770998051014) (lf 972882532805312532) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040943823) (lf 1062930883168108564) (lf 16040943823) (lf 16040943823))) (node (node (lf 5435957261) (lf 3342709) (lf 5435957261) (lf 5435957261)) (node (lf 11289920815357227327522) (lf 9297978754052024352796) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 118211661586583) (lf 107758515421232) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023655) (lf 8560136017098110894116) (lf 2023655) (lf 2023655))) (node (node (lf 1269787) (lf 1080956280485314600) (lf 1269787) (lf 1269787)) (node (lf 103916399648939) (lf 119859653066816) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843423) (lf 122608834707526) (lf 1843423) (lf 1843423)) (node (lf 9335178535360133824700) (lf 5369167920) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1564815) (lf 981902379597906006) (lf 1564815) (lf 1564815)) (node (lf 127007486173319) (lf 8265123242996786741326) (lf 127007486173319) (lf 127007486173319)) (node (lf 7986798631) (lf 738667310071709708) (lf 7986798631) (lf 7986798631)) (node (lf 3391773) (lf 9003074055346641010738) (lf 3391773) (lf 3391773)))) (node (node (node (lf 5033271307) (lf 3424597) (lf 9003074065242245660740) (lf 5033271307)) (node (lf 127554691580068) (lf 12885426200) (lf 127554691580068) (lf 127554691580068)) (node (lf 1728595) (lf 891817740586237988) (lf 1728595) (lf 1728595)) (node (lf 111225898279995991998988336) (lf 8560172037099036901396) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 3422740499) (lf 89619861536784) (lf 3422740499) (lf 3422740499)) (node (lf 12013838485) (lf 102265856147496) (lf 12013838485) (lf 12013838485)) (node (lf 6510288921) (lf 945860937054306354) (lf 6510288921) (lf 6510288921)) (node (lf 140753999134952) (lf 8560262117887677497380) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 1286173) (lf 14362632278) (lf 1286173) (lf 1286173)) (node (lf 68723570860061) (lf 123159932829786) (lf 68723570860061) (lf 68723570860061)) (node (lf 1153045214564909216) (lf 1098989367538212938) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 2056383) (lf 945863679390810160) (lf 2056383) (lf 2056383))) (node (node (lf 12953329809) (lf 79170474541072) (lf 12953329809) (lf 12953329809)) (node (lf 7047094341) (lf 9298240000213807661152) (lf 7047094341) (lf 7047094341)) (node (lf 15638257833) (lf 882782498147827724) (lf 15638257833) (lf 15638257833)) (node (lf 3162407) (lf 972886377069330488) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 155653) (lf 3260715) (lf 115454224498744) (lf 155653)) (node (lf 319523) (lf 702640712344371216) (lf 319523) (lf 319523)) (node (lf 7047159889) (lf 860268902083624972) (lf 7047159889) (lf 7047159889)) (node (lf 1925227) (lf 909804095912099852) (lf 1925227) (lf 1925227))) (node (node (lf 11476770955) (lf 3539287) (lf 1062958370958999622) (lf 11476770955)) (node (lf 32438747488267) (lf 15033171992) (lf 32438747488267) (lf 32438747488267)) (node (lf 102158438020455122562727954) (lf 972882533879054372) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1153054011731837160) (lf 7969885233938512265236) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14161191059) (lf 13087408144) (lf 14161191059) (lf 14161191059)) (node (lf 16443220117) (lf 119858042454056) (lf 16443220117) (lf 16443220117)) (node (lf 51133398278219) (lf 1098983324385181746) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056315) (lf 9003074047650059616292) (lf 2056315) (lf 2056315))) (node (node (lf 51131384569869) (lf 15033983072) (lf 51131384569869) (lf 51131384569869)) (node (lf 139100906021021) (lf 138554572243056) (lf 139100906021021) (lf 139100906021021)) (node (lf 876647) (lf 122610042732624) (lf 876647) (lf 876647)) (node (lf 1958079) (lf 1098986069003108400) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1204363) (lf 3506487) (lf 1099008059235991608) (lf 1204363)) (node (lf 1368103) (lf 119856431841296) (lf 1368103) (lf 1368103)) (node (lf 120410416439435) (lf 945860934504169484) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727060930667) (lf 7969732111551181389844) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 86321394720901) (lf 3408225) (lf 1099008059235991632) (lf 86321394720901)) (node (lf 91277957943850287122169894) (lf 123151745450008) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 64327672045651) (lf 105014501179430) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880275) (lf 9003001981259928535060) (lf 16577880275) (lf 16577880275))) (node (node (lf 10182981044251920580612) (lf 117658683621400) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 93696104730989123407855638) (lf 102266258800686) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057755) (lf 103360469008444) (lf 68725987057755) (lf 68725987057755)) (node (lf 2072701) (lf 990883183661285414) (lf 2072701) (lf 2072701))) (node (node (lf 121508719763613) (lf 1135007172595253302) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738222010417) (lf 8855364996966898057270) (lf 35738222010417) (lf 35738222010417)) (node (lf 1990819) (lf 1098993770618060882) (lf 1990819) (lf 1990819)) (node (lf 17248952513) (lf 134148203872304) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 10000375941) (lf 3178821) (lf 9002983988851651575868) (lf 10000375941)) (node (lf 8486322024707362447522) (lf 8265069165716397735952) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1062970471896088716) (lf 860290892853379092) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1957999) (lf 1044916484390125588) (lf 1957999) (lf 1957999))) (node (node (lf 11745222795) (lf 3285391) (lf 11745222795) (lf 11745222795)) (node (lf 62126769446959) (lf 113260167282716) (lf 62126769446959) (lf 62126769446959)) (node (lf 102762974726248130400632852) (lf 990896932791222314) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16980549875) (lf 1062939679261065252) (lf 16980549875) (lf 16980549875))) (node (node (lf 14429905047) (lf 1134996726765027356) (lf 14429905047) (lf 14429905047)) (node (lf 1405158271937216536) (lf 131953610063926) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 139103053766813) (lf 972885278027612228) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224653533) (lf 8560280135584721895466) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 188431) (lf 981897981551394894) (lf 188431) (lf 188431)) (node (lf 1728707) (lf 8265123235300205346880) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 1062977062656868447) (lf 15638241445) (lf 15638241445)) (node (lf 3293453) (lf 1098976173398360114) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13356032135) (lf 3490127) (lf 7969939303522319876164) (lf 13356032135)) (node (lf 3288670245) (lf 1008892084880637976) (lf 3288670245) (lf 3288670245)) (node (lf 6510223439) (lf 1044916484390510612) (lf 6510223439) (lf 6510223439)) (node (lf 8855513644349823500462) (lf 846758099175309332) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 87970662170764) (lf 3375485) (lf 87970662170764) (lf 87970662170764)) (node (lf 16308953267) (lf 7896134290838605381660) (lf 16308953267) (lf 16308953267)) (node (lf 9076798001593970114710) (lf 6375997488) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 7969876235535350530084) (lf 16577781975) (lf 16577781975))) (node (node (lf 6107389979) (lf 13087719478) (lf 6107389979) (lf 6107389979)) (node (lf 102816351084699) (lf 119860592590926) (lf 102816351084699) (lf 102816351084699)) (node (lf 106390194929471084095537232) (lf 1044943978019749958) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 1007735) (lf 134148203675696) (lf 1007735) (lf 1007735))) (node (node (lf 4362346525) (lf 1008926176385433690) (lf 4362346525) (lf 4362346525)) (node (lf 8486466157489704943750) (lf 981902372551442516) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257831) (lf 76971183046668) (lf 15638257831) (lf 15638257831)) (node (lf 3408159) (lf 1062952873400696888) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 548871) (lf 3506479) (lf 134148203872312) (lf 548871)) (node (lf 1368227) (lf 92368640737296) (lf 1368227) (lf 1368227)) (node (lf 12101532535098593296452) (lf 860280996711710732) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 7181262891) (lf 1044912086343876620) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476885643) (lf 3391835) (lf 9002983994349209714758) (lf 11476885643)) (node (lf 102816082649227) (lf 864786790262095896) (lf 102816082649227) (lf 102816082649227)) (node (lf 133605092909203) (lf 1044925280483532836) (lf 133605092909203) (lf 133605092909203)) (node (lf 140753663541480) (lf 9002920916466635718676) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 14161240211) (lf 927848735286345744) (lf 14161240211) (lf 14161240211)) (node (lf 134153036513428) (lf 7084333443002902364200) (lf 134153036513428) (lf 134153036513428)) (node (lf 121510733439179) (lf 6375997496) (lf 121510733439179) (lf 121510733439179)) (node (lf 8255332443) (lf 882796790993518630) (lf 8255332443) (lf 8255332443))) (node (node (lf 85837127663781805736280076) (lf 16912769148) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16980091037) (lf 8264961095818015064110) (lf 16980091037) (lf 16980091037)) (node (lf 1892581) (lf 127550328922192) (lf 1892581) (lf 1892581)) (node (lf 8658067521) (lf 990900775847247920) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 7158066364012550996100) (lf 3359035) (lf 8560172059089269456956) (lf 7158066364012550996100)) (node (lf 56628003266567) (lf 7084333429808762830864) (lf 56628003266567) (lf 56628003266567)) (node (lf 13624713357) (lf 1044940126306500620) (lf 13624713357) (lf 13624713357)) (node (lf 1639371844329750628) (lf 9002758786880050085908) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 702640716170477700) (lf 3514795) (lf 8560280160873489334360) (lf 702640716170477700)) (node (lf 96218744414351) (lf 1008926169741606936) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135158293) (lf 105014769352746) (lf 64327135158293) (lf 64327135158293)) (node (lf 16309182643) (lf 747687701318516772) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537312389) (lf 10940022812) (lf 10537312389) (lf 10537312389)) (node (lf 135801968418983) (lf 117659421818926) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718605853) (lf 990896933999181884) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329366109) (lf 882798990016774186) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121508719730829) (lf 981886984287633466) (lf 121508719730829) (lf 121508719730829)) (node (lf 96718788228421268019740704) (lf 8855446061760190873654) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7852597349) (lf 1044953867785855064) (lf 7852597349) (lf 7852597349)) (node (lf 3219847) (lf 1098993765584617520) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221666949) (lf 3342661) (lf 891820483728162884) (lf 13221666949)) (node (lf 1384489) (lf 1008885487811330064) (lf 1384489) (lf 1384489)) (node (lf 100949364644900102929465358) (lf 891794096455729172) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584210991) (lf 882786895388934164) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892968591) (lf 3482023) (lf 13892968591) (lf 13892968591)) (node (lf 62125695639569) (lf 123155772080156) (lf 62125695639569) (lf 62125695639569)) (node (lf 103367511432038939215151126) (lf 1098983323848310826) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980549861) (lf 972867685371543588) (lf 16980549861) (lf 16980549861))) (node (node (lf 31338296188949) (lf 11274838056) (lf 31338296188949) (lf 31338296188949)) (node (lf 32439015923739) (lf 12482936890) (lf 32439015923739) (lf 32439015923739)) (node (lf 16980353181) (lf 1062957277017636932) (lf 16980353181) (lf 16980353181)) (node (lf 139104664527037) (lf 882803388063301680) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1319055) (lf 1080977173353726030) (lf 1319055) (lf 1319055)) (node (lf 125357547602052) (lf 981897974504915022) (lf 125357547602052) (lf 125357547602052)) (node (lf 16443547845) (lf 666609714423037964) (lf 16443547845) (lf 16443547845)) (node (lf 3277077) (lf 9002902918560800620594) (lf 3277077) (lf 3277077)))) (node (node (node (lf 204817) (lf 3162451) (lf 8117540277710028996676) (lf 204817)) (node (lf 7046766629) (lf 837761893560287256) (lf 7046766629) (lf 7046766629)) (node (lf 53331750412305) (lf 860280998322323492) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129722695761) (lf 8560136008302017871892) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10738606222) (lf 3359103) (lf 10738606222) (lf 10738606222)) (node (lf 102816619585683) (lf 1080949679992766492) (lf 102816619585683) (lf 102816619585683)) (node (lf 48934106603545) (lf 127556167467056) (lf 48934106603545) (lf 48934106603545)) (node (lf 16577896665) (lf 891802891542118436) (lf 16577896665) (lf 16577896665))) (node (node (lf 14698127515) (lf 12886237248) (lf 14698127515) (lf 14698127515)) (node (lf 9224227824150620029098) (lf 14630469716) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106390194929471083827036192) (lf 111063492853834) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2105595) (lf 990895278289027120) (lf 2105595) (lf 2105595))) (node (node (lf 6509830169) (lf 1080987068958376032) (lf 6509830169) (lf 6509830169)) (node (lf 581701) (lf 1080987063388209236) (lf 581701) (lf 581701)) (node (lf 16577781927) (lf 1098955282677366796) (lf 16577781927) (lf 16577781927)) (node (lf 3522847) (lf 945863679390810168) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1138821) (lf 3309873) (lf 990910671452045368) (lf 1138821)) (node (lf 1315073083908046852) (lf 8855193839290336739344) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 12175328513094792527882) (lf 860290892316508172) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15906726059) (lf 9002956940865608237068) (lf 15906726059) (lf 15906726059))) (node (node (lf 15944059559947) (lf 3178845) (lf 1098993765584617552) (lf 15944059559947)) (node (lf 1053937981793255562) (lf 1135007169977434136) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1089988771729391762) (lf 860280998456541222) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7852679251) (lf 1044916484390387732) (lf 7852679251) (lf 7852679251))) (node (node (lf 46730922074131) (lf 1080971122617221136) (lf 46730922074131) (lf 46730922074131)) (node (lf 1499191) (lf 8265006128515753967656) (lf 1499191) (lf 1499191)) (node (lf 138003407855819) (lf 122610042732600) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599003) (lf 846767993437749286) (lf 16980599003) (lf 16980599003))) (node (node (lf 121506572230805) (lf 963877534318641198) (lf 121506572230805) (lf 121506572230805)) (node (lf 516155) (lf 8265069182209072152622) (lf 516155) (lf 516155)) (node (lf 1876131) (lf 134148203995216) (lf 1876131) (lf 1876131)) (node (lf 2105597) (lf 111056043720752) (lf 2105597) (lf 2105597)))) (node (node (node (lf 303109) (lf 3350935) (lf 8560181066288524214332) (lf 303109)) (node (lf 88859811120682653817520134) (lf 8855256889685120040976) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15906611397) (lf 1098955282677751820) (lf 15906611397) (lf 15906611397)) (node (lf 139104396091627) (lf 81367618945044) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5301739535) (lf 3260771) (lf 5301739535) (lf 5301739535)) (node (lf 1071961176664260774) (lf 6862945485923151052828) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327403610181) (lf 882810541734133802) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727329300565) (lf 747687703466000420) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1677910023) (lf 864780749122306076) (lf 1677910023) (lf 1677910023)) (node (lf 1107989974220062870) (lf 138550143057966) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 68725718556701) (lf 891820484734795844) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672658288700) (lf 846770192461004842) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8117414157133615939724) (lf 927848738507571264) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 140750441922720) (lf 9298167921729048674362) (lf 140750441922720) (lf 140750441922720)) (node (lf 7315693637) (lf 1098997069152944216) (lf 7315693637) (lf 7315693637)) (node (lf 3326211) (lf 1098997064119550000) (lf 3326211) (lf 3326211)))) (node (node (node (lf 581639) (lf 3162443) (lf 9002902928456405270596) (lf 581639)) (node (lf 57727112241189) (lf 8265105194513416765456) (lf 57727112241189) (lf 57727112241189)) (node (lf 113813078204559) (lf 81370236452884) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194343) (lf 945837291111645204) (lf 16175194343) (lf 16175194343))) (node (node (lf 3288473615) (lf 3228021) (lf 3288473615) (lf 3288473615)) (node (lf 11216124835161333628944) (lf 9297942725255005323292) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 119311441748119) (lf 103358321360944) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986798647) (lf 1098968476816965668) (lf 7986798647) (lf 7986798647))) (node (node (lf 3825475609) (lf 878301994170105896) (lf 3825475609) (lf 3825475609)) (node (lf 94905178124558541550665754) (lf 113262583201856) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778331) (lf 909835989198389318) (lf 778331) (lf 778331)) (node (lf 9445872513900345131196) (lf 103358120001584) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1564827) (lf 123156241842260) (lf 1564827) (lf 1564827)) (node (lf 98531217821735768159698950) (lf 8265105228598277226574) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892455) (lf 7748299120674179547148) (lf 1892455) (lf 1892455)) (node (lf 3424537) (lf 9002983983354093436978) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1138699) (lf 3342675) (lf 9003002007648207601732) (lf 1138699)) (node (lf 128104447402149) (lf 11677319192) (lf 128104447402149) (lf 128104447402149)) (node (lf 7583965201) (lf 860290893927120932) (lf 7583965201) (lf 7583965201)) (node (lf 111225898279995991999184976) (lf 7748515297854340235284) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1812111379) (lf 3506559) (lf 1812111379) (lf 1812111379)) (node (lf 12685041829) (lf 9298167905236374257692) (lf 12685041829) (lf 12685041829)) (node (lf 6510288981) (lf 860290894866645042) (lf 6510288981) (lf 6510288981)) (node (lf 16443580633) (lf 1098968476817162276) (lf 16443580633) (lf 16443580633))) (node (node (lf 14698111115) (lf 13826023502) (lf 14698111115) (lf 14698111115)) (node (lf 1548349) (lf 119861129461846) (lf 1548349) (lf 1548349)) (node (lf 1013431976714764448) (lf 990902981514461258) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 2105535) (lf 891820483057057840) (lf 2105535) (lf 2105535))) (node (node (lf 10805813393) (lf 9663873040) (lf 10805813393) (lf 10805813393)) (node (lf 729159) (lf 9298167937122211463254) (lf 729159) (lf 729159)) (node (lf 13282160193960349040680) (lf 76971183112204) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3260709) (lf 1062957271447273528) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1138823) (lf 3227955) (lf 1044956066809086008) (lf 1138823)) (node (lf 1315106069256880132) (lf 105562780467216) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 15772278987) (lf 891817738975625228) (lf 15772278987) (lf 15772278987)) (node (lf 16846250155) (lf 6936714443421567451156) (lf 16846250155) (lf 16846250155))) (node (node (lf 1206980094371930116) (lf 3293533) (lf 1044956066809086032) (lf 1206980094371930116)) (node (lf 26941189349415) (lf 981897974504865816) (lf 26941189349415) (lf 26941189349415)) (node (lf 48933972369477) (lf 860290894061338662) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577896691) (lf 8117513229723985657876) (lf 16577896691) (lf 16577896691))) (node (node (lf 46730922074117) (lf 548888) (lf 46730922074117) (lf 46730922074117)) (node (lf 65424767508519) (lf 8855364989270316662824) (lf 65424767508519) (lf 65424767508519)) (node (lf 9224371956933029609626) (lf 129755190755384) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250203) (lf 1044926379994841126) (lf 16846250203) (lf 16846250203))) (node (node (lf 88521223348365) (lf 1135014320159031342) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564859) (lf 864791189650931766) (lf 1564859) (lf 1564859)) (node (lf 1892515) (lf 990907373118521426) (lf 1892515) (lf 1892515)) (node (lf 2105585) (lf 118753162035248) (lf 2105585) (lf 2105585)))) (node (node (node (lf 4630618117) (lf 3473729) (lf 1062952873400860732) (lf 4630618117)) (node (lf 100616656707719) (lf 8855301925681393827856) (lf 100616656707719) (lf 100616656707719)) (node (lf 129757137682628) (lf 860280997248581652) (lf 129757137682628) (lf 129757137682628)) (node (lf 16175177957) (lf 81369229557780) (lf 16175177957) (lf 16175177957))) (node (node (lf 9731956875) (lf 3244397) (lf 9731956875) (lf 9731956875)) (node (lf 35737416622121) (lf 95667980976156) (lf 35737416622121) (lf 35737416622121)) (node (lf 51132995510293) (lf 93464864358442) (lf 51132995510293) (lf 51132995510293)) (node (lf 13724936101522781798484) (lf 882795691481890852) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12282159251) (lf 981891931620196380) (lf 12282159251) (lf 12282159251)) (node (lf 31339772715033) (lf 12214501430) (lf 31339772715033) (lf 31339772715033)) (node (lf 139103322218715) (lf 107758515519556) (lf 139103322218715) (lf 139103322218715)) (node (lf 139105067180221) (lf 7453367404769078444074) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 778273) (lf 1135012670153392192) (lf 778273) (lf 778273)) (node (lf 680003) (lf 8265069192104676802624) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 1062970471157170268) (lf 6778560549) (lf 6778560549)) (node (lf 3178765) (lf 1062977062656868400) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208351879) (lf 3359055) (lf 990899676335702084) (lf 11208351879)) (node (lf 3825541159) (lf 9298167898639304491024) (lf 3825541159) (lf 3825541159)) (node (lf 999912930287337614) (lf 972858889748545556) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040943791) (lf 1098959680723943444) (lf 16040943791) (lf 16040943791))) (node (node (lf 44533509398541) (lf 3252619) (lf 44533509398541) (lf 44533509398541)) (node (lf 11289920813158002606098) (lf 8264979100320919928860) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9076798002144061571270) (lf 108864469516336) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023639) (lf 8707709969688055742500) (lf 2023639) (lf 2023639))) (node (node (lf 1946378259) (lf 1134999476013858856) (lf 1946378259) (lf 1946378259)) (node (lf 103916399648923) (lf 123158187999296) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827035) (lf 972886383981690950) (lf 1827035) (lf 1827035)) (node (lf 9445872510601273245884) (lf 118753161838640) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 8191210140627507527822) (lf 1008923975214694486) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1035945575865442498) (lf 9298140911126400680014) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 6912794663) (lf 747674509326467084) (lf 6912794663) (lf 6912794663)) (node (lf 3473693) (lf 882808885621522488) (lf 3473693) (lf 3473693)))) (node (node (node (lf 5033385995) (lf 3359063) (lf 945864778902536262) (lf 5033385995)) (node (lf 127554691580068) (lf 13825064984) (lf 127554691580068) (lf 127554691580068)) (node (lf 50033618231379) (lf 909832139095752740) (lf 50033618231379) (lf 50033618231379)) (node (lf 111225898279995991730552880) (lf 8707745989688981749780) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 5570453523) (lf 878287698908119056) (lf 5570453523) (lf 5570453523)) (node (lf 16443138213) (lf 105564391079976) (lf 16443138213) (lf 16443138213)) (node (lf 12691792317210438565912) (lf 972882534818578482) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 140753999134936) (lf 9002983975657512042532) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 15944730714125) (lf 14362894422) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723839311901) (lf 131956025983066) (lf 68723839311901) (lf 68723839311901)) (node (lf 843877) (lf 115461539381328) (lf 843877) (lf 843877)) (node (lf 2023663) (lf 972885277557686320) (lf 2023663) (lf 2023663))) (node (node (lf 15100813457) (lf 1008885487810838544) (lf 15100813457) (lf 15100813457)) (node (lf 663621) (lf 107764958093380) (lf 663621) (lf 663621)) (node (lf 16175145189) (lf 7969876222341210996748) (lf 16175145189) (lf 16175145189)) (node (lf 3211559) (lf 1044943972181000248) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 286725) (lf 3326251) (lf 118753162035256) (lf 286725)) (node (lf 352291) (lf 8043483056850111528976) (lf 352291) (lf 352291)) (node (lf 729169) (lf 666609717040283660) (lf 729169) (lf 729169)) (node (lf 7449976939) (lf 945832893065330700) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624254603) (lf 3211609) (lf 1098987168514834502) (lf 13624254603)) (node (lf 10994736881380318601250) (lf 16107044888) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 102158438020456222074355730) (lf 972867685841567780) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1153054011731837160) (lf 8117459186528457113620) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 12013723795) (lf 878297594512916496) (lf 12013723795) (lf 12013723795)) (node (lf 16443023509) (lf 123156577386536) (lf 16443023509) (lf 16443023509)) (node (lf 104576584825608357357961290) (lf 105015977410616) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8389615723) (lf 6936741474914936373286) (lf 8389615723) (lf 8389615723))) (node (node (lf 85835946946058649289785356) (lf 16107462768) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12953559197) (lf 6863008546213539004462) (lf 12953559197) (lf 12953559197)) (node (lf 942183) (lf 120959097602128) (lf 942183) (lf 942183)) (node (lf 9445859000902036996286) (lf 108857020432432) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1597579) (lf 3178809) (lf 7305793462074738245692) (lf 1597579)) (node (lf 30239724216359) (lf 123154966773776) (lf 30239724216359) (lf 30239724216359)) (node (lf 8634058124478159274122) (lf 972882532268441612) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930661) (lf 8117306064141126238228) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9731940485) (lf 3440993) (lf 8117540285406610391122) (lf 9731940485)) (node (lf 91277957943850287122169870) (lf 131948912214040) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 51132995624981) (lf 990896932522786854) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880243) (lf 8707908119275567382548) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182981046450943836164) (lf 117660831105048) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 93696104730989123407757334) (lf 105564793733166) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555816989) (lf 945860937725395004) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727732084845) (lf 1044926379995037734) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 103914386137229) (lf 864793393975787578) (lf 103914386137229) (lf 103914386137229)) (node (lf 96718788228421268288241712) (lf 1080963973643927606) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 8929278100447367282850) (lf 1098993765584724050) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17248821441) (lf 990907372917112880) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11074117765) (lf 3227973) (lf 8707854098070271393852) (lf 11074117765)) (node (lf 8486285992611741450374) (lf 8855364976076177129488) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 129757137633420) (lf 882810540257738772) (lf 129757137633420) (lf 129757137633420)) (node (lf 7584211051) (lf 1062930883168043028) (lf 7584211051) (lf 7584211051))) (node (node (lf 13892706443) (lf 3375473) (lf 13892706443) (lf 13892706443)) (node (lf 62125695688721) (lf 10469670940) (lf 62125695688721) (lf 62125695688721)) (node (lf 102762974726248130400518164) (lf 1044940128319766570) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16980549861) (lf 846766893926121508) (lf 16980549861) (lf 16980549861))) (node (node (lf 31337759301653) (lf 1135014318951071772) (lf 31337759301653) (lf 31337759301653)) (node (lf 1531963) (lf 138550679928886) (lf 1531963) (lf 1531963)) (node (lf 16980386013) (lf 990899676537126980) (lf 16980386013) (lf 16980386013)) (node (lf 141304224653501) (lf 9003056036550084984874) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 86441664369572614215221262) (lf 1008919577168183374) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1613893) (lf 8855446067257749012544) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 1099005860212703327) (lf 16443613413) (lf 16443613413)) (node (lf 3326221) (lf 9002857882564526833714) (lf 3326221) (lf 3326221)))) (node (node (node (lf 204807) (lf 3539279) (lf 8117513256112264724548) (lf 204807)) (node (lf 57727649128485) (lf 1080949679992307736) (lf 57727649128485) (lf 57727649128485)) (node (lf 7583965263) (lf 1098983322371915796) (lf 7583965263) (lf 7583965263)) (node (lf 1974385) (lf 7748479269057321205780) (lf 1974385) (lf 1974385))) (node (node (lf 87970662170764) (lf 3391869) (lf 87970662170764) (lf 87970662170764)) (node (lf 12550824083) (lf 8043708243428550230044) (lf 12550824083) (lf 12550824083)) (node (lf 1777753) (lf 115461539381296) (lf 1777753) (lf 1777753)) (node (lf 16577781943) (lf 8117450188125295378468) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537361555) (lf 12483584058) (lf 10537361555) (lf 10537361555)) (node (lf 138001260109995) (lf 123159127523406) (lf 138001260109995) (lf 138001260109995)) (node (lf 106389051217826615441096736) (lf 1044943972181205062) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 1007711) (lf 882808885621522480) (lf 1007711) (lf 1007711))) (node (node (lf 6509830173) (lf 1080983770423492698) (lf 6509830173) (lf 6509830173)) (node (lf 5436399685) (lf 1008923970718318676) (lf 5436399685) (lf 5436399685)) (node (lf 16040911047) (lf 990868890009862156) (lf 16040911047) (lf 16040911047)) (node (lf 3440927) (lf 1098981670956531768) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 155659) (lf 3522863) (lf 972892974139195448) (lf 155659)) (node (lf 1400995) (lf 6420223621556246741008) (lf 1400995) (lf 1400995)) (node (lf 1663051) (lf 105012756086796) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 1062926485121794060) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624500363) (lf 3473755) (lf 8707908146763358076998) (lf 13624500363)) (node (lf 129205167055019) (lf 1008901980485435416) (lf 129205167055019) (lf 129205167055019)) (node (lf 133605361344659) (lf 1062954526426628132) (lf 133605361344659) (lf 133605361344659)) (node (lf 140753663525096) (lf 945837291111841812) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 14161436819) (lf 107212048072720) (lf 14161436819) (lf 14161436819)) (node (lf 134152365310100) (lf 8855220874082240544808) (lf 134152365310100) (lf 134152365310100)) (node (lf 138003542139091) (lf 115461539381304) (lf 138003542139091) (lf 138003542139091)) (node (lf 8255135803) (lf 91264834207782) (lf 8255135803) (lf 8255135803))) (node (node (lf 85837127663780156267462668) (lf 878301994572759086) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1135012671898730652) (lf 9297978763947629002798) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1925349) (lf 129755190755408) (lf 1925349) (lf 1925349)) (node (lf 8657969249) (lf 1044943972181000240) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1089541) (lf 3391803) (lf 8707746011679214305340) (lf 1089541)) (node (lf 56628540137479) (lf 8855220860888101011472) (lf 56628540137479) (lf 56628540137479)) (node (lf 15906611403) (lf 1044912086343999500) (lf 15906611403) (lf 15906611403)) (node (lf 1639378441600868458) (lf 6936741465019331723284) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 1171471) (lf 3539297) (lf 9003002018643323879512) (lf 1171471)) (node (lf 131403384971431) (lf 1080983764853276696) (lf 131403384971431) (lf 131403384971431)) (node (lf 51133264076869) (lf 860285396771553322) (lf 51133264076869) (lf 51133264076869)) (node (lf 9224480056519836713138) (lf 747687701855387684) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 85771907383428) (lf 13087506460) (lf 85771907383428) (lf 85771907383428)) (node (lf 855784546461073558) (lf 119858445107246) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 68725987057749) (lf 1062954528037240892) (lf 68725987057749) (lf 68725987057749)) (node (lf 68727329366077) (lf 93463857463338) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6936696433977169445004) (lf 1008908582051905594) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115624304800) (lf 8265006138411358617658) (lf 106115624304800) (lf 106115624304800)) (node (lf 7047258181) (lf 1044957723592818776) (lf 7047258181) (lf 7047258181)) (node (lf 3252619) (lf 990910671452045360) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221798021) (lf 3162439) (lf 7969885260326791331908) (lf 13221798021)) (node (lf 26940786663461) (lf 1080943082922999824) (lf 26940786663461) (lf 26940786663461)) (node (lf 100949364644900102929432590) (lf 909832138022010900) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449927727) (lf 891794094777892884) (lf 7449927727) (lf 7449927727))) (node (node (lf 1187857) (lf 3506545) (lf 1187857) (lf 1187857)) (node (lf 62126769446929) (lf 131951865233436) (lf 62126769446929) (lf 62126769446929)) (node (lf 103367511432038939215052822) (lf 105015306240048) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2023543) (lf 990882084149461028) (lf 2023543) (lf 2023543))) (node (node (lf 3825410069) (lf 13087604776) (lf 3825410069) (lf 3825410069)) (node (lf 67623924949035) (lf 123157785346106) (lf 67623924949035) (lf 67623924949035)) (node (lf 1135030266232520860) (lf 1062957271447494724) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139104664395965) (lf 97861903990832) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1564833) (lf 1135020368882270286) (lf 1564833) (lf 1564833)) (node (lf 1630279) (lf 1008919572671791182) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 6936642381429482881036) (lf 16443547813) (lf 16443547813)) (node (lf 3293461) (lf 9002920932959310135346) (lf 3293461) (lf 3293461)))) (node (node (node (lf 335889) (lf 3195219) (lf 8560262135479863541828) (lf 335889)) (node (lf 3825606697) (lf 864783491727163416) (lf 3825606697) (lf 3825606697)) (node (lf 62127843434513) (lf 105014366699556) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129722695729) (lf 8707709960891962720276) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10738606220) (lf 3383707) (lf 10738606220) (lf 10738606220)) (node (lf 133603213631667) (lf 1134992876326518812) (lf 133603213631667) (lf 133603213631667)) (node (lf 6510288983) (lf 129755190755376) (lf 6510288983) (lf 6510288983)) (node (lf 16577798361) (lf 7969885242734605287460) (lf 16577798361) (lf 16577798361))) (node (node (lf 12550627475) (lf 12885450816) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150620029082) (lf 15033172052) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 141302345474265) (lf 111057050402890) (lf 141302345474265) (lf 141302345474265)) (node (lf 2105591) (lf 1044938474622779440) (lf 2105591) (lf 2105591))) (node (node (lf 4362346513) (lf 1135030262339436640) (lf 4362346513) (lf 4362346513)) (node (lf 5973352519) (lf 8265123247394833252438) (lf 5973352519) (lf 5973352519)) (node (lf 15503777959) (lf 801717704855011340) (lf 15503777959) (lf 15503777959)) (node (lf 3178789) (lf 972885277557686328) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204357) (lf 3326257) (lf 1044953867785797688) (lf 1204357)) (node (lf 1315106069458231330) (lf 95667175669776) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 12175328519691862294538) (lf 882782497342480396) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040943819) (lf 8707836057283482812428) (lf 16040943819) (lf 16040943819))) (node (node (lf 9887580933094851559428) (lf 3195229) (lf 990910671452045392) (lf 9887580933094851559428)) (node (lf 1053944578863022218) (lf 1008911876090232856) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1089990970752647314) (lf 105014500917286) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7852679219) (lf 1062930883168305172) (lf 7852679219) (lf 7852679219))) (node (node (lf 46731190509587) (lf 1135014318145765392) (lf 46731190509587) (lf 46731190509587)) (node (lf 31339772796967) (lf 8855301938875533361192) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029675210) (lf 120959097602104) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980598971) (lf 891803990382542886) (lf 16980598971) (lf 16980598971))) (node (node (lf 103914386186381) (lf 981891932828155950) (lf 103914386186381) (lf 103914386186381)) (node (lf 516151) (lf 8855364992568851546158) (lf 516151) (lf 516151)) (node (lf 1925351) (lf 972892981051457618) (lf 1925351) (lf 1925351)) (node (lf 17249050865) (lf 990902974870536240) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 565253) (lf 3375425) (lf 945859281344397372) (lf 565253)) (node (lf 100617059377319) (lf 8264979093723850162192) (lf 100617059377319) (lf 100617059377319)) (node (lf 14832672909) (lf 860277698713649172) (lf 14832672909) (lf 14832672909)) (node (lf 16175177963) (lf 846758097833033748) (lf 16175177963) (lf 16175177963))) (node (node (lf 5301723147) (lf 3342691) (lf 5301723147) (lf 5301723147)) (node (lf 1071961176664260750) (lf 7084306414808068325404) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48933972254741) (lf 891817740988891178) (lf 48933972254741) (lf 48933972254741)) (node (lf 1675407238955417700) (lf 8560036937906308562980) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 3691192343) (lf 927848736091652124) (lf 3691192343) (lf 3691192343)) (node (lf 9076653868811560468630) (lf 102266795671606) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12839492374438441861204) (lf 909834883244310596) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 114852675792889672121417788) (lf 891806189405798442) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8117414155484147122316) (lf 1008913531800387648) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 565315) (lf 927847081992372288) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 1098997064119607384) (lf 7315693605) (lf 7315693605)) (node (lf 3178761) (lf 1044956066809086000) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617368583) (lf 3244363) (lf 909834882237677636) (lf 2617368583)) (node (lf 31339370061863) (lf 8265123208911926280208) (lf 31339370061863) (lf 31339370061863)) (node (lf 131405532717199) (lf 945860935041040404) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194319) (lf 972858889278521364) (lf 16175194319) (lf 16175194319))) (node (node (lf 2214731789) (lf 3277173) (lf 2214731789) (lf 2214731789)) (node (lf 1466419) (lf 6863008536317934354460) (lf 1466419) (lf 1466419)) (node (lf 135804250415303) (lf 105015977410608) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986667575) (lf 846766895268331556) (lf 7986667575) (lf 7986667575))) (node (node (lf 5973155865) (lf 864783498371137576) (lf 5973155865) (lf 5973155865)) (node (lf 94905178124558541550600218) (lf 12885590080) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778327) (lf 108864469598278) (lf 778327) (lf 778327)) (node (lf 9445872513900345000124) (lf 107756703383600) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1237135) (lf 123158389325908) (lf 1237135) (lf 1237135)) (node (lf 127008023109831) (lf 8855401038958056620110) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274535) (lf 8117234002149041668108) (lf 7047274535) (lf 7047274535)) (node (lf 3522841) (lf 9003001997752602951730) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1006739467) (lf 3375445) (lf 8707908145663846449220) (lf 1006739467)) (node (lf 11342758052) (lf 12214255640) (lf 11342758052) (lf 11342758052)) (node (lf 62128917192721) (lf 882810541331480612) (lf 62128917192721) (lf 62128917192721)) (node (lf 111225898279995991999184944) (lf 7969876226739257507860) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 3422724115) (lf 3539327) (lf 3422724115) (lf 3422724115)) (node (lf 12685041813) (lf 95668786282536) (lf 12685041813) (lf 12685041813)) (node (lf 53332287332377) (lf 882810542271004722) (lf 53332287332377) (lf 53332287332377)) (node (lf 17248887001) (lf 8117513238520078680100) (lf 17248887001) (lf 17248887001))) (node (node (lf 14698373275) (lf 1335380) (lf 14698373275) (lf 14698373275)) (node (lf 35738222026781) (lf 123159664394326) (lf 35738222026781) (lf 35738222026781)) (node (lf 9445746397716005191840) (lf 1044946177043005514) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 2056439) (lf 909834881834975280) (lf 2056439) (lf 2056439))) (node (node (lf 12953329821) (lf 783705503086870544) (lf 12953329821) (lf 12953329821)) (node (lf 860231) (lf 8855446081551400173658) (lf 860231) (lf 860231)) (node (lf 16175145191) (lf 972854491232010252) (lf 16175145191) (lf 16175145191)) (node (lf 3309861) (lf 1098986069003108408) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204359) (lf 3277107) (lf 1062970465587003448) (lf 1204359)) (node (lf 11342749829) (lf 113259361976336) (lf 11342749829) (lf 11342749829)) (node (lf 13893197963) (lf 909832137485139980) (lf 13893197963) (lf 13893197963)) (node (lf 15772246187) (lf 7231862348601457147924) (lf 15772246187) (lf 15772246187))) (node (node (lf 86321394720907) (lf 3342685) (lf 1062970465587003472) (lf 86321394720907)) (node (lf 61026184060971) (lf 1008919572671741976) (lf 61026184060971) (lf 61026184060971)) (node (lf 64327403610195) (lf 882810541465698342) (lf 64327403610195) (lf 64327403610195)) (node (lf 16846332147) (lf 9002956945263654748180) (lf 16846332147) (lf 16846332147))) (node (node (lf 46731190509573) (lf 1597464) (lf 46731190509573) (lf 46731190509573)) (node (lf 65424767508503) (lf 8265123222106065813544) (lf 65424767508503) (lf 65424767508503)) (node (lf 9224371956382669815962) (lf 134153237332024) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846250171) (lf 882796791798988838) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506840682645) (lf 837769597188259894) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564855) (lf 9298023804341949300790) (lf 1564855) (lf 1564855)) (node (lf 1990891) (lf 1044950575089516626) (lf 1990891) (lf 1990891)) (node (lf 2105569) (lf 120952453726256) (lf 2105569) (lf 2105569)))) (node (node (node (lf 2483200005) (lf 3506497) (lf 1098981670956695612) (lf 2483200005)) (node (lf 127005875314855) (lf 927820693713305616) (lf 127005875314855) (lf 127005875314855)) (node (lf 120959836651660) (lf 105013292957716) (lf 120959836651660) (lf 120959836651660)) (node (lf 16980517101) (lf 945837291111579668) (lf 16980517101) (lf 16980517101))) (node (node (lf 9731956871) (lf 3260781) (lf 9731956871) (lf 9731956871)) (node (lf 26941189333009) (lf 100066027552796) (lf 26941189333009) (lf 26941189333009)) (node (lf 64327672045589) (lf 945860936517435434) (lf 64327672045589) (lf 64327672045589)) (node (lf 1675407238955302996) (lf 90165322580004) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 14429642899) (lf 1008895937198424092) (lf 14429642899) (lf 14429642899)) (node (lf 35737953443865) (lf 117659958689846) (lf 35737953443865) (lf 35737953443865)) (node (lf 123709890977949) (lf 945863686705791044) (lf 123709890977949) (lf 123709890977949)) (node (lf 139105067049149) (lf 882798990822244394) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 221207) (lf 113262784577614) (lf 221207) (lf 221207)) (node (lf 1614019) (lf 8855365002464456196160) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 1098999268176199772) (lf 15906709733) (lf 15906709733)) (node (lf 3195149) (lf 1099005860212703280) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13355835527) (lf 3408207) (lf 1044942872669454404) (lf 13355835527)) (node (lf 57728185999399) (lf 9298239956233342550032) (lf 57728185999399) (lf 57728185999399)) (node (lf 1071978770998050958) (lf 990896931314827284) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040911055) (lf 7231970434992514236436) (lf 16040911055) (lf 16040911055))) (node (node (lf 3288604689) (lf 3449251) (lf 3288604689) (lf 3288604689)) (node (lf 11289920815357025861650) (lf 864776895999770652) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8191327264458147414166) (lf 111063492804656) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023607) (lf 7305793448880598712356) (lf 2023607) (lf 2023607))) (node (node (lf 1946378251) (lf 11678277678) (lf 1946378251) (lf 1946378251)) (node (lf 138001394393267) (lf 131954281152576) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827031) (lf 972886377539240006) (lf 1827031) (lf 1827031)) (node (lf 1056887) (lf 120952453529648) (lf 1056887) (lf 1056887))) (node (node (lf 1318945) (lf 1008923977362178134) (lf 1318945) (lf 1318945)) (node (lf 963883583311200390) (lf 8855446074954330406990) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040927463) (lf 765688907835981836) (lf 16040927463) (lf 16040927463)) (node (lf 3490077) (lf 945859281344233528) (lf 3490077) (lf 3490077)))) (node (node (node (lf 5033517067) (lf 3408215) (lf 972886377069412422) (lf 5033517067)) (node (lf 15570641062) (lf 688152) (lf 15570641062) (lf 15570641062)) (node (lf 102158438020456222141603906) (lf 105014366961700) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 111225898279994892218925104) (lf 9002893894868871446548) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 10134659219) (lf 756694357259911184) (lf 10134659219) (lf 10134659219)) (node (lf 16443138197) (lf 113260972589096) (lf 16443138197) (lf 16443138197)) (node (lf 15101272279) (lf 972875382422962226) (lf 15101272279) (lf 15101272279)) (node (lf 135256306680024) (lf 8560280132286187012132) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 33537050976269) (lf 14631067738) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953559227) (lf 138553095848026) (lf 12953559227) (lf 12953559227)) (node (lf 876645) (lf 115455096930384) (lf 876645) (lf 876645)) (node (lf 2023647) (lf 990899676335603760) (lf 2023647) (lf 2023647))) (node (node (lf 15101075617) (lf 1080943082922508304) (lf 15101075617) (lf 15101075617)) (node (lf 7047159877) (lf 115461539487826) (lf 7047159877) (lf 7047159877)) (node (lf 15638241449) (lf 8707745985290935238668) (lf 15638241449) (lf 15638241449)) (node (lf 3162411) (lf 1062958370958917688) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 90119) (lf 3359023) (lf 127550328799288) (lf 90119)) (node (lf 417827) (lf 8264843985735028801552) (lf 417827) (lf 417827)) (node (lf 860241) (lf 860277698176778252) (lf 860241) (lf 860241)) (node (lf 7315742795) (lf 972854491232206860) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476787339) (lf 3277145) (lf 8560262136579375169606) (lf 11476787339)) (node (lf 10994736874783047434250) (lf 16912449560) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 133605361377491) (lf 990896932388569124) (lf 133605361377491) (lf 133605361377491)) (node (lf 132507124990184) (lf 8560181044298291658772) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 14161207443) (lf 878301992559493136) (lf 14161207443) (lf 14161207443)) (node (lf 103366039732372) (lf 131952670539816) (lf 103366039732372) (lf 103366039732372)) (node (lf 104576584825608357357961242) (lf 107764957872184) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615707) (lf 91263223595046) (lf 8389615707) (lf 8389615707))) (node (node (lf 85837127537679366701088780) (lf 16107044931) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 16980123837) (lf 7084369475098456277038) (lf 16980123837) (lf 16980123837)) (node (lf 942187) (lf 120952655151184) (lf 942187) (lf 942187)) (node (lf 8658067569) (lf 945864778902454320) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1335443) (lf 3211577) (lf 882808886426894396) (lf 1335443)) (node (lf 25841275035655) (lf 131951059927056) (lf 25841275035655) (lf 25841275035655)) (node (lf 14832722117) (lf 972854491702034444) (lf 14832722117) (lf 14832722117)) (node (lf 13429788193594314408036) (lf 8707601874500905631764) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10537279629) (lf 3473761) (lf 9002984000946279481426) (lf 10537279629)) (node (lf 91277957943850287122137102) (lf 138546787287064) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327135158341) (lf 1062954526560845862) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846315731) (lf 9003056024455457079316) (lf 16846315731) (lf 16846315731))) (node (node (lf 10182981046451145187332) (lf 123156241842200) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 93696104730988573316399126) (lf 113261375242286) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 68725718605909) (lf 945859282216828988) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727732019261) (lf 8560262118987189125158) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 121506572181645) (lf 102265520816186) (lf 121506572181645) (lf 121506572181645)) (node (lf 96718788228421268288241696) (lf 8265123229802647207990) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1876069) (lf 990910678095855704) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 1044950569250865200) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221601413) (lf 3260741) (lf 8707908141265799938108) (lf 13221601413)) (node (lf 8486322021408760414342) (lf 9298086833846011674640) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1695823) (lf 882786897200971796) (lf 1695823) (lf 1695823)) (node (lf 7584211047) (lf 1098959680723877908) (lf 7584211047) (lf 7584211047))) (node (node (lf 11745222791) (lf 3441009) (lf 11745222791) (lf 11745222791)) (node (lf 35737416572945) (lf 117658213859356) (lf 35737416572945) (lf 35737416572945)) (node (lf 1761367) (lf 1044928579018416170) (lf 1761367) (lf 1761367)) (node (lf 2072821) (lf 882795691481956388) (lf 2072821) (lf 2072821))) (node (node (lf 48929945346069) (lf 11274616867) (lf 48929945346069) (lf 48929945346069)) (node (lf 33539064487979) (lf 105565599039546) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101304989) (lf 1044942878508122180) (lf 15101304989) (lf 15101304989)) (node (lf 141304224522429) (lf 97860293378096) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1319067) (lf 1008919579315667022) (lf 1319067) (lf 1319067)) (node (lf 5704818693) (lf 9298167925027583557696) (lf 5704818693) (lf 5704818693)) (node (lf 15906676933) (lf 1099008064269221996) (lf 15906676933) (lf 15906676933)) (node (lf 3457297) (lf 882803388868755506) (lf 3457297) (lf 3457297)))) (node (node (node (lf 204805) (lf 3211601) (lf 8707809066472044118084) (lf 204805)) (node (lf 3825541157) (lf 11274616856) (lf 3825541157) (lf 3825541157)) (node (lf 5436465169) (lf 1098959680724262932) (lf 5436465169) (lf 5436465169)) (node (lf 62129856946225) (lf 7969840197942238478356) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 9731948684) (lf 3416479) (lf 9731948684) (lf 9731948684)) (node (lf 16308986035) (lf 8265069172313467502620) (lf 16308986035) (lf 16308986035)) (node (lf 53332287348821) (lf 118760074313776) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577650871) (lf 8707745998485074772004) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537361547) (lf 13087752250) (lf 10537361547) (lf 10537361547)) (node (lf 138001260044443) (lf 131955220676686) (lf 138001260044443) (lf 138001260044443)) (node (lf 106390194929471084095537184) (lf 1062958376529264710) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 974959) (lf 103359462211632) (lf 974959) (lf 974959))) (node (node (lf 2214797329) (lf 1135026965952036954) (lf 2214797329) (lf 2214797329)) (node (lf 5973270597) (lf 1008926169741606996) (lf 5973270597) (lf 5973270597)) (node (lf 16040911015) (lf 1044912086343614476) (lf 16040911015) (lf 16040911015)) (node (lf 3473695) (lf 891820483057057848) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211569) (lf 990907372917112888) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 7084306408210998558736) (lf 1466531) (lf 1466531)) (node (lf 12175328519692063694914) (lf 860285394758287372) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846266603) (lf 1098955282677628940) (lf 16846266603) (lf 16846266603))) (node (node (lf 7453250302387237781643) (lf 3490139) (lf 9003056051943247773766) (lf 7453250302387237781643)) (node (lf 837765199679471754) (lf 1080959575597105176) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1089990970954113218) (lf 1098983323445657636) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1990771) (lf 972858889278717972) (lf 1990771) (lf 1990771))) (node (node (lf 7748434236364146507923) (lf 1008895936393117712) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098981675118133396) (lf 7084387486198430908456) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 121510733439131) (lf 115455096930360) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599027) (lf 1044926379994775590) (lf 16980599027) (lf 16980599027))) (node (node (lf 85837127663781805736230924) (lf 927848737299611694) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564735) (lf 9297996778346138517550) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 129749620613200) (lf 1990885) (lf 1990885)) (node (lf 8657969217) (lf 1062958370958917680) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 106501) (lf 3506491) (lf 891816085681651772) (lf 106501)) (node (lf 88859811120685952419553314) (lf 819734302656217104) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 14832722061) (lf 1062954524816015372) (lf 14832722061) (lf 14832722061)) (node (lf 1639378441399517284) (lf 8560054943508725055508) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1140973579) (lf 3162467) (lf 8707908156658962727000) (lf 1140973579)) (node (lf 131403384971407) (lf 1080987063388209176) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327672078421) (lf 105014769418282) (lf 64327672078421) (lf 64327672078421)) (node (lf 2007157) (lf 6936723459416915230756) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 819744752848519196) (lf 1237015) (lf 1237015)) (node (lf 1107989974220161190) (lf 123156980039726) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 53332555767837) (lf 1098983325056270396) (lf 53332555767837) (lf 53332555767837)) (node (lf 68727329235005) (lf 1044928579018031146) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 8117288054694580748428) (lf 1080966176089964602) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 140750441922748) (lf 8265069188806141919290) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047258149) (lf 1062968272133914712) (lf 7047258149) (lf 7047258149)) (node (lf 3285391) (lf 1044953867785797680) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1105927) (lf 3375433) (lf 8560181070686570725444) (lf 1105927)) (node (lf 31338833174565) (lf 1134986279256752144) (lf 31338833174565) (lf 31338833174565)) (node (lf 100949364644899552838074382) (lf 909808494965243924) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449731119) (lf 909808493555810324) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140973581) (lf 3539313) (lf 1140973581) (lf 1140973581)) (node (lf 11215908654132681310224) (lf 138548935098396) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 119311441748167) (lf 12818251824) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986896983) (lf 1044925280483213348) (lf 7986896983) (lf 7986896983))) (node (node (lf 5972893717) (lf 783718705078321192) (lf 5972893717) (lf 5972893717)) (node (lf 94902964506261946789871642) (lf 131953878499386) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1826911) (lf 1098986074036666436) (lf 1826911) (lf 1826911)) (node (lf 139104127525053) (lf 1062947375842476080) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1269911) (lf 117660831105108) (lf 1269911) (lf 1269911)) (node (lf 5839118407) (lf 1080977167783460942) (lf 5839118407) (lf 5839118407)) (node (lf 15369543845) (lf 7231790286609372577804) (lf 15369543845) (lf 15369543845)) (node (lf 3326229) (lf 972875381953134642) (lf 3326229) (lf 3326229)))) (node (node (node (lf 335897) (lf 3227987) (lf 8707836088069808390212) (lf 335897)) (node (lf 7046832169) (lf 92364614205464) (lf 7046832169) (lf 7046832169)) (node (lf 7584096337) (lf 860285396368900132) (lf 7584096337) (lf 7584096337)) (node (lf 62129722499121) (lf 7305793440084505690132) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1204243) (lf 3408255) (lf 1204243) (lf 1204243)) (node (lf 133603213598867) (lf 8265123215508996046876) (lf 133603213598867) (lf 133603213598867)) (node (lf 53332287348761) (lf 134153237332016) (lf 53332287348761) (lf 53332287348761)) (node (lf 17248985321) (lf 972867685371740196) (lf 17248985321) (lf 17248985321))) (node (node (lf 14698111123) (lf 13087801408) (lf 14698111123) (lf 14698111123)) (node (lf 9224227824150619963546) (lf 16107044948) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709890961569) (lf 972888583004946506) (lf 123709890961569) (lf 123709890961569)) (node (lf 2105583) (lf 1062952873400696880) (lf 2105583) (lf 2105583))) (node (node (lf 6509830161) (lf 1135030264486920288) (lf 6509830161) (lf 6509830161)) (node (lf 7047094343) (lf 8855419057754612645974) (lf 7047094343) (lf 7047094343)) (node (lf 1908841) (lf 9002812825677532119052) (lf 1908841) (lf 1908841)) (node (lf 3195173) (lf 990899676335603768) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335429) (lf 3162419) (lf 1062968266563715128) (lf 1335429)) (node (lf 10773348921001831055364) (lf 100065222246416) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 99740291233317385788735498) (lf 882810539720867852) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943787) (lf 9003001976861882023948) (lf 16040943787) (lf 16040943787))) (node (node (lf 1206973497100812292) (lf 3244381) (lf 1044953867785797712) (lf 1206973497100812292)) (node (lf 8633913991695749628042) (lf 1080969471201902616) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8929206034056095482002) (lf 860285396503117862) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986896947) (lf 1098959680724140052) (lf 7986896947) (lf 7986896947))) (node (node (lf 15944596496389) (lf 286744) (lf 15944596496389) (lf 15944596496389)) (node (lf 31339772796951) (lf 9298023796645367906344) (lf 31339772796951) (lf 31339772796951)) (node (lf 8191345281055680184474) (lf 120952655151160) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315739) (lf 91264834273318) (lf 16846315739) (lf 16846315739))) (node (node (lf 121506572230797) (lf 1008913530592428078) (lf 121506572230797) (lf 121506572230797)) (node (lf 516143) (lf 7084387493895012302902) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 972892974609006674) (lf 1990887) (lf 1990887)) (node (lf 17249050849) (lf 1044946171204288560) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1409392645) (lf 3408193) (lf 990895278289190972) (lf 1409392645)) (node (lf 96218610196615) (lf 864770298930003984) (lf 96218610196615) (lf 96218610196615)) (node (lf 15906414733) (lf 738671709124853780) (lf 15906414733) (lf 15906414733)) (node (lf 16980484331) (lf 882786895388868628) (lf 16980484331) (lf 16980484331))) (node (node (lf 5301723143) (lf 3211625) (lf 5301723143) (lf 5301723143)) (node (lf 1071961176664227982) (lf 8264898035527627112476) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327403610133) (lf 909832139498405930) (lf 64327403610133) (lf 64327403610133)) (node (lf 1675407238955417684) (lf 90163711967268) (lf 1675407238955417684) (lf 1675407238955417684))) (node (node (lf 5838675991) (lf 89620667334684) (lf 5838675991) (lf 5838675991)) (node (lf 35737953558569) (lf 105565330604086) (lf 35737953558569) (lf 35737953558569)) (node (lf 12839366271999406669852) (lf 107757508788287) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 139105067245805) (lf 93463857528874) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 8117414157133615890572) (lf 1080969474624847936) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 581699) (lf 7896134310629814681664) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 1044956072647655516) (lf 7852564549) (lf 7852564549)) (node (lf 3211529) (lf 1062970465587003440) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617434119) (lf 3260747) (lf 945863679390908484) (lf 2617434119)) (node (lf 3288670247) (lf 9298140877041540218896) (lf 3288670247) (lf 3288670247)) (node (lf 131405532684431) (lf 945837291984273428) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194287) (lf 1044916484390191124) (lf 16175194287) (lf 16175194287))) (node (node (lf 3288473613) (lf 3309941) (lf 3288473613) (lf 3288473613)) (node (lf 11289668611578869858322) (lf 8855256896282189807644) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 119311441649815) (lf 107764957872176) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023667) (lf 7969840206738331500580) (lf 2023667) (lf 2023667))) (node (node (lf 84628054252200188107210772) (lf 927848736896958504) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 94905178124557991190806554) (lf 117660629778496) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 778319) (lf 108858027147334) (lf 778319) (lf 778319)) (node (lf 9445872513899808129212) (lf 108856349229104) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1564823) (lf 138551552344148) (lf 1564823) (lf 1564823)) (node (lf 118211393151111) (lf 9298122896727891165262) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449927719) (lf 9002677717688710758412) (lf 7449927719) (lf 7449927719)) (node (lf 3375389) (lf 9003056040948131495986) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2885787659) (lf 3391829) (lf 9003056050843736145988) (lf 2885787659)) (node (lf 127554691580068) (lf 12482723864) (lf 127554691580068) (lf 127554691580068)) (node (lf 12396716473473078771728) (lf 882795693293994020) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 111225344864161882050265136) (lf 8117450179329202356244) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 5570207763) (lf 123158389325859) (lf 5570207763) (lf 5570207763)) (node (lf 16443220147) (lf 100066832859176) (lf 16443220147) (lf 16443220147)) (node (lf 5973385241) (lf 97862910869554) (lf 5973385241) (lf 5973385241)) (node (lf 1153056760913527000) (lf 9002956954059747770404) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 8043618171440365453450) (lf 1597524) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723839311931) (lf 131955757547606) (lf 68723839311931) (lf 68723839311931)) (node (lf 1153045214564941984) (lf 1044946171204460618) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2056431) (lf 107757508788272) (lf 2056431) (lf 2056431))) (node (node (lf 15100813469) (lf 864770297587499024) (lf 15100813469) (lf 15100813469)) (node (lf 5973352517) (lf 9298167939321234718810) (lf 5973352517) (lf 5973352517)) (node (lf 132506789404841) (lf 846753701128798220) (lf 132506789404841) (lf 132506789404841)) (node (lf 3326245) (lf 108857020432440) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1335431) (lf 3309875) (lf 1098999263142838328) (lf 1335431)) (node (lf 15369314469) (lf 9664364560) (lf 15369314469) (lf 15369314469)) (node (lf 15772377291) (lf 105012756348940) (lf 15772377291) (lf 15772377291)) (node (lf 9224444023324234301610) (lf 738671708118220820) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731940491) (lf 3318163) (lf 1098999263142838352) (lf 9731940491)) (node (lf 25841409253391) (lf 1080977167783411736) (lf 25841409253391) (lf 25841409253391)) (node (lf 48933972369429) (lf 882796792805621798) (lf 48933972369429) (lf 48933972369429)) (node (lf 16443662547) (lf 8117540251321749930004) (lf 16443662547) (lf 16443662547))) (node (node (lf 10182728842672787832836) (lf 107215269134360) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 65424633258023) (lf 8855446054063609479208) (lf 65424633258023) (lf 65424633258023)) (node (lf 1810525) (lf 882810542942093372) (lf 1810525) (lf 1810525)) (node (lf 16846119099) (lf 7969876236634862157862) (lf 16846119099) (lf 16846119099))) (node (node (lf 103914654638221) (lf 864791194952532022) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564847) (lf 7896134305132256542774) (lf 1564847) (lf 1564847)) (node (lf 1925315) (lf 1044950569250971730) (lf 1925315) (lf 1925315)) (node (lf 2105537) (lf 127550328799280) (lf 2105537) (lf 2105537)))) (node (node (node (lf 4630683653) (lf 3522881) (lf 8707809062073997606972) (lf 4630683653)) (node (lf 100617059360903) (lf 7896134284241535614992) (lf 100617059360903) (lf 100617059360903)) (node (lf 129755929673868) (lf 860285395295158292) (lf 129755929673868) (lf 129755929673868)) (node (lf 16980484325) (lf 972858889278455828) (lf 16980484325) (lf 16980484325))) (node (node (lf 11745239183) (lf 3309933) (lf 11745239183) (lf 11745239183)) (node (lf 62125695688745) (lf 102265050841116) (lf 62125695688745) (lf 62125695688745)) (node (lf 64327135043605) (lf 972882534281707562) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549875) (lf 972867685371478052) (lf 16980549875) (lf 16980549875))) (node (node (lf 12282159239) (lf 1008913529384468508) (lf 12282159239) (lf 12282159239)) (node (lf 1405158271937331240) (lf 119858981978166) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 16980353243) (lf 945863680263340100) (lf 16980353243) (lf 16980353243)) (node (lf 141304224719085) (lf 891806190077001770) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 221199) (lf 963883580894396494) (lf 221199) (lf 221199)) (node (lf 1630403) (lf 963875879145603136) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 1098999263142862940) (lf 16443580645) (lf 16443580645)) (node (lf 3244301) (lf 1099008059235991600) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208417415) (lf 3440975) (lf 1062957271447371844) (lf 11208417415)) (node (lf 7046766631) (lf 10469212184) (lf 7046766631) (lf 7046766631)) (node (lf 1071978770998018190) (lf 990873288258060308) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040911023) (lf 7305757411287486660628) (lf 16040911023) (lf 16040911023))) (node (node (lf 5436219409) (lf 3187075) (lf 5436219409) (lf 5436219409)) (node (lf 12550856883) (lf 8265006121918684200988) (lf 12550856883) (lf 12550856883)) (node (lf 9076798002144061571222) (lf 5369225264) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880279) (lf 882795692287361060) (lf 16577880279) (lf 16577880279))) (node (node (lf 3959660571) (lf 13087653934) (lf 3959660571) (lf 3959660571)) (node (lf 103916399583387) (lf 138551351017536) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827023) (lf 1004421477447696454) (lf 1827023) (lf 1827023)) (node (lf 1056879) (lf 127550328602672) (lf 1056879) (lf 1056879))) (node (node (lf 2214830105) (lf 1135024766928781398) (lf 2214830105) (lf 2214830105)) (node (lf 1035941177349128326) (lf 9298167932724164952142) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577798375) (lf 76969572433932) (lf 16577798375) (lf 16577798375)) (node (lf 3522845) (lf 972880879511109688) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9597722763) (lf 3424599) (lf 990900775847329862) (lf 9597722763)) (node (lf 15570641060) (lf 14362001432) (lf 15570641060) (lf 15570641060)) (node (lf 102157552558725185994768402) (lf 90166329475108) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 132507192107241) (lf 891794095449096212) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10403094675) (lf 878294295977984016) (lf 10403094675) (lf 10403094675)) (node (lf 12684927125) (lf 11274977320) (lf 12684927125) (lf 12684927125)) (node (lf 15034163414) (lf 990896933328093234) (lf 15034163414) (lf 15034163414)) (node (lf 140753999036632) (lf 9003001990056021557284) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 51129237020685) (lf 14631329882) (lf 51129237020685) (lf 51129237020685)) (node (lf 12685107357) (lf 131956428636256) (lf 12685107357) (lf 12685107357)) (node (lf 942181) (lf 118760074313808) (lf 942181) (lf 942181)) (node (lf 2023615) (lf 1044942872669356080) (lf 2023615) (lf 2023615))) (node (node (lf 1008911880453062800) (lf 85771570872336) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 729157) (lf 118760074371160) (lf 729157) (lf 729157)) (node (lf 16175145129) (lf 9002893890470824935436) (lf 16175145129) (lf 16175145129)) (node (lf 3195179) (lf 1098987168514752568) (lf 3195179) (lf 3195179)))))))
set_option maxRecDepth 524288 in
private def p30963 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ee644f87b8a2f30efc2f083dea2ef082c2f18242a2eb02c4153436f87360dba8b9c39b0e2a0dba8b8c61d011a0a5215bc39f056d45be1cc81f5075945b6159916b8cbe196c2d25087840a01dc14447a58f4a41b41fa904c8f4b10041f5908687671e941d951699c66053c7ad51678eea1dac37f5165807645828b1c20500fa0a228b0c5b30791212644f8848a2bf03dc01e84ab21ee43bc09147cd913e1f328aec8d10d711eb61da817f21fa1eb442587cf90661f3a8adc04d04411c862ca85970e4143062f690c0a2b316f42f1910888bb1564060845ca2af1e942bb51558f4a07f41d85153817e03a21c4c38922a31e641d8514f8f160e9a8a6c5510f1a11d42b4514b80ee44aa79dc5b11e7545262da8609040a01dc8818287228f43443f6514581da1f228a1d1090f261e128a0c1fb220115e63d28578a27f3d541338ebaa27b05540a78e4a902f01f414340ed91be205a073c0ed0396039a515c2bf059228aa2bcc55903fa15e289dc0c101c944e689c85b90b6a41e289ccee70b623ba2758c26304ae3ac289bcebb04a23c2a24bc10d092d0c8e1ca8322a26b170c11048bb872222ea899c5c322630114110512389122f2a890c55d028200ac0b281da900f23b4403511d839a076407251178aa215a40c391139146443647387d8a2131c4438785a4a20b07e4880c0bf01d5435e75e82511e1908861048220848b082c12250c18416430280cc3990f3e0eca809c399076514260b08508a01b192c15f867a9f83157c06590d69cab20f4454c8ab115122ee0f883aa90a7010c86c802a8f6f1c340b183528f630e6c38e86510f0906de2ad839b0e3e1e120dac1b5038e06da3d6c4bf01ea049210cc5af04311ea63f788e10f6d108e32b86888437169c80990150b8617047658fed0402010410d9013202a16fc80c87f50f6221243d68fdf1caa3f0434a87ed0f52214c40b85c11fda170c2de9017076a3b2c02082010b4e164c2c8858f0b1a0f248908423094e44348069001092a181c2808415001a01f416e8f39068a0a523d6c7f50f6221243f887ad1176404c80a85c11fda0ed42e18ecb008216fc80c85bd202e169c39683c90c5e443430390009cab404c80a85c11fda16fc1da901921fa0bd472a5013a23a3b2c1359117221240042d391110b8e405c30382170fe21eb445d9013220218a2809d11d1d9609ac88b85a72222171c80b82170fe21eb43df91092002444c80c872b2026448c03c91048e0308043f682188dfb1c043b686fca22f00d401991171fd9442688990190b4e44247f685cf0b8e3b2c80b826b084e404c802872b0cd6085c316912fa2321fc2886c4bf0972129c72a9013201a040c886512d8e5618ba895c02f01b2025a886c5910b1e129c88651298b1222e446f88aea24f19b431551258e5612f435d5123886a37d210ac2010429440e1009102a2430ed487e83c91caa129c081900ca23f1824315511d8b9e444288dc0ab0322066c0ed511991b622ea88bc5cf1d95445639686baa227172c888cfed22130fe480247af8f5e235435d44d98dce050c198442389b2400421188450f5a1efc0428df5222601cc884809689b3444c2d384d910921ec43fa91112226136442187a910a60ed42c58073004a006c1f48ff907be111c209860b1e72020c6fa88450f5a1efc0399105a20a025a889c0411d96170c80283f9202913661da85a70b1601cc012801b09b240642e285bf0b9a405c80a8ecb0c0e0fa47fc83df088e104c42987a90fda22e410b85f10c5513661da85a7079243f425c84a71caa404c80684d91ff20f9480244d9804a163c011849502e6124c2c5801b0026344468983df09b203140ed819d0259444680a85c31d96443e100821a88470ed42d3858f004a008c0428df500760f242118ff907d240542df90190972129c809910da01a142c24a44238b1e162c012802300360f7c2119005092a0fe48069015094e16fc80c510b90a6237c4215109810a441e6fa9105a00a036c7ad51038072086a880c66d1eb543fe42988df0fd943f62db803f097e0f2287dc6810cfe1e1287cc4ab01ee049287bc5b9043543d6373814309bd43ce0f281c50ace1f8447688a0a1e30494877c7f30f97230c3e550ed838a222c47387e2a1d7214c46f87baa1d31ba43778784a1cf195434450e58396072415b877b0665438e32b82b6a1c31c4c28c50df810602aa346c5590af118c637686f50f0918b6318857d0c591a1e343876f0d194376303862ea1b70c041798e48a1b303fc07e81daa1af198422e42b5873e0ad23adc55f0cc211823acc7590ed61d6a864c55f08b91ff686487fca1ab1da433d88eb11da2312869c8df10a521363d4884ca1a3237c3fe4005800a000430482869e771cb431748b78c12181c79d48718f5e21c23d5c7ab116d20763d7881ca19f215446d886e8ff71fec4708818a19b18bc865c8532193237c45c481b85f238ea158c39f05611fe646f87f887970ef41e548019036236c40050c7914e1f1e46587c6828304f40a0802aa18b04fc09d802a87630e641d850c38d1216f434550c180c6091a85fc55b083211721d4c39107514086338866f204142f60e481cf036542ee10580210b32092285cc1cb03a206ca85bc4b90942404210bc201042d42d685a866f0cd63db285acf6f0ce2411a859c05b00be076a858c1f1074d) (ReplayFast.packedGroup 6 0x1f7e3ef88e8a3db07ec8f5c0c101d51f1e0c587c701c147a61498370a3cf45642b451e58bc609122a4c1f70a9215da8f1c5450aed453e0fb914ea3c305ac28d40e583a203928efc4190a3547762da91dba38a4766897862ea39f07948e751d7814e07cc89d408f883a023a3afc1750e3e146a33ec119031119de33e875f0ced47563c783a8a3a702fc15a51d18f220ea28e7d14d239b444c0c5516d817e45b28e5c8c90cf5472632483cf0899233e41f88cea38f07ec2bb51a1a2ea15aa8ccc16123231c1c8c1c47b0a0d45d645488cca2db195c15a47db8cc20ad23e3c7c70fb545864388846a2bf1c1c28351598e6a455e46a88a287670e641d9514f8a8e15da402c8050fd144de0fa9012a25b071445a45098e0e1422892c7890a62159a88dc4a71c6d445e32b82b2a1ef20c445650f38122039a872c7330b621cd23ecc1e50fb1436e1079182a163010c88d4eb18aa243ca515c39f22d923d60f2911691e73a648c848f19d6244da477c5b1224923b62d8912c8ab7156c8d048e78aa64662472c39722e923861658a2a91bf15648ab48dd8416456246dc391229d232e100915e91570ed48b047ad807e1eb240bc60b102d14262a98508913f0734872488f807a43da10cc20104310b5e17f90da840f081c16b42138402084a1d5c39107550a961cb82a4850b08141424289840a0a22143c205050d105e1dc84168ad315442b44325872a0c92119c203046508be101822e8463080c11842a7872e0a9a209c3b908250c9e1ca832686430e54190435187260d42154c39705510a8e1cb82a285bb081c16e42d9840e0b62420c39121610e9e1c883a6874b0e441d243c9876a0f22240c3bb09010f4e1db83d288fb0eec23e44858776121223fc3bb08fd112e2ab844a8a0b154c28247e590821f9241fc841107d20c64208830901b210440647d590821f520e2c8ab03891f7645587dc90c722ac43148339156223a007c833001d205641988148fef20cc3fb47c590661f1244dc89f113521a644f88688f87227c3e148c991962322430c8cb10c12026465880890f3237443c487f91ba21fa428c8dd10a1235647388e49117239c445487791ce21da416c8e7105922c647688b08f6723b43d9488991da222243dc8ed10f5216e476885a905723b441548c39186235244cc8c31131221e46188869053230c414489791b6225a42ac8db10a9204646d88108f7f236c3df488591c22212433c8e110cd209e4708826901f238440747eb91be1faa3d3c8df0f4d21ae46f886a8ed323d43b448eb91de1da245ac8f30ed122ce4788768916323ac3b4458991661622457c8b10b111fae45785888fd322d42c441c58fd207123f3c7e703891f963f581c48fc31f940e247b38fc20712007c7b3001d1e9e3d3800e86af0e4c1ab434f87260d3a1a9c39306a50d561c983548a0f154c28344cb8aaa132a264c555099113362aa84cc889f155c227444d8aae1132208c3b9082110561dc8414881f0ee420744838776120a2b3c5510acd158e2a885628acb15442b251af83e246ba8d4c2732351465e1cd9196a1c3156c87043b383fa0eca8c3c20d230d45f61cd917ca30b0f0c8c2514d83de453245dc7911175458e3059162892f1aac24b50fd876a43f28e2c5b522051ede1c987b6a1c70e7c87151c38b820f2a159c39f05650ae61cf82b888c3157c230428f841a0a3a149c20d05250a4610682908a2b156c28a44258782109222dc55f08b511662af845888bf157c22f432f873a0cba199c39d06650cd61ce8334891f0f0c247437187360dc21b5c39b06d50da61cd8368848f082c12342438416090a124c20b04910a56106829489230f0c2484241841609021f0c3bf07c1138e2ae84e289c3157427044df8aba137a196c39d06590cc61ce833085e3083c1784297841a0a5a1f1c3bf07c50f7e1df83de87b70efc1ed43dd877e0f7224ac3c30929136e2ae84da89bb157426e43af87320eba1d6c399075915d62ac85748a3b156c28e45198ab6146228bc55b0a2d146e2ad851a8ae715642b945718ab215c22bbc5590aed47062e49130a2e308348b8438983ea0e2287ac55d21e913661ce84d8a37f195c34551bd81d6016c12247d98aa2159c45188e70fb20e4c0af90f3031602b404880e2a377055c45287d391ba1f4a3f1c7e30389220645588809043237441051b98d7246de42488d6a36b07d41d846398f9a235a319c6330c7216928d9c20f0e2a1c3c17851b1818e030c01540218b32008412251af8aa21e442b351ad8f2213d429781192326444c8d34e999d32127425b84b31ce53a6674c84ab094e39d274cce99097e418a2a1c7130a861d52249c3c3092546ae1cf80bf21c546a610485e3226a004412351a783c60dd48d2c15f0311468e2559064a34305cc05d81daa33f07948cec8ad03121f7e42087dea31307c48c4519b94160b34583519982c61c3423d8506a32f1c541b5456b8aa215aa8cac6530ca216928c9c55103ca14bc2b3515b8b9e456a8c8ce7d20e2127c834518f9d4641cc25490a8a31b1db43ba875089271aac249518b9f06391c2548faa8927043424951898aa21e442b38e550751461e1e0861d0b490db61cd836c900b20cc4025185820612528c1c2f100560a2c0b8836ea30317ac2f3878485b7081c16d517f8786040c249517d8e2a0db28bdc3c30925)) (q (ReplayFast.packedGroup 6 0x20148b1533b992a4ce61fa8d30a66f0e6c1ce839f18130a44604828ea66b4cd42d785ad18e94cd66a385bb19114cce57a82c115f54cc61cd839d265f0404178532d834e04b2994c50b091d488e91185f2a64b19b466b52ff81060a5a973c077012d4b761cd839f194f18740468296994b00cc10c4ca3a5ba23ba650c60b0825327606b80d919c1326e2ab80b9038932663c187730d16076422f8c2b183630746068c97889219c45224c95873a0e7c634c5ed00c6092261cc03d029a4b9a604c59500360922476cc9718d200cc6519325193a23b4653843708523024650807918721fd43e1809701b6325261ccc99192923b69928c9d192e31a44768c090856328461c8c938b6a443c89790dc98734ca465292ff18721cac64d48ed9926325c63485b52652329497f8c39238a1fc488c862f11da326e3988c9aa65701042dd8ca98792212c3fb910e9937326c1818ca8a653328c64b8c69264a32742198427086a329c6508c090b6a324c01c91c500f24c9e3f687f50fe2434c3e191190826025c236862aa64b0fec651532380f24c5a990c07d0c16105298fc1ab07194c7642483c8a63706ac1cd839926331d341c653178fea4c563e18098a6271fcc46186b4a62306b421a81b0a61f0de45a3530d87360e74984c10d0d560bc2978c04b2385324e30492f11925326664b8c690426098464c530184262006976809680030004001828910020b7297cc8c50cf5325e1cd839925f24c1c6499301261230e417c82ff192e326c1a38b46a603325464c83a32602326a985c39914f14c2664c8399029a29e2983c39b073e4ba2982c04d2607173c1e552f9a5f24c0617f8c3925ff32640ec81cd194603ac64a80df25fb05344f952fb809a0f2a97ccc9b181232640ec81cd0732325407183a301ae286a97bc39b073e48328aec69501ea457497ac339224d457616d80ed22b9449e09186390d7116a62d49126a5e701dc04c52f187360e7c3018607052e023465052ef868e421e3049086a5db1efc3f852eb8096482a974c083051d4b9e09190ef04314b9601e812321de085a8bfc4cf22fd4b8e26792e18bc20f8296fc6b925bb230c3f952db80960f2a96cc6950d714b5e34f9184a5ab0e4c38488b0a5a7083410582b2a5a3122c27146a58d521a92967c7090e694b36174810f0d3e0c32965c03d04254b263d091c6a58f192c23982c50cf54b160fd87a10d194b0e0e7851ca45302e491452c18eda1dec342527983de02cc93c856aa57f029c0f981b28f531ea410b451982ea1c7c28c52738f1249ca95ec79d0df54aee05d80bd0055478e3cb91e2a573057c95bc70906a54ad60fe88dea5671b5409c8324a56307e480c52af8a62062a956c2671d814aae9558ecf04c63d7a955c26f04d63ada954d0c500560b8419852a786fa47e2429c083041a214a574c46f08c62ba2952c1e502c214948e6d1cd0acd4a8e9518b7d0a4a2b3a951c5230a622b22950c14309c54a7e38391e6a53b04d409b8b3c8217042c08381daa53707e43d19012a2a30e1c8a8529987d63e3a94bc387075d4a560b4837f03594a4e1cd816903b514f629e8576a52305a41b7528f82d6107c28d528d8a5a13d48c4528b846a0ae2920c2930cb24902944c0a701cd059e33080cb08bd023e0b380c5011d0c8e09c8322905b20b441b528781064a163098292a4670a4c043808301d145ce1c19172a3a307c48e850c7916248ca070d0c701c14a0e0288232a4db198493652818562075419a527f8c360a5293ec7070e69497e92f8188a4f704ec19652798896218643088a6a4ef04dc0e252758a5a07ac27a92738ace455c3995271846e47e28f3c78923cd49be8d882b6a4db032c15b43238daa0c8a935cfc122e21f6a933c41924cd4806900885e91d323a442f526982721b5489652678ed61dbc28d926583a24322931d0130eda1dbc92852618fbe062a92fc7dd105d497602190dea4b71f7c3995259808602aa92bc39310561ecc1a9812f05aa0cc292ac1610a0d494e0e8851aa49f08d415982b10ef6493a928c235056e493e0ea8332a49b17b403183e08fb7032c3ed524b844617bc13e5249885a1a22913c39b244d491e8ab8566a48b106421e524383a203aa920c61d2191477e38991dea47f44340c5523d82ea0db291dc88b114548e61d4818b246f1f7441e45498f2e15221aac15f06a948d60b2816700550d561bc8354a2a307e48a8485d91162172919c8c50cf145ce0b49172a4631db43ba8756a45f1f14460522d8f2e1c543ab522b8dbe1e12914c64f0895489e38c836d0d4b1a943c2522583ea1e8c1d842a58c9e0a92911c7ab0fdd488641e88a90ad5487e01d8098a43b1c741b7521b8f4e48663f6910ea42f057c1ba818aa42b0dec3c583a8a4270784907921186f21932907c5310f1215a21aac70906a948363098290a417172c1e552098f42453a903c3a90e6a481646a8836a407218c45a520190fe13328ffc16b23bd47f68d08678a2b31e348ac914ca3f71e5c2a291c6a3f30ac415b865b052947de42c8414a3eb431419951f3817211328f8c71f0a3947be27683cf0daa04e4266464d8e12057c1c985310f1207942a888a1114620ac88688d506aa0d4c0c4818b0e6a1ccc87280770c121a5407a862b1172434407687eb050e0b6c369864d11610bbe38c816d05de0dc2474c7d302ad) (ReplayFast.packedGroup 6 0x34749838c2f199516b617d8231151216b2617cc7919dd2a266448a89185e346c1798d2d260e332463c8cec9513160497b930d05f20bcc5448c3b197a32bc65bc03f097e03dc6e087cb108e43f2544c8ed073e2a2462084bf199e0a6c5944a89996e310c692803f097e1a4c07b8cd5188623b41ce839f0536053498592f5151132de63c8c3d19ca00fc25f869301ee30f41ce814d26164bd453a4c899a964bdc65982f31a3e35546834c7991da0e7c1cc8d528b0308c4476839f073216042db85b118ea352c17992f719ae347c6838d5319651606118930d07360e7465b85b30b5a1a8417882fb05fa03bc6408581186916b6476839f0732323c6e382f325ee34bc68e8cef1aa6332a2c0c4a9007e16b42d9857f0b0223b4101839b073a1a84178801d05f632246038c8d18e21eac6358d190f9221ac24084c7086231ec03e87a700b24b8463c4d19824605443798c82996f31d417d8d4e84634c34476821104624cd42dd85b91a7a353c17e8d07188a093c01e8d6325961fd43e68d19093e32da68cc12302a232de3798d40846308c465b8d391b1a36449868d9d095203dc02088ed1a32093c10b87f50f9a37060a681229b23010498688ed1b2212fc87e884b108e1fdc46182170d7209343498ce49b2301049868d910792212c3fb8cdb8082336c10b4d91896a12a46ca86f31b4517ce02085f299b7336c4764d8d98c231049868c55008223b41278d8d042e1fd44248d9118ca366625383c89b2323b412780411886085c3f98829187a0e8c379834302aa31626c6d30d05ee23b41278c550082319425385f29ac703bc99f4d47909243f269cccb704624c344768d47182e34f4622803d1ac634e46c282171b13093466b4d858d2612ac96f4d67849e4b7c10b4d39819a00f44768d4f05ee341c68f824f042e1fc44088cd71a720e8c6c28d4b1ace1eac6594d858cde0b4a6bdc051029a01c26bac6090c5e0de48b14d639ac6335a6b5c4ab0d2644526b1c8ed049a0e7c1cc930719660a6c50a8af5164a0b342ff8b30996f4cc42ce82f5196e305c6b18d069acf0a6c1d182ce9ac732e46598d1f1aab23b41cf839919ae354e14d8d3187462c9265bc8ed008232dc46c87f7042e336e126824f199d32de02082fd261a23b465b8c23186230442538cda99730e6c1cf92fe996f4c3417e8101197201044768cb719b7093c2f94cb9808632e402184a709724cb46cc4cb99b4612849968dbc8be717cc10b4cb7a6621a3c16a93470d724c3416a9347196b129c686423184620bf464ec5ef18a31dcc3bf86f8846308c464e83f918a13276118804111da094c10c930d193a0fe46bd4c9d8fea212464cc4a9079117ce98e87f4846323b412982150fda1fe460b88ed0baa094c02882310be6352c3d58cb3192f0a6c66b47ab87360e7c30992fe8be723b412985d50fde1eac99285f2985701e42818414983f008c1784b95842a44bc31548ed9856325c2d78d631aea2e54023842b086a23b464c82170fe2446460f83ef1ad6361486e872b2416364260fcc9711da35d45ca8437196d23b66ba8b95085610dc6b18c2b192e16bc4768c951ace35546a9866b0c0e18ac46087f704d6085a5cacd631856325c2d788ed192a2e5464c8217183e1fc466d91190b5218243038cb525ba354a64ccc9704d630aa60fcc97172a358c61585af042e1fc488c83ef19c216a4304860719724b746b54b959a6235d464b934111da32543c181d90ee607341cf83990852117c074868b193a306c60f8c1d193230343388449177a0b045ca4c9d9ac630ac64b85af07360e7c1358c9d042e1fd43e192e7012e3624039933c9b13325c4768c9507ea32d26bacc9711da32549a293389ac700cc6154d3191da325c64a8d67196f0fbc6c64c97a68223b464a934f1ac530ae9a08c97196e34c40178c2a9a63325c65b88ed192a00bc9a94cb7992e00d46988cb7268207640e680eb1aea33aa65bccb71a6223b464a81d9039a0fd40758d8919b534c664b8d311b824c0c01a802f182d4c0e214911d268223b464a802f26a137060178c2e9a634d044768c951a6210dc6c68dc107de359a698c0351a61325e9a088ed268a325c981935526b64cec6a3535ba6821e0c0ec8773039a10dc3418d8d01d63704338935981be289a9aaccd7086e33b2981d34111da3254981935519d54c0e64b934503b2073465b80eb1b134c0c6bad3411a8e36242158d74a60701144769303267536263c188ed192a076420684610ee64d0431086851ac63624337844901be291264bd34526821e0c0ec8773039a325c65b80e30d0a4d646758dc11856035c513866f1b114d66476930526754d561fa8cda996f4d0464488ed192a31e41f78c7c992f4d149aa934111da32543c181d90ee6073497b8cab01c632cc6628cb51816035c214845f19721a2c64b8cb6a6ab4d149a088ed192a4d546a38d63185610a464e80771b1235d497384490c164d5e3dd90d308254d564768c9507ea101c6aa535387ea306a9a8cc0d183e037c64c534f87e23622545c2c5059a2a2a9a1c69f22f54d064768c9526864d3c698c8ed192a4d04698534f91da0e741cf934d8bc6092400891c2a6970ce450b534986722c829a3cd1d05fa33c29a2c8ed192a4d0e1f583fb1aa94d061f88d38a67f03dc1cd839d261a0bc43508da2a67b184c14b48058c16))) (q (q (ReplayFast.packedGroup 6 0x78c90b52f5859a289205bc0b3016e1eec04b52df915a20fc45d52a18d2a0b6a92ec1a524b948e65e78beb08d6293262ec50318ba30aa903c011079548168779114a407069492c51d989561ae28e5cb1f08c62c6a8a2c2b50491445601e8122a1f309ac65250f181060a4a867c1830131433634986b89b8f00e42d78265042d370607d82dc85b303b416c4db7860a0bfc3a94dad8c260a526cec1f10f220eac72a91ae9b33480c2264d91802a0f2a6c6c04b1b13171c1e54d6b8c2619026aac2690431353e5cb83a69a97152c0d84d398d2634e487c4d47a3720f226a0c13703d613bc3c491bb0acd34f63d788469823023430e84248efb00fc60890fc8ee31dc46d685598ab2157427f47718efa13943b886fe816f02d405b87a69a7318e435d4d2f86620ccc1718d2d847a1692692c38b0ea93046608884a854b02e41524d1f9a1a15a268cc63d0d0920ee41d83aa9a1b45d433d483ba39620ea66dd2050e6532f66d684071b0532e60818490892f0f0c24b4c9b8e3e05d41b74c978f161c1c9034c8d8416082413b4c81870245f2635c79b0dfd03960e380e498c31e748e34c5d8b0e120a62ad1c5189b01e43039326989308043fb888e988b216486987f71172085c315824b0cca1802620c7f7238930fe0be90f895db1cbc5764c3b82fa43c4887409b81b2026a61ac079012d30c6611879b0f0930a60b5851c98471b6c27f4c1b80f2181c2094c179ad605f446b87cd21f130463e78122981f1b2c3a94c0b8dce4a82548c0790c0e433420947ab81f60b743d5910e800300042bf82150fda43440768a9080030b64000881d0fe6084a601c24d042d2a4616c82070b0e00341444629808216ec1e445d38b76336a2bdc29b19cd08be2c0823111da174c67a8c17188a4c1c01e80f5196618a42bd8c97045d1fee2dc8695042e0b6c3d5c0ed0fd915ee6c488ec845f1eac3f682170afe15ec16d87fb045d1eae3fc80ed0f5518a61188cf511da0c5468345d3986a160411888ed073a01042dd85d3181e300c07a86291816304418a824f042e1fb43fc80ed05b6161434786990466308c0278059183630a461284b502a22a42614c39b073e133c1f0917b0b2a008c14b46298c5232046084c1da42a2e5e3d988348c5303d42dd8041095212ec25a84bf184630a46128c310d3e30444768315049e085c3f687f901da434c16d82070b0e161411782330506013c02c8c1b099e0f7424784470a02142c20b8c1c8ba70e6c1cc932b0ba630fc25d84bf19fe323468145d3a65630ec31485d3097612e42568c6118ca1bcc62c4669a3b2085a2e9d32b187618a42e984b5097e19a46de8db70de6369a334d31b0619174e4768c5d263631942e9824d1879174e2598c59094e31542dd804111da085c5cb87ed0b06174c2ed90d31892133c1ed83e1088e007424885010a16313403e84168c5318a43344b978b7601041da88ed04061a5410b87ed0fd6182c2178c4c8cd323b42ea82530b7601046208315042e1fb43fc8b97045d18a647682530b76010425d84bf042e1fb43fc8629035623b42ea8d15062a31ac117462991da094c2dd8041042e1fc488c837307360e741cc838d0e46326c3a6874b1a2a36ec18a86090c522cd459b8abd0cda19a41a58ca983c648e264dc39907360e343918dbd0e9e371c30486290cda33ba647c1e30f1e48e261dd30707360e6461d84bb097e330c6658c8d83564c62640c8ed18eb0e7418a8b3a98e716ec020910e98df01046544c6b853633a2621cc9b116930d61188306980f003416e4b97853630f245ec8c311792a261bd8b508b0308c463a858118e1206609287cb108e0f222c0cc070b0220645448c810952129c61a8303191d2a2640c8b9707360e646218c3509762a22621c043034a31f240ccc6f11da0c541cd839d073231cc183830910323204081869f092a32346218c6a991b010c3bc81d325ba4cb428d481991da0c5434c80fb05b620644138c6d04aa0e8c19f4b97972e32263638308972f2e5c640838b0d8e0c34643c04318fb040c0964b97894e1284647874d190d2b561cd839d07322e5c5cc837b15a931ee304862e988731b41a383a3172d304e07a803f0246451416d45818b02301a5c4c14d14d11eae11785ad8b0a0b6a2c0cc6d18fa31bc47683150f061dcc1ce8581191a1a243378ba48b0331bc4768315073a0e7c3d58c6b05362e22118c2310b5a301c2c08c8f05ee31c4639930718d631e46364581846216b463a8581180e304c9988c35261a32042538693185f322435c4c13a61a320425386930b3a32e46358c13191a30bc21c8431190e31ec03e860b0a06120c8678414985f4c3464084a70d26000c8dc8d991901304e2ce8cb918d618249868c81094e1a4c6098c3505ea31cc39686bb11a6446479d4c13a61a320425386931a8e235c35d872307360e64396872b18e62a2698f8c868b5b16b417c8581261a0bcc5448c131a0e31046868cbd1a09304e54482f30b5a0bec17c8581261a304c60b8d1f260e35546594c139826300c6219307187631e461e4c138ee618843bc8753185e346465e8c129a330e649838d19196232ac68dc72d07462d7a68cc0f70d2612fc01f88ed073e0e6465e8cd50536332497a8b2499930e741cf8b20997b35ac644cd4711ad30be6118d25260e339463c8cbc95130bcc17d8c311a5e) (ReplayFast.packedGroup 6 0xb2c50e91cf273e0ebc1d99013144a0774234837306fa0e1c50c8f0102be1c24298920f23ce2284451882b221a0d548a492aea7cb06f40c451cfa6f21dbc89b51599dba19849bc876f075e0ecc80981f506e63b7414c937906fa0e1c583939f14164f945828af91e0214c4907815f0e1222848e79159105645241aa53e78a62483c889818ea7cb282c2368afca75312fc995539fa7522ac276ecedd160e289c15e8b30a6f34e7c5839379144d4f8e1ef80c705614e0e9dc806327054f861ac830ca7bf0534609c4bf062a1a5460953dd843e09fa804d021201219b480353db80be091a9ecc26f04ae3c6a9ebc53f0ea14f0e0ba8370a773018c1224bbd977a118c5e253ad81864f0a26bc06109ae0f8274acea51d294e8e3bb876f27713a96338866f1d493a5674a866d1d2506669d6819927454f363b7877b0d921be29d1d3a3274f17f413f53a3960e01bc54253538ede4f429a0c1e909f2118c9d04ef3814a00aa76ecedd057e0b2c50a4edd94160b1457a4ed380d601bc5054ed19da60fcc1ff8edc9d8b07c49d04199a75a3b141b9876f03320df41c3838507664e447638ed09dcf27cc1628a729da33c049e48ed10cde3b24136806b14153b96505806f13e53b46768826d15f22ac45828a0b0e124d4a0cccec703313b8e53c82c314e53b4e77183eb1dd93b1e3b7877b0d9217f437c4199a75a3b140cc93c69c4f134c1648b53079e2d5a269d3cd15f906669cf819905ea134c9e293d51da219bc76444d38ef60cc40e4813b274e010c0d2812c83331dec3b786c90df217041868ec7278a389c33781990592387c17085c10d92163c7798b55023212fc25e84ab15823b949a08ee083331dec3b786f90b82389c3378e1f0ef61dbc37c93bb0b821bec9cf80bf0f061e049d18aff023212fc25e84ab15623b9477081f30332124c26981da9c4f3b9c78193d71c4d3b1e9ea8ec71da638649ebc4bf15fe0b245aa53d586720cec57d53d3a2822d029d9c1fb0b1a162c8a093b2a7a307ec34653cf86be0a529e6c3cf16014f2e0378afaa79327cc1658a66a78f299c1648a78a78b2cdc1648af6a787020c15853c1a37615aa9dfc3cf09994ef653c82cd13e54eee9dd82c305922bd29ddcafb057e2c929dcc5450ea14ede50f82cd16a94e9e9d393b583aa038a9d9c0eb0182198a9d2c3f508024142420d1af1caa21029d0c791244221029c8c1f920254dde01180aa9db73b6c16282c314353b6e59282cd14293b665af8ed5859a28a2762c76f27223b6c1d78777275a3b545ae8ec507463b3c2df875326ee3b4a762ced91d8a17f45834ec59d8a1dbc1d78b5d067a2a1276ac76f075e1ddc3378ed5274a16fc3a993a116be0e8c76453b182864ebe11a8332a74316fc33793a0a75b1dbc3bd85cd0b861be29d5c7c318694ea616589fea74f16342c5878301ca038c99c80bf0cc54e963378ef0a74719bc77953a18e5a3bca76ac66f1da94e7e9cf8a1b0592282a9cfc2cb059a2bea9cdc16906d93c0658482cb14513b6e9c8939b273e3c042fe93911db64e6c9cf8ed107461dbc1d7826d15f54e7e2e1939d8ef61dbc37c539b8b7e17347805399817e0ac29cbc1f921bd4e5645388c90ce53b6e82385c31db54e463649390a7270b0459853918ede17bc3bd86f8a71f2bec584837715f14e3605f938b83e603aa9c4cabb05862b029c3c1f303594e1634a80f505b94e0e330933ea70304940068098a6ff07cc071537d81ea4a829bdcb0915620dec57d5379858e2d729bbc72d17054dd600d8292a6e7022c14951b593fe28641bc8a28981f1ddc3b78c0ea337029c8cd91b515f534e62558d38972b16d45ca47ab8d321eaa402c3b910094dc62d586b8a6df01dc8674c99807e32626bdc25b1af530ee01c8c3a982f16c460b409b805e026a94fc523253d30e61388c38a4f311ac93c52af83ca4aba93ac78924e94d162ee934481c307bc07053198a4a4c629b6c039042d4dae01e8216987f00dc61f536980760f229b3c5b321b9472623291c8a33314a48cc533b827e4cea968c6df25a14ae61bc92b88a7b07dc29e528f8a824a3a90ac1e32429483e0f2920ea3bf14fc8ef51ff8a8247fa8b2c3b522c9237e0fc88de902f081440b488f8402223a420c791108126964d2936713620dd44a1536786ee0dec49849a5934a26ec1bc8932a6cb25ac15d8948a6c7005c00c919498df16ec25d8c6ea6c301dc3048286a6bf47e4147535d8bba177c3c2535b8f4e1fb410953538a6245629a8c2750b8609f29a7c08300fe0ad29a3c56910c21132826c43701cd296603083dc948b0fec1f8904c94872914521846708e62f72521ca451486119452c53458c1a16f42d24a4588e211bc2318a44a683150424a533f8bca0f7a99ec05d03b54cee11d8332a55b09b413892aca09f4cec85083f5209d4cee850904f2142101c825504fa09e4172850c3fb2675423e84783e907ca4282847d08f07f2421299dc40107d64202827c40707e2413a99cc55f0182076a99ac1e902ad249610583bf0bda4422491c923124a16924f8c1e303da07a44f85331912e21ba996c6590b49453629c841924ce15dc0e381cb0a361ddc86440e1858a02c423a80e122994c9e0418294a64b1dbc3bb8750a63f1e4c37b531d83f603a298dc04d0df2170c1e5531982c24bfa981c1e503114bfe0f2818aa42f)) (q (ReplayFast.packedGroup 6 0x4434450885b0aca06340df8c35089525de09a85a512de0ce499a897702324e2c49642ed83d64fdc450885b1056229443f944f017e19843bd946b22d60bb4a368b3928ce4a7459e83cf23924efc26481bf0ec611e49c587770ef62af436086ad05aa0b9c59a837506a5519ea27916b0cc207aca368b39017e1ddc3b786430ef64e2c55e86c1278a17bc9d98b3b0c4246b408c8b3505ce1ab42438b3f02c215941b9837b28cd51b63bd946485db228442d882b114a21fc5a98b37046a4ec49cc8333065e2d5c140812f05aa0bb48e493bf168e06fc3b18356a8d700944b1823523f20b7c1975341a54e4d0427c93bca6834a9c9de866128d60a64953940503e21dec32f8e27279a196ca30946521fe485c3c68339026a4d049e0837302221b04185900b2882400c25593b6a8cb08d4a32546ba54e286c03593bca8d308d413e54678ea62d12a32c2e3065d518e5ab82cd1441518648082cd28bf25ac4b785a4a8bb0f0c1df84daa8b710e40735441841e0f0c35585a4a54f4a9c54192b100d62892953ce2724c61dbc32d865f0cc24f34321846f256240640e481cb03ea0ebc9538373288229ec53a93c913e6297c059945b14fe13b4900545b8f1a1dec27184e1090e139454080d72549510680c876f075e0dcc0fa92b106fa01ac50e89ff143e286408c9440a4c7498ca25c235113d4a9e1ef801b046e4a9a9e4c919123a16924b8c97112e616924c1c981130616929e3c97512ee1692840c2e30661389e7139080a33714e42bb50818cae2a1432b806f160d389e32b93cd0cbe18049e49379289e19848cd944b059217c44b78b5322d611949e383db1c4e4202a25c657279a197c30093c528954f1e3b7877b09fa1b0437b519ba792195c9e6865f0c024de4a27919b059225bc8b593c58ede1dec36086f8a337195c9e493c7160a4f34a25937915fe466c9e2945b09fe5162a2dc14328b6302c35584d8a8b7196c32f86610ef64e0c1ef9399066a006c176829486471b5409c87770ef621fc4108322a37713d40f581192376464aa2cc76f0ef651628cdc657160e198457e846909ea4f2457d81e90f1e4de405f876f27aa04d49d093c106e6046455881f32336038aa2cc6c10df5515e38681630a0d4f2688293c8a8ab16d410b545389ee514627c8b6ca793195c76993c8a89f083410593988647132c191847905aa1ab2a26c37d15f1240648189010b49512e4a4894d22d551261be83aea7934f24542544785762ca283bd077160950e62b0943908c60aec5a95445900a0aa2a21c463143951060af856588c613cc0f2852f0ac95026270940909b550fe0438292a11f423c260543d96662c2415d8b5ea87714740e784e2a8732c9c2318b2ea86f02e4900c13924014ffe39987df8fbe0622923d247259d48061e786d52401423e23c8c0aa0ef2cbc15d8b5a9e4b401c9ff8ff684cb423c83b83ef20a5096612c82649de3299c15d8a729d67118c57e42659de20934792425984ca0964759543590720e9aa19c1190319467653982c114f115968ce8564a86346ec2b25333a66650c450d82bb142950c65059333a6660b1c15e8b24a85f0b7c26c542d82860cd2a15c1fd23c54f3602785fb279948961c29224a85327cc15e8a72a84f04e426554258e9e4ad2a11d3ad23f1467e8cf8568a8430bc4186541f9c1610046fc541d944a0b14597541b88de502aa0cd38b1599505e3c4852d0acd505629c8570a4034804226541388f6132aa08c1f32671503e298837b10815036234940b83d64ecaa04c13d0929501e98e8439238d50162378b2f0cc2500e2328b64a803423c83053ff87d23fa2027c04f0b7a17149ce53fd85be32029fcc1bd11e909be13793f8a7f7073c19a53f984c63bc29fbc78d0ad54fd609a81568ac71e342b153bb8a76146a9c9cedb144e4e4c5ae464d8c9a4eec5ae82bb16614fce2e485bd04fd4fc653c8a7305862a123d4c7a900e14fbe2318ec4a7db0e043a953eb861a0b941c653e988ca2eea9edc0a521894ece3c693950ad54e9e08481daa73f11942378b64a6f71cc4396901e9e6f0a6c79b534796b64bb61618b2e809f164c02752af82860cca949c4fd0dfd49f62378a24a4c3010410b521796a60b3450e508da0ea0fac8465083842209fa0ccd05f07d6420a027c04f033208449d351cf88e6119450e51599fd20fac7fb4f3f9e7a0fac79f50ff966e0b3450b464da7762c1a027c64d009e039a844c03925ce3c0697682169de70584930927c87a30f4482883f320dd0f461f583ff211108fe3b79390809f0664131804e837314bc5b7415ba1fe1052027c64d03322c1c3b7939127664eec3308afd15f61e3c0488b0503e2013c0ad8ab11e024564451910d242e2be41c08c0e82b74eec05f85910b161e0c3c081f3013a028c11f8c0f032a0e0c0ed93db23f1013e9dd866115fa2c142348afb03e21e3c4a58091040216442d387770c862c240538ab126f614c490793e71142228c01e885b221a085c98c92af0fda2c0c0df815902b605749a3844b0f4e103402783d10a3a2c04244809f1de506360c681b9031d456623485691e0314bc57f423f8f061e04862929303b647e40b2823f005519360cc8f011dba19849bc82010ede289c5b383af0766404c5bf81f508d62b341b9898706fa0e1c5a78b830c9a483a780d1591dba198414c93790ede) (ReplayFast.packedGroup 6 0x169441286590f4e4cfc1e3908e822702d46928fff12ee4d1c0c3846f031e07cc32181570222044c08d818d265a04d48eb938b03a21f6476c806506ee3b12032cb2512d225b40328b528fb31ddc1bf9291254e06b20c6c0b51a4a19943268187031e1e0c3bb87810ede1dec99d92f523ae4e2c0ea80bb06664604331859f255201ee05180e680cb01941c981eb0f1a15ac450885b0aa202e48f992290f660fd403d81632816003c31191f682af02d4692934712ee14b4332864d03d6061c237878d0ad6228442d88a510f21f4c2a893cd0f061ddc3c0876f0c861dec0ab8d41038606f409a8b2b265a1364957933b25ea4bfc17191811db21c2492b8377164a25bc2d2865916a60f7c8f993991815061e05a8d2527124d1c3c6897709ea04642979193114644340c380b51a4a1ddc3b786430ef61b1c37c85ef283618843a9837307024c0c0af8ed8830f02d46929347271225dc27a878d2326228c886852f0232063c7ff9341031a02d46928977030e063c3ec932d0672485c8f58b52a42f02d46928977030e4cb419c8b25026a0e5429784f50f1a02e49db81591d611f6627a878d23262284415852f1a4a063c05a87770ef6485c9a9812f039e0db476c83790fb14d0605a8d25268e4e244bb84f502323ffc3c6919311464434297818f268206361b990f303194d0605a8d2512ee13d43c69193023207ac3bd88a11056061c0e49353265a0ce40e3818f0eee4edc5a9865908de039c04890f127ce0dbc9a053b7816a34944bb8187265a0ce459284f50f1a464c4528119026a0e54450885b10f214bc3bb864308d202e48f992291d6210340b08b590a3a4e6623c83eb09814d4e90b8330830f13d43c6919311464434297811903d6063c8dd81bd21e6061a9a0c3791db12cb659682c316b1207e3dc881ea65b2c841618b36a63718343204b2785862c9a97fc16906fe0b7c1b652f58416083c19752a78c2e43c290bc2d505be4ae476c51efa7ca055a87fc7770ede0e2c3a948eb8aaa4664383888b11d52cae59582c316ad3ffe5af82c316653ff62998e269db32d1c1618b229c4f4ae41bc815f24bd349611f818e94430b0c55d497796520b0c5aa491b8cba4cb240ac2c51645063e05a876f1db63b9c40a9019076607740fa83af283a0dcc3c684f5123614bc08c919311464434981818f02be0df406b8a1892372aec16289fe922f0b1450c481596520b1450f40b59c4e02d440a93cd2282195c542865725622d745bf879116de246c5bb80bf130a26248b5876f0ef604dc4bb8b430672245a4bbc235065e1a8427f86fa9237195c9588b5d16de02fc3bd93b1150a2d0c09a8339123613f49a9491ba5622d745428b7f0f22245e8dd9418918f0b9c1b648b3959a0dec5c14815816a195c54280b50cae1c360358a268273152c69240b5816a1dbc09c84e527a21c32409ca7d09d229fa386c0b507664ef405a83b3027213dc9db46739cea0fac7414139816a450409c462586722d122bac547238d15963c1878121b204b2176c3cf1cfd04e605a83b3277a19848e780b507664f3432f865b28c21ddc3b7856503ee151c2ba84fd07b604e435f8d248273389c05a83b30cc2485c27e9463079e04dc2ab93cd0cbe196ca3086570c861dec3208ed90f0e0bb4379946521fe0e5409c86d514364efc19c887f1ffe3ff439288b28acb02d41d993cd0cbe196ca30877b089602d42b293cd0cbe196c71383b328c21afc9d186210cc2473c90b86430ef613f49e285ef28ca43fc09c8a1b14421e3c19c8323118e19ca2b2d3cd0cbe196c05a83b328c21b043bd8e27016a4f3432f865b0766518476c85650f0e19848e792170c86519487f8139143627fc51089f106720dec19194348acb13f4225c6c125790bb605a83b30cb64f3432f93c528c104e616680b324022d5a08ec139277d02de0b48c80816b389c9e692a7016a2d6c97a8a83016e13dc5b640b78f1e197c32d8983023a2dd409b865f0cb6260c3bd9465016e2d02167c111061504763c7877b27622d0409a80b786722db40f480bf0eee1dbc9c58acb0232055c3e98839074e0dcc1ba837b169a2e0436082e706da1d543a9843901c902d605a84f909e629f205ad34105324a9ca028e27279a0b3c3308a7905da07c49fb88a510fe02fc32d865f271602d453f91ef14f502d60f893f711464434450888910b60e443c68643279229ec48b891b14be29f429786c1278a17bc9d986210c4a1c342258eb10aca4bfc05a8115023a02da225c7770c8606fc0ac816108962a0420684870a391c363bb876f06e60dec3a98a868c4b1ddc3b786430ef6070c09781bd089a0f342718479090e2a0428387070e1a2a1c9f68a7685db197c3bd865b2792519453a42cfa682513c05f8299254e5014713865b0cbe4f340f593f7114a1f4c176813512ee0b3c19c8ec5266a0dcc05f938b022207ac32d865f0eee1dbc321877b278a17bc9d986210d820c2c188875328820b9c139931b273247e4041808b011a14742a68442859f4f34330865f0cb64a9c14c9405268202fca2781eb27ee22943e98e2705da25dc066824b16a60b3c40988150f8618949c58ac08da702748a9462583d64fdc4b689690d1e0e54454878d0aa21ddc3b786430d824f142f793b316aa188408c806728ce0dcc3a98b5f0e4e189431188b50da61fa2a33c52f1146)))) (q (q (q (ReplayFast.packedGroup 6 0x1cd63ef8734a1ef483c87b83548cfb14cc33e4a0183d2077c500528183e215aa3c0c781005504360868494a4e341841f5908491070b7c441836ca117071c2bb4a8f83ee1a32545c3eb211527d65478a8b13ee0b0c4fa4a8f952e27f41608a8e9ddb0fc4776525783920cca85dd0bb2009370634a8dc0a48f1ddc3bd943aa48711bc2328a9ca47b14c4923523385862e2a3c0c7830f0204149d34bc783f644ea5d6c78f074d04c61df813095bf2b7c5d68379178d0c8609a8320a45340ec336903882630f0409892178182116a8fbc3bf0ef609d48ce80631d6146ee0f881e503d629828ced33b2551410620483ff205540a68208401205141f630b8296948b291482c83eb20f9425e82c8401212d42ee0a68e8ea11f17941ed507780c64cfa546caaf152a0b0c54641c38392070a7feca9503be2b7a79ac5dd0bce09e2799c1e527cd3c4e789829b1e6504c62cc81309d631e0c3bb87810ede3ac2040c08100fe076a78ac04701553bc602e83de9da7185c1494eb38116076a758d181049135063a883010ead260e179837092ff17742f3827c92e3071c921490185be3204441c1cf06611f56011812c869f18f49d1433589ea14bca1842ed825e0cd2174c52502c23ac211fc01b018e47e20dec1e502be4fdc87b834e82af011486f41338b46168417482e724e200aa08ec6c302371ddc3b7875308721d52089c37f05ce4e6a05ac20d0416083c9404065a79a019408985ff0ede1dec05a811b191a1bfc9e286530caa19449e393c926c6260c4b885a5259213f41e183bf005225ec1e792090a7224b4096897f023211ec74040b5a79a02d403281130ca2195432985610bfe1dec3b786ff09fe047464693c50b4a42ec13e411d8ef64cec26c8143267e5104271411ba79a0194089811b0bfe4f1403286530ca24f346a0945e823717fc329865125624f149e4806b1201044e08980b50ede047408d811300ca194c32a8651016a1dbc3bd939120ee4b140fd84fd237a48cc1ed813300de2bec57a8af709a60ce478a829b1e6904ce0fd81c30665046e08980b50ede046c08ecef1272229e208dc561022601943298651016a4f343b7877b2722046c099811d27aa423c59b411d816a019432993cd0ca2046c32a8eb305da13e4360806f023904ce1e394410d421bec27f81bd255d04760f58afb15ee4e8409a8373023a055c2b2938e823b2bec55887912375046e7fe945e822702d4769811280f7218c41e406580ca2a1405a8b310ede190c8ce823f16ba01ec08e811b23da2dfa08dcb4306721e4408d91d7159904765a18339026a2dbc27b8b6702662dfc9e884fd16ee1b5408e88830faa15d499a8119159904ce5b38b43067204d45b784f703d21e449f7811b08c60dcc56693c10ad607cc08888a12716216c0e891f3036206b41f584351fd101ee032919d047e2d7405a864d279a01ec5bf81fb23d602d411f864d03f61dec99d80e701d6075405d80a5026501ee5b78a8509ee07a44c4898516621dbc321877b0ac21e4403d8b7709fe1bfc2ee886116ce1964a2c85a490c3118c1e788610ad501ee4c489850f061ddc3c0876f0ef6050c957918100f6196484085a480f713645b7807b05be2b348d68b4ea3df1774300519d80ca464e3868a8490c321848f9513188e2510a759d4391d6509961329400a11f2c8415d8af69fff082c10482749ffb3ff42d2936512b93ff64af82bb12993b8e24386ac9db3165c2ce86629a83194c32880b5279a24046a082c112b935063298651016a4f3448091950582257a176c2ed15fd055e328877705ce055a692c11903d20dec29988db107220f43e987dd23dd2cae99f84e2964f0f3c264496d8392137a4b4c1c9276923a61c580a70a96039495f45658a961592417c2e724791f6689880e68acb18f499243c786620cbc09f824486af0dac9b9836c85db511c5aa415782ae0dac141c1710525070e0ea80ea837b4ee4605418f8786138a0c6d19d13e5061e417835282af19443bb836d06de083c1738293004a465209cc53327fd046e5b78b43026a46ea089d42914cd019605a80651a4a3b8a032c18f00ca47ec3b7818f00ca15d403280b51a4a063c8f6814508ca02d4692806512ee13dc7ff8113027213f45958643028a046c9968339240202e459241398ede063c9e88064823702d4692814512ee4e2408c81df031e0194332864d0ef64cec09c933f03aa050c08d82ed1655044e05a8d2512ee4e2408c93cd0cca4c6c0898e510cde3962089c18f00ca07ec8f580b51a4a25dc9c4811903be063c03284f70ef6046c05681d5017a4cfc0a28113165613f42704145964e2d4a09cc33105aa0b7c7fe8ed8823707ec2b280432639044e09b88e92391019605a8d25268e13e40c387770ede0194363813880f71dec99d938b03aa02ec03d813280cb046c08980b51a4a3ffc3329347030e11bc0c781f30c86019c8eb938b03a2075405e80bb00f604cc996833912d625bc95d80ef025201943ec8ed882671e0c3bb87810ede1dec97a833325524604098c59f0cc5046e08980b51a4a4d1c4bb8fff0a5a199432681eb030e11bc3c6856b114220ac45288790aa2092c9e687830eee1e043b7877b038604bc0de8135026e04c40998145265a2cac99d92f525fe0cc41998ed905aa0b8c8c0870906ae495c10283a3164a25bc4b6833f0506) (ReplayFast.packedGroup 6 0xf947fd4d7b806235ea60bc037182d321e0d38c869d37188474d4a0183ce28029d0c71327754a5e3cc9296a1031b8484053998dc251929cac6dd276120be38f882ea3e7193c8f9538f8b6a4db2089c71902254abe37392aea71317b49dc52d1827a4b42947c71b251d31162da8c44a7071ddc3b7933f0d8e1d4a4dac9b527ed4cfe33f933e9d7317942d24363a8a229f212cc2591d7105de0458363021205da8c5c8f31d3212d424d8e9ca23714d444b884495af446c56b8e28a237129c25f8e20812b05fc092800d0129298e531911b2315179e2f38f6ca6a717241105301a602391c25c8e36a60312f425d8f829d733af47cf82531e19179e75c82531e11090e2f382428ceb19d48ba5111a2224052953c78d272a15a212fcf5f04be3c1a948c5dd0b8618028e5c135066b079408c8334a08340142039014a0534a445ad48cfa08240a233ac8cf0ce9404680891d4a3773d7c2008f54a1ff472c232846f163140464678678994301f46504f1b868e2afa48fc91f16b93bfe5aa8ef5958a0dd45a5404f809e039a712cef51c4a12ac77f4e539c96396c2538e529dd30c449a383089dc310d43a84ecf8b723efa75acecf04e2096c1338eb49d9f3b84756825f1d9d3b8613582511e35323e2f38244981f3efc25f8e4496272c4c25f84a920212c4e7fa84ab1fd52b5e2548ef694c7462c25584bf1ef122de34986ba823b3b8470e84ab1dd1013e0329353009e195c32a8665260204743bb876f254e029489a8c0f07961b1c3a8842f116e23c64788b131eed23c65898ad6916f4dcc3c085dd27060f6c2678a6307f623c47c08ebb116e2e52607d3530bf6013a589c3f107f63dca027d35326024544048811d0eee1dbc363875123f614fc027410da6e62912027c5dd0c02303c1b9876f0eee1b1c3a890ff009e17042e1858f02192ade78382511d6d043628f86c726e604345318ab707f644fa55bd1bb08de2c7455b8b1302c2323a9b9c40507fe3dda9a9c06526021ddc3b792cd008e10d41e586cb0ea14c0631e811d26024cfe2ee93398b7a1802980c43700ca4b3691992999f3e10047bb5233880e0fec7bf51f9838625c407593391de1204ea298812a3ef1b2c3619194a3772c7c8c48b14a00f3fa42009006a2bb3c6412f9014a0ef13f42494f3587f639e26dbcdb7080e10048134db7a0560fec81c4bbd9ef60fac7c449b99f36101c7d74677855a3b4a08ec11d0ced1e067cd83fb1ef519de3b7877b1559063e73a814d1fd904ce10787808263181c8ed411d823a039a086d185021a3cd208ec09f023a1ddc3b78133026202fc363933f0ea609cc33b4131826604746db89b9086a087c104876f272247ec3bb933f04e617fc36381310ea60bcc0c78065177a41dc1f88f72831f1dec3bb84ff099e1ab448d818f00ca41dc7bb8f831c6e3d2c7aa8f79064616c401884ab22b941de1fd8f0d1eb238ec7a693df1f45063e0c783fb00ca3e020c7c0651f4104ce052809f23f61dec83b8661289e02fc99f8275046e45e43638ec712e2070c099818f09fd41de052809f014e04743bb876f0ef64cfc13a820b23ee17fc36387530ea20e042178131242e467476c8eb1003a04b4a104ffd8d5604327c6c077260136de3bb876f1b6d3cd6183874d06193a6e2d991389a8317fc99f4bbd9eee2b5e1f58f84952f3d541f58f56951b4a647c045d18d961742532c3ff1efd298e7bb8fa31d7a3e64253932a93d727ac5468f7f07ca3e324f5cf771f0a0fa47cf49e5899e13fa4a0ca63128126e63bb876f1a8126d63c68d0c9367082410e802a92ff3c941fc83ef1fcd25068dd8ffc8217042c248491f95ae2b3233bc38123f1198e74d84a71ced0c8e5de846f27d1047619180bf289e198431f863d23f61dbc9c886210eee190c3bd938b01ce03ac4b881c3086e10c421c809f014a077428d811d0bde1b1c37d811b09ca0dcc1c091f9046e09cc099867700ca198a33bc9b3123e26e4a0689b48cc74c0c4f5894113ca14948c441338eee1dec8b5802b02661ab408192cc823b04741df904e823b19848b5811d070247e483b904e864723a40738f35041218f40988439086210dc048863f0ede4e4430686210f061ddc3bd89710386146c696897f0cc61694060845b26724cfc361811d03ba17bc1b982f30df61ab427284cf152e47ec3218a65246619dc03291d110721e44321930306462b32919c06524430fec7aa4a658c86488433b8791276615ac53288a506474a9419146778cee4c0c5d5522180ca3d6279ac63d014a027c218860d1e6a198c060845b04ea082c8fb51758f1e0eaa33cc78f0cf1446e88d8e3c951b0fbc1fc8f728cef2a345d583392465158e2b191750ced2eae5d58339155d22ee91088baa68f04040964a978bde18843b786430ef61b1c37d84e5268e46ec9a98a9726c711bc9d953538c8613942f7862128362d729a3d1fb16b547f63c691fca68307c43c8856b1caa4742948d291159519d63c78674a67f1dbc3bd8ba98d8e1be2556c6c70df50c8e5f78ba9155a0ce4191532d8832116a981c78f0cea4afe46791d495af0dd45a74a6594ca0ce456b529186ea2d328cbcc7d0d5934be04f93da9a5b4bd46974bb3a5ea050c95790811a590a0e8cb828322f92bce1ba8a7694c746ec0f481e314c52b6e579837706f62b6a579cbb306ea2bca3efc70902be)) (q (ReplayFast.packedGroup 6 0x226c20c856d0aaa15442ab8bd318c22a640358a3e97f713f462b889b0832107c2b683d310ce155c2a78551138a1bd45e68bfb1802322c62fcd9b094e12ac6a292f118bd322e1e08c8a97f7155c2a8889b08322f3462b86f5138a107c1e083d310ce153c25c84a3097a312c5fd8d3f1917144c2438db498af226c20c856d080e0f4c43384fd17fb155c2a88c1917992f0e25e84ab1b4a35825d3cd6507ca352258ec0c108bd226e2b6889b0782101c1e988670aae154c2a7855109fa2aac4f08bd917ce106c60c86f517fa2f0c1cc8c570caa17fca148b1d0d461a9426c8ba70676343c2518d1698af15442a98bf508e64ac452a4bfd90ce0f4c203856d1136154c2a884fd17ce30642ab8bd908362aac36d83c118ae345c19e833917fa2c7262bc8670972128c25e8c4b1a7e133c6484c4ba5e2315c1f884cf189530666dc84b9097a2f466a492db18c5226e2a985550aa22fb444d8bef25922aa6528806b1551226e2a985510aaa2fb4630847314a115b62ab85530aaa154444d842f085a30645e88bed0ada322c5f78473178e2942645c5530aaa155c8738bd09833155c2aa85510a7210645e9489b884e0fec2168d4d1136154c2a88c1909fa322a60cc3fb084e10bc44d8c191a4e019466c4d278ada492260cc5530aa2306466c80db01ce2952645cd5117e92ff65d98ba69137226c20383d310ce36fc288850b0782155c2a78551085a14e429f8419138a2f345ef84bf094e367c6d08bfd18ae322c39686f51a4e4d7417a86ad0b4936fe288850b11360f0420383d310ce155c2a78551084e10b429c853f083235245fd8d3f1a9a27145e68bdf09561cb46458c471a420bd437a86ad1b6b4d742d24da9802e009c09647d580261f52645c5df0dbe169244dc41f0aae154c2a8841b09fa2f62426c04501550fbe1f78d328e03226429b45cf808e0f2a2d3c79d0ae1105e2ab855300fa182c20b43d390ce1c042e085c707a6101c6e143d38b82101c1e98583880a36aa1e9c5cf0b82101c645858f0b4e155c2aa8da90856109c6168db9007231243958d9f238a1fb43fa87f1109a1f0c44d911918ce18bc31684bd0b0611cc631809722fe001c1e98d649b5335dc436885921a61fdc45c8da91b721cac86e4da9886a471461646278c0e21b48658626912721b44498c669b4b366c2678da89af3007409647018e02219a208c5570aa610426b4c1a724b1327e07a83152541319e2a9855118cd11f62a985550d2611f2380c3fb0e02101c6a4470187f61c04648c3f11a6531262a985550d26128c624933108f931262a985510e56128c29a470187f6170c63b8c911a7e1c0462384ab08fe3124439470187f6324469f85bd1a9a170c63b85a7006635e460c8d6900c6327c12887010d26154c2aa90d310d621b423e8d35094610bc6a24d7980661a4c2a9855501b247143f687f510d61f0c242800d012d35a601986930b4e010c90c85930b22154c2aa90d310d621b42428d3501de02140154c9187f632442028d429aa319bc66c4c918b1e162c26783e1003a45ea619c5530aaa129c3498c331155319e39585349867458423e4c2b80fe0214864486d8aae154c303840e84d309a49b5441180f21042433c86707f63542433d45118ce155c20383f1080a00c46e28d691b6a17042f083cb0022011c1f08c33099e03646d2886708fe12946df8433084e37249f78d7890cf514463385c10796013464880471866155c2a8887310da21bc3fb886710aa11dc332860104964e3c6e4936b086610a42be8dbf185635e2a2fc17f0a6d11fe2a9855501ee11faa2cc4111127434c44954538d321212a28c40707f637149788d50a88f1a6416d47998f320ebaa1dc4a12655300e3038414962f16ec60145698c9214bc2348b1685b31e342b44001849e0c5410980010fda161c16c5439873a1b743c243258d9a1dec1928223056d50d632b935aa837018ca0d543187161d62a14c5fb0bea1692a10c6db0df142ce8598248a83717b41ef5147a28e443aa05c36124fd438e32b90e328160aca92fc15f24be0d52a0cc01b0186091c87146a38d4e1a8c3c2540d8dbe1e1435384e2a817030c14a54058bc6091aa00c69d0d361e12689c129025646c2211c79b084534466898d1103b522ee3c781f108de22ea9ffc6d90dae169289bc79f226d18ce3cd86330dae1afc37c53ef986a43ac60d51a1859a45d2806d1a120194fb63c681ef08ea15aa9f4cc7919cd4f9e35f931ea7cb1b6c2704faf808e470a586c5950b3a2c3258ac12b015206d2586c495003a0f7a532ca651f5e10047bd4a0d941a2c3450982c116293ece7d98fb9095a3e0a532c40914c94f7e3088424a7b717a43c24b0b8882362421e4a8b951641c2507cf5d1ec21cac7b14a0d941e0b341618a0c941f2c2c1628a0ea11f493415b8661211d4f5610582b8a79307b41d450ef807a085c877811ea78f287c5aa82cd16dd3bc62cb8ef0a6034c047be8fb9097e39029ddc58b0b2a19029dcc3e100ba43229dbc60f0c814ed63bb876b0d094ece85a8f66a7631dac3ba8ba8a74f1e74346535b8bfe3fee3cd868a824f16ec25480f725c90486093800302413c962f086009d730804128805126b5347e131938e8b53181c2d44b178f1a079468f4ab386ee2aca587c3bf1d712b7e55a8b1706f22c3a56dcadb15bd25fe792897f1fe2) (ReplayFast.packedGroup 6 0xf4c3bd86590cc20f9434786a10d3e136c26f845103921a3455584f71ae2365c67e80fb090a21bc42a8417082233048788c2687cb1dec32c802d2812276c2e583cb002e2c3a1e9c02d0a9e432422f816f07aa276c1e085cb0796005c099406780ce42fa0b7d4010d3e1a6c0eb84de80cf07f4016816f0d3e1deca2e86590cba019c2d241fd805a172c2df81fd1a86100c6a441fd87f20fdc6d5416f8ef615b426d40678aa245344c0402d805a1e74033802d282a07f2026c16f005500b6033802d080a0fc46ae402d805a019c20385e10b0500b601683df0022019c1e983cb13b500b626e81fd13ca121c1e1806707a600b402683cb0832005c48d8458809b01346a183e51ab901361f683f71a6500b60fe841913ca0f5426e81fd090e0f0c033840707a6155c2a988670796005c016804d12362fec2d290c90c06074428d8433080a36ac6b88c851b6231142074867880a019c43349e580ce276c0fe84191482019c20383d3080a36ac2f089e4948315542a88a5293cb481c1f044dd83fa106426e49db880a219e1fd8d4289bb07f403384dd0a3a0744864853d8ef6290226ec1fd0aaa154426e89db13ba101c1e988670eee2fec22c85e10a7a2f9226ec1fd00ce136c26e877b0adb1ddc22892c309bd13760fe84dd03aa42fa26ec06709b607f426f8775217e114e0e884530a39136e26e84db03aa1dec22f41fd90ce0f4c03381fd0ada2792520c76f0df527962a9855117ce2aac27b8d97094e12ac6a192db18b515b603385530aaa15b49d381fb155125b69d386db12d915b636d806703fa137c0e493a6874f48dc1d341fd83fa019c2b689d58f3a4f422b6c1fd0ada019c1e985570aa6153c4ea868d039a29444f28a9b00d629024f2c65513c929460fe80670aa615545288a3517dd294603385530aaa11cc5288a358db64af24f2c3c30d46117c864848f092a0f5420d80270b4927563ce81fc8adb019c0e593a683fb15442a98b788267106c2d240678aae154c2aa85510ada07f40338bed17b204cc2678459242e195452a847317e904ce2b681fd0aae154c2a8806717b204cc86480c10aa6154452a806b155514f66cf84a709562f42099c55100ce07f42a9855717b219545fa847314aa04cc8eb8aee8267154c2a881fd00ce155c5ec865517ea11cc52a8133080e0f4c4338179009e154c2a88aef17ee15342998c5f1831019e29e81fd0ada0f4c2aa855100ce28d41e18a9d13aa2fcc4f68b9e93ab14f42b689e50a7e27524f2c1fd13ca28d254ec5550aa2432422c81d1099e477c5f94a3580ce14f40fe856d07a6154451a8c01077e2a748648c5703a227b4389851c953b15b43bb851d0a7a07f40338a3518020f5c3ef8551153a11cc29f8a5b13da2ec254ec56d0a7a19540fe80670fbe154429f8bf8946b1f7c2aa85510a7e2fca033c1fd09fe15b45c989d307a607f4099853d153a154460083bf146a315c00b89ad0796249c0338541127928d61e981fd026614f42b68a9d0a3e2e4c4e98c01077e13543bb8c29175e14741eb855108e628d45d88017135a24f41e58067124d2ec60b78173038e0efc623802a975f19543bb81bb0aa227a45d88af112362ebc5574a358eee06ec2a8890f140e28d448d89fb175f1ab408c8c8a97270f4c2b681fd0a7a15441e184ff099e121c22c92170caa246c487847313d1294e22c92170caa294c2398bf0953b1f7c4f289d588b2116c3bb92528fbf145428b877724c914f60fe856d080e0f4c43385570aaa15445e989c5138e1b6c3ef8bfd0a7a145428b8bfb039e1784271453d90ce0f4c20385550aa2155c0fe8bd3026614f45ef87df17fa2a742b684e508f2121c4ea8c4b07e22f0a4eac5570aa21d7c5d789c7138a019c57391e10e3650a452180a70879019e29980668fbf155c2a881fd0aaa2f4c099853d17be2a7436d89c7138a15b420383d30a9e07043b0851f0fbe133c28784870a1a27542a08ae700ce2ebc1cd8c0517ba290c5d386f526ba06dc2d2934522d6185c958843f17260dbc5dd809106e60b0c6544c05a32a30c2033c11900cd27563ef84790aae15440fe855517a604cc54e840707a60f2c025854115ce04646258c628fbf147c2ab855103fa219c099853d17be2a74359856d07a606ec3b0854115ce04644e98baf06f21f7c03384350796012c0268c05005a313c62a8c3693a705d48f8406783761d841bc80670fbd14f60fe856d080e0f4c433853f0e26145428d81d30aaa15442ab8bd3090e134438989c7138a153c5fe86f50ea24d143c2413383fa154c2a88be703fa155c2a88bcd07a615b40fe853d0aa204cc22c83bf13a6315a099c6550eee1dec1e9856d03fa14f42a889d313aa2fac48d8473090e292c923851d0d5a03041eb81c702e604cc623c0a522752e7e243891a8a7b15542a88b7503fb15b42ab855509fa336429e81fd229a2f2229ecc910aae15548a68bd683fb1e7466c853d09fa15b427285570aaa311c0e381c9039615bc0fe851b0a2e1dd43bb849321920cc454c8ae3176e2e7c19c8d24988f33643ce919a80cf0fec033806f1a6a311c690886d05fe216463b87f728a9336627e8b738aa615545b94c918f2e14ec84593a099170b547134c5788b2432426783d503a22fec28e4c01a48e11625f4ca4908e62fa25fdc7170e36169244dc5b909461cbc45b456d97f6))) (q (q (ReplayFast.packedGroup 6 0x33ec2d988ed0c12443c3f690d101da22fc950800d0af60a1a45fc8ed03ae07640e681d3062a3442422c005094e36549868cfb097e316425c8da70d5e188447681d70ef207643b981cd03a60bfc3a98d29108a309498381a7197e0d1c688831515a9211600284bf18b2129c6ca82ff1a521cb49868cfb0b6621146b792dd197e31ec3fe92ee908b001425f8c59094e365417f8d2900761cb43bc86210ee61abc3a9930d19f623b40eb81d9039a074c1ce807926ce22fc3e18d11012e0c540358a92800b16cc1da839b073e001465f8ca71ade4c1c612803b22ca01e4421884b108e230c4228c590c0e23b45728cfb261a43346ca4ae581da080c34a80f50fd61e9c11692a0908b1fdc8e28c8305f24b6467d4005800a16cc5779165265621146418ae519f52bbe62c85b3078a08c467d90fd108b1a548dc4005a656320c2d988ed108a0f24673829b000a434445c8aee908b211488c8aef8c123cec17f8d2895cb18242d983c5076a23b410182f9261a08c462c8d95007601dc8b280f70d26210c3d390d10fd608ac9b0455d8aba48aa571c6a505e12b6e05f931d0f424b2421c868895570b34236901095531a4c07b912686b70d6c1784a9d839e0db243bc567098a21dc4514a9b8f1605842958ca895331e7c1d747a38f460eba463c719118d29561be83ac94a7090c8bb868a94a3152ca184a41851e021c7594a3f84ce3c1a503c6c70df927b627c856a93cb0b14325878d27da11d468649e18a1a123a3f4c5b50fd1276e5898e52937f3ff460549ad81f6511a29dc2bb0a7524f62ff8686924f11943249200916b17e42fe85a490cf10f49ef84448fd300e462a47df841a4f523b2c5ff18d51d8636e83308b0b0b8419642db8eee0db207cd1950d09002e01c82130fda43449b0829f0c1216d43f8911901da1fe43fb82032112447c0f0878701f208cc00580570ec21fa207cc5850bb20b6c45a80f903890cfe3c5833e845308a43d347618d2e44b23a0c0d7012d1a0e01b817d013117469d587f48b071a0c3c187730ba21a2466b8d070b060e74161869b96860ce4542458391da0e6c1ce839f07322c9459b8583062a0a441478cf50b3a307a341ccd725ee160c2e8c39d073e0e645928b211a0e0ce4539458391da0a6c659455f83d207b44fd454f8c9e50da29dc337044a3c1a26ec0492269136e10280770f4d121e2ae855f03f9120e2378b6688af129c9b491b7116d114e349848288074e24065941a87df14c40f2927287cb4fb472a91a08383149c47341738a524952099c88b10f9019e0f291cc805b154c033855716c604cc0b984fd005906ee2398bce805b04cc29c92b502e6019c01686af0eca155c0e081bb0ec215544e089bf17922edc3ce8c610de6453c54c8a3f15c611cc1f78bd517ae47dc68c41fd8bc20f6a0b9c13302e614e42d34173805a04cc03387650aae154c0e081bb0ec205cc5e5857917721abc2a2854717b62b941f78a9a82e7169c09941398a764382026c173009904ce03385570aa22d92033c06703fa04cc3b9876f0ed600b42a7855124ce10648ff874121921e6c0e880c10f3e43a41f2813917f211cc52d43e597d611cc52541398aa207f403384030ed600b43578765038206ec3b083e502220bf4181813906da2b6a1f2c55103fa100c1f2845288072bc42398a0687cb0f9408c8c5b0806318a229caaf08e627ea0fed14d026505be0fc83ac8267019c3ce806708a605bc3b7802d0aa615444f189e10de21e6c5fa81fd08e6295406084db02664322229c5530aaa15443ce8bec881f07ec2b9416f80ce1e740b7802d0d3e019c3b7876d0aa615542a88bed07ca137c0ea8aab2192154c2a8806b13b62954215896887cb019c378802c82df00b434f80670ede1dac20c845908a64322033c16f00ce15445b6416f881e13f48a684570d1a07240668067005a154c2a78be90caa05bc1f2445780ce154c27e93d1229a2922207c0670aa615548a68be287a705d438f836c80cf019c1e985550aa22dd21e9d14d07a50fbe1bd840e87a72dcc033c067039607540ec80c107a60fbc27e868c87df00b42a9854f0aa2278c4f08a550db611cc5fa865528021e141f286f30d06171430785a507aa0fbc214845887cb1b6c01684df092a005490589da87a70f4c20c845907aa0efc03381d123be07642a7802d28021d940e081bb0ec2154436d81b70f0a1c6c2b689db07aa0efc8a684190d5e133c3ef854109ba121a1e9c06703aa00b43bd865d0cb2115c27084e307861a7c379856d07dd019e1f290bf07ca1ddc0338583265a133c22889d30fbe30a43308659077e136c01686af0eca07040dd87610aa214fc26e83d30d8215b226ec9ed124e24f426e89ac87a700b437983d28b9b2eac5e243d38b9a2c3c20383d28b9b4f349194583a29a0f92207c533081d13762998379081f496c33e43e580ce0f9420790c908b613f426e456d8b960f2c00b85a489bb195432c802d0aa615444f08bf5161e11cc2e585cd0b8a16fc52a843f0876029c2e8854c89b719741ea845e881f019c1f2840e87df2e9c1fc83ee881f0f0401685530aa213f44f0840f08be0f5420d84878d921692207c9e107821b2448d43e58d8200b21e9c02d0d3e1a8434785530aaa35dc6808d9f01f61214437885510da105c2088dc3198e4a1c6164067805a154c2aa855100ce) (ReplayFast.packedGroup 6 0xc141808e66869b3bec76b83031c450cfe14c9388828f051c078911485130d1c603828885a336b41488087056d0a1605f82b6845b18f4344422b8c264c9a114c79d09fa4f42113c5f10f1a11bc27c900c840f3b94036806b14cd075e373942c82e7142c7fe414b85f61362098c7ff101e0b4208fc5fb27fd016634f850b0929015611a82b6801f18bc3fe91628017057c1bc818a800b14ac779400191da075c0ec81cd03a6001467d930d1b2a00046d3800b1a52003c62c82f905fa320c6888db3049e226c2dc88d90fee0852007c00b1a5200046d3800519f64c346ca87790ee607340e98111030212940d8800f19060bec6d9875515d9003e0028cfb261a36540008da7094a002c694818101ee23b40eb81d9039a074c01e81250f961fcc688824f2595002e0028cfb0ee61dfc17b86fa8003001467d930d1b2a23b40eb81d9039a074c0078db30d26000469482f305ea320c62c8d110b7200f42558d66800300042c184350002160c612800b001e36cc0028cfb261a365400085830e5a16c460b8c5905f2320c21381311add003e0028cfb0002160c21a82fb184a320c21984271b5e003c6b7400b886636ba002c00b190600143bf8773060a1bea002c0051a5223b4101877907361dcc0e681d3073a0e7c62c80f500b2369c0d88181023e32fc65392f7260e35bc6d78757184a0ee403c8731006e015456c8ad304521eea08fc8ed07360e7c08f40598002160c21a8058823f339c1a3829b15a1016662c80051a5230940be81cd03a606b447681d703b20e7468883151579015603c90ce80170e6c1cf800b197e4bdc65393071b5e35bc612800f8fd235fa005c0051a5223b41cd839f068e15ec5914005800a0c0c00740058002160c0058daf000a0ee402c400580aa30940028c83001636bc97b8cbf00ee316407a803d1d7223b2005c00507360e7c08f8cbf051e004c005411f800a320c02a8c2511da15ec8a44059885235ba02ac0010b06011c002800b85aa00042c1920b061900163b9877f001500063b9877f00020014005c3010df5001602c8cfb00aa31640058091000a36bc97b8cbf073607340e98d29035a05f478d405980021dcc3bf82fb0df501560028daf00024bdc65f82ff00a9002e0028daf25ee32fc00580559a52075c0ec81cd03a64fa4688400b878a08c467d800111da075c0ec81cd03a60c0417f8db318b2344425f8c7480030f14007800100160c0c117400b8002320c007800b1b4e31bc1818c588017320c0028daf00024bdc65f85bb0082443c3fa88490f861fb486990d100ee003c0058cfb076a23b4101830318b203d43d3805900aa047c305936922c6205c6508c99082a4b9c979834d0542119c226885d02e500060078c83001633ec02085bb000a36bc1cd839f1a5200040a5910f0fea1f0c1038cbf0c260a5c0398ce7012e036c6bf4207a21e1fb407690d100ee0d1c14487ab22c6161c6ca8d6f05ba1a7c28580ef09290006641800b19f634a40028daf008223b40eb81d9039a074c1cf8c25250e32fc1a380011a21052e6d38c83001e01042dd877903a6443ca1d8c6f0fea365462c87c325ae4dbc28d92dd197d047e2168d6e813312e49b4400b8016003e3b9877f0df5002e9868d95078a08c42dd86af05fa31646b184a905ee30ec6944005800a36cc0058cfb05f64c3417e8c831b2a3164254932a801700146d9800f197e002c401881d0132320c1808d29068e23b40eb81d9039a074c1828c591a2203d418a82068133002c86887ed18e5002e0078cbf000a36cc0058c8301320c0469440998c1223b41a3857b0509002e0078cbf0b66010488787f12232002c04883c5042208bc0028db318f60c0c69483470e621eac8b18da71b2a35bc02bc50b25ad002e0078cbf184a015c6418077007618242d98bff11da075c0ec838f039a074c90c90d1210e4d841a5834d054247148ed87f50f86026404b806d1a220c540054057984a00ec0078cbf000a36cc02b83011a5205f41828c5880af23b497987bb21a215ec9b0400f801e00ec9838c24801f003c694839f0736329c6b780051b6616cc02b9307184a047c1828c82823f01e430391c523b61fb43fa90d30f86105404c850106f24b5c3d58d9480af003c694839f0736329c6b78c5901ea4c1c1da88ed0406309403c817d01321eec02887a6801f0e7c1cd8ca7000a36cc31083c5260e003c2ec874d0885003e0028db3073e0e6c6538d6f11da4c1c61285d718b2003c1b98bff03ae07641c781cd03a605e40d7874d1a220c54392831501ea01e401d86070b660ed410180990f761f043e280ed21a61fac3d387cb10522304103841518361c2c34b805700aa089c08f936702c6193c0a5833f2259003e1cf839b194e175c62c80f5260e30941b980051b6618841e288ed0bb6356c221874d0bb2003c116822b0e49003e1cf839b194e35bc03c803b0c0e16cc1da88ed0406003c42588591932105460d8d950a02111c58682908e4b147c1cd839d073e0e645c28b8d170e151c3848b8b03e249ca2ecc39b07320e322ebc005060636ca002c5b3076a23b41018bff07360e3c1cf8005094e36549868cfb0d2a21146418041117e32fc65393071ade309430380790fd247148ed87ed0fea1c9439490d30fd61f0c60d85db0bb2175c04b80b31b3122fe4228c83008200142538d95261a)) (q (ReplayFast.packedGroup 6 0x644c782c311e100660c583c3172e0064958896f1526155c0f4839112ce257c4b9897b058604dc8e48865101a20fc3f28029054913a61de83bf12090f0e0c583c325621d944b743c389d22c3c1df83c30a4b302c27f450983862f52153c64b054d0f063c98ba8875f0ce419e895286931e7c1d782f3118109461288a3e85d3209c3f742a38eee1d520c5c06b120500a61a491d480332f4419c801912c500963ce8574803301ac36e82a317a20cf40f4833907220f0c1e089d3077e217416f8901025e073c0ea8b21129a08d400c80291246009423085a10315009642e81cf05be00942cf8890831713a44e189c705d224d2014c18b172e00a44de418b90ba07541df83c115a500a636e879d10ba04bc48083c30782274c1df8c0b13b20e445cb89c3138227342ba893523320584876401980d61b74480885d17a20cf4151894d0a120efc1e18c0b0032070c16f8b21046a223447d4019825e0f0c1e089d313b207a41c8801902c21ecc3f087d710fe062c295837b005219f4486418b89d2277c4eb847b164d00a60f48391025e05843d987d703aa0dec0c5809126390066014801902f204b41e183c113a60d1427483bd077e26a44e88119079e3a0c7378e81177639fc37983f91d0d142616f8b21046a1b7448083bf0786302c0f483c113a60d1427489230a1226544f188611351142636e890112460b7c5908235044621740e7812f07860f044e983bf181627640f48391068a241c4ee899711ee27bc32787070b4224fc292816106f61ecc3f187e71556238c44588090d9e1b4487294450a111686012859f0b41241e36e890112462174097839109d20ba416f8b21046a21740e780250b3e0a4c1b4837f125922361bf888c854f088c15345a186fe168247fc39102c23072446c2df10ba073c012859f0b430a4c1b442a397a20cf40f4833905462a3c2d080b31342255c11a82df164116862d08bd10ecb0ce44b145a197a20ce40f4833d0546217416f8b21046a070c47f42a3920e1b742d089010545168605680250b3e0efc1e080b10166263c42e82df12290a8e48383bf0786302c0df80ad0782274c2d082a312b222344858561122602e44ab84ff0ec9244e27489951326148c8d788a1111246444c8490b8f3602b4485899712a2501c49e490b815a25641de83bf0172255c482c5ff26b601944f5488d920a02e448542a3920e02b4012859f077e0f04446890512262f1442e82df054624560e7846111231ddc8f4488d920e0f0c1e089d3077e2e5c5c382a3131e26544c98999132211941e7847b20f50a8e3c581bf07860f044e980b9138627044e5885d05be0b0c0e78b21137a088c293847b22be22344488809107e0a8c1d4828106e60da22d0c0251336245405c885d05be27340e78b210b421ddc33b8370920f263405880b9120e2e5c4d04bd58dba0cca5e9c7b30fae06122b3c7890acd2f464b78bcf86fa2a624d4c3c1078626a2555c39715552f2e3ba87549787013c34447c18f82455c8d74b8797862e1c4c741c1979204cc0e04bb99bf22ee47024bc988f6509a5e2c6490c96242c547890497871924327899897770ef41df8e89094e39ba5dcc4a71c1d2ede027828497634b7c9404baf83d64f022d0c3bf078216825d3c13726692e7e05f805490c3193c43049d98aaa154c4ec4b97877e0f0490b4b938f421a225c8c379234927061df83c31342302c4e04ad388b6242a4c9c3bf07862634605899293cf0da44f3836a9557193c62149cf8c922aaa491c7910f1627ba2d0c0c108c113a627484e50b4216442cf859915a6248c4e74b8d879e47ca490c78f058619ea274c4f109d224825c5c4690c924a9a491c4f712452e1e32589ca970b1b7437d49a99352274c4ec418983c605840c44b758e0e1e2c399482d905a4ae25b9c5bb24c12c8636e832e9627080401c8079243517ce2dd85f2961f0ef41df8a44953b0b7c197832d0eea2a723b2c6dd0ec92c363ba876b0df52ab63c98aac95df3a8425490a695db1dd43a94adb87d638024b9c9730172257a4a2c4e52315139e29881e50f12139c8cc923b0acd24ee32b8ada8a4b24ec292894495cb13fc61184e295b3013c8e947a386fa1e8a292c52513dd2b56300904e93cf071c3b583b08a4b14944f3493b927614ac29889e2927724fc291893a95a71b6ca2e4ad185be0c22549c6db09fa5172547c661077e0f040658460945b073c0e481b092b30efc1e0865508c1253e852906b094e42b2470c76f0aed1d6e065875a88af16dc22b48c18dba0cc40e4901881f3162c2cb85f501f105960b28129036122fe9f0831090cf1d0c39c878490bb0b7c3b048458d921bf240ec6a30929200e82c9099097e3a3a3ffc1e50a4a467a3fece970952424a3e0c377259d0d8629881e523cd0a5e30d8361052d1eee5cb8bac8827111c20947ab92b2253c16189548eaf183430787848e9b019414247298a9a219a392d16b0b4a184c15a470b8ed61ab2227c60d0c26474a03dc07b089d15ce2b9857103961dbc15a46978f3a2a3a09ec13d0af5022634f8494810f021c044861e8c171dec3b786fe8be31afc36285a48bb342d491445d785260a3c30d836c8af71b6c26f42d18c260b4215ec8e10af60af415d8a3a8af728b41638b9088873c6414d8f38876b1a5416e438f8f2a1a2a1a6c34d071e3a8417f9042871f) (q (ReplayFast.packedGroup 6 0x43ea3d8c4870f6118c6243863092fb121c86c4785890e1e120edc48703b50e9e0f18375074e469a4bdc9230df525e67e0924092eb19bc4b04003801a000c04b495d86b20b7c8a2417b81e605ec0924771a38a00e440045db8b2e163c30045598bb61faa243c5590ee232f4243895c8fff05843ff477188120fcc2028771090e35624b9c8c70b4925be31a868892db434c4358c5c92cf1a542db8c2e92cb0c544d6495d92ba357a4b1c0a7272525861318b9492bf178c300495d87e60fc46c1445398060034229495b842a1fcc3f888c322321aec2c38f3a92b300446bc495392a62f32290c52d0a422df24abc6d5284d18ee31a863b0b49255631b863f1245254e235846d17d5254636486c10b4925360a68aa8928b16dc25c872b1a7a22aa4a1c3e1209d24fe38993d692771b6c37d468d8f3a432422c81cb0d1a13f41f049398b7a1902030c061267924de046861d052524d6064802a9267029c9c34931a7123f04a0d45d181ae00cc2e88d1e826304c49b047259e420fec78f45198a3210bc4e945e58bc6082c2df86ef21d2500430d85a4816b17949ed4029816a00a200cc0190e4917c600c85f081f3006407c492f803249ba08fc019023d22d600c88b48adb00642b6492d80322fea026c019009924a600c92348c670064319492380324ffa490c0191a25247600c91f492370064a144919803234ba48ac0191a59244e00c8bb2922300644d9490f80324672486c0191235242e00c93449213006495d490780324aa2429c01910a5241600c916a920700648ca49018032436a47ec0191455237600c88dc91f700648a148f98032448247bc019221123ce00c90c4828300640a0402b803200aa2d2c0190b491f063c587c091d7083c105832c8897079422547df8f161f7a274c4af09d11eae3258920853f0a7c3d548e783d627b2113c1eb044d0f960f883e491c7010458b48e18f224a02448c6a713c10d6e084835a813316dc04c42698b5e09a22afc1f10abd161609d8584911b13f44b6487b8dae4f9a432c083281521860168c5290b700b4671483b805a34ea413c02d1b1520360168d86901300b467b4805805a342a3f7c02d19751f960168c7e8ecb00b46104727805a363a33ec02d1ad919d60168d7c8bcf00b46c9459b805a355a29dc02d1b0113b600c8299003e46c204ac0370129112e3c4923c877f00e47c643a583be19f21a5c4ed10c10c7e102880485db1b5c22542bf84a23aac12d8eb68543030486441d7841e075c1048c88853f007c15d82bf136d0626294818883af0a7c4c5878b03ae007c1cb820f041632342f7891903d22c842ff8961130a0ce432582c322ea0a8433a8f0719a23d1c41a8727063e22c2150c01f041608347898f52853f1d944b54225805a348a0ebc22503ae0e943b2896b131624ac4b283770416007c4a493650412164c2cd92090c02179a112c3a50eca007c9b2896b131625244b289810f160ddc2a881f123a220f441a801f072e083c105820d1e123ca47a4822505420a7c1a5896125aa071436682ec83af262c3b283a502f2269400f936512d625940f1921502be20f441a882b06aa252400f936504163c2400f8397041e082c112829f12c2075c4bc89190aaa49da1d2c3a512b61f944d1801f0eca26ec105853a874b083c106836902d21f943b2801f04160e941df87ef101214ec49948098eca0e941bd896a8fdf267c1bd892e877f25541bd8928874b007c1df83a5044a25221dfc7e512c10e9610582091d5e083c1068f0506d205a41b58703077e0d143b2801f26ca25ac4a4897d12560cdc29581e315360e9464b80390b72451c84347e7841e082c59047e5841e082c106836b06d21dd49fd476582de01b6104806d041609d2036c76500da25223b2c7e511f90b2e2c9859b0c01007e00f8fff129109667a683471e59007e4ae820b041a445c4ae8765289e007c12c87e7122211ac4e442598b26166c12582090416180412c401f92ba513c00f8209041627a448782cb21ae1f9e00f895d0eca1fbc3f3890e8fdf007c4ae876508ea11b44e247e788d224223f2c06d00de23e23f0c1ed139d1f7e1bb93c88ecb032c33087de803f2574105820d25a60ac400f85470383072c47041338412164c105859b04ea180200fc95d25a61dbc106820b0562072c00f8576816b04cc473401f92ba4b4c105926d041a445c15881cb0ef602d410781d10eee0dc40ea876f0c86168c013801f0d1a13948f18539092a1d944bc87e1125e24c449c89370382250a3f0c7e1135626744d389af13620e5436a878711d51f864be898b12c225d40e0c6d503811d963bd8b2a877f05d41df444d879e216c43d844d0ece4efa375c4cf24991b3e1b683690c9f186c87845a189de2e9a2cfc6eb0de21e122ccce9911e6251457743a58f16336c1d245758aea29122c8c0190e321c74a14457587e610141ff904a89d312cc24e9064893312bc256849920d10f0e6fb903702fe398a1dfc20f041a1c7c1b842bd857a28321dec78f10750ebe1f583f52055062e3c68bae8033062c00c83bd07d60fc47f442a58f222ec20c5c019077a0efc7f383fb1fed00a636a8bc880431e4c6a086848033247400c8591077a16641df8ad500320f0c0c5879d12764e44010896f0a120eba00cc01909d2262200cc18b078607ec880818b256225bc5cb83bd077e) (ReplayFast.packedGroup 6 0x46ac2c492c9258a139452985fb0fb22adc15d943d157629cc6928b2894a71a1c345806508664b322c4c24b052a46ac9448cbb07420d8c65f824b052a32f465d85fb0fb22ada14ac79b0416294c8b686570846113c8df90c30b120a5265fc2bb287a2aeca078b2e997b092c3438eb50b921f6265dc33d066e29d21b1c36309e613dc5414a8986ea2a22659ca8706ee29da5a6c377169932a6094812b0055326e543837b14bd326627284f9258a2c1230fc42f0c3d325e765826b2029322e57d8a6706722bda1f6c3f707da3f9a319c6330db20f02644c6510ca628324c5c8ed1315321605a8bf099074f2c53c4a418a4e2de2340c6810b7a46ac2f18a40824b12940924c7f85be1b3a2ccc4930b3131ae38f8c6a954f246442e4aa3a03609ac7664aa195422a8c2918aa698df31bc7da497d92fa04b263bd2ad255531d61f1904e923324644b44c6f87ea3e2a635d17b0a391626491858898c7075c2f887528f5300cc3d44c5f9c5e3d1425e8f4298bb401c20383fb1fe12536018894c98b3316477583f31ddd316e903917898b3101477647b1841a17ec2fa86ed0c621ec430d829098af0e742d286e10d4a0f1a62ac61b0f09314e1ff8f6481f31e6c07c92c10d0a1be43288950989f09c477c4c4b87f63aea623cfa107e23e3a354c6a9061131162da8ece98870fc47c44bc38f2a2f0a61dc081240530de3ea9202986b0f6c2ba498393060e32618c937087930be04593ce852b0a5487185e3283130b617a88c098530e7c15b82b30c62030ca05477d897e1df24aec30d12ba0e324cac99504e9309e2de8bfc984b17d42c488fb07193086352830c983f16dc2dd8e9b1e050dc61b88719178130762cc8a7c932b178c4ca4127829a049a60cc2df0719305e156827497a31c6438e88b48f630e6c3c287b117a1301e38c8370980b0ffc2028fe898033fb41fd900497ff248c37b4bfd8eae19025fdc71f278505c6179837102e205b44884bf78c7e18dc3704bf589b249325f9c41d21912fc603083e097df26a4120474798d2413a39ec73d0e8d2fb699b81cb287e16544ca4beb8b5e43ba5f4c6e10f092f9e27e806107b92f968378401215d2f8e36e83c097bb1e4c4c94bdb92a21be25ecc6570532007c1cf879b12461e12123c98b048d2f5e25d8662946f198c25f918e945f28dc4fc8339145d2f4638c85a48dc7157437185a4979b508427f4bc983d627da5e2c5f127392f0638e85a4949728f42348a4a977724b477147478e8e1e120d1c1a30ade07fa5d2c16718212a965e08aa506722e925d9cbb31cf20fac7434bb388020fd47374bb19d0a0fac73b4ba987021b9611580e68dc31b9437085a48c3318643c24ba78f3a15da5d1c95106192e7630e917112a24f82168c2d105652e5e30985a49727163c6b5843d070245c23a2c73b0e8a1e12509ca1307e20fec8124b8783ae23dc5554b7d8cb62414089829496cb013c98d4b2b9fb60ffc7ef4b27839a07640754b1f8eae19040278ad2963703ac0ec91f896334e948464a45886e10c41508a44962f1e6c4a88b0f92461be251fd17115dd0ebe1d78a3f20492bbe8648a4494770dbc38e8972946728cc19c8a3a95cf4ec45554ae38e2a2aaa0d6c1d703a2072c49081ac95ab17246b54ad394221902555c6c715371e4c3a94a93851a25ce0eb821f12e506c60e881cb03612a3e3ba876b0df12916a0d904e832f06840cb81da9483075c05f80190cae45b44b8898f045526360e5816480bf020c92c8083131a066c02f8852947f10048194a2b873e0ab42f18a10942740bc1f590269423248c47d49ef8cfe27ba506c951273927be0eb85f70b7a1a044c785a493db040401549e98e561cc47b849e391ee1d424e7d205259527364e789cc93bb27743fa49e18282138a4efc04f11f5275e23789d693bb00dc3e687c32701276698b821293af118c5d149d18e621cbc85149cfa262119c5b249cda88628924e5c065056e2e4c9c949c98b724daa2bec0db0afa27224e3c5b50b723aa206dc0db00723c044e349c981b601e49ab89c7807230d204fc09f0055056e303815a92df013c1c6496d8ca225ba3e4c37b0f922f842378bde915f0ddc55f47c988ca118c5fc477188ca2b9a212c61908490d9e1b38294801f1824007459187462e7228dc92d0a35114e476820319da33746748cef08a633922c4c39b0b221e12092c0f702fe00dc4b687c90249140e03c877088a716c430383b90a061a4c457858910aa21c422949c582e2270e0b6802a938319548f74741805e1d024ded1f911e1238623788e09377326c7fe49b788ca113497c49b3936611bc2328a11163a2c624d9cb1f1426118c58e8b1a9363461c309843e935f171c00c49ab8b7a3c924d4c05f00b6076a4d3d2af0925269625f8e6d094e12e481f8c872089268e0c881da8cc7198c4d18e9d097239ca4d1c4a1094639f2331c6631d45268626c8c68933f1c241bc83ee91bb0ab483e44878b7a23749db4061890e01822f2c4870bc902d624380b48b3f121c2cf4757890e1d5a40ec4871039219e2438866933b121c520499b890e2b8a085c48702152666243940c8103121c04046a3890e1a8a4cbc4872801265624390b29327121ca1c4991890e4d72352c4870d49214e2438852931f121c913498d890e42c24c5c487230123ee24388fa9313121c8744981890e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfec7ac410586160414488498f8d46123a4a5c309265e0c4243bcff907d63fb23efc0630bf51e963038b9483fb4ee40fe46b780924d4a051c0a313aa081a2f4c14f1ca10ba68c3898f22e10a7e1a182e9042d091e8b4815517bd0886a0d85e882970f8484793748147028c66883630dfa459c42286af0d8e052c5828a67160e2bfc584878d03d614b4a0b88ad107e0a7c57d8221048e32fc1e2814d10ed0a7e37e86c716121abc89b8ab1133e2be435b8206848f000480a8d9d053e2d92110cafb0d8e2c24533937914163d6c5ef87df16060c0c57c86dd1105052e05186fd108a459c30583630002313c64b915b04420044123879f22222c0c0a5924d0f49251e4a38b0512962ac45848af9242228da4a4c6db1025028e1b18cd1040e4ac4051915b0b8618042f185e108d62ef2051c3630146081c958836319a217bc6638afb1f3611ac2f1860104362c0c2e08b07160a238445388c90f562bd44a48a59038621749354cd1852a081a5efcf5b029a38fa051c0a304da2f7a663cb05198311bc5834a599982081c14a8b13198e40142ba85e1283629640fe4cc780de43fa52cc95114b13306103829514ce2a7c802826704b63bbc790915b283615d22b4cb05160e2bf4558856915fd0afe75e82671eb1027e07380a5013d094615f826d04a1296636d92af0df61e7c58145e9a55e0f6c52c85e90665325e64b915c997f425c20383fb20d9325e138825b1e4d313e64b8267189d32f696d843e99771b841974cb386fa44149744c9b8b82257a556c01307952aae30b861b13111af6555877515590ae60e882b88d6f0df40b7457f8d7a15fc35b4c99a3820c42645c82906852fe60f4917497bf099c75f4ad78b823c924e1c0bf287d0db6486845886d70dac1b6828b13852ade222843f0a22109252dc59d156d1c8639083e0948f46cc3aa411d95ae0472129c253042904260848a4714b611b45ef4a4788d211d45234b4d8ca613d45c08b4d16b52f865b88b5506f62b12390c721016929765bf846316cd198e3318f5e8e9b1e74340c4350aed0136026851c88d70a543a6864c832b067c0ca81da821329745fc846b17c1041608281088cc719ac7b042bb8576198c25e86808a9f13c42a74c838b8a1d5c39b864098e31e4c37c4c618a72318230cced9132d185630a861898af01948e9864c953f490c54f8463155d142e4868b1c8923142c248487b97ee16260328866853f0a7c032864d23a6113c2c48d6a848f264c123458990f624142c44c258f262c3a60cd3e510252ffe3c9875497d30e745f44beda06e38240be8e9097af30f46668bc3897e259a581cb0319151ec62ca858d0f612d963369016962716542c6860087ef3d6c7aa83f71eb12c467b08f590cd63d7a581ccbb166e0cec53c4b01862230641864af18d8e1d62574ce3b097a3e8a37bc7750ed61bda538c1d1056929ae25090a691a729ac1bb8a708f7f4b6404b87bf11a52b7e7b18e33097e3d523b8cae90ee22bc214fc9b1053d2ae67d98ab91ef612e47d645898f26162255cc4b3095e3df255bc58f0c812ad6486845e9567241415b4aa9809e1d1202fd33700bd26be4d889ae929b12ac4a6401993620062497c2ab17d9244e14a8b6482f700dc0bd48fd8b6a31ea38cd2d3125d0f1e373891284af26c447e425584ae0952127c719078d0936127824c946f0794892463b8c760a5403649b1a89e01b24c5c223131524762aa926892370ee4589490789562aa247fc37924bd1e069b987808fb34bd448342c7858e0a923d8c59d13611e6e2f9905886b70c341ad83108d130cc497a88f28d0312945eb90688c67098c76445fba5ea24721f6c5f10df5042608481da84af096c476425591da095c667424f91da093c12a8c6c87cf0fb47f483e71fed093612688ec8beb075c48444df8f361be212fd3d904bd134e2698adf06f60dd458844d395722acc55a436f92e20dba211c2e506d10f1e173836a82630a6c09841418282137a15dd18f146e468c33140218bfe32343198020852b1f6415d91ab0cae1e6c21194350d161a0414a42bb8f360aec2fa85ff0bc645dc2fd86dd0d020f1c105868905c6240a15dd29b0576134c2fa85ff0bf62bec53387b112921e6c344806512063d6419c8af705c62c823d8c5f50bfe0aec5338ab715ea4a6c57d84d30f3619fc3408af7067234247ac90051e2e1ec479b45f58576246a269c79b25360aec01684d321ce24f43448afb14ce2c2457a8afd00ca07a423180b9160a4b2496284fd241214e45808ab1160604dc47f44d38576246c15d85ff1612134c3408af689a717fc15d8a67156e4a6c57d85f506722f0c58292c9258a07ec27e843323d60f6c26983fb1fcd2f0e94d82bb15f6118ca078afd23ae2ac255bc2bb1931246e3cd868b191232344a446e38dc61e12475c22311da25c44d44653996629e2225c379089509461288eb704ae3ab2128c26304a116264918bff0e6e1e12126cccf049a31c2122c9a90489028e2c48f5a813b0274051802a8ca3326c53c42bb8f36092c15d86530d021a2432881c311d6420448d4a5392320cca340c5f50bf64ac436e879b073a19fc3ab80e70386029c4758c250d02315a329c79b0d16194c15d86dd073a1a1c3ab81c311d62f6a15dc79b2722092c64182bb0fb318f45e1458984c63b2a15dc79b251232ec1d0824b052a) (ReplayFast.packedGroup 6 0x18dc1f64b9b8d360b0c9a442158b720852523c06515a5275e14a8b5d0d370a5434d4483852a2a7c191833913ae0a5454f833917422eaa231c4630905278636d89e094070c543fd492792ee360c08c83ae8a9f2d4c5928b370a9e2d5a468cbb5177e249c5cd46b58b6203b446886b4937716f4508405f8556017a4d3c9a71375200e6348a0304911e6e401879a861f291c1874db38f2e151431f84e8933b25a407180bf1339303e6078f809b63152c3ac470b8eda1c2a6d7c46f205136ae2008f809b4f0a4c147861b273517d630d8292836707cc0d98129025617d254dcb5b25da2dfa4b5c96b0586261237bc1d7263e1bdc4aa8a9a899b1b342664da588de2b326d0c437086a1d626cfc4371dc1349e041924095d72bac6934d9b87ea38026ccc3f51f09365e01182e51b59365656593411581364e3bb886523a52cce5998b5f05862e0a459c8b316b90ebe1d78ac09b030a546c04d8f852a2a7a4f4c72f13d23efa6c5cfb70e5a3ee26c3d30f16bd360e14a93f096470b0c55d8375164508ce2ea82329b0301945aa8b6f050a0b0c5944425927e10943a845f5835217d40ce47538ede1ddc3a94d1b8bb24eca62bc0b507c12f5e5eb8cee96c3124c1864b1996de11945b04a21852a315a4dfc9bf09b126564ca827e875f2884566426592fe0ebc4f582651a362c626b8cd710a5e14b4567497792ee2dba6bfd30525d60c2260fcc1f227135f6363863f1add046e218811b219135e67ee8fe5094e3f6a6bbc20b00c600aa6b8cb810a662b2a67bd3c51d8e243265accb51a392a8e67b8aa296932d4c5618375169135be0eb88f717fd35b637184e29acf0fac73f4935926a4b842ba4c5398a63da2641c32d066217ac8de4bc98eea1dac6414ba188ca2e82295d2a30a55157e2af8bc8952b157c54a81e714713596584853116092a562af8bc9152918ce7bb86331f35015603280552725358e11a926c9ac301949c9839f0f0900a65ab8b3716b200a45a34bc983de2f226afc54b17fd357653185890575356e25c84a11f5534a606c8de094c32ccc55d8b2308962cba4f8c9f114c118ce25a8e3a824b378c7c98e3b024a3e7215fc2bf04da18ca502ce0f01ae3e8a293c5271409348e984823d28812d965b28f7a991f323c06f8d2299af3e942538fb889bf248c26f4c63a0fe0fd484d4a33946627f25bec7e716f92a4e1068a9292b71cb44ad475b8eb634a2129c5af04a52ace4d88ab2811f02840474bdb8f3a335a497c1d1125d0abe30b82ae93db083c4f64b97841a2e5a4c2c06d052a261258fc295163d2e761068b9c936f19244db49bd964e26f2515c20b14551f1e0f087c696fb1b745ed4a9396fa3b4a51dca931475256e2d8895a923b0e5448e4b798f26318a323c2e706d5191632286470fd514ae5c08b790a562b2a525cfc11485254e91c8953149535665af8ed51705355e5998a29058a2e0a6a8c2a3263535366ea8e17095638426a4c2b705a207448be43e397e60f8a4a9c47512a5276601c89d89a8b4eec52d80189a8724a40d94d41a75e07549454bed8c2224e222bc4571f310f0e1e18bec92cf259c7bb4d3fa16e3fd21f2cac115962b341f289fe9a7b019416893928fc3287c5b08b5516de3bfc3f04d3b80ca0acc9c94d35944a2dfc1668b5a9a67400c8058fe908ae37ca157c2af287d096612c8f668dc71db437146398c7215fa370c6e11229070622c81c108b5345e864845b0cba0f82575cd17097a128c7464ae995d23e72526cfc127122baa092c1251f3128f65268465147934be1f88f909a5b101c7cb4d2988b2116c02d8eb09a03340401b803d1bb1340670f80391ba10f0e68083c29a4f345c84884ab1d21348e06c8de49a433e9472084ab1f71345e74b9093094a427a689cfa31f3a128c7cc4c0784ae0ac40e88c06818b031422f4d119eee17cc75e479b8f363bba0a0c7d518fa05025f9c02b018a2fca10ad313042901c601980709a1f162c6344d0d87fe0fcc7b94d0b897217ca683c79d229d162e3ed858a87bb423c06380cb07b90bbe12b82ef197d2b7673884011d25162e56e941b0b164f8a680c1810306374267dc0d71bfd339e12b92d1197f13b41584c8f9f3a035c7044c859ef23e0c2518f7c979706744ac48f58f1a23d2575c45b08b203246474ae1899e124a56ec7db2836095c77882b084df09bc75e826b1f3d29ae27682b4926b32fc204840507fe4172062c0c51269280e02d845e85471dbc151494f8eda2f2a287c89119ce3214287810a833b06740c981da89d323dc3aa449b95d62b7450187e115c112663b5908a86d30da424c849b097233ea24dc49914d641c21b4c94f09d241cc24d90a88573075c1278369120a0ae2247c48f1db2263a67ec03b1bb11b8e3ba877b0efe1b8a67dc4a320c526ee4dd930899ef099c1388efc86cf022c1b34cf584fa4702673c1d103b23212635c17507a60b946354ce391ee1d4a66dc52f1b39336600a937693a72fec49b89d299af1b6c9494a4f992e2b02524ca03149214ac527487787ce21da5cacb9519130a540368c891ff50f561ea84fe8c4b2a1c3128b5e992f297c19c8abc97bf2f7c4f94c55a6f6408c397901c989f2a0c5ad833916812f7e9a58a1a977b3dc47b7872b1ed52e562ff8cd08d531aa44a54b6581ae37ea4b3ce3b1e9a259c7d14af5a60e31549934a599eaa)) (q (ReplayFast.packedGroup 6 0x5848c1417182e20b4432b85c9058e26c448286c30eee1dbc0f387550a9610cc32f8db300ca1dec9368165073e0ae402482f9232d0ae639186c306161aac6ae895304af3ddc7d184571bc5079e2e4817105a20b1c4d889050d8601943bb876f0ef608fc0b282f30e9e1ab40f382b10396030c12b915b122215dc24584ff0a79095e17f85c913620bcc3a7838b070e0dcc48286c32602095c15c824714f90ae62e489b10c1a32ec32b926d0c4213949ce917925224e742f782b1015a195c321926d043a339c24d8a2f154a078498188d084af3d747198ddf1eaa3d1c3d68f6283cf17244d8817105a22414163865702ca4c143a78b9282e317240b882f307022e5456a8c0682e305c402485c913622e540f382b9061635ac36189051a91079e0b88b95009217240f382fb05ce095c6b5836517fd079e4d8839f03ce0b9c48282571ad6255443341e785720c2c3a48d6a82e317244d8839f05de05c43b78777120a0b1c15786c305ce0e043aa8c8106d6073c5e5830a82e31724177828b26a649b40b2839f0e320adc0b68d9703aa320456a817105fe0dfc08781e70c76123435187a1260a1ca20f3c7190b920bbc6cb816d26a6320456a85f704f905c62e482ef0c261c640b68c8115aa27bc13e41658b9226c48e0804502ca0b04115861301061c541c081e7176e213421c8a9302e1079e11b82390c8e16920b2d1c1286a05920b8c2d10e320adc1bf898c82cb1724163934f008a47044d886210c824edc9dd8d4514b635ac21b8611089e3f0421c80ad03a2072c27680c704ae213428d816502e209cc11a913706e60c040f392cd02c70e441928b83144e2a145b38b4f16862dec3c581ed026a155c19c81631a9d0c961c882cd13e6287450b8a2317be286409a81e90aae058c3dd41e794f22d7c5a38b5316ba286c5ac8b3703ce1c24324846d02c61e1c94f891d0dfa2d6c27e8b56858f195c98d42c195b210dc21c91c10b9226c41608065120a1b0c151838b109a4eb413992cc858301149a782b514d621340e5838b02c9089e52f82c7159a0b045658021159e1e240f5846f11ce22b441f8db5064a2ac411383ab0c162aea192cdb525620f9419282c708aa2b041d78c97089b1b7492843e5864a36d41608acb00422b3c3c482c7159a11bc47388ad107e229441084f903d6115449583e515820ebc5d6828523a60dcc1bb8223047208d455f8abd051a04d41908951175e0b54167432585822b2c0108acf0f120b1c566846f11ce22b441f83e515820c945fc43e5a56236d2192c2c11596008456782c7159a11bc27c892b1582365464b837306ee1b7455f8a9d11061c7411e876b17a22df2163c29513fe0b1c0348ab0858f11549ad402185822b2c22a892b158a13d419289ff089a4a5c56082c7156200841f28c97077b0ef45ee42c7867a0b1a226c2c1177e2b2a192cac505822b2c5df915105822b2c14a8acd0f1a239c456883f114a208427a81eb08aa24ac56083ab15621e4c19288bb192e264c1dec70f0e2222d45f14325852a115449583af073e02fc142823504722af443e8135064a23ec2fe83c087570b2419e83aa85830ecc5608db50daa133414a8acd0caa2b1c3638acf158a0b04357865d157611541de8c970dba4cec22e8ac308ca04dc3c784f1017226dc32581e9089a0534200883510ea23141d484c50e6219e222ec79d13260e7422e91c7163a14449268721153a0d7459043bd958a195456384f1052a2b343c7865d1576192c0f482c1026e0eac41c883d10fe218c42f83bd171a17bc44042c18cba2aec1d98ac1075e0b045d544cd8cba01ac4ff8295099a4ac41d74881958607ec5e3874d18b921f69588a4e899b01ac4ff8295159a1e74562865d157619545638455125601bc55892b1158207a42668c97073a1b744c9933b0df217bc97085fd0bf224b447d8ac9131e2b3c23d8bd1157e0e341bb903107e20b0a266c06b13fe4ac456081e90cba2aec14a8acd0c961e7432a8ac7158a13ac09b8bf9107221fc42f83bd0bde0fd426686f890bf0fc46d2465d9b6a197436ac06f156119761d98ac10caa2b1c09b8455050a08d41118abd192e13c436a92b3104622049df885e8cab13f403589d513fd182e8828ac088ab1e0c3b7860b177e2b2c52f88a71586195432e8acd08e627fc0fd93d10452471c06091fb18c211542728ac7158a147c5678ac908b604dc23d83cd17e213240ac887d1116457a453c46708ca2ed2305c8a7159622bc305885fa3da2b0a305c8af14be229c565885f09fa2b1c09b84e50c1617bc4648acd00ca190c495806f156217f49588ac10f1e07a41de8c97136e02e45d08aba90bf297c6da88a713aa2b2a305ca5f10be196c55d86591586229c3058aca90bf297c4538acb141a197c32e8abb1586182e5ed860b158e139409b8b8d079e2b1442f806b10fe27fc6d2c4c908f631845644a0d92562832464c295115f27fc0358a5e914f158452f8acb1b6a0a5456688af09f2229a457c2951b49229e0f5878d0ac201943bb86430ef64fdc8fe88a70c42232433d85ef25622b046ca82a506e6325c5738883115e2b3a22aca5f0ede11548e38db488ab297c22a842f263a36d603589fe977f36942388baa976b2b345d5c29513fd062e27c846f031520b602180e68f5720b490a42c385864afc3d54ba1a73224121f6c79312aa) (ReplayFast.packedGroup 6 0x1b3c9c9825505b72ef44f48d8a84ab09547b28f711ed612e45b842558ca601ac51440c5801e06440cd804300da04a4050802b135233d400781910336010c0368129014200ac4d481a704aa10ac5d380c484ab10ec13e915a847f04fc19640c5801e06440cd804300da04a4050802b172a07641829137272601849ce80c514864a62118c2311a7e407a118c231201e129c7f74231a16e128c7f541d980da066c007819102520be417f8043010a0426050802a810b26a411f82db0e31003e5ca8091021202142c08b2703b210bc17f93070462160c394839f073210e49c98cd519de33346558ced19ba16dc1a3872d001d0216042821104a90216108824d0122042411885830ba61fd442487ed01da069439480430c5223b463e812d196a03bc2c8808512ca368a2c8c04111da129c5018cf8850f33bc2538ce484ab0424048859083b3024408485830e5209540ec8581050e33bc6858ce8850f024408481d90b02160c39480430d02069414387310972128463e8da28e63024408481d90b0209542f98582850f4c1c47681090b06238c3f690d10082095404882310e5236f467f8cc30536205c6b984311b76182468a8287062a00343fd4681821202440ec85918e5208c418441d983b24c1c048810904621ca4476877907361dcc1cf82ff0eaa16446678d1d1a0a32bc678872f05360d1c5c74591a60e23b41cd839d0b2233bc6668cab19aa0c541a3872f1731164698388ed073a0e64340831519920a6c6658cb10e5e1642340ccf318f232b20ecd307198633a417f8d1518f234aa084cb270d022e541cf83990e620af4394842b19de0f143bc878303b21dcc6cf843526aa33848648ce90e560422340c773039a1a02398c8ed04464bc413e4729860a1c841ce839916061c844768223073e0e641688cce8e4323b411182748dab31547f28fe10e563f8a290c52114822e0233cc4f71a49197601f88188caf1e0c3b7877b0cfe309a32ac3dd02cd193e022831088b71164157845a8c8f1bd43768c268c77419c83c84ab1cf5182e591891e8bef1824894911e8a23077c0f18a7889e300e4400938e899b1e7c5c243e58d26476216bc45715cd06ce92681671005067e0098b0a830317fc051411f852a01b408f898082c7172c2e7412784e6257a074c267024d039625881810241025e2dc803304ce085a042c0851fae101c7e840859fa213c4978830d010a025c8ad8fc8812f025c1f58fca812f02148ad8fc9172a10047eb85c31e4902160428097127902167a880851a0601940b182731e2203a44b480e5050a067c185851103663cc43ea85d6833f02147e18d0305ae05346c18a7303f20df414d899d1e6103a60428def01ae3f0c0748fc31f8a0e8c54c8a1a82c702146f780971fb23f5c336816301ae289a0b1c0971fb219b40cf8fc2810b025c7ec8fc3010a0a540b1860b04e63d447eb866d033f2a140a682d71f8a05bc1d18b5c82c7058c16b8f11010a3f0c7a88065050a05346c18a73196613320b1cf11010a0a5404b8fd91f86340c7e28f5102de01941d18a79050a2d74288866d1e623f5c327863102aa3f4a042c0971fb23f0c5ca860b0bee392404282731ea23f5c336814d150902165ca80850bee0c2c1c283e502c6067a1f2d3931ea1067e7a880650565058e2fb8e491f860534042830b033e0e141c5837f03560dcc305821f172a0114974808307ca2a4c9478f5126be49b438c80ad24f6058c53c45f7810a2e5404b8fd905fe069c7e28fd50eb21cc489b8b8314522d7c1668f50810b055c7e1808505ae3f147a883a30bee037c7e8408582220c2c04b8fd9172a055c02280ab010a3f341dc8f31040a3d440328227269e4e4c1be83870766355c31d866f1fa118ee5138b4f16fe037c909460b808a456c89a8fc908023f5a288cfc51f863d440b78d52812f025c6f78511086e3f22288c3fb1fa1025e7a890f3012e3f0c2888fc50746035c2fbca1b13ce4a5c89b91b48a2343cc7e180e985ae035c97e40978a2203a403985f71ea20a54332824b1f8600bc06b80970f7a203c16983a31f8a4bf416b45f78b9235ac2fb82d707161d3c113817f1fa917de07485c91ad61444011821d061617dc2a5812c8bef17246b585110c2608246818d51129e2b4c2fc83c081d302442e492851b5a17dc6b580b719020e0411381c703a23f140c18fd5085a15147e880e9149517de94285110c261724104829502e208e41398b168a23184c2e493530d6e004c18592851b5a502c6178c8117b21902278c3fb1f91133614d8f3085a311ac999424580ca091476e937905a20ad40e5901885a309149bc8edd00ca13345e782d0899b296c9dd8b970b8e184c49c824526f23b7403282ab179e28fa122c06501ce10c421b82450c264a1c49c80bf15de0a12122c0e723822c9c4b893bb1442091412884cc848b019451091d303f20912266ca6700ca2c1c31080a7086210dc21c822705424ad46b281df15fa2c1487f8b8b0802416a1b0c70906f20d82262c07926ce48bc90f449b920a41f2236c66b0f49115e0eb87930bf217f467144558eda2bb21f2d32707c9113e3a883ab0e221c3c45a43e5985e06ba1d7cc851ab6335a1d5ca8f0ea10dae01c932326d90d962dc9313042d0c964a5830905ca0d9448042ef84fe028a163c03f0b6e34e2160c0a111e50ae627c88e083cf))) (q (q (ReplayFast.packedGroup 6 0x3041d68209008a242409480bf03a20404367824d03aa0a545a78a77168e42d419c913304e60cb459a424d852a2d24232891e845f09cc89941d3a0d6100485541cda5b6163c8bf409381261e9a007c7ad140227c2000c87d199e003c98281cd19d60004677800f25e230f44768c6d049a16e44e487ed0fe603b446183e519ca4c3464f8ccc8003073467588ed07360e741cc86f30002074c126822f02aa29a453686c7062a234c66682f719a908be39081d3839a33ac36f800e839b003c4768223073607340e983990bde09741178ccd050e0a4417d82f704ee335498886c709a50a462f7822f199a0a1c61e930d19ca23b42ea800f19de16ac1f284ab11ae23643e687f704d231b41798cd5187e303421a842b086e114a143c2fd18a108be007822f25d63272117c8ed062a30f4476825d0bde088c1ce827d1711003e0078583050e0fe4670400f850e17bc3bc87730efe0e6400784e91ac1003e14a88d10122003c1179307050e17bc476839f052232bc14d8d090ce22cc2148c399073e360c476839d0cba2e6c6288b2505f60a6c65642878ef20e6c3c187730efe0e7c1cc8347050e0a446629307241a1a1488e8d6085232c9c1cf88ed04460e6445b82d0850f0d1c143858311da0e6c1ce839f19aa32ac6538cdd241a4c1c148828f19da30342ce802305e233341ba8315199d0dd61cd839d07322cd459b837506ee13121a3c287068e21f466a8c3d199e1de41cd8399029a4c2c3298af3044e1b1c6af48b78bfe4e4a1a3c2870b060e6c1cc800f068e09344708cd518da30345ca85bb16e6422403b87f50f86487c0bc891f08e633821a3c28711c20be4476839b073a33546668347199e0c5459a4287850e21f63bc87730efe0e645ca8b271ac119761cc839f1b0623b41ce831517362cda143c8e3187a232443e858307360e6498682f719ca0a1c67780f70b6e43f442388c30cba22dc0bc8723071921f661e858311ce31b49d4932b19de1bcc43e48e78b060c045eb48e38b060fec67088e1801e234688e87790ee61dfc1cc8b951ac1232646488ed04460e7c1cc8ceb04ee0b42464c30118a122ee2679342917310dc0da48af9bd203647d048ad81ae037c70648a7a05a10d482246838c0e01e479d922f0d05222e50280d901be37aa440cf4d1e5a3e841448fa290fb160c25a800090f70a54493487595ba3cd42038adc90c70fec6b3485fa2e224dc1e98ba48c1339d42028e7085131cb42d8860918f622e486880ed0d2a0a222acc3b70ab1214e1fd8e62909b2924504852914ad20fe01980311c3d20be6be8af09033099c9724009a5ca00243d447bba20246f22d1c7e70f75126e106849a83cf14a40f344dd8b4613723a6c1fb0e99159e0078852884714b42b3416d82da108a2afca950ac2157a122c295048902ae02180ab101f066c00789a2820b041418841419b520502400c1d71a851ffe0078c3a89bb165c26e41fd8bc207f23dec82f18d51cd61ce887a8833106415041618a621e340b087070ffe19bc39a47bb8dba243a2b3c1eb09ea159a372c6c70dc91eb60ef81e103c627da372c7970a8a1eb437287548f5b151438a819e8f4b35343d28131094a384a3d2c4a3097a374a3b7ce250ede38a42528ef68edf128c25e8e208dcb0e040cfc22b22e2067c6d643ed93220fb2122c2450f4a184c3b780a3138603ac0e387ad1ad62edc11c8b97118e1b923d6c245175235aa122c76f0c26171c2e4863f048a1e023b7c7ad01ce08ac38a87a5017e1dbc03282b7073e18c452247ad8ede184c56a8245927209fc12247a1899e0f723b7c7ad0c7e1e943d680e702ca10dc3dd84390f421dbc2ed92cc8f430834309892304561c543d2839f0f420ab43a28bfe8f77184c13f82750b7a28aa3d6cd6b0b8e184c49c92cc8f4b4a1c07347a18b8a1b1c6b5476f817e2aca3b6d42522a91cc648682a08e534e7c52e446388c6500c3944463852a118a394c29516fd1bc606c8f9e8d3b089c6b88b710a622db2345d26d0bda059a340c30d117e4c22098c1311d2d049e2e181268b231404601413182620fec73e41319d2e1a0474b85910b822e546328e5b0d160fc474485e118b6180434e842b08a210a46eb86311d520364378820904e62f447158e4724da19bc65381308de33a5c2c8869d0856375c06c842918ca170437a83f11d12316c22885e11cb61a2c71489c7211238c461091868d3b16442e08e9707e23a245ca85e10c023a2c34e82750b221b7e2e092fa8d3b16442e083f11d12316c2238b950bc2180472d868b04e6391c7148faf0afa375a345c5910b822e54125825b12be38aa098c1311c611a062028ea08ba708d45ef45919d4e101c74b458189fa4f922aecd9b1c1513a63b987830d15137636f8bba87c307440e581ae84ab171403185ed07c213541ef8c9504161bc43ab85a50d3a1a842ae8661134107662ff86f50bf213a43234109a2f215d2042c085018b1f5492c408585fe076404281a7060a0314a18930502122ae416d8b70821345bc5ca9392818b05940628043238204a40cd819100da003c13e89a90211031617f916f03220be436791c1086e021413981811a7a1e02042c191034e0be417f830500da003c06285c309ba09cc9788b95010a095432385f91add0956a188254810b04a40cd8191001e010c490808510a632fa12acb9522de) (ReplayFast.packedGroup 6 0x7cc654810488a70dcc1d08be11dea1c5456c8245051a2de2158c0bf050a0ac41228752884b2f1426243bf817e0a1460b82b0875720f445482b8871f4ac45aa430f8b6a19a20e0c6c7038108b613a80a283834c14116854503820eac8fd942b0f2e15dc0e5830f08521d441c7892525b6272c199438f861e151421493250f2e15dc0e583ab08be2ab4212430f87564b6c3cb85450aee072c11681c123f650ac1878da11b3e10dc4328faf276a0d3c199cd210d0a38f42518130861f151411681c10ede0eac3cb857100662bac8fd806d0e461e9422080d90c6e18f437283f1080e0f2c0088015071e317c199830f0e760d1c27e85a52672182c347824b06ca3d021c7c3bf0496081a1a7c065056a4e4a116c3ab045a10a46488ffd260a4b6c186422d875615143cb893f264a364422941c183821514116918d078108b61d592db0d45070611687970a8a0d3c8fd854928560eac2b892f109fa4c141e5830d0622004400a838125c20e749d18621085207043f0434f97c60cce3cb85450aee07241d5834f23f601b419986370dc2326c5ea4333a31a278c2f18332869f47ec03685450f2e18f41a7918d13c615dc2f19256869f0d3c1c746a387560f2c008822d0a8a50ac3cb91fb08524f1c2b8857709fa072c68b80bb017a3e8a116c797069e08b205dc0bb14790eae31f85450f2e172c2e083aa8d0b348425284bd1f5505260a4814d17a50fb67d18e3b1d7a3e642dc894c800300041f646718002504232ec00112f9191e000864683b300040ec463180022f9a08fc001023d18660008a468c2b00044dd460b8002315a247c001091d17c600089948a1f000428745e580022f2a0cec0010339175e000898e832f00040cb4105800204122cfc001155516260008bc88b0700042c44195800206522c0c00113bd156e00086148a43000430c451180021d12274c0011551134e000873c898f00045f744c580022842259c00115a512ae00089a8892b000458f406180020182240c0010bc902d600080b488cf00042cf445b80021d5a229c00110390fe60008866873f0004318439d8002266a085c00102150e6e000899881030004040439980021a8a1bac001132d0d1e000899085270004352424d8002156a106c00111f5076e000898883a700043c241a18002076a07cc34704fe00041a382fb010601142d183050602083413e8a990cee24bc14985950c3618742cf83750c2603e46d3828d046e0e6434b928f034210d44bc81d3278e290c2909095169a40da0e9c2470ca609347b58f6909622a820d0c00101060114106834703a6068447c894283a729949e383630a42074a1ccc20d125224ca1bac08306020bec02290df06ea25c42eb437580020d1c041827d0cee0a4c30d859f06022a64146832d260a233a149c20d052608e44a8434780020dd4106834686eb1bcc05142ad80020ab42f2434795561b0445a404d8a9a10bc02642cf85aa1abc167400b8a620794907911300150cb611382eb9512361a168c15521750a5e48291d28523077c9fa4287a836049c8274277802a0bac344425fa30e1a2c49b425d896612d4098425b84b609b412f425b84be09c412d8f0e837700042de86ef0dd217e43ab85f117f906160b3893708b5000e0c28e6d049a386c73180031cc2181c4ba8e348007214c72e842b1b9a093470d81851cda000c68f8e3480071fd43e181851cda398c8a58e2d049a386c2da8039189a398406c800301361fb443588531cba06ec73585c1080a399c1f88e5f0bc2461c3479207037639ac4298e5d25c24b8c2638e650902121429484271cd1093642993051cb906ee2038e62830b06142148e611cc610dc6e685c71c6a101c1f88e6b1cbe0f2c98280111c3645e413184470af9061673183fb1cb9049693e8a268213075c36e8a9d15a2220c11e86c90d822f0205dc467037501a66f18e3b1f3a16e4034884b26d23ddc05d80bd1f4102ee39580ba817b4c1475e8e3b0d5e10dc6c484331bc610a400a8f9d15d23e4c092807900d2216405e85870d1e10542808494817b23642dc86b880d305fc3e787c50fee02540908069139102ee2dc86af238a47743f985870c0e230c35d8f93084e2ba2056c90b273900b698281cb203202b405e80c10212075417980ad226609cc19685c304120114484802d03a2043c18080bd01824b8c0c29159000202fc4788d8300ca02ec5cd86ed0bf218c49388199164a277c14b8bd116be3cfc1c6872b053606ac7914185800223c403282950e5231842c086f5131d02b6056818504fa4ac42358b032375061605680bf0e8d02b61798209008a242405e80c1017e07540e58585190608f426c8c74805b0bfc1048045121204a40e583ad060a040c0808111017e02ec0e882950122175c367802d015a220414a891f044e182c5a38d8702be1d648fd851f11ea2a6a056cf67206a40f44bb84a70946409c21a9036805b072c1d68209008a242409482270a2202fc0e881010d9e0c140818111018202b414a8091005a09340c28d8312ee097413b866f16622d3c1cb815f17a509de824903f134a128c453425d826a04dc12e866f02923f8a12ecb7709b22d0a0c2c1cb01820eb41048045121204a405f81d102021b3c126802d044e144408880ad052a02447a98cd304ba057c0c287d7221a1ecc41b8149150a475453c425d8396)) (q (ReplayFast.packedGroup 6 0x3e4c2dc836a815318dc2f0861480ff01fc474806d0756294203fcb95071636c42de807f11d201b405185db162626ac2a5838b0a9213fc3c985430ae101fe03f838b11d202a404281a7015704a418491b317fd02a61c58311238236c203fc38b11d201b405581d1039602a46a5807f0716069c654894f00b617ea055c38b0156010c32740ab91d201b4055892905820e2c0cb81a12862066c64c40ab871623a400d813f032e50c48e080ab062109ae2728c18845725ac00f4225a3ae118a0cacb0516fe0b245ad418394ce2c148e58af682ff1e349fc8334816b06541c640998b7e0dd42d24027816a14ec01386f30131009e4138027080220ea08fc14d01ee1294972410797ea343a07dc179024102d61ff80271075016648585bf023e1692013c0990b96173c01340578b8a1cfc31b80b50b4900eea0d8c0a804f0264013886100760bf4404403b8eca041c393803b0132009c430805701de03ec33a8059060a0f2202bc765020e1c9c01d8099004e21840bf85b303061f9488187ed079221ac11280570ce908962a9855528a5060e04c8027060a2182083c107030619d2083c0270076041c0eb809910c21a7c96b826b0a1a0a244134183804e026443082fd101205fc2a9855501f61a6424288730fee0c1463987e4820f026418188608077009c4308099044a00ec406817f004e21843b280990aa615440c185371132211c31483050fc900ee406817f094219d4256853b004e218404c869f22fe1b3a013c76502fe00ec2a9855108221c9c013880d097611f4455402782fe009c413810707fa14ea083c411004e209c083859b013208ac33a817f0d3e0f142679329087d041e1f4817e804f02640bf8027096a1bcc29d4027813216fc11586750eca05fc20887270b661a7c2ab85530cbe19f402c9329004e041c891841b0dc6169437985e109c1104604c817f0eca15542a8826b104e11fc216867d0de6104429d880510ae12d4289447f84d6209c258876484d710040bf422b8eca05fc254847f10de21c442a8897108e459439385530aa2104433e842d28be20320bfc765013220ec97585cb092221844139305079613ec3f2801507ea14ec135859b117619d40bf880d0866109c1e4872682ff12940bf85530aa208ac29b867d113a10a43fb938f0e4d13ee20488268923026441d849125d61d942138861096320340bf80990aa615542a886f30a76201425881510a6e13ec442889489231d94334867c879319f435287e48513242c0ed42258606089208fc60f03b5026608f85e70eca0a2404c83c90cea124441d84bf190e2182248c11f0eca10d414443c9894e0f2204cc289023e1d9404c83c9886a20ea04cc289023e1d9404c87270bce00d42d883c91086434c436842f0cf90a262f380990e4e16c44068289092220ec6338899108e14d601a83c88923047c3b2880d0512026439385e70856224c33e428981321c9c2f3872b0b62047c3b284b9097a20ec43092f1104e10ac33e86270cda216a08fc0990bce1c9c08f880d0e561a1441d86bb0512218425e817f13ba223a144c4910a761cac342883b0d5a19d414481cd0b351246257853485131cac342883b25e20fd4413411f8bce026439386ad0cea1a8c29d82890fca1b2441d811f10c2040c352867d0922133c367c3eb0b351b2621386a50cf90a262f380990e4e0a2408f93051075047e35686750b6202441e290fd097e047c423817311864b6440442898bce026439386ad0cea1a8c29d85b10aae218408182ff044a1cb4548867d02e6124440484cf0512217c3f746a38d460ffc41d46a3884e1a8c33e46ad8d5a20ec364867d1892109c40646c98d5a20ec351c5570d461aee98287e48d5b00ec61945358a6a319a352c5570d47306c62088588a6b14d48e2422b80f2155c2a994590d45026604c822b0cd319a442d422b84561d9204cc0990cf91a8e2a9855128bd144e0a8888709f511f6423817f0e01047e3b2867d107616dc25f865e813308ac2f38765013210a441d4099823e209c35185530aa2026425c86851096211c39787f71132089429b817f10c20bfc3f28dc710b5047e30885530d4a24e4216880d023e026425c884310d611f433a851316d51a9639186850d4710b440646858aa6154404c84b9223519a603c841121d61d0232fc41122164da232dc5b91b0914d63fb889c882f13f451a422b8bce08ac2a98551086210e421b87ef0cfa20ec40684170972215c8698899108614d487e86290e5e21843f282ff044908ae94385570aa610c47e08b63045610e43af457784c6085a2b8c1b5217a46146b644538c360e7a1d5c95507810e3e9118d54852f22d48b34105820a01be57f806f14f904161c7801f1652041414b806523a60e846c0829516de08d415682450562402214bc2970756114c13f93052375114e15686f30b163d6c1f98f56875709f41df86f3260a0fda14bc2970756454a14bc6c10d921b1c07c82968757512c158410581ce007c1c78b29271a0e848a08941020a0a54229823516de29f45b682b107562eb2229d101074202fc93682851b02508c13e9351077e227c3bd87771566011417386ad18fa3ebc4b3848324410ac659d833914f904161d08373020a0a14158865f0cb62f84229816912e60efa229c3a117c207cc05f942322a504161b980bf047208dc22981f30da6) (q (ReplayFast.packedGroup 6 0x1884272839f0c3206540fe85cd0116247c8c480d4811718dca2d874f0e92093c46382e701160a0c184867702e107f62f78563189d06562a2863d032a17342388a32832b11cc2378a3114720ce44fd41818262060433f87490866151421c8723009e14f427f8195024a45620cac4cf024a34ca0c0c4330e861ce41a385bd0e9e075c1fc839f098a1b6c03a861103fa0f9a098c74f03ae1d244aa8c708153075c4aa8583075617e4417407598020c9c80a8faf00ea04c480b4075a20e3d6c1939015014617fc12580751d9637d40548429200a039c8008a2708ca15f2054cf5b064e405405185ff00ca3ffc883824b00ea3b2c6fa821b1fda16ec1f590891ff202a46b58f3880eb37d480280d9064e40540989017030201d41398f5b01ce289c0b88a151db6110c94b819482633d6c1939015014617fc80280e702610c9e2f7904080eb3004820900507e201d47fc41b189fa1a5a0bdc37524e1045654289f314e6279454140d596ba29e427c856281270e5c32581b080f705341008053076e0f34125936b07e21ea43f6807b02f600dc06a90ee806f00dc08a809282f7053440c80d581ea3d3203dc14d04964dac3f9882906821fd43e68037053e0e443d480cf01aa09d411182d500f620640bd812101e204a40be8823107a0c9c3ae83a880f723c444584bd0496323c2198427066a3e4c03d811512350ab663482ad1a1d11ae65189c881cb12dc072872f0c7106be65481ae8893145c24c8514888f00b4075436b94922134299852686bb03442e186010bc2456c47842d39f5e039a164d03b0e5640da136cbd1073d06f612580a283070a84394417f81b61ed2098c66f26b1036e3fc80ed0b5a4a0a03dc5b506d500be72883fb1c96060c2e0802f0b9e372a017c02f1c320fec9828e4a805f05fc72b8e3307f6392c1088263005e16e42da81311cb210a4727857d088e1124726941b0de609d403ac18115ad00be719826301b200bc1fd8e4b0aee0fc406d87f50fe2393c3e18869102244642148e590cde44ac04d862b0c5a0b4c20280750c0a078c1bd940f11b601ec23b419595aa17fc06841839cae05fe2038e5081a305fc25080d107662c12068c19502fe12843cf81830cca01940688af7256240644608a9913263b7450581cb03ea0b541b9835d056a11d41138af9050206f2068c17f0942299c09a817f09424a5c54c944d072605fc2508b0914ce07ac0c1878d0ac2065489b9019044e07e451b815f1aca0de450588a100ce034408d419589ca028a0c1c17f0766060c0ca817f160e489405184e50f46251a0cad29702fd060e250817f89760a542358a21096a193415582990146139427d84e1032a05fc5ae8b07067a060c5a7938b044e46b4082418383064e341134183852a503c5c1838115c505fe25d82950c9a0a6408284bb052a13840ca846f02fe09b416484bb052a13840ca84fb08d6193451082ab26fe25a411391ad15f22174581818282ff13ec25d829509c2065413682b9114644342378091014e089c0bf852f074650ca136c4bb052a1934136914116b509b657d826d0976039c57d846f0a2644cc15f4537852a071c0f988b327fa247a289c4bb096a402227dc4bb052a29e453382c9150905fe08c852f02fd138625d82952282193225dccd126f112d61228a20896311bc9fb44ad8dd2156c04c44a184961e7c9c8820686eb0fec1ba4491a13a1cb484f4137826e504a242c23b047d0dfe94a837f18fd04fe91f813e88ff2f448b340c9a192032434644258c7e18dc21243b9848a474a129c607077216ac2ea82030fd61fb4129426184c24b2a229c453116903a67ac8e3b1eee03a47cc447d96062a5a161cb5b05862cba231c01b0fbd11862698196889f0ffc204907488231dd436d860a87fb14ac84a43e9a49a09d21e4c11b10690e2e6878274871319cc1ff83f31cdd0e0e3f985870f5d0dd683083f120a50cd645688ae8657196c4e442c7a5e223c2160c0070f510a8e6258ebc85130cac13a425988360db20a4c29500da240a00fc299003e2412013c02702910716013912c836b009c86341b1804e43520cfc02725a904fe01387e28253009c0e2411b804e1eca05bc0270ed102ae01388b080e71b1c039407f8d861b2c48640738a9601cc03f838b062101fea18807300fe0e2c45c407f871601cc03f8129260202ac05b88e90a921c8c0bc81b503620c2c984863d0236254c71d8fa31eee0b1c7cc4129815623a41c4863d272502de8b98383250e06d203fd4310b9201cc03f838b129e28b431b891480e701cca18408f93da1a22039c38b054602ac05b920d00e601fc474806d027e02a409f808f025104fe22f8459086242e2094c27f009204a46bb827c816f01cc055807f11d201b405b917307060be49438937054642e423080a904fd01ce47480ab0712067c9c9807f049615240bc813f016e45cc17c9287250a01cc5218ebd13b2378a09fc8e901560e240cf939300fe15240bc920d0c6e18fc1c5812b1b12290c09f82f91eee3e8c7ce825909722d2a09fc24b061204fc1448a431a250a2669189a6827f254c6888429086e04fa0cfc07f0f2a17fc2b28d18832f1e4c22740198b920062055c54b071650c415180ab02ca42e40da82b505f202dc0cf40ab80fe152c1c582a3129e49440558310824b0494238847316fd04fe7d18ebd1bc6) (ReplayFast.packedGroup 6 0x25442d28b0f06b21c2c245848d167a2cfc2738104804301940688b9f052a2d0c9588b370f1e29d41dc89b101ca01cc01080e90d8e0e040cb8b350a3e036c1d340e580ca03445cf8b4514ea4ac459b81e9052a2d0c07288db107a22a415c93d281d31b1c16b40e581a201941428239046e474c05f8b9f07720dcc07280e9044e0dec5a28b8715ce1b1422b40e9874607cc9bf8567005d039603280d1173e02fc072938b044d039653a80db82322cea067cb37059a2d0a05ec0d1259901ee9c4824308bd01e6068803680d336144e4403780d23e7c01b84091f3501a60728f9900f638ec06d8f59032a02f47d180691ffa140435085cb1ffe033c13a85e30b4a3af412586e90dde116c2ad85cf00f1039606d80cf1eb201ec75e8fff1c7617fc01b8f9b02a202f47d1849f01ee20642da821a819f01ec71d80db1eb2033c0ca40db806e028a067c36d017b00dc3c0807b1c7600dc7cd8f5902a202f475e85b9007a12dc66f82bf0812002404b8819053e3e7c3fa87f301e603c40f68faf0f9a230c6f181210afe033c1e49214817b00dc3c0807b1c7600dc7ac80bd1ece0bcc0ca80a2817b01ec71d80371f363d640a880e51f3a10cc1578fa080f701ec17f807b05f235fc034407b81b6363403d826f017a3af47cf85af01d23e8c0918f4d25b223643fb8ca4824701ec0748fa31f4209bc05e8ebd05ea256c7b340e9a5d6036e03d9298817b00dc05e807b14c902f601b8f9b01b63e7425780bc81b7036c7cc807b04de3af4219842725b6163c8c28501086a01e67c98fa11bc64e3c03c815a81b700dc7cd849d017b4bac7d1407ba5e201a63c0803780d200dc163814a80d303a401b8069039a4b3402ed17f0b2e135c971805d0bc900de03d930501d238ec01b8f59032a048c249407b81d238ec01b8f59032a124c26788f1006e09fc75e80e900d238ec7ac81950926133c7c28faf08661bcc6f18c4500f501a605e930500d102f603480bd1c7600dc1688f9f04e63c347ac81fd01b501a601b80691f4604ce379827e80d304cc75e817d036a3e7405e8e3b097a01a20bec1331f3a02f471d84bd1d7a00dc07486eb04f201a67d78068817b02f40a5c14b006e03a413c86eb036902f612b80bd25e204ce7bb8f9d097205f2091c4cf11e102f601b85ff02664bc47bb803501d23e742e183051f4623c48bf868f128a3e8417f81d8806f03a4091823304a63e1402983b70de63e8c14192f11f5e4c1471d8ae9017a378c68084271d7a3e844478f930402140c3f687f500f200dc98a428381d208cc47882538bc2133c97183db003a45ec2c786a713820e7a119c12301d23e7c1198e3b036a133c2498f4d02963af41418fa315d212fc34a8f770dd610cc2138f0d1f42094c7c9428381d222ec00a920b253108ce7cf80e9066a3ddc0e68d98836b36647cf412382464a6498281b51c76048c94c804b1f3e3af47ac823324163e8a119c5af01d2025c3f988c325b20fd41198f4c824706d471d92f1024605f20dac1b5029a3d62119cae11f0906d60da82bf14dd06d6982812385a23e7c47885c3172a3c92074cf9901d23e8c0918ebd0b7206d471d8d8502463af40748fa3012e3d620dacf9901d2048c14181b51e1a3e7c7d18ebd0d263d6419a827f012e3ddc3f988c326e20fd46898f85084e24c20dac26f1f3e3e8c75e85b90066080434983bb19be17540288f59012e0e3c3f683650c8a1e1c3fc87eb04661c14311831b03690a0e7cc80e91f464bc47bb84a7024605f615f8d10824703a47d193051f323ddc25386930b6e00d46a340e99f32048c0748305050638ea074c3751d7a0afc7ac81231f32044407b814d094a03a47ce86f3086a3e7c13f8de304d22fac3f6817d01da3d9c1fa82f71f0a3d344d68427062a24c4786412382460dd671d92eb06e9048e7cc80f700623d640a681230f961fcc3798f9f080243e47bb93051d790dd6379929886db0bec7d14335878a4a620fec8f1066a170c2f086f3068e07f440d4347899e125ca20930907b60bcc21087bc866b1e044788bd5064f178426b42d18bde4b32157c427086a3e4c3418de2850712a49828f7683fb3ddc7cc8fa30b6e25347ac41959e9a03d4088824b029a065413f8ebd03fa3ddc2dd92e50c6612fc12bc6f31f4507f606d8f0d032a09fc75e811103fa1bcc7d183ed1f5e16e43758de300f63e120fec19504fe036c7868ebd029a082c7a680f504963e6c0fe831304ae4b9425b8fa307e60ab47c2425781b63c34105819504fe17fc75e85b50b723e840dd8fa283fb17fc75e814d006203d412587fb1f4607f4a2a821b83763e820fec24b0fe620a41a0419581b63c34139814ba60a4b3206dcf4d01ea092c18a814d01b620941a04131a1760b442f4410b87ba50fc0a540d5a60246141d7407f8e7e1cdc31f863700da059c03f93930d8616941b68347085227aa03fc74b0e7e01b41d881cb00fe117a000c63f0c6e1ce43a781d70e8600045f4874901aa4cfc61240d58c7e18dc00083c70e461d243a7945b0c7a14fc2a2842d087210cc00081d70e6a18fc31b87390e862fa406a8bf72676042c68b81d50dc1042e521848f04ad03566b19395249e512c52182af0216095a045cdaf123d00063a7879902621d3c0eb87430e72000431b863f0e9e075c3a18739068e16942f7945b0a96151431e81810a3e))))) (q (q (q (ReplayFast.packedGroup 6 0xe343848b9125720b3c399402b825e089c01d8b7f07662d745a1898506722dbc08c84f7005e0a4469287d512b2010463e89ed0fa22e0c015910d01fe04e46408b7b123e0622097d193007600945bf403b80760276958919280772d7410283a303e21e440688b6f039e01944c28a85067213d45a191af0dba4cec45288a11146494443f8807105622248868b3127260ef45c182150d621acc0978b4f235a1c243e0822702760b5417092b706a2027414e819f02b6056423c896917aa19c401d8b6706962dda0adc0d10dba261499d82e1013a07cca2b8b7b02d6056c0a1824d0a8206ba0adc98716ee1b440ad413b8dba4cec19881d5027602749bf412f96621b741a2885d285e0b7c0978b77065e088c10d823109961d9c368823316f61c7c5fd92ff0502089c15481bf074908ce2838505037e0c7c154423188f211ec4e98b7a84371d8c38384cb16f611e44e94215930a01940688b5d040a0ce45a183bd17062dbc0e786dd24a24e4c27a91af114a21e41d19275042a1c0c3848479169e130c97f887a842b13d48d788a311aa49d45ba870916f62d3c16f89d2840b07f45b781cf8a5e14b40e7822683fb07f427c8a8483fb0e844c28d9d235e210406888a506e607f43e98205168650bc16f8a9d16ee121411a9393030214dc2d08111060e08744e293fd06fe22ca102ca850ac2367442091af114a1f4c03a882103fa0dcc0688065130a04d499a811104da09fc13e822306420b54185930508ce25fc38e941b04070f544a841fd8742247c5a7807306ee2e0a0e7c073170502b648f88b306e62d7405681cf150a07b619c885d168502b638a8b5d130a4ff44638b43066e2c1c07486c7015a033a0f4c9230dfd079e14a8cc0826f079c3b1813683b30b2481e40db81b6028a0bfcd7b01ea0c540bf41cd805608dc38c404d830201320c6c181031904de2758136836b080c2ac41ad806615da0cac01108c5008e0118276830300846c1417d8a4216920b6c5bd03b10586068856882b708142fb414b80422e6a06fc0df1a51041615d810482474cfc32386ed0a21043e23980368153020c78a40558b7216d485140298152015456a802880ab019402a858903b603e623382ee80ab02a452d939301a201940208309020229ac276871900aa08dc19240a981520342014c065060a01243108085005203e49c9834f0fb629ac0d6810302da1f840878181260a08c2087c2271ab20cb42998d7908663f8207cc5c9060a075c07c86b68053019435b85c9060a075c0148611021e4e4c69d864104721312087c6110b92075c2ff84de80531adc2e4830503ae00a407cc5ff0c6a137a014c08500ca0c1402481d7009a4e4c1a78d3b0fb608dc9278a6b035a07440618273047202ac081816d044e0ce454786fd16aa147427283df16b227842948028816302c44f293ed0bde228440382a704f503c6521803681cb2fd459040e38d8e105a06dc5ff04fd010641680d1009209fc06d85ff00824f1c0718d3509e601d413a9393046a01340358bde81c7036c068804904fe17fc13a80410096010c00880e7272608d449a8575055a105a06dc04301ce0124068827f04ea17fc02080650096010c00b8013272602fc1cf87db090e2ada020c041185a2a62020c04901a209fc13a85e300ca012c02180170026004412485fd0f3e40640e582b5090202fc3d8897a8073036c02080391bf1036e67e8ede819f1e4c4aa81d28157033c50b404da77a2a12010c04d23f60134039872300420e540688065050a08e411b91d3173e0ee44d8824b22a2250406d91a90f26120422b85fd08c223dc1cf86cd1292104403a89d7189e1e3425888a105a63b4454583d1042a199c34880aa81b701341e08c23140d0136026914115062a1c14c81050a5a03449588a7903e20a545428787004201948e98281050a08dc4d8897103864e3407382270ca202449a780a50056036c53f881309ce46bc0338a81114a057c43f8a7712ae11e428c40db95060a54542846f044e0b6487b8f33114629dc088910d05ca043c98c8489150102fe136927f073d01360688065050a08dc8e980bf01b601340f980e2809b01940688b9f25620a640828227136202fc8e98285046e036c07181fb01ca071c073804301f231f407891a925e23ba41c68d9304da01341b440f1844e0344032828504720ee413f82ff14760bac68d40e38ace038a072c29516fe2d745c189d709ea503a06dd1410532041427b80d1256201941428239046e474c05f938b044e1a7408c80db260a034403280e481b702fc9c591d3050a26c406d941b17660e245d8839f08a61c5c2a640db817e4e2c4d8841924d621d42a6826d1d3d00860688065173e4ac401080db2282313a06dc06501a22e7c9588b3714ea0ee49c6822701b603a41c08b35235a2cea06dd38d044e01940688b9f25622cdc01083a314ea0a545a181e923a60a04142823913620a645a2853101e204440b088ff167e2cd40ba828d01b6254413f81050bfa09b445a84f5084625ec173870b09ba229423c8b3d253a21fc43c84c107d61322078c06501a24e349588285047208dc8e980bf2202071c06d80e584fe12044ae831081b701940688b9f168a4e3411392b1166e00841d182951686474c1408285047208dc1dc89b104e6036c59a838d216a43da06dc21f05320a2c1468a3b1222) (ReplayFast.packedGroup 6 0x44341138ee703be05345c89087018a37e2005c157006e03441398edf0106417c2da8fe902761fc488c807b1e7a31ec39187f50f861fb486990d1006634dc06680e7014e4b9c11380bf085e415465088171aea458c05c9027068a057c005838d07662a0c0a98026817f416c395853120c21bcc82c840f02aa2a0a041c07b1e7a017c01b80d102ae09cc76f8fe902761fb486985e30bfe082c041905b017e2fb482a843d2642140406180a70c8e275429540c380464e4c6ab83b30a46507205fc0650c6e1852041c07b1e7a00dc068815704e63b7c7f4813b0fea1f0c216843920aa37e403e874080f7017c01b80d10bfe01ec2de8d6b0002086a03dc05f126e10ec02f8037126e10fc97483450106055c06882731dbe415482f85d11fd204ec3f680ed00f602fc02081a7190e415c061815520b21bcc83093471b823f1a061d2b1030102fe01b8fe903be0604659816e80f7147c02f803701a23fa42ff8023272635a41d981df283a29cc07089f280bf00dc068815704e63b7c7f4813b0bc617fc1058065004208d403d904b01860fcc82c86f320c205c405f805f1ce2077c465868120ad02fe0688065087e023405f41718b7a184c259413b835a025c2da906102b6417a061c03700ca0ad406181d503963cf40ab80d100f6412c02983b702ce008414c82731dbe00cc7f485ff0fda1fcc86888c3102e0fcc82c86f320c204ec0ef804114d603bc08184db20ae37e46b487ff204e226c82d413b804601344f98a7b076604ec541407b806e01940b881cb056a055c0688235046e00847f4807b03be017c6fc917901ae49ac5e78bde80f700dc03281cb056a0a04010815701a209cc2f185ff041601344f983b303ea035c54182271bf2017c94b8a8721ee29dc146807b117d05c601b80d11fd217fc0b8832720b20554119803724d629540264171806e01940b882b502ae034411b8fe90bfe082c0d0823324d627141af8041075a08f2119d41b02ad05c60ab803701a208dc065917882af00dc068817102ae09d20b8c03704fa03420abc5ff0b86090c0ab82330f62039c82f8641000205c410d42439fd23c7401b80651e7a0acc14d8a7303be0bfc8138a991a6109067f4808503be29ca119c09d04e6188401b81571bf2031c813823305fe39c20abc2730bfe01140418157051e17d41209137272e2952120cfe9006e01949c9818102aa0e7c82c41579fd200dc032828502ae021489b823d83be013204ec621006e4174343809c818f10fc49b9171011a01941b9926d056e304406383d305ca2442119c111006e035c04880e71fd2077c4f94231852a00845994221a0122c4210ed137044d086e9438c30842b0c44186837d261106e63c981b8840b0c547e741fd880a0fcc7fb41f1829e00ba0f6c0311c3907a615e803683bf053473841cf8cde000a0e2d12f221d06fe25f8862837729f40358a1e837314f437d8b0d019e46320d8c5fd108906be0008754834b3b1c00f419f86461f243b841898e221c3c45a8a8e813313f42d3407b8dde026202dc24100b601ea0b5c16b014505f60d28c3682d74fcc7ff857925621e7c89b901902d6071c0e481cb0b2a184430686370c6a116c36d817d0866432428d8a4307b609ac1fe417d8f3e404c0e593f31ffe05ac2ca86110c1a116c86486db186905ae0be815b02d505f63cf81e882d71e7c4bd415b8bfe05660ac8fff27760166360805882b317fc3a581d70375050e1588b54827719243c692788273473c011413780464e4c94b913706fa0ecc6ab822714c250741b08916825f186c1b34113822611c42398aae822727f423789fa82131c5c38d829681ff4d0c5b040e382be1c240e240ad8f3e508204ec66d000500ee3408d0e805717249db8982804b253ca2d8454804700945c192970045009601d8227004600945bb8a8500562dfc2778789146e14c445088a31056443446a809d02be0de438492b9133e112c1aa83a521ca1a5435c88bd223d02763cf9449169d00ee89b802380762d740158b7f150a00944c280ad06e602740fe8073067a0ce45c18b0716860ddc36e8b4f2676044c0f6810911062a7401181d504e6087c10e876b0eee1c7411e823507c62a3c55a817c813b00ec015809d16fd02b65ae802516ee2a140158b7f09de000c8c4803b013b01cc5c1852d16dd00ee0158b7f044e06e45ae802516ee2a142778003231202b40fe402b950a341c01591fb0e1900ae5c18a85044e02745ae88b300562dec630870c80571e2c0018a8503be0ea441e8833107221fc0128b77026e2dba012ca85004a00ac5bf870d226e2d74001803b00e61a6c5c1814303da2d3c1bb928d16dd00ee5bf84f900060894152402b836200961138025170600ac5ae803b16860ce433c8b6e807700945c18227000600ac5ae9215106e235441a882b107a1f745b7942f01fd00ae1d98b7f16de089c0128b830a62077c2118119114644345c88b4f06fa05bc3864025844e009494b8b5c804b038c5bf8b6f000613d466d91ad06722d3ca178b42800700ac01d8b7f01a201941d986dd24a24e4c012803b16fe034401586dd07660194928939304522ddc99d8985077a11745b383cf04422dbc5c1879d1326089c43d88b30a6604bc0018e85071a224416f82311d0104be3ea80410b4500ae0158a8481ff089c5c1853316ba1e2c45981e3169e)) (q (ReplayFast.packedGroup 6 0x11400283c51bee2a640638d3a808b0bfc54c82ff0051005e00283c5283d004e0aa8df2801b0be46f6400787fe00160038e07017237440b280051c1a02e46e880131c1e029c00b8dd913921fd43e680071c0e12dc88a80f51bda00343f988c30fda434c32d8e051bf215fc3958e09084e380c2c88ffc800b02e46e880071c0e004c70780a7002e37644e487f50f9a12dc88a800d02421fcc46187ed21a616e46fc80f90c4237cc14f857f0d72078c3c5837b0b0e10a400284151c05004e6fc93051bf202e46e880071c0e029c6ec80131be600dc0a8826101de052c3f9849f1052381434f83f31c021784377856d068225b4589859f06260e2a009ce0b000e102470340078172004c379855d1be637440098df92416005445d8e0501ee011470686f31c16005c6ec85af014e09a408f80af0fda3824003805121a6109c6ed8e032836181c20940459ba2004c3798e0b002e37642d78df9014e01146f982f7029a03bc87784330785005e9828df8802737e400993051bb1004e70780a71bf216e40098e0500a64bc40348dd08027383c009801680a7383c00bc0c31c15004e6fc92f10422005c70780a71ba227243f691c3002a1fcc4618013092613443558ffd00224b8c7008053105217042f785b90dea13f46f9814d0f520d041a1814f019a0c4c1d084bd05e20d6c70481b7062215040d1801f121a05242f881608027470c00892e31c02014c1db80ed0026005c10892f11a0237442dc82011bda011407a8695270a4df470687a711de0d141898e09084e380c303807d036a37746ed940511ba1bd41cc8452829f02e46e88e0f014e27242dc87f311860f94702815d017237447078df90186382c05389c90fda16e43f988c307ca38148698017042213440b8814f014e02e46e889c90fda37e42dc87f311860f9470280c31c1638344ad8df72386004c2e090d31ffa05ec70184271c121cac2bf417b8a021aac206932108823774286835909360e7a0b8c5c1172a01142148ffd0d56380c280890b26420c446ee85111ad5030e05380b91ba227242dc87f311860f9470285ef018605c44e487f3118616e40aec493029f4b646f640c3817237446fc84bd1c1210cc70680a71392109c70187f12232030a057cdf31bf2052c05380f904321fc488c87f310521fb42d785ef040205345f587a90aba482c00a88bb1c0a0eec25287a71c1202bc0ae84270866380c70686070b521f1c187837b068503be05380f701ea03bc7028ded05ee053c70386f302e3133c2ae414f9bee053c6f980370746098464587f282cb05446f9414b814e273c0a5814f1c0d052e3798e0b187237ca0a2c021006d03be07780f72686381207cc111260a3402064d26d01e102ee39b898a80b301640e0812480b304942e38d8d260a0114219805908524ad498d93b7028a02ec224875f16024c2205dc4330b8e4c6c9dd83cb00223634982804500b210a47fe80c926364edc0a280f927764ad41ef814b27260ccc05d414b9ad615cc323827f01a231ba0a2c4670b4d03e61b580db88e6008a02cc4330b8e4c6c21b84291b1a0f848648d0714850116186804501b601143798c88808b413403685c7060e1d2c2c493bb2636016407c402782ce016a010c02101ce0a540328023256206340b28b1d028a11940228575004e04c2022c04501a217f40b280450de63ebc0bd814b0bc60a5401192b100ca2c740a2846501a208ac376839f04da1604243823103321cb44b1838d1425052e14a8023256201940b28b1d028a11940688045038608ac0c6935117aa05c43798faf22b2002c0bd814b0a9e17e4376839f0dea138c1cd892d16aa46140df41719f5e15d20b2c0d1008a17bc0e192b1031a0a540118091079a178458d81dd03f607cc54d84f90f1a11bc2b588a510a2102c1e2816526a209d45ea817100ea1c94098814b05f2081459b4171852a008c3c682270456019406886ed073e09b42c0892d065a4a945964165852a008c95880450bc22c6c0fd8a9b08de03440c68065283631a411d924d18561b9c0b88165026105c6020808e82cb01143798c69045e4ac42f08b1b03e60344032813b1601011603280d102ca09f4a0d80c1219210c40b280d104fa506c06080651856349c634823b2562063414a8023201209fc083814d008a27b474a4165a562063414a802300ca2c7482790a1028a10dc23280b91d2a05348044157837e05ea0a9d07b094e421209dc7e70779005e00b8593079503860328036818716a401b40bf93a2124205cc00b004f4c149788026814f092c03c409d87420a7a041c5df0bba14449dd407b95a2189202fc971220217c2005c03700ca055c005809d20be017c7fd8083006e01940058ffb0006017c04e905f014e00dc032800b1ff603440ab8fe900f6174c9c9407b80be3fa454c807b13e5029e06b82c51bf20594120408381ce10c4150828680f70bfc0ef405f8016009e01b827f01a1002e0ab803701a209cc76f808320be16d403d8f3d00be3fa409d87f1223217fc0118c7b00164e4c1d9941d004e416c298821c804f00dc02f80d10bfe002c9c9807b1e7a055c1398edf1fd204ec3fa87c30066009c0bc916f25e606ac6fc40278a3e00dc06885ff0046002c02f815727260ecca0e82731dbe020c82f85b51fd204ec3f8911900f63cf463d87ed21a2089c0f2920f1146) (ReplayFast.packedGroup 6 0x8402f80270906005c015801b0ef61b6c36b86d9054206cc20d88b504f5006e00992b1028a008402f80270906475c00b802b003600743ed81670cc20f7413f80e710ca0e7c0528140803b005c00992b1028a008402f80270906006c17a91d7018200ac01285fd0bf21604022838d003a25c41b8401d926e349c65e401ba3ae008400992b1002e00ac00d801d005e00942fe85f90492160403e93ea805f00ac3ed868b173a3f0200dc0170056004c04f801b046e0efa00dc09f0036475c01080132562005c01580250bfa17e42c0838d005e16741738ba2805f243440180130a161cc420d808e804b004c13d8c69009d008602f8145044a1f9c48c801700264ac442e838d12de04ea00bd289002e00fc00981d70d8e03a43c985fd0bf2009424a4017805e051400b8013004217f407380690b9e3d92022c29517da195c150402f82de017c0a28295033e00bc009816f065a075c02f80450eea1dac38e847f17a2080c37c4045802601142fe93dc808b05bc1968071005e0114150825f06dd023e45a85a504f60f6448840718b3a231c17381c722020d5a022c1d700261ddc22886590cc23b1c1ab82e70e6100be009816f065a075c0178b1d030a093c763850a805f017c0b78145052a067a013c027260a009c07380131f5e09fa013c071052a009c62e802f0c8e1bb42744027804e00847a9402781ce01c41b981d70872004c62e802f02b605b2009d2b10026028c14a82cb028a017c0578729013a17048eb80a70dda009c3798b031232294c3b0885d016a0bd41c6896f008a0cfc04740b5852a051402f80af0e52028c00986ed0596029c5818a53149a107448c876105c202742e086f301a20c4407380431aee23c2057c0a70026017c14a802b0b862a649488f25011d029e14a805f028a1ca40098295059602742e080d100d23d52028d3270c2e2bd2013c01300be051414a85bd0596027439440138026017c582814503ce004e944805f028a0a54053825b0046004c86080271b1e0cec028401384b6082c05392b117c602bc0098aa7065902be0158c76802709c400940a798ee456c62e408f828a0a540478b1d153d027614a85db1e4a142a047c145052a03344d98b1d067a0c8a02fc08f260a017a047c0e700be00840fd808f226617e44de408f80424b3202fc09d00be17b40fd8b1a80bf02bc053805f0dda09fa02fc0af01ce07ec010874d0452029c04e8145052a09fc0e1805f23da23ac37980810ec22c642498a630086023a057c40f01ce10d42ba40a7813a07ec3dd85eb12e2440426388eb03f6039c0e18081014a1f6204ec50904ea039c01081fb13aa1d341d9897123da18c423e407d8de608b202dd305209d01667928a1280a732245834039a09a00e2027c16700b633dc58e402f980a01d2016cfbb1f7a1cac7da402b8056051414a82ff05e602740168059080e3d7a016c02b05fe0bcc04e802d22b602f2016c02b00a6039c180802f22a200b44b881c3034207ec17f82f3009e02741c081450412087c03e827c813b039c899822f1f5e092c0388021013a01a471b409d819a01a4785817f1e9501c60a2829500e101f603e926b090501f66048189032e187c612405383860bcc3b0402f81ce00ac0168301005e014c0a28295038602d41a282ff05e601f404e80031d4a05340c0409d8056014c0178301005a070c05a834505fe0bcc03e80eb03f61d840a2939d259a10ac150848280fb08bc7d7802100fa01a40668f4b1e1638dc07a83b5103e35ea03ec0691f0500be0158145052a00bc0738faf00e301a47f981cf1ea901a61fd8144805f014c0158145052a31740738301005a016417f82f3005e070c7b08f631e8e02d407a8695068a0b7421a8a0f0d690166810800280a700ac0fc844701cd01465a08469167100ae015805300a100aea2d9289052a014c12288df12e200aa029c5c904121cec48980ce80a3051414a85c9263619043088182808b1e4c49f91fb009e0c4418680450dda134c7fe8104808b1e4c5e6403f8d8e00946384017880e004e0098c892072005c82380591b6d00e65ca8058802f18847b685d91912008a009c0211ed900363fe84a7097e3a32003c0bf03b100165ca8df301ce001400b801313ea00da002c005001a37642dd83c50072001c12580130139001e0038e0f002e00140068dd90b760f1401c80131be60fac13380971c021fd49c487b91bb6014403880cd013a07a2003c03f000d005e00b8007800e381a00bc017000a00346ec85bb1be600fc70780970fe6230c3d0807c807f00141e286f3283d005e70083eb0009003600b800d04e601e2006c00d1c1e001437983ff1c0d003602292af000a004c6f9800d1ba2376c6098ded0b6e00fc4838e050b0a0b8c8bd40459bb600140098df3001a37446098ded0b860ffc0228e071c0a0fac70085e1068d01166f9800d1ba232dc002400d800a0f140038e070de6383c0298005000e381c3798e0f0b6e011442388c30019011600280071c0e1bcc70785b70a69003696c800c8027004c0228df3029a374400b8dd91be600142dd8e070de6383c04b87f3118601a46f6807d15c22b6a03ece0f000a0f147028bb9219901a63798e0f012e1fcc46180050b760f1496c805389722ee4704805d15b501166f9814d1ba2005c02491351be605346e8801701ce0bfc2ff8273006e))) (q (q (ReplayFast.packedGroup 6 0x24437887e9009601747cb84271f6901fe5ca8061042231dc13f8b07006e00e433580f680c34c1401b80610072033c07b4061a60a3b0202ecfbd1c8612f404a4013972a004a021c14d1ea9001e2038ec080070174024800700064bc402182a2800f017400192f10092012c1514003972a012402e86f301a2000c030817d018a09d403981a722de059405780070daa08d423980c680c32e5406880410092017497886f3088a10fc03081a905ea09d463e812d01fa01fc0838ae5076602bc04e87db027204f4005407f926e45c4155837d018501865ca92f1087e01940688041153202bc030810114d602340bd40618de60c22024cb9500ba4bc404280490b86049c89a82ff15321bd437685f900c210fc0a7806501d204bc1744061972a00dc06d8b9525e20bfc17c8a99024e2c840638a5880bb16f4030805d01a21bd437685f908b6019405c406185fe017c091405da5e223c4029cb950b7a000479283e9099e2232021c04304220314050819b0322018401b80c50322066c0be83090de60174331805280c327b403088f080bb45bc0828309095608fc37982791605012e025805d00fe04dc7c1407fa5e205147de405da5d61bcc966404b806e101c02e810b084e00dc07b85b10066443c3fa87c325e2012c3578fb51bce00b404d807f02f2128c63e8fa6821700dc02e92f1042203dc029866b1bce052c7cb407b80ba4bc410880f7006e01ec5518fb508da3e5203dc0f70e5600dc02e92f10066324c696405d81ee04dc019805d1efa1cac03d8c931ee901ee07b813700ba3df43958033042216c435780171e5611140a48759018a45c47aa913700f5017607b813702ae37848e287f50f86052c7ba80372296101c7958f7f11e201745ca85e10c3a047c446810a82af069c062414b8fd200da07bc0f7026e3e04978814a826f0fec01b40f781ee3ec4202803681ef03dc982813702973eec0a2c407006d04de7b08ec304ce03dc72286f30b823efc1958fa9079600449718c4681ef3d847c08dab1f761bcc60780f71d86099c2f940f7972a39147b08dab1f761bcc7df8a8d064e17847c0814d0b86049c3be8bc317aa03dc7a783471f510356022802706ee00aa061c1a901861972067c66b00a709fc63b8052817b2e54001406f817a00da02fc05f0d8e1e4c16b817f035d017e02f86c7151e4e740678ae680bf04dc36387930dda2a649c181d30e2a1c4c037875901aa170c35483090a8a3ff437680730a4a0c9c0ca8bd523ca100c02f858a81ab1b1c0688b9500de1d644af8545006e331c1ae825080df4e0c3c981370dda074c3898b950bb60344363800107f2070406a806e826f1b1c3c98145172a2c4c09b86bc828b1b1c37b41378b7a0572091cb950c8d020e5ca8082815b163405640f98eda000207acb951ad503c65ca8a5a81972e5456a40bf8dca000205dc14d103102e65ca80be80532e5401440ad8b3a05b2045c6ef029501fe2da91c50706477203cc815004d01660f281e1007d015e0e0800080330ecc000400f875e4c0465c80c5248900065ca811f006e00045ca800f1272184c323816b015e047c3ed858b030a04c4026400f972a000452d93bb001e006c068827d2836493402b80ad015e032c00c827e80af506c5ca85c504aa35ac0b587db015d003e0078001172a015c08f904f078a10dc2e38433017235ac1f091370275015e01b8039209d003e5ca811f006e000452d93bb00ae413c4d784290b8e10cc0074057972a18840578a9902d6139409b401b972a047c01b400f83a203042958c628003015c3c9800104fa18fc31b8145017603d2000c057172a05640bf85ef00e61884000801b019e03e4272864300ca0dcc078866100b2003c011811f26c60b0a02cc057172a0564000801b070e03e202bc073172a0344078863f000203b402b8c710036048c99f839f15321c545ca80790072022c02c4057972a1afc39b805700fd054e0ab800a827b0fac0a9405f80be05dc0d04103820604f20c4c6611d61061639480b9078a15d20c1c039006d044e006800a806b00d401981ec8027004c08940c9802603220bec01302f9060600981ba8037006c0dc417f80360622084c01b021105ee00d81cc826f004c09b4139802604e2014c013005105c6009941c82df004c69a40f1802603c2067c01b019d02ae00980aa82db006c12c40a9802602a20b2c0131ab1058600d847e822b004c08a415d803625ea0a8c01b04d9053e0098d3a80ff004c03f414b803612b2062c01301890526009925c828b006c21241418036114a007c013001d04ee009834e80af006c02b412580360eaa08fc0130249041600d8ca8810b004c04240f9803605b207ac01b184903be00d861481db006c4aa40eb8026157a074c0131ac1039e00d8bf2819b004c66c40c780262f7a061c0130345030600d851a817f006c25940bd8026273205ac01b12a102be0099392814f004c10340a5803622d204fc01b1259027600993c6811f006c487407d80362432038c0131db501b600d820c80d3004c86f405f802607fa027c01313f101160098a28807f004c512402f802627ca015c0131435009e0098a18804b006c2d240218026285200ec0131445006e009806c802f071447e40138042004c95880170056009c02f81450906475c00d820b041e323403e8da90619006e00992b1028a) (ReplayFast.packedGroup 6 0x84413f86f304ea0044634800c8023092c108800b05fa00d410987f1223209fc13a85e30d4216fc01286030de6056c16a82df044e017404682470b6a29e453b87ab0c5d002e0048a990016084413a8c6900120c44001800d80ba0432005c00904220c4456880030012017c196805d18a5002617a82f70012002c051824b042217cc12e83fb0f35002e0048211006a006402480a7042600bc3f988290062008c02682c5183a0084931821480130024000800f00950026004824b014d00260048011009e002c0038039076601fc006403980ca03442f185fd0dda0544036838d035600e2006c5f3001a1bac0a9403980ca017411a815126120aec016400b8046002c003807f0cde0ecc044808c8023084400840198422098c89f4009801200e40008211014e2c3429e879d082e264c2cc83e910ee00640a14039801200e40de8211183e00d410b87f51092011c31440398422014c1088c1f001200d41b982170fe620a40188211183e00d410b87f50f9a01240178b6501ae037467d80d30072373c60a8df1096e00f405d8121028e03cc09f40318422029c13a82471eaa38dc7c18f7b11960d046868f79062600ea004c0310012000499583fb20ee044a029c24b01a244fa018c0310011013e108801280630844018800b00a6037c1f88e6f005e05347f340098422002412580d1227e4cac1338ade801300249958047808e1112004c2110016001c06f83f101a209d404a8211183e3fcc73d9051029a0024375863a809344f40c74047887e05cc1fd800c805311d49f688a9009d0086010806b14e500760fb8547162a200200bc1ef03d600ba00ac15503e100169828005002309d40534005a5e217041e285ef0bc601ec0308011079a506c926801509ca1bcc00b84fd061a0c4416a83730046006c03f8065081600140a8839f109e035c9358079013e20ac3db801c802b0054008924d2836170403082ad01ca43d4350807d1ffa04240ed401580224934978893b082e1e7c03f80150262013200ad24d082e006a008c5c100c201ec2f192f100521bcc37a830d0022008c057803700ca05441cf809f079600541ce8235137e01c41d984fe8023170401492f100f61bcc18686ed0dea178c008803700ca0a4c042845880231704030802925e201ec379830d0dea02b403f80a5001e0ecc8e18d070526004458081888053178c97880490052011c0458459015e00dc09885c100c208d40c68a9905ee2302023c065000d00a60148047015e0382023c5c1240e0622014c5c100c201242f181db011600a40b0875b0d8e4bc401180af006e04c4026802f14ea29ec5438a77203244dc54c864901661e1c0ee822706e6011a024c5c100c2092c03d92f1005201240b380af006e20fc098804d18b20e8400c8055053d01262e08061269a14f4266844d00ba001a014c1fd00e9000e00380d1000609fc0038049000e0344139802905fe001c0888a9901a2008c050805d009a51a404e81350316024603580c680530bfc1828007001e0ecc04c80d1005209cc982809104c90266003804981a2012413e409189fa1e74048914f12b1024692692e104fa029a041c80f033a020a046c05d01ed022605784fd0ca902162ad80248107000422240578cc2059c1eb80e680a3113c5f2404f858a192c40588cd11ca492c33d40478e12057c1c98047063a0c640948186808f1c241c980b7008e20c418b92b8808f078407140399c2a0ffc6fe400f807203e48f181cb001e00dc05f8090801f478c0ee80390d8e18dc2a280f900ae18843cb8549004602bc04c805f024a03b41b9873b0bde020c07780690c86003c9818b54807307042a2843b088a00e43cb91710702013a01cd42b23c6072c0488006802f005c01c8036807b1cac01e846b0b0e0c3a01cc047086e3ebc01c401780fe10ac21a92b5002e01747e080ae802f058c00b404fa46248b4028404b824600c200bcfaf002d010e00383b300e6026a01cc0bd00ca0344804827f010a3a540a6804d005e44dc16280a9019a29ac53940318026001c02d85c9000200c43cb80d104fa493449284d500ca074a018c0010766032c2c5805c802709fc053400780264b3401880c3006e00e407b84071bce036498280070b6a012c7af8c771c8613c40a682c0806300dc00984051371004e01b80130f0200c49d385a70392470c29c8011002a010c97084051885010e20b80890af500c60098781006e4bc405c401380061bcc00988f10dea00c45319301099e006c2b7850e8063010c01b802308e6013a009c043002613f48e1801125c2000c01b83f1006238e2021c0370006010c00d8037000613f48e1801125c20fc471c814d1ead00c601b83f10de6000c0099305006213f469783e9011900c601c80f70b6200c427e89072386004400a92e101fe3e1a009c013006d010e1fd80431c6d030e0b180168173091c00940af972a04e2055cb950191008e5ca802281432e540b7404d972a013204ecb950155026e5ca8164812f2e5408a4095972a073a048cb95027502365ca8ad680ff2e5408f407b972a049a034cb9501d101865ca895e80bb2e54057402d972a027200bc0610dfa01fc7af8017030603da00bcfbd012e1fd43e680330b72188402e8de7008e10ac21a802d1f6a005c03d8f2f1c8601a425e814d01f501767de80370c42025c3fa87c30f9a)) (q (ReplayFast.packedGroup 5 0x140048180800f1b740538023008600a4025806b000d003608c803a800f008c01780b115050006053800700020134006807509ee00b2006c00100ca00e4028801c80030004003800507ee001c0d8800100460034176800f004a006c00c8010803709cc17d8b20801f02943ce800f0bf200142f7853d161a105c95e89930d9a031c312801b006a043200dc0230f0e11cc04987070e1201ac5408a770a72107c0ba80c0801b000400385ef001a01bc002804f008e46a4010400d86c6006a003c00700021bcc00184e5000a17e42fe86ed0dea0034032806902a201b404f802b082e00b42eb89da80570134050807f00d600ac06a8ec4801b000c56f8180800f00040038039001a0072012c10f018d006e03f80eb0046192c02489b500d600fa000c00100362f6c01a805b04fd000601180010442006c01e807f003a00da00dc023004a09f400d8bdb249a09fc98289ea8037008c012801a801b00c40064019800a0ffc00c402180320ffc008400d801a0082028c44d0041013e055802080970a640b840498532025a023cd630041010e9d780208013002408e40419852008201ed469004100ee004834c80730a6402e403587ba0082019d26d004100c69cc8020804b0a64038401f856e008200cc0091d7500560048e228023002475f400b9dde0026053800b0022000400780090422420c2de80f5020e09d2005c00b04220024008908302b6000c1864011802a004400482110032420c2f0827507d2018ca0d84d90492001c020810300ad006600a800b801615d200ac00300230844004830d04ea004400a800b00a2007c1e840158012084418682750022006400a800b005e16d4019824b2106178c00f80b510ee043414f8603059a258200ac015029a01d200fc009249a13641564019802200641fd83ff1d1d0066008800b0c110046108800902660c32004c0a70012002e00290828013029c02780090422002c13a8239003217f4008401980122a64005821104ea08d4004804f0422006402f801f0ca601ac06a401f98a62cac00ec0910099006600186f3062100461738025003e0a34538921c801b069436e81411a81002e053800b00120844039916f001a0bf402e8011008607dc00c85f102d2064c4a580f105b50066005801103ee0024006812b042209d4144933b011e0ca4040801c8023002c004916f001a0174001821104ea0044634810c8023002c006812b05fa084413a827f05c60a2404783290002000c586853d014a021c041400d842209d4111827f0bde002c004916f00e6008418886f3004601743258247005e29e454388e50f16201c46292c68017029c0048a990016) (q (ReplayFast.packedGroup 3 0xbfc18080a7000a2e045438b4516a211d41ca813502be04c4000802317021e343cf84e527da00a4450811b01662da40198273179900160008003014e40640e58a9906021e7c00386fd0df614f403d8949000a007a003c00109ca000c0538a99000a001c03d804f00ca0102003c00115320c043cf8bcc800b008c3c3802900d62a0a001c0011532008c0008387000e2e043c68a87070a089c1b98003000a1abc0c083630019001e01180010f0e0e14113837d00060014357830303020d8c00a81191506267c53b400580021e7c49d807f1026002a001c0030de6004a001c0012032072400184e5000e0854053800304fe) (ReplayFast.packedGroup 2 0x183b30001000e0008a9906e644dc113879f000600fca249297004e0114384836307de112c2d88023000600fc00b87090a62057c017878d146e019c1f788a1114620ac886835306aa2e441d28077022e1efa001c0010046000c89b822700b24a5c54c834906fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30963 : (runProg 6 (evenMask 217) (s30963,get4 s30963 0) p30963).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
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
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6357 := (m.poolC false [23, 29] [30] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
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
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h4 h22 h36 h68 h76 h86 h88 h90 h92 h100 h102 h104 h106 h124
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30963 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3521,(R Z7662 u92 92),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4757,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 (R u4 Z1834 4) 36),Z5939,(R u36 (R u4 Z1834 4) 36),(R u36 (R u4 Z1834 4) 36)⟩,⟨(R Z2696 u100 100),(R Z7002 u104 104),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u65 Z225 65),Z3722,(R Z7779 u104 104),(R u65 Z225 65)⟩,⟨Z1023,(R (R (R Z4947 u22 22) u76 76) u86 86),Z1023,Z1023⟩,⟨Z2107,Z6210,Z2107,Z2107⟩,⟨Z2896,Z7139,Z2896,Z2896⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z3986 u22 22) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1332 90),(R (R Z5202 u22 22) u86 86),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2295,Z6439,Z2295,Z2295⟩,⟨(R u124 (R Z3123 u92 92) 124),Z7290,(R u124 (R Z3123 u92 92) 124),(R u124 (R Z3123 u92 92) 124)⟩⟩,⟨⟨Z690,(R (R Z4298 u22 22) u86 86),Z690,Z690⟩,⟨(R u90 Z1533 90),(R (R Z5414 u22 22) u86 86),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2512 49),(R Z6635 u104 104),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3260 127),(R Z7529 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3575,(R Z7685 u92 92),(R u65 Z27 65)⟩,⟨(R Z913 u86 86),(R (R Z4793 u22 22) u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1911,(R Z6075 u104 104),Z1911,Z1911⟩,⟨Z2753,Z7047,Z2753,Z2753⟩⟩,⟨⟨(R u102 Z282 102),Z3758,(R Z7831 u104 104),(R u102 Z282 102)⟩,⟨Z1142,(R (R Z5037 u76 76) u106 106),Z1142,Z1142⟩,⟨Z2141,Z6262,Z2141,Z2141⟩,⟨(R u113 Z2947 113),Z7166,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z482 u26 26),(R (R Z4096 u76 76) u106 106),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1362,(R (R Z5314 u22 22) u86 86),Z1362,Z1362⟩,⟨Z2349,Z6495,Z2349,Z2349⟩,⟨Z3175,(R Z7378 u104 104),Z3175,Z3175⟩⟩,⟨⟨Z712,Z4440,Z712,Z712⟩,⟨Z1606,Z5628,Z1606,Z1606⟩,⟨(R u113 Z2537 113),Z6667,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3298 127),(R (R Z7550 u88 88) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3620,Z7724,(R u1 Z45 1)⟩,⟨Z964,Z4878,Z964,Z964⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z6122 u92 92),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R Z2801 u86 86),(R Z7091 u88 88),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u79 Z335 79),Z3817,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1190,(R (R Z5077 u22 22) u86 86),Z1190,Z1190⟩,⟨Z2158,Z6331,Z2158,Z2158⟩,⟨(R u124 (R u90 Z2995 90) 124),(R Z7212 u88 88),(R u124 (R u90 Z2995 90) 124),(R u124 (R u90 Z2995 90) 124)⟩⟩,⟨⟨(R u79 Z556 79),Z4180,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1418 u26 26) u60 60),(R (R Z5348 u22 22) u86 86),(R (R Z1418 u26 26) u60 60),(R (R Z1418 u26 26) u60 60)⟩,⟨(R u102 Z2383 102),Z6550,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3215,Z7460,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z734 15),Z4628,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5735 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2570 113),Z6702,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3376,(R Z7573 u92 92),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3684,(R Z7753 u104 104),(R u65 Z129 65)⟩,⟨Z981,(R Z4910 u76 76),Z981,Z981⟩,⟨Z2029,Z6158,Z2029,Z2029⟩,⟨(R u127 Z2852 127),Z7120,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z377,Z3868,Z377,Z377⟩,⟨(R u90 Z1264 90),(R Z5165 u106 106),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2240,(R (R Z6374 u88 88) u104 104),Z2240,Z2240⟩,⟨(R u127 Z3057 127),Z7251,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4262 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1482,(R (R (R Z5390 u22 22) u86 86) u106 106),Z1482,Z1482⟩,⟨Z2454,Z6587,Z2454,Z2454⟩,⟨(R u63 Z3235 63),(R (R Z7510 u88 88) u92 92),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4694,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1815 u100 100),Z5836,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2623 113),(R Z6949 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3460,(R Z7639 u92 92),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3540,(R (R Z7671 u92 92) u104 104),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4767,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u36 (R u4 Z1838 4) 36),Z6038,(R u36 (R u4 Z1838 4) 36),(R u36 (R u4 Z1838 4) 36)⟩,⟨(R u49 Z2707 49),(R Z7018 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3733,Z7789,(R u65 Z233 65)⟩,⟨(R Z1048 u22 22),(R Z4953 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2122,Z6222,Z2122,Z2122⟩,⟨(R (R Z2909 u88 88) u104 104),Z7144,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z449 65),Z4018,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R u90 Z1336 90) u92 92),(R (R Z5207 u22 22) u86 86),(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,⟨Z2319,(R (R Z6466 u92 92) u104 104),Z2319,Z2319⟩,⟨(R u63 Z3128 63),(R Z7309 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z694,(R (R Z4304 u22 22) u86 86),Z694,Z694⟩,⟨Z1542,(R Z5436 u106 106),Z1542,Z1542⟩,⟨(R u49 Z2524 49),(R Z6642 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3267 63),(R Z7534 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3585,Z7692,(R u65 Z32 65)⟩,⟨Z934,(R (R Z4798 u22 22) u86 86),Z934,Z934⟩,⟨(R u102 Z1956 102),Z6086,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2775 u22 22),Z7052,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u102 Z291 102),Z3762,Z7839,(R u102 Z291 102)⟩,⟨Z1155,(R Z5042 u76 76),Z1155,Z1155⟩,⟨Z2145,Z6290,Z2145,Z2145⟩,⟨(R u113 Z2956 113),Z7172,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u90 Z491 90),Z4122,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1381,(R (R (R Z5320 u22 22) u86 86) u106 106),Z1381,Z1381⟩,⟨Z2355,Z6514,Z2355,Z2355⟩,⟨Z3188,(R Z7400 u88 88),Z3188,Z3188⟩⟩,⟨⟨Z716,Z4492,Z716,Z716⟩,⟨Z1630,Z5644,Z1630,Z1630⟩,⟨(R u49 Z2542 49),Z6675,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3318,(R Z7555 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3639,Z7732,(R u65 Z69 65)⟩,⟨Z969,(R Z4884 u106 106),Z969,Z969⟩,⟨Z1978,Z6134,Z1978,Z1978⟩,⟨(R u63 Z2814 63),Z7106,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3829,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1200,(R (R Z5083 u22 22) u86 86),Z1200,Z1200⟩,⟨Z2211,Z6342,Z2211,Z2211⟩,⟨(R u124 (R u90 Z3006 90) 124),(R (R Z7231 u92 92) u104 104),(R u124 (R u90 Z3006 90) 124),(R u124 (R u90 Z3006 90) 124)⟩⟩,⟨⟨(R u4 Z573 4),(R (R Z4190 u22 22) u86 86),(R u4 Z573 4),(R u4 Z573 4)⟩,⟨Z1455,(R (R Z5355 u22 22) u86 86),Z1455,Z1455⟩,⟨Z2390,Z6559,Z2390,Z2390⟩,⟨Z3220,(R Z7490 u88 88),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z743 79),Z4638,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1737 u38 38),(R Z5817 u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2574 113),Z6711,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3412,Z7596,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3694,Z7758,(R u4 Z158 4)⟩,⟨Z985,(R Z4924 u76 76),Z985,Z985⟩,⟨Z2038,Z6170,Z2038,Z2038⟩,⟨Z2870,Z7124,Z2870,Z2870⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3879,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u90 Z1271 90),Z5169,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u36 Z2244 36),(R Z6386 u88 88),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u124 Z3099 124),Z7256,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4269 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1494,(R (R Z5396 u22 22) u86 86),Z1494,Z1494⟩,⟨Z2478,Z6599,Z2478,Z2478⟩,⟨(R u63 Z3247 63),(R Z7517 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z764 15),Z4710,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u36 Z1821 36),(R Z5844 u106 106),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2634 113),(R Z6957 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3465,(R (R Z7645 u92 92) u104 104),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3547,(R Z7677 u92 92),(R u65 Z19 65)⟩,⟨Z864,Z4780,Z864,Z864⟩,⟨(R Z1893 u38 38),(R Z6054 u92 92),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2732 113),Z7023,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z247,Z3741,(R Z7819 u104 104),Z247⟩,⟨(R Z1071 u86 86),(R (R Z4984 u76 76) u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2131 u106 106),Z6231,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u49 Z2917 49),(R Z7154 u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z459,Z4038,Z459,Z459⟩,⟨(R (R u90 Z1340 90) u92 92),Z5257,(R (R u90 Z1340 90) u92 92),(R (R u90 Z1340 90) u92 92)⟩,⟨Z2329,(R Z6474 u92 92),Z2329,Z2329⟩,⟨(R u127 Z3152 127),Z7331,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z702,(R Z4344 u106 106),Z702,Z702⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5461,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2528 113),(R Z6650 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3274 63),(R Z7538 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3596,Z7699,(R u4 (R u1 Z37 1) 4)⟩,⟨Z940,Z4834,Z940,Z940⟩,⟨(R u102 Z1960 102),Z6098,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R (R Z2779 u22 22) u38 38),Z7081,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u15 Z308 15),Z3769,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1176 u88 88),(R (R Z5057 u22 22) u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2149,Z6306,Z2149,Z2149⟩,⟨Z2971,Z7178,Z2971,Z2971⟩⟩,⟨⟨(R u15 Z513 15),Z4142,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1390 u92 92),(R (R Z5324 u22 22) u86 86),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2364,Z6534,Z2364,Z2364⟩,⟨Z3197,Z7422,Z3197,Z3197⟩⟩,⟨⟨Z720,Z4510,Z720,Z720⟩,⟨(R Z1656 u88 88),Z5702,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2546 49),Z6683,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3326,(R Z7559 u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3654,Z7739,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z973 4),Z4889,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2015,(R Z6142 u104 104),Z2015,Z2015⟩,⟨(R u127 Z2834 127),(R (R Z7111 u92 92) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z356,Z3842,Z356,Z356⟩,⟨(R Z1205 u22 22),Z5090,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2218,(R (R Z6355 u88 88) u92 92),Z2218,Z2218⟩,⟨(R u63 Z3035 63),(R Z7236 u92 92),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z581,Z4196,Z581,Z581⟩,⟨Z1469,(R (R Z5362 u22 22) u86 86),Z1469,Z1469⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6567,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3224,(R Z7500 u88 88),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z748 79),(R Z4656 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1783,Z5823,Z1783,Z1783⟩,⟨Z2593,(R Z6894 u104 104),Z2593,Z2593⟩,⟨Z3433,(R Z7617 u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u4 Z162 4),Z3703,Z7762,(R u4 Z162 4)⟩,⟨(R u4 Z990 4),(R Z4936 u76 76),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u36 Z2048 36),(R Z6186 u92 92),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2878,(R Z7130 u104 104),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z408 1),Z3883,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1287,Z5187,Z1287,Z1287⟩,⟨(R u36 Z2251 36),(R Z6402 u92 92),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R u124 Z3109 124),(R Z7275 u104 104),(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4282 u22 22) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1499,(R (R (R Z5402 u22 22) u86 86) u106 106),Z1499,Z1499⟩,⟨(R Z2501 u104 104),Z6611,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3251 127),(R Z7521 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4733 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u36 (R u4 Z1825 4) 36),Z5857,(R u36 (R u4 Z1825 4) 36),(R u36 (R u4 Z1825 4) 36)⟩,⟨(R u36 Z2666 36),(R Z6972 u92 92),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3491,(R Z7649 u92 92),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3555,(R Z7681 u92 92),(R u65 Z23 65)⟩,⟨(R Z888 u26 26),(R (R Z4787 u22 22) u86 86),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u102 Z1899 102),Z6063,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2743 113),(R Z7041 u92 92),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3746,(R Z7826 u104 104),(R (R Z272 u22 22) u38 38)⟩,⟨Z1129,(R Z5030 u76 76),Z1129,Z1129⟩,⟨Z2137,(R Z6246 u92 92),Z2137,Z2137⟩,⟨(R u49 Z2932 49),Z7158,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z472,(R (R (R Z4058 u22 22) u76 76) u86 86),Z472,Z472⟩,⟨Z1345,Z5288,Z1345,Z1345⟩,⟨Z2344,(R Z6482 u92 92),Z2344,Z2344⟩,⟨(R u127 Z3163 127),(R Z7338 u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z707,Z4360,Z707,Z707⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5597,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2532 113),Z6658,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3294 127),(R (R Z7546 u88 88) u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3616,(R Z7715 u104 104),(R u1 Z41 1)⟩,⟨Z950,Z4855,Z950,Z950⟩,⟨(R u102 Z1970 102),Z6106,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2790,(R Z7086 u88 88),Z2790,Z2790⟩⟩,⟨⟨(R u15 Z320 15),Z3810,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1181,Z5072,Z1181,Z1181⟩,⟨Z2153,(R Z6322 u104 104),Z2153,Z2153⟩,⟨(R (R Z2989 u26 26) u60 60),(R Z7204 u88 88),(R (R Z2989 u26 26) u60 60),(R (R Z2989 u26 26) u60 60)⟩⟩,⟨⟨(R u15 Z531 15),Z4170,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1400,(R (R Z5344 u22 22) u86 86),Z1400,Z1400⟩,⟨(R u102 Z2376 102),(R Z6542 u104 104),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3211,(R Z7429 u92 92),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z726 15),Z4544,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5727,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2550 49),Z6691,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3357,(R Z7563 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3670,(R Z7749 u104 104),(R u1 Z104 1)⟩,⟨Z977,Z4898,Z977,Z977⟩,⟨(R Z2024 u104 104),Z6150,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2846 127),(R Z7116 u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u4 Z366 4),Z3849,(R u4 Z366 4),(R u4 Z366 4)⟩,⟨(R Z1257 u26 26),Z5126,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2230,(R Z6363 u88 88),Z2230,Z2230⟩,⟨(R u127 (R u124 Z3049 124) 127),Z7245,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨Z618,Z4242,Z618,Z618⟩,⟨Z1478,(R (R Z5368 u22 22) u86 86),Z1478,Z1478⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6576 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3228,(R (R (R Z7505 u88 88) u92 92) u104 104),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z754 79),Z4676,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1810,Z5828,Z1810,Z1810⟩,⟨(R u49 Z2609 49),(R Z6910 u104 104),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3452,Z7632,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3710,Z7768,(R u1 Z201 1)⟩,⟨(R (R Z1019 u68 68) u88 88),(R (R (R Z4941 u22 22) u76 76) u86 86),(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨Z2083,Z6198,Z2083,Z2083⟩,⟨Z2883,Z7134,Z2883,Z2883⟩⟩,⟨⟨(R u1 Z420 1),(R Z3974 u76 76),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u90 Z1322 90),(R (R Z5196 u22 22) u86 86),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u36 Z2260 36),Z6426,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R u124 (R Z3119 u92 92) 124),Z7284,(R u124 (R Z3119 u92 92) 124),(R u124 (R Z3119 u92 92) 124)⟩⟩,⟨⟨Z671,(R (R Z4290 u22 22) u86 86),Z671,Z671⟩,⟨Z1510,(R (R Z5408 u22 22) u86 86),Z1510,Z1510⟩,⟨(R Z2505 u104 104),Z6627,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3256 127),(R Z7525 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z4744 u76 76) u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u36 Z1830 36),Z5870,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u124 Z2682 124),(R Z6994 u104 104),(R u124 Z2682 124),(R u124 Z2682 124)⟩,⟨Z3498,(R Z7655 u92 92),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3522,(R (R Z7667 u92 92) u104 104),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4761 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1835 36),Z6030,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2700,(R Z7009 u104 104),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z226 65),Z3724,(R Z7780 u104 104),(R u65 Z226 65)⟩,⟨Z1037,(R (R (R Z4948 u22 22) u76 76) u86 86),Z1037,Z1037⟩,⟨Z2108,Z6214,Z2108,Z2108⟩,⟨(R Z2906 u104 104),Z7140,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z3988 u22 22) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1333 90),(R (R Z5203 u22 22) u86 86),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2300,Z6446,Z2300,Z2300⟩,⟨Z3124,Z7292,Z3124,Z3124⟩⟩,⟨⟨Z691,(R (R Z4300 u22 22) u86 86),Z691,Z691⟩,⟨Z1536,(R (R Z5416 u22 22) u86 86),Z1536,Z1536⟩,⟨(R u49 Z2514 49),(R Z6636 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3261 127),(R Z7530 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3578,(R Z7687 u92 92),(R u65 Z28 65)⟩,⟨Z917,(R (R Z4794 u22 22) u86 86),Z917,Z917⟩,⟨Z1912,Z6078,Z1912,Z1912⟩,⟨Z2755,Z7048,Z2755,Z2755⟩⟩,⟨⟨Z284,Z3759,(R Z7832 u104 104),Z284⟩,⟨Z1151,(R (R Z5038 u76 76) u106 106),Z1151,Z1151⟩,⟨Z2142,(R Z6266 u104 104),Z2142,Z2142⟩,⟨(R u113 Z2952 113),Z7169,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4098 u76 76),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1364,(R (R Z5315 u22 22) u86 86),Z1364,Z1364⟩,⟨Z2351,(R Z6507 u104 104),Z2351,Z2351⟩,⟨Z3177,(R Z7379 u104 104),Z3177,Z3177⟩⟩,⟨⟨Z713,Z4466,Z713,Z713⟩,⟨Z1617,Z5629,Z1617,Z1617⟩,⟨(R u113 Z2538 113),Z6670,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3299 127),(R (R Z7551 u88 88) u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3632,Z7726,(R u65 Z66 65)⟩,⟨Z965,Z4879,Z965,Z965⟩,⟨(R u102 Z1975 102),Z6126,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2806,(R Z7092 u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z340 79),Z3823,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1191,(R (R Z5080 u22 22) u86 86),Z1191,Z1191⟩,⟨Z2159,Z6334,Z2159,Z2159⟩,⟨(R u90 Z2998 90),(R Z7213 u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z557 79),Z4186,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1420 u26 26) u60 60),(R (R Z5349 u22 22) u86 86),(R (R Z1420 u26 26) u60 60),(R (R Z1420 u26 26) u60 60)⟩,⟨Z2384,Z6551,Z2384,Z2384⟩,⟨Z3217,Z7483,Z3217,Z3217⟩⟩,⟨⟨(R u15 Z735 15),Z4632,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5743,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2571 113),Z6703,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3378,(R Z7577 u92 92),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3686,Z7754,(R u65 Z130 65)⟩,⟨(R u4 Z982 4),(R Z4917 u76 76),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u36 Z2035 36),Z6159,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2855,(R Z7121 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3873,(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨(R u90 Z1265 90),Z5166,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2241,(R (R Z6375 u88 88) u104 104),Z2241,Z2241⟩,⟨(R u127 Z3061 127),Z7252,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4264 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1490,(R (R Z5392 u22 22) u86 86),Z1490,Z1490⟩,⟨Z2475,Z6590,Z2475,Z2475⟩,⟨(R u63 Z3237 63),(R (R Z7511 u88 88) u92 92),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4696,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1817,(R Z5838 u106 106),Z1817,Z1817⟩,⟨(R u113 Z2624 113),(R (R Z6952 u88 88) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3462,(R Z7641 u92 92),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3542,(R (R Z7672 u92 92) u104 104),(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4768 u22 22) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1839 36),Z6042,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u49 Z2719 49),(R Z7019 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3735,Z7790,(R u65 Z237 65)⟩,⟨Z1063,(R Z4955 u76 76),Z1063,Z1063⟩,⟨Z2125,Z6223,Z2125,Z2125⟩,⟨(R (R Z2910 u88 88) u104 104),Z7151,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z450 65),Z4020,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R u90 Z1337 90) u92 92),Z5211,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2326,(R (R Z6467 u92 92) u104 104),Z2326,Z2326⟩,⟨(R u63 Z3136 63),(R Z7310 u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z695,(R (R Z4310 u22 22) u86 86),Z695,Z695⟩,⟨(R u90 Z1545 90),Z5439,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2525 113),(R Z6643 u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3268 63),(R Z7535 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3589,Z7694,(R u65 Z34 65)⟩,⟨Z936,Z4802,Z936,Z936⟩,⟨(R u102 Z1957 102),Z6090,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z2776 u22 22) u38 38),Z7067,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R Z294 u86 86),Z3763,Z7843,(R Z294 u86 86)⟩,⟨Z1167,(R Z5047 u76 76),Z1167,Z1167⟩,⟨Z2146,(R Z6294 u88 88),Z2146,Z2146⟩,⟨(R u113 Z2958 113),(R Z7174 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z4126 u22 22) u86 86),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1382,(R (R Z5321 u22 22) u86 86),Z1382,Z1382⟩,⟨Z2358,Z6518,Z2358,Z2358⟩,⟨Z3194,(R Z7401 u88 88),Z3194,Z3194⟩⟩,⟨⟨Z717,Z4494,Z717,Z717⟩,⟨Z1631,Z5647,Z1631,Z1631⟩,⟨(R u49 Z2543 49),Z6679,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3320,(R Z7556 u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3641,(R Z7734 u104 104),(R u65 Z70 65)⟩,⟨Z970,(R Z4885 u106 106),Z970,Z970⟩,⟨Z2001,Z6135,Z2001,Z2001⟩,⟨(R u63 Z2815 63),(R Z7108 u92 92),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3830,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1201,(R (R Z5084 u22 22) u86 86),Z1201,Z1201⟩,⟨Z2212,Z6346,Z2212,Z2212⟩,⟨(R u90 Z3009 90),(R Z7233 u92 92),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z577,(R (R Z4191 u22 22) u86 86),Z577,Z577⟩,⟨Z1464,(R (R (R Z5356 u22 22) u86 86) u106 106),Z1464,Z1464⟩,⟨(R u102 Z2394 102),Z6562,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3221,(R Z7491 u88 88),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z744 79),Z4640,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5818 u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2575 113),(R Z6889 u92 92),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3417,Z7604,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u36 (R u4 Z159 4) 36),Z3697,Z7759,(R u36 (R u4 Z159 4) 36)⟩,⟨(R u4 Z986 4),(R Z4925 u76 76),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2039,Z6174,Z2039,Z2039⟩,⟨Z2871,Z7125,Z2871,Z2871⟩⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),Z3880,(R (R (R Z404 u68 68) u88 88) u104 104),(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨Z1273,(R Z5175 u106 106),Z1273,Z1273⟩,⟨Z2246,(R Z6390 u88 88),Z2246,Z2246⟩,⟨(R u124 Z3100 124),(R Z7258 u104 104),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4270 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1495,(R (R (R Z5398 u22 22) u86 86) u106 106),Z1495,Z1495⟩,⟨Z2479,(R Z6602 u104 104),Z2479,Z2479⟩,⟨(R u127 Z3248 127),(R Z7518 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z765 15),Z4712,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u36 (R u4 Z1822 4) 36),(R Z5847 u106 106),(R u36 (R u4 Z1822 4) 36),(R u36 (R u4 Z1822 4) 36)⟩,⟨(R u113 Z2635 113),(R Z6958 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3467,(R Z7646 u92 92),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3550,(R Z7678 u92 92),(R u65 Z20 65)⟩,⟨(R (R Z885 u22 22) u26 26),Z4781,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R Z1894 u38 38),Z6058,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2733 113),Z7026,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z249,Z3742,(R Z7822 u104 104),Z249⟩,⟨(R Z1072 u86 86),(R Z4990 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2133 u106 106),Z6234,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u49 Z2920 49),(R Z7155 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z463,Z4040,Z463,Z463⟩,⟨Z1341,Z5264,Z1341,Z1341⟩,⟨Z2338,(R Z6476 u92 92),Z2338,Z2338⟩,⟨(R u127 Z3153 127),(R Z7332 u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z704,Z4348,Z704,Z704⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5484,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2529 113),(R Z6651 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R (R Z7539 u88 88) u104 104),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3613,Z7702,(R u4 (R u1 Z38 1) 4)⟩,⟨Z941,Z4835,Z941,Z941⟩,⟨(R u102 Z1967 102),Z6099,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2781,(R (R Z7083 u88 88) u92 92),Z2781,Z2781⟩⟩,⟨⟨(R u15 Z309 15),Z3771,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1177 u88 88),Z5061,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2150,Z6310,Z2150,Z2150⟩,⟨Z2982,(R Z7181 u104 104),Z2982,Z2982⟩⟩,⟨⟨(R u15 Z517 15),Z4146,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1392 u92 92),(R (R Z5326 u22 22) u86 86),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2367,Z6535,Z2367,Z2367⟩,⟨Z3200,(R Z7423 u92 92),Z3200,Z3200⟩⟩,⟨⟨Z721,Z4524,Z721,Z721⟩,⟨(R (R Z1657 u88 88) u92 92),Z5704,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u49 Z2547 49),Z6686,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3327,(R Z7560 u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3661,Z7740,(R u4 (R u1 Z92 1) 4)⟩,⟨Z974,Z4890,Z974,Z974⟩,⟨Z2016,(R Z6143 u104 104),Z2016,Z2016⟩,⟨(R u127 Z2837 127),(R Z7112 u92 92),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u4 Z359 4),Z3845,(R u4 Z359 4),(R u4 Z359 4)⟩,⟨(R Z1208 u22 22),Z5101,(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2219,(R Z6357 u88 88),Z2219,Z2219⟩,⟨(R u63 Z3036 63),(R Z7237 u92 92),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u4 Z582 4),Z4204,(R u4 Z582 4),(R u4 Z582 4)⟩,⟨Z1470,(R (R Z5365 u22 22) u86 86),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6570,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3225,(R (R Z7501 u88 88) u92 92),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z749 79),(R Z4658 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1791,Z5824,Z1791,Z1791⟩,⟨Z2594,Z6895,Z2594,Z2594⟩,⟨Z3434,Z7626,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z194,Z3706,Z7765,Z194⟩,⟨Z1000,(R (R (R Z4937 u22 22) u76 76) u86 86),Z1000,Z1000⟩,⟨(R u36 Z2049 36),Z6190,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2880,Z7131,Z2880,Z2880⟩⟩,⟨⟨(R u1 Z411 1),Z3885,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u90 Z1319 90),Z5189,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u36 Z2253 36),Z6406,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u124 Z3111 124),(R Z7277 u104 104),(R u124 Z3111 124),(R u124 Z3111 124)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4284 u22 22) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1500,(R (R Z5403 u22 22) u86 86),Z1500,Z1500⟩,⟨(R Z2502 u104 104),Z6614,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3252 127),(R Z7522 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z786 79),(R (R (R Z4735 u22 22) u76 76) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u36 (R u4 Z1827 4) 36),Z5859,(R u36 (R u4 Z1827 4) 36),(R u36 (R u4 Z1827 4) 36)⟩,⟨(R Z2669 u60 60),(R (R Z6975 u92 92) u104 104),(R Z2669 u60 60),(R Z2669 u60 60)⟩,⟨Z3493,(R Z7650 u92 92),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3557,(R Z7682 u92 92),(R u65 Z24 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z4788 u22 22) u86 86),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u102 Z1900 102),Z6066,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2744 113),Z7042,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3747,(R Z7827 u104 104),(R (R Z273 u22 22) u38 38)⟩,⟨Z1130,(R Z5031 u76 76),Z1130,Z1130⟩,⟨Z2138,Z6250,Z2138,Z2138⟩,⟨(R u113 Z2940 113),Z7159,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z474,(R (R (R Z4059 u22 22) u76 76) u86 86),Z474,Z474⟩,⟨Z1350,Z5289,Z1350,Z1350⟩,⟨Z2345,(R Z6486 u92 92),Z2345,Z2345⟩,⟨(R u127 Z3164 127),(R Z7340 u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z708,Z4368,Z708,Z708⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5601 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2533 113),Z6659,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R (R Z7547 u88 88) u104 104),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3617,(R Z7716 u104 104),(R u1 Z42 1)⟩,⟨Z951,Z4856,Z951,Z951⟩,⟨(R (R u102 Z1971 102) u104 104),Z6110,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u102 Z2791 102),(R (R Z7088 u88 88) u104 104),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u79 Z328 79),Z3813,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1187,(R (R Z5073 u22 22) u86 86),Z1187,Z1187⟩,⟨Z2154,(R Z6323 u104 104),Z2154,Z2154⟩,⟨(R Z2990 u26 26),(R Z7205 u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z550 79),Z4172,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1402,(R (R (R Z5345 u22 22) u86 86) u106 106),Z1402,Z1402⟩,⟨Z2377,(R Z6543 u104 104),Z2377,Z2377⟩,⟨Z3212,Z7445,Z3212,Z3212⟩⟩,⟨⟨(R u15 Z730 15),Z4550,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5728,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2551 49),Z6694,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3372,(R Z7564 u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3680,(R Z7750 u104 104),(R u65 Z126 65)⟩,⟨(R u4 Z978 4),Z4900,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z2025 u104 104),Z6151,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2847 127),(R Z7117 u92 92),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z369,Z3854,Z369,Z369⟩,⟨(R Z1259 u26 26),Z5134,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2236,(R Z6366 u88 88),Z2236,Z2236⟩,⟨(R u127 (R u124 Z3050 124) 127),Z7246,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4250,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1479,(R (R Z5369 u22 22) u86 86),Z1479,Z1479⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6582,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3229,(R (R Z7507 u88 88) u92 92),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z757 79),Z4678,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1812 u100 100),Z5831,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2610 49),(R Z6925 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3455,(R Z7633 u92 92),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3716,(R Z7776 u104 104),(R u1 Z212 1)⟩,⟨(R (R Z1020 u68 68) u92 92),(R (R (R Z4944 u22 22) u76 76) u86 86),(R (R Z1020 u68 68) u92 92),(R (R Z1020 u68 68) u92 92)⟩,⟨Z2084,Z6202,Z2084,Z2084⟩,⟨Z2884,Z7135,Z2884,Z2884⟩⟩,⟨⟨(R u1 Z426 1),Z3980,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1323 90),(R (R Z5197 u22 22) u86 86),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R Z2265 u60 60),Z6430,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R u124 (R Z3120 u92 92) 124),Z7286,(R u124 (R Z3120 u92 92) 124),(R u124 (R Z3120 u92 92) 124)⟩⟩,⟨⟨Z676,(R (R Z4292 u22 22) u86 86),Z676,Z676⟩,⟨Z1516,(R (R Z5409 u22 22) u86 86),Z1516,Z1516⟩,⟨(R u49 Z2509 49),(R Z6630 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3257 127),(R Z7526 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z793 79),(R Z4747 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u36 (R u4 Z1831 4) 36),Z5915,(R u36 (R u4 Z1831 4) 36),(R u36 (R u4 Z1831 4) 36)⟩,⟨(R u124 Z2684 124),Z6996,(R u124 Z2684 124),(R u124 Z2684 124)⟩,⟨Z3500,(R Z7657 u92 92),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3525,(R (R Z7668 u92 92) u104 104),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4763,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 (R u4 Z1836 4) 36),Z6031,(R u36 (R u4 Z1836 4) 36),(R u36 (R u4 Z1836 4) 36)⟩,⟨(R u49 Z2701 49),(R Z7016 u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3726,(R Z7781 u104 104),(R u65 Z227 65)⟩,⟨(R Z1045 u22 22),(R (R (R Z4949 u22 22) u76 76) u86 86),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2109,Z6215,Z2109,Z2109⟩,⟨(R Z2907 u88 88),Z7141,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u65 Z446 65),Z3992,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1334 90),(R (R Z5204 u22 22) u86 86),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2316,(R Z6450 u92 92),Z2316,Z2316⟩,⟨(R u63 Z3126 63),Z7296,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z692,(R (R Z4302 u22 22) u86 86),Z692,Z692⟩,⟨(R u90 Z1538 90),Z5431,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2515 49),(R Z6638 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3263 127),(R (R Z7532 u88 88) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3581,Z7688,(R u65 Z30 65)⟩,⟨Z922,(R (R Z4795 u22 22) u86 86),Z922,Z922⟩,⟨Z1923,Z6082,Z1923,Z1923⟩,⟨Z2764,Z7049,Z2764,Z2764⟩⟩,⟨⟨(R u102 Z286 102),Z3760,Z7833,(R u102 Z286 102)⟩,⟨Z1153,(R (R Z5039 u76 76) u106 106),Z1153,Z1153⟩,⟨Z2143,Z6278,Z2143,Z2143⟩,⟨(R u113 Z2953 113),Z7170,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4100 u76 76),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1366,(R (R Z5316 u22 22) u86 86),Z1366,Z1366⟩,⟨Z2352,Z6510,Z2352,Z2352⟩,⟨Z3182,(R Z7380 u104 104),Z3182,Z3182⟩⟩,⟨⟨Z714,Z4470,Z714,Z714⟩,⟨Z1628,(R Z5635 u106 106),Z1628,Z1628⟩,⟨(R u113 Z2540 113),Z6671,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3300 127),(R Z7553 u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3635,Z7728,(R u65 Z67 65)⟩,⟨Z966,Z4880,Z966,Z966⟩,⟨(R (R u102 Z1976 102) u104 104),Z6130,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u63 Z2808 63),(R Z7093 u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3826,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1192,(R (R (R Z5081 u22 22) u86 86) u106 106),Z1192,Z1192⟩,⟨Z2162,Z6338,Z2162,Z2162⟩,⟨(R u124 Z3002 124),(R Z7227 u92 92),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨Z568,Z4188,Z568,Z568⟩,⟨Z1447,(R (R Z5351 u22 22) u86 86),Z1447,Z1447⟩,⟨(R u102 Z2388 102),Z6555,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3218,Z7487,Z3218,Z3218⟩⟩,⟨⟨(R u15 Z741 15),Z4634,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1712,Z5747,Z1712,Z1712⟩,⟨(R u113 Z2572 113),Z6707,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3380,Z7587,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u36 (R u4 Z150 4) 36),Z3688,Z7755,(R u36 (R u4 Z150 4) 36)⟩,⟨Z983,(R Z4918 u76 76),Z983,Z983⟩,⟨(R u36 Z2036 36),Z6166,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2859,Z7122,Z2859,Z2859⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z3874,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R u90 Z1267 90),Z5167,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2242,(R Z6378 u88 88),Z2242,Z2242⟩,⟨(R u127 Z3062 127),Z7253,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4266 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1491,(R (R Z5393 u22 22) u86 86),Z1491,Z1491⟩,⟨Z2476,Z6591,Z2476,Z2476⟩,⟨(R u63 Z3239 63),(R Z7512 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4700,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u36 Z1819 36),(R Z5839 u106 106),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2632 113),(R Z6955 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3463,(R Z7642 u92 92),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3543,(R Z7673 u92 92),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4769,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1871,(R Z6046 u88 88),Z1871,Z1871⟩,⟨(R u113 Z2727 113),(R Z7020 u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3738,Z7794,(R u65 Z239 65)⟩,⟨Z1064,(R Z4962 u76 76),Z1064,Z1064⟩,⟨Z2128,Z6226,Z2128,Z2128⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z7152 u104 104),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4024 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R u90 Z1338 90) u92 92),Z5219,(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨Z2327,(R Z6470 u92 92),Z2327,Z2327⟩,⟨(R u63 Z3140 63),(R (R Z7313 u88 88) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z696,Z4320,Z696,Z696⟩,⟨(R Z1550 u86 86),Z5442,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2526 113),(R Z6646 u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3272 63),(R Z7536 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z35,Z3591,Z7695,Z35⟩,⟨Z937,Z4810,Z937,Z937⟩,⟨(R u102 Z1958 102),Z6091,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R (R Z2777 u22 22) u38 38),Z7071,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨Z300,Z3764,Z7845,Z300⟩,⟨Z1168,(R Z5048 u76 76),Z1168,Z1168⟩,⟨Z2147,Z6298,Z2147,Z2147⟩,⟨Z2961,(R Z7176 u92 92),Z2961,Z2961⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4128 u22 22) u86 86),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R Z1388 u92 92),(R (R Z5322 u22 22) u86 86),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2360,Z6526,Z2360,Z2360⟩,⟨Z3195,(R (R Z7404 u88 88) u104 104),Z3195,Z3195⟩⟩,⟨⟨Z718,Z4498,Z718,Z718⟩,⟨(R (R Z1653 u88 88) u92 92),Z5659,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u49 Z2544 49),Z6680,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3322,(R Z7557 u88 88),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3642,Z7736,(R u65 Z71 65)⟩,⟨Z971,(R Z4886 u106 106),Z971,Z971⟩,⟨Z2002,Z6138,Z2002,Z2002⟩,⟨(R u63 Z2824 63),(R Z7109 u92 92),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z353,Z3831,Z353,Z353⟩,⟨Z1202,(R (R Z5085 u22 22) u86 86),Z1202,Z1202⟩,⟨Z2214,(R Z6350 u88 88),Z2214,Z2214⟩,⟨Z3018,(R Z7234 u92 92),Z3018,Z3018⟩⟩,⟨⟨(R u4 Z579 4),(R (R Z4192 u22 22) u86 86),(R u4 Z579 4),(R u4 Z579 4)⟩,⟨Z1465,(R (R Z5359 u22 22) u86 86),Z1465,Z1465⟩,⟨(R Z2397 u106 106),Z6563,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3222,(R (R Z7494 u88 88) u104 104),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z745 79),Z4648,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1765,(R Z5819 u106 106),Z1765,Z1765⟩,⟨(R u113 Z2576 113),Z6890,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3418,Z7611,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u36 (R u4 Z160 4) 36),Z3699,Z7760,(R u36 (R u4 Z160 4) 36)⟩,⟨(R u4 Z987 4),(R Z4926 u76 76),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2040,(R Z6178 u88 88),Z2040,Z2040⟩,⟨Z2872,Z7126,Z2872,Z2872⟩⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),Z3881,(R (R (R Z405 u68 68) u88 88) u104 104),(R (R (R Z405 u68 68) u88 88) u104 104)⟩,⟨Z1274,(R Z5177 u106 106),Z1274,Z1274⟩,⟨(R u36 Z2247 36),(R Z6394 u88 88),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u124 Z3105 124),Z7260,(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4271 u22 22) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1496,(R (R (R Z5399 u22 22) u86 86) u106 106),Z1496,Z1496⟩,⟨Z2492,(R Z6603 u104 104),Z2492,Z2492⟩,⟨(R u127 Z3249 127),(R Z7519 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4718,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u36 Z1823 36),Z5853,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u113 Z2636 113),(R Z6964 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3488,(R Z7647 u92 92),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3551,(R Z7679 u92 92),(R u65 Z21 65)⟩,⟨(R (R Z886 u22 22) u26 26),(R (R Z4784 u22 22) u86 86),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R Z1896 u38 38),Z6061,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2738 113),Z7029,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3743,(R Z7823 u104 104),(R Z269 u38 38)⟩,⟨(R Z1074 u86 86),(R Z5008 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2134 u106 106),(R Z6238 u88 88),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u49 Z2921 49),(R Z7156 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z466,Z4048,Z466,Z466⟩,⟨Z1343,Z5265,Z1343,Z1343⟩,⟨Z2342,(R Z6478 u92 92),Z2342,Z2342⟩,⟨(R u127 Z3154 127),(R Z7334 u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z705,Z4352,Z705,Z705⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5485,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2530 113),Z6654,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3292 127),(R Z7542 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3614,(R Z7712 u104 104),(R u4 (R u1 Z39 1) 4)⟩,⟨Z948,Z4845,Z948,Z948⟩,⟨(R u102 Z1968 102),Z6102,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u102 Z2782 102),(R Z7084 u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u15 Z315 15),Z3774,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1179 u88 88),Z5062,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2151,Z6314,Z2151,Z2151⟩,⟨(R (R Z2987 u26 26) u60 60),Z7185,(R (R Z2987 u26 26) u60 60),(R (R Z2987 u26 26) u60 60)⟩⟩,⟨⟨(R u15 Z518 15),Z4160,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1393,(R (R Z5340 u22 22) u86 86),Z1393,Z1393⟩,⟨(R Z2369 u38 38),Z6539,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3201,(R Z7425 u92 92),Z3201,Z3201⟩⟩,⟨⟨Z722,Z4540,Z722,Z722⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5725 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2548 49),Z6687,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3351,(R Z7561 u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3665,(R Z7741 u104 104),(R u1 Z100 1)⟩,⟨Z975,Z4894,Z975,Z975⟩,⟨Z2019,Z6146,Z2019,Z2019⟩,⟨(R u127 Z2840 127),(R Z7113 u92 92),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u4 Z364 4),Z3847,(R u4 Z364 4),(R u4 Z364 4)⟩,⟨Z1235,Z5115,Z1235,Z1235⟩,⟨Z2223,(R Z6358 u88 88),Z2223,Z2223⟩,⟨(R u63 Z3037 63),(R Z7241 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u4 Z585 4),Z4210,(R u4 Z585 4),(R u4 Z585 4)⟩,⟨Z1471,(R (R (R Z5366 u22 22) u86 86) u106 106),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6574 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3226,(R (R Z7502 u88 88) u92 92),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z751 79),(R Z4660 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1808,Z5825,Z1808,Z1808⟩,⟨(R u49 Z2598 49),Z6897,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3439,Z7629,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3707,Z7766,(R u1 Z195 1)⟩,⟨(R (R (R Z1017 u68 68) u88 88) u92 92),(R (R (R Z4939 u22 22) u76 76) u86 86),(R (R (R Z1017 u68 68) u88 88) u92 92),(R (R (R Z1017 u68 68) u88 88) u92 92)⟩,⟨Z2050,Z6194,Z2050,Z2050⟩,⟨Z2881,Z7132,Z2881,Z2881⟩⟩,⟨⟨(R u1 Z414 1),Z3886,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1320 90),(R (R Z5193 u22 22) u86 86),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2255,Z6410,Z2255,Z2255⟩,⟨(R u124 Z3114 124),Z7279,(R u124 Z3114 124),(R u124 Z3114 124)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4286 u22 22) u86 86) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1503,(R (R Z5404 u22 22) u86 86),Z1503,Z1503⟩,⟨Z2503,Z6618,Z2503,Z2503⟩,⟨(R u127 Z3253 127),(R Z7523 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4736 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u36 (R u4 Z1828 4) 36),Z5863,(R u36 (R u4 Z1828 4) 36),(R u36 (R u4 Z1828 4) 36)⟩,⟨(R u124 Z2678 124),(R Z6977 u92 92),(R u124 Z2678 124),(R u124 Z2678 124)⟩,⟨Z3495,(R Z7651 u92 92),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3559,(R Z7683 u92 92),(R u65 Z25 65)⟩,⟨(R u90 Z904 90),(R (R Z4791 u22 22) u86 86),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u102 Z1901 102),Z6070,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2745 113),Z7043,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z275,Z3749,(R Z7828 u104 104),Z275⟩,⟨Z1133,(R Z5032 u76 76),Z1133,Z1133⟩,⟨Z2139,Z6254,Z2139,Z2139⟩,⟨(R u113 Z2943 113),Z7162,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z477,(R (R (R Z4060 u22 22) u76 76) u86 86),Z477,Z477⟩,⟨Z1351,Z5303,Z1351,Z1351⟩,⟨Z2347,(R Z6490 u92 92),Z2347,Z2347⟩,⟨(R u127 Z3165 127),(R Z7355 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z710,Z4422,Z710,Z710⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5607,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2534 113),Z6662,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 (R u124 Z3296 124) 127),(R (R Z7548 u88 88) u104 104),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3618,(R Z7717 u104 104),(R u1 Z43 1)⟩,⟨Z952,(R Z4876 u106 106),Z952,Z952⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z6114 u88 88),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u102 Z2793 102),(R Z7089 u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u79 Z331 79),Z3814,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1188,(R (R Z5075 u22 22) u86 86),Z1188,Z1188⟩,⟨Z2155,Z6326,Z2155,Z2155⟩,⟨(R (R Z2991 u26 26) u60 60),(R (R Z7208 u88 88) u104 104),(R (R Z2991 u26 26) u60 60),(R (R Z2991 u26 26) u60 60)⟩⟩,⟨⟨(R u79 Z551 79),Z4174,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1411,(R (R Z5346 u22 22) u86 86),Z1411,Z1411⟩,⟨Z2378,Z6546,Z2378,Z2378⟩,⟨Z3213,(R Z7446 u104 104),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z731 15),(R Z4624 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5729,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2568 113),Z6698,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3373,(R Z7565 u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3682,(R Z7751 u104 104),(R u65 Z127 65)⟩,⟨Z979,Z4902,Z979,Z979⟩,⟨(R Z2027 u104 104),Z6154,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2849 127),Z7118,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u4 Z370 4),Z3861,(R u4 Z370 4),(R u4 Z370 4)⟩,⟨(R Z1260 u26 26),(R Z5141 u106 106),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2237,(R Z6370 u88 88),Z2237,Z2237⟩,⟨(R u127 (R u124 Z3051 124) 127),Z7248,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4254 u22 22) u86 86),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1480,(R (R Z5370 u22 22) u86 86),Z1480,Z1480⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6583,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3233 63),(R (R Z7508 u88 88) u92 92),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z758,Z4680,Z758,Z758⟩,⟨(R Z1813 u100 100),Z5832,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2621 113),(R Z6939 u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3456,(R Z7637 u92 92),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3718,(R Z7777 u104 104),(R u1 Z213 1)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u92 92),(R (R (R (R Z4945 u22 22) u76 76) u86 86) u106 106),(R (R (R Z1021 u68 68) u88 88) u92 92),(R (R (R Z1021 u68 68) u88 88) u92 92)⟩,⟨Z2104,(R Z6206 u104 104),Z2104,Z2104⟩,⟨Z2885,Z7136,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z434 65),Z3982,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1324 90),(R (R Z5200 u22 22) u86 86),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u124 Z2274 124),Z6431,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 (R Z3121 u92 92) 124),Z7287,(R u124 (R Z3121 u92 92) 124),(R u124 (R Z3121 u92 92) 124)⟩⟩,⟨⟨Z688,(R (R Z4294 u22 22) u86 86),Z688,Z688⟩,⟨(R u90 Z1527 90),(R (R Z5411 u22 22) u86 86),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2510 49),(R Z6631 u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3258 127),(R Z7527 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z794 79),(R Z4748 u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u36 Z1832 36),Z5931,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u124 Z2688 124),Z6999,(R u124 Z2688 124),(R u124 Z2688 124)⟩,⟨Z3517,(R Z7658 u92 92),Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3536,(R (R Z7670 u92 92) u104 104),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4764,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 (R u4 Z1837 4) 36),Z6034,(R u36 (R u4 Z1837 4) 36),(R u36 (R u4 Z1837 4) 36)⟩,⟨(R u49 Z2706 49),(R Z7017 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3729,Z7788,(R u65 Z232 65)⟩,⟨(R Z1046 u22 22),(R (R (R Z4951 u22 22) u76 76) u86 86),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2121,Z6218,Z2121,Z2121⟩,⟨(R (R Z2908 u88 88) u104 104),Z7142,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z447 65),Z4000,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R u90 Z1335 90) u92 92),(R (R Z5205 u22 22) u86 86),(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨Z2318,(R Z6454 u92 92),Z2318,Z2318⟩,⟨(R u63 Z3127 63),(R (R Z7308 u88 88) u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z693,(R (R Z4303 u22 22) u86 86),Z693,Z693⟩,⟨(R u90 Z1539 90),Z5432,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2518 49),(R Z6639 u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3266 63),(R Z7533 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3582,(R Z7690 u104 104),(R u65 Z31 65)⟩,⟨Z923,(R (R Z4796 u22 22) u86 86),Z923,Z923⟩,⟨(R u102 Z1955 102),Z6083,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z2774 u38 38),Z7051,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u102 Z288 102),Z3761,Z7836,(R u102 Z288 102)⟩,⟨Z1154,(R (R Z5041 u76 76) u106 106),Z1154,Z1154⟩,⟨Z2144,Z6286,Z2144,Z2144⟩,⟨(R u113 Z2955 113),Z7171,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4106 u76 76),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1367,(R (R Z5319 u22 22) u86 86),Z1367,Z1367⟩,⟨Z2354,Z6511,Z2354,Z2354⟩,⟨Z3186,Z7389,Z3186,Z3186⟩⟩,⟨⟨Z715,(R Z4486 u106 106),Z715,Z715⟩,⟨Z1629,Z5643,Z1629,Z1629⟩,⟨Z2541,Z6674,Z2541,Z2541⟩,⟨Z3317,(R Z7554 u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3637,Z7730,(R u65 Z68 65)⟩,⟨Z967,Z4882,Z967,Z967⟩,⟨Z1977,Z6131,Z1977,Z1977⟩,⟨(R u63 Z2811 63),(R Z7094 u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3828,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1199,(R (R Z5082 u22 22) u86 86),Z1199,Z1199⟩,⟨Z2189,Z6339,Z2189,Z2189⟩,⟨(R u124 (R u90 Z3004 90) 124),(R Z7228 u92 92),(R u124 (R u90 Z3004 90) 124),(R u124 (R u90 Z3004 90) 124)⟩⟩,⟨⟨Z569,(R (R Z4189 u22 22) u86 86),Z569,Z569⟩,⟨Z1452,(R (R Z5352 u22 22) u86 86),Z1452,Z1452⟩,⟨(R u102 Z2389 102),Z6558,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3219,(R (R Z7489 u88 88) u92 92),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z742 79),Z4636,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u36 Z1727 36),Z5749,(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u113 Z2573 113),Z6710,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3395,(R Z7590 u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u36 (R u4 Z156 4) 36),Z3690,Z7757,(R u36 (R u4 Z156 4) 36)⟩,⟨(R u4 Z984 4),(R (R (R Z4921 u22 22) u76 76) u86 86),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u36 Z2037 36),Z6167,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2863,Z7123,Z2863,Z2863⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),Z3875,(R (R (R Z402 u68 68) u88 88) u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨(R u90 Z1268 90),Z5168,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2243,(R Z6382 u88 88),Z2243,Z2243⟩,⟨(R u127 Z3063 127),Z7255,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4268 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1493,(R (R Z5394 u22 22) u86 86),Z1493,Z1493⟩,⟨Z2477,Z6594,Z2477,Z2477⟩,⟨(R u63 Z3241 63),(R (R Z7515 u88 88) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z763 15),Z4708,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u36 Z1820 36),(R Z5843 u106 106),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2633 113),(R Z6956 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3464,(R Z7643 u92 92),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3546,(R Z7674 u92 92),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4773,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1892 u38 38),Z6050,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2731 113),(R Z7021 u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z244,Z3739,Z7795,Z244⟩,⟨(R Z1070 u86 86),(R Z4963 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2130 u106 106),Z6230,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2912,(R Z7153 u104 104),Z2912,Z2912⟩⟩,⟨⟨Z455,Z4034,Z455,Z455⟩,⟨(R u90 Z1339 90),Z5247,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2328,(R Z6471 u92 92),Z2328,Z2328⟩,⟨(R u127 Z3151 127),(R Z7317 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z697,Z4340,Z697,Z697⟩,⟨Z1553,Z5453,Z1553,Z1553⟩,⟨(R u113 Z2527 113),(R Z6647 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3273 63),(R Z7537 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3595,(R Z7698 u104 104),(R u4 (R u1 Z36 1) 4)⟩,⟨Z939,(R Z4831 u106 106),Z939,Z939⟩,⟨(R u102 Z1959 102),Z6094,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R Z2778 u22 22) u38 38),Z7079,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u15 Z302 15),Z3765,Z7846,(R u15 Z302 15)⟩,⟨Z1171,(R Z5051 u76 76),Z1171,Z1171⟩,⟨Z2148,(R Z6302 u92 92),Z2148,Z2148⟩,⟨Z2965,Z7177,Z2965,Z2965⟩⟩,⟨⟨Z512,Z4138,Z512,Z512⟩,⟨(R Z1389 u92 92),(R (R Z5323 u22 22) u86 86),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2361,Z6530,Z2361,Z2361⟩,⟨Z3196,(R Z7408 u88 88),Z3196,Z3196⟩⟩,⟨⟨Z719,Z4502,Z719,Z719⟩,⟨(R (R Z1654 u88 88) u92 92),Z5683,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2545 49),Z6682,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3324,(R Z7558 u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z88,Z3652,Z7738,Z88⟩,⟨Z972,(R Z4888 u106 106),Z972,Z972⟩,⟨Z2003,Z6139,Z2003,Z2003⟩,⟨(R u63 Z2826 63),(R Z7110 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u4 Z354 4),Z3832,(R u4 Z354 4),(R u4 Z354 4)⟩,⟨(R Z1203 u22 22),(R (R Z5087 u22 22) u86 86),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2217,(R (R Z6354 u88 88) u92 92),Z2217,Z2217⟩,⟨(R u63 Z3030 63),(R Z7235 u92 92),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u4 Z580 4),Z4194,(R u4 Z580 4),(R u4 Z580 4)⟩,⟨Z1468,(R (R Z5360 u22 22) u86 86),Z1468,Z1468⟩,⟨Z2401,Z6566,Z2401,Z2401⟩,⟨Z3223,(R Z7499 u88 88),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z747 79),(R Z4652 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u36 Z1770 36),(R Z5820 u106 106),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2577 113),Z6891,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3420,(R Z7613 u104 104),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u36 (R u4 Z161 4) 36),Z3701,Z7761,(R u36 (R u4 Z161 4) 36)⟩,⟨(R u4 Z989 4),(R (R Z4930 u76 76) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u36 Z2047 36),Z6182,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2875,Z7128,Z2875,Z2875⟩⟩,⟨⟨Z406,Z3882,Z406,Z406⟩,⟨Z1280,Z5183,Z1280,Z1280⟩,⟨Z2249,(R Z6398 u88 88),Z2249,Z2249⟩,⟨(R u124 Z3108 124),(R Z7273 u104 104),(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4272 u22 22) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1497,(R (R (R Z5400 u22 22) u86 86) u106 106),Z1497,Z1497⟩,⟨Z2493,Z6610,Z2493,Z2493⟩,⟨(R u127 Z3250 127),(R Z7520 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4720,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u36 Z1824 36),Z5854,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2647,Z6970,Z2647,Z2647⟩,⟨Z3489,(R Z7648 u92 92),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3553,(R Z7680 u92 92),(R u65 Z22 65)⟩,⟨(R Z887 u22 22),(R (R Z4786 u22 22) u86 86),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1897,Z6062,Z1897,Z1897⟩,⟨(R u113 Z2739 113),Z7033,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3745,(R Z7824 u104 104),(R (R Z270 u22 22) u38 38)⟩,⟨Z1075,(R Z5009 u76 76),Z1075,Z1075⟩,⟨Z2135,Z6242,Z2135,Z2135⟩,⟨(R u49 Z2927 49),(R Z7157 u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z470,(R (R (R Z4057 u22 22) u76 76) u86 86),Z470,Z470⟩,⟨Z1344,Z5267,Z1344,Z1344⟩,⟨Z2343,(R Z6479 u92 92),Z2343,Z2343⟩,⟨(R u127 Z3162 127),(R (R Z7336 u92 92) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z706,Z4356,Z706,Z706⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5587,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2531 113),Z6655,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3293 127),(R Z7543 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3615,(R Z7714 u104 104),(R u1 Z40 1)⟩,⟨Z949,(R Z4852 u106 106),Z949,Z949⟩,⟨(R u102 Z1969 102),Z6103,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u102 Z2787 102),(R Z7085 u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u15 Z318 15),Z3794,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1180 u88 88),Z5069,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2152,Z6318,Z2152,Z2152⟩,⟨(R (R Z2988 u26 26) u60 60),(R (R Z7203 u88 88) u92 92),(R (R Z2988 u26 26) u60 60),(R (R Z2988 u26 26) u60 60)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4162 u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1399,(R (R Z5341 u22 22) u86 86),Z1399,Z1399⟩,⟨(R Z2370 u38 38),(R Z6541 u104 104),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3208,(R (R Z7427 u92 92) u104 104),Z3208,Z3208⟩⟩,⟨⟨Z723,Z4542,Z723,Z723⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5726,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2549 49),Z6690,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3352,(R Z7562 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3666,(R Z7748 u104 104),(R u1 Z102 1)⟩,⟨(R u4 Z976 4),Z4897,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2022,Z6147,Z2022,Z2022⟩,⟨(R u127 Z2841 127),(R Z7115 u92 92),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u4 Z365 4),Z3848,(R u4 Z365 4),(R u4 Z365 4)⟩,⟨(R Z1256 u26 26),Z5124,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2224,(R Z6362 u88 88),Z2224,Z2224⟩,⟨(R u127 (R u124 Z3045 124) 127),Z7243,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨Z588,Z4224,Z588,Z588⟩,⟨Z1473,(R (R Z5367 u22 22) u86 86),Z1473,Z1473⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6575 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3227,(R (R Z7503 u88 88) u92 92),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z752 79),(R Z4672 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1809,Z5827,Z1809,Z1809⟩,⟨(R u49 Z2607 49),Z6900,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3451,Z7631,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3708,Z7767,(R u1 Z200 1)⟩,⟨(R (R Z1018 u88 88) u92 92),(R (R (R Z4940 u22 22) u76 76) u86 86),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨(R Z2054 u38 38),Z6195,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2882,Z7133,Z2882,Z2882⟩⟩,⟨⟨(R u1 Z415 1),Z3958,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1321 90),(R (R Z5195 u22 22) u86 86),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u36 Z2257 36),(R Z6423 u104 104),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R u124 Z3118 124),Z7282,(R u124 Z3118 124),(R u124 Z3118 124)⟩⟩,⟨⟨Z669,(R (R (R Z4288 u22 22) u86 86) u106 106),Z669,Z669⟩,⟨Z1504,(R (R Z5405 u22 22) u86 86),Z1504,Z1504⟩,⟨(R Z2504 u104 104),Z6619,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3254 127),(R (R Z7524 u88 88) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4740 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u36 Z1829 36),Z5865,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2680,(R Z6985 u104 104),Z2680,Z2680⟩,⟨Z3496,(R (R Z7653 u92 92) u104 104),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3560,(R Z7684 u92 92),(R u65 Z26 65)⟩,⟨(R u90 Z905 90),(R (R (R Z4792 u22 22) u86 86) u106 106),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u102 Z1905 102),(R Z6074 u104 104),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2750,(R Z7046 u104 104),Z2750,Z2750⟩⟩,⟨⟨(R u102 Z277 102),Z3756,(R Z7829 u104 104),(R u102 Z277 102)⟩,⟨Z1141,(R Z5033 u76 76),Z1141,Z1141⟩,⟨Z2140,Z6255,Z2140,Z2140⟩,⟨(R u113 Z2946 113),Z7163,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4080 u76 76),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1356,Z5307,Z1356,Z1356⟩,⟨Z2348,Z6494,Z2348,Z2348⟩,⟨(R u127 Z3166 127),Z7357,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z711,Z4426,Z711,Z711⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5626,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2535 113),Z6663,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R (R Z7549 u88 88) u104 104),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3619,Z7721,(R u1 Z44 1)⟩,⟨Z960,Z4877,Z960,Z960⟩,⟨(R (R u102 Z1973 102) u104 104),Z6118,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u102 Z2796 102),(R Z7090 u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u79 Z334 79),Z3816,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1189,(R (R Z5076 u22 22) u86 86),Z1189,Z1189⟩,⟨Z2156,Z6330,Z2156,Z2156⟩,⟨(R u124 Z2992 124),(R Z7210 u88 88),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u79 Z555 79),Z4176,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1416 u26 26) u60 60),(R (R Z5347 u22 22) u86 86),(R (R Z1416 u26 26) u60 60),(R (R Z1416 u26 26) u60 60)⟩,⟨(R u102 Z2382 102),Z6547,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3214,(R Z7454 u104 104),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z732 15),Z4626,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5732 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2569 113),Z6699,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3375,(R Z7566 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3683,(R Z7752 u104 104),(R u65 Z128 65)⟩,⟨(R u4 Z980 4),(R (R (R Z4905 u22 22) u76 76) u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z2028 u104 104),Z6155,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2850 127),Z7119,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u4 Z372 4),Z3866,(R u4 Z372 4),(R u4 Z372 4)⟩,⟨(R u90 Z1262 90),Z5144,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2238,(R (R Z6373 u88 88) u104 104),Z2238,Z2238⟩,⟨(R u127 Z3056 127),(R Z7250 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4256 u22 22) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1481,(R (R Z5372 u22 22) u86 86),Z1481,Z1481⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6584,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3234 63),(R (R Z7509 u88 88) u92 92),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z759 15),Z4692,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1814 u100 100),Z5834,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2622 113),(R (R Z6947 u88 88) u92 92),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3458,(R Z7638 u92 92),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3719,(R Z7778 u104 104),(R u65 Z221 65)⟩,⟨(R (R (R Z1022 u68 68) u88 88) u92 92),(R (R (R Z4946 u22 22) u76 76) u86 86),(R (R (R Z1022 u68 68) u88 88) u92 92),(R (R (R Z1022 u68 68) u88 88) u92 92)⟩,⟨Z2105,(R Z6207 u104 104),Z2105,Z2105⟩,⟨Z2886,(R Z7138 u104 104),Z2886,Z2886⟩⟩,⟨⟨(R u65 Z437 65),Z3984,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1331 90),(R (R (R Z5201 u22 22) u86 86) u106 106),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),Z6434,(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,⟨(R u124 (R Z3122 u92 92) 124),Z7289,(R u124 (R Z3122 u92 92) 124),(R u124 (R Z3122 u92 92) 124)⟩⟩,⟨⟨Z689,(R (R Z4296 u22 22) u86 86),Z689,Z689⟩,⟨(R u90 Z1532 90),(R (R Z5412 u22 22) u86 86),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2511 49),(R Z6634 u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3259 127),(R Z7528 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4752 u22 22) u86 86),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u36 (R u4 Z1833 4) 36),Z5935,(R u36 (R u4 Z1833 4) 36),(R u36 (R u4 Z1833 4) 36)⟩,⟨(R u124 Z2691 124),Z7000,(R u124 Z2691 124),(R u124 Z2691 124)⟩,⟨Z3519,(R Z7659 u92 92),Z3519,Z3519⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30963 ok30963)
