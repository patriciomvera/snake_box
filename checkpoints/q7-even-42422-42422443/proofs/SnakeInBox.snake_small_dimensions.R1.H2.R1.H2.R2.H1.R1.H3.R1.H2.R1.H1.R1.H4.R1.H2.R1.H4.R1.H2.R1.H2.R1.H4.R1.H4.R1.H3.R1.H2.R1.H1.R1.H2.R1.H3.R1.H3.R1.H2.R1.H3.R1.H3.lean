import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s11166 : Store4 := (node (node (node (node (node (lf 155653) (lf 35737953443865) (lf 3178821) (lf 105013292908564)) (node (lf 13892706443) (lf 663621) (lf 92364077334552) (lf 936853738470637628)) (node (lf 88521223348365) (lf 122060489244826) (lf 7084369471799921393704) (lf 8560181037701221892104)) (node (lf 31339370061833) (lf 2105577) (lf 105560633147456) (lf 1044943972181000240))) (node (node (lf 9463472261) (lf 35738222026781) (lf 3285391) (lf 12818350116)) (node (lf 936836693155217544) (lf 42336231399437) (lf 102262098051096) (lf 108864469549126)) (node (lf 4362346525) (lf 68725718556749) (lf 92367298854952) (lf 1044916484390338580)) (node (lf 1548429) (lf 8658067553) (lf 123152819290188) (lf 1044949469739221060))) (node (node (lf 2751602697) (lf 1564847) (lf 864770297587499024) (lf 91265841004582)) (node (lf 10182981046450943836164) (lf 62128917192783) (lf 8322416664) (lf 990906280049344592)) (node (lf 1315106069458231330) (lf 1827035) (lf 864786793483468846) (lf 127550328700964)) (node (lf 62125695688721) (lf 3293461) (lf 105012487651336) (lf 62125695688721))) (node (node (lf 1155085) (lf 97926681115943859833552900) (lf 864770300809052176) (lf 122610311200816)) (node (lf 3959660571) (lf 5704933445) (lf 981870486714155036) (lf 8560036922513145774088)) (node (lf 26940786663461) (lf 7584161833) (lf 100063880544310) (lf 108856349327402)) (node (lf 1548473) (lf 3359023) (lf 860278797688422412) (lf 1548473)))) (node (node (node (lf 1204357) (lf 12953526455) (lf 3293515) (lf 860290892853379092)) (node (lf 82209907429036952849072136) (lf 565257) (lf 92366493253656) (lf 12818399300)) (node (lf 6936696433977169445004) (lf 68725987057755) (lf 819747498674798632) (lf 8560036924712169029644)) (node (lf 101716168335497) (lf 1711438235534573660) (lf 113255335444556) (lf 1044949469739221040))) (node (node (lf 2617434119) (lf 1548475) (lf 3506545) (lf 6375948324)) (node (lf 5570453523) (lf 51132458639373) (lf 1008911876090232856) (lf 1004423676470984774)) (node (lf 4362346513) (lf 105180088500219139439820828) (lf 92367298920488) (lf 91264028819492)) (node (lf 26941189349391) (lf 8657838145) (lf 1008919573745631310) (lf 26941189349391))) (node (node (lf 756683911430455428) (lf 96718788228421268288241696) (lf 7084306408210998558736) (lf 990896932522786854)) (node (lf 85771907383428) (lf 62128917192781) (lf 756690504405811228) (lf 630578719186059272)) (node (lf 30239724216359) (lf 106390194929471084095471648) (lf 927837188266770478) (lf 1044949469739221028)) (node (lf 62126769446929) (lf 3522847) (lf 860290892048072712) (lf 62126769446929))) (node (node (lf 9731940491) (lf 13826056326) (lf 8265123208911926280208) (lf 891810589130145842)) (node (lf 14698111123) (lf 5704818709) (lf 1008892084881096732) (lf 1044909887320309768)) (node (lf 31339370061863) (lf 7449731119) (lf 102262098198586) (lf 127550328750122)) (node (lf 1499191) (lf 3326259) (lf 860290892316508172) (lf 1499191)))) (node (node (node (lf 80273610948740) (lf 12953526441) (lf 3293529) (lf 936830092729516052)) (node (lf 88520417976457) (lf 860169) (lf 1008901980485435416) (lf 122609505796164)) (node (lf 1319055) (lf 51133398229021) (lf 8264979106917989695528) (lf 990868890009862156)) (node (lf 127555698237606) (lf 974943) (lf 123151745450060) (lf 7674737348549831868472))) (node (node (lf 13355786375) (lf 1564735) (lf 3187075) (lf 122610311200804)) (node (lf 12013723795) (lf 122059751022734) (lf 5637767192) (lf 114362027737162)) (node (lf 12953329809) (lf 123160135155868) (lf 7084369475098456277038) (lf 127550328487972)) (node (lf 104465350049934) (lf 3293443) (lf 105012756471820) (lf 104465350049934))) (node (node (lf 92368641532038) (lf 1153027620231151800) (lf 7084333429808762830864) (lf 108858027065386)) (node (lf 14429642899) (lf 123709085573265) (lf 819740899725983772) (lf 74771354386440)) (node (lf 100617059377319) (lf 843877) (lf 864791189650931766) (lf 8560118003799113007142)) (node (lf 11289668611578869858322) (lf 3260709) (lf 891817738707189768) (lf 11289668611578869858322))) (node (node (lf 10537279629) (lf 581701) (lf 864776894657298456) (lf 105015709040696)) (node (lf 15944730714125) (lf 1108007568553853078) (lf 1008892086760243228) (lf 1044909887320358920)) (node (lf 57728185999399) (lf 13577380161132323012656) (lf 927847081589702720) (lf 1044936275599491120)) (node (lf 7010591510958326464662) (lf 3359035) (lf 945860934504169484) (lf 7010591510958326464662)))) (node (node (node (lf 4630618117) (lf 94905178124558541550600218) (lf 3408225) (lf 12818137124)) (node (lf 720655664502898824) (lf 44535388921925) (lf 1008906378532012056) (lf 122610311200836)) (node (lf 1237135) (lf 53332555767837) (lf 8265006128515753967656) (lf 8560226075896518934540)) (node (lf 32438747488267) (lf 2105535) (lf 117655261069388) (lf 936852081955340348))) (node (node (lf 13355901063) (lf 516143) (lf 3416479) (lf 860285396503117862)) (node (lf 14161436819) (lf 53331750412365) (lf 8322121752) (lf 120952655151178)) (node (lf 319523) (lf 778331) (lf 837765193840148526) (lf 936849882931986468)) (node (lf 26941189333009) (lf 3293453) (lf 860268901815189512) (lf 26941189333009))) (node (node (lf 5033517067) (lf 565315) (lf 7084369458605781860368) (lf 6375899184)) (node (lf 31337759285257) (lf 15034097808) (lf 864776895462899740) (lf 747672308155727880)) (node (lf 95668787273862) (lf 7047258181) (lf 8265069186607118663734) (lf 8560181054193896308774)) (node (lf 102266796662930) (lf 3211559) (lf 1044909887320743944) (lf 102266796662930))) (node (node (lf 9731956875) (lf 7047094343) (lf 85770228695064) (lf 936853738202202168)) (node (lf 85837127663781805736280084) (lf 696345) (lf 7600842277067709333544) (lf 891787497708224520)) (node (lf 57727649128485) (lf 2023639) (lf 105560633081920) (lf 114354578554928)) (node (lf 1515577) (lf 3473729) (lf 1044912086343999500) (lf 1515577))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1405158271937331240) (lf 3293509) (lf 105013292957716)) (node (lf 13892706439) (lf 7047094341) (lf 927833887449874456) (lf 1044940129527726140)) (node (lf 121506840682645) (lf 1810525) (lf 7600878305864728363048) (lf 8560226073697495678984)) (node (lf 57728186064937) (lf 1908921) (lf 105561438453824) (lf 120952453677104))) (node (node (lf 10000343173) (lf 68723839311931) (lf 3408241) (lf 6375899172)) (node (lf 1204243) (lf 51132458688525) (lf 102262903357464) (lf 108858027098182)) (node (lf 6509830173) (lf 51132995575837) (lf 927833889731887144) (lf 8117504222524730900500)) (node (lf 1540236) (lf 8658067521) (lf 123153624596556) (lf 8560226107782356140102))) (node (node (lf 2751668233) (lf 1581121) (lf 79169937670160) (lf 891803992060379174)) (node (lf 10182981046451145187332) (lf 6510223437) (lf 6715371533333206204444) (lf 1004423677142073424)) (node (lf 10773348921001831055364) (lf 1827031) (lf 95663149383726) (lf 1044943972181000228)) (node (lf 35737416572945) (lf 3375389) (lf 74773166424072) (lf 35737416572945))) (node (node (lf 9887580933094851559428) (lf 1630279) (lf 79170474967056) (lf 127556167467056)) (node (lf 6107144219) (lf 5704933397) (lf 1008892084881031196) (lf 74771354435592)) (node (lf 31338833174565) (lf 1908904) (lf 864793388137316410) (lf 4966613034)) (node (lf 1515669) (lf 3244337) (lf 105012756037644) (lf 1515669)))) (node (node (node (lf 1138823) (lf 12953526441) (lf 3490127) (lf 105013293121556)) (node (lf 79724190736521) (lf 7046995977) (lf 837765192095219736) (lf 6375948356)) (node (lf 86441664369572614215221262) (lf 53332555816989) (lf 819747499480105000) (lf 76970377740300)) (node (lf 128104447402121) (lf 14020102025499227422780) (lf 1008919572671742028) (lf 891813885987291192))) (node (node (lf 9597689991) (lf 12685107357) (lf 3539313) (lf 114362027737124)) (node (lf 10134659219) (lf 100949364644900102929465414) (lf 105560632983576) (lf 1044943978019749958)) (node (lf 6510092321) (lf 123709890977949) (lf 1008898683024703528) (lf 91264431472676)) (node (lf 61026184060967) (lf 2105569) (lf 1008923970718318676) (lf 61026184060967))) (node (node (lf 79174032212100) (lf 96718788228421268288176160) (lf 756683907336044560) (lf 12818350122)) (node (lf 1237015) (lf 7584096337) (lf 756690504942682140) (lf 747672307484622856)) (node (lf 56628540203047) (lf 1153045214564941984) (lf 95665028497454) (lf 828753594659766310)) (node (lf 11215908654132681310224) (lf 3178789) (lf 846751503112175624) (lf 11215908654132681310224))) (node (node (lf 10537246859) (lf 14362927238) (lf 1008885488885170192) (lf 105015306436658)) (node (lf 14698111115) (lf 135804116164807) (lf 85770229153820) (lf 828737101985349640)) (node (lf 26940786663433) (lf 62129856913457) (lf 102262903504954) (lf 936846584397054000)) (node (lf 31339772796967) (lf 3424567) (lf 105012756250636) (lf 31339772796967)))) (node (node (node (lf 1089541) (lf 33539064487979) (lf 3178845) (lf 990873288258060308)) (node (lf 114908697043081) (lf 99739700883462732043010058) (lf 95665028186136) (lf 115461539381316)) (node (lf 1564833) (lf 68725718605853) (lf 837761897989619752) (lf 76970780557324)) (node (lf 127554691580040) (lf 909407) (lf 7516880972) (lf 8560181064089500958776))) (node (node (lf 11208351879) (lf 532543) (lf 3219847) (lf 127556167467044)) (node (lf 14161207443) (lf 122059683840142) (lf 119852807847960) (lf 114355585286218)) (node (lf 15100813457) (lf 15034196124) (lf 819750795330633774) (lf 101158828245028)) (node (lf 12752117926) (lf 3318163) (lf 105014501302310) (lf 12752117926))) (node (node (lf 92368641532036) (lf 9445602264933595545760) (lf 783705505100316688) (lf 105015306240048)) (node (lf 12282159239) (lf 15034097870) (lf 837755297698627612) (lf 891787497707962376)) (node (lf 100616656707719) (lf 942181) (lf 8265006136212335362102) (lf 891803990382641190)) (node (lf 11289920813158002606098) (lf 3309861) (lf 891787499385962504) (lf 11289920813158002606098))) (node (node (lf 702640716170477700) (lf 7047012421) (lf 85767007469592) (lf 101161445654584)) (node (lf 18143888187405) (lf 712729) (lf 6862972514117985091624) (lf 7674674271766769500168)) (node (lf 57727112241161) (lf 111225898279995991730552880) (lf 105558754033728) (lf 936852081955274800)) (node (lf 9076653869361651925158) (lf 3350935) (lf 990896930777956364) (lf 9076653869361651925158)))) (node (node (node (lf 2483200005) (lf 855787295844221082) (lf 3490145) (lf 12818186276)) (node (lf 936828446616682632) (lf 51132727140427) (lf 100063074762776) (lf 127556167467076)) (node (lf 1564815) (lf 68725987057741) (lf 864783494948585512) (lf 936830091722620948)) (node (lf 1342104577880973346) (lf 2023615) (lf 1008926169741606988) (lf 936857579513495620))) (node (node (lf 13356032135) (lf 1581247) (lf 3359103) (lf 860288695038050342)) (node (lf 46731190542357) (lf 62127843434573) (lf 1008919572671741976) (lf 122610311200842)) (node (lf 352291) (lf 778327) (lf 864786791067549742) (lf 1044936275599491108)) (node (lf 62125695688745) (lf 3490065) (lf 666607518017028104) (lf 62125695688745))) (node (node (lf 9597722763) (lf 614467) (lf 819734304535265296) (lf 108858027065392)) (node (lf 3825410069) (lf 102158438020456222074355730) (lf 864776895999770652) (lf 747672309497905160)) (node (lf 100066833784966) (lf 7047258149) (lf 927841586313281590) (lf 1044926379994988582)) (node (lf 1515699) (lf 3162411) (lf 1044957718224109576) (lf 1515699))) (node (node (lf 9731956871) (lf 860231) (lf 783718697226534936) (lf 1044940129259290680)) (node (lf 85837127663781805736280076) (lf 794649) (lf 783718699776720936) (lf 936823494653018120)) (node (lf 31338833158153) (lf 2023607) (lf 105561438388288) (lf 120952453627952)) (node (lf 35737953558569) (lf 3506497) (lf 105013292859412) (lf 35737953558569))))) (node (node (node (node (lf 1106053) (lf 1405158271937216536) (lf 3342661) (lf 81370236190740)) (node (lf 13892968591) (lf 5436383241) (lf 92364614205464) (lf 108864469516356)) (node (lf 103914386137229) (lf 53332555817045) (lf 819747496795750440) (lf 747674506507878412)) (node (lf 57727649128457) (lf 140753999036600) (lf 1008911877164236864) (lf 945870276460675120))) (node (node (lf 10000375941) (lf 68723570860061) (lf 3457393) (lf 108864469516324)) (node (lf 3422724115) (lf 51132727140421) (lf 105558217064472) (lf 936857580520210502)) (node (lf 4362346521) (lf 68725718556701) (lf 1008898681950863400) (lf 91262686642212)) (node (lf 1433647) (lf 8657969249) (lf 8322416716) (lf 1044949469739221066))) (node (node (lf 92918464454791) (lf 35738222010417) (lf 79172353589264) (lf 105014501130278)) (node (lf 10537312403) (lf 7583965261) (lf 6862945485923151052828) (lf 1044949469739343952)) (node (lf 1315106069256880132) (lf 1827023) (lf 1008901980485681198) (lf 127550328750116)) (node (lf 62126769446953) (lf 3359007) (lf 860288693024784392) (lf 62126769446953))) (node (node (lf 9887797105876965343236) (lf 14362984647) (lf 1008885487811264528) (lf 105015306387506)) (node (lf 12550643867) (lf 46734814781461) (lf 85769423781916) (lf 891787497708011528)) (node (lf 22542605918217) (lf 7584211023) (lf 864793388674187322) (lf 127550328700970)) (node (lf 1548437) (lf 3162419) (lf 860285394758287372) (lf 1548437)))) (node (node (node (lf 1204359) (lf 1581241) (lf 3539279) (lf 81370236354580)) (node (lf 114908697059469) (lf 860241) (lf 864786790262095896) (lf 14965882948)) (node (lf 1319067) (lf 51133398294605) (lf 7084387486198430908456) (lf 76970780393484)) (node (lf 128105521160329) (lf 14020102025499227422780) (lf 113257214492748) (lf 936849882932084792))) (node (node (lf 10134560903) (lf 1581245) (lf 3252619) (lf 115461539381284)) (node (lf 10403094675) (lf 100949364644900102929432590) (lf 105561438289944) (lf 1044943972181205062)) (node (lf 10805813393) (lf 15034196186) (lf 1008898683830009896) (lf 936839987327189028)) (node (lf 25841409253391) (lf 2105537) (lf 123153624596564) (lf 25841409253391))) (node (node (lf 756683911430455428) (lf 96718788228421268019740704) (lf 756683909751963664) (lf 6375899178)) (node (lf 3691192343) (lf 6510223377) (lf 756690507627036700) (lf 74770012209160)) (node (lf 88859811120685952419553314) (lf 9445746397716005126304) (lf 1008901981559586862) (lf 936839987327270950)) (node (lf 1466419) (lf 3195173) (lf 105012487815176) (lf 1466419))) (node (node (lf 86321394720901) (lf 117661570228358) (lf 783712100156669976) (lf 1044940128856637490)) (node (lf 14698373275) (lf 118211661586583) (lf 8265123215508996046876) (lf 74771354484744)) (node (lf 57727649128487) (lf 13577380161132323209296) (lf 102262903570490) (lf 101159633616944)) (node (lf 31339772796951) (lf 3211577) (lf 76972189843468) (lf 31339772796951)))) (node (node (node (lf 2483101701) (lf 32439015923739) (lf 3318163) (lf 1044940126843371540)) (node (lf 114909770817677) (lf 12175202411205714526218) (lf 95665833492504) (lf 115455096930372)) (node (lf 1269911) (lf 53332555767885) (lf 864783492532666408) (lf 1044912086343778316)) (node (lf 1044936279962468488) (lf 115457138689183988937637950) (lf 8322187340) (lf 1044936275599638584))) (node (node (lf 13355835527) (lf 516155) (lf 3375485) (lf 105014500868134)) (node (lf 12013756563) (lf 1712209) (lf 123151745384472) (lf 122609505796170)) (node (lf 15101075617) (lf 1826911) (lf 8264961095818015064110) (lf 114354578391076)) (node (lf 12752117902) (lf 3178765) (lf 127556167467103) (lf 12752117902))) (node (node (lf 2885787659) (lf 1153027620231151776) (lf 8264925050528321617936) (lf 105015708942384)) (node (lf 14429642887) (lf 123159329751184) (lf 837755298235498524) (lf 936823494652755976)) (node (lf 819750800968704134) (lf 942183) (lf 864791191529979958) (lf 91264431718438)) (node (lf 12550856883) (lf 3326245) (lf 936823495659749384) (lf 12550856883))) (node (node (lf 3154255887) (lf 4765294601) (lf 1008892084880637976) (lf 891813887665029176)) (node (lf 33537050976269) (lf 794709) (lf 7084333443002902364200) (lf 8560117987306438590472)) (node (lf 31339370061861) (lf 7986896947) (lf 963875879145537600) (lf 108856349327408)) (node (lf 9076653869361651925142) (lf 3375425) (lf 1004423672578670604) (lf 9076653869361651925142)))) (node (node (node (lf 4630683653) (lf 104466222637210) (lf 3514795) (lf 105015708942372)) (node (lf 936836693155233932) (lf 44535388921869) (lf 864793387331960856) (lf 127550328922180)) (node (lf 8191210140627507527822) (lf 53332555702301) (lf 864783495753891880) (lf 936830091722784788)) (node (lf 1342097980609806346) (lf 140753998954686) (lf 119854284357708) (lf 1044943972181000260))) (node (node (lf 1122313) (lf 1564859) (lf 3383707) (lf 860290894061338662)) (node (lf 10182981046451145187346) (lf 6510223439) (lf 113257214492696) (lf 127550328750143)) (node (lf 417827) (lf 778319) (lf 864786791604420654) (lf 108856349327396)) (node (lf 35737416622097) (lf 3522833) (lf 105012487553032) (lf 35737416622097))) (node (node (lf 10403029131) (lf 680003) (lf 864770298393133072) (lf 12818399280)) (node (lf 3825410057) (lf 14631485651) (lf 8265006121918684200988) (lf 7305658325498614562824)) (node (lf 100067236438150) (lf 6778560549) (lf 100063880314934) (lf 8560226090190170095654)) (node (lf 1548467) (lf 3195179) (lf 860268902083624972) (lf 1548467))) (node (node (lf 11745239183) (lf 581641) (lf 819747494782369816) (lf 105015977476156)) (node (lf 86322065875085) (lf 1549291054145634328) (lf 8264925063722461151272) (lf 1044909887320522760)) (node (lf 57728185999397) (lf 16577650871) (lf 8265069192104676802624) (lf 127550328700976)) (node (lf 35737953558553) (lf 3522881) (lf 81370236092436) (lf 35737953558553))))) (node (node (node (node (lf 1138821) (lf 12416639145) (lf 3162443) (lf 860288693830090772)) (node (lf 1187857) (lf 860229) (lf 1008898681950502936) (lf 108858027065412)) (node (lf 121506572181645) (lf 53332555817037) (lf 8264961092519480180776) (lf 1044912086343516172)) (node (lf 57728185999369) (lf 8389615675) (lf 1008911877969543232) (lf 990906273405468720))) (node (node (lf 2617368583) (lf 68723839311901) (lf 3482023) (lf 108858027065380)) (node (lf 5570207763) (lf 44535388872717) (lf 105558753935384) (lf 990900776048754758)) (node (lf 6509830169) (lf 68725718491165) (lf 92366493614120) (lf 828753594659684388)) (node (lf 26941189349415) (lf 8657969217) (lf 1008919572671791182) (lf 26941189349415))) (node (node (lf 92918464454789) (lf 70922862534705) (lf 6420223621556246741008) (lf 945860936248999974)) (node (lf 10537312389) (lf 5436448785) (lf 7084306414808068325404) (lf 1004423677276291154)) (node (lf 1368103) (lf 1843297) (lf 95665028431918) (lf 990906273405468708)) (node (lf 62125695639569) (lf 3490079) (lf 828737104602660872) (lf 62125695639569))) (node (node (lf 86321394720907) (lf 117661570228358) (lf 79172354015248) (lf 97862910771250)) (node (lf 14698127515) (lf 6241820741) (lf 85770229088284) (lf 936823494652805128)) (node (lf 57727112241189) (lf 7584210991) (lf 8265006138411358617658) (lf 1044943972181000234)) (node (lf 103366442500244) (lf 3195187) (lf 860288693293219852) (lf 103366442500244)))) (node (node (node (lf 1204363) (lf 1515689) (lf 3342675) (lf 891794096455729172)) (node (lf 114908697059465) (lf 663561) (lf 95662612267032) (lf 114355585286212)) (node (lf 1319063) (lf 68725718605909) (lf 837761895305265192) (lf 936825693676109836)) (node (lf 101166412513416) (lf 1007711) (lf 119852807913548) (lf 1044936275599589432))) (node (node (lf 11208302727) (lf 1548445) (lf 3449251) (lf 120952655151140)) (node (lf 14161191059) (lf 122059751022790) (lf 113254932774936) (lf 1044957722384859206)) (node (lf 15100813469) (lf 123160135155868) (lf 6863008546213539004462) (lf 1044926379994693668)) (node (lf 91277957943850287122137102) (lf 17248821441) (lf 1008926171620704346) (lf 91277957943850287122137102))) (node (node (lf 92368171745412) (lf 869299194305118368) (lf 6715398548333900709904) (lf 108864469516330)) (node (lf 12282159251) (lf 7583965201) (lf 7600842270470639566876) (lf 828737101985251336)) (node (lf 88859811084653856798556166) (lf 1153045214564843680) (lf 837769591886659638) (lf 1044926379994775590)) (node (lf 63225878470707) (lf 3227941) (lf 74773166587912) (lf 63225878470707))) (node (node (lf 9731940485) (lf 5436399685) (lf 837755296490422296) (lf 846777891391242296)) (node (lf 1286173) (lf 1108007568553951382) (lf 981870488995971100) (lf 936823494652854280)) (node (lf 31338833174537) (lf 13577380161132323209264) (lf 1008908579434659898) (lf 936849882931986480)) (node (lf 93696104730989123407757334) (lf 3277113) (lf 105012756299788) (lf 93696104730989123407757334)))) (node (node (node (lf 2483134469) (lf 94905178124558541550665754) (lf 3375457) (lf 105014500835364)) (node (lf 114909770817673) (lf 12175256455500754599946) (lf 100061195714584) (lf 120952655151172)) (node (lf 1269903) (lf 68725987057749) (lf 864783493069537320) (lf 1044912086343827468)) (node (lf 127555698237576) (lf 2105591) (lf 1008923970718318668) (lf 8560226100085774745656))) (node (node (lf 11208417415) (lf 516151) (lf 3391869) (lf 105014500917286)) (node (lf 14161240211) (lf 5436465229) (lf 7516815384) (lf 120959097602122)) (node (lf 303139) (lf 794719) (lf 819750797209681966) (lf 127550328537124)) (node (lf 35737416622121) (lf 3244301) (lf 860264503768612872) (lf 35737416622121))) (node (node (lf 5033271307) (lf 1153027620231119008) (lf 783705507516235792) (lf 12818350128)) (node (lf 14429905047) (lf 14027440272) (lf 8264979100320919928860) (lf 1044909887320260616)) (node (lf 100067236446375) (lf 13060808270625687224354) (lf 100063074943030) (lf 1044926379994939430)) (node (lf 12282388627) (lf 3162407) (lf 1004423672310235144) (lf 12282388627))) (node (node (lf 5301985295) (lf 663623) (lf 85769423388696) (lf 105015709089848)) (node (lf 51129237020685) (lf 6510256153) (lf 783718699239850024) (lf 7674692286165279014920)) (node (lf 26940786647049) (lf 7718199347) (lf 1008911876090331200) (lf 4966613040)) (node (lf 9076653869361651826838) (lf 3440961) (lf 1044940126306500620) (lf 9076653869361651826838)))) (node (node (node (lf 4630814725) (lf 1548349) (lf 3162467) (lf 105015977410596)) (node (lf 936836693155233928) (lf 51132458688581) (lf 102259682131992) (lf 127558314950724)) (node (lf 2214830105) (lf 68725987057693) (lf 92366493548584) (lf 7674737328758622568468)) (node (lf 1342104577679573002) (lf 8658067569) (lf 119855089664076) (lf 127550328750148))) (node (node (lf 1677860873) (lf 1564855) (lf 783705503086870544) (lf 105014501081126)) (node (lf 10182981044251920580612) (lf 7583965263) (lf 123152819290136) (lf 127550328922186)) (node (lf 1315073083908046852) (lf 1843423) (lf 8265006131814288850990) (lf 114354578554916)) (node (lf 62126769446959) (lf 3277077) (lf 74773166325768) (lf 62126769446959))) (node (node (lf 84671925944459) (lf 5704884293) (lf 8265006115321614434320) (lf 114355585286192)) (node (lf 1269787) (lf 14363025554) (lf 85767544733724) (lf 7674593206973476683784)) (node (lf 1384489) (lf 1908841) (lf 1008906379606097974) (lf 846777889042399274)) (node (lf 1466517) (lf 3309867) (lf 105012755988492) (lf 1466517))) (node (node (lf 13892722831) (lf 7047012361) (lf 864783491727163416) (lf 891816086688284732)) (node (lf 121506572230805) (lf 122060556427418) (lf 783718701655769128) (lf 7674737322161552801800)) (node (lf 57727112224777) (lf 2023657) (lf 927847083871420480) (lf 936857579513495600)) (node (lf 31339772715033) (lf 3547567) (lf 860278798225293332) (lf 31339772715033))))))
set_option maxRecDepth 524288 in
private def p11166 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1241ae869303b6077c338860b02c6006c31d837307a60f0406cc2e30c6901262ff80fb047a08fc0ef8405003e178402485f10bba029c17281db03b2179c004800d02c6050c1e983c1017e036402585b6809301242dc81db040916e6174863b003e08f411f814307a60f0406080ef07c60762005c02100150f8e004800f00e508162e880fa809308f411f82050c0e0764004800d041e012414485b8840b068407d8163003e18240a183d107c608f411f81d9001200343018245040a037402585b88bc310140ef863d0bc203ec0b18087003e07740a18609079e0f2430186370c01178631e840505d218ec07d801f02c617840a1463b814618ea31ec4050c7a076c2f3463d8c7a076c14485c48c7b024c0ed82810cf110160ef860b0c9603ec32b81610036050c1e583d90272101231bc1a7048a072a2e8c16102c619522e6c0fb028e063a202c1a707ca1a220abc1c10392123207dc0fb0c6e174411f824102ae062c202868504fa173231dc23d047e07622e8c23f0482055c0c58405051209c42e8463781f618dc34d840504e21aaa31cc05500c918de202828704f61a1230bc1c9038214ea229c45d08a606fc2334405847e09041eac03b02b9002e025800b00e50ede00f835d04c210141ea814481f703ec1db45b3806209aa07dc5b301f517861e983c10c6903ee30b801b0c7217841e983c1017e030407d823d01b618ec0f0863d0adb0884113856c8bc3185c00d85e1028918d606d80be87cf00c41f340fb8c2e03ec2f0c35d0c7d03ee07d85e10476160a07dc0fb0bc30edc2d9c2e90c7d03ee30b83b7003605141e98403078218e405f80c10c8e03ec2f080f50c7a078406d863a81f70c0c030811f0b6608f4118823f048208ec2b2853d0aa2089407080cd01f60f0c31a863703520ec2323c3b70c2e006c324832704c218fa31cc0a7014a191c31c85ff847a08fc05c81d8876f17fc0f283b703be18e21dbc63d0c2e18d4109863f06ba007c0a283cb07b20eda322c20f031d0ede0cf864487370edc1e7439587320e6c1c24235846a0e1c1ca4373803604da03dc367059e07041b9407980f201ec008438d87560e3237ac0e1070e085a05bc131016d1bae0bd87368d9f083405b44ef89de1b3c39d81770ee11b3e0c2817f0e6513be37586f502f21b3a0ebc0cf0022075c0fa42f181a20bc2105c131041602de116824e816702dc059811c860f0c6c18e830709dd1c2e385831b063e11ca385c4b9063a11e2228c31b063a0c5427543af875e0d2a1d0c02300950a5e1d08296819708d41f683b1042e032c0e681f4832b02140da403d807a051c1af819484330384112821881130d840208088887b1c44385829f0e1910ee018804a887310e415482a30eed10e63bd82a10f0510de11383a3049510ce18f83a1069108661c38218855b01dc15644318342026a217c06f00d20042216c367037e107c1f78370884f00bc0ac4297852e0d22212c0e705fd108607682fe883f048420ec3a70495106603e81b4882b1ec41a4440b87e20dca1f7c3fd08550ef6099834e871b04bc1a542958692106c214408981120a541b94297871a0fbc20c417382e61cda12bc23b04ad0a561de842a8467016414a41af847206ba0e8c1c708a104fe11987b4827b04f40e84137826e04fa126c2330499066e09d819a833b04ec0ce425b84b60a5a1ffc1290f550d2619b834883df08dc0f7414d827205320a7c139029d050609b814085b708cc3d3424984660922130c25904c1097612e82da878b0ffc1e243fd87fe0ff21dec3ff0779042e20e810a87e7107420543bb883a0eea1eac3f307a90fa61f983e8800710540014411882a10421dcc41507710fc6213842487df10e421b4395887a0e521d8c43d07610fb621e83f087c710841f743c9885a0f8a1dbc42d076d0f1e21983ec86af10c41ab439588760e521abc41f06ad042e1e3810a878b0f2408543b1878a042a001c3b10005085e11a8216843308d410c42ab867a0aaa156c33d05590a4e12d829284af04d412b41b3848206ca157c345055d07ce11f81f283ef08fc0fb42f186860bc20f8c23f03e107d611f81f484a308ec128424f8476093a1a5c33f06950c061a0830085ff0d0417f434d867e0d32177c34305dd102611f840887d710bc1f5426d807609b207cc0e101f1086e11e821a85bb0d041a182dc83a704f40e942df815e0b7a0d7c075035d087611e821c8f6f04b4038809c84af0ebc12b429584b60a540cfc13b00b2067a201c41508050f0620a83c084a708ec1d7813504a5108e21b843908451ed61d1824884ab04c412a43e580b20672050c43107c9026e0508111013511460dd81c508a11ece01a808504d90f8621e83e08f630fec20dc41d08351ebe03e87ad826202620a2c137028910261be80d703e9101e005800707cf024c02542ef86fa035c17743bf81820e061e8837f88420efa029c37f07020e72028c053000a01421a7c33f069d0f7e05680ab023906d612081b485670d1415942b1868a0ac21edc431080d0f6621883da87670f6421983e6852b0a541d983de836309040d843b3876610221eec3d908660f721ebc43107ad034606880d50021033e06980cf0021095611d82548f5701d40de808882b700ec0ad424b8466092a3d4c045008e00420a1c1370285162e16282cb057e162a3d3c12b0491) (ReplayFast.packedGroup 6 0xca21d2c29307b6104a09cc35d02710d261d2834885b704ac16d407583860e9c03a424b807609a20e0c7610eca09fc37141bd837a143c29c41bd8dae1b4413986d282fb083c0cb408980fe1eda03ac36700ea02220b8c1c109fe11340de851a8187030c29b817d02e21c920e0c1c1039206fc22341c189ea0704224416782c205d43a841098252092a061c77102ce1cca026c031009902f6088811700e20f9408480c700f10006061800101790ea611184c4873708040fd849886fb131c28e82250a19087610e85b8852b0a541cd41d78752075c3c7826f0f2505fe083817e855b0da415640d786fa035a044c2cf011114de3a781630e6d059e0b3874a89ef07140df84f6885b10b43cd827b0f4110b614382710f4506160c2842c8a5714dc2c5852b057a16322a3c271050e0a043d145378b1614ac2d04531836e151a295c58b05860adc2d444fb836e07142a5442d8e6a1e240b3874c883f06dc2a443718aa607fc2544295883e06dc0e2854c82e70e9414a837082d705ac0b9439b8736146220ec48908fe06fc23d43ef87de093220ac41d07df0fbc235416b82d6105421644d789f6145c0df852682ff00942b8417382e61bc426b86cc82e705fc0b9872482ff05fc0b2874e89e31bc40be86cc89af05fc0b386d8891b123414782810dd9123637782890ef111d60dd848c883f16140dd853e873714ac0df84fc86170d741cd428385061e04138877c850709ec1438774845708ac37882890ef908ae14882870dd9047e115811e840b0e9c102841e84f30c2c2c741d787520a0c13c878a823f075c08f424d874e0932235c3a706e1117e2af81fd097d116e1d3836f07de1072115c1d7024a048423a421d843a088c11384d6843b15bc11084f081cb0394115821c889f01840d1440b81d2102a222c44f08891096195842488ab0084039444f88aa0724227445588aa15521c5c1d50716086a22cc0210095111622c844508b511560e08530889f06f429b4445837e113a220c547037a15e221fc441087e072422f444188aa11aa21fc585037a15320abc44502ae11040df843e88bf070429f4445895611140de849288ab11540df845e821308bc062810884930e9c12445b989ba159c112858689a7088c2694571815e0322119c2130465102e19982fe83af04ac091812708e1034e06981d6825b04b40388098821f043c20544f3897e12a40df8490823f12a408f84dc87bb0f7427982c1059215c2189c3270626166a2dbc07f05a516c602e805b023910d601a8268871704540fa400f801e032204ec10f0139095e1068256813b046404e4235846a0e1c11284350715157601280c88a9f008402745398e8609d43a043af875e0604277453386aa1d5a20ac17902c21b821d4c7970f2209cc3c64185830a1d240b0875c830b05e40b6872c82d706140b581770e5d05460a8819085b70ea420a82da8a1f0a2c13f873c84c3007c13044f3857e15f2268c2710dfd119613e879c81af035c0fb443d803e050a21cc00d009504fe0908227027d0e6e00b86390736050a1a7c2b5069d060e13687b3036105a60c181690e5d10de17d84aa886714ac17d848882b300ec0ac442d8d9605b436b43dd8afe0af42c2414f87ba053a205c11901311016018826887cf01f40d8410d821a045c04c43e5825a0422060c0490181051600b814484d70e9c2164153803209aa069c0d302a5005600f801487af089437a43bf824210da1d9c123086504ee09d83e485b70ea416d43af89de05d40c186d68703016c0da4357806a0472166c357059a0b2c161846686af0d5c23582c508c90d5e16782c70b41054e0a981f6830f06040c386ea86ab0a2c13a8758818303042f54135868a01fc08e40d9826a0eba00dc3810035029e05380d88037006c05f43538276069c1f242e585a61a42170c2d30d690b76017804e85ab0b7417086c684b3096434f42b981260b520e7c343068a073a12cc25904e21aba135c2a104c109661a183450512099c01885da84630ae416084b6842b12bc16484bc840b102c1fc41cf8062099a0d6c0ed0439067e11382250939066e21c843c833300ec135414581ea0efc0a240e7865a039c1994015802e005436440c18182179209cc1610285030606081e50bd1030600f835d028a0f2c1ec85e30426067c2f740038182000c09c414d83320f2c0a1835306a2074c1d9814c83330f5c0508204827306842f5400381820b940d085dd009217942f180a50b620d7400f825905d2000c0f085e6800703ec09c823d046208fc120823b03d6058c2a785330aa2050c10a81a7035a066411783d3000613442ae8029024210dc0a5c3b107e905261ae801f0289030602480c10cfa079c1c182870d0503061728049018219940f3864b0426195c07d823d048205840d3820f09e503060f380c107060a1c33640c1803e0d740a283cb07b2030417486010426066c1aa80fa81830d7400f83e7028a029412c80fb027208fc120823b07960f4c1e080c1029208842a8853d039e052c1ab414981f608f411f82410a9e14e40a4820f0a1d0f9e07d823d04821804109853906ab069c30142e58c42177c140828904e218ac2de862505c700841f34205829a0d540e940498bfe0124310862d03be076c0ee85fb0c3a187c17286190c3603ec120823b034e091429e41d982d218da024c5ff01f6)) (q (ReplayFast.packedGroup 6 0x1db4143877084ef049413b4237863a08da142c39f057109de1b3828482f30d940bc412d825a09dc27442ab8eda0edc39941778de605dc39c40b5816a047214dc2ab090908060fb84b083f708040fd8496822b04543c682710f210a5e14b837d044e08842894297899a0ea4263427786460c9c2d6416583ee1642093c127094904b61a3845102c902f6096822f017905be18d85f282cb1c2c17b825880db0a5c14d406780ce01b400840c5818a031c008416381f605940b781630b79059607d85c502ca187208ac28104ee1e2a067c11500be033a060c0c100050a6614c8716855f121c28c81fd0a0d0aae28b81fd0a09061e0c384ee81e710b42a3827701e50a6e3bf82710ef10a5e14082770ee90a2e0cf847884ff0a343be42758122022c12887a882ab044c08d8098806700cc0aa4273812a023408e41c185d600420a4c1c104e60524372427384e609d4374427983fa158200dc01b06e50976165825c84c306fc22d425d857a156a103c20704e21e4406d871e840f1e3406d871c806f0d741304033806e00cc08e415381fa0472069c20701a500e60a9803884ab054c2d840b382a602ca029c15300a509460a983de8437054c1ce411d82a604720c3c1f9030e0ebc2784217860e086a0a9c21702a60cfc1a0832c849306fc20a4217842e0cfc1a082490b36168c18785908493092418b83050b3d09262ca83090b1d086e10d8237863209e210dc4e1060a137a10bc33f068a085c14d829f05c9085e19f83450d1a0a94170420389d2138c18684ec833f067c237822308e103ae0f080ea83ef0bd417c84b483e308bc157403980720d5a09cc083002104a60c5836282130e8c084401f803e04e203ac12900e9003e007861083db003c32f41d5801e1a3a0e8c00f0ba9073e00786c4838f003c35941c3801e1a920c1c195030506e603f82b0836b0fcc1564185870e04ac11b833701c20ecc18f841705b60fb41d881ed042d05e609582c102e50426111810882e305e40b8828109a105e60b886f904ee1bea0b8c27d051e0a243cd416d837205c2011c1b50386008a0b4c6dd0dc209cc36d41678a660d5413f8752829f0eb4128414b84060f1c1e6414985161d9a091c37b03ed03e611280f881e70a343ce40c386ba10f204bc33b06720972042c3ad04a901f60ea821b03e1019603580c2809f0e1c0134029810a0aca009c01300a201f40d881950495008e0e3851e802701441b181850046004a013c31f02460a5a011c0970d9d004e009806500aa00c40e780f3009e008c1ce813700060a8400b4013802602dc032801300aa107417d829507560e12009c0310026061404980270e2e061404982870e25009e0328029004d03ce1d5841d00c70bec14a405586f216ca014c1850126025c0ac82630d9e07e420e81a3043e018c02a81a70051018e15a84ff09ea0dac092824907f60fcc17d806281e30a1c00b4063855613f416884f880ab0a1c3aa4029850e1d8a013c065010e0564018875b0e8a1af435f81f9009e008c3cf872102720f4c1e783b907921da402a81a7029e018c27f81cb0052009c07980f501e2052c124406582b200c4009806505a901ae035816902cd004e009804e80cb05640c2816d012605e402b8087054201941dc83d3076a0a1c1ec81490e620d4c397417982f205840e841798e1205e4382431b85520a8435b431586360c54294418584de0d8c12d8159052a04dc161818505f610720e3c1b50392112a0e1c1c50386119a0dac45d038e1452071c0e30b39044608881b484270eb410943318882119a0ddc4fb0a7a06ec2c042eb88160cc20b6c2eb0e5205b43a042eb82f205843ab42d585aa05e40b0875a85ab1d140b6872a83a305b438341b983a206e416a41c7838e15e20dcc1b9036e118216ac45703861502164c79705321e520b3c06b0e4e05b439d406b82f2059a003c06b000d09b610684a682b705640ad8195081209b215dc3ab06f20e1215cc38908460dba142c1fd037e0fba0d6c229035908c611b80cd0789085610a84bf096a0aec25d42158462085210dc115043509461168250841b08b41d6820d04a109be09886ce8427082409dc37b0709030606085de826f04dc28a853b037615e209bc4f70a62147a024c2250ac5005e32b826f002e192c07d821f047a08fc12081a300c201240018665042614bc0f581e30ce1005e32b867d04de192c07d81a10bd6188400b81610d1204ec1ec83cb026d09be07d81a70c95096626f8595063e16420a9c6310d32054c14285d682a7054c19f8345057209ba0a9c15304b20b1e0af836282a71a642fa801706ba050c1e9840305aa054c35d428586860d1413a82650d5109be1a286c304de0a1435484050bad096612c81790cc106761648348829f0b1c1a8814f03390b1e0a183cb07b20672157c0bd0f6d03ae0ee840881d303ac074400f801e0b1c20283e4801f0ad400782b100fe0b3208bc131049d003e1d5800e81db03b410d400f801e0ef41f2400f822e104c1578339066e003a157c41302220d3a08bc413056a0cd415782eb022d0cd608d83350739111e22f858488270ad415840e981d200421f2c27705021a1a1dec5b3058f0a3c14085ce822f045c180425b87560ef2007c07f08d20b1c2cd4007800e003a02cc33d0672016412d400d801a0322149c33d0672015c149432981ee) (ReplayFast.packedGroup 6 0x6a40e680cb08120cec2cc4061808606fc2d24043891e0be42a140198006014a00bc01b013500261bd838a800703c40048017089e000a004c0170012068a00bc01903ca028400b82410476000c03080430111005e05081e50032000c0308043002e0a8407d823f048208ec00a80e9088a07ac33b40e98006005c15081dd0cd502860f280e90142000a074c1e50c06005c30d80e9076d028600b82a10cb9010e00d81548033079407d80170cc618cc00f83cb014218540218019045e03ec331863302c216d40a3823f047607740f0866d032219ec05281eb027a05340e984c30a02142c0d5837501ee091c11a40438bee002400140418082010c22140e985d2005a056c3d307820004077800a811f02b404783e281bb002413a40d3820200240a940c980e208bc0d140c186f6034a059c13b02b9027600a809c815702ac3a483590e7d02ae1ad835d0f41022622986170661002600481e3072900261c18089003600240b18071002e079411e823b05120a5c2e44089801208fc0ef80fb048208ec1c1808902c605b432a86530b8207ac06e847c81130154004c1e301f6051c0448107031e009406480ab0011022608d802501121734049804b00620acc16b4089816617340898399069a005c06086c1059a0224055c01b01550306152829f0d6102ce0898399069a07da055c09101160714112809c809306dc02484d309b1012611380488147062402a4089856a14ac04482cc807f00fc225409d83220152047c0ab04e5013e0af8055030d009e0138577024a12d2013c12b024d006e00d80c103ed006e02980c10036005c047809300aa011402381a3045e06ec19980ff02dd006e00d8055031a06e408a401b80aa06340c580c10372006c04e812304160d7c1f38027088e009c051804f0aa614fc254857d034608a40f8836900ee0cf42b38587023e1374070839f046210ac1b6404f804e028c0d1821f009e12440f8826b023e03a2027c1fd024a156429a836504c1009e05180b3009e068c17d821f025608a40f880e904d6009c24a40e982b60984236402784d6009c1c3848a809f0bec0d1821f045207c424e8471009e12b2059c437034608bc11480b304f21302059c0b305f6126a059c1fd0926128425e847700ee043a051c21507ba07f412e821503fa05a422f401b8306024404580550416030400d81e5038a08f400b811105021a0200dc0910116018402a80450006006c059842e80370154045818b0362060c0dc8405041603040228047031a057c0cd80a301d20cbc295811901fe1c8c3a3816b040e006a0cdc055008a10ba0c1c08b0f6d046619980b702321e1a08ac4050229030612d82d100aa1014049815f010e060c0298017018209c4327830b0c49061617985748307096c04982d1080a014c00b80c1054209c43504181880a01b2014c183005105de01883a0813f0a1c14482710e0101fe099807f05a2027a0b5c2f905ea13ca01dc03b0021026604c809a82d30afc2ac40998b6e026205bc0b70ef1033e067815c816f0ba438d406b816e01aa0b3c1fb030205da067c37b019d052625284b70392110a07fc0ff042e080a09ac39b06e102de05b82008223067c0cd82f7043903fe11b80fe821f08840c2410d8222093a067c0cf03e903fe18980fe817302e409c82b08207063402a4009801210e2074c0e90601005600a8085841e0152019c03108b10056145822b0516040c04381670476090c0988085042208240d0810f021a1ebc3d68135006605ac21a81bd029200540de835d06b6119437e41678206083c20c814f829e02d20a1c2590aed005600a8143079e0f240e581a702ce05a2146c1b307a9040e1458103051e0a34115428f832a0b5a146c20f041a05b2145c20f06c503fe2d183110b5d031e06380d101fd09fe0e4857284db066417783d484b315140df85a08367065412581b2844b051c07d410382060894143824d85221bea112c1030f420a2438141b5836a10a209cc0810271088e1b3836509f1040e1478281051a1bf207fc10301fe0472100c79f053a1c520f9c1f3064a0c8c29041f3899a0c84264412d8a5a07cc28c4119825a0962006c0050019033e08c80ce830305d40c086d4833f067c14584ad0442128a06bc24b01ad07fe14886f883f71cd4377817b0edd035e06b8264838b09442ae41c1824a09320dbc56b0af60884273419b83360b042c182250ac9066e2b682c082b70d9c1b284ce816f0a9c14c405580aa0144049825b00a206dc02a854f006200b4049802105ba066c05b812302b604520cdc38300aa066c02841b780aa153c0188051012601b20cdc54f0062024c07940b5883a066c24981b7095502c605880b482770eac09d419b838a11d2035c7a103821e92032c06504fe1de2032c281050e1e2202ac2d500a202dc02a8065084e0d8c035841d029f0be40a740658832014202ac05506c60a0a02ac2d500ca01541b1819b070a068c1d5822f066507061508718837703a417f805f0381056e0dd815a83ef07dc10082fb0b2106ee17a82f9097e121c0e284a8829f06ec26b406585aa053c03282bd00a107ce111851082b70a6c0fd855103fe09b2032c1a306c60a0c16a81dd029e01541b1815b00ca07cc15582b9070a0eac16d42ab85360aaa16dc2f5055d0b560f081a285831354275822309b50af620c81368573))) (q (q (ReplayFast.packedGroup 6 0x98c08b800d024a015415a8159001e0b44111802507dd003e15a800d05f6049427e8367003e004403e812c801b0ad423d80b508fe0d9c235842908360fcc00e82d1001a121c007812b0339004615a846b036a06fc1b382b508d610ac1fe82fb04ee070400882d10a05007e1b38248801f003c00f83030719003e0f984cb064e14a2006c023001a083401384a5096a12dc0048179095e003c0b983670065008e25c800d096a0c5c258400f801a12d416584b6801b095c01a8443006e003c0068023091e129425b8009006203940154023806a002425b8443059e0a3c000400d806a002425b848100460d841b1800c806f00d400484b708860b3c00082d704ae129401b848100ea00ca01bc009097212dc1df8195091e00c61078030806b002401a82d100fe006c032403584ae129425c84b7001212bc1b282bf0192003c1138035040a12041af822b008a09a4141403586c2002415f8205013e003a019c195091d00c616783f907e20fd41f083fb07760e9c1b381af00f600f41ff402d85b20002015c4a50012127c08484b880170154015800b00d20372015c091008a022c050842e8017002c0d081f903cd002e0058093003600ac03280930036002400a82c90f1d00ae02a800b06be024c04281d7032206e4125402583f20b4c04780218576099200ec47b055a120a003c0090003009438d848d00ca000406d8055031a1dba000c7790e6a0d7424680650036009405b871b000206340ed81e10ed61dcc052814500da001c38740018e6a019424680250e361de400e80b70ede00ac1bf80bf014e000405287850ed607743b980f50e1e008405c818080570f4416380c2804b01943bc82710efe0a2402486ee8047010401f8480803f0c5429683210a49004609a82ae801f11cc17c84de801b0154378400780420132001c2310006003401b80068007003400785c30006003c00680110b8e036c00382e906760cdc0ba837307a6104417e40118022003400783830bb100461438006801b007c00380d3001a0b8c008401f801a008400d843b0023000c00382e9005a00340e1800f0ba6024c14386ad0252190c008865b0c4e02b400f4011805a001c14386ad001e174c00180db020619d2007c289000f00b434380070b9e0754171800c800f188c148869d00060e0c339817b06e60f2c1ed80588007003c306800f001a001c011800d004a15c434a81df03c6199c33981d50022003401280a906ee025c20783e903a607ac001803b0c81008e0088023001900460168686801f00b4006802b001e009416f8011006200d4044803305da19fc0828570806b003416f8025006205fc2b8834b00460e5c1784033801a0b7c016833d03be0224176817f0cd21a9c32886a3053e08ca018c12f0ae100460068025002200c40808570802300340578025005a016c09c8011017a00d4173817f0d4d00c600682df00620094019805d01fa01ca019c00d05be0094021800701a100c605780250ae203f4080806700f20354021400f801a003c02b8031005a183c019800c805700b4006802b0c1e017c019802b0061017e015800f001a015e0498031851216ea015c289050e00ac018800d0036024c0e74031801a009401685d903a2174c04a808d00c20d8c1c1818f04da0e0401d402b805600642ec402b805a0e8401881c3001a101c22a802b0741012600d8176806f0a242df402d84e20064065400d801a033402f802d05d20b9c309402d805a017c05d804905260f6c200800d019a00dc02b85fc80bf0c0c00680cd005a01241508009050e017c174860480bf00b406682a100120e4c1c78595050a164a024c04901990036063800d05a6003406c80bb019a039c19980e10102017c05840818106020406240d9801a0cdc0b240bb819a00b415082a90d710036066802d001a0a84024c28700321afa006c0c7067a003416884af05f21622006c0bb019a0a2402481e50656078c0ef825301da0032024c42101b21094006c00d009207941d085ca81770ce405d40e186760cdc2cb825f0b55031e01680cd018e0a840e340d3850e073a02bc62f00ae18a2066c02d019a196434b868b05460022066c1d5002a006434e829104f6173c34385b305760b640648332819709ec34e40bb8b1e0be4259409786ee02a404b402d8bda006405d402b805a00ac06940bd867a0cdc2d3405780ae0cf419c82a3074a02f202cc64d00b21a2a063c00903d902f619c833705460ca205dc2870bf1027e0af80550179023e04f808f04fa09ec37e408f83fe1e7201cc03904cd000e001808e8163000c06340a1800602c201cc00300710226001825480c3000c128404380060472011c00301fa031408080388013010c011820f00c20024116810c80c3052417c806080a7000c029819680c3164c13f84628047008c021c4190011008e1068022801308340018009094a010c10d83790309010e00484a507560bec0a14009808606fc004808901921392004c043037e12dc0218061044e048409b81bf041e02ec09f83f707f60fd41f583ed0012155c06680a10ad208a4337875f047206a40d680e30215028611c80e10432069c0d481ef0722042a004c20f06f6002405085688177010c0df813700c2089c090820f03fa155c1bd859301760c94004856901f202841e14009841e08a400440a187da038410c83d7070e) (ReplayFast.packedGroup 4 0xaec014400f800e0b5a006c019000e012c0178051001702140c84009859a00b2001c00305b10006000800700061232003c01b0022000620c80010346000c000809b002e027401080f28003000400580090006003c162800d00de01a400380c107aa05c2007c15f00aa000400482c3056e0b14137829500fe107c2bf4007803a064a000c00100060a2400940018006004c00080070016006c001828700d5001e00180068003000c36a835d010e005421886f302ce1b9c37b8001048a05041e783c903b2072c36f81a50032065c007401180ca000e00a801f06c6007c02780030022023a00fc0150022014a009c019003e06cc00f8015002606441ea81e901561cfc3c6815f0002008c3cc824502960502011c013003e00540c88021833203ac1ea40138f42007c00080130499007e00c80f2801701c4005401d80361912008c09305aa015400d8045008e024c20c81a303ba033c0c8400f82b203ca006c48905f2149a001c0550006095c08b813103420262001c2b506c606cc131800d0912146c27f8125001e0b4409980d70a46142403b82ad081a000c06f82bb0071003e219800d8366098c006800f00220bec28c400f84c606cc00682b506c6049400e82fb001e087c20a801f04460b4427e401d84c606cc006806300230d8c1688020801f)) (q (ReplayFast.packedGroup 2 0x400c8005057616cc079400380aa001c1b1822a80030064004801500060544109800100160bec0064003800600540c8828d01e500260008007800e08340a74007841a01540d98171000e06540a7400180020022006c00102ad002e000843e800f000416b400580320034002800700a2003c00580a30166) (ReplayFast.packedGroup 0 0x64001817d002a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11166 : (runProg 5 (evenMask 217) (s11166,get4 s11166 0) p11166).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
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
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 51] [30] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  intro h36 h44 h76 h82 h86 h88 h90 h100 h102 h108 h118 h120 h122 h124
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u122 (R u118 (R u113 Z2572 113) 118) 122)
  have u54 := (R u118 Z2753 118)
  have u58 := (R u122 Z2965 122)
  have u121 := (R u124 (R u122 (R u90 Z2995 90) 122) 124)
  have u126 := (R u124 (R u122 (R u90 Z3004 90) 122) 124)
  have u106 := (R u124 (R u122 (R u90 Z3007 90) 122) 124)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u117 := (R (R (R u118 (R (R Z2800 u102 102) u114 114) 118) u120 120) u126 126)
  have u115 := (R u117 (R u113 Z2530 113) 117)
  have u97 := (R u117 (R u113 Z2535 113) 117)
  have u81 := (R u117 (R u113 Z2536 113) 117)
  have u53 := (R u117 Z2700 117)
  have u119 := (R u118 (R u117 (R u113 Z2727 113) 117) 118)
  have u125 := (R u118 (R u117 (R u113 Z2731 113) 117) 118)
  have u101 := (R u118 (R u117 (R u113 Z2732 113) 117) 118)
  have u85 := (R u118 (R u117 (R u113 Z2733 113) 117) 118)
  have u98 := (R (R (R (R (R Z1759 u97 97) u100 100) u102 102) u106 106) u114 114)
  have good : Claims4 f s11166 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1411,Z3632,(R Z6110 u85 85)⟩,⟨(R u79 Z341 79),(R u44 (R u36 Z1829 36) 44),(R (R Z4928 u76 76) u102 102),Z6506⟩,⟨Z708,(R (R Z2347 u101 101) u125 125),Z5236,Z6853⟩,⟨Z987,(R u124 (R u122 Z3108 122) 124),(R (R Z5735 u106 106) u120 120),(R Z7536 u88 88)⟩⟩,⟨⟨(R u65 Z62 65),Z1503,Z3823,(R (R Z6194 u82 82) u98 98)⟩,⟨(R Z405 u88 88),Z1931,(R (R Z4999 u76 76) u120 120),(R Z6570 u101 101)⟩,⟨(R u15 Z761 15),Z2365,(R (R Z5284 u102 102) u126 126),(R Z7149 u101 101)⟩,⟨(R u118 (R u86 Z1122 86) 118),(R u63 Z3267 63),(R (R Z5811 u102 102) u120 120),(R Z7751 u98 98)⟩⟩,⟨⟨(R u36 Z160 36),(R u127 (R u79 Z1599 79) 127),(R Z4740 u76 76),(R Z6255 u98 98)⟩,⟨(R Z484 u26 26),Z2038,(R (R (R Z5055 u76 76) u120 120) u126 126),Z6638⟩,⟨(R (R Z886 u22 22) u26 26),(R u127 (R u79 Z2443 79) 127),(R Z5461 u120 120),(R (R Z7254 u82 82) u98 98)⟩,⟨Z1192,Z3418,(R Z5974 u88 88),Z1192⟩⟩,⟨⟨Z247,Z1737,(R Z4856 u120 120),(R Z6388 u88 88)⟩,⟨(R u15 Z621 15),(R u44 Z2138 44),(R Z5160 u102 102),Z6776⟩,⟨Z971,(R u36 Z2666 36),(R (R Z5651 u120 120) u126 126),(R (R Z7444 u85 85) u98 98)⟩,⟨(R u122 (R u90 Z1327 90) 122),Z3536,Z6038,(R u122 (R u90 Z1327 90) 122)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u124 Z1427 124),Z3668,Z6126⟩,⟨Z378,(R u44 (R u36 Z1833 36) 44),(R (R Z4934 u76 76) u120 120),(R (R Z6538 u98 98) u101 101)⟩,⟨Z718,Z2351,(R Z5244 u120 120),Z6929⟩,⟨Z1004,(R (R Z3198 u54 54) u58 58),(R (R Z5789 u102 102) u106 106),(R Z7549 u88 88)⟩⟩,⟨⟨(R u1 Z102 1),(R u90 (R u86 Z1531 86) 90),Z3831,(R (R Z6203 u82 82) u101 101)⟩,⟨(R u1 Z426 1),Z1942,(R Z5008 u76 76),Z6588⟩,⟨(R u15 Z766 15),Z2370,(R (R Z5297 u106 106) u126 126),(R (R Z7178 u82 82) u98 98)⟩,⟨Z1132,(R u63 Z3274 63),(R Z5832 u120 120),Z1132⟩⟩,⟨⟨(R Z188 u76 76),Z1629,Z4773,Z6278⟩,⟨(R (R Z507 u76 76) u106 106),Z2044,(R Z5064 u102 102),(R Z6721 u98 98)⟩,⟨Z922,Z2478,(R Z5485 u120 120),(R Z7275 u82 82)⟩,⟨Z1202,Z3467,Z5986,Z1202⟩⟩,⟨⟨(R u86 Z276 86),(R (R (R Z1814 u97 97) u100 100) u115 115),Z4894,Z6415⟩,⟨(R u79 Z657 79),(R u44 Z2151 44),(R Z5174 u106 106),(R Z6790 u85 85)⟩,⟨Z975,(R u63 Z2826 63),(R (R Z5677 u102 102) u120 120),(R (R Z7465 u85 85) u101 101)⟩,⟨Z1341,Z3561,Z6058,Z1341⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R u124 Z1438 124),Z3730,Z6143⟩,⟨Z390,(R u44 (R u36 Z1838 36) 44),(R Z4962 u76 76),(R Z6544 u98 98)⟩,⟨(R u79 Z744 79),Z2357,Z5254,(R Z6955 u88 88)⟩,⟨(R (R Z1018 u82 82) u88 88),(R u63 Z3242 63),(R (R Z5798 u102 102) u106 106),Z7653⟩⟩,⟨⟨(R u65 Z118 65),Z1553,Z3866,(R Z6220 u82 82)⟩,⟨(R u65 Z446 65),(R (R Z2027 u101 101) u119 119),(R (R (R Z5022 u76 76) u102 102) u106 106),(R Z6602 u101 101)⟩,⟨(R u79 Z792 79),(R (R Z2398 u102 102) u126 126),Z5432,(R (R Z7199 u82 82) u85 85)⟩,⟨(R (R Z1176 u85 85) u88 88),Z3325,Z5879,(R (R Z1176 u85 85) u88 88)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R Z1654 u88 88),Z4802,(R Z6315 u85 85)⟩,⟨(R u79 Z551 79),Z2065,(R Z5120 u106 106),(R (R Z6754 u82 82) u98 98)⟩,⟨Z948,(R u49 Z2509 49),(R Z5601 u106 106),Z7340⟩,⟨(R Z1256 u26 26),Z3493,Z5994,(R Z1256 u26 26)⟩⟩,⟨⟨(R u86 Z287 86),(R u44 (R u36 Z1820 36) 44),(R Z4910 u76 76),(R Z6454 u98 98)⟩,⟨Z676,(R Z2240 u108 108),(R Z5189 u126 126),(R Z6803 u88 88)⟩,⟨Z979,(R Z2883 u54 54),(R Z5717 u102 102),(R Z7509 u88 88)⟩,⟨Z1388,Z3589,Z6078,Z1388⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1471,Z3759,(R (R Z6174 u82 82) u85 85)⟩,⟨(R Z400 u88 88),Z1925,(R Z4987 u76 76),(R Z6556 u98 98)⟩,⟨(R u79 Z751 79),Z2361,Z5264,Z7019⟩,⟨Z1037,(R u127 Z3252 127),(R (R Z5804 u102 102) u120 120),(R Z7690 u98 98)⟩⟩,⟨⟨(R u65 Z129 65),(R u63 (R u15 Z1573 15) 63),Z3875,Z6242⟩,⟨(R u65 Z452 65),Z2032,(R (R (R Z5028 u76 76) u102 102) u126 126),(R Z6615 u101 101)⟩,⟨(R u49 (R u1 Z827 1) 49),(R u63 (R u15 Z2417 15) 63),(R Z5447 u106 106),(R Z7231 u82 82)⟩,⟨Z1188,Z3378,Z5958,Z1188⟩⟩,⟨⟨(R u1 Z213 1),(R u49 (R u1 Z1669 1) 49),Z4827,(R (R Z6363 u88 88) u98 98)⟩,⟨Z579,(R (R (R Z2082 u100 100) u102 102) u120 120),(R Z5139 u102 102),(R Z6765 u88 88)⟩,⟨(R (R Z966 u81 81) u115 115),(R u49 Z2544 49),Z5628,Z7367⟩,⟨(R (R Z1287 u81 81) u121 121),Z3500,Z6019,(R (R Z1287 u81 81) u121 121)⟩⟩,⟨⟨(R u79 Z328 79),(R u36 Z1824 36),(R (R Z4920 u76 76) u126 126),Z6466⟩,⟨Z694,(R u44 (R u36 Z2257 36) 44),Z5214,(R Z6839 u98 98)⟩,⟨Z983,(R u127 (R u124 Z3050 124) 127),(R (R Z5722 u102 102) u120 120),(R (R Z7524 u88 88) u98 98)⟩,⟨Z1394,Z3617,Z6091,Z1394⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z1416 u26 26) u60 60),Z3639,(R Z6114 u88 88)⟩,⟨(R u79 Z344 79),(R u36 Z1830 36),(R Z4929 u76 76),Z6522⟩,⟨Z710,Z2348,Z5239,Z6866⟩,⟨Z988,(R u124 (R u122 Z3112 122) 124),(R (R Z5737 u106 106) u126 126),(R (R Z7542 u88 88) u101 101)⟩⟩,⟨⟨(R u65 Z63 65),Z1504,Z3827,(R (R Z6195 u82 82) u98 98)⟩,⟨Z406,Z1933,(R (R Z5001 u76 76) u126 126),(R Z6571 u101 101)⟩,⟨(R u15 Z762 15),Z2366,(R Z5289 u120 120),Z7154⟩,⟨(R (R u86 (R (R Z1123 u82 82) u85 85) 86) u88 88),(R u63 Z3268 63),(R (R Z5813 u102 102) u126 126),Z7779⟩⟩,⟨⟨(R u36 Z161 36),Z1606,(R (R Z4742 u76 76) u102 102),Z6259⟩,⟨(R Z485 u26 26),(R u36 Z2041 36),Z5060,Z6640⟩,⟨(R Z887 u22 22),(R u127 (R u79 Z2446 79) 127),(R (R Z5474 u102 102) u106 106),(R Z7262 u82 82)⟩,⟨Z1199,Z3451,(R Z5975 u88 88),Z1199⟩⟩,⟨⟨(R Z268 u22 22),Z1765,(R (R Z4869 u102 102) u106 106),(R Z6390 u88 88)⟩,⟨(R u15 Z622 15),(R u44 Z2140 44),(R Z5161 u102 102),(R (R Z6783 u85 85) u98 98)⟩,⟨Z972,(R (R (R (R Z2696 u100 100) u114 114) u115 115) u120 120),(R Z5654 u102 102),(R (R (R Z7445 u85 85) u98 98) u101 101)⟩,⟨(R u122 (R u90 Z1330 90) 122),Z3547,(R Z6042 u85 85),(R u122 (R u90 Z1330 90) 122)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u90 Z1431 90),Z3686,(R Z6130 u98 98)⟩,⟨Z380,(R u36 Z1834 36),(R Z4954 u76 76),(R (R Z6539 u98 98) u101 101)⟩,⟨(R u15 Z741 15),Z2352,(R Z5246 u126 126),(R (R Z6949 u88 88) u98 98)⟩,⟨Z1006,(R Z3200 u58 58),(R Z5792 u102 102),(R Z7643 u98 98)⟩⟩,⟨⟨(R u65 Z115 65),(R u86 Z1534 86),Z3832,(R Z6206 u82 82)⟩,⟨(R u65 Z434 65),Z1998,(R (R Z5009 u76 76) u120 120),Z6590⟩,⟨(R u15 Z768 15),Z2378,(R Z5307 u120 120),(R (R Z7180 u82 82) u101 101)⟩,⟨Z1136,(R u127 (R u124 Z3296 124) 127),(R Z5839 u106 106),Z1136⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z1630,(R Z4775 u102 102),(R (R Z6310 u85 85) u98 98)⟩,⟨Z512,(R u36 Z2047 36),(R Z5066 u106 106),(R Z6748 u82 82)⟩,⟨Z935,(R Z2503 u108 108),(R (R Z5491 u106 106) u120 120),(R Z7308 u88 88)⟩,⟨(R Z1203 u22 22),Z3488,Z5987,(R Z1203 u22 22)⟩⟩,⟨⟨(R u86 Z281 86),(R (R (R Z1815 u97 97) u100 100) u115 115),(R Z4898 u120 120),(R Z6418 u101 101)⟩,⟨(R u79 Z659 79),Z2229,(R (R Z5177 u106 106) u126 126),(R Z6794 u88 88)⟩,⟨Z976,Z2866,(R (R Z5679 u102 102) u126 126),(R Z7494 u88 88)⟩,⟨Z1343,Z3575,(R Z6062 u98 98),Z1343⟩⟩⟩,⟨⟨⟨Z35,Z1452,Z3742,Z6155⟩,⟨Z392,Z1893,(R (R Z4963 u76 76) u120 120),(R Z6546 u98 98)⟩,⟨(R u79 Z745 79),Z2358,(R Z5257 u126 126),(R (R Z6993 u98 98) u101 101)⟩,⟨(R (R Z1019 u82 82) u88 88),(R u63 Z3244 63),(R (R (R Z5799 u102 102) u106 106) u120 120),Z7657⟩⟩,⟨⟨(R u65 Z126 65),(R u63 (R u15 Z1563 15) 63),Z3868,(R Z6222 u82 82)⟩,⟨(R u65 Z447 65),(R (R Z2029 u101 101) u119 119),(R (R Z5024 u76 76) u102 102),(R Z6603 u101 101)⟩,⟨(R u79 Z793 79),(R (R (R Z2400 u102 102) u106 106) u126 126),(R Z5436 u106 106),(R (R Z7203 u82 82) u88 88)⟩,⟨(R (R (R Z1177 u85 85) u88 88) u119 119),Z3326,Z5891,(R (R (R Z1177 u85 85) u88 88) u119 119)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z1655,(R Z4804 u102 102),(R Z6350 u88 88)⟩,⟨(R u79 Z555 79),(R (R (R Z2077 u100 100) u102 102) u120 120),(R Z5129 u102 102),(R Z6755 u82 82)⟩,⟨Z951,(R u49 Z2511 49),Z5604,(R Z7353 u98 98)⟩,⟨(R Z1259 u26 26),Z3495,Z5995,(R Z1259 u26 26)⟩⟩,⟨⟨(R Z295 u102 102),(R u36 Z1821 36),(R (R Z4912 u76 76) u102 102),(R Z6455 u98 98)⟩,⟨Z682,(R u44 (R u36 Z2251 36) 44),Z5210,Z6822⟩,⟨Z980,Z2884,(R (R Z5718 u102 102) u106 106),(R Z7515 u88 88)⟩,⟨Z1389,Z3613,Z6086,Z1389⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1496 u125 125),Z3762,(R (R Z6178 u82 82) u88 88)⟩,⟨(R Z402 u88 88),Z1926,(R (R Z4988 u76 76) u120 120),(R Z6558 u98 98)⟩,⟨(R u79 Z754 79),Z2362,(R Z5265 u120 120),(R Z7088 u88 88)⟩,⟨(R (R Z1045 u22 22) u53 53),(R u127 Z3259 127),(R Z5807 u102 102),(R Z7734 u98 98)⟩⟩,⟨⟨(R u65 Z130 65),(R u127 (R u79 Z1589 79) 127),Z3880,Z6246⟩,⟨Z472,Z2033,(R Z5032 u76 76),(R Z6616 u101 101)⟩,⟨(R u49 (R u1 Z830 1) 49),(R u63 (R u15 Z2420 15) 63),(R Z5455 u102 102),(R Z7235 u82 82)⟩,⟨Z1189,Z3397,Z5959,Z1189⟩⟩,⟨⟨(R u65 Z221 65),(R u49 (R u1 Z1678 1) 49),(R Z4835 u120 120),(R Z6367 u88 88)⟩,⟨(R u44 Z581 44),Z2109,(R Z5141 u106 106),(R Z6769 u98 98)⟩,⟨(R (R Z967 u81 81) u115 115),(R u49 Z2545 49),(R Z5629 u120 120),(R Z7374 u101 101)⟩,⟨(R u122 (R u90 Z1318 90) 122),Z3517,Z6020,(R u122 (R u90 Z1318 90) 122)⟩⟩,⟨⟨(R u79 Z331 79),(R u44 (R u36 Z1826 36) 44),(R Z4922 u76 76),Z6482⟩,⟨Z695,(R u44 (R u36 Z2260 36) 44),(R Z5215 u106 106),(R Z6841 u98 98)⟩,⟨Z984,(R u127 (R u124 Z3051 124) 127),(R (R Z5724 u102 102) u126 126),(R (R Z7527 u88 88) u98 98)⟩,⟨Z1399,Z3618,(R Z6102 u82 82),Z1399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1420 u26 26) u60 60),Z3641,(R Z6115 u88 88)⟩,⟨(R u79 Z346 79),(R u36 Z1831 36),(R (R Z4930 u76 76) u106 106),(R Z6534 u98 98)⟩,⟨Z714,Z2349,(R Z5240 u106 106),(R Z6901 u82 82)⟩,⟨Z989,(R u124 (R Z3122 u108 108) 124),(R Z5747 u120 120),(R Z7546 u88 88)⟩⟩,⟨⟨(R u65 Z66 65),Z1510,Z3829,(R Z6198 u82 82)⟩,⟨(R u1 Z414 1),Z1935,(R (R Z5003 u76 76) u102 102),Z6575⟩,⟨(R u15 Z764 15),Z2367,(R Z5294 u106 106),(R (R Z7174 u82 82) u88 88)⟩,⟨Z1129,(R u63 Z3272 63),(R (R (R Z5815 u102 102) u120 120) u126 126),(R Z7800 u101 101)⟩⟩,⟨⟨Z173,Z1617,(R (R Z4748 u76 76) u120 120),(R Z6262 u101 101)⟩,⟨(R u90 Z491 90),(R u36 Z2042 36),Z5061,Z6643⟩,⟨(R (R Z889 u22 22) u26 26),(R u127 (R u79 Z2447 79) 127),(R Z5477 u102 102),(R (R Z7269 u82 82) u101 101)⟩,⟨Z1200,Z3460,Z5982,Z1200⟩⟩,⟨⟨(R Z270 u22 22),(R (R (R Z1812 u97 97) u100 100) u115 115),(R Z4872 u102 102),(R Z6410 u98 98)⟩,⟨(R u79 Z647 79),Z2145,(R (R Z5162 u102 102) u120 120),(R Z6784 u85 85)⟩,⟨Z973,(R u63 Z2814 63),(R Z5656 u106 106),(R (R Z7450 u85 85) u98 98)⟩,⟨(R u122 (R u90 Z1333 90) 122),Z3553,Z6050,(R u122 (R u90 Z1333 90) 122)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u124 (R u90 Z1433 90) 124),Z3688,(R Z6131 u98 98)⟩,⟨Z383,(R u44 (R u36 Z1835 36) 44),(R Z4955 u76 76),(R (R Z6540 u98 98) u101 101)⟩,⟨(R u79 Z742 79),Z2353,Z5247,(R (R Z6951 u88 88) u101 101)⟩,⟨Z1016,(R Z3201 u54 54),(R (R Z5793 u102 102) u120 120),(R Z7645 u98 98)⟩⟩,⟨⟨(R u65 Z116 65),(R u90 (R u86 Z1537 86) 90),Z3854,(R Z6210 u82 82)⟩,⟨(R u65 Z437 65),Z2002,(R (R Z5011 u76 76) u126 126),Z6591⟩,⟨(R u79 Z786 79),(R (R (R Z2395 u102 102) u106 106) u126 126),(R Z5309 u126 126),(R Z7181 u82 82)⟩,⟨Z1141,(R u127 (R u124 Z3297 124) 127),(R (R Z5849 u106 106) u126 126),Z1141⟩⟩,⟨⟨(R Z190 u100 100),Z1631,(R Z4781 u120 120),(R (R Z6311 u85 85) u98 98)⟩,⟨(R u15 Z518 15),(R u36 Z2048 36),(R Z5072 u126 126),(R (R Z6750 u82 82) u88 88)⟩,⟨Z939,Z2504,(R Z5503 u120 120),(R Z7313 u88 88)⟩,⟨Z1235,Z3489,(R Z5990 u98 98),Z1235⟩⟩,⟨⟨Z284,(R (R Z1817 u97 97) u115 115),(R Z4906 u76 76),Z6438⟩,⟨(R u79 Z660 79),Z2230,Z5183,(R (R Z6796 u88 88) u98 98)⟩,⟨Z977,(R Z2880 u54 54),(R (R Z5692 u106 106) u126 126),(R (R Z7502 u88 88) u98 98)⟩,⟨Z1344,Z3582,(R Z6063 u98 98),Z1344⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1464,Z3756,Z6158⟩,⟨Z394,(R Z1894 u53 53),(R (R Z4965 u76 76) u126 126),(R Z6547 u98 98)⟩,⟨(R u79 Z747 79),Z2359,(R Z5259 u102 102),(R Z6998 u98 98)⟩,⟨(R Z1021 u88 88),(R u63 Z3247 63),(R (R (R Z5801 u102 102) u106 106) u126 126),(R Z7664 u101 101)⟩⟩,⟨⟨(R u65 Z127 65),(R u63 (R u15 Z1569 15) 63),Z3873,(R Z6234 u85 85)⟩,⟨(R u65 Z449 65),Z2030,(R (R Z5025 u76 76) u102 102),(R Z6604 u101 101)⟩,⟨(R u79 Z794 79),Z2401,Z5439,(R (R Z7208 u82 82) u88 88)⟩,⟨(R (R (R Z1179 u85 85) u88 88) u119 119),Z3372,Z5943,(R (R (R Z1179 u85 85) u88 88) u119 119)⟩⟩,⟨⟨(R u1 Z200 1),(R Z1656 u88 88),Z4809,(R Z6354 u88 88)⟩,⟨(R u79 Z556 79),(R (R Z2078 u100 100) u102 102),(R Z5131 u106 106),(R Z6757 u82 82)⟩,⟨(R Z964 u81 81),(R u49 Z2515 49),(R Z5605 u120 120),(R (R Z7354 u98 98) u101 101)⟩,⟨(R u90 Z1262 90),Z3496,Z6003,(R u90 Z1262 90)⟩⟩,⟨⟨(R u15 Z308 15),(R u36 Z1822 36),(R Z4917 u76 76),Z6459⟩,⟨Z688,(R u44 (R u36 Z2253 36) 44),Z5211,Z6826⟩,⟨Z981,(R u49 Z2927 49),(R Z5719 u102 102),(R (R Z7522 u88 88) u98 98)⟩,⟨Z1390,Z3614,Z6088,Z1390⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1497 u85 85) u125 125),Z3763,(R Z6186 u82 82)⟩,⟨(R Z403 u88 88),Z1928,(R Z4991 u76 76),(R Z6559 u98 98)⟩,⟨(R u79 Z757 79),Z2363,(R Z5267 u126 126),(R Z7130 u98 98)⟩,⟨(R (R Z1046 u22 22) u53 53),(R u127 (R (R Z3263 u119 119) u125 125) 127),(R (R Z5808 u102 102) u120 120),(R Z7738 u98 98)⟩⟩,⟨⟨Z141,(R u127 (R u79 Z1595 79) 127),Z3881,Z6250⟩,⟨(R Z482 u26 26),(R u36 Z2035 36),(R (R Z5033 u76 76) u120 120),(R Z6617 u101 101)⟩,⟨(R u49 (R u1 Z831 1) 49),(R u63 (R u15 Z2421 15) 63),(R Z5457 u106 106),(R (R Z7248 u82 82) u98 98)⟩,⟨Z1190,Z3399,(R Z5962 u82 82),Z1190⟩⟩,⟨⟨(R u65 Z225 65),(R u49 (R u1 Z1679 1) 49),(R Z4850 u102 102),(R (R Z6370 u88 88) u101 101)⟩,⟨(R u44 Z585 44),(R (R (R Z2130 u97 97) u106 106) u121 121),Z5144,Z6770⟩,⟨(R (R Z969 u81 81) u115 115),(R u49 Z2551 49),(R (R Z5637 u106 106) u126 126),Z7380⟩,⟨(R u122 (R u90 Z1321 90) 122),Z3519,Z6030,(R u122 (R u90 Z1321 90) 122)⟩⟩,⟨⟨(R u79 Z334 79),(R u44 (R u36 Z1827 36) 44),(R Z4924 u76 76),(R Z6494 u98 98)⟩,⟨Z702,(R (R u44 Z2265 44) u60 60),Z5218,(R Z6845 u98 98)⟩,⟨Z985,(R u127 Z3063 127),Z5728,(R (R Z7528 u88 88) u98 98)⟩,⟨Z1400,Z3619,(R Z6103 u82 82),Z1400⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u90 Z1422 90),Z3661,Z6122⟩,⟨Z353,(R u44 (R u36 Z1832 36) 44),(R Z4933 u76 76),(R Z6535 u98 98)⟩,⟨Z715,Z2350,Z5243,(R Z6914 u82 82)⟩,⟨Z990,(R u63 Z3128 63),(R Z5749 u126 126),(R Z7548 u88 88)⟩⟩,⟨⟨(R u1 Z100 1),Z1516,Z3830,(R Z6199 u82 82)⟩,⟨(R u1 Z415 1),Z1937,(R (R Z5005 u76 76) u106 106),Z6587⟩,⟨(R u15 Z765 15),Z2368,(R (R Z5295 u106 106) u120 120),(R Z7176 u82 82)⟩,⟨Z1130,(R u63 Z3273 63),(R Z5819 u106 106),Z1130⟩⟩,⟨⟨Z179,Z1624,Z4769,Z6270⟩,⟨(R u90 Z502 90),(R u36 Z2043 36),Z5062,Z6660⟩,⟨Z917,Z2454,(R (R Z5478 u102 102) u120 120),(R Z7274 u82 82)⟩,⟨Z1201,Z3465,Z5983,Z1201⟩⟩,⟨⟨Z275,(R (R Z1813 u97 97) u100 100),(R (R Z4873 u102 102) u120 120),(R Z6411 u98 98)⟩,⟨(R u79 Z648 79),(R u44 Z2147 44),(R (R Z5164 u102 102) u126 126),(R Z6786 u85 85)⟩,⟨Z974,(R u63 Z2815 63),Z5659,(R Z7458 u85 85)⟩,⟨(R u90 (R Z1335 u82 82) 90),Z3555,Z6054,(R u90 (R Z1335 u82 82) 90)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u124 (R u90 Z1435 90) 124),Z3706,Z6135⟩,⟨Z386,(R u44 (R u36 Z1836 36) 44),(R (R Z4957 u76 76) u102 102),(R Z6543 u98 98)⟩,⟨(R u79 Z743 79),Z2354,(R Z5251 u106 106),(R Z6952 u88 88)⟩,⟨(R (R Z1017 u82 82) u88 88),(R u63 Z3239 63),(R (R Z5797 u102 102) u106 106),(R Z7649 u98 98)⟩⟩,⟨⟨(R u65 Z117 65),(R u90 (R u86 Z1543 86) 90),Z3861,(R Z6219 u82 82)⟩,⟨(R u65 Z441 65),(R (R Z2024 u101 101) u119 119),(R (R Z5021 u76 76) u102 102),Z6592⟩,⟨(R u79 Z788 79),(R (R Z2397 u106 106) u126 126),Z5431,(R Z7185 u82 82)⟩,⟨Z1154,(R u127 Z3300 127),(R Z5865 u126 126),Z1154⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z1653 u88 88),Z4800,(R Z6314 u85 85)⟩,⟨(R u79 Z550 79),(R u36 Z2049 36),Z5094,(R Z6752 u82 82)⟩,⟨Z940,(R Z2505 u108 108),(R Z5591 u106 106),(R Z7317 u88 88)⟩,⟨Z1248,Z3491,(R Z5991 u98 98),Z1248⟩⟩,⟨⟨(R u86 Z285 86),(R u36 Z1819 36),(R Z4909 u76 76),Z6451⟩,⟨Z671,(R Z2238 u108 108),(R Z5186 u126 126),(R Z6799 u88 88)⟩,⟨Z978,(R Z2881 u54 54),(R Z5704 u126 126),(R Z7505 u88 88)⟩,⟨Z1366,Z3585,(R Z6070 u101 101),Z1366⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1470,Z3758,(R Z6170 u82 82)⟩,⟨Z397,(R Z1897 u53 53),(R (R Z4984 u76 76) u106 106),(R Z6555 u98 98)⟩,⟨(R u79 Z748 79),Z2360,(R Z5261 u106 106),(R Z7013 u101 101)⟩,⟨(R (R Z1022 u82 82) u88 88),(R u127 Z3249 127),(R Z5803 u102 102),Z7670⟩⟩,⟨⟨(R u65 Z128 65),(R u63 (R u15 Z1572 15) 63),Z3874,(R Z6238 u88 88)⟩,⟨(R u65 Z450 65),(R u36 Z2031 36),(R (R (R Z5026 u76 76) u102 102) u120 120),(R Z6614 u101 101)⟩,⟨(R u49 (R u1 Z821 1) 49),(R u63 (R u15 Z2411 15) 63),(R Z5440 u120 120),(R (R Z7212 u82 82) u88 88)⟩,⟨Z1187,Z3375,Z5954,Z1187⟩⟩,⟨⟨(R u1 Z201 1),(R Z1657 u88 88),(R Z4810 u120 120),(R (R Z6362 u88 88) u98 98)⟩,⟨(R u79 Z557 79),(R (R (R Z2079 u100 100) u102 102) u120 120),Z5134,(R Z6761 u82 82)⟩,⟨(R (R Z965 u81 81) u115 115),(R (R u49 Z2524 49) u53 53),(R (R Z5622 u102 102) u120 120),(R Z7359 u98 98)⟩,⟨(R u90 Z1264 90),Z3498,Z6016,(R u90 Z1264 90)⟩⟩,⟨⟨(R u15 Z320 15),(R u44 (R u36 Z1823 36) 44),(R (R Z4918 u76 76) u120 120),(R Z6462 u101 101)⟩,⟨Z689,(R u44 Z2255 44),(R Z5213 u102 102),Z6832⟩,⟨Z982,(R u49 Z2932 49),(R Z5721 u102 102),(R (R (R Z7523 u88 88) u98 98) u101 101)⟩,⟨Z1392,Z3616,Z6090,Z1392⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1500,Z3765,(R Z6190 u82 82)⟩,⟨(R Z404 u88 88),Z1929,(R (R Z4993 u76 76) u102 102),(R Z6560 u98 98)⟩,⟨(R u15 Z759 15),Z2364,(R (R Z5282 u102 102) u120 120),Z7138⟩,⟨(R (R Z1048 u22 22) u53 53),(R u63 Z3266 63),(R (R Z5810 u102 102) u126 126),(R (R Z7745 u98 98) u101 101)⟩⟩,⟨⟨(R u36 Z159 36),(R u127 (R u79 Z1598 79) 127),(R Z4736 u76 76),(R Z6254 u98 98)⟩,⟨(R Z483 u26 26),(R u36 Z2036 36),(R (R Z5051 u76 76) u120 120),(R Z6619 u101 101)⟩,⟨(R (R Z885 u22 22) u26 26),(R u127 (R u79 Z2437 79) 127),Z5460,(R (R Z7250 u82 82) u98 98)⟩,⟨Z1191,Z3417,(R Z5963 u82 82),Z1191⟩⟩,⟨⟨(R (R Z244 u85 85) u101 101),(R u36 Z1723 36),Z4855,(R Z6375 u88 88)⟩,⟨Z618,(R (R (R Z2133 u97 97) u106 106) u121 121),(R (R Z5158 u102 102) u106 106),Z6772⟩,⟨Z970,Z2647,(R Z5647 u120 120),(R Z7423 u85 85)⟩,⟨(R u122 (R u90 Z1324 90) 122),Z3524,(R Z6034 u82 82),(R u122 (R u90 Z1324 90) 122)⟩⟩,⟨⟨(R u79 Z335 79),(R u36 Z1828 36),(R Z4926 u76 76),Z6499⟩,⟨Z704,(R (R Z2345 u101 101) u125 125),(R Z5219 u120 120),Z6849⟩,⟨Z986,(R u124 (R u122 Z3099 122) 124),(R Z5729 u120 120),(R Z7532 u88 88)⟩,⟨Z1402,Z3620,Z6106,Z1402⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11166 ok11166)
