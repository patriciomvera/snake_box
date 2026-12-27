import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s36911 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375389) (lf 8560181037701221892104) (lf 57349)) (node (lf 4362346525) (lf 107214463991860) (lf 945853783786061874) (lf 4362346525)) (node (lf 15772377291) (lf 819749696624312364) (lf 15772377291) (lf 15772377291)) (node (lf 16846250155) (lf 1004379691844468744) (lf 16846250155) (lf 16846250155))) (node (node (lf 1812045835) (lf 3244363) (lf 8560262104693537964044) (lf 1812045835)) (node (lf 8633913990596238000266) (lf 1116999922857476160) (lf 127556905664586) (lf 8633913990596238000266)) (node (lf 64327135158293) (lf 1080959575597416494) (lf 64327135158293) (lf 64327135158293)) (node (lf 1974505) (lf 122608700391460) (lf 1974505) (lf 1974505))) (node (node (lf 10805715085) (lf 3449251) (lf 8560280123490093989908) (lf 10805715085)) (node (lf 64324987412517) (lf 702640711539064848) (lf 64324987412517) (lf 64324987412517)) (node (lf 138003407855819) (lf 9150449851752004452406) (lf 138003407855819) (lf 138003407855819)) (node (lf 66527500640313) (lf 15571083368) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6107144219) (lf 963877533110681628) (lf 1098997064119549988) (lf 6107144219)) (node (lf 1441187619047669792) (lf 8855211860285916020764) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 7047258181) (lf 9298239982621621616704) (lf 7047258181) (lf 7047258181)) (node (lf 1007727) (lf 9002677715489687502856) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1597575) (lf 3162411) (lf 7231790286609372577804) (lf 1597575)) (node (lf 1368227) (lf 981891933365026870) (lf 13153894456) (lf 1368227)) (node (lf 15906611397) (lf 94564443029548) (lf 15906611397) (lf 15906611397)) (node (lf 15906726061) (lf 909801897895477256) (lf 15906726061) (lf 15906726061))) (node (node (lf 15944059559941) (lf 3424599) (lf 1098959680723779604) (lf 15944059559941)) (node (lf 11142328850567594819598) (lf 138551552344136) (lf 7969885260326791331908) (lf 11142328850567594819598)) (node (lf 48934106587159) (lf 9150422829054728552500) (lf 48934106587159) (lf 48934106587159)) (node (lf 2007157) (lf 122606687027238) (lf 2007157) (lf 2007157))) (node (node (lf 14161240211) (lf 3506559) (lf 1044928579017981988) (lf 14161240211)) (node (lf 31339772796967) (lf 783705504831881232) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555767837) (lf 1135007169977778230) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153058410315284696) (lf 1099000917779185732) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 51129505521677) (lf 837764099630121004) (lf 8560090982201348735014) (lf 51129505521677)) (node (lf 55531042054213) (lf 819740899725983772) (lf 55531042054213) (lf 55531042054213)) (node (lf 7047274567) (lf 1080983764853276744) (lf 7047274567) (lf 7047274567)) (node (lf 2023647) (lf 8117315064743311228936) (lf 2023647) (lf 2023647)))) (node (node (node (lf 4630683653) (lf 3391803) (lf 1098955282677268492) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 963877535123947578) (lf 945864778902454328) (lf 8486322024707295297670)) (node (lf 1695889) (lf 9298140892434703007788) (lf 1695889) (lf 1695889)) (node (lf 7449960527) (lf 1044912086343999500) (lf 7449960527) (lf 7449960527))) (node (node (lf 11610988677) (lf 3375457) (lf 945837291111645204) (lf 11610988677)) (node (lf 16174817453) (lf 13087014996) (lf 9002983993249698086980) (lf 16174817453)) (node (lf 9076798002144061571222) (lf 1135006070465953844) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905641320629) (lf 972875382422962226) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10537312389) (lf 878304191582781456) (lf 129749620293668) (lf 10537312389)) (node (lf 4362543159) (lf 864770298930003984) (lf 4362543159) (lf 4362543159)) (node (lf 778319) (lf 927847081589669952) (lf 778319) (lf 778319)) (node (lf 16980598971) (lf 972892974609006674) (lf 16980598971) (lf 16980598971))) (node (node (lf 990879889489084564) (lf 1080971124496269356) (lf 129753513033766) (lf 990879889489084564)) (node (lf 118211393151111) (lf 85768350007324) (lf 118211393151111) (lf 118211393151111)) (node (lf 62129454243913) (lf 1117005965339394126) (lf 62129454243913) (lf 62129454243913)) (node (lf 17249050873) (lf 8117369107938839773192) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13355786375) (lf 3260741) (lf 118756651761676) (lf 13355786375)) (node (lf 32438747488267) (lf 927848738507571264) (lf 1044956066809086008) (lf 32438747488267)) (node (lf 102158438020456222074355730) (lf 864786790799114286) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13577380161132323242088) (lf 990873288258060308) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11745222791) (lf 3309933) (lf 8560172037099036901396) (lf 11745222791)) (node (lf 133602945179827) (lf 1080983770423492698) (lf 9003056051943247773766) (lf 133602945179827)) (node (lf 12691900403601495457864) (lf 9150566944242804670516) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 7986798647) (lf 129749620613176) (lf 7986798647) (lf 7986798647))) (node (node (lf 10134659209) (lf 1135014318145765392) (lf 1062957271447273508) (lf 10134659209)) (node (lf 138001260109979) (lf 1116971880478834704) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925349) (lf 981890277923520576) (lf 1925349) (lf 1925349)) (node (lf 139105067245805) (lf 6124949611188743929864) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1319067) (lf 963865988708352046) (lf 108863060230186) (lf 1319067)) (node (lf 12101532535098123534404) (lf 9150666010240467468316) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 136355549880550) (lf 1135043453861691476) (lf 136355549880550) (lf 136355549880550)) (node (lf 3326217) (lf 120955406614536) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 155655) (lf 3359007) (lf 8117513223126915891208) (lf 155655)) (node (lf 6510092321) (lf 1135006073083625524) (lf 1062947375842525234) (lf 6510092321)) (node (lf 1663173) (lf 8855274919476792344620) (lf 1663173) (lf 1663173)) (node (lf 68727060930667) (lf 122604673597448) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9597722763) (lf 3359055) (lf 8707908114877520871436) (lf 9597722763)) (node (lf 59926403964965) (lf 1135014321366990912) (lf 134154512400466) (lf 59926403964965)) (node (lf 64327403610181) (lf 9150666020136072118318) (lf 64327403610181) (lf 64327403610181)) (node (lf 7852679219) (lf 122609103093796) (lf 7852679219) (lf 7852679219))) (node (node (lf 1543675923) (lf 3187075) (lf 801731996492808228) (lf 1543675923)) (node (lf 64325255864341) (lf 8855139796094808195088) (lf 64325255864341) (lf 64325255864341)) (node (lf 8191345281055680184474) (lf 1116992771199664182) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 113643491687329514818043960) (lf 16376389748) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 6107389979) (lf 89620667432988) (lf 1062977062656868388) (lf 6107389979)) (node (lf 17248559265) (lf 7084333436405832597532) (lf 17248559265) (lf 17248559265)) (node (lf 7315693605) (lf 1135020364117164104) (lf 7315693605) (lf 7315693605)) (node (lf 909407) (lf 9127100424) (lf 909407) (lf 909407)))) (node (node (node (lf 1335443) (lf 3440943) (lf 747674506507878412) (lf 1335443)) (node (lf 88255274414894044026257412) (lf 1080971125167358006) (lf 14764703800) (lf 88255274414894044026257412)) (node (lf 61028197556295) (lf 927836087681400876) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104396091565) (lf 972852292678778888) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9887652997285959254020) (lf 3359067) (lf 7231871355800711905300) (lf 9887652997285959254020)) (node (lf 11745419407) (lf 113260637192270) (lf 9002902928456405270596) (lf 11745419407)) (node (lf 103366625961301253300994070) (lf 7896071253637961613364) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 68727597867109) (lf 891803992060379174) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 29139004465171) (lf 13086916643) (lf 945853783786012708) (lf 29139004465171)) (node (lf 93696104730989123407855638) (lf 810727104206766096) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12839366271999406669852) (lf 8043645209526441345082) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2056315) (lf 972886377539240006) (lf 2056315) (lf 2056315))) (node (node (lf 10478164982626875817996) (lf 94568939323436) (lf 909818389160460326) (lf 10478164982626875817996)) (node (lf 97926681115941660810297348) (lf 837755298235498524) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927463) (lf 136347495694408) (lf 16040927463) (lf 16040927463)) (node (lf 9445859000902036996286) (lf 93467615510536) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13221568645) (lf 3522875) (lf 765688906225369100) (lf 13221568645)) (node (lf 3825524745) (lf 107214866743354) (lf 1062958370958917688) (lf 3825524745)) (node (lf 1728595) (lf 9150666019036560490540) (lf 1728595) (lf 1728595)) (node (lf 16175194347) (lf 747678908379611156) (lf 16175194347) (lf 16175194347))) (node (node (lf 1140973579) (lf 3490145) (lf 1062930883168108564) (lf 1140973579)) (node (lf 131954281660588) (lf 131954482479188) (lf 9003056050843736145988) (lf 131954281660588)) (node (lf 53332287348821) (lf 9298086853637220974644) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905641205941) (lf 122608700391480) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1237015) (lf 878307490117713936) (lf 13556596772) (lf 1237015)) (node (lf 66524816023605) (lf 8855301925681393827856) (lf 66524816023605) (lf 66524816023605)) (node (lf 12987084341976450695256) (lf 105559559307328) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 16846250171) (lf 1062964968028889170) (lf 16846250171) (lf 16846250171))) (node (node (lf 270363) (lf 878301994572759086) (lf 9002893904764476096550) (lf 270363)) (node (lf 1035945575395639430) (lf 927827290783072284) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584161893) (lf 1080981565829988436) (lf 7584161893) (lf 7584161893)) (node (lf 17249018049) (lf 882780298319167496) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13355901063) (lf 3211591) (lf 134149814779916) (lf 13355901063)) (node (lf 102816082665643) (lf 107215269298240) (lf 1099005860212703288) (lf 102816082665643)) (node (lf 1089988771729391762) (lf 864786792409727022) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1657395039200723048) (lf 91265840758820) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1187857) (lf 3408241) (lf 8117459186528457113620) (lf 1187857)) (node (lf 133603213631667) (lf 131952334995552) (lf 8707836095766389784658) (lf 133603213631667)) (node (lf 1794139) (lf 1135006070466150452) (lf 1794139) (lf 1794139)) (node (lf 16712130775) (lf 14966882372) (lf 16712130775) (lf 16712130775))) (node (node (lf 14563942549) (lf 878297595318222876) (lf 990900775847247908) (lf 14563942549)) (node (lf 1126004372998078618) (lf 1080943082923098128) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1925351) (lf 1135012667535818816) (lf 1925351) (lf 1925351)) (node (lf 139104664527069) (lf 7231754255613330292744) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1826977) (lf 95668451147822) (lf 129753781469226) (lf 1826977)) (node (lf 12101532535098123517960) (lf 7084360466799689891884) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7315742795) (lf 1117010363385905238) (lf 7315742795) (lf 7315742795)) (node (lf 3326221) (lf 7305793433487435923464) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1106053) (lf 3178789) (lf 8560262102494514708488) (lf 1106053)) (node (lf 1319057) (lf 878304194132918326) (lf 9002893911361545863218) (lf 1319057)) (node (lf 13624713357) (lf 7896071249239915102252) (lf 13624713357) (lf 13624713357)) (node (lf 13429734148749317144620) (lf 74773166489608) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 11476787339) (lf 3162451) (lf 81367618846740) (lf 11476787339)) (node (lf 15906218155) (lf 13086916680) (lf 134154915053656) (lf 15906218155)) (node (lf 51132995510293) (lf 819754093865517108) (lf 51132995510293) (lf 51132995510293)) (node (lf 16443662547) (lf 122610042732580) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570453523) (lf 3416479) (lf 891803990382395428) (lf 5570453523)) (node (lf 134702322573461) (lf 7084324422609508073488) (lf 134702322573461) (lf 134702322573461)) (node (lf 1810525) (lf 963870381587464246) (lf 1810525) (lf 1810525)) (node (lf 136905775554777) (lf 945863680263340100) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14698127515) (lf 1116999920441557020) (lf 93469628776486) (lf 14698127515)) (node (lf 581699) (lf 810733700471226396) (lf 581699) (lf 581699)) (node (lf 15906709733) (lf 131948912214088) (lf 15906709733) (lf 15906709733)) (node (lf 2105583) (lf 972852292208590856) (lf 2105583) (lf 2105583)))) (node (node (node (lf 872488965) (lf 3162419) (lf 882782497342259212) (lf 872488965)) (node (lf 100617059360903) (lf 864793393975787578) (lf 891820483057057848) (lf 100617059360903)) (node (lf 13893198023) (lf 1080958476085788716) (lf 13893198023) (lf 13893198023)) (node (lf 15906676909) (lf 1099000913752653832) (lf 15906676909) (lf 15906676909))) (node (node (lf 10537246859) (lf 3490139) (lf 97866467393556) (lf 10537246859)) (node (lf 8781505959233624260750) (lf 1135020366734786638) (lf 7969939303522319876164) (lf 8781505959233624260750)) (node (lf 135804250415315) (lf 9150449850652492824628) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528305913909) (lf 1044926379995160614) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10182836931262867980292) (lf 136352529055779) (lf 458788) (lf 10182836931262867980292)) (node (lf 855784546461073558) (lf 7084369458605781860368) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14832853149) (lf 102260219117626) (lf 14832853149) (lf 14832853149)) (node (lf 8389615675) (lf 945866978798223434) (lf 8389615675) (lf 8389615675))) (node (node (lf 121506572230805) (lf 107213927120940) (lf 1062940778772758566) (lf 121506572230805)) (node (lf 1630279) (lf 7896071240443822080028) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 1135043453861691464) (lf 16040911047) (lf 16040911047)) (node (lf 8658067553) (lf 8117333079141820743688) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 882786900221427845) (lf 3440961) (lf 9395699724) (lf 882786900221427845)) (node (lf 7046897701) (lf 1116999922454822970) (lf 1062960569982206008) (lf 7046897701)) (node (lf 50033483997203) (lf 810743596075876398) (lf 50033483997203) (lf 50033483997203)) (node (lf 16040943823) (lf 14966489108) (lf 16040943823) (lf 16040943823))) (node (node (lf 3154239499) (lf 3228003) (lf 120956211920916) (lf 3154239499)) (node (lf 131954281644176) (lf 981902379597906006) (lf 9002956972751445442630) (lf 131954281644176)) (node (lf 66526963769431) (lf 1080962874132299828) (lf 66526963769431) (lf 66526963769431)) (node (lf 1135043461982863540) (lf 122609103093816) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1237127) (lf 107212048072720) (lf 15570108452) (lf 1237127)) (node (lf 32439015923739) (lf 79171280240656) (lf 32439015923739) (lf 32439015923739)) (node (lf 12987084341976450662432) (lf 927847081992372288) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 70926889492573) (lf 1062968266563772504) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 778273) (lf 878307492130979886) (lf 8707836071577133973542) (lf 778273)) (node (lf 40136939708425) (lf 1080949679992766492) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584161865) (lf 1080983764853276756) (lf 7584161865) (lf 7584161865)) (node (lf 3187075) (lf 1044909887320424456) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1140924423) (lf 3375433) (lf 8560172032700990390284) (lf 1140924423)) (node (lf 129205167038635) (lf 981890282822516800) (lf 115461874925636) (lf 129205167038635)) (node (lf 48933972369477) (lf 95663954657326) (lf 48933972369477) (lf 48933972369477)) (node (lf 16175194345) (lf 122607492284452) (lf 16175194345) (lf 16175194345))) (node (node (lf 1224996691971784716) (lf 3506545) (lf 7969939277134040809492) (lf 1224996691971784716)) (node (lf 8929043885775664726162) (lf 138551552344160) (lf 8707908153360427843666) (lf 8929043885775664726162)) (node (lf 104576584825608357357961290) (lf 7084387493895012302902) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16577781975) (lf 14966931530) (lf 16577781975) (lf 16577781975))) (node (node (lf 972865490509791368) (lf 878304192388087836) (lf 1098989367538040868) (lf 972865490509791368)) (node (lf 516155) (lf 9298239956233342550032) (lf 516155) (lf 516155)) (node (lf 1990891) (lf 9298122889031309770816) (lf 1990891) (lf 1990891)) (node (lf 1153060609606910172) (lf 9002641686692668473352) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1826971) (lf 1116988376039227438) (lf 8117459198623085019178) (lf 1826971)) (node (lf 12175328519692063694914) (lf 7896017206044386557996) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7181262891) (lf 1135026961187078234) (lf 7181262891) (lf 7181262891)) (node (lf 3457297) (lf 8117450172732132589576) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597573) (lf 3326245) (lf 9003056017858387312648) (lf 1597573)) (node (lf 303139) (lf 927848737836482614) (lf 8117513246216660074546) (lf 303139)) (node (lf 1613965) (lf 9150449846254446313516) (lf 1613965) (lf 1613965)) (node (lf 139104396091627) (lf 14966390792) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13624500363) (lf 3391829) (lf 945837291111481364) (lf 13624500363)) (node (lf 1433647) (lf 13087014984) (lf 129757942218856) (lf 1433647)) (node (lf 102762974726248130400632852) (lf 8855256909476329340980) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846315731) (lf 127550328922148) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161191059) (lf 3539325) (lf 1098969576328445988) (lf 14161191059)) (node (lf 134152566751380) (lf 9150359758868735950864) (lf 134152566751380) (lf 134152566751380)) (node (lf 68725718605909) (lf 8043744286519220420662) (lf 68725718605909) (lf 68725718605909)) (node (lf 136905641238745) (lf 990899676335603775) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14698111115) (lf 810742494416699427) (lf 97867675353126) (lf 14698111115)) (node (lf 1630403) (lf 9150395794262824747036) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 117654187327560) (lf 15906676933) (lf 15906676933)) (node (lf 2056431) (lf 1098953083654012936) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1409392645) (lf 3359031) (lf 972854491231846412) (lf 1409392645)) (node (lf 819750800901554310) (lf 927843788759089210) (lf 1044942872669356088) (lf 819750800901554310)) (node (lf 13893165199) (lf 8855401020266358947884) (lf 13893165199) (lf 13893165199)) (node (lf 7584211051) (lf 882782499154460684) (lf 7584211051) (lf 7584211051))) (node (node (lf 10537279629) (lf 3277149) (lf 7969795161945964691476) (lf 10537279629)) (node (lf 12953444497) (lf 119859854393428) (lf 9002956971651933814852) (lf 12953444497)) (node (lf 135804116164807) (lf 981883680853655604) (lf 135804116164807) (lf 135804116164807)) (node (lf 112434528969722038816768052) (lf 1062972119015325738) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 83418980840616371454885892) (lf 878297594512916496) (lf 115454224302116) (lf 83418980840616371454885892)) (node (lf 9076653868811560468630) (lf 837748701971038224) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 927843784262795322) (lf 1826911) (lf 1826911)) (node (lf 8255135803) (lf 990902975072010314) (lf 8255135803) (lf 8255135803))) (node (node (lf 121506840682637) (lf 981891932693938220) (lf 115459861659686) (lf 121506840682637)) (node (lf 98531217785703672605851654) (lf 9150449837458353291292) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15503777959) (lf 1117005965339295822) (lf 15503777959) (lf 15503777959)) (node (lf 8658034753) (lf 7231925392399170682888) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4765048839) (lf 3547567) (lf 1062926485121597452) (lf 4765048839)) (node (lf 1333122668064718856) (lf 105564055601216) (lf 1062964968028782648) (lf 1333122668064718856)) (node (lf 102158438020456222141603906) (lf 7600878309163263246382) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16040714415) (lf 909808494965243924) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731956871) (lf 3539303) (lf 7453367392674450538516) (lf 9731956871)) (node (lf 63225878470707) (lf 1135024764781297750) (lf 9002983994349209714758) (lf 63225878470707)) (node (lf 66526426865737) (lf 8855401024664405458996) (lf 66526426865737) (lf 66526426865737)) (node (lf 2023543) (lf 118753631862840) (lf 2023543) (lf 2023543))) (node (node (lf 14429642899) (lf 107212048171024) (lf 945863679390810148) (lf 14429642899)) (node (lf 11585104751532957909018) (lf 927820694518611984) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 942187) (lf 8855365002464456196160) (lf 942187) (lf 942187)) (node (lf 14020102025499227619420) (lf 1062970465587028060) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 188431) (lf 95663149137955) (lf 11408965674) (lf 188431)) (node (lf 57730333745221) (lf 981870487116922908) (lf 57730333745221) (lf 57730333745221)) (node (lf 1117024664621465828) (lf 136347495694420) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3285391) (lf 108860778528776) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9731907719) (lf 3490121) (lf 8707754992490189996044) (lf 9731907719)) (node (lf 129204361715851) (lf 107215269396544) (lf 134153572876356) (lf 129204361715851)) (node (lf 64327672045651) (lf 7896134300734210031662) (lf 64327672045651) (lf 64327672045651)) (node (lf 16175177961) (lf 1564708) (lf 16175177961) (lf 16175177961))) (node (node (lf 9731956873) (lf 3342709) (lf 9002956945263654748180) (lf 9731956873)) (node (lf 31339638579237) (lf 1135043458626453624) (lf 9003002018643323879512) (lf 31339638579237)) (node (lf 121510733439179) (lf 7896071254737473241142) (lf 121510733439179) (lf 121510733439179)) (node (lf 66528440295481) (lf 14967046232) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 118757994430600) (lf 927831143905607708) (lf 1098993765584617508) (lf 118757994430600)) (node (lf 1564859) (lf 774704902646890524) (lf 1564859) (lf 1564859)) (node (lf 1990819) (lf 1080969471202164800) (lf 1990819) (lf 1990819)) (node (lf 1056887) (lf 7231790284410349322248) (lf 1056887) (lf 1056887))) (node (node (lf 1826959) (lf 878301994975412276) (lf 9003001993354556440618) (lf 1826959)) (node (lf 99740291233317385788735498) (lf 9150395803058917769260) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726059) (lf 1135043453861691488) (lf 15906726059) (lf 15906726059)) (node (lf 3227925) (lf 7453376393276635529224) (lf 3227925) (lf 3227925)))))) (node (node (node (node (node (lf 90117) (lf 3391773) (lf 8707754990291166740488) (lf 90117)) (node (lf 6509830173) (lf 963877534721294388) (lf 972875381952938034) (lf 6509830173)) (node (lf 14698504331) (lf 8855256905078282829868) (lf 14698504331) (lf 14698504331)) (node (lf 15772246187) (lf 666607518017028104) (lf 15772246187) (lf 15772246187))) (node (node (lf 2885787659) (lf 3260747) (lf 8560280119092047478796) (lf 2885787659)) (node (lf 8633913991695749628042) (lf 1135012667535654947) (lf 118761349382226) (lf 8633913991695749628042)) (node (lf 51133264076869) (lf 1116988373153251374) (lf 51133264076869) (lf 51133264076869)) (node (lf 2105585) (lf 108858027065380) (lf 2105585) (lf 2105585))) (node (node (lf 1187981) (lf 3473785) (lf 9003001981259928535060) (lf 1187981)) (node (lf 64324987412501) (lf 702640712344371216) (lf 64324987412501) (lf 64324987412501)) (node (lf 120410684874907) (lf 100061195862070) (lf 120410684874907) (lf 120410684874907)) (node (lf 113643749955258445950943320) (lf 15838576735) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 3959644179) (lf 981874339434151964) (lf 1044956066809085988) (lf 3959644179)) (node (lf 1441222253865320504) (lf 9150359765465805717532) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 7047258149) (lf 113255335444552) (lf 7047258149) (lf 7047258149)) (node (lf 1007711) (lf 765686706262540296) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1204363) (lf 3309867) (lf 7969660049559096819724) (lf 1204363)) (node (lf 1400995) (lf 100066497658934) (lf 13288128568) (lf 1400995)) (node (lf 14832672909) (lf 1080958476085690412) (lf 14832672909) (lf 14832672909)) (node (lf 139104396091621) (lf 1004413776705437704) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 24740957921293) (lf 3178841) (lf 6567788569145960087572) (lf 24740957921293)) (node (lf 11745452199) (lf 113262784577614) (lf 8117459212916736180292) (lf 11745452199)) (node (lf 65426915254295) (lf 864790089333997620) (lf 65426915254295) (lf 65426915254295)) (node (lf 68727597867123) (lf 12819152934) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14161436819) (lf 3539327) (lf 11945787428) (lf 14161436819)) (node (lf 31339772796951) (lf 783705505637187600) (lf 31339772796951) (lf 31339772796951)) (node (lf 68725987057693) (lf 864793387868880954) (lf 68725987057693) (lf 68725987057693)) (node (lf 1121531563521933528) (lf 909835982755938374) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 51129237020685) (lf 878304193461829676) (lf 11140530214) (lf 51129237020685)) (node (lf 11953940565910847266882) (lf 7896026204447548293148) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 7047274535) (lf 1117012562409111624) (lf 7047274535) (lf 7047274535)) (node (lf 2023615) (lf 8560036922513145774088) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4630814725) (lf 3440955) (lf 747674507715854348) (lf 4630814725)) (node (lf 3825524773) (lf 981886984287633466) (lf 972886377069330488) (lf 3825524773)) (node (lf 16174932113) (lf 1080958476085887020) (lf 16174932113) (lf 16174932113)) (node (lf 7449927759) (lf 1062926485121916940) (lf 7449927759) (lf 7449927759))) (node (node (lf 11611119757) (lf 3408225) (lf 972858889278521364) (lf 11611119757)) (node (lf 16174653585) (lf 131948912214051) (lf 8560280149878373056580) (lf 16174653585)) (node (lf 9076798002144061472918) (lf 927840485727911988) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664576181) (lf 778296) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12147990677) (lf 864770297587589136) (lf 134148203675684) (lf 12147990677)) (node (lf 66524816023607) (lf 7896071233846752313360) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827035) (lf 105558754000960) (lf 1827035) (lf 1827035)) (node (lf 16846315739) (lf 1004421478253002834) (lf 16846315739) (lf 16846315739))) (node (node (lf 990879889489084556) (lf 1135001675037114412) (lf 7305793449980110340134) (lf 990879889489084556)) (node (lf 1035945575865442498) (lf 1080949679992668188) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7584161895) (lf 1135020364117311566) (lf 7584161895) (lf 7584161895)) (node (lf 17249050865) (lf 8560090965708674318344) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 11208351879) (lf 3293509) (lf 120955675049996) (lf 11208351879)) (node (lf 58827831894059) (lf 105558753935395) (lf 1062970465587003448) (lf 58827831894059)) (node (lf 120410953375891) (lf 864786791604420654) (lf 120410953375891) (lf 120410953375891)) (node (lf 13577380161132323242088) (lf 1044916484390510612) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13892706439) (lf 3342701) (lf 8707745989688981749780) (lf 13892706439)) (node (lf 102816485367955) (lf 1117012567442522202) (lf 9002956974950468698186) (lf 102816485367955)) (node (lf 12691900407449987498056) (lf 9298140896832749518900) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 7986667575) (lf 129757338239032) (lf 7986667575) (lf 7986667575))) (node (node (lf 14563860629) (lf 774708756574732316) (lf 1098986069003108388) (lf 14563860629)) (node (lf 138001260044443) (lf 963849491537641488) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990885) (lf 105559559405632) (lf 1990885) (lf 1990885)) (node (lf 139105067245789) (lf 6272523563778688778248) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1319063) (lf 963877534318641198) (lf 118758665027626) (lf 1319063)) (node (lf 12101460469257547055112) (lf 9298275991627431346204) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 136355549880548) (lf 981902372954128470) (lf 136355549880548) (lf 136355549880548)) (node (lf 3178765) (lf 127552476479496) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 155659) (lf 3473695) (lf 8560235080896750436360) (lf 155659)) (node (lf 1319069) (lf 1135006070465912884) (lf 118759201898546) (lf 1319069)) (node (lf 1810635) (lf 864785691287486508) (lf 1810635) (lf 1810635)) (node (lf 68727060930661) (lf 747672311309844488) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10403029131) (lf 3440975) (lf 9003056020057410568204) (lf 10403029131)) (node (lf 59926403964941) (lf 113260637044808) (lf 120960775323736) (lf 59926403964941)) (node (lf 48933972254741) (lf 6863008549512073887796) (lf 48933972254741) (lf 48933972254741)) (node (lf 7718199347) (lf 115455096930340) (lf 7718199347) (lf 7718199347))) (node (node (lf 3422724115) (lf 3219847) (lf 91263223513124) (lf 3422724115)) (node (lf 64324987297813) (lf 9297861653864642740240) (lf 64324987297813) (lf 64324987297813)) (node (lf 9224371956933029675162) (lf 1135007169977581622) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 113643749955258445145505848) (lf 891820484734795844) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10537361555) (lf 107212853477404) (lf 1099005860212703268) (lf 10537361555)) (node (lf 140750441922720) (lf 6715425576528734748700) (lf 140750441922720) (lf 140750441922720)) (node (lf 7852564549) (lf 117653516222536) (lf 7852564549) (lf 7852564549)) (node (lf 115457138689183988937637950) (lf 882780298319003656) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1597587) (lf 3457327) (lf 801717702841630732) (lf 1597587)) (node (lf 1368103) (lf 1116999922186387510) (lf 15570108472) (lf 1368103)) (node (lf 12322848423038629232654) (lf 9150512896649229615148) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16175177901) (lf 990866691188293640) (lf 16175177901) (lf 16175177901))) (node (node (lf 9887652997286160605188) (lf 3391835) (lf 7748380189865518874644) (lf 9887652997286160605188)) (node (lf 16040452263) (lf 113262784675918) (lf 8117477227315245695044) (lf 16040452263)) (node (lf 103367511432038939215151126) (lf 8043645206227906461748) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727597867093) (lf 909818390569893926) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 46731190509587) (lf 117660831105059) (lf 972875381952888868) (lf 46731190509587)) (node (lf 93696104730989123407757334) (lf 8855247882485865283600) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12839492374438441861148) (lf 864793389479493690) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8389615731) (lf 990900776048754758) (lf 8389615731) (lf 8389615731))) (node (node (lf 10478164980977407000588) (lf 107213927022636) (lf 945847186716295206) (lf 10478164980977407000588)) (node (lf 11953940565910645915652) (lf 864776895194464284) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577798375) (lf 138546787385416) (lf 16577798375) (lf 16577798375)) (node (lf 2105473) (lf 7231889363602151653384) (lf 2105473) (lf 2105473)))) (node (node (node (lf 10000375941) (lf 3350935) (lf 93467883945996) (lf 10000375941)) (node (lf 7046897703) (lf 1080966176089964602) (lf 1098987168514752568) (lf 7046897703)) (node (lf 50033618231379) (lf 9298239971626505338924) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194343) (lf 81370236256276) (lf 16175194343) (lf 16175194343))) (node (node (lf 1140973575) (lf 3514795) (lf 1098959680723943444) (lf 1140973575)) (node (lf 131953073684624) (lf 136352529055828) (lf 9003074065242245660740) (lf 131953073684624)) (node (lf 48934106603593) (lf 963869282075836468) (lf 48934106603593) (lf 48934106603593)) (node (lf 139104664461493) (lf 108858027065400) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5838659603) (lf 89619861930000) (lf 14093533220) (lf 5838659603)) (node (lf 8120639541) (lf 9150449830861283524624) (lf 8120639541) (lf 8120639541)) (node (lf 12986944728738600517664) (lf 1080969471201968192) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 16846119099) (lf 1099000918718709842) (lf 16846119099) (lf 16846119099))) (node (node (lf 270359) (lf 837765199141748782) (lf 8560181054193896308774) (lf 270359)) (node (lf 8486466157489704943750) (lf 927827291588378652) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047258185) (lf 1117010363385823316) (lf 7047258185) (lf 7047258185)) (node (lf 17248952513) (lf 891787497708126216) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13356032135) (lf 3227975) (lf 7305793435686459179020) (lf 13356032135)) (node (lf 96218878664843) (lf 963875879145439267) (lf 1099008059235991608) (lf 96218878664843)) (node (lf 1089990970752647314) (lf 8855301942174068244526) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1657395039200706664) (lf 122606686879780) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 10035172900632860393480) (lf 3441009) (lf 8560181044298291658772) (lf 10035172900632860393480)) (node (lf 133603213598867) (lf 131954482479200) (lf 9002984000946279481426) (lf 133603213598867)) (node (lf 51133398278219) (lf 9150666023434607001652) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130743) (lf 13288333382) (lf 16712130743) (lf 16712130743))) (node (node (lf 14563844233) (lf 819744752848519196) (lf 1044943972181000228) (lf 14563844233)) (node (lf 1126004372998013082) (lf 1116971880478933008) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1990887) (lf 8043744292016778559552) (lf 1990887) (lf 1990887)) (node (lf 9445872513900345131228) (lf 7305541231908302716936) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1269911) (lf 107214061436974) (lf 7305793452179133595690) (lf 1269911)) (node (lf 1663051) (lf 810742495758942252) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 1135024762163822678) (lf 7315742763) (lf 7315742763)) (node (lf 3375377) (lf 7453367386077380771848) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1138821) (lf 3227941) (lf 8560280116893024223240) (lf 1138821)) (node (lf 1581217) (lf 864791194952532022) (lf 8560181060790966075442) (lf 1581217)) (node (lf 15906611403) (lf 8043645201829859950636) (lf 15906611403) (lf 15906611403)) (node (lf 13429788193594314407980) (lf 122604673761288) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 13624270987) (lf 3227987) (lf 9932406804) (lf 13624270987)) (node (lf 130303739125901) (lf 117660831105096) (lf 127558113624156) (lf 130303739125901)) (node (lf 64327672045589) (lf 7896026217641687826484) (lf 64327672045589) (lf 64327672045589)) (node (lf 16443662515) (lf 120952655151140) (lf 16443662515) (lf 16443662515))) (node (node (lf 10134659219) (lf 3441021) (lf 972868784883023908) (lf 10134659219)) (node (lf 12148162708) (lf 774698305577123856) (lf 12148162708) (lf 12148162708)) (node (lf 53332555817045) (lf 100062001266742) (lf 53332555817045) (lf 53332555817045)) (node (lf 136905775456473) (lf 1004418178778546244) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12550627475) (lf 1134996726765027356) (lf 7453250308979743342630) (lf 12550627475)) (node (lf 614467) (lf 8043591149838238384156) (lf 614467) (lf 614467)) (node (lf 16443580645) (lf 136347495596104) (lf 16443580645) (lf 16443580645)) (node (lf 2105567) (lf 990866690986508296) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1409359877) (lf 3309875) (lf 891789696731217932) (lf 1409359877)) (node (lf 127005875364007) (lf 878307492936286266) (lf 945863679390810168) (lf 127005875364007)) (node (lf 16040714443) (lf 1116987273641623596) (lf 16040714443) (lf 16040714443)) (node (lf 16980484269) (lf 666609717040283660) (lf 16980484269) (lf 16980484269))) (node (node (lf 11610988683) (lf 3539291) (lf 7231925398996240449556) (lf 11610988683)) (node (lf 12953444525) (lf 1135020368882270286) (lf 8117513256112264724548) (lf 12953444525)) (node (lf 119311441748119) (lf 9298023803242437673012) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727329169461) (lf 1062940778773078054) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10182981046450943836164) (lf 734172510832263184) (lf 107756703383588) (lf 10182981046450943836164)) (node (lf 1107989974220161190) (lf 819734303461523472) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 139103053766813) (lf 102261024423994) (lf 139103053766813) (lf 139103053766813)) (node (lf 8255332443) (lf 1004418179181199434) (lf 8255332443) (lf 8255332443))) (node (node (lf 121506572230797) (lf 963864889196724268) (lf 1098969576328593446) (lf 121506572230797)) (node (lf 47834058006599) (lf 8043645193033766928412) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911015) (lf 981897974504915022) (lf 16040911015) (lf 16040911015)) (node (lf 8658067521) (lf 8560054936911655288840) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1105927) (lf 3473729) (lf 891789696731381772) (lf 1105927)) (node (lf 7046733833) (lf 1135009371618508858) (lf 972892974139195448) (lf 7046733833)) (node (lf 63227623530515) (lf 810743596881182766) (lf 63227623530515) (lf 63227623530515)) (node (lf 16040943791) (lf 882786897200971796) (lf 16040943791) (lf 16040943791))) (node (node (lf 3154239495) (lf 3260771) (lf 127553281785876) (lf 3154239495)) (node (lf 1466419) (lf 117660831187030) (lf 8117540278809540624454) (lf 1466419)) (node (lf 66526426882121) (lf 1116991671688134708) (lf 66526426882121) (lf 66526426882121)) (node (lf 1117027414004498612) (lf 115455096930360) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1499287) (lf 963877532305375248) (lf 15838576676) (lf 1499287)) (node (lf 67623924949035) (lf 1080943082922901520) (lf 67623924949035) (lf 67623924949035)) (node (lf 843877) (lf 7896134310629814681664) (lf 843877) (lf 843877)) (node (lf 68727329366109) (lf 1062972122102333528) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 221207) (lf 107214061240366) (lf 9002983976757023670310) (lf 221207)) (node (lf 57730333745223) (lf 1116978477548601372) (lf 57730333745223) (lf 57730333745223)) (node (lf 8121032777) (lf 1117012562409111636) (lf 8121032777) (lf 8121032777)) (node (lf 3195139) (lf 1062924286098341896) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1140924421) (lf 3408201) (lf 8707745985290935238668) (lf 1140924421)) (node (lf 129204227498123) (lf 981890277923381312) (lf 118760409858116) (lf 129204227498123)) (node (lf 64327403610195) (lf 1116988373153153070) (lf 64327403610195) (lf 64327403610195)) (node (lf 16175194345) (lf 12818251812) (lf 16175194345) (lf 16175194345))) (node (node (lf 1224996691971784712) (lf 3539313) (lf 8117513229723985657876) (lf 1224996691971784712)) (node (lf 8929061900174174208146) (lf 1117024662070427760) (lf 9003056058540317540434) (lf 8929061900174174208146)) (node (lf 104575551798932480008470554) (lf 864791188845625398) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16577781943) (lf 14093639762) (lf 16577781943) (lf 16577781943))) (node (node (lf 118757994446996) (lf 864780749122306076) (lf 972892974139195428) (lf 118757994446996)) (node (lf 516151) (lf 9298275985030361579536) (lf 516151) (lf 516151)) (node (lf 1925315) (lf 981890278326222912) (lf 1925315) (lf 1925315)) (node (lf 1139548161054703836) (lf 666607514057605128) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1237135) (lf 1116999921649516590) (lf 8560181056392919564330) (lf 1237135)) (node (lf 12175256455500754599946) (lf 8043591158634331406380) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040960235) (lf 9150666044325327929434) (lf 16040960235) (lf 16040960235)) (node (lf 3490065) (lf 8560172030501967134728) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1138823) (lf 3424553) (lf 9003074032256896827400) (lf 1138823)) (node (lf 319523) (lf 107214598209590) (lf 8560235103986494619698) (lf 319523)) (node (lf 1941725) (lf 9298023798844391161900) (lf 1941725) (lf 1941725)) (node (lf 132507057873069) (lf 882780300131205128) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7453250302387237781643) (lf 3424597) (lf 972858889278357524) (lf 7453250302387237781643)) (node (lf 61026049810471) (lf 131954482479176) (lf 134155988795496) (lf 61026049810471)) (node (lf 102762974726248130400518164) (lf 9150404814656219037748) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16846315699) (lf 129749620613156) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013723795) (lf 3359103) (lf 93462246801444) (lf 12013723795)) (node (lf 134152566751380) (lf 6641611572038928285712) (lf 134152566751380) (lf 134152566751380)) (node (lf 51133398294557) (lf 981884780768084022) (lf 51133398294557) (lf 51133398294557)) (node (lf 141303956185305) (lf 990899676537126980) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14698373275) (lf 810742501865848876) (lf 7231925408891845099558) (lf 14698373275)) (node (lf 1663171) (lf 9297969746852769595420) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 1117010363385823304) (lf 16443547845) (lf 16443547845)) (node (lf 2056415) (lf 747672308692598792) (lf 2056415) (lf 2056415)))) (node (node (node (lf 2483134469) (lf 3424567) (lf 990868890009763852) (lf 2483134469)) (node (lf 1035927981531652258) (lf 927848738104918074) (lf 1062957271447273528) (lf 1035927981531652258)) (node (lf 16040714383) (lf 9150548925446248644652) (lf 16040714383) (lf 16040714383)) (node (lf 7584211047) (lf 909804096918732812) (lf 7584211047) (lf 7584211047))) (node (node (lf 11611021453) (lf 3293533) (lf 9932570644) (lf 11611021453)) (node (lf 16174817455) (lf 6443139107) (lf 8117540277710028996676) (lf 16174817455)) (node (lf 135804116164759) (lf 98962489540660) (lf 135804116164759) (lf 135804116164759)) (node (lf 112434676543674628493180980) (lf 14966734898) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10182981059645553156100) (lf 819744752043212816) (lf 118753161838628) (lf 10182981059645553156100)) (node (lf 35737953558581) (lf 8855274904083629555728) (lf 35737953558581) (lf 35737953558581)) (node (lf 794719) (lf 963872580610719802) (lf 794719) (lf 794719)) (node (lf 16980599027) (lf 1044946171204460618) (lf 16980599027) (lf 16980599027))) (node (node (lf 121506572181645) (lf 94568939520044) (lf 118758396592166) (lf 121506572181645)) (node (lf 98531217821732469624815622) (lf 9298023790048298139676) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266164902) (lf 963883576398102606) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 8657969249) (lf 7305712368694143107080) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 9597689991) (lf 3178821) (lf 107761535320076) (lf 9597689991)) (node (lf 1333122668064702472) (lf 105557948653632) (lf 1098993765584617528) (lf 1333122668064702472)) (node (lf 102157552558725185994768402) (lf 819750795330633774) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8855513644349823500462) (lf 945837291984273428) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11745239183) (lf 3178861) (lf 7748515297854340235284) (lf 11745239183)) (node (lf 92487031301390908245950482) (lf 1135024766928781398) (lf 8560280150977884684358) (lf 92487031301390908245950482)) (node (lf 66526963769417) (lf 9150548929844295155764) (lf 66526963769417) (lf 66526963769417)) (node (lf 8121147495) (lf 122610042732600) (lf 8121147495) (lf 8121147495))) (node (node (lf 12282159239) (lf 1080971122617221136) (lf 972885277557686308) (lf 12282159239)) (node (lf 11585104751532957843482) (lf 963849490866536464) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 942115) (lf 9150512907644345892928) (lf 942115) (lf 942115)) (node (lf 14020102025499227553884) (lf 1062977062656868447) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 778263) (lf 95668451049518) (lf 1062942977796014122) (lf 778263)) (node (lf 48933166948361) (lf 9298140883638609985564) (lf 48933166948361) (lf 48933166948361)) (node (lf 1117024664621465828) (lf 138546787385428) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3293443) (lf 111059801817096) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9731907717) (lf 3539273) (lf 9002902897670079692812) (lf 9731907717)) (node (lf 6862972516324592599178) (lf 1080969471201902627) (lf 118760544075846) (lf 6862972516324592599178)) (node (lf 51132995624981) (lf 8043708253324154880046) (lf 51132995624981) (lf 51132995624981)) (node (lf 17248952557) (lf 778276) (lf 17248952557) (lf 17248952557))) (node (node (lf 1187983) (lf 3252619) (lf 8117540251321749930004) (lf 1187983)) (node (lf 31339638579221) (lf 6346382602065745772560) (lf 8707908156658962727000) (lf 31339638579221)) (node (lf 138003542139091) (lf 8043645207327418089526) (lf 138003542139091) (lf 138003542139091)) (node (lf 66528306077785) (lf 14764728412) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1269787) (lf 927848736091652124) (lf 990910671452045348) (lf 1269787)) (node (lf 1564855) (lf 774704903452196892) (lf 1564855) (lf 1564855)) (node (lf 8929278100447367282850) (lf 1116998268757999680) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1056879) (lf 7305577260705321746440) (lf 1056879) (lf 1056879))) (node (node (lf 8191210140627507527822) (lf 837768497676632116) (lf 8707908131370195288106) (lf 8191210140627507527822)) (node (lf 14698537163) (lf 9297969755648862617644) (lf 14698537163) (lf 14698537163)) (node (lf 16040943819) (lf 9298276037806919712880) (lf 16040943819) (lf 16040943819)) (node (lf 3277077) (lf 7748524298456525225992) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 155653) (lf 3490077) (lf 9002902895471056437256) (lf 155653)) (node (lf 4362346513) (lf 107214464090164) (lf 990889780730855474) (lf 4362346513)) (node (lf 120410416439435) (lf 9150404810258172526636) (lf 120410416439435) (lf 120410416439435)) (node (lf 9224444023324234301610) (lf 105012487553032) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5033271307) (lf 3293515) (lf 8707854071681992327180) (lf 5033271307)) (node (lf 1417261) (lf 1135012670153392192) (lf 120960372670546) (lf 1417261)) (node (lf 64327672078421) (lf 1135002771931168814) (lf 64327672078421) (lf 64327672078421)) (node (lf 1990771) (lf 122608834625572) (lf 1990771) (lf 1990771))) (node (node (lf 1187977) (lf 3506553) (lf 9003056024455457079316) (lf 1187977)) (node (lf 31339638464533) (lf 8043483056850111528976) (lf 31339638464533) (lf 31339638464533)) (node (lf 138003407790235) (lf 100062001168438) (lf 138003407790235) (lf 138003407790235)) (node (lf 113643749955258445950943288) (lf 15839518828) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 6107127827) (lf 981891931620196380) (lf 1062970465587003428) (lf 6107127827)) (node (lf 11806492703664705568800) (lf 9297933718055750565916) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852630117) (lf 113256140750920) (lf 7852630117) (lf 7852630117)) (node (lf 974959) (lf 801715503818375176) (lf 974959) (lf 974959)))) (node (node (node (lf 1335435) (lf 3326251) (lf 8117234002149041668108) (lf 1335435)) (node (lf 1466531) (lf 107214598307894) (lf 14093533240) (lf 1466531)) (node (lf 1062970471896088716) (lf 1116987273641525292) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 132507057823917) (lf 945830694914506760) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9887652990688889487364) (lf 3211609) (lf 747678905762365460) (lf 9887652990688889487364)) (node (lf 11745452175) (lf 963883583041880142) (lf 8560181070686570725444) (lf 11745452175)) (node (lf 65426781003847) (lf 7600923348458071916596) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528306159701) (lf 14966636582) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 7748434236364146507923) (lf 89619861889040) (lf 882803388063301668) (lf 7748434236364146507923)) (node (lf 30239992635415) (lf 7084360451406527102992) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725718556701) (lf 864793388674187322) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153058410315186392) (lf 1004413780866187334) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 10477894764999764770828) (lf 864785697394393132) (lf 882796790993584166) (lf 10477894764999764770828)) (node (lf 11953868501719538221060) (lf 819740900531290140) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 6912794663) (lf 1135026961187029064) (lf 6912794663) (lf 6912794663)) (node (lf 1958079) (lf 8707610875103090622472) (lf 1958079) (lf 1958079)))) (node (node (node (lf 9463472261) (lf 3473723) (lf 91268860657676) (lf 9463472261)) (node (lf 2617548809) (lf 981891933633462330) (lf 990900775847247928) (lf 2617548809)) (node (lf 1974417) (lf 1116987273641721900) (lf 1974417) (lf 1974417)) (node (lf 7449927727) (lf 81370236092436) (lf 7449927727) (lf 7449927727))) (node (node (lf 6346382602072256233604) (lf 3440993) (lf 990873288056438804) (lf 6346382602072256233604)) (node (lf 16174817425) (lf 131952334995540) (lf 9003002007648207601732) (lf 16174817425)) (node (lf 9076798001593970114710) (lf 8855364995867386429492) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104933028069) (lf 1826872) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12147925125) (lf 864780748316999696) (lf 13153894436) (lf 12147925125)) (node (lf 8120639543) (lf 8043645186436697161744) (lf 8120639543) (lf 8120639543)) (node (lf 1827031) (lf 963875879145504832) (lf 1827031) (lf 1827031)) (node (lf 16846315707) (lf 990907373118521426) (lf 16846315707) (lf 16846315707))) (node (node (lf 990878240020267148) (lf 810743601377476654) (lf 7748515307749944885286) (lf 990878240020267148)) (node (lf 963883583311200390) (lf 1116978477548503068) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 66527500755017) (lf 981902372551442516) (lf 66527500755017) (lf 66527500755017)) (node (lf 17249050817) (lf 9002812823478508863496) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13355835527) (lf 3342661) (lf 127552744914956) (lf 13355835527)) (node (lf 90068884478223274941366282) (lf 105564055699520) (lf 1098999263142838328) (lf 90068884478223274941366282)) (node (lf 1089990970954113218) (lf 7896071250339426730030) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1657386792662171752) (lf 1062930883168428052) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 13892968591) (lf 3285391) (lf 9002893894868871446548) (lf 13892968591)) (node (lf 133603213615283) (lf 1135026963804553306) (lf 8560280153176907939914) (lf 133603213615283)) (node (lf 16711885015) (lf 1080962874132398132) (lf 16711885015) (lf 16711885015)) (node (lf 16712130803) (lf 134155384815672) (lf 16712130803) (lf 16712130803))) (node (node (lf 14563860617) (lf 878296495806578716) (lf 945864778902454308) (lf 14563860617)) (node (lf 855786745484361882) (lf 981863890047156240) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1876163) (lf 1080969471202066496) (lf 1876163) (lf 1876163)) (node (lf 141304224719085) (lf 630578718380752904) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1319055) (lf 981880387217866798) (lf 120957688315946) (lf 1319055)) (node (lf 12101532526851584983048) (lf 7084333445201925619756) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1925227) (lf 9298140915524447191126) (lf 1925227) (lf 1925227)) (node (lf 3244301) (lf 129751499767816) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 286739) (lf 3490079) (lf 9002956938666584981512) (lf 286739)) (node (lf 10805813393) (lf 1135014320561684532) (lf 120958225186866) (lf 10805813393)) (node (lf 1941707) (lf 7600923344060025405484) (lf 1941707) (lf 1941707)) (node (lf 68727060930605) (lf 1004393985495842824) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11476770955) (lf 3457359) (lf 747678904554389524) (lf 11476770955)) (node (lf 59926403915789) (lf 113262784528456) (lf 127557845188696) (lf 59926403915789)) (node (lf 64327403610133) (lf 7084369478396991160372) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577896691) (lf 122609640030244) (lf 16577896691) (lf 16577896691))) (node (node (lf 5570207763) (lf 3375485) (lf 11140382756) (lf 5570207763)) (node (lf 11363716797751741530148) (lf 6641602564839673528336) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 9224371956933029609626) (lf 927841585239539766) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 113643749955257345633878072) (lf 909834883244310596) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10537361547) (lf 1080953531236483100) (lf 1099008059235991588) (lf 10537361547)) (node (lf 1597507) (lf 7084360458003596869660) (lf 1597507) (lf 1597507)) (node (lf 7852564517) (lf 119852807913544) (lf 7852564517) (lf 7852564517)) (node (lf 2105595) (lf 891787497707962376) (lf 2105595) (lf 2105595)))) (node (node (node (lf 7158066364012550996100) (lf 3506479) (lf 76969572335628) (lf 7158066364012550996100)) (node (lf 3691372583) (lf 1135007172595253302) (lf 15838576696) (lf 3691372583)) (node (lf 12322920488879339945998) (lf 981879282807242796) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16980484325) (lf 1044909887320743944) (lf 16980484325) (lf 16980484325))) (node (node (lf 95117487743115) (lf 3440987) (lf 8560036929110215540756) (lf 95117487743115)) (node (lf 96218744414351) (lf 1080977173353726030) (lf 8707773037675025088580) (lf 96218744414351)) (node (lf 103367511432038939215052822) (lf 864790090944610356) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727597867061) (lf 972868785353195558) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 29139004465157) (lf 119859854393379) (lf 990889780730806308) (lf 29139004465157)) (node (lf 100617327796375) (lf 9150395787665754980368) (lf 100617327796375) (lf 100617327796375)) (node (lf 12839492372788973043740) (lf 8855301948771138011194) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8389615723) (lf 1044943972181205062) (lf 8389615723) (lf 8389615723))) (node (node (lf 10478164982626875768844) (lf 927836092177694764) (lf 972868784883171366) (lf 10478164982626875768844)) (node (lf 15369543813) (lf 7600923335263932383260) (lf 15369543813) (lf 15369543813)) (node (lf 15638257863) (lf 1117024657037197384) (lf 15638257863) (lf 15638257863)) (node (lf 8658067577) (lf 7305676339897124077576) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13221601413) (lf 3375425) (lf 8117333081340843999244) (lf 13221601413)) (node (lf 7046750217) (lf 1080971125435793466) (lf 990902974870536248) (lf 7046750217)) (node (lf 47834460741651) (lf 9298276000423524368428) (lf 47834460741651) (lf 47834460741651)) (node (lf 16175194319) (lf 122605479067668) (lf 16175194319) (lf 16175194319))) (node (node (lf 3154255887) (lf 3539297) (lf 107762072190996) (lf 3154255887)) (node (lf 1080969475363537040) (lf 138549404860500) (lf 7969939304621831503942) (lf 1080969475363537040)) (node (lf 66526426882133) (lf 981883680853753908) (lf 66526426882133) (lf 66526426882133)) (node (lf 1135043461982863588) (lf 122608834625592) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5838921751) (lf 107212047974416) (lf 14496235556) (lf 5838921751)) (node (lf 8120705081) (lf 9298023783451228373008) (lf 8120705081) (lf 8120705081)) (node (lf 106390194929471084095537184) (lf 1116998268757803072) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 9298289549712696230074) (lf 990910671653404760) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 270351) (lf 878304193596047406) (lf 9002956955159259398182) (lf 270351)) (node (lf 48933166964805) (lf 981870486714220572) (lf 48933166964805) (lf 48933166964805)) (node (lf 66528037642313) (lf 1135024762163740756) (lf 66528037642313) (lf 66528037642313)) (node (lf 1157563659344281792) (lf 945830694041878536) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 7305658333200028598407) (lf 3260743) (lf 7969876222341210996748) (lf 7305658333200028598407)) (node (lf 129204361732267) (lf 963877535526600768) (lf 108864805060676) (lf 129204361732267)) (node (lf 8929206034056095482002) (lf 9298023799943902789678) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 132507192107241) (lf 93464864047140) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10035172900632860393480) (lf 3457393) (lf 9002902902068126203924) (lf 10035172900632860393480)) (node (lf 6863008549520194945170) (lf 136352529055840) (lf 8560280157574954451026) (lf 6863008549520194945170)) (node (lf 67626072694859) (lf 9298239976024551850036) (lf 67626072694859) (lf 67626072694859)) (node (lf 16577880279) (lf 14966898758) (lf 16577880279) (lf 16577880279))) (node (node (lf 14563942537) (lf 878301993364799516) (lf 1098987168514752548) (lf 14563942537)) (node (lf 9224227823600260169882) (lf 1134986279256850448) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892547) (lf 963875879816708160) (lf 1892547) (lf 1892547)) (node (lf 1153060609606975724) (lf 8117197971152999383048) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1269903) (lf 1080959579020197934) (lf 8117450191423830261802) (lf 1269903)) (node (lf 58829979639883) (lf 7600869300864496861228) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449960523) (lf 1080983764853325914) (lf 7449960523) (lf 7449960523)) (node (lf 3408145) (lf 7748515291257270468616) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1204357) (lf 3260709) (lf 9003001974662858768392) (lf 1204357)) (node (lf 12953329809) (lf 878307492667850806) (lf 9002902918560800620594) (lf 12953329809)) (node (lf 1810629) (lf 864785692898099244) (lf 1810629) (lf 1810629)) (node (lf 13429788191944845590572) (lf 12818907144) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 11476885643) (lf 3277139) (lf 882786895388770324) (lf 11476885643)) (node (lf 15906218125) (lf 119859854393416) (lf 129757136912476) (lf 15906218125)) (node (lf 64327135043605) (lf 8043600170231632674868) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880275) (lf 122610311200804) (lf 16577880275) (lf 16577880275))) (node (node (lf 10403094675) (lf 3473789) (lf 990883183660941348) (lf 10403094675)) (node (lf 16376045746) (lf 774698307187736592) (lf 16376045746) (lf 16376045746)) (node (lf 68725987057755) (lf 1080963973643927606) (lf 68725987057755) (lf 68725987057755)) (node (lf 141303956283625) (lf 972885278027612228) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14698111123) (lf 1135014318951071772) (lf 8560054953404329705510) (lf 14698111123)) (node (lf 680003) (lf 810733701276532764) (lf 680003) (lf 680003)) (node (lf 15638241477) (lf 138546787287112) (lf 15638241477) (lf 15638241477)) (node (lf 2105535) (lf 1044909887320260616) (lf 2105535) (lf 2105535)))) (node (node (node (lf 2483101701) (lf 3326259) (lf 909804095509135372) (lf 2483101701)) (node (lf 127005338427527) (lf 102265520717882) (lf 972885277557686328) (lf 127005338427527)) (node (lf 13893197967) (lf 1135001672419541036) (lf 13893197967) (lf 13893197967)) (node (lf 9298240007368016167084) (lf 76972189581324) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 95117487743109) (lf 3178845) (lf 7305712375291212873748) (lf 95117487743109)) (node (lf 11745468561) (lf 117660831105108) (lf 8560235113882099269700) (lf 11745468561)) (node (lf 135804250415303) (lf 98961684234292) (lf 135804250415303) (lf 135804250415303)) (node (lf 112434676557187077582389332) (lf 122606955462698) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10182981059645553156114) (lf 878287698908119056) (lf 108856349229092) (lf 10182981059645553156114)) (node (lf 1107989974220161174) (lf 9150404794865009737744) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16980353181) (lf 1080966172667084858) (lf 16980353181) (lf 16980353181)) (node (lf 8255332411) (lf 972888576562495562) (lf 8255332411) (lf 8255332411))) (node (node (lf 88521223348365) (lf 963877534184423468) (lf 107763280150566) (lf 88521223348365)) (node (lf 98531217821735768226848834) (lf 864776896805077020) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16577781959) (lf 113256140800078) (lf 16577781959) (lf 16577781959)) (node (lf 8658034801) (lf 9002776794681489833992) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2617319431) (lf 3506497) (lf 945832893065134092) (lf 2617319431)) (node (lf 7046897673) (lf 1135014320964337722) (lf 990907372917112888) (lf 7046897673)) (node (lf 50033618214931) (lf 8855247898978539700270) (lf 50033618214931) (lf 50033618214931)) (node (lf 16040911055) (lf 1004410478975811604) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301985295) (lf 3309923) (lf 134150351650836) (lf 5301985295)) (node (lf 32439284441139) (lf 1080981571400237142) (lf 8560262136579375169606) (lf 32439284441139)) (node (lf 53332287332425) (lf 1135006070466052148) (lf 53332287332425) (lf 53332287332425)) (node (lf 1135041812513980596) (lf 122609640030264) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1761431) (lf 981891930814890000) (lf 16375513124) (lf 1761431)) (node (lf 11584834533905444192282) (lf 1116971880478736400) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 876645) (lf 8043708263219759530048) (lf 876645) (lf 876645)) (node (lf 114852675792889672658419804) (lf 1099000919121363032) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 221199) (lf 927837191689322542) (lf 8560280133385698639910) (lf 221199)) (node (lf 48933166964745) (lf 1134992876326518812) (lf 48933166964745) (lf 48933166964745)) (node (lf 136905372803303) (lf 1135026961187029076) (lf 136905372803303) (lf 136905372803303)) (node (lf 3219847) (lf 1098953083654176776) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4899086345) (lf 3424585) (lf 7969885229540465754124) (lf 4899086345)) (node (lf 102816082649227) (lf 981891934036115520) (lf 120959433146436) (lf 102816082649227)) (node (lf 48933972369429) (lf 1135002771931070510) (lf 48933972369429) (lf 48933972369429)) (node (lf 1974511) (lf 6375800868) (lf 1974511) (lf 1974511))) (node (node (lf 1224996691971768328) (lf 3277173) (lf 8560235087493820203028) (lf 1224996691971768328)) (node (lf 8929061901273685835922) (lf 1135039058432458864) (lf 8560280160873489334360) (lf 8929061901273685835922)) (node (lf 104576584825608357357961242) (lf 7600923349557583544374) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577650871) (lf 14966997074) (lf 16577650871) (lf 16577650871))) (node (node (lf 118757323341960) (lf 878307490923020316) (lf 990907372917112868) (lf 118757323341960)) (node (lf 516143) (lf 6641602571436743295004) (lf 516143) (lf 516143)) (node (lf 1925283) (lf 8855419045659984740416) (lf 1925283) (lf 1925283)) (node (lf 1153060609204256988) (lf 6567707497755597504520) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1564823) (lf 1135002774548742190) (lf 8560199070791429079082) (lf 1564823)) (node (lf 12175328513094792527882) (lf 810742497369554988) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846266603) (lf 1117024657037197408) (lf 16846266603) (lf 16846266603)) (node (lf 3522833) (lf 8707745983091911983112) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1204359) (lf 3457321) (lf 666609713080860684) (lf 1204359)) (node (lf 352291) (lf 963877534855512118) (lf 8117540267814424346674) (lf 352291)) (node (lf 1810573) (lf 94563637723180) (lf 1810573) (lf 1810573)) (node (lf 16980484331) (lf 1004410478170505224) (lf 16980484331) (lf 16980484331))) (node (node (lf 1155085) (lf 3359063) (lf 990873288056274964) (lf 1155085)) (node (lf 61026049810447) (lf 136352529055816) (lf 134156257230956) (lf 61026049810447)) (node (lf 1761367) (lf 7084387492795500675124) (lf 1761367) (lf 1761367)) (node (lf 16309182643) (lf 129757338239012) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161207443) (lf 3383707) (lf 11408850980) (lf 14161207443)) (node (lf 16376045716) (lf 6715398548333900709904) (lf 16376045716) (lf 16376045716)) (node (lf 68725718605853) (lf 1080963973644025910) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445854497302812360920) (lf 1044942872669577284) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 8043618171440365453450) (lf 810742495423397932) (lf 7748434242956652068902) (lf 8043618171440365453450)) (node (lf 1728707) (lf 7084369465202851627036) (lf 1728707) (lf 1728707)) (node (lf 1099008067021611204) (lf 1135024762163740744) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 2056383) (lf 91268592222216) (lf 2056383) (lf 2056383)))) (node (node (node (lf 4630618117) (lf 3522871) (lf 1044912086343516172) (lf 4630618117)) (node (lf 1035923583015338118) (lf 102265520816186) (lf 1098986069003108408) (lf 1035923583015338118)) (node (lf 8781650092016033906830) (lf 981879283209945132) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211023) (lf 972854491702034444) (lf 7584211023) (lf 7584211023))) (node (node (lf 95118293049477) (lf 3342685) (lf 882786895388934164) (lf 95118293049477)) (node (lf 16174669969) (lf 10939531348) (lf 8560262135479863541828) (lf 16174669969)) (node (lf 9076798002144061571270) (lf 1080962874132201524) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 112434676557187076642734132) (lf 882803389875388466) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10537312403) (lf 878301992559493136) (lf 120952453529636) (lf 10537312403)) (node (lf 3825655861) (lf 864770298124697616) (lf 3825655861) (lf 3825655861)) (node (lf 778331) (lf 102261024522298) (lf 778331) (lf 778331)) (node (lf 16980599019) (lf 1062960569982378058) (lf 16980599019) (lf 16980599019))) (node (node (lf 720662262378037388) (lf 107213927219244) (lf 120957419880486) (lf 720662262378037388)) (node (lf 98531217821735768159698950) (lf 85767544700956) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1908841) (lf 981897974907617358) (lf 1908841) (lf 1908841)) (node (lf 8657969217) (lf 7748434226463977652232) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 10134560903) (lf 3195205) (lf 108861046964236) (lf 10134560903)) (node (lf 1400875) (lf 107215269199936) (lf 990910671452045368) (lf 1400875)) (node (lf 102158438002440724053245970) (lf 7600896323561772761134) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1974385) (lf 1004418175557320724) (lf 1974385) (lf 1974385))) (node (node (lf 11745222795) (lf 3244397) (lf 7969876226739257507860) (lf 11745222795)) (node (lf 102816619602099) (lf 119857706958938) (lf 9003002008747719229510) (lf 102816619602099)) (node (lf 103972048137830297584173128) (lf 9298122882434240004148) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 8121147479) (lf 120952655151160) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429642887) (lf 1116999919636250640) (lf 990899676335603748) (lf 14429642887)) (node (lf 102816351084699) (lf 79171280338960) (lf 102816351084699) (lf 102816351084699)) (node (lf 106994141370981130044981282) (lf 9298086860234290741312) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14020088513050675347548) (lf 5460866824533992112136) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 778255) (lf 95663149309998) (lf 1098971775351849002) (lf 778255)) (node (lf 57729259970569) (lf 1080949679992864796) (lf 57729259970569) (lf 57729259970569)) (node (lf 131957033582820) (lf 1117024657037197396) (lf 131957033582820) (lf 131957033582820)) (node (lf 3318163) (lf 115457848393736) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79174032212100) (lf 3162443) (lf 8117513225325939146764) (lf 79174032212100)) (node (lf 8633913991695816810658) (lf 1080969474624847936) (lf 120959567364166) (lf 8633913991695816810658)) (node (lf 64327135158341) (lf 927837187193028654) (lf 64327135158341) (lf 64327135158341)) (node (lf 1974509) (lf 1826852) (lf 1974509) (lf 1974509))) (node (node (lf 9731940489) (lf 3375481) (lf 8707836061681529323540) (lf 9731940489)) (node (lf 64325255864371) (lf 6641530507245635469328) (lf 9003056064037875679324) (lf 64325255864371)) (node (lf 121510733439131) (lf 864791190456238134) (lf 121510733439131) (lf 121510733439131)) (node (lf 66528306077753) (lf 14967079004) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1946378259) (lf 89620667334684) (lf 1044953867785797668) (lf 1946378259)) (node (lf 1564847) (lf 8043555121041219354652) (lf 1564847) (lf 1564847)) (node (lf 7315726437) (lf 1135012667535917120) (lf 7315726437) (lf 7315726437)) (node (lf 1056863) (lf 7748299118475156291592) (lf 1056863) (lf 1056863))) (node (node (lf 1318945) (lf 878307492533633076) (lf 11945836594) (lf 1318945)) (node (lf 15772278987) (lf 7084369473998944649260) (lf 15772278987) (lf 15772278987)) (node (lf 16040943787) (lf 14965792804) (lf 16040943787) (lf 16040943787)) (node (lf 3293461) (lf 7969885227341442498568) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 90119) (lf 3522845) (lf 8560199052099731406856) (lf 90119)) (node (lf 6509830161) (lf 1135006070465789987) (lf 1044932977064607794) (lf 6509830161)) (node (lf 8634058124478159274122) (lf 837764093523214380) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1941613) (lf 74773166325768) (lf 1941613) (lf 1941613))) (node (node (lf 5033517067) (lf 3342667) (lf 9003001976861882023948) (lf 5033517067)) (node (lf 24741897609229) (lf 1135012667535679552) (lf 127557442535506) (lf 24741897609229)) (node (lf 51133264076821) (lf 1080959575597514798) (lf 51133264076821) (lf 51133264076821)) (node (lf 7852679251) (lf 111057050353700) (lf 7852679251) (lf 7852679251))) (node (node (lf 1204243) (lf 3539321) (lf 765703198936973348) (lf 1204243)) (node (lf 64325255864357) (lf 702640713149677584) (lf 64325255864357) (lf 64325255864357)) (node (lf 9224371956933029675210) (lf 1080963973643829302) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 113643749955258445950812216) (lf 16375513183) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 6107127819) (lf 85768349704220) (lf 1098999263142838308) (lf 6107127819)) (node (lf 1441222253865320480) (lf 6641611578635998052380) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7315693637) (lf 1117005965339246664) (lf 7315693637) (lf 7315693637)) (node (lf 974943) (lf 74770549080072) (lf 974943) (lf 974943)))) (node (node (node (lf 1597579) (lf 3359023) (lf 8707529812508821061644) (lf 1597579)) (node (lf 3557138469) (lf 1080963977066709046) (lf 14496235576) (lf 3557138469)) (node (lf 1695823) (lf 1135001672419442732) (lf 1695823) (lf 1695823)) (node (lf 16980517101) (lf 1004418174752014344) (lf 16980517101) (lf 16980517101))) (node (node (lf 9887652997286160605194) (lf 3277145) (lf 91269397528596) (lf 9887652997286160605194)) (node (lf 16040452267) (lf 981897981551394894) (lf 8707755023276515573828) (lf 16040452267)) (node (lf 103367511432038939215151174) (lf 864790090139303988) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 68727329415253) (lf 882796792805621798) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1220629) (lf 105564055560256) (lf 891810587452260388) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 810727103401459728) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12839492374438441861204) (lf 7896071256936496496698) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1153058410180968664) (lf 945864779774967878) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 10478164982626875818004) (lf 878307491996762156) (lf 891803990382542886) (lf 10478164982626875818004)) (node (lf 11953940559313576148996) (lf 9150404801462079504412) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108203214782563847118569510) (lf 131948912312392) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 1827007) (lf 9002758780282980319240) (lf 1827007) (lf 1827007)))) (node (node (node (lf 10000343173) (lf 3506491) (lf 8560036924712169029644) (lf 10000343173)) (node (lf 7046750245) (lf 102265520914490) (lf 1044943972181000248) (lf 7046750245)) (node (lf 16107815056) (lf 1135001672419639340) (lf 16107815056) (lf 16107815056)) (node (lf 7449731119) (lf 122605478903828) (lf 7449731119) (lf 7449731119))) (node (node (lf 1171471) (lf 3473761) (lf 1044916484390191124) (lf 1171471)) (node (lf 105564794618000) (lf 131948912214083) (lf 8707908145663846449220) (lf 105564794618000)) (node (lf 1777753) (lf 9150512901047276126260) (lf 1777753) (lf 1777753)) (node (lf 139104933028021) (lf 107758515421240) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 810733704834072708) (lf 864770297789153296) (lf 13288128548) (lf 810733704834072708)) (node (lf 4362543157) (lf 864770299735310352) (lf 4362543157) (lf 4362543157)) (node (lf 1827023) (lf 981890277923422272) (lf 1827023) (lf 1827023)) (node (lf 16846250203) (lf 1044950569250971730) (lf 16846250203) (lf 16846250203))) (node (node (lf 990879889489035404) (lf 819750800632234030) (lf 8560172046994641551398) (lf 990879889489035404)) (node (lf 1035941177349128326) (lf 1134992876326420508) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66528037642341) (lf 117654187327572) (lf 66528037642341) (lf 66528037642341)) (node (lf 17249018097) (lf 9127264264) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 11208417415) (lf 3162439) (lf 129751768203276) (lf 11208417415)) (node (lf 90068884532266470469812234) (lf 105558753960000) (lf 1062977062656868408) (lf 90068884532266470469812234)) (node (lf 981902380672499858) (lf 8043645202929371578414) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1657395039200723052) (lf 1099000914557960212) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 7600842263877932630150) (lf 3375473) (lf 7748524305053594992660) (lf 7600842263877932630150)) (node (lf 102816619585683) (lf 1135026965952036954) (lf 8117540285406610391122) (lf 102816619585683)) (node (lf 16644776150) (lf 1116991671688233012) (lf 16644776150) (lf 16644776150)) (node (lf 16712130791) (lf 13154115652) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805747849) (lf 783715955829489692) (lf 972886377069330468) (lf 10805747849)) (node (lf 1126004372998078634) (lf 9298140877041540218896) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1876131) (lf 1116998268757901376) (lf 1876131) (lf 1876131)) (node (lf 141304224719069) (lf 76974940848136) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1564833) (lf 981891932828155950) (lf 127554758180906) (lf 1564833)) (node (lf 12101532535098123534344) (lf 6715425585324827770924) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 8255283307) (lf 1080981565830070358) (lf 8255283307) (lf 8255283307)) (node (lf 3293453) (lf 134149546344456) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522847) (lf 8117540244724680163336) (lf 77978150488493595035746308)) (node (lf 12953329821) (lf 837769597188259894) (lf 134152364916786) (lf 12953329821)) (node (lf 1663117) (lf 864785692092792876) (lf 1663117) (lf 1663117)) (node (lf 110016824881924623630630956) (lf 105012487716872) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13624254603) (lf 3490127) (lf 801722100888141844) (lf 13624254603)) (node (lf 11611234445) (lf 10939433032) (lf 129756868477016) (lf 11611234445)) (node (lf 64327672045637) (lf 7600878312461798129716) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846332147) (lf 118753631862820) (lf 16846332147) (lf 16846332147))) (node (node (lf 5570256915) (lf 3391869) (lf 882796790993436708) (lf 5570256915)) (node (lf 11363716797751741530132) (lf 6715389541134645952528) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 9224371956382669815962) (lf 9150512902146787754038) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905775554793) (lf 1004413780731969604) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12550643867) (lf 1080971123422527516) (lf 765703199876530214) (lf 12550643867)) (node (lf 565315) (lf 810733699665920028) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 6443139144) (lf 6778560549) (lf 6778560549)) (node (lf 2105591) (lf 945830694041714696) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1089541) (lf 3522863) (lf 9395535884) (lf 1089541)) (node (lf 56628540137479) (lf 1135014320695902262) (lf 16375513144) (lf 56628540137479)) (node (lf 12322920488879339913230) (lf 94564443127852) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104127590573) (lf 1062924286098661384) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 95118293049483) (lf 3473755) (lf 9002758786880050085908) (lf 95118293049483)) (node (lf 131403384938639) (lf 1117005970372755534) (lf 9002920942854914785348) (lf 131403384938639)) (node (lf 119311441748167) (lf 8855301945472603127860) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528306045013) (lf 990883183862710310) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 46732801187861) (lf 10939531331) (lf 1044932977064558628) (lf 46732801187861)) (node (lf 135801968418983) (lf 9297969740255699828752) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980353243) (lf 9298023806540972556346) (lf 16980353243) (lf 16980353243)) (node (lf 8389615707) (lf 1062958370959122502) (lf 8389615707) (lf 8389615707))) (node (node (lf 86322065875085) (lf 94568939421740) (lf 990883183661088806) (lf 86322065875085)) (node (lf 125357547602052) (lf 864776895999770652) (lf 125357547602052) (lf 125357547602052)) (node (lf 15638257831) (lf 1135039055815114824) (lf 15638257831) (lf 15638257831)) (node (lf 8658067569) (lf 7453250292487068925960) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13221666949) (lf 3408193) (lf 97865930522636) (lf 13221666949)) (node (lf 3825508361) (lf 1116994973108994106) (lf 1044946171204288568) (lf 3825508361)) (node (lf 63228026200147) (lf 7084360467899201519662) (lf 63228026200147) (lf 63228026200147)) (node (lf 16175194287) (lf 9932890132) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301739535) (lf 3162467) (lf 118757188632596) (lf 5301739535)) (node (lf 131954281660560) (lf 138551552344148) (lf 8117513257211776352326) (lf 131954281660560)) (node (lf 53332287348809) (lf 98962489638964) (lf 53332287348809) (lf 53332287348809)) (node (lf 9298276040563618513076) (lf 111057050353720) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1237139) (lf 927848735286345744) (lf 14764703780) (lf 1237139)) (node (lf 1531963) (lf 79170474934288) (lf 1531963) (lf 1531963)) (node (lf 12987084341976450695200) (lf 1135012667535720512) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2072701) (lf 1044953867785855064) (lf 2072701) (lf 2072701))) (node (node (lf 516129) (lf 864786796906020910) (lf 8560262118987189125158) (lf 516129)) (node (lf 57729259987013) (lf 85768350105628) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121098345) (lf 119853210615892) (lf 8121098345) (lf 8121098345)) (node (lf 3162371) (lf 972852292208754696) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1122313) (lf 3293511) (lf 8117450174931155845132) (lf 1122313)) (node (lf 102815948431499) (lf 981890277923356707) (lf 111063828348996) (lf 102815948431499)) (node (lf 51133264076883) (lf 95663149350958) (lf 51133264076883) (lf 51133264076883)) (node (lf 16175194349) (lf 122606955348004) (lf 16175194349) (lf 16175194349))) (node (node (lf 1224988445433233416) (lf 3482023) (lf 9002920916466635718676) (lf 1224988445433233416)) (node (lf 8929061901273753084066) (lf 138549404860512) (lf 9003002015344788996178) (lf 8929061901273753084066)) (node (lf 50033349713947) (lf 9298276004821570879540) (lf 50033349713947) (lf 50033349713947)) (node (lf 16577880247) (lf 13556768842) (lf 16577880247) (lf 16577880247))) (node (node (lf 87970997764232) (lf 837759151358033948) (lf 972888576092618788) (lf 87970997764232)) (node (lf 532543) (lf 9150666003643397701648) (lf 532543) (lf 532543)) (node (lf 1892515) (lf 8855401031261475225664) (lf 1892515) (lf 1892515)) (node (lf 1153060609606975708) (lf 8559919828922833928200) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1564827) (lf 1080971124630487086) (lf 8560172049193664806954) (lf 1564827)) (node (lf 50033081278475) (lf 810742496564248620) (lf 50033081278475) (lf 50033081278475)) (node (lf 8255266891) (lf 1117012562409160794) (lf 8255266891) (lf 8255266891)) (node (lf 3440913) (lf 7969876220142187741192) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1335429) (lf 3309861) (lf 8707908112678497615880) (lf 1335429)) (node (lf 1335331) (lf 107214598111286) (lf 7969939293626715226162) (lf 1335331)) (node (lf 1941701) (lf 8855301941074556616748) (lf 1941701) (lf 1941701)) (node (lf 13429788193594314358828) (lf 9127583752) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 13624369291) (lf 3293523) (lf 891794094777729044) (lf 13624369291)) (node (lf 129753983303820) (lf 10939531336) (lf 134155183489116) (lf 129753983303820)) (node (lf 102762974726248130400632900) (lf 819754094670823476) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880243) (lf 127556167467044) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013707411) (lf 3506557) (lf 1062940778772611108) (lf 12013707411)) (node (lf 134152566751380) (lf 8855211853688846254096) (lf 134152566751380) (lf 134152566751380)) (node (lf 53332555816989) (lf 1116992771199762486) (lf 53332555816989) (lf 53332555816989)) (node (lf 141303956283609) (lf 1004421477313478724) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12550627467) (lf 783720904101576748) (lf 801731996895559718) (lf 12550627467)) (node (lf 1614019) (lf 8855247889082935050268) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 981902372551442504) (lf 16443613413) (lf 16443613413)) (node (lf 2056439) (lf 1062924286098178056) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4630585349) (lf 3375413) (lf 945832893064970252) (lf 4630585349)) (node (lf 127005875298439) (lf 107214866546746) (lf 990899676335603768) (lf 127005875298439)) (node (lf 16040714439) (lf 963864884700430380) (lf 16040714439) (lf 16040714439)) (node (lf 1957999) (lf 9396019212) (lf 1957999) (lf 1957999))) (node (node (lf 95118293082253) (lf 3244381) (lf 7748434233061047418900) (lf 95118293082253)) (node (lf 16174669997) (lf 119857706909780) (lf 8707809066472044118084) (lf 16174669997)) (node (lf 119311441649815) (lf 963869282075738164) (lf 119311441649815) (lf 119311441649815)) (node (lf 112434676557187077582258228) (lf 882798991828877354) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 10182981059645083369476) (lf 774708755769425936) (lf 111055640920100) (lf 10182981059645083369476)) (node (lf 1107989974220062870) (lf 7084387473004291375120) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 138553297944732) (lf 1116994970222919738) (lf 138553297944732) (lf 138553297944732)) (node (lf 8255266875) (lf 1004421477716131914) (lf 8255266875) (lf 8255266875))) (node (node (lf 121506840682645) (lf 981879287706239020) (lf 111061815083046) (lf 121506840682645)) (node (lf 98530627489893313900199942) (lf 8855301932278463594524) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16577781927) (lf 1080977167783460942) (lf 16577781927) (lf 16577781927)) (node (lf 8658034785) (lf 801715504221143048) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4764803079) (lf 3522881) (lf 1044912086343680012) (lf 4764803079)) (node (lf 1333122666856742920) (lf 105557948629027) (lf 1044950569250865208) (lf 1333122666856742920)) (node (lf 63227757748243) (lf 9150395804158429397038) (lf 63227757748243) (lf 63227757748243)) (node (lf 16040911023) (lf 891794096455729172) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956875) (lf 3342691) (lf 7305793440084505690132) (lf 9731956875)) (node (lf 32439284424723) (lf 1117010368419266646) (lf 8707836089169320017990) (lf 32439284424723)) (node (lf 66526963769429) (lf 963869282746941492) (lf 66526963769429) (lf 66526963769429)) (node (lf 1135043461982748852) (lf 118760074313784) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 12282159251) (lf 89619862126608) (lf 891820483057057828) (lf 12282159251)) (node (lf 11585104751532957909034) (lf 1134986279256653840) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 942181) (lf 927847082797678656) (lf 942181) (lf 942181)) (node (lf 14020102025499227619436) (lf 1044956066809110620) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 778267) (lf 927848737299611694) (lf 9003056034351061729318) (lf 778267)) (node (lf 57729259986953) (lf 963856088607408156) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803301) (lf 131948912312404) (lf 136905372803301) (lf 136905372803301)) (node (lf 3227907) (lf 107761266884616) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9740205138888510980100) (lf 3457353) (lf 8560181039900245147660) (lf 9740205138888510980100)) (node (lf 129205167055019) (lf 105564055797824) (lf 127556503011396) (lf 129205167055019)) (node (lf 51132995625029) (lf 927837186387722286) (lf 51132995625029) (lf 51132995625029)) (node (lf 16175177961) (lf 14965735460) (lf 16175177961) (lf 16175177961))) (node (node (lf 9731956877) (lf 3309941) (lf 8707809040083765051412) (lf 9731956877)) (node (lf 1482805) (lf 1135039060579942512) (lf 8707854113463434182744) (lf 1482805)) (node (lf 104576584825608357357895706) (lf 864791189650931766) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2039929) (lf 14496292952) (lf 2039929) (lf 2039929))) (node (node (lf 118757994446984) (lf 107212853280796) (lf 1044950569250865188) (lf 118757994446984)) (node (lf 1581247) (lf 7084324429206577840156) (lf 1581247) (lf 1581247)) (node (lf 1990851) (lf 9298140903429819285568) (lf 1990851) (lf 1990851)) (node (lf 1056891) (lf 81372987424776) (lf 1056891) (lf 1056891))) (node (node (lf 1826967) (lf 1135014320159031342) (lf 8707854088174666743850) (lf 1826967)) (node (lf 12175328519691862294538) (lf 8855247897879028072492) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 15906726091) (lf 1135039055815114848) (lf 15906726091) (lf 15906726091)) (node (lf 3178773) (lf 9002893888271801679880) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1335431) (lf 3506473) (lf 81373255860236) (lf 1335431)) (node (lf 417827) (lf 981884785264377910) (lf 8560280139982768406578) (lf 417827)) (node (lf 1941645) (lf 963864884029227052) (lf 1941645) (lf 1941645)) (node (lf 139104127639725) (lf 891787499385962504) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 15944059559947) (lf 3408215) (lf 1044916484390027284) (lf 15944059559947)) (node (lf 11142328850567594852366) (lf 138549404860488) (lf 7748524331441874059332) (lf 11142328850567594852366)) (node (lf 48934106587207) (lf 837768493180338228) (lf 48934106587207) (lf 48934106587207)) (node (lf 9224480056519836713138) (lf 134155384815652) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013756563) (lf 3441023) (lf 990885382684229668) (lf 12013756563)) (node (lf 1499191) (lf 7084333429808762830864) (lf 1499191) (lf 1499191)) (node (lf 68725987057749) (lf 1116992771199860790) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153058410315284712) (lf 1062957271447494724) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1286173) (lf 819749701120606252) (lf 8117369124431514189862) (lf 1286173)) (node (lf 1613893) (lf 819740898920677404) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 119853210615880) (lf 1892455) (lf 1892455)) (node (lf 2023663) (lf 7231871349203642138632) (lf 2023663) (lf 2023663)))) (node (node (node (lf 2483200005) (lf 3359035) (lf 1062926485121433612) (lf 2483200005)) (node (lf 1035927981061849222) (lf 107214866645050) (lf 909835981346619448) (lf 1035927981061849222)) (node (lf 1974479) (lf 8855419034664868462636) (lf 1974479) (lf 1974479)) (node (lf 7584210991) (lf 990868890211549196) (lf 7584210991) (lf 7584210991))) (node (node (lf 10537246853) (lf 3318163) (lf 909808493555810324) (lf 10537246853)) (node (lf 12953428113) (lf 6443139139) (lf 8707836088069808390212) (lf 12953428113)) (node (lf 8191327264458147414166) (lf 1116991671688036404) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104933028083) (lf 909824987639660594) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12147925139) (lf 837759150552727568) (lf 127550328602660) (lf 12147925139)) (node (lf 66524279136309) (lf 7600923328666862616592) (lf 66524279136309) (lf 66524279136309)) (node (lf 778327) (lf 1080966172667183162) (lf 778327) (lf 778327)) (node (lf 16980599003) (lf 1099000918181838922) (lf 16980599003) (lf 16980599003))) (node (node (lf 8117288054694580748428) (lf 1080958479508570156) (lf 127554489745446) (lf 8117288054694580748428)) (node (lf 127008023109831) (lf 981870486714122268) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642343) (lf 1080977167783559246) (lf 66528037642343) (lf 66528037642343)) (node (lf 8657838145) (lf 7969795155348894924808) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 11208302727) (lf 3227973) (lf 115458116829196) (lf 11208302727)) (node (lf 32438747504683) (lf 927847087293972544) (lf 1044953867785797688) (lf 32438747504683)) (node (lf 102158438020455122562727954) (lf 837765193840148526) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 62129856946281) (lf 1004421474092253204) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13892706443) (lf 3260781) (lf 8117450179329202356244) (lf 13892706443)) (node (lf 100617462112403) (lf 119859854442586) (lf 8707908146763358076998) (lf 100617462112403)) (node (lf 12691792317210438565960) (lf 981883681256456244) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 8121147447) (lf 127550328922168) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429905047) (lf 1134996725959720976) (lf 1044942872669356068) (lf 14429905047)) (node (lf 138001260109995) (lf 1080943082922999824) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892581) (lf 963875879145603136) (lf 1892581) (lf 1892581)) (node (lf 14020102025498824900700) (lf 630578717038575624) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 86441664369572614215221262) (lf 107214061338670) (lf 107763548586026) (lf 86441664369572614215221262)) (node (lf 57730333745161) (lf 1134992876326617116) (lf 57730333745161) (lf 57730333745161)) (node (lf 136355080093924) (lf 1135039055815114836) (lf 136355080093924) (lf 136355080093924)) (node (lf 3211529) (lf 118756383326216) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1138699) (lf 3195211) (lf 8117540246923703418892) (lf 1138699)) (node (lf 8633859947400709554314) (lf 1080971125838446656) (lf 127556637229126) (lf 8633859947400709554314)) (node (lf 46734814781461) (lf 95663954755630) (lf 46734814781461) (lf 46734814781461)) (node (lf 17248952553) (lf 107758515421220) (lf 17248952553) (lf 17248952553))) (node (node (lf 9731940489) (lf 3424633) (lf 9002983966861419020308) (lf 9731940489)) (node (lf 29140480991253) (lf 7084252365015470014480) (lf 29140480991253) (lf 29140480991253)) (node (lf 138003542139035) (lf 8855301946572114755638) (lf 138003542139035) (lf 138003542139035)) (node (lf 66528305946681) (lf 15570821224) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3959660571) (lf 107212853379100) (lf 1062968266563715108) (lf 3959660571)) (node (lf 1581121) (lf 774704904257503260) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 9150666030031676768320) (lf 7852597349) (lf 7852597349)) (node (lf 1007735) (lf 8559955857719852957704) (lf 1007735) (lf 1007735))) (node (node (lf 2214830097) (lf 107214463893556) (lf 909824986230226994) (lf 2214830097)) (node (lf 13893197963) (lf 819749695013699628) (lf 13893197963) (lf 13893197963)) (node (lf 16846250187) (lf 630578720997998600) (lf 16846250187) (lf 16846250187)) (node (lf 3326229) (lf 8117459179931387346952) (lf 3326229) (lf 3326229)))))))
set_option maxRecDepth 524288 in
private def p36911 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x51960bf81a6a8c712049595461892a120495a545f8332035c0fd545d8f6e14fca2a844b115222ac48e89111182227c9e381cb0955516e2c885dea8b3080ca2bc8cd034e201e42c8806a84f0824a13545583121ce422584f4a8a708440b754518e820d9aa27d40522b2425423d915c8aa314ec2a843af80920ebaa26c54509cd512e2d785dea893192c324857aa88f0dec0a98330a88b14ec3db93c70e06510e46288ff920223faa20c53b040614842a6543f9aca35bc2258d74a87b16bc2ed543b854609f2a1cc2ab0ce60b22a1bd0e5258211d495c5435a2064b1423f92eea8671e3c3cb876aa8630e3c020813727a60ea2234c69d08d150be0c680af037950b63e186290ed942be85791cd08fe4722a15d0d5251211fc93c4469824611a2a14d05f203e11fc82d54278a761efc2a69395263113ce0c0844b09e50da61bc8368a84b07840f5816ea84717ac041855d04ca235c412c84b104950860f481f702dd507ea06941d841607ac0e0541b823211aaa0cd4112829505e0cb836aa82b017c11f54138a86151423254118b6e16cc3d4540f84d20d9a16dc21f05b55036105816ea8170e7408c8468a81311fc94254078e820da2a02d405213211dc84e5405892211fc8ba53878f864e1a1c5c7c50715500e1ce8468a80308440bb53ff82a60cda9fec3990b5a0f1a9fdc2210b5e08ea9fcc37704260e2a9a1c0cd06e618fc3dd93990cd2209e9a18826a7ef033415053f5841a14d49f8436b86f20daa9f9c3790e820daa9f8c18f03854fbe301809905014fb63d686ad0eb14fae32b86530af5138624f84e0874b0e3c1d253e9843a020c13352d5a5aa4af41eb92a08fb30a2c3ec52d587ba0f4496a53e787ba16041d444338866101a9f2d3410fc54f8e3cb878d0e494f863d78758a7bf0554260533b872617c499d93d8a7bb00f49eb53db83c207ac0b853d9843a021c13353d78b0e0eaa3ecc5870bd60e3c10e8083007a099c3ec83aa90c722fc43153d583c207ac0bb47fd917e1ff233fc67f0ce61ea29e9c8650fff212c3ff53d1a012405423e8ff0a79f15a42b5874ca63b16e498e53cd825e069a9e5c5910b5e4e929e4c79d0f3208d415853c789ae15329e2c7c50ee14f0e31f8375019a0a7a9e0c66711d3243c48888e8a77f1ec41c3c36f04120e1a9dec7b307094eee29d87bb0a9d4ee62c485eb043a020c9ba8265276f4d0440853b5a74a1f043d44831921220c2965d2cb049e092488752cba34a0914899417982f216342c492ca82f345842c2916282eb05d40f1817888db048c236432986e60ca23efc037074e01dc3ef885ca5ff0dbc97f53b3806e0e9a11ec22100d60aac11e53b1909a4ebe48e8826a75b230c9d5c91110054ea60aa8176a7231b7c9c853a78f7614ec31e842f0cd24d0c44453a58e7a1cec2bd53a3844208f298ec22126394e861bb838aa73f1cfc2998770a73b060427b539b8c7e19a29ccc63f045a0a829cbc53b04124bfc2a7939590aa232646588c8a7270dcc1a092fea7230dcc116863f05420764195538f8096044c016538d82a6084c0bb538b8e7206241ac538986f21d249c3c6490f514e162a183790e961ea29c1c69d02460bc20e3c68d0af61b9c36941c5838a07840e353778aba4ddc30a53818b4a01641dd47df92161f7a9bfc0ff00f91c9e3a087a88e471c9c3c78722a6fb2374409537b8ea618529bcc7d110b54dde46d8909119d4dd610c803b051a08a29b9c5e90c214dc62f5828b0c2146b61058172904320848d6536f874e18549b6c85f11bb23ec46e53678cba0b2a410c24722751f669b388208d771f6447a86baa6d71bd40af8334a6d3041403e536381164d8a43ec87d26cf242442d53658036004c03e536381124d860b3816103f54d7e2c58041092a0eaa9aec69b0e960bca9adc58d061608a29acc6f502be13029abc20303be1534404891d11814d56079890f12221fb29a9c139102a1fee47287faa6a321f448487e2a69f1c3c38a87a8a69b0234062534b8bb2185e389871b0f51184e30b85550c254d262f48614a68f0234151827e8227045408981fa8eeb151c32c843c8ee71dcc3c68774a62b0894188931490df22fc43753458f1619a448d9343923a239a433c90910f91f463e88866a6832424410533f8faa21fa44ac15503f521a63ec88948fab1f54434533d910223ec449533b87ea4ce63ee8822a65b00dc01a8031005e4cb48189337872e0eba99ac615266721f448488daa6631ebc334532f8d021772442c117028d1f763ee8884a65b40c42ca903ca65704640a3532981ea4c9e46387f191de1fc2992c15902ba00b2991c15b02ae00b2990c151029e00b298fc0cd01e54c76035823ea63720fc48e890ca6330dbc1c346d781220a9414146d18dae158c3684d01868e0d2c19e8d0096b72d845ae84d116b54c5e98b846f090648ca98bd23508ee494a98ac1170d260bc2989c1e303d6070a988c20b02a605da984c18f031a4c22987c1e503da070a985c48f08ee496a7fec3cf07ba0f647fe5307a6164c1a986d04f205e0c04834530ba616455417c920e8f2b1e543c6826f06d54c2e17e830722454c2608b802d0aee0bca983d13123fa0c04917530580c6019c0fd53038096051a980c471090643ca7aed3011eba00c401a901c9ebb4c047b9803b1eb94c060198039007e3d7a97fc2090709) (ReplayFast.packedGroup 6 0x533aa71d42329295346a68842ca9c30fec335c19b0e961432332c66b0ef61992a6fc20129bb1ef498c54db997e01d407980cf087e331aa58c441296232faa6cc25f053d535e3f98854a9ab52ec2a854d38f7e4c62a68c3eb0849533ea4793ad035152563df9494a99b033c21654cb8b26177aa64c8ed0cd1531e0bf81a8a98b148466954c38c7a53061d9842ea97f215c47954bda9561542a5dc4d519a552e61d983e6a96f017403e54b583021cbca59c44b09e952c666394af8ba218f433454ad8a9e52ae46488f0a95317449cd54a78c8e0a82a52c5af2829511607994450cd1528e4348860a9431cbc27a48e991d21d6aa4fc1f302ed52763ad949b91ca230aa4cd48f292f4c9c0795495a6322154464854ea927218c406548591a62302a40c19119c1017602d805d03f551e6007880ca8bf16442ed545d824e05ba994d329291d51560788667288b1fd4479543b8b165202a1bc5912879508e28f8cd2a8331cbc47a540f819e03ca9ffc7b10a4615329fbc84911994f9e12e835aa7af048c34e82f2a797004400e8146a78f1d642c2875a855f0df4157421d843a508a219c39b08654d5e29d9356a6df0e3c9b753bd8dba51729dcc4d728894ece1bd93fea73b0884a0c47df871e1f7a9c8c34527214e5e1109478a7274714a1b44f38a7a13ca9c3c7b7278d4dee2c2937aa6b70dbc9cb5309844a4c229a3c37929094cee2a1945ea63f14f4a2a4923806e4f9a490c73d270d247e043933a923b0884a1d491b86ea4fda488c37d281d243e11093ca92170dbc9de4909871e4f5a480c28d277123ee1c793b291eb14f49ce48ef807e4d6a465c7bf272522fe022937e9163088c9a3429f86ea0a7a133c21d04cd099610e826487f30e4c1fc4859840a4c7a2a7c53b0a9d0ed61c883b487770e441dd432b86e60caa150c37505410fd61c983f4864f0dcc193435786e20d5a114c21904510e161b7838487070dbc1c1438186de0e021d3c38f074d0e8e1c783a287570e3c1d5445d872a11721dbc391076d0ee61c883b8877b0e441de4459872a1162230c39508c1116e1ca845a89ef14f427b442d8a8210b2278c53d09e1202642c880890af216442b484990b2212241ec859107920be42c882e8feb21643fa41df9196077a402c8cb1009223e465888e90f3232c45847f391961fca425c8cb10f1206642588188fd3212c3f447e190961f8241ac84b1069003e45f800e917722fc45d47e7917e1f9a44bc8bf112d23b647788ec911b23bc446487791de21da415c8ef10552076477881c9137240444d48a19202228243ac90110e92396488890e91572444455489992222262420c9111081234e48e88d28fb724743ed48a9923a22a244ec91d1139222648e8888907f247441f4839923a20e246cc8e511e922e647288b8914f239445348b791f622da440c8fb11011f9647d87e4914b242c45248cf9212233a3e7c9090f9d224648488908f17248c3c548d792421e2a46ac91f0f15234e48d878a8b4f23642d3455d91a61572468c8d10ab9233e467855c901f235c2ae480d91aa15720efc80d03bd202e40581de9013203c0ef47db9012077a007c7db001d1f5e3eb800e8fa71f4c00747cf8f9e003a401c2030a76153c4618911100605fc0d3890f0e621d64460891d107e0c0c1ac54918862101a1aac37106a90d661b8835886b70dc41ad44f58a7a13d2253c53f094d12ae29f84aa895314fc25444ad8a7e12b2215c541085510be2a0842e87e70e4c1f943f787260fda1f8c39307e1117e1ca845e8a9b14ec2a645498a7615222a5c53b0a954c062459300a8fb088ca3e546b841251aaa28c37928a10ebe1cb83ae87170ddc1c55415844250529efc54527bd501e1bc9406a7eb02e49fa541b873a506aa47c20727754bfe3df92fea7b317c49ec53c981c24f22236c69d08d94d7e1c7935ea6eb16249ba535d844a4d729c5c37127154e061c89380a91b165499b42b186fa0ac221ec547087909ee111827a84ff088c13f427d844609f2283c5430a0d101e1cd840686670dec199433786f60cda19cc37b067111961ce846486db0de41b6436786f20d9a1b2c37906c908fe110823e8477088411d424184420902140c22305011b5e11186d685db089417642f1844a0bc2233c39d08cd08e6110823887930e641e444c58a8a1312261c545098513062a284c086630dec198433586f60cd217ac22505e90bbe11282ee85e70894179428384460a0a1e3c399078d0f0e1cc83c2878b0e641e2446b873a11aa25ec545097912fe2a284be8a1f150c287450b8a86142a284c5430a1114362a1850c87970e641e55413873a504a9f7c22327dd4d662a29358a70708949c1536b86f64daaa45c6f519b508f62dc823ca9134f4c1d454878ad61b3a40dc901103520ee480883aa8ff51fc35c548584d20d92a41c18f0379520635c83a928ff218c47b50afa15642baa3ec2a5012209faa3dc7fd11ed51e60319471274551de2db85af0e3d51d630c86230af50abe3d482af03f50f2e03585b9079551ce11287410e760bd2a38c0e101ba00b21d4c38f075151be2b68021274551b61bd86eb02a60cd2a35c53b0f7e15323cac1970f2947168e28473091a122486d51c5a38a120423e90dca38b43c424a92b088d30e7423450aba8d642ac24a91c4a8d7120423e90a8a8d31484a1354678402)) (q (ReplayFast.packedGroup 6 0xc6aadbc58f075156d6991802d05be0cd2ad9c63d0ccd4e3e0468223271d56c628e851b1bb556be5be8c410a2e2e125bec5150a462df2ad6c15f098956ae39794feab531b7438355a7831606f208ec121023a07eaad2c5d107cd568e1bc818f03f556860c7836aaae30534ab8559f85ee55fc98354d38412097c39c818929a60d6c420c841109d567610494d2a80f063ca0345e38d261b4a2f0c5e10abe178aacdc7af040e147caae5599aa8e565e99380f09943063c650559584d20daaac9c80b01e1564602280c4ab17562c0ca82ecab174e0cac582eeab1f080caa3558d8e5e1d6aac5c69b0a1556263cb935d0669526e28f949a885b10b4446c88d118d561e19886ef05e5561606181bcab070b549c5558185aa0d62abfc11705d955f60af84c2a9374f84a4d948eaaf7055426155798a9a55dea4d8758a9ff1ec4a7f5575873a0e6c2845573831e0702ab8c6e3065155be20181990a1954ce359812f220551560519454911754cc445556d80de03caab5d50b035154360bf87312a1a06a2ab4c04b0189200e2918802aac710bc21685a12a860fdaaa5c81b04b154c63f488649047003c411417d825205f2a6dc04700ba00b2a6ad291219e125493954b1a9361532a45c0d504ba5542a40d1c1048a454aa11c15302e54e9e2b085710da533be2c986d299d7082c0e14ce79156230a670d4d725fd336e98c81a919a7201442a4cc7819e03c265fd52d075132c60aa84c484b708c4173802c839f096c22281ce994309a49f94c9b904e199a62bc18b031a00b20e7cce719d632840e681cf041232c412d8441198e18f465f87bb0572315c2e894b1274e239c1d993af19b64e641508155193608ac6704ca199ce096c2208cc71942035462b8ceb0f760ae465894b111e6215ca694ca199d6096c65f8441198e334c65094d31961334e31e87bb10aa214c464888f11da154421783d30cd1328612d81050f760ae462b94b106ea23c447388c9275e15449cc84c7271a326a5fcc19103852e66348940a90171fc44054b2d8ba201d4a2247ef831e4fca12dccd3165a339c1038cbf04b6315c15d8cb10f7e536c3f888c729a9096e5968cd3087e331c0678cbf04b62fe4340867d0d06339c1038b990fde52043d88cef0a6a1dc43a08ca12846536aa40c20729a9508e3f5825f275e55423f7c647019e230446393af11121fc4aa8842f01e203cc14583d72531096e5968cd3056e315c06682c11962339c103843f29b632fc66387ef0fd61fc403a864710364ebc4448853123610bc97f88cb0486092c1d98c9b2916096a670c6f5066d334ea408ce719c2508c67782d11732083c3e29531083e4e7c66955318a22070c0c88cd299c32fe467582d1165a523c46388ed118222a41038b992a62181c3068cef0f8a14d49cf87710ee63384394873b0e8232840c484f707d6558c04e954aaac71094aa7c59b0da554c633285d1197d545e31f80cd1182231c9d787f111da4f0caa780f0a903339c675948119de558c1598cb10f762cb41038b99018618cc29a8773038a4c4c14b82a304d255a41c2935b10aa223c66981912a621cfca8b55698682326c09e833706621a341795563aac60b3aab3c78f0f2e1dc2ab2c7e911c5558e62b948119de339c67587bb165a081c5cc820f0f8a5514a4785112ac3030c31993f103861dc40c694e38e7a0a0c14b548199ce2cb41038b990186520415994e31961557e10593f0a90333ac5968c57059e1eec103820f29025576aa2948eaab71d043b855598f665442aabc6270ee1555637687a8aaa71a5c3d455518c8e0a7aaa7c28b0ccd5536a488424aa9321544648550aa871f7440654eb807a02a2a62c6010505520628885152902070aa5dc0cd01e12e665cc8b2d03fe339caa48cef298a1a0c33e94db197e550c3f888c72976152aa62cce7298a53ac65854c599d62cb4a6287bb03fe153caa28c5705662fe4051954ba65201d465f554983fe148c3d89547118e1fc4a6d8ceb2a3e55146588c57056602d45fc55478a461ec42a75545918e23b43f888c1275e033431f939b1236093407955438a22145c3b8873f19c153ae5968ce703fe53aaaa0c17f0e620d6aa9fc5f904f922562a28894aa7b1ecca9dd3190eb654e6472884e90ef21dc4635537828204f4016553584be0d6aa99c8a10959334e670851319a554c639f819129d154be1049494a97b52f4333550f8f7a543aa96c81910c954ae9938550aa534ebc3f5552783e605baa92d323066d548e06a842eaa43148c05a551f8402148ca4a54cf8e96143a0bec17d034d02d610180a3291e533c46381d50fe203c2056c0b5015a00b2a8ec6e3029a12b2a8dc73102fe0dc429187b1040614ec46088c3107e4eac472835b06b2069c0d4875b0eb24f1c04185eb0d12042c30888db268220c4467826505b61b8432288d2aa33054c19a55178a1a331c1f594cd8c7a5332a8ac0cf085e0f5c3345513819a544698c94d701e1543ea6f94bf0ccd54363ad950b900e2462a84c1890e720d6aa83c075281d54160c484f684b7095c12d822b06824ecc64d55038b5e540602f93a2a9ff52742a754fd8b5e4e8aa7dc80710f553e6a6b9318a9ef1ecc98c54f583221432a79c07501e553c62dc83c8a9df060428e94ed8e5e13daa75d4c5292953a61fd850ca9cf1624a72c28d26ea4df430a54cf8406) (q (ReplayFast.packedGroup 6 0x3c0479f8f171c461bf47684f178f261e842f6871c9c473cfcb4c8f3308f23c0471185ed1e6d388e6c983df07a6388cb5f8f248fbb1f74744d6991de91f7678087dd1e2e388c1298e889e2f05ac78b47dd9e2e3c043ee816b2daf094c70c552b819e081c787d52b01e51f7678b816b03423bf43ee84771e0213ac2a18e0907ba36323eecf011e1e3c84b6b86fd1d91003627583931d46220c3ee8869101a003422f56d79e425a64789847909d61e4c3d0871f2db93c5e77e81a11e021e4c3d0871d2dae3c3c7908f170df61214b6e84eb2d323c4ab6ec5431ba55b5e3d081a10f261c7477e8f012dba5b5cb6fc6fd0df63b6ab6ecf011eaa1e843c9871d2dae5b6e3808ee49b8b13ac6e784d11b895b5eb6b8f3f1eaa120cb4c85431e965b662758dd2adaf1e6c3c98543091e374c6ec85150ede3782b6ac11705e53a9608284468bdb1e4c3d0871f289906867808e512d863bf40d085ed08ee3a041288ec88bdb5a5c77a41a19de25a5c0d084eb1de914b62fc86348343027421285971de20214b4b85ed1e26160401e83ab10b6219443088670fd222e41fb85e5034202a429682850e9e5b422f6cee90a86027477881e903e2160401e83ab10b6219c75181a103862f320d0cef10bda150c6e7809d084a181cb4b819f0342148cb5b86271cfa374475287bb098e52f2b69d4ab0ccd3be6349811706220bca752c03b0b0615142a38ee91dfa3be477a8ef109d60eac42d886711223a8c2ac8459093e3bb41e582471d495b4633e8634acd7163cb3548d58e0623fc46a56cf901223342a556cd8fae2204b3a56cba8861c2ab64c87d12115b1e2f4889310d2220443083f700062422b62c7531ba9504e2a2854308ce504c00a8563266d5b0e2cd96c1809e4cdab5fc5450a8e5a4ab5ec1f70a8a1e842a383cb07860cdcb5dc56b05e15ae614c80e9058d5876145961c826f04dc43256b78a862f546ea85171bb55ad62a185472d6702643018406ad631a4c17956af8e9e14dab56c01b018911b62a2854308d9554606a9550ad57189c22356a9883e1dc2b53c2032d3a153ab52cd5f2a5e371a6f2c5450a86145428f8dc49b9b15142a18dcd0a2637929e9d3d30265229626f885d914a2172a3cc10d0d0e51e2b51c7bd0c7a0814b50d4c907095a7e3dd948f2d3b52ac33447e58fca1f5ab4dc7bd07055326a648852aa7354e43ac56998a8a150cb4a56978d22504ab4ac11908cd11b61ce846cad2701841e256918f621d7ab47cbd52d1b14545e6568b8e96066c1b5553b8f661cbca9d56498bd2161cb2454f180d653c29c3c53b0a3e1aac9c394430e0d5a263e387248e4f1f0c3934f75823a500a751c0851d4523be14688ee9ee73dd418083031ee53dd67ba830b1f095a1e2ac845ea6a74d4c9ba56858ffe04cab41c73f0a0d5a0613f967f8ad24e8ab3ec2a3274559ee04280a4acf306442875677841606f2b3ac0852ce159ce2d083d700ae0ee2b38c5e907e94fa62f5828b27d104de3ff8136acdf055425f566d8d961db2ad6c6f52b5959ae0218228a66b02142f4933507e959a601d80351ed1178e18885e2accf528c1d5566589f2506ab31c0430b1e0eaab30c7bf0a9d336e1008cdaacbf0444345845eacbb165c36a565b821604c2b22d6450451596640b87fd0261241e42b8906acaf236446f56558f721c1c48388570709594e3dc8384aca31584b27c5710d9920ce0858041106559360669559840a5562b25c56b0ac6177ab24c3ab26da1842b23c2c30bb91ae623e86b8ac8b205c43183aaac870df41bb82ceac3b17ac9bd4ea389d60fda74bd37d0c21385675195e32c3a385474b5641810a0fd2b1fd33f07e958f611d855f047258ee00893369d2f587474b8ea32bc6381412a8e72ac731a44a0156378e3205dab1ac571050558ce38c85d890df21bc4065631863a0c541bc837b2c5f045c17a4d178682345ab16c5970ed21b32b15c5710d9d385677f82531c2958a604180a4ac4f0de41be96258c060264141561dac3a3a8ab11c5f107e91f4e3ea87d2ac430dec1be961f8b7201ac120561d86f60df49fd4cd399a6069ab0dc593265d58662d083b4ac2f12bcb0ac0610791584e04385f107ed584604280a8ac1f19e42f0560d8d221b32b05c03f026d5826091869d05e9581e027948cabfb57f4052560586f20df4a9f56038d12042c419834328f55806344810b10660d14a3dc13728f61ae2ab2d565015157fe04180a8abfb1f94409530383764c0aafdc3d70b42015c1dd55ed8b2a07d40f395ecabf312bca0555f7895e57d62d683c8abe71a2c088845cabe308a435c88d9102920ce16d88330ffa04daaf7c59b075d57b699b95e9009e05baaf5c341194d57a62ca83aeabcf1a0416755e58d22506aaf1c37b06fa578602f8238abbf0dc439888d2ab0b07940f69584abbb053437182d506760ca448588391099576e3de9511840a5442aa9c69b2aa55766398875aabaf173433255d58fee04daae9c1d501e5551e28a872f0f62080cabb9546885b081c067842d0aa1574605c820d0385573e0cd874b0a1555e63d8957881af035c06c802c80f706340c5807b00f200b2ae6d4d70709572e0bf95c98e620d62ae3c7b10a2a153aae2c7bf2b85331e1038cc6ab87081c2a855c18dc6053419555bf84be5502adec523035156ee41d8842901f206440755b98d42) (ReplayFast.packedGroup 6 0x5ce63dd97050aa15cde08f81faa6ff159c2b2937e8b4b16941de57358336064c235573382be0cda96bd2bf079e4b5a83cd08920e60f3c83c5017a02e4b1c1e892de865720e419554d19192223c2a485510a220734a6857318402242aab5c8ab109d3dce0c0956b2b1906b67b98f8105fe3f120d5c1ab039206b2b36c7990f2259b2b97c30b092a57ca401c7b110055cb6033823ea12f45b484b8303224d5cae3db96caae531a842ce572780d64e8ab92cf731f315c8e1c289070e152d6e3568b5a9ffb1b7c9c34fefa0223ff47f75721a00a40641e78ff6896f01a425b83c8ae3f43848809104ae3b1eb43568706ad5b0044b565717a2665c5c7c35719ae325c747c583cd1f195c761ea83db22ad5c461049710ae373e641e8916cae333e448ad83d122cd5c5e1e8913490ef21dc2a85715876612b2b89c11705e14a9e1eb83dd254d5c463df954925fd5c3e39c9484ae1b2fbc61a86ad18655c2e01180c4ad97136cb65855081571b7c38540a78156000c0535709a9264d7a9fec06127f95c1e47f88eaae0b231c4768660ae071acc3588c4cae03046c17856ff841a06f2b7ec061078d5bee09c800b01515be60858f3eac07006c13f535380764d4a7bad6971ee958061849600abc70c24b01425b844a096a10ec28b043910ce2fd8432a42b081490a537d8a264df29c3c7ad270d56ae28a95aaab7b080cade5513840a544aa99c5252a654ef626893bca73b578c9ce56dd8b525b72b43c2032d0d57ce2c795f2a653145c994472786f21c9a477c21911dd379601e83aa9b9b37946e656f78b0e4d22ad8c5172b615bd6109816ea92b081ca4a54b58a3652d2279c51b09e54e661ba939889df163c27756ed85165bb2b34c0432cd15bce10094f6a7bb0e3c9ee4923871e248a458c28f11615bc63e293f8addf163c24895f2addb020c2f58264add7044c0a3557d8dea55f2b74c5930e32512ab73c5a90b561ea2b3ec5af2cf94e1e26b9386adcb1b7c19456e384d25a2a285c1910a155b8603483c4adbf07ac0f181beadbb17cc2c8857aadb714c423556d98b620f1ab6bc7a50f3e15140ae84c32d8b01940fd521587024ec448d5101891e125488050b5a16a0c0417f90eca16b42d41859214ad7f0f741e891caad6b554c179568f84420e642dc93a4ad0f145c2a64f4389a23d0a187c2d5061d545631e80cf10aa214c3f9888f11da545407956598ca215ea9adc7bf26b5591630687af0ccd58ee067863d085d587634986ccabe7010cb2255eb811a0a02ad4c7c10e3954c610793a0a8d718f4b4f537fa64205ba994c18126514df6264931f19ce152a9b7c203034d4db610395c6a653080c0d44f558402531a7a1c7b72b513cfe34482da9e67127caf946cf8d261b3a792d68f179d3c5e76282511cf93b8e022805f26fd3b461828ec49d730234151827a9d6b57ac6484e9d89d65a1c7514e958046101a737d63b07893866b2c82289bfb15142a383c29bc3049ca104b7d811a09fa3eccec505f23aea277c043074d013602693368943081c99441a18342103472884ef09420684b5a8f011cde102c74a87d908123a023ecc5eb0516020c2be838f007a2df474f96991d1a11dc9ee87d910b6219442f834f11221fa446e8ef901521854738851d2cbd374e28e8db98a46373a5bec38f091e58749b693dc96b71ac46ef44ef9d3a128678084a109de09447714863813a0a5a29cc7e92c5113be29c85eb03425ad425084ef00763c042c18863033e2d6a431c5390bd60684b5a84a109de00ec780858310c62d6eaff87e910ca238c30882510ba20e9c2048ec890c7068425096b5013a0a5cb5a84ef0f361e4c2a1840b0ee23bf44318c470a2e3102431c5430a3a2df461e4539834214e478047dd8c264df49ba4539ad6a094475a44ef851a0a1c75c44a1881a06821e5c3ab2a6202a20d0c8631ca23c04b4c81a104a2091cb6b8f010f2615143d0854702d61c747728ed11db63b5475084730796372c24f8ecc8343218c0d08e511de25a647808e8d1d3e3c942508e09082a3bc47a18e8089433a7c6fe87930a8a14e43d085430a8e01bc082816b1d221c742398dd916b6372c6e98db9040e033c25084ef0fb9218e0d08e511e2e3ccc7828ef11e7e02142f48f010afa4dbc3a7861511c2218c7aa8e191bc14dbe0d08e511e2e3ccc7828f010afa3cfc77880850bd23d5470c85430a6e067c05487e910ca378620a8e811e863784704816b1d213d562a1881710261f9c7aa4e199e023c1477885e91e7e094c9ba825105ee10547648e191e0215f43c987a102d63b6c39283d90da21d3c9b74f5591ba02a430a8f53833e5aba7a1cf011e66068478b8f050bd2021479f857d0a860f7447d936f10ca1d3c3f480a9033e14da79fc03b007a10547404f37808e4da2799cf171e0a0a3473e4b6197a6028c5b04f258dfa39da78bc41b0341388e2fc82809bc30f641d34dc584121efc1c2939528d5202ea9883a68fbb202c07941a1834239422f6cbc50a2e36a20d0c1a11dfa1f747118dc50bda5a643c987a10a861c7478b8de109d611bc6e94de18f361e4c2a18f4b090a374c6ec85151bc2105c3b54f178a863d547a184792db1371677e81a10fba388cb4c85ed0a8a150c78b8f551e9611bc6e24f179e021e6c3c985430df63d0c23c84eb082e1dacb628f529da35b7cb6d8f549c47)))) (q (q (ReplayFast.packedGroup 6 0x672c28d393238a122c23890f8b09f4544832828723cd61366b18baf0a2e3582c25c599075d612628b8d46b08f017cc18582b8756149cbbec8b710bd59b604b850303394416979847f22094286b36982b214159b623e84952131476e8da9145048e49da7e9cfd30f321e4410882b523b659b43b686c72efa602c3cf831130525464bdd5839b092347e1a0834d1a3d44860a19120ada71eecb6990b49f273e4cc1c8253048a4752bddc5b3047546ee8dd8fdf048a4532b7fd1a31f8e091489854ad8f7652b433351db8c663f4a890d3db2dfd3f4ec2387990f223f4c2f09120a22f302c9ad8c209fa71b1c3b64fa58a221dc27cbcfa52282445c7cb4fa59fa6445c1218fa49fa73f4c12291b0a22f093c1249116a0b3450482c828723b53e0e145911c9ec73d8c145828d1f0544868909828af735eecbdc5843b0865372c24cd7b068a33f2c23d121304260a27b5cf6b079e3dba970c3dd07a24b82c22c5d30ba23772c21d4bf2ff5588e0439622a3c741848a6828723c53e86247847720193e4e7d08f93048e404ac20c215071560fe1278245236560f61249118b0773d841238f6eb073460c1269114a24344841558215059132feb35858f008632fac1bc47122f1444602a8057222160d685e90cb08fa4302c17c34d068a2ff2a18c10d08fe50c2a96d66b2a5a13baa1dc47d28753e8ec17825104863e8ac17d82f1fa160ce2c3858123114b1e2c185890b1e4b1ac18c5b3274560be1238f9ab05b00dca1d518fa31e125423f925aa31f48f424092329f0346c4144918e9efb60b47bc8f7d08fa3e02c16d82d092a11fc806582d9fee12047f6582b88fe45e2c14d8291fc63e241238f9cb053609c8a8824d2219609e1228253237d60968ac90950902458ac11c6c70bbd60862d4981f8b221772266c4cd1b31607665884e6b0371e643c8876d2cda1b0ca24519580520894a28819ca2430aac1c582c8a20f44841268253220d4486890824523293d8e7b182891ebd47ee14391fab0334c840bb581788e2122480657c98d3a5f22c0ac58702f1604e1a1935ab0231e643c88770b01f1eecb4e54c98f7a5324a6f580d82fe336ac05c16f02ea05542735809a0ca0a348a85067a0ce47a41439152afb71ee4bed8384b00f0474233580584be5542c01d73f0b9a5a72c00c5cd0cd143ce879847d21bd5ffe0c0851726dd5ff63de8384aff71ef433357f9a16a52aea558664afef4ebc15057f587a241dabf9c7bb29795fc610497ef8f7e15449ca959c8cc71ef433157ed8d8e1c7abf5c7bd0cc65fa6a5f94dcafcf09a4ad0550b8e6205fca8557e58e5e060428e84f4aa17542c3ad53f7ab1e4fdcaa057e383d607cc04d9320907b0dc436f833f05aa1e2c41e88492dcb5b94bf0c1d306b15f7e35584d70a3e55e2beec4c514d95f6e4838708afb34f5cad65797af2e5502bebc0cf019a31f2beac51517655f4e85d91fd05fe44c2be8c2090aa15f3e31993c4af9b18bc2bd57cb91ca1d52be4c12308d55f1e7ea83d124795f16bcf84c4af87050ca0657c182860c72bccc2dd2f320da2b91c6df06865c8a2d2c0590b495cae103972aa047426c01d9022a487490c92f83cf246952c629194b090ef21dc1f357bf8d260bc2b91c7b92e45036606c806caf7b042c3e7500fa576403c1e892d29973330465d851519715eeebdd83d907be3f5abddd27707b63f8abdcd28d24e60f747ef57b78bfa0a0abdac5170a423632bd9c5b107855e9e2af97a6af6348bc85d830323f95ebe5dd85171aed5eb63dc87bd1b595eae1b48282af53136c2688d44af4f158432d55339ac635f4656953317695e962e690132f474b6c1e892c2af43022c04481faaf3f01941e352d58dba0ecc96a84acaf3b17f413f578fa6425e3c016579b89b65d72bccc1eb06695e5e98d95d8ae1f14ecb879686ae4b148cb9295bcaf270eccbc98550af2b16a42ee5793911a548abc8c01f078d5e3e09f816eaf1b147c6e2415b866a0ccc0ad93a2aeb31494bac575d8f5a080cbae53cd82fe4f32bc5c5f30c695e2616e8368af0f08841128332af0b17f45be575d8a461ab4bae854caf071e643c8876caf03577c398977f921a1d62bbec5a90bb1596632a9658a1ef1eb43558706a1c743dc23890e2aef714dc21257718b9a5dc2bbcc4c1097a05741e35777873a0e6425e5775844a0e7434e857aaee7073421749bd937626f42bd5771868602aabb7c153280130ee1709518986f1ce40c484f48ef31de462284cf18751de626d84d3186d1c368b583d122bd1c2638687790e115db60c8846aaed71e443cf86c90e3d5da61a280aaaecf06440df57658e621aac3ac576384062bfabb0c52f0a195d7e359812f09315d7646288c311fe2394383877f27d9515e26a82030a42515aba2c4c32e8a12f2445c0d5029a222abadc72f03025d663ac950baa16069ababc6b3039d52c6a5895d891170ecc371888aa38f5afc8e354f58ba60fa2299c53329e91f963f280a8aeab1edc2a85457a8ae152aba9c2dd26d55d460af8338ae9f14842a5574da9625a42ba5c14d09555166a2c854eae4b4eb42a641ad835a5c92ba4c7b10a3e1532445c88b085d5d1e22584aaae8b0564235574383d60ce2ba0c50d0a0e0654a01573f8f76154285ac7bb0a91425e85a9096a5ab07642174fefa5aa3fbab9ec3dd07ae455ab9dc0430755) (q (ReplayFast.packedGroup 6 0x580aa55d4ab291d5d3629a8772ae6f1cfc3b8571d869a4bfab72c22d019a18fc48d952901e55b2e3758724aa2f18fca65c7bb2d3a624a974c7bb2a2e624a91dd0c908fe48ea8c7d18f30694b662b4857105e6056a966d7c92b590b6e08882daa5431e7cc238336a4a7088c14b5235b2060c52908d06d24220bfc87250c3a46a494c23f90c2861f0c3c95052bf8ade159c2ed52b78ad215842ec50fd8446620a871d57d2ac25c9a47ec37b02ae5cdc445c6eb0669210e2ca85ad0bbd20f662b81bc90730b2422282c6906f10c49fe47f98e32532a382c0472dd606c49b0432b865643f495f847f25d10cae871848b08ea4ada0e5c647111502ae26d87b70ba60d1411680ab2d9623f40e5832a8d5b5f343b6465f8d8e63ea1abc5910cf218d2193c7b12e990c3e96c847d25990c36343845e83070cfc16a86df0e621eb43568839106e23f4486830f061a5c7438287590eae00fc243857d064e210cae5835906ae075c0c185eb051220f432f81330ff2237430843278d5a1cc43d682d5067e20e436f88fd0e0a20dc186883b048e0c9a41cc839107e5b92c8ec523040655e2c8dd893272a5ff2c8cc519263d22ae37484bc913f22ac44f59178d021c92106c20d016e070ac8ac5ad078506560cc8194b22705540b8c20b02e16446c8587569c9f3bec77384911c9d17dec7985f70a19643e23b8f46b21b066c3a58368b2172464c84c8572631641e7a4847f1e3d64162d69614920f241c38259038ace15e436659018b364cdc00b857ab1ff164c36658fd9e3e57bc71745f78736165c2fb4195832a00b2c7dc7c10e4163e63269794b1ef07cc26254cf8336533ac7ac53d0a76373ac79c7430e8e15eac6ec58b31b963c62a0853b1b6963be1519560b1bf150429e98de9e9b123c7a658edb196068c44188b90a5117de2fb857ab1d700f4c65887d074d63a62578f228cdf19bc3d443f98a8214f404385f107f16306c6798c131ad639eafc8f48b1cb14f429d85311b3d638e14c82cab1c34cd43599374b1bf21ac3e8888110b60fcc00183a6b197150429e98cab1af14f429d98d6b1bb11f41d494a331b714f429f868708b16366046802cb1ab0074a0149098a7a14fc23e868731aa2422c6bc7530a4d6356a518458b1a7224445158d1914e21b2c67c5410a7a17a41f856198a8214fcb0c58cd914e137ac65c08507e56326a5198c4b18f068c29458c58a7a14fc086845ab1870fccc60c867116962fe08c802cb17b015c1db42db8d160b6ac5dc53530cd62e627e846b08ce1bb4abd58b788ee57ca03cc079280162d62f483f6b16718f429096a6b1631394c4558ab8d7e1b14b2c573d86f61bac3d453058f7a62228f7c06b316147ae2eb85d50af54206374871ea0eb4c14120506db1560c2c18090b29f5747ac8f783d71f553e368369075079e4202386cf8d2e7a1c32c58c5b9078d62be9db82289f1b3e547c583cf1f1962b637884c2b15742541819124b15315a42b085deabe31634af84fb99f7e3eec1e68fb8b14f629c5678af90d622832c53d75715961ab450057578d565d5ac52c6990d2a1ea2c51c47922b145d623e9174a63716bc11f435ba6360d6ac50c68f0d1a1ea2c4fc1ff014606a2c4ec72f0a321d52a2ac1ff28a9626e10294f2aaef1ec428f86b30e62529eabb85489db70354a534ed79db63b5c0fd58998dce1b942bd57cd8c3e5f32c4bc7c92a6151d63e394750dca1afc38f55cd840a5732c4ad67b26a259d2ae6d5cd01e5624e3dd95c2880b101421e58918f821daac47c5cf0f6a03349cd8827273162363da95c3118a231c47f88ed0e061e14334502ba03a0c0c81555a98d7e56a2c45c6e90985622631f80cd1659621e2da87a8af8f5b9c2ec45998b324cda925d7c724954bce23b848f25e562160a0813d06fa51c40fd818d2a6d5a8e2e896a2b10708841585881a7de0ac2c3fc205308561f62e7922ab0f701941e258798c7e6002c3bc205263161d60a181c4aa2b08143de9515263160063da9800ae0f1734b83587382a605bab27c5972c9e18d2a60c88929815e462b585d8a20b441496457158ade5e42a7cc6dd09a65c524d5d4f901e926a64d489ab005961c634982f4b0df157c2b48634ae0f5c1c334586d8b9e4542c35c1ed038161a6030807cb0cf18cc3b94f7383fe028c7b957e18bea18d2194c851109a20ec41f97e10651600e3da9802aa931ee410492ff09b6552278bc5d70baa4e9209dcf171e0104d609d8005026961962d685dcad4f1eecb5358638f761ec46c058618a42144c5d95833976a35f428e8d72b0471744332407b8422050c03d81bcae0f5c1c38153bd8a264ef2a0bc26f282d60562c79832ae67181cc0a55238c8e548a61dc6ef187514ce39f8532ae4f1bd4b9955618b725c9a8fdc5352ac1366e3cc87910b526084c11876c899b47ec2668da90992366ac11c6cb3045603ec07973e9a1334241a2834d19e52086410925e9a1334241a08d4cadb310dcb6c58218cda60826d0cda71b42145c5e151cfa39e09441259112a39f45f412191cea2370a3488d585f8496094488a585da366091c8a1585ba35e4984123913ca0cf615c83344cda3f6135c26658598b5216542ee51fb9b1e364c2688d8aa313096440d8850a11346248fd9088b0af3e0c817828920953e0e1468f82b0ab47048a982472531614e04a835d023e) (ReplayFast.packedGroup 6 0x667c54499a3332a29e2cd1d9a31291667e4a4999f334701d452e599f94fe664c53080cf333e29e2cd0c021003201f2ccfd99d14ea081c07987f1118e523c2898a68b33b0e6c1ce873f0a5e141accdc5312abd664e32c9992b33328cc39794cf14e96656067820701e61fc4463948f26da563c2888a752abe25d2cc9c3990736039421e4f1983ca0ac2076c9b11e3203b2cc6c397073a4b9e97392bb08fa4be2ae2c39d329d4e561ce84d509b2132c57692e5b29e2b4a874c7c30ee21d040138573050243a496dd29523ca0a248a750e9a84e269a78ccf1921d14b3e103937ca557030c21250e9872e0e7493a9285297a11c423f928b02d6434278cd55f072e0e641cd839d1e322b7c29e851915e21f0c31384252ace1dc404e80b9087e1d044ac8aab1492033c1b88189201e29e410280f12b2654443f581490ef62224262842f07662b4a807c7c32a613c66aaf83970736135428f851315ce1f0c31384250ee2027405c80c3087e1d044aa89b9154e291433b8a750576279c12f99968cef1efc276d5c5272a61da076c9b107360e744c580ed0a3e144c4ca9683130903b64d8898b09aa0e5c1cc839d1e3210fc4bd80ed25ce4b4c807847f076643ec4c08161097d03b64d88f191316111449a820709aa152c46387f111820e641ce80ed259e11fc874816b1ffe0f7434092da81db10fc4bd80cf1316081c1cb839907360e741e783d1076603b44c0809d2b5a10944b6867706e64bb427692e49e33262c4d88445126a081c26a854b11820e5c1cc839b073a4aec95992a325563c64276843f12f513b64c5853b07320e6c1ce83b308522604ad684e512da2644c0e87b70dbe1e5c469850709da2612bfdc71919dd557e0c89574a9a70f5c95154bd872e0e6493a927d07a23f824d8c97f09472b04194d9930652064455c818f147e07b40f5817b1362254410384a3331a2b3a251d55f040e441c303853d0e720dc41cc839d0c4e2b243dd94d30cce52f447888e7098e077c46984bf09462ad2a69c399073618dc31e843d1545441e1cb839b084926c688389b133260ca40c88ab9072e0e6c2128633159e145415f952f14d1441ecc9832903222ae40c78a3f0aca009c2b9856d050a0a04a698a69058a2b2454882b9020a277ca3785dd04be17448838fb2a9a70e5c1cd82090f7e534c4ef82bd15924c6442988ed084a181c22097fb0c7a2a8acc9c32903da2b04cca8a693326040c4a859938f7e0274cc9599595820274194818f147e040c4a8999505820aec4d889df04be665c21f8aa2b32f331ca949550b32b0ca40f6810312a2557c560819115722b243dd8207013a0e7420f80f10fe2231cc9595c70aa22b2c56784c709a2559c9ef8ab4b3275444aafc39907360334067955e86530ca4cc88a008eeb03943ba59918416050c0e0598f85ba222acc6c3970736109430395aab317286cad68ab4aabf2a8c3ba89de865333ac5608329159e55d455c8515018626c4113914e86530bdc2bb856506521b4c3b9998b083e557acc5c2f70aca15dc19486d300566626179930686530bdcaba8ab90aee00accc48a1b05e2501c51f873905aa0e74c95994f14d22ad419d8ac10dc60ca497f598985ee15dc015802128da0bcc3a095a12abe03d4c9959878dd60ccca3b815ab30b1a6423259838416568abb3c20b2ecd660626d84d51acd65fe0aa84e502e565f639f846ab2f7653c9eb946cb2f31ea4280993eb2ef431c91c847f24ad65d63648722b2e7136c6675971b2de0cda1fac55507e965be2da86f52c2902ae36f80aab2db4d840df596b8406145ca2c596989b6174c43b54ff8a46080ca7f5967812e101a908c5b50dd25852836d06d242165962f985f50f51658e2cb86910da965861839290b2bf18c4310857ab2bb1f0439257978f62148cbcb562b8d9216728b9c5612c55426e8ad917308fe426ac0ac69108d5181604880930c094b1e3cf87910e494586963981522c215f48af56cb8d7e1b142bd5181a2fa1bf48c054d58f925b2a93cc20b310a05ca866d4d524f2433424490d4a4f3122c246927881bb0df406e809703f5656e919847324796566872848521bd6366111806107320114c6c595783021cbcc7d59558dd21302b0ed61d0625654e02083a6b2a344fc37d9142b29f055437484e50981653613482b0b297080c28b854eb2930d1464655a5ae7e231443a95a4aeab081cbaa594782a65cb2a44d48902695d4637a9750a42348448b1594589f25f22addc21330e5115e16a95832b7655c21cac057072a1f443e784572bf5650e21891eeb283175cc4c593fb14a11aac66d8cd10d964f62b585630bb164ee34085e0b2731a4427c846aa1630c0418590b0b26f435417f920eb26b4daca3684e6b2671bac9d95931a66662d24d5c205014626aac97d4d701dd64b616e946cb2571f249fc57d9afb24daa79fc5610ae21b52418c48f1bc908be418821b0d12042c46787cf045e3cfac94d35f0606042c09bc041026d649e16a91fcaaab1514aaa5925aaa60bd2c91c803039d0d560bf8354a8f71a1c086947ab17f0aa49d1567f8b1e37920e6c047317d03d6151967f116103be07781cd01e964860f583689133153424d88991185647e3d981810a3a336ac7dc54f19ce13dac41c249049a1c2aa2fd86f28bd60d63e4821527415f362af856b0da9580e11d82390ad2))) (q (ReplayFast.packedGroup 6 0x1cbc3d98758a9ff0e641ce966e90832104ae554d18146336a4d5c98b13562562a61c2bd00f952760f887a894070a348a649f993f256b450148f981fe564235cc67d05a10b6e2c5868905b620d447c86b8a4f71bac19951079ec6277a87fc0392bc542ae0c78364a0f349ec1e7928c9ee7459c1e7917c901f14fc29e8460843308642c485e9101e08a264dc07d14d92a2615e946e950329b408299a114d929fe16080aa94f304145364a7585ba0ccc1988797324129b65368fcf14ea40441288f9094eb15942b6932e94db29b42b2856d2276094c997925e94db15942b6824f04aa4cbc8be4a69a8de64ca530c58711f5297631f863d155e664c4f94a338f2e1e343904a15b25602aa4e8c397073a471496089a7a1fe11fc97549758f2e1db24a4ca2f2b5a2b6a3edc37306ea2722120d6f10157090454497731ec627444d38a6101aa191c53c894912ea080c52e90790a7602ac1ba8399073a060428b854b11822224a9187db076605245368445098a29fc3749802934f11040554949815642ac1208a89015625249fa8a3292933d8c4e880d50c8e09045448a7901561114ce58a7f0c0e18cc3dd89a704be326c14f48f591ea1ddcca5442fb1ee10f2055cf63059e3d8c4e88949019a0904544837507320e743e199c914d2441c28885350a5e25d453a8a7903fe060429e843f14c22974c1d88c111121f6c2178149076629b42a295ad098a28543cb879f1ee602ac540510794d20904544862733923d8c4e88949019a0dd41cc839d334e441c53a8a79087e14f4103851314c22974a4e907912ea152c0c088c111121f6cab3842f02920eccbee549d813a25241208a891ec627440138573018609fc4d387ef332e097c51949fd898e61423aac20701e109063aa8a79048225d4288851529fd1d5653c87b10eaa2524103854f118229a44fe8a791292081c7b189d10f6214ecccc8375073a6724469843f0db25b3c5308a5d2eee2a04bc999a493fb29e43aa89491ec62744534959b14fd1d563aa860714f21ec429d99991ec627441ba8397073a27f42228a7f0c7e57142208a5d14c241e42a494d11182235c44496cf2986669454049fd848202e44ba475584825274ce496d314fe29e43d8853b048225d4ccc8f6313a20dd41ce85110a6229d453499cd313a1d5454086a10d6627f4ce788c11152234ccd287c71ec61b8cc8c8a1514660b74cc359cf8a2229e43d896d314fe153c1038445129167365348511339229e43d8853b33323d8c4e88375122e243446488d30a921b64bbbc4c709925ddc53659a9819a565e10395970a9d5b4ecd48f6313a218fcb6959a9848252764ba8a792abe29d428a87b13332297483c949d0a9109061208a78b3330e6c1ce873133310906ce4824115021eb4b678f6313a20dd41cd839d0a76080c29199a90a9a230446488d72bbe6662ce4cf6313a218fc3238a7f087e2982cd4d07914b957167b189d1019a03544a490ab88822982120ca790a46080c3d88f6300420e5c2b6839b073a29a4cd494cf146605fc39895c514da13242a695791182230c41f93ab2b964dbc169812709021254a3692330482285419090aab35329a453c839d14ea339ccd2d94f14d9339e29182030f621324a5a8ce70a993f4ecd299a913293d8e7b182b91fa55dcecce8a749fa729a453c8fd312ea1484101999314c23d8c2228a7f0c7a1eec9dd8a5d118e23b453f97398ba219a27e9cf63056a3d8c15e8f630572269c7e98a8914fe1834cc98a610c7a15942b9863533925b4e2888a6914f2297426a96d29fa73d8c15c8399073a3f4cad68a6d3326298415e99cb14fe18f43038a790f76199c52e88f10ba241e41d9888f2ee65ce27e9cf630572269c06d80210aca009c2b983970ada0e6415e823f339a4fd41408105056229742ee8fd30e1a089c4fe59cd94fe269c2b28573151218d430681051f2d672e1cb839b017214d421259c98172441ace3d0b1326d51163da80cf0c7a173ca2259c5855207eace1c53b0a822aaa54ac39b073a28dca678a94b3832894ad68ad2b37f1b6446959bd8c0e199acddc60d2bb166e649e95ad12a566de2e796a6b36b07849d059b38f6e152426d894cad3b5a742a459ad8a42144c49a955f12a93d8ecd68f62b36366c457687bb15e566c63da87b715d566be107838ab35b0aeccc98446b35366a457859ab92da56b44c059a98a2e2b9acd3c39b073a5a0a401d58f1006546acd2d9a50a3a148c56f59a5931614544c25995b32a14942918ac0b32b25fc28f898aad9f0e641ce86df0dba2854ad68a6c9ee75cf43748a1514da13240a696ce9ec766547b182b7134d3d8ecca8a7907360e5c7b18949332629847b98a5d20f2109404e802700320a14062955f14ea29a428999a3840e152c46387f1198d3dce303862b0c4e269c5448f7301da29727b9c5231ee553feaaf8a749ec7106c7b14f73840e1ec42a788c327560e6c1ce989f1ee653fc0bd8a750e52143ac4ec53114ea29a4355989c9ec7664c530894914f2081c0678f630a6a14c45448a752b8e231c3f899a301e53d8ecca82b71ec560ee288854b20f313545344f6392ea2524cca80270032269c06280a314ba269c4a48021072e00641cc868100fa41e438680751ec60a8cc1d599f825e1accbac58039502113626d98028297052c22684aab32b664c5308a7f1292) (q (ReplayFast.packedGroup 6 0x2b54ad68a290a92231446088c7107623fc9d788ed09463d8c9c889ee89474e544044387b3621d3c1b88373272a0e342518ab9125a2b7c276853b070e2a9ccc9844113ce255431f820731264ba4a8b88c12fe616fc2e388d30e6a1cdc9bb43878a7613b41b8863d0cce4ebc4698729070e26144e8c241129f4e54a3443878c7a253c9ca97d1119a215c1c3494f8a6a3d8c05589e72f9e0354a6c89b88ccf18f49ca88c111ce5104c49898512aa66f4ce544a386e21ce4251853d3362600c1b999c111a6239c33346db88965d2a333d80330022a62251d9b106e64e5433386db0882128c31e863f1546275c9de85131ec66744404c3431b89128ecd8837307320e7440484a312571b7436f998a89470dc49ca970f12fe14d42514809b3620dcc28985cf272a5a7237cc8d31182152236dc7390a7a0dc41b98951277a144ccdc86df0db6234c46099b28db718f431f894f332624e2333c1890e7214f41b88373272a081cc4988c10cce1b749be86da8ccf4e54c4988c10a7a0dcc1cc839d0cce2ad4ad68a1b0dbe1b6e469863d0c7e5ddc5514667a72a624c46088a9040e14f43a7851331f613d422788091256199c36f88d30c7a18fc552999313c5199e9ca9893118e23b44608207071a28ac46986672d3e1b6c2f485c70df24ddcc8d92e91ec66732404d39531262334460820707320e744e88a2b11a61b6426281491012033406789f2945718f431f89f3b3a2664cce649d1a72a624c46082070dbe234c31f89d11ec60d0cc8d49d1a72a624c46288ff13a65dc412049918c7a191c4f744ed87320e7436e86df3341126e837907d08fa421a1b9caed0a762744460837333622bcc52e8a2b09da234c36c939507320e7424d495d84aa03ca276caed159613b4571851313e63d8c4c8949512b926464f98f6309da2b8c39c8a510e5e2be44e888cd10ae0dcc57993f529be26424f9c4ed15c62bb45658513272a27cca1380aa93e727cc2768ae30e5e2be44e8837315e666c45768a9d3082257254ec2072a8928ae1b783751ec627ca4e8caed159613b4571851306e666c4498d3950a9113b6276999b132113b65658aed333a2be41ce839b299e2944398837106e62bcc52e99b10a764e541cc94411182234c36c849bb03a2a021b9caed159624c49ca838d07360e7432e8373299e66745288af90e621ec424d85311322080ca20817f118252c4ccf9725107e5504145951a89372bb41b9999d15f22b2c28f85770aca1b341ce839b272a0e64283849b33190dce21f8aaf09da3d8c4f9864706ea2b8c4e88af90e5e2bb43d883731596144c9ca85770aca1b34cc6853b07320e742a4981d337e2302276c9d115f22bb49ca84ed088a25724e8c37315da2b2c5718513087e2abc9ca83970736189c2128445013a668c4ae437395c60dcc29a899104822bb45658513087e2abc10189d1118e1fc4222895d019e626c54e49d195da4e542a5449b8f2e60721b9caed15962b8c289843f155e4e542bb85650d9a2be429b872f088a25741b9936d15ae2314460844b114222a427a81d309520ecc54e437387320e74ad68a2b0e5e2bb4565851312ba4db446288c1113622a41b984f502f6126c20e967689372b2c9ca81272fba12621b9caed26da231444d88c106e61cbc3d88acb0a262744576820715964e5424d847d2af1126e0938acb272a5f7424d49d1887e2abc576853b15964e541cb839907360e744e890d9090211fc95792a90852234c877c6d930394366565939513a210fc5578aed0a760e5c1cc839b073a4a7cc0e86d911a610a486c847d21dd4a7e1cb839921da11f486b4fffa5a2125494f4ff19fe23ffc1e79012ae57174c1a2972a885f0e641cd839d0f2e1e6421759e5a72a1c1c38486df33bd270630386330c4e575c4e054bba72a5d5446387f1040e0e5c1cd99e913a652ec974809d33ca2a6acf4d3952eaa233442b959d1ec553e64608889118a2284a7c83b303b210aab43c7b72d0d679e06780cd12f6664c4b459e58c4e10924a4c399073a1b744a452e9840e4ba2cf1d46f276567861a492feb3bf285c2e68a28b3bb0e6c1ce88d32bbe1cbcc2849f987320e7436e86df13f1525e1039496b3b715942b685deb3b354e4b7944ed8f6213b2bc9c2dd06255da63239792a7235da454d9391142d5da69ca85d327365da451459d78aee00ac7b180ab28de084c9d083170f1e4ecc17a48d5b38262749ca98030b9a2352ceac7cb2a6167061cc839d0dba1b7cce059d38a7e14f456859d187320e7450c95ad154966e61cc839d3371673e15f80aa9e871edc9ca8399073a1c1c7a189498dbe2522ce6c399073a2724ad689e2b3570e641ce86dd0dbe66aace4c78d2741669e9ca8a80b34b030c0e259a195a256b451057cbaf96230acccc7410edd661e23a92b2b2d711bc86d595b8f7e1ecc5785921b2b61224238925ab1a7082c0de84e183d605ca24fc4e1093e044434598d308b963de1059482874b21741d254ff8f6657329cad4ff272a2a62c4ec36f06ea3d8c4f5585195be533c5245395a72a2b02c01c63d0c7e2aaccc989eaa9ff53fc26784c9152153fe26394ff30062b4ac1dc0cf0c7a2cb2c01cab509aa2a4abeec1432ead5ddecc989deaee709a416756d3830265aab67c475091649c2669ccd330ed2ab631f8aac91eb232443c88f4abc73d8ca379446ab8b) (ReplayFast.packedGroup 6 0x43c1b983870d562acc2158af0870f04241b9839b073a0e1c1f68a49313a6704578843f299e1eb45758a9915be600c2e6853d0e5e4d121f6c38707da10aecc98373272a27dc220843f12c22bdc55084298b9a545a1f6d39506e6043c28f85c7118a23fc3db8387334e043c21f8373272a0e641cd839d303a139c36c878f0f3e56b438190f7087a677c1a181e5274202aa1c3c10f02120dcc9ca839b073a2acc51d8aab299e147c2e38aa7118a230445088ff11520e1cce886dd08960e3625581d329410e1e9ca831f8dbe0d1487b410f82120dcc1cd839d070e28fc56794cf0f5a2ae429e872f100e043c551831f1581043e1cd839707da49bc1f6939506e62b3c1ce839b021228fca678ab9158214542e388c1111222a4a7681d508561cbc278810f0a7a1eb41c3880711a6190c32088c511fe24a41c684290d521a8c467880d10b6225c1d194f908b910a61b98acf0f5a0e1c9ca8703079e2a421f6cac107da25fc9ca8373159e0e741cd8109147e533c55c85150b8e233442b853d0f5a23043978387100e234c32389df1ec6678450086430c82230c47289290aee1594366838d073210a442488090e0e3d8c10483730f5a24a41c686a90d46233c42d83a3075600dccb44849872e0e649364809ab8a1aa4351970887db0e741cd8109147e533c55c853d06e62b3c3d69395158214542e388c10e5e0e1c40388d311864eac45485770aca1b340cf94190a6e0fb2403c36f06ea441a1f6c39d0736042451f94cf15720fb428a892906e60e341cb83990c8610a495192dd0d521a8c46797ff0f17216c9af46679526112c54a45c78f6e1522194c18f0aee00ac19494068b7f09fc3f7437181560d341b94329b3220bc2117c399073a2904ad68a1083b71e5c3b74109845e04241b981db131625fc35599950f5a1cc419497df0eb20d6e0e4835a865304241b981db131625fc2e38f6312d202ac12f896505820afc4c7959b126908be0ed822f2abe0dc45608adf0a320ca21b8c22f021226c41b981db0f5a1cc49ca86ab0a3e529a117c51106e6076c3d6873106e24e54298822f0cce0e1c5608a1b0a7616fa333c5110a620dcc0ed866706511be64c88aad13ad199e28887310d561eb49ca94a68b8f1cc410497de8653076c1b986ab045e1cc42bb856506521b341cb839933822b7c512853d0312060c50285c709ea53b43338aeb087e2aac37c8429255211fc383c14321d91be63d6873106e2234c48697648ccf1aac3d688d51531171e35587ad0e6222a4bbf45bf863e2a8c2df885511ae191c2e389de845f0dcc0ed87ad0e620dc49ca8399073a56b4ce9822f070e2b0418f8aa30b7e235c32389df284e3d8a2dfc8c90a910c7e9ca9993088210fc4ef89511592624c31f9484845f0e641ce95ad33a60dcc0ed87ad0e6215dc2b283290d9a0dc41cd86ab045e2b4cce08adf3232112c43c92e325a2235c2149803155610fc575422f83b60dcc3558399073a56b418f87ad0e6208bc56881890b7e5f7c3ac8209121a3d8c41f9535339916fe0ed873106e626d4bef82070412673c4a9422fb3a6076c1b993bd0dba1aac3d687312fbe1d641038209121a25547b195df0882279c3238aa683b70424194837307320e74567899503b656b456d8af1277a666c57341db83b60ca4084999b1329076e1948af106522b9c29e8a2f021226540ed837312922b3c1b887b70a2616fc46088cd11a608bc42b85c79ec60d0c97f422f845e27da2dfc7b71261076e1cd839d0e521ce4b3c8ae6821316fc084832906e62b3c0ed8af104064e543db854d11864eac9e68a0d02fe15dc2b286cd069e069c09399d68b7f0dcc194810915e2080c9ca87b7159e076c2a684ed919a215cb8e422f8c8e18fc559843f15ed076e2908af08213067ccca83730f5a1cc4194834f272a15dc01584ed070e0424c5382f314021d640c18913143623fc38383492bc5042627682f70212080c56041098212670c2768aa3070e0dcc3d681db13be3d8c117863d0c82190cc8484ed15923d8c49483730f5a1cc40bf838d12321d649e395d90d46234415e88dd12a25344308422f8f5a1cc40bf83710f165e04403885710921aa40d494652e6243fcae541db8e620dc49ca864711ae23242a68ac0821313b41c383730f5a1cc40bf8371071a664c220843f13be254456481ff019a18fc2df81db0f165e04403882f10921aa40d4946527860a84ae5808300720424131822f2ba916fe9ca9357158113b62bb856506521b341b986ab072e0e74a15873106e61eb43558759122e201409394671ec64e54276816b150113b6a3799db30510ca6cce832889470e5c1cd863325550e1e1b98399073a24aa194c373272a0e1c1948adf0f6e128c4dc82c312aa081c2a888cd10ae5c7453f44a38f6e10fc55384a3088a2552251d3952b86230446693af10ae61dc7b1980513cd0ca61c3834f00560084013843f088a0ca47b180ab01ce0ddccd799a7033a139c109889486530ca454c844512b20dcc9ca8399073a081454084e72b5a28942e997228653128c194897f0a2e54bc12043298a6a0ca2251c627272a0e5c1cd8513094614d421280c3335e43a2251c51306e64ef43db843f0e7214f41b8939507320e744e899ab12f62604ad6896d10123d8c4b486470df10e1e1b9939507320e74cd8838715922bac57093bd0a26))))) (q (q (q (ReplayFast.packedGroup 6 0xdec0878577005600841cb80192f864c2417985332496190423e8ec93389190608793950b7f5c44560453381da15dc2b2871902761c9c36a445d9ec651ba1f6c42b15d50dce087839707320e74920923307a23f32087c45d021e03b453485be821f0fb4087837f08ba0b3c220845d0a664e541b983ed04125cfc46388ed0f7a043c37c973888bb043c320845c8a67043c22e80ed0a6664cca378641b3260ad422345c78dc61b6a2dfc10f07da0d04514410f81da4e5422e83ed05860adca3799330a6608243df97d1118e1fc41f68373068224f408794f28a670fb41a08a2488bb14cc21784a508ba0fb41b980ed00420064cad834706822814512993302a651bc15e807d12b25f0c03a89aa8a6710bc22e83ed06e603b4010839700320e641ce994f15a60d1c1a08a05144a1b1cc99946f1582664c15e8aab00fa25641d980751fd2401423e8ffa894b15dc2b285730ada26f222ec5770aca15cc2b6845d085e26f222ec45d094a10bc57844a58aca15b42ee842f07da03b41a38341140a2894251c6eb065111762b285730e9e18d421783ed0f6615942b683730bba0dbc0768399073a2bacca785d13006183456992f10cc63d6c96f88e7094a6772217c3ed08574e54bf84429887a111a1f6ca1501d90c3e4a68205272a1efc2a8830f118e2a343f8999310b2274a1b9c37301da008400c807d153228549ca8a91068e0d044ff8a1702a65f0ca34897687371f249d0437386e64e54bf88a9886e703b4c1a80aa86531f04bf6431f83c64e82187c0cf1e1d090642c9529123508be1ee91f2821f272406680d5127a110450c41098dd60cda076c30f01da043c4bb8109088a2a6a084c441151a18f41b98a9902122a54548851b336d043e076830f045e262c1b9844533622bacc0185cd0cd2043c479885729be0902117c31f07320e74c0e810f065208bc108838b07320e7427395ad0f1e1b64087862706e61edc3a0939501565f4446288ff07361a8420d876e87374e54cf2839b0e050ca622283730f6e043c1178741272a0e641ce831f09ce6074ad686d90f1e0ca428885c7118a23fcb7880ab0eda10ac35099e507da0e6e1a199de8653556c087431fa72a29e2117c441021e66740848373272a29244b88a45146e28ecb4388c51182228447f8889048208bc2228a4c845f042452483730f6e4e5431e977125aa08ba187c0ed021e04241b99395073614cc22093f53396111451f8a49148a28dc5268a3b0c0e66c428990b50b9a18f4b8240eda72a0e641ce830f01da2a0427395ad021e042429a84a30652268a076c10f06e603b454c894d0a6a52ea076c285033e043c29a80ed021e009c2b98447332616fc18f430f861e24d4214841b131625dc1b993952eaa231c3f888c511fe081ccf38399073a10acc0e956d14d910ae3c7810f021225c43a0837313161edccd593950eda1a842e987028853262c49a897706e64e54baa88c711da043c1cc839d08522a044e09567303910a64c5893506e64e54baa88c711da043c013839700320e6c14280c5084a181c31395d7131d0c3e9ca802100320c3c2738c9a861f043c1b993950aca0e641cd839d2b5a055426286d90f1e1e7c3cb830f0a2210a4cd8841b088e664c21e831f018e07b40f2876d06d21a842f196f102de02ac03782010856677c1a18dc52b9a2562215d9b106e64e5438197db120a0d0c4648a25216a28a2214c30f07320e740aa84c50f2e1e3c36c95ad021e189c120810f0eda14441b993950d420fb4a1385d315310fb610083730f724e5438189051192171cb918a24870f033cc4d430f87320e740aa84c50f2e1e3c087955707320e740aa84c50f3e1e3c1cd8447332610bc21e81ed061e0c7e0848373272a292451b8a4d128210a44e6430f888e664c08780270ae64fcc3b8863304fd043e1878af1061e043c084839b073a0c7c28c9850863f043c1b986ab0f5a0c3c1c3854102124e541cd839d14926274ce094cf15be1cbc3ac8913121a23fccee90f70c8e27ac1a68f62861f10ac18f845d06e60fb47b19395061e043c28f85c7118a23fc1a690f687db0c7c215939506e6043c187851f0b8e231447f83ed08ba43da1f6c39d063e10ac9ca8373021e0c3c28f85c7118a23fc1f687b70aee1594366839708ba1c0ca37825504963e9c8e9816b215d11761cc839d2b5a04241b986d90dba27e4520837185ba546218fd39506e6043c187851f0b8e231447f810906e20c7c5084371a72a0dcc087830f0a3e171c46288ff063e0e741cd94cf272a043c187851f144211747b1837f06e2371222ec3730f6e0c3c08793950a3e171c39799a711920e1c2a08399073a1f6c4e4864721de235a215d39506e6043c187851f0b8e233442b88c1275e231447f83ed070e04242bb802b07360e7417b99e11ec610ac178845d13922844a678a212a8e25b4a4590aa88bb1b7c19f90f688574e541b9810f061e147c2e388cd10ae67840558f6304264e843c799e2861f0fb41b99395021e0e741cd810914aa533c57385130b8e231447f8f4307320d1451795ad061d0fb61b9810f0d560e741cc8aa107da11144b0830f2b5a10ac517430f95420e1c08785770aca1b349ca839707320e7456d84e707660c3a215c9492e550fb6550939506e6043c1ce839b02122954a678ae70a26171c46388ed070e2bdc31e9800870f) (q (ReplayFast.packedGroup 6 0x61da4adc0cf2b9924f653e87bf15ea292c4df85670aea18d4111898d20ce148c49e4959a362499c123914092ab52fcb4d495392aa2b744a9898892ab25544c1851312f9255628b8521156d254e28d8abc92a3159c110856f12821774c14494f8ace15bc2ee894d844260a23afc0cf0ebd252610297fc821f0d342e7810e9283007c00b807c9273181c14b492981ca196487e489f913e4c7a46bc2211012411412390649013088411182872322091c8f34349869220243038929139e19f44f6844113aa27a431e820930850d264948349058d20261a48929058e088c1a489970206419a1a4c9e91272259c1a48929139e088c3df88d713ea20243e1862913960a5c04e980d0a22145c3b8873f13c9235e49489cf0f7e24e44b38201044a088c29188d713960db41b389e50e52647ca9e809d0c0e494a46bc929139e24e44b3820111ae24f604e980c92730d24485c0c30c56494a46bc3491252273c92986070c5227d4398953c90530894403d297229e0c049064349900e20a41a498bb12cd0d264038225062a27141a4812f13b50d264148809139624a44e789c5040227b43de8349070a215440294670a2220a440398669053201c49489cf13ea235c4b38201127227144858855109a201441f893d13ca0db44e595cb109220a44f44849824e0c0c424493d9252273c100890b109e239442a8879100a214441d83490442060428e872f12624fb40d384f513e20c0c2249933329e271cab889e09273201c112831491af201c112893911ae0d2649489cf04420d2419d89f13266271a49cc9f513da24f44e28929139e5a6c49c894113961cc449489cf0f7a213c47287570d66276a49ec807044a050c18d4807927a25244038967044a24aa403c93d13ea1a8449489cf100e27944a68930900f24a44e789ed127a27d435087bd06da272c398880733b1253648c88572de525262bc85670da924c628e95c4921724a44e782250442242c19d89309283089411190aa927b088c49e80bb0c660a5a49ec929059d24e61118607126b030c14b4929844a08844948931a88e271a494d92b125124b63d7860d0ead24a610989289257050c189492993e20d1447989ed257e61f2479c7cb2741235e18a89c491ab4afcc3648cb8f5e66ea424c225326e45521b6c19b06d920a6291820328ca5ffc9b789cb13ca05ec1b64809844a088ca2848078a4a276a329c65305611d7e3dc95cc8ebb1d7c3bb875c8fb71e5c3c799b506d11d2625794f08e0f01042c596008e0718045be46f98e221c5c3d446dba6f20e9a354cdab178214746cf4667a9e2198ecb793b28c87124423f92548c83193c95045bf8dce16ea2bbc041021a4f4c1d444579b1a34c46c584571a0515ce8e2939313fa269a2b6c1e530d51596024807c894b1ecca9c838288df00643a2874923d510be4af8075153d10ae244847325650fb6242848308de4ae21cec51b0a4a14846f84399840608040ff8b4686db0894111874b06d90e5e10081ff12890dce291875a821f1ef4b5040ed81da3f5c1eb927681db0f441e78fe2803310bc9ca8a81003219740878565072e15b41ce85dd15322b042e8923924ae129423f8fd102d6431a055c58b075100ae08282d0804f0f5c9184021a0ae0f3c8294019873200ac013802106e60064055857307da110c15e80ed08562892076c577045a03b22bbc42b13d503b621589eb021e03b41ce8aab1db620a441d95c125c915ce50b894d08860af454689d301aa191c11682a1275e21344658a98815702ac2b982c5129915ce055802100320b141f6c07d0aed0e66015802106e615b411f856512b61774187c105305100ae074802700420dcc00c807d0056285c2bb8a288057006401080e900fa009c1b9856d047e043c0158f9b045a274c7b180e9061e2a62015c02700320084074807d0ada043c2b2839707323f247e583cf265e3f42013c02106e615b411f802707da03b40158a9908562852015c10f272a01d4015895912a208b449c8f631b8a1444cd643ed942e01d449e4027a72a01bc076839d329e0dcc2b98443057a0b1405580270b7e289450e8a1913921efc1f645bf804215b411f82bd0732110c037810f004e00ac122822d13c6275c1d991348ae701bc01083730ada08fc2b2839707322a6c2ee85bf048a1c32015c10f072e0e648d383d12349009e010856d047e0af4087802b004e15cc00c8a1713a608b416189a904fe60a488586791f0116fe8e396bf07ae470a2bbc10f072e0e647e48fcb079e1a047e845339f960f3c7e844a5821e0e6422ec3d107ba491a1f6c2092ed10dce076939500420064c99845d07da0dcc5368a8900f90dce07686eb28da64cc22e8399073a56b408793950aee00aca37864f06e62a6454884a50a660bcc1a7978d0cce2a8476a87268a6703b4c99815308ba5f0c4a78976894b03b4c99946f00420064a61437381da64cca3780210032530c29980ed326651bc32787c70dd651b40a9845d06f615dc0159425281a0dcca1087a9094a0bcc9ae87270a6e3f4ca5e44a581da043c9ca85770ae60e5c1ce998f0c82463c363874d2aea106c20e8511056e48ec15198571b8a1292299c0ed326651b422e8399021e4e540158397003205ac29981470622492c2df8373021e0e5c23e92208a6703b40b5837302d264cca37864f0dd651b40a9845d0732) (ReplayFast.packedGroup 6 0xb1c167890b0c560a5c04e808712e6264cb268932810f029415e8299003e0b1c16782230c560a5c04e865d016e0e5c0438a5312be05fc066826706e603ac4a6897d2c264ccc3094373803e2a1411287ed0fe24eac42981a50702049c1a383131411099e15e808712be03340528a53003e2a141cb8299058e0b3c111862b052e027413380eb0fda4eac4d88f5484cf10bc043c01f014a0af414c82cf0442021c133806f06a5099e15e8945019a28c41cb8299058e088c167862b052e027407587ed275613dca634087803e0e5c05282bd05320b1c16782230c560a5c04e80b72de6647c42a87f306e624fc06680eb129a17c404396132672099a1b9d6f3109a20fc42a87f3100a647c00f839707260af410b841302fe572caa08523034a021cb0989570216220406680eb00e601c43eb43538d0260a205bc0a5003e0af414c80b7134a270c4d089bb0f66567442693af13520b1c1a78edb06a50d3e9d782bd069e55441a9c44313590d3e1128221057a08b44cf89bb0a760a6caef86d9066508360c88531041902de1a780a5003e0d4c5428973146229dc05b82bd0532144428a8a710322242c1b940b7803e2a143d88731057a0a641108223016e0a5c30395d9122e21e4a828a71032214c48de914f041a091c1678679252502de15e809d016e66a44a24353869e02943ad8a5313262bbca97959d109a14441a9809d070608340c88ae50a262b321a9c7bf0a760af41ba82250442088c4249313208a412c827822d05360d4c516896511a521263df82bd016e544c4af475b869e1ecc1a4884f11ca1d6c42480c310c525f6110948090930d3c3d98349109e23943ad884910c7262428f897c9093088c14b87b30692213c472875b0a2208941109313070608341988191057a0884424822d081a46da424ca230a2a287a1c1c223052e007c15e82990c560b3a1a4c22504420e0cace83488eb71ecc1a780a5057a088c424875b0c0e0a5c04e952f131202dcb26895690931cc4a978a4686e75744167434f814a007c15e834f13360dcc0ea817f1462291cb79852310aa21344278805275e23944248781054208b44b68a0e90931ecc112822313561d6430386a1052e02740d5812710910dce00f80a5069e266c4da8855122e5bcc53b83732756230cac74373844628c453b87310f6256f44318372936b232400f80a5069e26d4ac78a76936b20144cd822504465bcc42788e5136a291c29195bd26de027409382970c0e5a443508849863627ec8588849224526d620985230a4a2af24cdc225134a26844dd87b32de61cc40bf852310aa21344278805107e23949b795cb0eb2049c18186a10636266a4d4c2bd05320b22459c2bd0532088c14b80bb059d13de2928a6488275bcc42788e50f6605fc11195d910c6336a1a7c01f150a0d3ca978aee869f007c5428201044a08841a78a2d2ea22b6457797ef099e2a7a1a7c01f150a080415e8221045a0d048db8381109a4ebc76d8ab113620fec57240a5803e0894111836d06ce0d944c8872902f6063c2098a85145a2b944c98341014a0d3c4d884f6869f22cc42b92ff15dd029615e8413132228b4116834f014a26a24d8c51715dd26a61108223232244348e093d90b124d0446d9348814b0d3c2098991145a088c1f582bd045a270c00f8221052a4644886904527b24f944e1803b057a0a6411082230c560b3c0749629014a02148c94413803e0af44d4822d082526a6112822306ca063c1b3872913220db4509899f143e26a44b544138442104c19e91a29353080428e991f10c654f2209c01f069e0db4112822306ca063c110919102f60af4209897313061ecc1a0838310aa213443c93af1db6200448f94ec900314644be4413844244341119191069e20048e089a9237a104c21091b7236a4f649db966a93570804a9e49a986da263a400c36d1002263e292851d156d200600f834f06da089411183670e520d940c7822123224664886898f0c0e0a5c04e817b100229c43d98cda9003088400f834f06da089411183670e520d940c79191233244344c78607052e200404e817b035202ec1cb4801844608848c8834f057a20049d788a91db6247ca0c498f934a26dc4b183410a3a0804c8f84a52a7600ec180858d315e4fa200fc2250446007c1b3878d27f1007e00f82bf13520af44c7822d044a08844d0894f929e266c16a91989353263c2b38575003e0b1415f8635057a0884111822d1319269e8c882892219263e4c785670aea007c16282bf0c6a25b4516899f0c1a26524d1c225044249ea4cbc2210446464488e824323b12656110822320ce47048a980fd048a3f924c7c5670aea007c16282bf0c6a0af411189bf131e08b451389911496097c88e894d20ce090c07e8fc693230894110822306ce0d943cb9742931f0884111898da322443414491c0931705fcccf4985818626061078bf890c7181c431494d8442088c8c882452239007e00b801f00fa159c2b7992b0bbe25324bfc96f014624fa4bdc2bd0446097c7d449718ace15bc2ee494fb25625c2494c29926cd176ec9585da86930d04a238a22857b24a41a48105057a253a410d1cf104125de2e7866892e30894b78923492db08941109446928318cc04e925292530d244948941088d25a60aa98b09283088434089413051259e29089ae92cb1b6419c49618f66))) (q (ReplayFast.packedGroup 6 0x25bc0d58029050a265c15e82210ef618fc323829b149628e41608629058628c414b820d013a2154402891f265246dc1fd8a4281ab00a40d582150a76265c15e8375044a0884131837323320d4416c80d50c7e191414e82172b3a0b5c42a4217803e085cb788a7c842f08848868285003e1d3c10b82c10c52249c13091c081ab0894110837323320b544cb8351057a098c01481ab042a14ec1ba80d5054220b416bc1df0646468a06ac029003e18cc11082bd132e03548868029050a007c3a78223052e47042c4861511b6238c43388192c4659ac8db841123690b16ace93b1054109862c49376842b0824103820312e60afc49941ab805225b45118997057a0894111801f28a2291c13081ab042a098c49782850e9e085c1108295045a466488691c105b20b5c16a8589058a3e7407e89572de229dc9bb83410c8a4852162c589057a08b410b8253006a08a440888130f9e233c46e80d300ae1914370860f273220bc2d34215857a088411690448357250400f40bb844244341129199050a007c3a78217044618cc14b91c1013a02ec2f58589034a249430a810b007e23743eb4029861e00a411081ab221900a618789bb12c6088c00f82bd004a08841ad81ab06da0b1410a89bf0c7e259c8de8397105a0a840638413232a26dc70a8579005208844d7846b2372112c44a89b2882714bc00f439791920e0e10193ba86db0af44d2959d109a4ebc76d89ad088626a21adc30f044a088c00f94511342265c15e826306b60db40d5c2bd12da06aa1b6c017004a03141128223003e51444d0874f04424664822862723821624a7282d512da267a1add8e305790d263948770861f265c1128223003e514415e80250442005c12f896f148e0c3c14382890692031449f9067208a033414d867d14961eeca2a4349803e0d24313899486930894111801f28a2159c2b78103069228c41a7c5db11ad0d2615e829906fe0b22187c2bd04be009400b830f02060312187c223003e419c3138267844a088c00f94511496088488682bd045a283c4d188d5149d06ae116899e814b007c3198266810f091c2ed91e6803f06ac052834f061e021c00f82bd06da0e0c12f834906b50e0e4b78523148d0db627b897286930c3c0d5834f0692021a1adc1ab069e0c3c0438285003e159c2ba82230c6a47a4306893d15d10d2615e87b3069221349d7883f2aa210fc51c95bf12f106ae0438285057a15d411181ab04be44741ad836d0172412c1ab880886db0af40438285003e0b1e14c82c686b7088c15e80870356097c052830f050a007c14c906723d2027405c8751059a10fc34084192e2a479c8ef91e1079e2964a89894a83570d3c18780a5148e147c51e40a5810e0a1400f82bd0532088c05281ab30ae02e416341ab810e007c1a781ab1462029418782850ace15d41ad96d125290d6e2988a4714860824a9d41ab814a021c15e822304be47940d5841b23d106ae15e8087050a007c14c82c70446021c05c9856814b0d3c1878087050a007c15e80250446005c052897312de097c0d59857018a03f44a6897a83571cc43d995d906b654f2052c34f061e021c00f82bd014a28c412f817f06d902961a7830f010e0af411196f310aa213440293af107e56fc1c180a50516615c14481ab229e108c5238a3d228a122ca1340a5810e0af418796f3109a4ebc427883f2b7e0e0c4728855100a0d3c1428225004a005c3ae86a108260e5c062897f014a4c344fd4413861e1d74350834f010e453c4148287014a27ea1cbc087132a021c1a782850aea08842108a47147a0d5ca13848923b50e0e1a78087050a0af42b385750446554451c838323d210fc31a4383869e0c3c0438285004a088c00b860d30ae292c22180c486db56fc4238845107e2014415890d313e232c4a28a7d0886554452f434f861e021c112822306da0d944c8818f069e0e0c50f896b04021474c8f8f832a750e0e112822306ca063c1b6830f072e263c1c14397844a088c1b2818f010e0e5c04e82bd069e0c3c3d9817b06ce1ca41108cdb082608b44d34413aa7a08244c44397810e088c14285670aea5b4483343839002260a1a7c01f04462644509808704420d3c20f898d06e708b415e434f810e0a1415e85750442088c8338357045a235c886430f861e257c04382bd050a15d4111834f045a28b44c88a5304be44744a682471f52479c07e835720cd0d3e187895f010e0a142ba8221044644348c88287051241148e080fd06ae60a2187c087057a007c14296b8841b5674c3b8956816f0cecc9340a5844a06ac3ae81272b71021e04380b7014a007c106830f069e0b0c4cd434f857a099c303834f146229f431f87af06e614749e0958c86e703a453b852304065e5ca85950d2c2600e429c8886869f099c30382bd05320b241a78a4b08261494562434fade6213c472884d107e08043d982bd042e18fcbf585c90ba2170c51a84130a3a0e4c39895cb2a821d5c34485f12a86584a187c01f041a021c15e8a851386080416188b315ea181c31f97eb0ba22a7a106c087003e0c3c54289c313260b0c459820d15ea181c5728aef159a082415e863f0a2652b2187c087014a007c15e8299061e26944d082c90f66110c1a489ad109a191c06a834f2fed0c3e2b3856f2c8e08841874267857a0a6445982c8810f007c15e82990446) (q (ReplayFast.packedGroup 6 0xecaf8430db16a002c186495f8a8a151cc8a446d8d0e1a24746846d1ce1254e5858b050a2a2c1a09bc13726bd150e09d897912da07dc0f496370a8625cc4af879303d24e84c26895304561e840fb833712f225ec70982451ced25ee1a68d1692a7254c4bcc6810a8e3a924a9c9531c1a25b42c9944b12da07dc0f4963692a725b40fb81e92c6e25b42c9854312be254c3d3879b03ee1e4c0f487a12842178c19a8979116608fc008801b289a10ba4bccea1049e39aa4b9c79b12e61e4c288877112da5a5c77a841708ee3ba24b6c7930f3614444b9896d0ed525ce4af897912e65ada4bcc543073a25e4289851917bd25e62a1839d17b6147c5ec496d92f225fc4bd969912fa124c4b6497d9cce12444be497f88f211dc4bec4171e4125ee7a5848f082e3c4a4bcc95f0a221e6c3c989730ede5ada4b9c95f0a8625ccb468bce92e7150c6e9496f8b1651fcb9d496d9cce11e42478e5d282639524b5c4d31b8d259e38c944c92cb30d428a8c2c92c7147c2898c4092bf07c428881e9038607044b1895f1b9a5a642a185471dea1064207841f1dd23bc4782847709d65b1c6d98dd52cbe1d4c75d8f09022e0c446c696bd07663bb24afc1f10a2207a40e1854312ca10642078ee912be3bc24b2c51103d207c474481c092c714440f481f103861e6c3c996a892bf13ac23b8dce92af1bacc9987250b5e54049d1817526224f2a4a8c46b0d221cec3b7494f8d6614943ac46518f3e1e4432a86510fb72534390467b9c2a3bfc1238e78863f1f6cbcc83350f1a0c7a337c67b0cdd253636486c10589252e2f1993326292516184947a92835a2c17a482f905e056425f493f972a147466f493d8146566249dc6e90e4124de87d930121bd24ce0668830925f4eacc4f4927879a41da492c5930da9247e65b8cbb099232d2487c5910c6901a603496c49217066c3a5978891eb028ca8848e1869e06fa46bc0990c0609fa46ac18f11a7082c0e048cb841650940de48b3a82216bc09d489f856647ea437d1550606448a431c0e3005921262a1852f269e50cc3d448458e62262a41ec181040663ea418c207293120be25e957d0dda0bc2415d3ef056e58921dcc86f077120a62b785af0b5a01b40164827912e2382409c73f0ed920266278ca3194a32340e58ca89003355c6348cfd039635b23f6cb89173a2eb40e58bb08ebb5f648f797268eb71e7c3c8871e8eaf1324bf847518b5e08842c98715269e628430082c48dc316bc2ee45b18b62621a36fc89f0b8d006600c92788d5b0064b6546478032657a322c0193281073600c81cc8c530064c8045f7803217da30ac0190d59183e00c98f2832b00640ca45f1803220f22edc01918ad169e00c8f168af70064a3a4579803262622bac019310914e600c952489ef0064c554443803247aa217c019303101ee00c807a88570064c0d441380325f8a208c0192f1d0e5e00c965886eb0064b6e40d78032035a1b9c0192b690db600c953686b700649c7435180324faa12dc01904b50d3e00c94da815b0064056433980324e5a192c01928910c8e00c890e861f00649da41c78032071a16cc01927490b5e00c93228593006499042c780324c92016c01900590b1600c857a858740ac82042a18ab24dea14ec82727350a6e2b3856f265d099e01e903a84c7410c123905683df07bca4e4029840600a2130c4850855097e28b88f4845b1b7cb9542178412646a10ac20526090836c138fa283571efcbe841898e7e5d820a4c58b106101e60a8807881ab1b94ad440d38f7e618a052c01905320af4a38408784065162014c7b12961009628e975a803f1a447ba401784460af4069801704be021c340867d23ce419c04e8103087e1064b8a91df23c20f3c4a58a97332e2a2a00bc08701a600a400f82bd06ea089411085351216189c10681ab2ace14f40c480a5126e03341038017013a00944d68647198e564c3f58149275e20fc19c891b27160c944cf4025887e021a00bc01f0052021c3e18627273e00942ba8017087e101a00bc087003e189c00b40a5888a021e05280d3057a0884111808701aa097c116919081ab021c4a882bf01a60af41128221045a253a043c96d12a20afc06982bd0ace08842b78223133e097c8c880872239034e15e8299042a035410b82cd042e08540694217803e00a480780d5042a0b1c15e40d581aa088c112801f28a2098404e82bd042a24fc0668a4b2bb6085a130c2250446007ca288215127e0af414b86070c52292c31f987f042f034c5184215842a00a405c82250446007ca2882c30c4e419c4d042158052007c05c8225044651442b3856f014a0afc133834f1341029615e8299014a0b2200bc029003e14d42b38017266e1092106c01f0f8600a44858627273e26da0d5c029121626ea06ac90b0051034e15e82250446007ca28893f149625b4507988f3256293a068d92b039d02ee1a0935a805300a41128223003e51444b681ab0176283c4b580d114261efc05287c30c520a5c04e980d0a22145c3b8873f143d034600f896b042a0af415f82c11276289c3dd95450a9e652c2888a1f0e7e5f3a05dc029035608544cb82250446007ca2882bd044203544b7820d017628c415f82c1127e292cb72822d2686094c88640bb857a08b415e959d058a21540ea80cd01a6034440280ba841b0894111801f28a2) (ReplayFast.packedGroup 6 0xf5c7b4482fa70620ba550c491092a47e254fc491092a461a54dc49113792a664de8495286917d62fa8a978e8a0b1254ad5550de20b12549ca911ee5249e493906b07a641c2493c3d9124d2a46548915707a6457a548c3d9079a45aa546c5130a3e35da545c6ad0eb52a260518be0950b0474a014a8195021244249923c950348dc24a926494ff123c8624a7d892a124c95d4a798916123424392c494ef29dc8708f7f07a243aa53bca7707ba0f3c7bd4a779ef20f5c86b4a71a18a499424092548ddf1bcc37782c48bff17fc3c94a6d85fe4822534d133227e0f3c89a49b3841626ca532d17d22b60f3c8b34a5f9f2245f41ee915a94bb07940f989cf02dd29667e3922107a2488a52ac09101cd29065208a5525361bfc9464a558dfa1c049484a5394a649dc1e9926c94a70f341ec927e94a34c049458491219d293e8f391df079e4782526d017254e3fd41e79002845f3eac526822f1f5929361e783d11f65292e25783c4938f271c9164a49879e4922523cd8f2f6a2ef2522c5790e3d290e0518baa9457058c0b481fa81db03b4515926c948348bc91586fb244d28fe5848b3b16d200a45b84a3d946e1e5c1944a3b8116031251cc22b1c2a25fc19789b10589271e4e39298946f1b1c51ac7c10ed928c611f85db05ae07ea517c7970f1a1c7a0dcc1b9036607ea516d849175528ae93f83dd1fb128a61058894944f48bc18590ba85d70bac1624a25a2a20f747c44a2382ca05b40fd477f86124552254d6890e46165c2bc44a78bb607ea080c117005903de08080f703f5074e46288c1114222a425384a90efe074c27a4157ad620bbc0ab8a149443330c5ca8ce5143f18f4a644a1d859246b250dcb11161e0d0c58c4a198ffa205a50bd57b0ef11ff601c87fd0fce5bea50ac109066e16ac2ec4a13a4aa068c82a4a11807659ea507d8d109b9283645384dc83f30a340fc4a098dd25de20f8c1f1039d281604b8093131528061ae829693ff25fc17849fda76664cc2d585de93f714144fb49f98ce65e524fbc5ff080d27d61b1828093e746241c249f186c60a0a4efc73f033926264ef8bea91a30de42378792827304340d1803913121fdc09c455d810a07e2186c5850bd20e4c275868711a215744408869061907c60f884d389b6134c66b49ef8f921c824f6d02d227a068c84849eb85fe0c1490149e9a23e40ec145918493cf481408590c48ef31de46128c1f09a230824f2c5230a2a2efa4f1c197032600b24f0c7210dca0bc24efcbf5099e2fc24edc4cf1951275e0f2952693ab0dec0a981fa93a75a2cbe449d18f6e081c03a9968939f04fc0a280a4939b084406d81fa90df671c4379092863f0b7418f49cb8b2261924e4c0a50561235e15188d680cf019c03181fa938f09547f249c5ae4e11a2181c3032df1270e4c789c1835e07ea4dfc6e909ca1c824dec9bd137e43e424790da937f11dc23c90e4937b43cc88149bb812a07ea4dcc731323926de10794828b1b163401f96008647164419197e0936b1b3409d868d0d1e19fa09dd7910d9901a609d80688ea304ec3a845b1827616c2470c13b11c119be09d866e8df304ec37c40dd827603724d9c13b32d926c609d9964935f04eccbc49ad827664fa4d5c13b3305006609d80188c2f04ec30b49a982766492382c13b0e0923f609d88fc934f04ecc0349a582765ad24d0c13b2f8d15d609d8574933f04ecbd0499b827662924cbc13b3141265609d9074932704eca5b499182765cf24c7c13b2dd5262e09d9360930704ecb73467f827619fa393c13b0e4d25fe09d955292f304ecad1435b82760d6a08ec13b02390d3e09d834e80bb04ec02e42af82760aba490c13b1241259e09d939c861f04ec187495f82764d3a3d4c13b27111e8609d93628f3704ec9a541138276044a3c9c13b0f5107ee09d81fa8a8f082cb6f81728a8b0d3426b8dc48a8715e43904527807600e4848446d8b5a585a0d0c8b90a4d04ee09d8979034107e69ba803b2bf907de2b585630bb907c665d84d1196d07a62678dca834307c42a281e912ce139ca108719024e06842a18e0083d307dc0f481770f261e840fc85472826607438f9607284107e60f88e3103f21e6c2a28e1d28425a64713897f09ce1a1c37b896e83e307c412781f983ee07a40bb81f703d251744c586f71c121e6c72381f913063c044af87192c0e3a1474f8e8108da11f41e8982c93171e844c18f0112be378472396993039260e704825503e1255e151829683f33a34b4c8e4683e307dc0f4945d1cee384c0fc81f70a8a07a40f889571dae139c72696991daa00d43cd86f713061c644af96071dca3b34764868707a250ea4c1c2531e0125fe7188e2708fa38724b3c1f703d205da4abc1f703d2131c0bb45438a86107477e47d98ad61b4a2a3c5450a8e37f42af8e6e8f4f008c140479b9d8a04ec4c5879b12ce260c4bf479b9316164c17b87a70f3607dc3c981f10f421f64bc38335066e1a4c77c85e311660b141b5871904ee255a4c1c4c7131604ec2c9898313160bdc3d3879b03ee1e4c0f887a10fb25e1c19a83370d26178c77c88b3058a255c13b836a9317262c73e498d808e051a4c5c3071e111f6698a87d91cf9262643388911d3924fe49f85230a2a2e4a4c1ce7d1da239424bfce91060a397a4bec2a3051e0b2a2f6c5ed1b4525ce020948892db)))) (q (q (ReplayFast.packedGroup 6 0x18ba49bd301126e121ccb54937a602661c49b5049a1ba43c423b90fa94a329449394acf959e29e2815d809253118be1a8862e9e0315c478050219a9a173c6a5501da57a57cc8be4fd39fa60f2280bcd810a2a35d2807cd4f1a9214546a350059b1e4d6c6a14da58a26147c6d24a03a51e280c830500388f649c27fdd0a13049189e319862705a13fd667e8d731ada1b7c6954fe3981e4d6c617462f9f660c3a30fc61f0c5d11ce239916292db1a244b64473a2b611cc8ac4fd99e8608a27e9d3cf0b613b960f58ee49bb320ac14b4a9b832a143a54cc55f290d2a46016811b823637624deca99137a124c54d4a65952229927bfcf7f24853f4661285cf18453f3e2cb89b10ec218d27d9c2330b7d3eb63b1873f13ef27dc2124fab9d1256b27d1c7c113053e76bdf86931713047c08d8b8905dd3e6e0e785d30b9e32f277ac7c10e3d2b26b8f8ac91de917fe35685368bf717ec2ff4f9188c665527c1c35125413e064c88aa49eff3dfc91c83cd248d3dfe1e983d924613d0e0218f429ef7174c2e88d7e95935c7c880849125f929163e08a448edf1f043b74aaf86f62aba317c62f15913de6a0185729eeb1254c944f7386ba3daeb1a82f49ed313fc2124f638dd60dca379c6f32a013d562b485610bb93d2e290851f178d2efe01e8bbe9e8700ec01f90209e43063c7384f1780c25b6238ec7970f1a1c72789cf132c491a7e3cf87990d3e0e5a789d90d2d653c2623b92ea95931f045644f05968237145ae4f018ac618d277fd2f525760f3c9694efda44648ac1e792209deb4b2424992c29de31494a854eeda79e22ca774d023007240e2772c1e303792a4e1cf8a9291a31f1c4684033890200ca41ec51710793b5e292975e8aef11fc2bb4ed5899e52e239dc73b32f917c600b85f08aeb082c2ba407b802e01ea53ec48d14f9250634989408e0f12543834ed18f7a52ba172c74505c92b5e3da8ad69d9b080c9ff4ec982a65f0a762c7c533313aee02195b699331a6c64c4ea18c46186474fc017058922ce11588b299a707fc669455b890251ea1cac55b07293a7609098b886e75e1c1b9442b802e10aa175d36b04665dd20c9c19305d52b3e2418ace94f33a7453c99589d3b4aec960849321b93a4674890bd08ea48ca6b3d60904e25dd24bdc97b19ee0d146b34acf89122b3a748c47109164302571cae304420cc254dc47b15364ae2746c56900364e8a744c69d2e6a4f5a29cd7870a713a161ea923085d7005c175836a9bb3047c0fd42e585ca0d9a3edc5d50f8e19143ed496b92d6376206bc01701ad2ee63e3871e973b2ee41a28b9c9d03433c4f5914c9cfb66046a684d71a850bae13882eb06d139e616384c09cef169c3b64e739b622f14c918d369ce302541414a99a86a2a64a3189bc9cdf13340f4c4d509b607a2735c4c91a89399e3d897cb0a9d2ffe6128c0b06862ffa72fc3250f2539761e79260952b2a543c949cdb28e084403389cd274539563e18770959315e456487610f2539461a58e271831393670781729c8f019c9d14e31932e33ba619cc331c62308426c8c449c63135426b8c249c4f0d1c1a681ce9c3b1d043b64dcbae22311251ecdcb1479384e709824f04924432709cf8904863e72707c719063938267048e0d9c1a45441278fe29c1b094412a8f889c1348ac89882531f8d336666c9131221a092c8a84cd999b2094412191be9c0b051409f802c942f131c50b4e019c2a380412482431c09238ec178c190682301241ac83511c5380670a8e0f048a39ca6fed2cb1f913786ab099709ba744ec92f82531f9d373660597f11841307e6058c21183e1d5c60e4dcb8af61b9c1944db38c92192c4a6875a9b4708ac11d88b39c2a22ca619cc1d1866136c6174d1798165c44610421987260862680c5191879336e307867e84b70da413a825a99b3468c123922a998b09148d14cb7832a142264dd14f1fc2094c94942d7b0c2613209cc47b0271026e0f5809b05ad32661b0811f05e932368289131050e476262bc36b032627fc1b34c418b2e1b325f8c59717e130b62918bbc97f34984129913c97e3265c3664bdb808640b25dfc04120392ec612191d684c7098c8164b8986f207ea576cd0115d92df68a8828923cd2cee025898e8d531aa44f297b5178d2c3e2898bda96174764898828924592c267c482891f5125162af856b0d9900ce0198944960b0d346c34af990ca4d7a57bc2c9005a044c0b94af59a865fc46c74af3868e350a578d85721112bbe8be82551f212bb60e7834d32912bae82c8aeb0516446a575d02d05124122574c2110822514a3b6c7c30ed92b9e34d831495cb073ccb98cb495c71bbc19a4ae18dde546256fc04f0b3103860f281f301c205dc0b9804700f92b2ea129873159504de24a813683cf079c0fa816e95b702541404ad98b222af2385c7b50e152b5e3db87ad1bed2b5662a8c99198a072c66c4ad38b16163cb99918c95a3265c3694acf94f2440a566d09720da0f440d64acb8b5e2652208c14508212a5e3cf87910e411ea61bc87930f522a5a564c5790e392b1696b92fa9583148cbea4abd936218d255cc59722e618d255bc99b28052ad603483c89567019c11c4ab1ae821192557c6ef0f252ab64a6871e9557018c11f4aa395463dac1ee97f494db450453690c8954f1f044c84aa5916608fa551d06b20e2) (q (ReplayFast.packedGroup 6 0x3fd67fa8d628acb017c2b24dfba63a1dd46fd4ff98dda4f7a529ca5320f249ca7f5d27d25260f3c93a4fbb86f20bb263dcd910b9e364a63cc705037931761e78fba98b33fe480383cf1fd51b7e62c8c5d18f61b7c63c52098f0252b2902c2030aa147ee0e193f11ce147868f08d4ea38f471c6ca51f9a9e24d64b0f51f3a81249d28f0cd4923c22eaa8f5c1ed03ca06f28f4d7111a85479e8ec81ef03f537eeab082392f76018c21e4ad795ae1ec43dd8dfa8cb7196c3c9486381be218a737c7910b75076e3c781da9bd339bc26c84cb1bd14736c0b8471091247341229178a3cb06dc0d881fa8cb722cc32d51e18052348a11ed31d047a2aba8efc69b2b4147660fd836120a946de39f9984a30f0a54c3a4eed9dda4e8a7fbcff7236e461a8ebc40d082545d64cd940a87db4bcc8ba426187da09828c3d8a322c545d695a847925913fde8c3917522b93fb697e92c308fa4bb27d0cfa11fda11e47fb51a5a34e0b3a784ccd50a2a33321f6c3ed1e12123c8d24f0987da3c249604ce38a26147c67151d385620b3a8dad1b52ff9471e28a8d8ca37b1e3c8de4699994e4d6c6674367ad165f241b34261a5ce0984962847125dd0d9e1b383650d325cd259ccb3916662d9436f8b62a38b173c33251c38b9e4e6a8dfc1910a1143b65ef851917b110a6206842885cb005c172836506a243b28dec7970f3e2a520f4c1e9099946e6090966ca36f123c23b917894a324dc52851b5a97e19923d1c7970f3e1e8c54a51b189aa329a5c4cb8905e125ae20691a683d307a44b551a79d1a4c743ba51a588f24ac24e9c9d32c11468e2d882c4a333453c84981a3205d46567af8255207946461189190a3270b741b8879706cd46460a98575281946268a7830521a146162af85690ad65b545705105849e09548c150f5a20a4386a3090f508fa43828b9d72125c24aa41eb92c8a2d72f3c0518b5c8f4f18041af87a71351456e307850e815f02bc4654ba789ce036a516d7f114592e765ce834d06822e9a89acb4d0a462bfa49ec207127944ce41c8675056143f60488a2aa197432c05e4c01982a31141a18c00a197050c05746ef8dde4eca05ec143119502be05e80af059250324ddc091137542f600a970a980b30140e7834517cd428605f80b1059114ce0b1845d933e55a2013c02708ba14ca4d7c4b1135d404637390108c9319243934a8ba806463a324c0170c92192c5454a4394862cf2844c7b332213e8e1af8fa296132c247f24ae795ce3f2a2f5c5eb045129fe54090bd14fe432a7e4cb112e222c52013d239004e3f2204dc1f301350b8ea0b836705c60dac01681eb03da01b282cd2391f92094c8994fc5856e558274bc91b049203ca114c5891d2e08a27c2cfc5060e0bf47c24fc59f8a0be47cc4fcb862a58bc18e4e859f963a147e44fe99a920d346d44fb98ba23122026c59b00993e8e300874c9e3322cc72344bb89762a12750d1ef21f9273611993b293133a8416848f3a0b2489a339c3df1fd1191610988f286b70554abe98ad047d09e6c9582d081c30794a4f40db9c1244d41bb80db0c0e164433c90891eaa17745198fa306ad036e850837727aa27340ba90a11072005c89a837727aa46ecc9980e1054a0a9c06d820b145205040a18177059209e413a808d2afe0d6c16881f72ba243e429a8989124a4c1a1adc7c70bae175432290970e41036e89a817521420384b0380da81c3038422291571e31038641c82d101c219ca06dc35b02ea0ddc89a90a101b664cc8dd801727aa414c074844500f2500410881f702aa053c7b0915b05e226247dc8c0b068e5bfa8adcf97237605d417b841100fe0264212851103f2384c88b435b86ee05d489a90a121f2036e41c804b22b6111403c821101b6455c1ad515b90720b44070934d0ce719cc15850f99c26413a850d92b22693d862d68ab483f35c6485081f921f2090c7b04fb9ae32428487c82f91f71455e54b85932f2944d6c9d8e08a23f389c6a6834b1945347e684897b09aa136468f8d7a9ecb447c7b249cd8b5e27348294e519c4e39445f4435b86b628327cfc2431f3d09e613c82b0a23f415c129902c980b0d2c19e8c04a23719643ba80e53101445689f952d2471441ea8d8ecca207038ca7e510193060b1287fc6ef066d43f6b9383c32dc216d419b4e8d8cb23a32808c6e90791374e6e98aef95de09448084e8d81ca0ac213ec2a321fa20e418f827d1d1a09ea87ec2a32c050cce3778332a1f309241ea83db23853c6650687c9306a4e8478c82ca82b7056c9fd50f3849e092488a50f18b02161c93350ef8bfa18044af50ed83da0ac2875c11b05e943a61518aeaa1cb197c3e086c712e92836168883901f60ac235ec8610df6283235bc6bd0aae1ada808c24f2021437ecd782d0a1bb5b5498350db8c6e603a86cc08d054e5e7286bd83f2285425e38a870f212d432628e8b64a1831a3c3b18924a16353c49ac931d097a12fc2db972ca1571ba4b4450a19bfa3f2e1ed83cd1f95425e187899712490dde1bb837d107142463759688a11338042c987150e1e5e542ee87930b5e3f3c7cb507da1c608e4ab0823b02ba62b283bc0a3265141d63e4906aa0e3047c1b5506b8f8e0b4282cd9612299289e5139130a0ab046c17950538d020b42827d05122620a349164b0f873a147c587504b8216043490b462f8dd6) (ReplayFast.packedGroup 6 0x41406e82b5042260a47008ab3047650942af96c093e3105c06e82b5020a040c07d821109ce602cb60856113e24dac4ea8a01200527c6108980b2d82157c22285e11f71025604a81ef0c0227c2801ce71052d1c262e687089fa342bc1218ffa98f7611463d40dd820a0372762c20926f92dd6966936a95a747a46c74a59aeae5c0c5fd45f58bea148428f8b8481bb040c06e417995a605e24fac49120051e9e110806b005917d6623852516fd0dde5c78ca3197651a465a4357802e17d215ccbef17ea2dd4a348be881bb382406e80fb088a0ddc06e8e090f4e17e41ab840d0836388c20b960501f6131c108816f301605440aa8fd10e3259f44d382b9137a2bd47098a588f4f382406e80fb088a1e9c1bbcec50e261c6cc95837710723d5451582a7012a27d43c94ec5888a17823d3ce0901ba131c108980b0e321c4c38d8211301664ac3d34a21af4e5e523d3c441042205bc0a8967d02aa079cc3985bd01f611147628415107207dc1538a850f4e0c643bf8a212fe23df46534ec58ee60c743bf90f923a90ae615c8ec52a7d431691b864321893da66a597f11b4d2ba66d597f11a9d26561158e1530e650944ca40dd888a037470484138e32178206ec37701f6104c515844515d23824b0385e10dc2164406e992b2872185c2208a1f812e3da495f40dd888a178427294f10dc216442de837701f628ac0bd82110226058c09384c7308220e4a1c86170e7e1d040ce80dd0eea419c9578c1f143e5fc49554a1f96fe30546218a1f18512ba61bb80fb082628ac0b184c7088a4ae495a92bd305217847aa829b09ca0d5c5748e8d258364ac41c52b38f76021a574c44503ee1784108991501b24afc99d8ae924e664ac95952bf8a6e33fa95ec4132c0e60a295cd7273266139a95ad6f1088a28343cc8fcf0eb6608451a52b1868e0cf45fe4fcf8bc260a27bed18f215e09247be4413863a08440b784c725623f3c14d8417081a104a7e7c211301605bc222875b1f9e1f243e08a0d30de651a7e7c211301628bc3ad816f02a261cc1bb80fb1f020ac47e752b18422602c222992b25610b0e1618245049e410a958c16f02a2053ca129873256228d41b582ed10de4ace83391d4a5631e64517931b14191f662af87d8a5471d2c95152af985e5fc460752a9a5522f027d5cfab26d54aaea2b8b7697ff2ffc68b52a9afe22eaa953cc430b9a3112951d5cf0816143a8eacbf52492509c5f4441380a2104a08dc11b06ba26a28afc7a30989431e9d990578f1e4e82810c15502e53f4622096e09f9f08442228839071661bc7dcc23b30513b469548da69b7f4abc6d44da19fa2174c7dc4d7f8e1a08bc1438aa29a33009c386830722e533fe2228441084a3d54cb34cb99f160f7c8af4c87a9e20ac474697b2974b1e5c3c68fce9747498486381a320ad24fe8ea985a8a3b14746b789db2a5e32e4267893e8a3b289c3548c870a3a2b04267833b1a32145c5d1451d8a3a0cecc19451d9a422e9428e8d1a990f3f1c1ea92228aff15fc95549db93b6328a516ca2d2552368263ec9552e2233fc3f687bb2da635546338cfb039635aa4aac801190e255463e4d6f98a632b467292a7172934766bf97111ef528865108cac99ff35646358cff039635ba643cdbf190e34740e58de698fb1ef49cd8ed118f93dee7bd90209aff4abc9518d7ea55f174c2e78da6a5571bec35a4f2583f6046c79251d5a306090c8ea4237ab5e08da954cbc118e23524953c63f29914a8e2e88da8824b07cc0928862a53f2d145a3851516992b0656097ae905f55f4417528f8b020e8a93fc4af13793eee64b951d19ad27fe7dd89fe957b0ddc55e527d864a0b2a8d1c9b123452f8e0518be2a4f311ec9194df98d6237e26ddc53b0a7e15046dd5241aa024614af052318dd649028adc471213139be3c78e6ea24348c465650ed928a58348ad50dd94722b82156c2ad14a93fb62bc8bb887db0fb47f64fb383ca07cc4e781729f23587418e4ce38836103428444a98cf212a2513ca2724511a161278f7c8a3330f46718ce90a32337a232c68508c92b2e86e877e955b540c56549a393462ab203dc07b22413dceacf877e959f131c5674937898e24da792c0951ee5195e32b8fb28abb0a342ae49fb8f7652a20acc1591f21025e04b89fa8203089408041578d26055a518c221146121263e0884887730e441dc425b84b60daa565c1e715952ab63758aac861b11e41864a39844a28e24e1c04b138526d62c989b48bef165c2fb4615802e1852175c2eb2e4d28f600b8a3c961f3c9458790ec9e130a8cc1448cf8c7218ec4674c3d9e12333a11bcc47187a14745bf409b8c62188417082370135388e335873f2ade388a939c77f2e264c1a04dc09b21fd49c62918c2ea4df463c87a824b215d08de11b8646a4db106c0e2525f810657fc9f28264a4a7176c0e1524997f62dd42918bf4a0e30bc483882eea48f42ec91481a320a1477e08b91dea47b4c2c91e51dfae26477c1765243ade20b42920c09b066948ee24498368f4f1e9c3c951e78cb203948f35235adaa5c4c0a989aa9aff37d4b888d7e944f453c18392968eff289c906877f21251e8e3c787a2a463081c5925215840e5d8a2fac5f506d54836182830721a93e867d093d083270bc40c982eea0f302941675007869a0d145984cdd82360bb249fc93f19b9))) (q (ReplayFast.packedGroup 6 0x33e216ac7ed15e6350c6b18d2519ee357c26782d524052bce57d8af31a2602dc69e4af3a5fe5c44267884d107e2bca57dcd11016e34ea579cd311b1a560c6814ad5b35e2b543f68ca7164e33446658ccf196a133c10b4ad58d0a2b541a08c971916324c7628c9495ab32b464e912119564df465449a18ece1d8c36389a095a7165406196c10a392b363b38763132e440250fc7d107791d7e7288bed039e2c345f48a1f0ebd2a2e6438774950b16543704a7193920b2a07fc04501fe264a526c809075528b607d81fa8bfb5df41d5437d90c628aa13dc28104f615a42fe837d061d1dae517876a94433a84ad64a1f961a01d45f549ad898612fc3c787970a1a26b24f8c0790cfa157c06d840d088e271410982cb0eea5854c34815513bf011c0b949c580f21ae249fd85b30be24fa37fd9510e021bfc8c549b58cfa263e03c82ca92e3500c13049559d1a111a48fc1610ae911d623a848b22b511d68ac8475212923f69c195cf2b1506060c094b283f32dec0fc8b7e908301e416841f983f213545bc41f983f221043228b80908323f44208b8300f22bec103973f119a215cb8e96f116ed23f65c28841170601e457d85cf311a1aac5bd484180f22bec103973f119a215c3dd992b00f22becc3b8b76861b168c1864829a46e54b489e480b807a202ca7548099e862efa400c8412de504ee2c9813a8fdb4c5c91b925508e24972266d32701dd07a60f48de9099909fe11182c904fd1f7e0a0813d044600b42ed90fc84ff0a0413f80a513551bce38c89b48d6f27144e9451d8a6a071203ec015003a01f2259c05b01cd11ce1ed8472824b07b40924473879a40021b0c7530d6e595c9a443319122116a161c52318350afe867906103464a2a108c7531b2907e65bf97f116ed04066e58c1881f712cc54240d7895e10f205cc97f1f461e4a03cc1051c0201e203fc719035901e603f80b900f101ee1b6817280f3041422281010bc207dc03f8211325603ec06b976f00f605d40bb80792752581c98995f526362a1429a892524e646ec0fc86851d0a247a06bc0fb088a040403f88cb028204f4b0381631456035c0c68191105217742c88cfe853713640e741f5a9e260a206bc0d723c9053e74890c281370cc4379951880ff041404d807f03ea500203fc105013601fc06d40ad8e46657436a407f8422026c0bb814f27524f5403c844505863d8428e8971015a01fa0fcd1bb324211cc8e6824f1f3d01fe04d8175028a111403c821102ee17840a9931b2c0e07dc2de829b00fe0a448eb407f888a026c108817727520afc15a8175028a10bc220807f05ee03a48dd8f970fbe0c4414b8f13084a14440fc8e131da20d8480247df82a628cca0b8fca8e1724943b1895e8a3b026c108817501c22cec15f898f056a004c0bb814f00f2111416181f702a60bc49d48a8526364f547b096070b7a11043858ce3083618ccb2e851d23751c2e51085e11eaa07dc3858a332f560a5a385c9251f5a257a161c09b00f208440bb8153056a0b0a36fcc332e2111ce91d84728cb716c41e4441187b60f647ca4361a6b639aa180ccb5194e333c66581e7899e5c420d6d93d19dd065e7d0824f1fed0376a21870a81b309441278ff2813703ec08180dd056a08442228441035a026c06c837b11fa51b4c9986eb13aa04047aa871b0dc253f432d85910036287c1b089de8203041470440d98202058c04d84e5035a037415a82bf020a110407d8211088a079c2de81f70536645438c93fb01b20c042088fcb2c62065c5154301a816049c26397131c0228ac0bd83010dbe20243ef92a91ed25fc4c598d408dbf37f456992a91ed23b4498592b286030c043428955068e2004a2b87ec8d0b3ad41a3833d19ed0c06b8b924b0d0a0c044aa4685a32e09147db41e78202049c04d84e5035a037415a82bf020a040c07d8285098e111407489f105ee60a470094f1047208ec51580530ad616dc0bd940b0652079c34286df0fbe034c7a5808725511f7e6a483411a091b7e68183411a851a1682c91152a5a16043ef8f8683cf009c3868aa3049e09448058ff3316e59ac64d881708161f9c5088c588203026c0d680dd056a041407d8211284a079c55981011c1e60a2080c0dd056a509410881e71566110427294532dc2053c15f8285088a04022aec6df18ed040626398290b7a07dc38c8a85171204042ae88090d0a3fea404caf319691576566880915aa0d045c58c91192e62cc64741019bfa2a2c5699717159a57ca04dc1ad01ba0414081844101f6084400b84e7301605542ae837b26d63a845ba89d51f5656b499d819b028a46e427e8101084a0a4404d455d888a084408280dd056a0afc0818441035a602c51682f70bc203a4538897b1a1260e45ce85213052326c8f7841b08161c345268aa3049e157462c4a71888a17840d680dd057e04142208285098e60a468e91ef004e4452516c5e113e34f2c161c239305106b607d810301ba0ad40828211082e27c40d6987328da2754b608a010ac2400a0d6c9f109ca102420a80dd056a0afc0828103088203ec2638211088a3ee42de81f72c0e1c649fd95ed150a5094284831d171206b44aa8347067a0b0c679495590125fc46b742c39f0a0d1c124824f058643cc3f681a3211906b60d68a2d14e22b4a0d6c95518fa5c4440487ed035a27b418590d69f73) (q (ReplayFast.packedGroup 6 0xa5a867c24f217543262ca9864a18f431c86950c3a186434c84990c784a242ea861c5910cf242ec84986e10486429a85fc10504f2178285bc71901b53a1674282caa1670aaca7e501fa03e40bc1829050a15f0dd43ad46ff8dfe460489d509b8cb20b3a84bd6c10ac657e2824c09f0f9d40161c980852d99400e349807d05e9056e2d7815aa003098ca0a8f648953165c25483250df13fe625796389f734a4c0d1906486c316141b04fb7884a10fcb594e9d80f261a474e899294fb29e453e8acf09224be27d8c58707953eb603e846a91d3591430687af11d13eae683831f1a693e8e101980e92ef1ed44bb4f9f8ad630ec11f4f97809234024e1c2c505b226c43b8467b8cf6270a7cac67b0a6525d611189749cf3161c9b941818a360602545c0e51515397e10990c69c47050c91a479d8c66388a34dc79d0d3512ee0f184ba8f4319ec3d0406380c662fa404c39f1011101606f8404855b018c1564e158bf239e24e0c017045638543e18e5e818b012c06281b50cf6270262bc20900f24852171c01705c528fe3a78a3e8c5f164c84b437b86f618ba0abc59302ad08f6110823c935f26bc55b437986f2315a568c59b15a13e1e3b08fac90931cfc4244e238a5e388a34dc69b23b1117633d845c8adf15bc8c244bb83e612ea7c2c93720912fe68828bf889e31cbc28a84f0930b14c44c24f69a1a24a1423f804d24e93d4e35698909e1f3a84abe4ed1802e082c9294ec5a372109275ac04f26553a463da87af1b613a16c2088388c5b18b416c8a94986b200469e45f583f217d49388c349cf30a44a3e4e6b851e51f2707ce0f0f6e1ee46a44e0f9b521efc6a64e01851247726fed4d730ed37a627381729b97381418e4d6f80720e9c43287ff101634ee00581329a6310c4b7e4d1189ca53c2682c04530d1340ec0f82969a03017c9b44cff80924da267ec61701b533ee20587748fa7015c3e995fa99f34dac51c972699e707140fc4cf18b2e01ac2dc83c9096a0f1cb1082210e2e26c4162868f2aaa1964ab04ce383e60cd45554c87a9e23a34c3d8c86858f0b1c8af4ccb84aa093c8a84cb5a3e23ec41e891ec9953148c864469f8d3e10f24d6c02d00d20b1cb6b89ac9943328491e92649943328492a847d246d328698584792465298643e8a60993b1f1c3904c95aace60441874b3bb29e2cea33dc1030cf531e603c82ce95b31c6409d4a9180f219eeb2186810cf529c652a953133aa1e445384a55a2660b424d9d22f24521d4c916496392c6340462347a58a6207121e5c03d079517662c8986f19161762336c7a50f221e7c3368ad8905f20bc234446f841611ba23ac475213523560c7837913260114a41446f82e611bcc69470b88ea0c1417c90b308e242da237c017214110be29a81c086cb2d74a978b40837706ec46a42e7a6e60214ab241bb828204f4173818f06f2082c0dd827506ca262c044930e86cb10bc173814326220d92217c20b06f2063c173813d028209d40dd808d012209bc4d980da84eb005c1a7842e837705040a1813d05ce063c1bc820b002e64ac52a846f06ca1c2c1b49383262a0bc47fc8723152e06ec64a886312f23d840a88a91087906ee0dd8141028604f40c783790416005c052827518f210ba64ac14306ca05041058079002e32544bc82c904de0b3264ac07901c20244259470b86f21e649f18a330e8a1c2a1b2c18f23be0d9252ac141027a0b9c0c78379041601e400b99332622275403380a510c62954a8193e32b4111be3e3846f06d2278698a89e088df11bc9f14c9397720b42645c71b0e262b62173cc93087e063c1bc820b00f2005c1738c8b01ca3a34515897904d242844db82d09917324c21f818f06f2082c03c8017191628ac4bc90a1136e0b3a645cc93002e037c071836d13ae324c071801701be0db40c78379041603fca4142e79926322c0c7820b002e37eca3689d505ce218c0a080bf2905324e0c78379041601e422387c711aa05ac09e8143028228ac1a9806706720ab43f78c8e91ab235420e98f6991f5f34a3b4c8b831e0de41058079002e103c20581bf02d604f40a08a2b014a218c04980e7088e018c1a94c7d85a651b262cc24723820a348224c1b832a11aa548c2252c4e02645484bedad621dfa5f5c6f732752efe32282ca97171a943579376947b28f400b86c71ced2e163db84db00ea3c3a5c1d3e3258e3e02054d375102e1f9c4088867007617a404283f729ce02a42748f52897b46f425e4b8183ca07cc0b94b7f8bc2512c1a9479b820a61a23a1c5ad023257e425784670ac61d0cc8a84370f3514ce0b4853296f701e409e90bc8a6701e42994b798b5a4cba5bbc5930e322b34c7f41c78f261be49d381c696774e9c36981c70d2239e257dd92f12912bceb9395612fb12b561a982ce9297030c4a54ad3a17e47fc17f913692eb0d44bdb494b8a3a5b0cc5d42d581860b523f6c28f23a50cf63c7897485ab0b542c998ba85ab1a042f08633325601e4340964305aa0a5c28e8017059e09b415182a5054e09ac2bc830f0b5a62ec566931300da0db216ac681020a590c28e8047020a0b543b981b70362264a16ac6810a3a04143e0939f052e2b4c00b86c72bca1c6438786bf21de4f7ccd782c502c20b3c2d485af142a3284566894b15aa0b5434283470fda0cf467e47ed867a33c467d8b31259e) (ReplayFast.packedGroup 6 0x1bac62d8341070a0b3c42a87f3070e10fc63b427180f21a8cb4482ce81ab318c35182bd0f8220e430a92c732ba03549f187230dd61b9c36286c70d5a314462d8193016e317c13883788c2b20e435187c100f22c8c631820518de0af44ef8c51068e0e0442a87f3070e31dc30a872109ee257c2d382ce8c2b1a8c3e087970dce1b94387861493bf1b1c32f90e5146650b4373981e93bb055410584a713be4ea2351c07916461a8c63b80cf18de320c63f8079164627661038b848d47320c63786a309b631fa351cc6f190627644ee8079164631fc3db82072b86231446388750fe223b421f8c810b9a3b5403a9823301e623407794f50b0a4f7442d96f1119e1a8c6424ed580f22c8c3db95c3119a215cb8e8c629d9333445ad8ddc835b06b43e18e309387559c2dd89c29d3b40e41ef903c9c8f46ac82190a5235204e48d74a9182fe0d62131c2631522090c12890469bab02240458a22952340f412590288c5b2a443164db995223a724e1ca91138512a654884a899bb2a448754c8b9522322a4d6ca91135909d654882748bb32a442ec4c9595223252502ca9114091d0e548874293772a444dd41c79522071a566ca91159903fe54880fe96ef2a445bb49a19522268225eca9109792e0e5488b828de72a44379465b9522196a3efca910fbd046e548811a81f72a4407d40b9952202e266dca9119b9324e54891a2983f2a447234bf195222fc2603ca911e492ee65489174974b2a448f249af952226ba30fca910c3d06e654881b889772a4425d4ad195222b42587ca911e312bde5488fd28c5f2a443174ab795222ada57aca9120a92ad65488f6095672a445d245fb952217ea556ca911f012a565488a94954b2a4457b4a4f95222ad2515ca911455288e5488a2294772a445524a3195222aca514ca911451019e5488066945b2a4451840f7952203da424ca91109101a654880688ea32a443a845b1952216c2470ca9111c119be548866e8df32a4437c49b1952226c230bca910c2d26a654889a88e0b2a4438249a79522269a4d2ca911349267e548899e93372a444cd49979522265a4c9ca9113252256548889493172a444c549839522260a33fca910cfd25fe548897e823b2a4408e434f95220d3a02eca9100b924865488920861f2a44187495f9522257a089ca9102251e4e548879283f72a440fd49c78ec61b424d1c2ab308d1d1e5a78c1d01462ef211ed68f0479171e5488a2c8767131c0378b3d2bd201f40b5816d02ca64ec38d87130e321394c828b4316822d1c3a38b4508ce112c2e3843f167e0ecc7ff90e68b8f144c2258b3d169207dc85a88c51182074c45088a90766171c98f8b3f16622cdcc99946d331e2ab23a3cb41168616f459e80170e8e2d240fb87bb280626f42888549118a231c43a88ed1daa27ec59f8b1f11a30fec3ba47479522175c2ea8cda8cdb2a443e1873f130518a603088be8bff37446ef8d65323e2f422f9d64b31fd0e76188888486f72c3cad8839d1b7237521bbc12706350d7e29182032b1e4eb4a6342df8922434a166c1f32f8907be54889bb0505047e03c82cc803b0074375835f1dea1b14a368693002e64cccae84e529e20dec960401d83de51b41bb8693124a2a441bb946d05be07bcb588015023e00740118693325665ec169815332661bac03c80170a665a24a7897cd2cba3cfc314828100c6288c25389c701da42f4c2b8c0703f2302c4008c268a6764ac4204377b2562ee21afd92b20a50b7e1af992b0dd601e4649993332561bac03c801728720b7a1afd46d05d207bc36a855f0b2617cc1bb835e8887011c4424377b25607bc0a9993328da1bac03c82d12a021f1cb4482a9132205b434d435f952217cc2c9859b0ac2157c22181ef325606ecc99946d0dd601e400b82d10f8e5a244c89385098e13941af85ff29e2293c0768b0b20ce0ddc3548533231117cec959933055620e2221d46d05d264cc00b84430b6642bc2f985970589110e0f7946d05d2110c300992b00f241ac4c84601acba28ba221d92b0dd601e400b866d05bf234416841efb2562a440f786eb10821f1c61d8153326601e400b831d0d8e1b24192899105be5a240ba86790fb646b402f8565117e17ec3a3977a85bf64cc16f823310710b7e548946d09ca11a43758841326607bc18e8719098e1f1c00b8c3b0d920c944c886c705be0dc44d18a390c1e17942fd860100c6110c0098a3b033a288c7044a4f8bea326a51dc02f29e201e40cf8ec9017e54042b2906705324abc60f942924be293a221d4f102a6005c99b84431d92017c2534443952214dc2638079084a28ec51180ed15ea1aa47b441ef95221bac42087c728da0b7c1b88c3b3266005c77c814502861c7c39094770672175c22196071f2a28ac19289210bf626c40f7860f2ef52ee6375807905a21a045dc4aad9522479c556437d952204f40a081b106f933f65488cfca2032a440b3834ea0a701e482950fd85a656e287cc6c30d960b12867ca9113762bda253ca910416129a00cc1530031007e54884af003d431e024879aa14f2a4403c816d1325424e1fd843c8be3082c2f84d6f834635ba296c2910a592a163408a849eef424c86390cf1eee429c8618ee300be59f434090f3852e42fa877c587074d429e84990a7048642ea867d0cf212538c65488e30a1a7123c86a50d1883a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x164093864c80b33c1c0a48343077a14a420a84091e72635c45d88f71172237c3a985a51cb2581c02c8f3b1d0e3cd414682a10afd19367438f391cb2635c45e88ee8b4b14a41de834302923c1c2d28f3131b6224c45b98d7082a3ce22d2c4090a530ef4786834331ea0fecc7843bd86863c1c0a483bd1dcd0f4e6eb8b2d16b90ef620a85412cea220c45c98d710d2636c7a28e930a8259d444388190fd200ec14688ef26ea584473082f7033e3ad21a1c1491e0e15041de834307a6386478d84091d2614a479c43d386863c1c1e984151dcd14a6b3a88871032161414698e087a7122477b43438df63b9c48e85291e0e05242c2803d1212125421d83d30b4a0d0c7bb45a58e863c9c72d85a50a6a150429e853b081611042978f3116ca2f6405193348b4b14ec6d583d102d638921e9c541081612bc1e9443b8a7a14fc29d8deb0a5e378a1bec5410a7e16921a1c91d0a521bec08c840b0e8614f429d816b002e0df421d814510c628ac27e8d9f2d2a14dca0d84af09ca10fcb788c3b327a37bc6b98d1b0686009a21dc16b0e863c1c358899b086e10ec32646b18a7e14ec35884e50f8237aa358c53b0d6214bc6fc8ce88d6314f429d8cdf0d6237ba326c53d0a7610f4515864d09fa367cb4a8cdf28361394c9e8d188e87150429e853b1b8614bc6de45298df60ef478381490b0a3c6c62f803d12123d147158743007a63ac1d38f3910b614a43e88b851e551d0e1e883dd1e563d5c3408742923b24747834b6396ca283e5968dec923b247435587890a8207440ee877d0a7601e42728da916d6370421f8b2d1be924763c481d103ba1df429f853b1b3236ec03c843f16c62cb46f346fb877a052478386fb0d6610542a08e9326ea204443396751d6d1bee0a48f070b0a0ef42a0841508123a4c1458f38877b3c1c0a485850a821d4c247847909260ef402c8f1108120f4e745828b1e610ef6242848f0ea616142a08f1508123a3c1458f3480b3052478387530a22161404e854100b20f4c37d8e4508120ef237dc54108125b042b195f91d060a2c79143d398de3c2c294842480b31d4c28885851dce10242a080591c8a0ef672c828b851a4cd202cc5410a7e581cb6085610ac6506c33583d31d0e3a64b3a93350b4221fc142828b0faa39b41de891d00b239a21e9c541051a4cd479d816b04a638820a4cc6f1e0e150429e853f02923c7c1e98f510df610547ac847909263d2473296c10812581c2b18f3d1eb657e404283f3141e3cba37dcc6f07a63d440a48f1f0df63cbc2048f3d190a02146378f070a8214f427c83f31cca220c0278869266e636c2b198e68df731bc37d8f5b07a63d440a48f1f082a3d6467784091e7933be63785410a7a14fc04284f907e63994507c87f0faa57ec0b58e2e89f302142a0853d09f11bee63781491e3e150429e96071cca10547ac84091e7a021427cd8c319dd0f4e63781491e3e3c1c79284f91e5e0f4c7ad84090b2a3c6479e43d38a7e14ec1e986fb141e58627a6c5410a7e14ec1ea8057319a0eda792cc6f1e0e121464244f998de052478f84091e7a13e48638e2e9e33021463781491e3e150429e8f1889f3021463781491e3e150429e84f907be3d6c2ca8f1987e6220c45c96c11cca33bc642c4151eb113e629f853b09be228c43398ca829331bc783858b007a05247a884890d7a32047ad8f3d015613e479740ab9e0e122429f853b079a229405544f98a8220dc2188e2f07b6360a0a4cf070b1631bc27c8f2f02923d2425785291e7a3204642848f1cca502c7ac96950ad613f40b48a4e8a5312bc2188dba829331bc783858b08fa3204c6d8f3d10d2102c43081491eb113e601e8f070b1631bc27c8f4908fa599cc6d44f998de3c641e88e2f1e0e162c2948f5909f2125479244f98a7a14ec6408dcf09f23cf2294cc6f1e0e14f429d8149091e218445c8f4d0a513c66637803d1e0e162c29e853b31d6637479e8f491e323d640a4848f10b621843e888b9170a14a47178f4d83463c960b58e649e3314f429d84f91b3d3ade2048f3898ef31dc87746bd89121af21fcceb707f23c325dcc2531cfd266e4cd8bb9283612c427d87929dab3c741eb8e1a9cf31b847534e2b82d638aa42ec53f0a761bec1ec84dd10ba4a3a70cc4891e99366e03c8b508d7b14fc29d86bc99df14f429d98c6990b12546404c838a7a14ec71098ed1c553206c65887d1bc931fe1e780ab18ef4de4b0c46bd87b21af40554c6f883e31bc78348bd903222f2637c41b081a105c71b8ee71df6052442d886731963bba631cc631c0e095474c4c6384a2093c7164c5f891e12547304c5bacea4ccc73c4c51807a43ba5c2c5410a7e015c1e883b68d371e5c34d8334959b62a4b25801731fe164c6778d9b15992c8e1e683d90486472a4f5c5932c651c2e4bc8af48dcb5c6c8b146a3835a1b420dec28f1e4206f230ac03f1c3111d600b80a504d618520d9c0450366264a17cc14f08ea1c2c17c89eb21711a3e00b814102c2129a03dc20b002e07cc02d80df00f511ce2398fee8ce70a5c1684615859207ea239c61507b211ca30ac61507aa0f4c7f946158ce64a9206ac0d5098e31fc30a97f118c51856c9586a281ab1a8cc9580792bce03521bcc1f70dca3272138c70f124a164c38a868f31f21e4a06acc6301aa32143d980791646081463786a304e2) (ReplayFast.packedGroup 6 0x3cd444b880d0de6170479d41a7880614bc288812700b21a843c487830a82075c0e881dd0efa14ec0d38805122e1d646e18441087e36ac5b68b2d1bed10ee02c86a10f06075c0e8877d0a7e14ec6e38503087614c426c45038a7614fc02c86a10f06075c0e8877d2d0646fc6f584d9aeb22f5a201c53d0a76373c2a08dbd0a7e378c02c95e50d421e243c3877d329e37bc20184c71b3e10fcb838dec880714ec29e853f1bc60164af2994f1bde08bc71b9359262a367c26c8f351e823b04c658401a67a044219fcec31cf6093c70b422f845e650c29e853b0a8222d46de8403155201e4223833f1c0a01841a9433f916a01e4223822f0a7a14ec2a08dbd1b6a102c206882f00b21e0c0eb81d10efa330c19f8dc30da25f34ccf84e514125e7c5e5850314510cfe3e19736845f08bc29d88b50a8214f46de840d080236d44178d85117601e40b58353088d08be417896900b21034205882f116a14ec2a08db50a7a36f420184010d5a34346c288bb1552370403c816302d605a42238b59045e607428085031456019c0738e05055e1f0c368422f8cba14f429d85411b7a1004554882f1c6e0a2c01e839f00b21e5c25887a30a16573c2c988b91796009c38680a310560cfc2f5822e9177150429d8aa900b225a4abd8dc10f4613642c98f511e52121c7a746ad905e1ab49b548b580b222d41fd95e4916b10c4417966f07f610c4205882f051614f429d843f07fa37b4658853d0a76367c6e78add073e016437487a31bde05ac2c985cd321e5e92417c53d0a7e14ec6dd83fb1bc51ab62058059262a3be4417853d0a7e22ecae788b50d5a365a45dc0590a8214ecaf283fb1b0922e602c85970b263d6c1ee8e2e905f01642058ef9262a14f429f853b105e573c45a84312b5a378a45ac5410a7a14ec6de482f80b20a2c1cf8311022e0894af28e8907f6100c41781e5069e079402c93150d26502c0af831102ee57e4bfd8c63004d20be02c93150d26502c0af83111d1207ec0b48ea1105d1ab621895ac8a571c5449290c113061ab2243ce37051600f41e78c76851738dc1458ee70a5601642048417116a57bc02c96c3090e22de72c8e650c9b19347224487882a121c64182531d2613e4743448780b2166c99b8015090e3ce4749864d1eb1121e02c848708f622dc45d8691280622f425788b907ae63f43268e20917b3cd43268f5091773cc43268f4891733cbc3268f22916f01647038e8f1d160f5c3489403095e3a0a45acf3b1eb6193474c452b9dce10242958f03082e3b9a295cee7051638dc02c96c3082a3bbc02c85410a7a14ecb3a864d1106391474988b9034613e429584870e9e1bcc7474893af161be4b27485d8ed21be4620464d8a8259d443388db110e1fa43c481d103ba1df42c4828d14222cb49b9428b9dce193420a81c50515203ec6593512c210a2e71b841505161d0c0d18efa8517105420484170a8239847328e590e8615fc2928e450b120a2a3c5c4871e991d0e29d8bc08df7094c741464d8df61932150c5410a7e0a841db8e1b00a63cda37dc0590b2616947638e7f04861a0473c46bd9cfe1ac61278ec68c9b16942fecf1d1cfe094476345a5ad860162236d619054238b21dec5ad2c360162088c68b0222203a1a1c53d0a7612440208587305502ae2c083d9114a0ea202cc05901560ef41a184151c7d0d0e02c83bd068638cc6378e4301563c1c24998c1081238ea1a1c3430156016463783bd1c863c1c20a84091c7e630471d4343815601641de8f071c6a11b46ff84151c7e12141a1446d80b20ef4055960704a639021dec41901550a862a0853f317902ae0558ee6826f633c78640ab81560a84783848f1df502ae1508137015600dc2fe8c6f081e0ef47ac83ab1e710ef67838c6f0b4a3c0a09bc2a100b231bc7838e391e3e0ef478d40ab854201646378f07015638e478f8f1b026e0ef6c60840f1e1904de0558e1b05423c6c783848509263c540b58e5281570a8478380ab091e317c7158e1881571ac41508c6f01563d64749804307561932055c6b118de3c1c37d80410b4a38bc02281371ea202ac1de413798de3c1c02085a5026e3d6c7718eb3008a11b4797837d0fa21e2a236c017054214f429d883708da018465b8dce826f011478380410b4a005c63786bd18fe3d44797806102ca05b44cf8ee1005a0c2408381368df71ac437d87431d1e39140b58e068e8731bc78380430b4a3994717816b1ea11bee63786fb1c5e3a6c7718eb304863b8237dcf070b16635c2d2885d116a22e4021886710c2633c1d183cd1d32381c74388371d051ac678382a100b238fc24785fd008638d2326c40f1e7116962c585a48bfb3c1c2c5805918de390c71f85a58bfa635a1fcc08f011a0fe2294c0370082380a1dec79b1e5d0eaeb6498ce868705ac71e42a1883a016471b414991de0c2c50c40599e0e05242c2834300b200f448483ab1902218445c98d705423cc42058f4485430d0c02c803d1e0e05242c283ab10b61f44640853f0a760a841de840b1cb215fc2948f351b8e12bc0b58f23170a3882294c585190214a22bfc53b1b1d14a61ed83cd1c423c8c023879a877b00f42c283ab10c222e4c6b8efa85433c1c0a4834300b200f42c283ab10ca206447788611172635c150840b1d250a862c28c811ddd01661a181491e0e0ef42948409082a)) (q (ReplayFast.packedGroup 6 0x14ec6c7841d0331014e0008e571a0a0622003c53d0a7e14ec0038e5b08e2014c0d38e6307b2077426f80050662228a0d3c0011cae16b441b99051c8a3964ca780430756516c7324053800e396c238853f0a7614a4701805307b6398c0eb8beb09b9014e00385291cb60f640ee400783a2069c263800707b6014c0f2828b00860624207841f1c420eac717428b802e062402587a1000206242a0853d0a7e103cb31885b10ce224422d800b020e0fcc01680611e4507960c4804b000201647938e251e8e0184c8287a10b26005c7028b3a800f0744021818903ba001c0d0c53f0a7606820eec53f0a7611c40ee41d1834e131c29f853b1d323a2c23881d11c0e00dc1ed81dd89be075e29e853f1146229c448886108b2155c1d441d180023a0c0c4804b00c24ff43d0801702ce10e455241a787b2069c74584710afd069e02183d90b0214fc29d83a710c2229c26f84e308e21c0476941a1914a3aea029c18908e2001e241841d1e890006029833f031210740008f151e3604dc43f87d506fa0a847538e530f160a2a000c189081e10740eb8053000221ac4408007079a3d44c678f34800f1f4442d81a1000e3cd20d0c86b1102150429e98df0aaa0fc2003cf3d1e72161c24183a28003062420780530a8214f429f8b8506fa07441e683b7076a001c0008553074e216c43383f31c423b8c755405383ba01640d386f30e9e075c0c4853d0a76107402984031eb25ba40b58eb31cca0df424881a110d9014e0c4841d00a607741e88059034e1bcc3a783a103ca10141be886b1102633c7108f3902d60d0c72c44059c163abc0b583431c91077602c81a70e32164c19f813710fe1f541be944b1d4d069e029818903ba107c19f81a683bb0cfc2fe818900a610141d083cf1e76633c43f87d506fa0772202c405079e0f447164405867e3b52201c33f0806075c78f440380a60f440eb8e2e834f069c78f43d5b19e21f427743d38e3264ea09bc189083e103c09b8f1e80a7014c19f818900b2107c2078f1f1e1a633c43f87d506fa586475396e91e39014e029886b0fa2220442d84ef03ae3a6cc6784ef1d0e0e86207818880a706242a0853f076e014c45f85410a7e0ed42cf80590ff211b219fc41903110a861be8ea7054206241ea828b9dc6386a0f2d6e900b107767718eb083af107c0c441d1831238a47718eac8333122c2418e60803f12bcb498439003d06260c4853d0a76367c2a08dbd08822d940e881dd0f121df421f8a0e83131e242a081d103ba1df429d81891b6a110421f83d31b1d062619f841b0816062471b81991cb23994326846283330664145847f1de5066619f852f0836102c0cc828b00b2150429f853b0892075c5eb8bcb0e862f3c5ef81e5087e2f74202848b08062b6421d41d780b20cfc297840b0a2238dc145803d0d421e243c1877d0a76075cc788ddb087e375c3ac891511da3bbc1d58c810b0219820ebc33f0836102c0c48e3703ae22dc02c833f0a5e144471b86a10f0615043be853b0742370c3ac807912322d642238857014630a416096f31aad0e86145848b025e38dc0eb83a1067e14bc20d840b0a221e243c1853b088210fc24380a316da23a45b444878a22136427e818905160e7c71b80591fb222f44088ad910ce632c79e8f3b090e0f747918e210872288a26cce37051600f402c86a10f0615040e881dd0efa3a1c7478e9b312a2b6499a8e990eb20f749aa41d7867e14bc288828b0f121e0c2a081d703a21df429d8d851b5610fcccf8da711d254b473d446383120a2c71b8e591cca161cc75433f85160e7c19f843f0312118a19fc079067d118e72798f0867f0a2c1cf844707f610940c4828b073e38dc77790c31c9e13e477d4199831249b40cc843f033e0a2c1cf80590a7a14fc29d833f081614c429a98e51bc637b46f88dcf080a122c23f84030de610ec7ad9907079e12bc797443b9c6e0a2c01e860d101e3cec798848731d1100e71b828b007a3d442018f34880b062471b828b007a396473284038c1a203a19fc199088210fc145839f0f1214f40e881dd0efa14ec21283fb16c6367a117c6830f2507960c4828b073e016473299070916118c7a88ff90de63cbc0d3c3cf1eb5066629e853b0a8236f43d28189880610ec117828b073e066421285c100b21a44a058511002e136421f81890a76069c5ef8bdd1c6e0a2c01e87890f06140c777419980b208bc201843b0d22502c2e080170b2e0e5c0f281ed033210f41e081cd067d079602c843b080608bc20d85c1002e1a442cb8397281604642fb83bf087a10140f2834f067d136608c84d88b83062402c843b080608bc093828b073e150429d8db51b86170433584251a72181ccb185eb02862f2a2f5c1d10efa3bc22e0c53b0a82100c29881a71795142e29d85411b6a0164350878303ae07443be81912eb22f2a0c4c05908761a44a058403045e0a2c1cf85410a761cfc0c4852f03d610942cb87650c6618743ce80170f460b1454a8c93130662b41cb816b185235fc6c244d9832228a40a088628877049c117840308760a2c1cf805909b25a0c28384250f1a1e64ca78bf089b3100c71b828b007a1e243c185410a76144420d852f0a62069c5e78743130e2f2c5ef843f17ba1364281c8e9101d136614583a100b2100c11794cf1df20e3c7988f3d1d7e11c4088868b0c12) (q (ReplayFast.packedGroup 6 0xdc0218f5e887716e40358a2c885f16bc2c88a38803f005c2178ef5003e0cf2217c0170cf239da0edc02d0ee502aeab380ab03b5108e3b187670f25007e2bd86190c4615ac00f8a44882309a4168440583c21382201d85d24d110068cb8247240d0fe6234972727050f6e125911886bb19f42fc82911c2a0f6c1fc84010c6a165c18e831514560d7456d43f987f2100603c82912de21ae21fcc29100f21ae41ed867d05960a8c2fc8e151e0218d4c37890f0b2e106c2068e5f042649cc2238775096e26ec0fd828103360fc628c893e87b70a4403c86b90cfa17e44f896f10c690da63c6836887b3017c79b43d58426508a1deccfb088d0ede204843c839b01e400b815527524f7c0b9806126ca07321dacc432fe2305a1d5c4cd2ea90ea645586912e890e9621e8775220506d60da867a874708c47b143a18d0233643408ee31c110df61bd8c9a86a31c7c51783438dd6368a19fc68119b10ce6a0e817086633f1406d43258cea1e4a16fc41119710b56af787228593016c21e429b85362b92157c8150ab21aea152c20b30150a864d98bfa8517209c308427f92a632a45b3851716d908d621a84b2841b5ba422287190b2605ac3fc964b00fa17cc32585ab0fb227f439382f506250796142904f1616077e046959083bb1b1435f8351154d075e12e8607051227a20e8ca2b144601420e3c5931306177209bc693026e1b2c0e382f303163be4105842e838f063c3f781370abe1a4c11281c7022e66bc1058e230282024419c82a5069e2b520e3c18f0fde04dc3658561041659dc73589d51f3906de95c9422826f14d401681370bc607120d3d327312504de01686930da61a4c09b41a18ec21d9405587930cde18cc4c7865900f25aaa055c7690156461c33e8079248502ae34685970da600b6362802d0ec2005c05586190af219ba055c0790f821b1c0168761034202ac00b86c5038e187c86f41a1805a1afc362810300f218cc1654199802e0c92081c299057a0d42016c1bb0f821afc36286c7335e00b408181c51dca1d8c8f5801700f2082cb3b88cb31a62bd40c68711038e0cd44ba8967052e2952081c02d002e1afc36287c10206066403c814103421d8c3c9835124f9068610599af002e1f043b88c951da2070c39e8adb279220e20ccc103002e1b143cb879f0e2215e4ab381b7036204f40a082750c0a06245d24103805a005c3628297041604f40a081030e2215e4ab38273036209d2081c20b005a0a5c16a894b0f824e7c00b86bf0d8a1b1c05681630fbe26ec4ba8793061e1d8c39e94e3046a55344e1402d802e00b406181b5035e66bc081805d032b247c41c410381b61c640ca402d83323b8ccd781a7020600b20ccc199335e005c35f86c50342069c01684451d0a0d44506402da16e00b416841a7802e02ba0d0c199018603f4cd785350ada29520ccc0170d8a0a3caf585690a6a32520cac02d0a6506260b0816301b504de0a1820b2ace50742b69573283e267c66e804506e6017c19b40018002577a088c00103bd031610589bb04fd02ae4af8e30811f050425340699ca201a400e92b081130abc587406997d239441a0801d17cd01965678a7914fa0b7c87d4059945e2ab2029c04d1b562f042928d8e809b3d2c6168d94805b1b1433e87c7088a005c35f8325005a1d8c7048017008a61a445f805f138500b636286bf0f8e005c19287930cfa1074ab3401f8ec212a2003c593132e0b12000c001077a001a000c0011dd5001e00080071e5a1bec00f4007803e01bc0038c631dbd001e0038253003d001e0ca8007009a007c0c485410a7a14fc74c8e8b1d260f7401684771c8a012c6c18a8f1b1636341e08431196d001e00f80071d32095473a4007800e007c0378dd30e920832026c01f067e2ee478e401f809a001c000818900b214f40298ed91c223b2c0ca840f1dba05ac767816d1c96107c00f84911dc23b4cb6398c480a7318c029800100d2094474140538002062479686291c59013602c804d2bde17f2026c18900b2013470d402d88fe63244914007805a001c020848b00a60f6c03240538112014c70340898112014c02c808f1c5a164c70886810dc2090c705408f800e00b424583db03410226003802d0916010429f853b0155014e02980698c520622029c0011d96014c70f81891dc63aa41218e8280cb14fc29d83a509bd014e0008007005a122c1ed81a11d0500b6000818900a60cfc0c4802d0c52386a016c33f0d79001e0c48059000e00b40268e52805b001c01681670b4a39fc3588e1a805b001c0328189002e022401681af00d20db2016c00700f2005c0c4804b098e0224164806500b2117414281950b4a39fc047840f026e107c348940b2bca046478688671e3e26b401688db0b124d241e0850a811f062402580591e2204dc441886902220e7475e408983120164044808f0116275444a93151732031421183f91e22100475e40c58a7a14fc29d85091bc50196000818900a710647854007800e014c03280c502ce0624207841f1dde3c0c70b8e7b07b60f520cac41d031101960c480170232012c000808910c600b4c7880650906107479540c583120164348940b00f2005caf2804b098e00040cc81eb0116065427e867b018a0bdc14293a900c23a0c79584832be5066602c8691112a502a029c1890206014c70183db0312) (ReplayFast.packedGroup 6 0x37c38e8e9d20722b7c81f84152076624408ac4850421037e20b8409212e40fc81a90330bd2116a021c03b000e3d9a01dc031000e00ec7c44037ac0e00ba002c005000613ac22f933d07e500be01b96691f1600c481840078c22099c08280df000e045401c81613256051c5198a350e4600bc340879b2bd20de4167988b09be0ef44b88c3d0085051e01c802f002e218c4c5816704ce001c29396c3028e1c140c885190085099ec958039005e0414003811504ce1a040fb90bf059e0a5c13484870a4e09c2133c02f000e00e40a380df005e0c3402f8cd881bf05ac01c4007807205ac00b803901be2814003805f1c09037e00b8651005e155a003c0070e46041400b8039086a10c406f86030fb6099c0a1898b05cb137cc29831484cf14f416740df800e041400b84350ca20ac4391853d2bcd001e00b8651022a00e401786c70d920c4406f895f0e2a099c2cc805b0592001c4c58505099a0d8c17282970acd1666017936884cf1c542d78751294a001c91840df8072005c32882670b32017c06f843d140a381206fc59900be00e400b80df1c09166601c80170b32037c0718e048b331b2400b86c104ce19442df82c5022a10f430182970562159e29e883884cf00e40828017022a00bc030843924225a240b38161219e14f43394115820a045401c816b005e005c09f88630ca21034c34843c8087010c837803b22b9010e0218266822b041403e8039005e005c431840d0ace0b2408a456782d64b1c54b859313f1149e0168146822b262c3478115028d00e64048605082a00e201fd0bb0a4e00fc81640398c3e18647ae88090c0a10241d785632bde57a451784e52e82159c2b085990abe3d4c01c81c506f500e601c803f0076409201cd03b0072427230fc8090c0a3d74af484c71012181416a8f5c8c33408c01f8ee88c23041403e43b7802e0edc22345999012181401785988c0b3d0c8188039212917f66d58dc51a9d17de3888717157917ce38c98fe8be3552c46245eb982e111458845e38f66642cae245c18e6256022d5c17f2b01169652c970c8b1f01e45df458d824e14440d18cf28b174a548a7828d20c5156e7c886d08ab34b1c2df4413820a57a42b28cd8879b0414828902f079a14f434082d10ab2017c2d7967d1a050f36af4905b079a40bc021858f020a01f40b58f77203e08348348495082619142638ccf164e19dc65344138bc207dc37b82fd0ab508361068412879b0f340b5816d02ca0c74726820d0bc10f361e6831d020a4d9482880170b150f36082936520a2005c2c983cd1eee162e702902f00be15621e6c1050a7a418417b95e920b64144245902f079a32fc121828505a220e482286790546419a1e6d5e920b60f345bc905c8ab7156c82f457f8e2e1d9cb06457ba91a1c8a2acc24320890bee7bb97d3060a0bec891455785924da2186c07b06190b2603082c88aab01e455283ff888e0ffc21e43b790c60eda29ec645325614f491385e1251a09448a645539b6236a45e295211b5914f610993a10f1e64ac29e4541868a3eaa29ec1e9039b05540e684c2896f05d400b98d3008a2872247c7190ff217ccc0a866d0bc1120e2d684b688b30d7474643238ec21162183ce13049e38242d78a851fae0c1c33c94370836123c14a80db0646322c4f5876e860f384c1278e091fca14fc2a083070b261b82183ca851fae16bc7f383072e5e57cc2418f7708fa3f847aa81f71fba046429e45419fca0a14584828d05463d9c3819785116233f495b453f8d02382229ed66b1022219cb32846b1fb613a405496131ece22c47d4448f9c1216bcc0f824f1fc23d9c70485af1fca0a3424183071fce164c2ee4483abe6123c2418fe70ff23f7a29dce13198a3f1a294c3cd1e66528c75d450b82a65c02281c053169e363ca4a8d4289f3315c1cc8bb489df64ac3f644e380fa2632270d0c50c8649e226fc8d1088d13762d782210c5e1a8a0dac1b5052d136699f98b4899b4f3c4c144a9adbe5032095c03902564122090c1212ed9124e56b8550890f0bdccc4447792c62594617446da00e11b2190c2d104da0b3a17ec4e528050b6e7e882db05fa0c848cd90a90b1a4722190d93b0dee4834021858f0642483c851855b23390c86906832121aa042cb0587fb10c2598a190d93b0dee1a244b742fda11a443c88c870722110b6e12182db224a41b41908c9085b7090c16d90d522f2483c345832105f620ca16dc24308ee423c84c993b06420bf437b82da88ef162c121804106121c1c894993b0dee156a236cb4b06822cd2186c68f0be104e620c8139020a1594af48262827304142b295e9309657bc9178415027210244ac90bb061600e414688ef102e1f9c18687fd2c22124c926430da17608660d1893e82731054c2591412bde48bc04e95e9217644fc89e89ed09261d4c1d78563027257bc04e81052bd2612c10c8bd5177a50cc77a85d317a50866bb38fac827357bc09c4149af7e100209cc139020a1594af4922f082a102485d821924aa124c0a44219a17600e404e810d0d0e1204186828d06164d4c72381a31746168c10c924c861b44f489f910b226e086c1864149813a284c89c828d029104e685d95ef245e612c92c84150812498c928813906164502231d37112525bb222dd63f2ce511663b287928883083cab940078e1e17ec0034037807a)))) (q (q (ReplayFast.packedGroup 6 0xc1a11ac09d0b190686238852881f303e411a407b80f6038209bc1a1026d100e338985881f707cc07d43f38d2a12ea1edc41313ea47ca1e6c7ed05a10e9630e862c87230e443e9427b873e2932111c22304f5066e0cd92a28737640c876438b802e38121b1c7c10ed5026e0a9809a844308848c842df85be297a07dc1e301f50c8e17c8323092a476a186c67d00570964186802a8657463c87a82511ff50be620182f904a20f6a191d0bb06460944125908c8647427c12190ac862f154c5aa425982d60c3412c877f063a64ac32296f128be3e6cc25841b083e0d74564984f17dd0c3612c816b098e05b4186877f07360b042f080793096106c159831d1f362b2401c430d80f2005c12c830d09ca0c5c223840d06ba2a2c16743178c36189418b430d861a05ac19190bb04b21dfcc2582850c5617847cd913f24725cbc93443238c6205940b68079061a2bb431586330c421f3400b90ff059e0aa44d1869b155d0c5e3408fec861b096401a43018df21b3212cc16b0b2e096438b87650ab509660828017041a05940b582590b2e19f41808711021226c4223830d27f2426c4cb8793058a1b542dd843914463264189430d8c6614ca180c10502da05ac2cb855b0c660e2c35c42598b2e01e412c830d06021c5c388867d15790c0612c8079061a017c2cb830084b30cac2cb805f062e5ba412c86f90e220c8c300807900fa0bf4678871702d618ac223841b085210340f680e51bf61424bc98eec8657017c2cb863306010c5e110856b060e08fa186c05f0ec21d9451d88b3002e165cb788989060f15c43498ae086031b447cf86cc85f32ec48c542db927a563c0ea892f11850a9e15382810e7a1e4a15fc3071f110a1e3da91c284eb501c22281371c3909c611e835284cf084cc054259820660c2108cf671f120a347f240b1802e02c20e3d227091642ea0a3c3051eed02c606180b1143a082c0d78b7b04e9046e4938f8c81bf107c20e877080cb097449c40438a12141c0f595888077421414391f6806f265cb2e402f9d4253c41df8cf8800f005c03e936522010016082802f0f221c6c3408447000a010c20287c10f1a001c01b94e906f500de01786812bd21c6c38a8005000e01943e081050f22111c02187c9006e140c3d581f700de16f405b822b0b5e5294c0f9423003a10940fe82850862037c01d89692d4a133ca998347199d001e082802f0f221c6c3408447000a010c5c080370e2a1f04af485110836102c29b843d320a16b486687150f921a040fb8007016e5294a8096e30039037e12c881f103a2324429854f0702358a05bd9330d0a49cc34c40078d0207dc082807d0dee0bcccbd8006808710145c085471452102cc82843c800b00dc3408105005e111c38a871b0f921e3c0fb807d2bd2005c37b804702ce0584002936910c60734206840b00be4f2c4b899330e16001e3429273000e0f3201bc681020a00bc22387150e361f243e0878f0f5607dc9b2807d2bd2005c01b812702ce0d3c0a18005039a05ec20583fb12e20dec0218c570a9e230c9d5952f26de2eba021cb5d179e334c6b14037820a1a0401784470e2a1c6c3e487c10f221e34af48b81080a00dcca78573320a10f420583fb0a8e0dec83a82cf050a0c5caca82d30a065a9401d84cf179e376c61a8d62807743ec97c917b2e5e4aea01bc105005e1a0438a81f726ca01f400b940312d201846e5402f820a00bc01b868100fa00ec36497950dc264cc0218b810a7a0b3c16882b1062609a44d440438d0207dc082807d005e00ec36498652f2a005c7aa894d0d8e071c387936502ce0d3c702992b00864f24af34043812a0d8c26f874c80770414017803726ca01f400b8a33152e2644a52803b02ce0d3c18a81ed023664ac15895e680770c74017c681020a111c01b81f71eaa4d9403e95e9002e00bc2c981c704e214acbca86e130ca1d843a0802d109264cc0ab8969084a64ac4a8819d086a262c85f8285007624dc19582f9289e3e1415f85892096185201dc685248e0c045d48ba1016e2eba017c02f00761a040828447006e3d5403e80171702150c5198a970e42157c2c8899113fe484421e83eb08160fec2a38f5306f6201c5938ccf19a233345c88cd503fe1eeccab402f80761a040828447006e07dc0028a33152e1c8420683fb067a2644c9592730a3200ba01dc1050d0200dc0fb807d2bd200ec002893b081625c201dc9bf1ef100de34081f7020a01f4af484c702d61c640b282fd088e00dc32c92a12a060c741788042806f1c640b5831d020a01f434081f705fa1c640b595e90c2e00dc3a58741037614dc4de837b09ca641422384c70b7a00ec21a80e5074a00e4c9989ff100d00ee0828a2308520d8c87940378c2e041427299050d02111c03e81f705fa1c640b584c71eaa00dc179946d01be1d3401d80e5077a10a43b940438b7a1dfc02180398072035206fc10500fa07dc179990509be00eea5295e90076010e16d918e80775294af481050b7a035401c82db2f6100e65938ccf2a2e334201bc719006b05ac18e402f8d0a1a62003d22f226247f4827896c800b011c9b4816b1d4a455c16440038072001c01796c3000e00ec0019041006a3dc2001c03b084e001c0178043006a000c81b86870812105481a903b08f20012001c043265a00d401d8039084e001c01b802f0006) (q (ReplayFast.packedGroup 6 0x563c46288c7114223fc3f881ad18921b7435590f703364ee40ec895c835b563c46688572de664ac60b419b82fa30e46188c4319ce30fc26486dd0d5612ac4dc8449033630220becc4302fa30c40d681f90a4206bc0d88c1726b606d462481bd89ae51a20dac01d09ca197c601833b17ed06c6b78817c835f14840be86f50dd2300c62498132de2305a0d6c17d031366bc420417d989605f428f8c3082fb30c46258189035e06240fc87b100f22c5c103849d184613542a888c1119a20fc42b96f3182e05f45fb81ad3256300c1a28c4882fb1ec41038551118623949d588c51136253c09786b31dae05f419396d30e561cb444c84610b0e0a2a0d7c1f9189630c43d88079162e081c61184d50aa2489c46084e5107e3124bcd8ffd17ee06b460141898416019c03c8b17040e05540b9940d1862131c272806f2e92312461183ab118e02743f880f3018e26ac6049577045a062460141ada6d60b4c16e95cb181106363e086c7137d06266218bf718623b948f5820b187600744ea89ab189206440908c09187e4ef461c95ad18460ec44e84177825e42ea087c34d0b9e043c1c28785120d050e03388d282835bccab594ee815f019c057413d86ea185a055c0ab00f204f406182d0827b0e8405540d78892653a055c0ab1af6019cb3b818d096e3b94a06830d027a0834af781910416569cc0a8d631a92139c2e9997730724ae45ba98ef15e20a5c60a40ab80ce59dc0c684b71dca02ac656940d061a131c09e80d703220714288820b2906005ccbf87110d921b0438b8ff528da00747c180b9052d04f603380ab063a32b206bc0670a3902ae03381c50a6a358c17b80672cee06440e285110416569ca418f7701564f6c20990cd302a5ac4b678e808157358c6be86b305ee35cc6958067098e02ac2728ff51ada119ca36844b2d624a22055cd7d05ee1ce46bd86d127da243441f938b05a621ba052c46b26b101b606381d527ce0ac2035c97919b500e603380390626019c03c820b002e02bc01c93a10f1e01ac159806d2766029446a807d285e3dac14b40a591aa06cc18e856d06261a4c66e4039802e019c057853d02ca082c9d0878f056601ac01c833700db3b8ca8082970ad206f201cc03900ce66bcc9586d10efd00e603c820b00ce005c05782b32bc214f426393a10f220b04c9585e1335e3e6ccd2958509ce1b4401c84150816111c06b926e80d7019c00b853d04b202ba033c20b00f2050c0a080ab0312019cc9582c100da1784cd782b3274214f436882950f22139c579957f08362604768930f014a01ac214406d80da030c055408f8f8a4e7a036c189011e02ac03382970dae082c00b813d03da02441a7992b05824adc0369828811f02ac03382b3028602ac04781eb036a023c0c8818d036206240a1806700da397cabf80ab058264ac73894c5256e4e9c9e280a5a60e0fc2047c1890286019c0368e5f2afe64ac4c58a29145666bc368930703e246ea036c0ab00ce062409e81410286082c0618297056601b479081ad050501b62b4823b20ae4b62033c08f0cfa023c055806d0186019c0c481430416005c15b9241014a47ec98985690ae205dc11d96d53269029649a80aa811f01b404780ab027a05040a1820b00f2005c83c80a5059e0aac15181b502c605442aa40a598f201b40478079055610a2036c06d00f202944aa82ce814b01b4055867d126901b613996c3027a082c0558141038611d40c8806704d606bc15b8291002e176c0f5826d014a1094a48806d04de3362139c1c30156050409e8067041611d40c8829103d606240a1877304e6523413a8f7307e109ce105813d015605040e1847500ce09ac0d7819105221dcc15b80170bb607ac13680a50312050c212949100da09d47b98519127e09be00285e0838702ac147820b00ce47ec055826f00f20c840e181910ac2050499b8fb684df0a4c2fc91fa80cf106c03341ad88ea26ec0a98a3080cf06c40a1813d260602ac0a0820b002e0a5c23a81ad00ce28c41b68153137506b60558143027a4c0c10581b102820a5c23a8017035a09cc1a7807915a906b603c80ab028604f4981820b0362050414b8475059e062436b870506a506260d680ab031e06ec09e81410286082c00b818905824e843c7879506d20db41a780670a720bc4c9e9828835b02ac0c7813d0282050c10580a52fce4d1c4ea8745171106260558079059e19f449a8079059e02ac0c7813d0416005c137836d069e019c1a940ab827a05040c480ab035a26aa01dc9e900760a24146904c84eb561c9d940ab8312082c09e8141015607ec0d6c0a509d502ae0a0820b002e176c0d6858f27421e3c05580c584624eca055c0ab028606b4c9586d1036210ecabf9307018a301415041ad832206c40558143018a01a423b9228818b06440d781b1015610ec0c48143027a050483380c50ae23cfc24385190b1502ae21d8189028604f40a08079002e66bc41c82d1014a15d432782750f862e9400d8773015600b40d682a714aa140e02f8e08887710ec0c4813d028217e4062443b80f210ec35c44eb8b1e20e221dd92b031204f40a0820b00f2005c29e96f10b1e67549d084e7014a15d4780878f14e228a400d812108766072047d4f102aa04f40a0801700d647bc431808e8977358c1a08d1288bf1d0420e8e5488b7033c4ec43078ac6) (ReplayFast.packedGroup 6 0x1dcc3a08a330a2207dc159841d04de0ef420a84830b5a09ac14b82a302122b9c05b84e527960f2205bcf7d016d03deb7886268057005c07b80fb335e0b44057802b064103ee29a81da81ef00b433e974c8133104474640918d362642046c091013210f2044d61527aa293a03fd561263a53c4175935880ef0e5c214403b8f92150a004c7ff026a0104b2d80090916482c01d87ff026a1254020965b0012483c098810708fe0c9c093820d00fe01dc106830d2c723fe424e8041011210041218251234102261cf9161225e442489383cf0db64e0203fc20d020e01fc3489639302a03ec2588089225a487c12889e6811313ec27e816d14460224671855f0afd01fe1068077a43644a4128920080771ffc09a84950082596c004920f0262041c23f848b064e01dc01d92171f7a01fcb74921b04a644a203fcfbd233a093490d8719159900ee02087ff2cb604d42458131020e002424a920f00fe00ec247982880771ffc09a80410262041c24a965b0012483cb1c848b064e11fc03b981509f601fc093803b0e2e1be49b582ab1b4500ee348981509f601fc7fc9639096200ec1b480fb09fa14bc4a2808d2a322aac514408d978a2f045e395192dea2e7c6848c571ff900ee01d85f280ff3efc046912a80ef48747e092190d2258e4c0a84b1225a094c122921f233e17cc2c98719287a1cfc4e0403b8e32164c4e0943c801301043ff8131020e03dc0828127026a0c9c23f803b001201dc2478c9a80ef0e7c8049405049e4312004c10501ee1a4c02087ff0262041c0049639302a12c427d8077024201fc2f985931381048601d8e0880ef03dc01d817902090026082803b01ee1a4c11280410ffe04c40838009026a11fc40c87e102420bd40bc80772cd604f43c787971b4638243cb879f10ba01fc2f98b7704ee117c8334077a63a1a4c0208f8f227245941e8825500ee45dc074807f0be61c649fd813705762e72090c12102f360a41a9807e82431a4c197813d1f1e44e412a812122ed04f609e8fcd04a20484805413d84a6093c92b812180fe17cc3b1867e820b00ec0938174811b093c913403b81ee01043ff8131020e0024005813509160c9c40c87e9024e041401d928b302a58e434984fb011a04f40908a030dd258b209ed66b29d640e2090ca0323c6165c3b4866f0a590236b1c8045011a017c3cd835a811b58e40469939302a13a4349812122de444c8be85a3027a55ecc6c9727128104f624e86e9097258b48b38a9322fe13641dd408d81fa01142c9879b2afa55ec4e986f107e62e040468d6703725642090c0fd008a58e4b3582850f3655f44e9957b1702077c1f981b880771ffc07b80410262041c08298152c721a4c1938819041a12c4090966b050a00ec27d813d01fa3b8c35b96db03bd04f6106830d027a61549ba8262827b0a1418689a30df21e4c3b3906704fa1b4201dc285061a24fc771803b04fa235c744935d0a19048607b820d073e0c348b080410ffe04c408381051ff258e424e8009064e04848b491830b420f3c1a741218ffe0104098810701ee0414349820d302a13f417e8a230a5e25140318cd8820b03dc3ff813508fe122c8a59283041a4894128928681ef01043ff8131020e00240058135092a0c9c40c87e9024e0e7c07b942b092a0ed4186929d027a05e49ba8495061a4a7414482852f921a740208105059613f4090908703be2a82165c469095e0c3494e90a7008a07c41ba4179af9213a423484af0d3a1254186929d073e05e454f916d328a45c4c5a886710b6654c1e7918b05fa64ea09ed7c9076a1254b3594eb153e410427e8045214d03de40c87ff026a0ed40208131001611fc24a839f01ee59ac7cc8a9f22f2651423497c922e212bc25884e909f61b948a1824904aa44648c585af0cfe607c1c6918c81ef1ffc09a83b5008204c4004847f092a1f841cf828501ee3e6454f91790d3a11a4be484af096213ec27e86e500ee03a48a1824904aa44648c5867f0b5e0b4416580630556171c1c4879281ef20643ff8135076a0104098800908fe125419387e101ee4034127925a81ef125414282250082049c1cf869d08d25f2407d84af096203dc53f8fd5249613ecc1f825300ee49a4074867f059604f41518e0124d503de1288243049e406480a8fa709f613f433f813d20364dd41448f711f6a03dc4be413d827a50da1dac49509164a421c6ca6131690dd6234849d0b0e41ec84583cf0b421b6c1dd436d81fa077a1b4c36918ba3f0a1b4c3d107ba484a1a7c3bb0fa2216cca94327892204d2190c067041650bc25b42ef80ce263216dc40f08790a9e33e9066841f1f14107889e8543019c2a342938a460b6a145c2010a2e5982141c4d71b2909ce31e87bb085909ae25798d52bed01fe2c9807f13422b620b8c06702e10966033807909c507ee3e49080823b07ec08e8c1a83e31a0413741ed9f960bba0e1c2f7159506d61e183c50ad663520d8c5ad28b506be8ca8251049e3dba0d6c723039d066e39884a482fb01e4168817d187230c40cd81f91886132403c8b173256312436e9755118a230445088a9035a14c461f81af0a6a312a0d7c44b0992147c1c641adb25631246218067186205f461c8441028630240c893bd187d066e0cd8c4b18625bc40be8c39188613241da419b80f22c5c0ff8c3102fa30e42928c430992))) (q (ReplayFast.packedGroup 6 0x2e6426e874102ae04a209dc1f1002e0f4c2c980db13f22dfc38a870f027616bc37087a9056e3be40ad413b87a605d4340813b32664c5438a93d500f2164c06d85dd02da0b3c9a3814d099905b61e9853c829b01e426f41299c26489c91291fd2442488c0d09130822308141048b1481d7138485d40e99b523534a348bc4817b0cbc18940b7aace2482036c2b5016d019600b85a712bd0006032802b01d664ac6b18b5d01d234f46ed8961109a20fc42a87f310a220ec3988065015e1ef4102836f0416019c094997f1a26371c0a686e3000218dc31f80d5017a0444036822b0976570205ec96110aa1fcc10281d52ab203cc04e806f017903aec958d6316ba03a469e8ddb12c2213441f88550fe601941028ccf0416019c07581291a261704ac1817b1b9e14c40df4129a8da054c16981592b9201bcae940eb80ca333c0748d3d32562d746b1809d01d6344c061801c81d7019c4b0884d107e21543f982050b8257740ea8dc701d61394037991280cb03a469e992b1ac602bc5e794df109a20fc0328ccf025205b46ed4129815e64ac6b180e91a7a2f3ca6f884d107e0194667812922d630bc0c18d1318fa2f3c5ae80af325603a469e8065025245ac61786330f82005c6b194df10aa213441f885311da333c0c18d13013e223c0bf8abb157e0d649c587290f021cd439b8dcf1322204c27b81dd1b6a5f5ca8781370afa558a0c1c17f0b82560c6ed8dcf0c6614bc0c44129999e358ca6f884d107e2154402817f16ba08140d4851102da376c0948d130b5606243c08607308504a6a6f884d107e333c42a880502fe08140d281290fe62aec55f801d28da0a14169835906aa1cdc0c141898f820d242d5416d82fe572c2e0814385a605b2032d92b1ac602bc0748d3d16ba2f3ca6f884f11ca213441f88550fe620140bf820515762afc0a18ddb0e625504ae582d300ca0694093810b06361a8449690890c12060a032cbcf01d234f4c958d63015e2d74a6f884d107e050c6ed95cb05a61cc4102806521121a8418a4065a2d630bc04e8bcf01d234f4c958d63015e537c426883f0286376c032954083071ef4aed951301de0324065826500e6208a0b6d46d1a25050ec958d63015e03a469e8bcf29be213441f8855100a09e4363817f0c66619c51b85110e52519c0c4835881d3363c057992b1ac61ef45ae8205042a1744c1d807501aa36d404c822b13e60d1c1a08ccf325a344a057c0e93256377405781431d921b440578cd1069648ba0a1d6f101d303a40a18dde81d301e45af8d6501d22f440ff80af19a20d1c1c088550fe636441c38db702da060c6e8873f1bae55240f38ddd1b9221643e086e901aa19643c9418380f22d7c0748bd103fe35940578cd1068e0e0442a88c90516375a0a1c07916be03a45e881ff1aca02bc668834707022154464814282db01e40b68b5e815f02bc0c681b4815f34540578ddf033606e4142818283730c7c69f8213015e377c0c68ddd05ee03a45e88ac3158e30c415993a11bae1e3c88393b3098e134483e8dc8833734540c68ddd015e377c3d680e917a235940dc819b301a17fc4858d3e833702bc6ef81b901d22f446b2818d1bba0d3468a87ad00f22d7c0ff80a31862066c69f97732325066eb79884f11ca213441f8855100a1cc4400819b2a825194aec93c7060620d49b841b981d22f442918dd6815f063405781b59bba01e45af8dd7045a36420c6c18d325635920c6cdd701d22f440c6951f1bbd06366eb818d1b9236440f38341015f02bc68a418381d22f440be807916be0a4c6eb414381d22f44ac78dd681d301e45af81831aca08140748ddf0f66375c0a185110a9e233442b94f68307375c0c198971bb9060e0748ddf0f62364403c8b5f09b6570c46088c3107e23940748ddf00ce050c2888531030637444db872f1a7e4fb49c58cd121fa1d620c1cdd701d2377c3d881430a2201e45af8017013a42840dc80c72b2d050e03c8b5f1bae081c0338017036a359422080e91a7e377c0e0809d214264ac0a18ddd03223744ae38515118e060c3f88cd101de01bcbe141c19bae06d46b280e91bbe019c2208d3f007205f403c8b5f040e5d9c6e895c70a2a56ac460883f03ae54220dac0e91bae019c10581b51ba206440e041b59bbe01e45af82072b8e233442b93be83130b4c1bb40e98a6a03a20c1cddf0e6201e45af820716b6060cabc8d15098e0f520b6c0751b2103a603399a5031102be03c96f11aca210405782cf01d205b463d922a82db01e4b7882cf01d217820acc067281902be1bf80af17a20d341a08ddd1a2a01e4c96946d059e34fc16988011bbe03a636380b7094502be01c8d6500f20dfc1678017069a0d046ee8d15015e0c84c99830d1dc6255a043c087018301e45a040878d0235946b187bb01d216f422385e1059e05b45d780c1010e1dd426f83eb1ac2613441e87812d4d021e2f0865901ca05e45d78d4300ea35943dd82070762272c86484312b4a1094263851102ea20c409381d5010d03066a1807501d20b3c072865905a2358c6b2809d051e0b6c06080b3079a128464387a7309a13940ac4179800a01143cd82da82db1a0416880c303e2019c465413d819e18f43d78b2c826f1ddc3c08668826b019c75a4131895e06d2090ca532dfa5ee2084c0610cb504164d785011d2902de07b802b146a) (q (ReplayFast.packedGroup 6 0x3e7c0ca81651446129c4d58191009204443e3801d0d0203ecb158059037208fa088c44533aa0af40ca82b5098e08ac037818b0222345cb888b111832174c2f89754822330846228c150f72174c08889f28317017ccea82bd10720aa40ca82b514463e7ccea88e30322062c273846b087e28820cac20b33aa0af441c801700be06540b980190d02651c2db968904fa0a9c471427d84160af400b805f33aa06540b98681328e16dcb44883904fa0aa44ee8ee3244e19f45758778857b0af410580670cfa111415b8ee311aa540414b96770ad239c215ec321088a019c10588d5063a0c4c95c84452005072e16282cb2e220af45988b3d16862cfc0e58b1e859702ac1658b391e090b2ebeb820501e65734a7f87eb0ef617f46e194c11bd50b1616280ab068234845998d1b040a178a162c2bd058a509c5988b3d1686072c59f42c5963a0d0458f42bd840e152c46387f1281e03cc066855c856b0cfc153c05f117e0a1422282a7054b017c15193652d010a4e908843f2d121394b49428b94fe58e4075426b87b63dda124cc15162a256c614423180ce1e84ac841dd898e5a2450b402b80f2369c1188bc3005636bc0ee952e8463369ca978521015d08061009318836b03c41a68dac823f03a4078811e824b0c4436581b481d3029407885e11c11029603c8299057a03c4684806f056a08c477180a501d20064186895705a103a603c80f101d2353459e8d4b1a8209aca2240e980f203c414597ad040a4c6442a87f3281e2c12052c0e500f24d9468482b504620e2c2b28233187603c414c82bd05263fa405280e91ef6353459e8d4b1cfa6234350831c81d33fa40748125049254bc1a685211b2503a62638a23032203a2052cfe91a1230ec15a823300f2159414980e526ca08c41c58299057a03c45ba80a5024a131c25782a50bc23dec6a68b3d1a96350c870988c814b3424ba9807900fa4d9461d819d14460292149c65901ca01e407885e105320af468486670eea0a4c21483fd1ef6353459e8d492f52352c162972931190ad607885e119b108be59e9727045635047878edb098e20b4464975481e303c411782a5869a019c684820b2846131cbf88da8845f383c0788d09056a092411782a5098e03a2152d727066255f2117c0f11a12447c15a9753054a4dac169817f088a0a2cc3b884d107e0d6439486f502a6190411742b5856a01bc707844501e20a2c0f482cb1b5254ac21f8d8685970d3407842b581e234240a9815905690a961a68d3684930d345e240f19a9a34247078d49087e3a846a080f1098e55f4bd440f1888a2cf4067820702a61544a9588c1118e01bc12493af0fe2056476d80f118c2290c15b8c0a852710fc684829318f201e41de82a5056b07a4074c34d01d2364a152c07900ce669416842939d42199ca78843f1f9d0a36a7883c90b6a4eca145c34d16a90a2603784c7075509e603384a884ef019cbb3426b83fe08145d5416f9fe25e8c1ee94d282a3019c15241098f2612d4084412580f62772071c0b902d2038a05cc415082e102405c80672d86038c27296c12c0e05ac2b18a2f06c65d041be40e3ad86013c2bd40b984ee01e420484470172038c09295ef04f10496272812529e205bc2419828824b02e403c84470812038c3ba843d0caa04941e995ef132a60a2092c41500f2102422380b901c610f43cc84e5002e0a2413c869f284a14344d340e389ca105400b89d700920ebcaf795e9024a158c13540b98172019c02788852c0e5b04cba84e5022e158c17e839d145e5dac2af992b082a01e42048447076e141ca788a4f3266054205cc277082a01e400b84e508d2111c20480e307a61c4438b859b0d2657bc0b798733256142c1cb828b065202e48d2428ba84a14220a8d8532349038e0718079088e09e420484e502de50940a88ab5080610f20a8c079088e05443ad843d079215ac18e850a851301e42238279284a13942af8595075a293c3ad83ff26fd09e620484e5075e57a43ad855f087a0b241e440e380f2111c07181f319fe05ba13bc1752bd20b52135ca2f1561099611990dc849f1074335424d83d2139c91340a9851a02a2122c6810c5209ba121c2431f4d089618e83f8842b4824733420d8ba236fa104c8d71919079ebf4866483bb147c05741db80122be20ebc6e90751065e0cb8ca081ef01e407b41c18b2a512a0dfc10b010506e69e78300836b0cd4571888b2ace5942041c08310465bb20d7d4cd111a523a0d4ce731b51069672e924483432acc2cb8892833706bc7b2418d82ce011c0b58017140a10d4552418980f25bc4168863304b201e4023936900be5bc40c482cf02ce264cc34807d00ce5e0c17289c8831301e4023986904b2059c03e936900be019c1ce96f105a206343b182cf1222137c0c4418d8d8e178436586c32de201e400b82cf02062724148826d2ace16ec87c418980fa264c9b2819c83070ff421e416db07a435a0adc6030ca5055eb0686cd0d1a130209dc4f7061d04a668783411ab5038603c83d30b2604a40708175170210140228ee3132627e410986810799038609480790b26012c34086e1327603849b489f904f2016c27740e18b261a04370993b025217741e980e100f216a427780da82531a042c9986507a604a40f88174825304ec0f896c307a6164c06d89f916fe277c4b4806512be) (ReplayFast.packedGroup 6 0x36743ab8d94826736244b4815509ca36548f799331a160d040dc935b00de05c47a54131840a0dfc0788db1070a21544648dab0506570a08ac5830afa454a086c4d7148d041e1038d488057041cc95802a8217084c27286e9039900ae083802b1a95041e0578dad020e2f0c0858d4b037a369a085c0af1b5a041c5e18da709ae042c0868cbd2de236bc35589b90a8104366d6834b0217042cb788dae821736b405786ab020e2f0c6d384d704064e1cbae89b91ffa1b6465e8d3506e2341a083cdad015e01e4033820b16a6369cc05820709ae043408399af021636bc7fe8d06820f041c6d3410d9b5a04341a28d06821b019c105980b021606d46a5410b8416019c0a98173257201e401c8c23054a0c347719066820f5c446a5410180ce507a07ec67d059e015e186853c80ab19f4214404f802e432a019cda5238d00c607e8dd52b210036006841722a5003e083902e801b00348a684131f1200c47bb804f2d86523402e83df082a4554303800f229d00c6093800d229a104c0808f88801f1dcc08a400d801a1064817400d8066017404e84c708263e2403c8417081210548a99149229e15f42f4800f2d825b0c2b191550ee61d4c0068d95006211e48a5811908d62604574400d87ae451cafc914b1d4611e43438883001a23642e286b480631d4c2f48085178e2d5c6ca80a30a3664c49bd400f882e454c2049149082a453c2098f89006202747bb9199001e06b48a587f7021a11ec0994033ac0e02742098f89006610840a7403388120f4c8aa91530b0a581c7bb859508263e24018809d2292003c1c980850bd2452c01985df0382210c2cf910d2222086ca3c403387a6455437b80332261003e8a99149205e0154b3a800f084e017403c8681088d015602a902f2292021409391530062221c43f8867110220943ea88db0262042c8918469093a12bc8a395fb00ba16541e9948d22aa00442c2822522a640bcb3e86e1223a0a5c222846280ab015402b910d0e92451a098d14907261f5c10d821f221a448c3a48469228e1274afd8a8500b9003e2f48085072615f40189675316a109c27481312f92451c89180570b42087c085800f0722203424e8464835b17a404283930062219c7519675316a452c21384e902625f248a3912300ae087cbde414fa33201bc20b914502ea3ddc08883d322aa1dfc0ed411180de3822083d067052e08d2080c4c700de05d202ed22b00ba4194083811124ee04047bb915130120c14b779293081602a4940405d883a4a4c0808f7722a20c14083811124ee01e4b77805d1c19041e088927702023ddc083928d09164a6420d841f20ca3ee40a7800910ca59fc8a8414f8202051c8a84107a53219f40808f77022249dc0208079098e106c206841f25264a048328fb9038a12440a78447084e0c3407681ad0ffe00240998309020e043494d8ff9250d06b60428865110e0fd46f2418b840a079a0a7cbc31602199447888c931262f02088c4131c19040670680ff808e01aa02ec05d16f903ee18a8a410359025e07e823080d7340466c405d851e077c01f897d19b100fe02e82b5007e0404035864500d101ae03399a480bb0ad401f820b00ce040402e806b012e0b04576815326d637a204bc101180a01a415d809a80d7019c10584450366520c222807d056a00fc08082ed05e6054c32082750ad625fc02f93a30f960adc034405d888a01f408087c70d0206ec02e96b101fd0176080820b088a06cc340843f052625a401f946d082a14c403e84670a220ad403784450cfa03ec0dd80670c8a634c0348685098e0adc19586a1039500fe10580670202067c33e84450cba0ad403e805d02ca053c04b85350a6206cc21f806b0f8e1a040dd841508160444b5897cd007e4584536888b15a60b9c800411180fa21bc07fc75b134901ae0b2844500fa082c03381010da2093443797c914420bc4035856b0d2e0b3204bc14f00ba111403e93650416019c080809701fe063c0884097887e019c09c820b0202005c33e88e104ee10940c780970866101c2b882f310de1be49d3414f80ba131c15a8067020208b40c5813914fe053a0c5c101056a0174263814f0a6208b4033818b0416030ca41844500fa04e421f918f08ce11ac272875d0ad6592ca0a8322845b019c0378101056a0174263818b036e082c061948305820594222807d0d4257bc0a796b10da2139444582b7087e0a2c2888531039506de29a99a483172fd4b88864517d1053e6678bef2e220b04653405d888a01f49b280672176082c0cf80170cfa10145c08173244e287402e89d513ba4284b6f804903d214d429887c70d0206ec3918b83302a2bdc8b091db029e3dfc22b897282232fb417d4101856a062c08882bd33aa0404033820b045a06dc600422d8316675415e82b50202311460a87b9088a01bc21f824882030af422282b50316040432e99d50bd60444033820b045a06dc50d422d856a062c15e86de82030ad40c582bd33aa0404471818b0416019c088972709ce508a080c18b057a0ad461982070222675403781012e2208b43db97550cc629d4a9588c7181a1fc488d80f3019a2f92116cbff02025c441168bfc8373081c670940e825304a41a2834d19e906568789952831706ec3e3844500fa0af400e80170d0236cc4d4892a82230af4cea80170cfa017c4d188390552))))) (q (q (q (ReplayFast.packedGroup 6 0x15ac33e852d06ad09be319815683c7045c00b8174835319f4420826f05b105860b0867d02ae18c40d486e1142a5c9c0f581e303e62ad4b078a97070d06a631986310c42058400b867d0e460bac17787cd04de28e416c977505560ba48fc841708e60c8452081a885df005c9c642eb8c6218841914161802e19f42cb80e10d26058429686cf27c64b1c4c894d501b60b6413797271cde321c63c426f846631e20b0c63301b5055e00b80da80af19f41624017802e19f402b8840802f0c3433e853d18f2005c148867d01fb25ac1624017802e058407086310c420c34c99830701fa01fc32b82d8802f0c3429e86330c62188433e87cd02ae0c8c4d1801701f9055e186853d0c660a440378157244e19f463c9839065225ac56b952b0251055e0f4830d0c660584318815502ad09862ac82ea82c3106c318862105220c3433e853d18f20c0c137831d06d20c547d983af02c2017c03086b705620c8c25f8261152e25ec126426f8c220bbc3bf82950cfa09bc33e830d0e463e6c02e434387f60d0a1d4d49731250c3e66a80af1722333ca9082a8834319f40d04301881a37ea170c6210c620b641708300836b19f4303830f0369015632c80e500a900360069144874b1f240ac439d8f821dc20cec19d09fa3b121bfc5d100b90c16298827683073a7c166818284cb57bc2124147828e453c1829228828f42740a390ba839708140e54079b0220dfa03bc07900ed015603c8054802f005c132431780f20c5a09dc017027500ee00b803a800301e4000409980f20262183c017060d047600b811c873301e483c439780f21d1a1c9c07909f10e3603c8b60871301e41de427f80f209fa0f2c07903c90e1e03c8428870b01e48b5437f802e270a1bec07907650dde00b84a68033005c00c4375802e0e921b7c01713c50d9603c836486d3005c6e542c7802e0b1a1b1c07907990d6e03c875e86ab005c25e434f80f212ca1a6c079253d0d2603c91208667005c1994345802e2a6a1a1c017196d0ab603c82ac867b005c4314335802e1e8a198c07923490cae03c845c865301e4236432780f244d2191c0170ddd0c7e03c8fc8863701e4313431180f25ab2187c079147d0c0e03c93648603005c57042f3802e2872175c01712990b9603c839885b3005c32342d5802e169a168c0170af10b3e00b84f6859b005c1cb42cb802e0b62073c07901cd0b1603c8446857f01e44a342bd80f2250a154c079164d0a9e03c8b2e854b01e4592428b80f22ca213ec079161909d603c8b1484e301e4588424b80f22c62124c079166d090e03c8b1a847b01e458f423580f22cf2118c07916ad08be03c8b12845b01e4590422580f22c0a10fc0791691086e03c8b2a83cf01e45aa41df80f22bf20edc07916e5073603c8afe839701e458341c180f22c020dec07916dd06d603c8b70836701e45a141ad80f22d1a0bbc079169905c603c8b4482db02dc02e8253001905660708724826760a407081331faa090c7cc4133b07e05b2091cc592055047eb61813880172194005968480ef005c091869d10c601da08cc11905dd03f603c80fc821b17a442d885f10ce23741fb96f709d25aba084c38f2926314205bc2bf1f8d01f63e380db2d124f8c15b8342806b19f401a94f103d2139c12692fb0496474201ac03509ce093429e80f0806b19f40f484e71589001e01a80070d96036c33e842b05ee19141d087c30e9e005c15a8c332bde489c340811f11c620e403e8793155e65bc2f28ac50236539c532407d8f2e273416c4007806a036c01f867d0f8611144098e1d26ca01f40ce8007063900d633e842b0f8602dc3b9876d067a1cf401a831d13361a043e1867d082a60742ce8270816f131c33e842b0c8a1f0c22286cb07a620e408695ef02d6139c0b282b500fa0c4c05b87630846042437a88e31dfa2ffa05bc7c3002e19f472a80b728e61bbc11e82eb22bd04c621f8ea0821b0f4c70440cf81c23822019c14f0c8a00cc03c8d49175613e406787f1118e04c4707810c826300cc3758131098e5d3c6a140cf80f200cc27c8bab1a922cf421f8d41198e028c60580cf0dd664cc098822b098e350c290854b11824ebc0ac40cf887e00cc5d58079167a35246a08cc70146302c27c80cf1c1e35340b8822f026505c60198bab021a23049d788c511fe353460597a91a8a1b74c4181599db604ce15b8c60821b39f490240cf80f22cf4a07843f1a8100ce0a7837f02b21bdc07887b9021a00cc03c93b316a208ac1029653109a4ebc5e0843f1b0a033c76d88f5026630820acc14f021a00cca8c82d31b522f040b88cbb02620d1c5e0815902ee363a0b8c67d325a34cc4008a3d1b550566a8c801d07421f1c9d9867d02d21a0438f82b71df20c443248a01191e307a098c7c7322d04361bf86eb01e21bd4126403382a604c40ac971126b61444019867d2ace131c0b885110f8619f4c0887930e7e04342f641718d0242420acc37f01e21a0437581b32d1100ce019814f82a604c601f8158806700cc1bf80f100a64d6a019c0790f7e04c401989e52a5d00ce01983a100f21efc098951f002e06b40b886eb029e06ce26397f0835b019c01f88ca82e30d045cf414f8f8e1c9464e85d70baa19c4307895e80670e849ad8511029e00cc9ad413182622d5a0a7c27700a504ce15b8c70826310fc6d581310266) (q (ReplayFast.packedGroup 6 0x66403289910f261be4373807d282a336203ec07d06a502fe3b182c5059e257c7048763058a0b3c37c992b0d8a1f043c982d10dce26440c480bf282a2e0421e815b18f102fe3e085b12dfa484405f4057836605c202ac1430d8a01543e080570f261b1cc9586f901fa1b9c4af8991025a1afc0168685022e14440ba82fb03ca064c7f141178dd21a1491386f7022e502c9e5841523fa48940ac849f2022488a0acc65b14a5050e363992b00aa015c37c80fd0739015e36286bf059a015c02a87c11f4a64ac35f86c50206066405780d5005a050c0b0800106ca1eecaa28382828764ac35f86c5033202bc166802d044a2ebc5e49515177904b6c9586c7194e0aa402a87c1002e333c7d2949480ab1b1c02a8ccf32561b1c02a8ca7005a2e4439f8ccd0552145ca4a4055b25600b40b08143107e213442388050e7e1d0402a8f771df251b4096959d07020cec689412d9ac63584bff8bae80ab64ac0168161028620fc426884711921cfc02a80af0002537406082d7291d0156c95802d0e82050c423888f10f2201436282cb0b3e1cfc3b087630e9e19741d082d500ba05645318a67018234946b18d6105ae2ebc12f907726524a5461b812d07d617a40428c0f0afa184c13282b726ee10fc46d80b7072a01520acd92b005a050c41f884d02c20d1c1c041438e7e1d04c9581430e7e1d04394802d02b234946b081a9271631f467b41439b9e34f4ac18143271506a62d59583179905663cb87c102b2131c0d588cd10ae1b1c01687bf2e220d1c0d441b18f8206c20dac7c10e7e06c62978770835308045c8413b944a003205fc6c5027502c605f80b083431b1c293416f80ce11ba083c06705e503e610281068127024c07c415f80ce3e520aec0172789055e14790d8811f005c04740598f8e016208bc11713c105562488d6e823b0de4b2541138cfa3eda03fc58926ea0abca7340778ba6017202ac0d52a463542028c075016d010e3418324802f19f400b859130ca01fc0e584e50396005c2c8867d01ee01fc2ec8621066a1b84b93852d01c2010cc0e401780aa19f4162801701ee0d7420f8417083601dc03f826f03c6072c029837b1afe12bc1e080510685015603f8077050a03dc0d0867d0396044c03b8285002e015413389c480ab19f41628077050a072c08e83c100a9047603f81690cfa0b140f1813f028a0cf40ab81cb02aa01dc14280f703423c0408e815d18f6107c20d807700fe131c13786072ff20e14841415d802e107c03b835d191a105c20d8fa107da057437e929682bb09bc07b867d062e0f7493a415780fe01dc14280f7034219f41628017083e0d7464684170836131c13781e3039602bc015816f095e0f0421c89bd09363e841f68a2b028a0f741b792c5036a1bf45444077882e005c33e815730520b140e586210c620cd414a801703c619f418082e102be4dac2dc84c500a201da0abc07f0396139413781f902ae080c0ff827482af03dc13785f50cfa05f43038157183a30846128c270d5608520abc07f01ee068413785f5098e19f43038157185e4a9c6228c470d56106c97e415782fa1744bfc407f839619f403f815f02ae0a44310863102ba038402189cb06a9057600b81cb00fe057c0ae81f30cfa60a411f85b90b660e1a03fc1cb00fe62b426186ed05b2055a03fc0170352036c310863100fd06a60d481b1002e60a20d4c67d0352272c391404381ee274c02141a983961ba400b81e301c21b0439287c9305247bc0d4830083c7072c02b802f03c61f140fd863300ab19f402a898e83f70efc21b837483c70c6c01741a7834e1d52028c14500a1072e0e5819703c607a400b960f15de09320f1d92b039719f463c867d081a0b141ae8a8a82c30b940b04197b256139a0b0cc5703960e4a021c315005d00dec958c0e805f00bc20d8042805f00bc00b803704cd010e0218037005e00e433e85e10566005c02b93cb3052326c18093a306f653842b7402f80ae010c01b867d0f9a0a4463c81970c62196402a802f12d500de01b81e30086015c310863105a21c7c3e4819702c20154688803a82c300dc02186210c620b440f1871f0f9205820cbc67d032d078e021867d3256015c31886e1032f31e41488e8c806f015c01b86590cfa64ac63c403780761c5c01b4043807619f402185970bee2ae2021c057136a116433e80430076176402b89b500aa53c4089c1fb1081010e021805706ba09bc00b8417081a19f420d841f007617644da8055151612bc0cd8197072d010e1ae826f002e105c33e841b083e00ec2ec804302de34646bf9248808719f44c78057087210dc1ae82b10cfa3c0413c803b2bf209bc20b841b0bb205a40898043039e078c2e983ec8087015c2068dfb00860dec513427984de105c33e841b007609e43bf81e324fe139a13cc26f00ae005c20b867d0836107c01d85d9098e01548b98027154605bc53b830903462e5c0ef8b8724924ba45ca426f802e106c20f82788367112c0d941e3861e2fba07dc0232d6100ee07d867d0bc203ec2c8867d03c6272c7aa803b18f2015416241618cfa31e207dc1e302c24c1c07d41e38a7a03f633e88410c6619f463c85970cfa14b407e816126d6165c0f1862106662b8ca7881f30da219f407092c7070d078e0b0867d15723c040d4927a82c305840f182f1002e0bb49ea826f0ac6) (ReplayFast.packedGroup 6 0x10fc8f780950c8a002c20a805900661a0400980f7004d002e21f8681002601bc15a80f70015025621f91ef00b200cc3418681074219f4083832f065a010c04a842501da17ec18186112b12101a083d307087e004c1d0867d012a1094322810711ae419c1ad4107874219f408340958d020252083c2b71e260a5a04acf9702d90166340843f00261914576807d19b1004e3228012802b17d449f401382260cfc00a84c7087e0e8433e8095056e0a8c02c801320ce03fc6e640598d020cfc33a850300b1025619f86810f8e0d4419f80150d0219d421f87c70e2220e41d0867d052e0ab404a8a231c1103fe0b081f901fe09d46148c47182a01d4a0787b31bf903febf882c32fe2152c46387f1181a541c138400f874219f4083841300ba05ac2128feb04a23ddc415800e80fb0e8433e904f0222002e1d080410816002a00ac68100fa1a0439186810cea005420586110f8e42ac9f18125156e143c07f8404824b004c29b4015802a1a0433a87c727c626444b3893e802b005434087c70cea4f8c4c8896719b1005633e86810a22005421f812523de60a2092c681024a11cc029412dae820dea092c681082605b208fc06707420712006c00d229650c47bb4117838e01e2065c0cb01e5044e01f853e820f01fc09d40fd8d5201d413f40f79c4e00ea075c21107be280a055c0ab176902fe207824e815313ec021408d90825b8c63c407f816e094c02e406b80de02fa010c40d081e413c05b8079081210348b0840b081e008403583fb00fe023413181552176019c0c486a8811b02dc03c805f031a42ec0aa905080ff02dc414893f1a02011c0a3406b858a008605b8079081210348b0840b081e10fc005893f04c6055485d804700d602da004c0bf00f20e7c05b8009008e05ac3cd8f7e801302fc06e800b00f20e7c33e9161016e184485d802104f6219403f8008804342ec1cf81c714fe03ac2488ff90349002685d80b70c2201e406e80a9017e002417b80211a620a4c750856b05e21f6443740218fd21ffc0d28021092234eca75400b80f20e7c33e9161016e02a402f91ef26d2011c85d808d034a00840d1849104f6002c1e5408d816e017c9b48047217619f418180790066065411f88650ad2101c046952d13da0022046c2f711fa0bea020c43f016e19f406e80bf00f20e7c21285110082017c8f79369008e42ec04680332bc20aec15b9116811b0e7c33e91610cba02a40108a6901fa041cb2482e70bd204bc1144041816e01e406e80a9017e0e7c02090bb008e05ac0b3879b1efe0232054c03d17b502369138079073e19f48b080b701ee0e9c238885f1b7223740469258808319f406e80bf00f2049c02080f7022602a40ca885f11ba6154046c39f0cfa458432e93730119044e03c80b700c23c5c14983c70b6a0e7c0e38a4b231e108c4a240a980820e7c33e91610cba008453480f701fa041c173812f0151041e524926681fb493c1e7923e81ef19f432e98552c92023206ec3a1081e02dc022879b117e0b1416487750f224fe463c40bf816e07c405b8ee3117e18a402d8681058a178420782db326664ac0ab8330815b191441c407980f2488203fc21904c501e605b813902d602dc03c95e90272106420a92271f2e047c391840900920c0c083861105f2098c49f8753090a02344c682f700fe1bfc1c68360811b46a489b8247249d022617b97be80f302dcc2595e91f2e6152032c1250ee5015604485ad0b6a1c92016c03b195e328c02a82a5005a2e340ff80651946329c0168b8d00aa00ec657801f039e1734c598cac80cb04f46594055994a01e401d8caf1946007c659802d171a32b402a80652b1e313c4608775115205341f594ef195501e665282a5005a2e340ff8ca300f2073c01d8caf195a11343c0802d171a039432c803b195e328c3da8cad00aa053421e8cab07d620f203cc1cf007632bc1528c4f0c7e00b45c681ff089a32b2036c5cf29965cfc3c280dc807700ec65982a5195a0d240168b8d1946563c46387f1087e541c652403b994632b4152801f039e10fc22d8ca4805b328c65682a5007601d4016403b80ce082c263902113b500b601d82a5195a00b41a48551118e1fc4077809d195e0ea40668c4f00ce56941d88389038900ee033803f087e05d465284c70075015665785d100a9019665682a50f760d24c444055995a0a9465783b10f760d2403a91b110ed00ee656802d2a560a92016c7b70f62073c00f8cb280470b142048774803f004c00f80f7002628d4c95884118f228bc036801381c264ac01180130589008e00b80fd017e1afc36287c1059e00ec37c8741004600b403c808d05465312016d68f3051008e01d82cf0df2005c00986c510820a5c63c80e51d1a5a3c16d40158f824f8c3b84013817e19f43e08771087e00541d08055005a3e1c0098023034202b2016c6c50d7e066403280fd02d9005635f86c503321c4439386f90d8e00b432284c7074219f43e081132d824cdc0098015134a045ca6282b70445044e3e086bf0d8a066421f86f90e7e1c4439384c70742191433e80bf0d8e00b40898f870026008c0d089a5022f419c14b82fb057103f607e816b022e1be405f805509ca46dc13541178d8a1afc1668199058903f6070803a815b1cec528403b8d8e00ec05f86bf0d8a559c05640bf8d7e1b143e08763017e))) (q (ReplayFast.packedGroup 6 0x246c12a829c80c364ac02c828b00c200140e782b318a618fc066828711e2239c3f993af1d2d018614581ff00722e52028ccbb00b21744005802782520172002c28b000a02dc03a8cba800b333c65d80050536009c913400580de01e41cf8051000a42ea028c06f00f20e7c65d8059024e125408b84e50c22174403592692c7265da013c06f00f20e7c65d84c700b2073c2e6816b2176124424a8709120a240c42588ed07ce61e41d88c53004e0f4c0898a80804f044c930400580ce01641458cbb00a200b400f8949000a21444508061098e13940b593cb004e0a341d88fba80c30a2c02c802d1292213c4728cbb2d46330c6748b951efe4f8c39186a1086224c466f8139008e018408c834480a332ec0858cd700a2489c265800080a332ec145816b00a100161458059027201bc57d809d000904e665d8051051504c6c95802c825b0acc1214129b25664ea080c0c304ed037603780dc8147004c051803481770dac66e40b5850a002a058c26d0ca501b614c800e80ab36ac026c04d098e2ba4c95806c809b01b4118802b009a01bc05884a11266027463a80b500aa54bc6a740558416042c3e4805502260a8205ac231009a01bc01580b1126631d425080b51a162f1c051812d184d02c6029851101620a82026c0bb0a2201340338338817702d4685806d325602ea05ac06d02a604a405a8d4f00a654ba05ac6eb074a27ba036cdb1050608c40158db1040e01b4118802b1b625d5446688570f76081caa285cf06965c7463a988d1982353c35082b3184e040405a97c1178d04062888231009a019c0e281010a7a027414440b5846202d4015412d856602ee05d8d4e8253082c0338172811b0a142754007800e0232011c007004500ae003802a81c7001c07140b9800e02e2092c007041902be00380ae8003001c0004099800e0262090c0070731047e003817c8237001c2494113800e0e22088c0070299041e0038362820b001c6df40ff800e347207dc0071ef503de0038da081e3001c80b40eb800e3e6a073c00703ed034e00380d2817b001ca1f40ad800e0b12054c00718d502960038c54812b001c6ac407d800e087a032c0070435017e0038bb680b3001c6724043800e35e2020c0071a5900fe0038d748077001c6444035800e06f2019c00719d900860038df28037001c6fa4015800e29ea009c00717c100460038d80801f001c63c400b800e2102004cc4d17c6076a003c681001e004c0038e0900de0ad4008800900150046704803f00de001c288800f0582058400880131a3e60e4194854b087e231c3f8940f0251004670482b500de001c005c40b0081001e00880ad0026002c008811f000e003c1d082bb11c60ca45ce80a3033500460058007001e004c160897b001e004c08f8b9d3072148464d400b800e003c009803f00160b0415b897b30722e74af08521127d002e15a8007001e004c004c64511c5001e01080090026047c00880b700162fe400385f48023002400783a10cfa004400a90e9305100461d0867d084a08241a94009802609340078285056e002400a86750d0610fc1d0867d084a0d4cca1823b047241f46d1855f0ad2004400d8105058d0056b1e9828801f005495c800f087e01f2010c2b5001100560078013049a10fc787400f80260054273800f00261914078843f1d42005401082b50066002c3a782f70cfa07a401a8f972bde50cc9d94035874219f432e8a6502361f7456240338e9e002c17b80130742197420a84e7006a29943ee811a804300540098645087e3a840788033001e005400984e702a6002c33e806502e90056007843f1d421bd4021873f16e9003e0a7864500420054333800f002603c420a803b23b6139c5328b23239d00ee01083030016017c1c580bd001e008400a8667002603c420584150d0610fc0058c3b056a010c1b8803b056e077407f403b8606002c02f838b056a184417b80132a023bb42af84ff073607a42738f7914ca094480e40218262004c0078015004203c40098033882a00ea010c01305822e9a00ac00f02621bd45ba80a92b59003e00580131c120054ba9972700423e5c15d80a5046610fc0908ea1001d005670482b500b2004c333801500661de42fa84e71dfd005615a8f97002901660058e0918760adc01080591f2e4ecc3cb8409025a24fa02cce09056e002c04d82dd074219f46ec84248043002c04d82dd02a637843088303074219f4b9390e32b5a3e5c02f8d01087e067407381d0801301bc03c839f074219f421f84250012008201dc4e708e5002e21f809500760ad402c800b0066025401d83a10cfa1a0481593b30dea004c27380ea812b0164009800b288e5c9c15b83a10cfa19d4341868130520c0c308834f134a280451181e9104100ee322805900661a040098069012a00ec6158c19049601d40dc409580ee311201dc4db2a920c7c22d8c0c80170164009843f001600ec1978043020e1b441d0874101f63e1a01dc09500161a8432280590066004c0e7936b09a600ec089951902c21b6407b9654820f004c33a868315a2002a04ac0590d0200cc21f91ef0016025417d96c3020d025633a86830016265c21f91ef00b200cc3408013065e0cb402189c7012a553c0764095874219f418186111f2e56244fb400b887e47bc02c80330d02025420a800b0efe041e1ec80ec8017) (q (ReplayFast.packedGroup 6 0x3bc462889b1142424c1d888770056302cc0794ab0f0a18e431d84ad1a8a037c6a1802b0c16318452d8523329e5b8c2248d23092e4fdc072c6a70439037e015860b14b6295c0508c510212216c6a1812b0f9e1a9c2298498815718dcb4f80950cb202a2021d093015900960d68d49008602ac17280a3003e35f43d7988918d260ec6ab80750ba202d460a80010a4a03d401284cb1ada25a41d880df01d634ac246848928ca53ec1f24025814602ac0218d490ba206b403a82e5003e35f43d7983b1aae6224634800101ea009432c80e51fbe05e439140f5835a352400f8d7d00860b9426380f507621dd408883eb1ae653bc45688af11421fc447680f3266207643c289692e8e35b207ac4c7035a007c6be82e500860f9c438887b10ea22743fa88eb01e64cc40ec8785095a13946b640258156028c0d68d49003e35f4000852505ca010c3d7983b1aae6224634865900ea174435080f5098e1be4394802507620f9c43988e527c1009607a83d3004a028c36486c1015606b46a4801f1afa000429282e500861ebcc1d8d57311231a432c80e50ba201d405a8c15002e060c08985bf011e404a07ac0a30d4202ac0d68d49003e35f4000852500860b943d7988918d203ac08981110046075c6b684cb01c23bfa075c0ab014606b46a4801f1afa0004292804305ca1ebcc448c693076355c03a85d1016a30541d880df1a5605fc39897590eb2244c43a83e509160f9a06fc26901320d9c85840258146000405582e50086007c6be87af000a2114359812f1a5600940038d7281a3255cc1440cb803e028a019c44b0a26523c46387f100d623b446088a90f76503c66381af2b6601cc0428033030213d40c287e4817f61c4032408f9dc6023a05bc00b329a003a051c0fb00b1025e4ab8f928083001c020408f92ae003a046d7f1175d0026004808f0ba60232047c02b0012173c004808d8dee0162004c285001664ac00440498b2a5b040164009850a00240054019862a4c1c002400980620a140468009335e019c00c8151060618440568e8d22360a04331857105ea59440244009b27600c4b7898293276005c01882850606615447c8263014618340044019803226da045c129001500c6018808b002e419a045c285054613aa018c285016a006475c80311dc6038400b8b0b19962c22032c31305f60012018c285006200b2024c31910de0012018c0671f2a025c06d40198092057c00c841d08810066094801900920c4401880bf083a107c03282371935019603280f53051019658480fd25b50126024818f011623e40f081eb06564f6a030c2db015901260b780db06da084cce4836a805b1dfc18e800480331d043e280de800b0124154802d001e5bc4002804919a90016016804901aa018401c80650032001410387bb31122e3a032c005040e00643dd95452b1d00b6032802d016e023c2888061009203445c8801f019503460248005002e547c28b8cd5036a333205bc02d011e001410381cf016e006400285110f76005c3b986a1021d032e0808518816f073c00c802d011e001410387bb0b9e389c08791b52a921d4c02a408f800a01940474069a7c60384519406585660182024c019016e0014024806504fa523c4668857019600b40348948819702dc032800504fa0064c9581cf09ae173cc4696f10b490196032802d009254bc002408fa92a00b2032c0cb00ca00e41598b868093019400285110a3e144c0478049023203ac5cd4049811e034400285130a3e019400c8017005a01240ef8b9b1726085c39f81b11c4d01260028019002e045c1538519018601241f583fb04e6332208bc067036d023e00285130a3e019405b81f917f62fcc047800a8197019405b800501961444289806d022e04640fc808f17e504660ae873f041e2e4a08bc06d000a032c28f8065016e2e6c5fd80eb930a1462068c00509ae073c26a851f003e0132065c299001e019405b80cb04fa00e40ef40cb803200143dd82072ab90196002852100ca073cc9580052a5e00b2052c3b1022101ae03880ca80cb01940028203003214849dd88c711da01ac2a28287025a00b2035c0050406006429093bb000a135c4668857118e23b400c80b72e3a173c8e28977005a623431d86390d561a94357806b26ee5bc4503406bade2282a032c00509ae080c00c85212776231c47680b704fa26744cc85cf238a25dcc46863b0c721aac5c540338bce1cbc39993768033001401981cf00ca02dc08f8019005a0acc05280cd00d500ce09880198032073c00284ed039e06ac26b80ae80330014a978019003e00ca05bc28500c30184005406b93b200aa030c0d10dee03ac02cd93b00b9014622581d2809314c40c881c50a1204d421240198a3e02ba002c05100b200142e88cba800b0184016828b040a01643de931910a623b4334806105160164016818b000a01840168e27051601641a08c97326608ac0358c53016e1e0431e8cc3107e00645ca946d05a601241348cbb00ea007c67496f310a2215440d87f304ae03bc9ba89011022219cb3a814119be0fec0888faf048a47d2024cb951522327a00cc28b00b20014030802d1c4e0d0464b9933045601ac629863d198603943c086eb018a51b4169815301860ddc00c89ab044201240e88c9f02f60d6205bc28b00b200b4102884d29b901ae3de863f0482) (ReplayFast.packedGroup 6 0x8c26a85130992523c46088a9005201545d58d4501ae5f92014c0250022028c00180150046144ca4788c11152132426a81bb005230dc69140298892653c6a24015804a000c00a8023815e13540154015814602d400a8023006e02946b04023804a000c00a84d51a8e02940054015804a032c00180151ad213540264015804a004410380cb01a6000c05180b5002a230caa293ab0046147c26a82071816351c5d58c612dc6348c3989465091a526a011c015118e23b43f888c510ea081caa28017006e35845d780d51a86133c03a80810ba260ecc118d5f013a027c6a8896907f60ec41f2839f27ba109442d810d26825bb49fb8d2504d2021c8fa4015a91e563c28f8bae80230094001823509aa0302001c0cb007a0094069800302c20054560854d118222a444480a3016a008c0088a8715062eec0208d771ad200a46b8994f12d21124be483b1186e51b4b1d8d2f263a02646ae4029918e1fc403588ed118222a40c084f300a204dc39985ef0b92170c2e880330771008e00180150a6e009406981611582153446387f1014600f403588ed11864eac460883f118a228400b80b5008600fc5d98c1314de29cc6b0954518ce013c02b843112d235ac6a380230102608c2e880a12d4e00a43c28d29029609a404c8083011e32d202bc0150006058401280d31582153401e803f2a8a319c3ba83b11a8e01d4ad2404f802a000c01f803d004a034c0b08d553076351a021c03d004a034c0018015158202d402181610a9a017c46387f11756013c04040438e5e00f401280d30006058400a8ac10a9a231c3f888c311ca4eac46088a91112028c05a94ef2fca0fac224994f017a551403894b5129e11446088a6b18ca00140218d5300ae349c4dc848128c9015ec96805680e3000c0b0802501a60054560854d007a230445497e501461124ca780bd29de231c47687f11abe115403880751a8501c6531806b281e128405090053046350a02bc269234d010e663952b28d658ec1f780a1072100f601280d30006058400a8ac10a9a230445480a302ee05c40e697e508920304ca780568007000c0cf8015004a02d401e80f1069a2a34c4985d100ea231446383a910ea1fc447680c907d202047d89822807b000c0cf8015004a034c05a8549118a231c43a88a10fe223b4021803f1aee05c45378a730ba201c41038075307601ac040980f075256941f487850c76032401e83cb29d61f943f1814b143d010e01280d30a92231c47688c11152231443a80030146005c05a8073039207f410380b900fa09c40bb80430ba227ec06194ed00de08f41f583e7084a0ec40894073804a034c2a488c711da1fc4001819f014602d4039808100fa09c40bb89fb018608f4042806f0085021603e85d1004a56941d881131eda41fc1be9082810301d40774073804a034c2a488c70fe2230445488c510ea02d4039807d002201d4397940f01e6025406381d5019a0324c7d84f501520fac32c843d07620f9c1f185cb18b60f2c23e8e6680e700940698549118e23b446088a9016a1744c11980f0c7a013c15f82bd02ee029c03887e310ce233cb3a84f1089e0302027c5d1301e18e431e8549118e23b409b88c510ea01d41d483e903aa0324c7d94eb26a25902001c19f002a009406980a3002e02d411a802b14ae296c07c8c0b009a403c6a398930e5e551463080c3015a109c02780810c12000c11a802b3126230445480f9034e0754a5084490376653c6918d4326fa3512001c4273126231c3f8806b00e663ecb2088870fd2000cb08407383aa061c0c283a900e61f92040c02b046a0094c4988c711da01c40568427016a302c06180f9002e5fccbfc82150c7218ec2de8081010a669497b816b012d021652d8a57081610546a192ad0d4e550cb204081a0e6105484240718b92182c332404f846a00acc4988c711da013c2c085870cc9013e11a802b31262304454872f01f2067c02781a70942075406488fb31f6528442d857700ce219cb389026809f202c040808531f5005601280b5002a013c03a8c0b00e20296298810080e301d410380d300561544aa28c6111864eac460883f009a296c52b807100e62eac01496e31a4500a6291802928ca4fdcae581bf06bd013e00a806f004a034c05180b500fa09c40bb82350ba2010c0b081cd064e1544c0788c51182230c31f8875107e4eac11e81112dc60ec412483e1137251947ba95ca808706ec0278249000a55dc060404181a600440bb8c6d153a624a00ac00f004a034c020952b040e00542a888c70fe203cc06380a51756017c5d695a50cb20ec402140a58082009406982070aa2231c3f880ef013a0c12020c015039a064405a8271018614c46754015804a034c172801500fa05dc76688c711da08d42e8887713f60ec4088823c802b0094069952b05ca154446387f101e6033400a80111aba31b41fd877500aa0ec42e88876802b0b9401280d30aa2231c3f880f3019a0754077806b11864eac4628875016a02ac00a80410ba20f8c05280a8808300ac60585c90b86350c6308a5b033e5b8c69191e127ee03944dc4015804a148c050838f0b0200542e88a57074e350c42d812b26dd005601280b5002a200c02040ab804a148c05180d305ca154446387f101e60334035952b016a02ac056852305ca154446387f101e6032406681d9018e)))) (q (q (ReplayFast.packedGroup 5 0x5400e8a5d028a05a40b18a2b025264ec0738043001613940f68c9904d2321c30b82ab05c5010e094993b00161c6cc9982ab05460e8c2178042809301a408e959503d9011e00e807e8073131c1e9803c802b00e400a800f004a14f200ac00f0252003c27582f7050a64ac009952d0029010e4cf8296807300e400e802d001e1a84a128213146204ca01cc01d2b76003a00ac01d0029009e013800e806300e4af0401d81ba07c400e800b001e037400b895719b1006ec99801a804f011c0b589cf07b21e6c39180b104c100763088027044e0bdc01885bd048e094412c90bb06160bfc00e8043029246ca021c02705ee089c018801d0c22010cb5d9414803b00dc159801d01ed010e01382f704b20bea018c0dd03e20172013c06f006201e412880268073084c9d0878f0f1a5e640a98017007100c6c958013008600c4a964043802e104c06e992b002607c48ed81232a590106007801301d100fe1598028807b001401e88f28053003c0948028807b00940164029801e64ac009802918e500ee0018053193500e627595010ad207bc7718296806f5bc401b95bb1cbe5404c958a99005900de012938d013613ac01c8442806b0384024403381c6004a003c0e1327664ac0078011002e26cc1a380052f820004a8f801713660d1c00283410e9e2e8437580c5011a54bc263837b146655bc1b440038006004c00f80330016003c01a80e10e26039c0338537000e005c0128fcb018a4ecc4ab804b01660dca01ac033001e002c00b816b083a0342019c0030026042c0cb4003800604a401584c700ce5bc4c95805500420acc019812500b900ce0158033045a079c0e085cf0c7e3e8a019c055005600a46c9959b18e500a601585cf00b900860158009184a03dc1178c1d00423082001c4c7001e000c01587bd0a220094263812700ce273c515817b2552509c6698d9a804b05a40b18067004a00cc2d78029327500ce0b58e088053018c38d93cb263642cc048402580520094c9d80e732665c4a014c005004a0384983402582d660a2011c70d05be004c27281f480431aacc464013b27601dc009401b817e00b2009c01300b2174400d84d5015d004ec9d8023001e13ac1bf8017003600ec01a80cd00ea081c07987f1118e046c2a587c50a221dc439f80210a2e083c00940238012008c00d811f05665fc40084023b2760dfa00ac0d920b100460128003098e032c0698011040e008c0148015175e350c267983b00ce082c6af8d51080a01ec44a4015804a004405180cb002a081c0148d692b8e230445497e5089200ccca78d5e806700940018029099e350a014c0250022028c00180cb002a) (q (ReplayFast.packedGroup 4 0xacc95806d002e017c0ba84050c22023c007801a8057019401680130056010401f853d04265bc431f84c727423a443c7805104ba0a3c13395ef02ca00c419b8063018e0a7c41693af1192239c02d8511216a0414334405b802e01c4212405184264e843c8802d00ca1a4c00b829700a222fc314805b00c1014610993a10f1a50944eb95bb01750106020803480930144c14404381120bea014c0490051001601480430009009e78480288047009c0024015802a008a01bc2f7053200da012c2f7004900f617b803c80630a64018800480830104002407392ae00a2038c299012501be081802880d700a41d1800480d3321c01440638532301a02fc0291f66001202ec0151fed01664e4802880af0bdc88f4051853228c2027c13f0009013636480048097005489f4047854600a201cc145000900d600a9130805f00548be401d84d200a2008c3470021003e005800f04d20dac3cc80b6801b005402e81150019005600a801d019e006200ac015006a011a00ac0473276013c023992b0016005400f804d005e255c151800501c2007401c802d00d2012c08e907103864f5412d404f803a14ea026c047002a007402680db27aa013c024c0e1009264ea027c04701c2005400e804d01b60c7400b8145327664cc1d180b312ad013602380e1063a) (ReplayFast.packedGroup 3 0xe4027806d01ce048400c8015098e05a40b182fd1456000c0028c9900ba185c00090db015d005600b8007800e0054006400780360384007801f00aa0034071804f01ce007400182fd00ba001a00ec01b002f03840068039001e64ac00c801700da4f54014993300d602cc039401b801e007cc95800d00ce01b400b8053004e434464d401580660052007c00d00ce004cc9d80410a7a5bc40b5803a801b00b4070802b325601b4006801d008e006c3088026801b00b40328693005664ac036804d00de005c14b800d0c22023c0228058801b003c00b8297083200acc95806d09ca01a4016806508d20384076800c801f))) (q (ReplayFast.packedGroup 2 0x3426380250c22000c01f8037008600f2006c013000214f402b8034800b000400280250a7a001e000801100690016c9d8175098e50940008003007e084c01b80488007004407f804a800300340278039001e64ac000816b1a02008c07081f1152e04840834001800e03842de800d00ce003cc95816101c6) (q (ReplayFast.packedGroup 1 0xcb78800d0026131c0058054801b64ac00140018002022a005c0010041001e00080f6800b0004619400380160006000992b000d0006002993b0002) (ReplayFast.packedGroup 0 0x240008003001a001c002802e8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36911 : (runProg 6 (evenMask 217) (s36911,get4 s36911 0) p36911).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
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
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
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
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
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
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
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
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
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
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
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
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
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
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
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
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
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
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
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
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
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
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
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
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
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
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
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
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h20 h30 h76 h82 h84 h88 h92 h94 h100 h102 h104 h106 h112
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s36911 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3451,Z6853,(R u1 Z3 1)⟩,⟨(R u15 Z761 15),(R Z4396 u106 106),(R Z7572 u92 92),(R u15 Z761 15)⟩,⟨(R u102 Z1905 102),(R Z5348 u112 112),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2744 113),Z5956,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3665,Z7028,(R u1 Z199 1)⟩,⟨Z1074,Z4548,(R (R Z7709 u30 30) u94 94),Z1074⟩,⟨Z2146,(R Z5491 u106 106),Z2146,Z2146⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6196 u82 82),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u88 Z393 88),Z3861,Z7167,(R u88 Z393 88)⟩,⟨Z1297,(R Z4758 u100 100),Z1297,Z1297⟩,⟨Z2338,Z5606,Z2338,Z2338⟩,⟨Z3091,(R (R Z6524 u30 30) u94 94),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z622 15),Z4168,(R Z7286 u82 82),(R u15 Z622 15)⟩,⟨(R (R Z1627 u24 24) u30 30),Z5085,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2544 49),Z5751,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3238 63),Z6747,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3517,Z6891,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4452,(R (R (R Z7633 u30 30) u92 92) u94 94),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1967 102),(R (R Z5378 u100 100) u112 112),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u102 Z2789 102),Z5999,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨Z258,Z3719,(R Z7052 u82 82),Z258⟩,⟨(R Z1154 u24 24),(R Z4588 u100 100),Z7736,(R Z1154 u24 24)⟩,⟨Z2193,Z5530,Z2193,Z2193⟩,⟨Z2965,(R Z6248 u92 92),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z450 65),Z3885,(R Z7199 u82 82),(R u65 Z450 65)⟩,⟨Z1343,(R Z4803 u100 100),Z1343,Z1343⟩,⟨Z2361,(R Z5649 u112 112),Z2361,Z2361⟩,⟨(R Z3120 u92 92),Z6568,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z686,Z4266,Z7329,Z686⟩,⟨Z1726,(R Z5120 u106 106),Z1726,Z1726⟩,⟨(R u49 Z2597 49),(R Z5780 u100 100),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3258 127),Z6775,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3591,(R Z6916 u82 82),(R u1 Z44 1)⟩,⟨Z969,Z4492,(R Z7654 u92 92),Z969⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5411,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u63 Z2820 63),Z6091,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u102 Z292 102),Z3758,(R Z7112 u92 92),(R u102 Z292 102)⟩,⟨(R u88 Z1223 88),(R (R Z4660 u106 106) u112 112),Z7762,(R u88 Z1223 88)⟩,⟨Z2238,(R Z5550 u100 100),Z2238,Z2238⟩,⟨Z2995,Z6431,Z2995,Z2995⟩⟩,⟨⟨(R u76 Z496 76),Z4004,(R (R Z7236 u82 82) u92 92),(R u76 Z496 76)⟩,⟨(R u20 Z1399 20),(R Z4852 u106 106),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5709 u100 100),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3154 127),Z6655,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z720 u94 94),Z4304,(R (R Z7351 u30 30) u94 94),(R Z720 u94 94)⟩,⟨Z1809,(R (R Z5153 u100 100) u112 112),Z1809,Z1809⟩,⟨Z2653,(R Z5833 u112 112),Z2653,Z2653⟩,⟨(R u127 Z3291 127),Z6814,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3637,(R (R Z6987 u30 30) u94 94),(R u65 Z118 65)⟩,⟨Z1037,Z4524,(R Z7682 u92 92),Z1037⟩,⟨Z2109,(R Z5454 u100 100),Z2109,Z2109⟩,⟨(R Z2880 u40 40),Z6155,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u79 Z343 79),Z3816,Z7134,(R u79 Z343 79)⟩,⟨Z1265,Z4700,Z7795,Z1265⟩,⟨(R Z2266 u12 12),Z5579,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u63 Z3036 63),(R Z6487 u92 92),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u76 Z593 76),Z4048,(R Z7255 u82 82),(R u76 Z593 76)⟩,⟨Z1492,(R Z4887 u106 106),Z1492,Z1492⟩,⟨(R u113 Z2526 113),(R Z5733 u106 106),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3208,Z6715,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z742 79),Z4346,(R (R Z7435 u30 30) u94 94),(R u79 Z742 79)⟩,⟨(R Z1839 u40 40),Z5190,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R (R Z2698 u84 84) u100 100),(R Z5852 u106 106),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3359,(R (R Z6835 u30 30) u94 94),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3460,Z6870,(R u1 Z9 1)⟩,⟨(R u15 Z768 15),Z4418,(R Z7576 u92 92),(R u15 Z768 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5360,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2755,(R Z5964 u82 82),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z221 65),Z3680,Z7034,(R u65 Z221 65)⟩,⟨Z1083,Z4552,(R (R Z7722 u30 30) u94 94),Z1083⟩,⟨Z2150,Z5506,Z2150,Z2150⟩,⟨(R u49 Z2921 49),(R Z6204 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3866,(R Z7175 u82 82),(R u1 Z408 1)⟩,⟨Z1304,Z4765,Z1304,Z1304⟩,⟨Z2343,(R Z5615 u100 100),Z2343,Z2343⟩,⟨Z3095,(R (R Z6532 u30 30) u94 94),Z3095,Z3095⟩⟩,⟨⟨(R u15 Z634 15),(R Z4174 u112 112),(R Z7290 u82 82),(R u15 Z634 15)⟩,⟨(R u88 Z1652 88),Z5091,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u49 Z2548 49),(R Z5767 u100 100),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3244 63),(R (R (R Z6753 u30 30) u82 82) u94 94),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3539,(R Z6901 u82 82),(R u65 Z31 65)⟩,⟨Z889,Z4460,(R (R (R Z7639 u30 30) u92 92) u94 94),Z889⟩,⟨Z1989,(R Z5393 u112 112),Z1989,Z1989⟩,⟨Z2794,Z6011,Z2794,Z2794⟩⟩,⟨⟨(R Z272 u38 38),Z3733,Z7058,(R Z272 u38 38)⟩,⟨(R u88 Z1161 88),(R Z4634 u112 112),Z7740,(R u88 Z1161 88)⟩,⟨Z2211,Z5536,Z2211,Z2211⟩,⟨Z2976,Z6259,Z2976,Z2976⟩⟩,⟨⟨Z465,(R Z3946 u106 106),(R Z7221 u82 82),Z465⟩,⟨Z1364,(R Z4822 u112 112),Z1364,Z1364⟩,⟨(R Z2370 u38 38),Z5658,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3124,Z6583,Z3124,Z3124⟩⟩,⟨⟨(R Z695 u30 30),(R Z4274 u100 100),(R Z7335 u92 92),(R Z695 u30 30)⟩,⟨Z1736,(R Z5131 u106 106),Z1736,Z1736⟩,⟨(R u113 Z2621 113),(R (R Z5784 u100 100) u112 112),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3263 127),(R (R Z6782 u30 30) u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3596,(R Z6934 u92 92),(R u65 Z65 65)⟩,⟨(R u20 Z978 20),(R Z4500 u112 112),(R Z7658 u92 92),(R u20 Z978 20)⟩,⟨Z2083,Z5415,Z2083,Z2083⟩,⟨(R u127 Z2834 127),Z6107,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z302 15),Z3762,(R Z7116 u92 92),(R u15 Z302 15)⟩,⟨(R u88 (R Z1230 u84 84) 88),(R Z4664 u106 106),Z7767,(R u88 (R Z1230 u84 84) 88)⟩,⟨Z2243,Z5565,Z2243,Z2243⟩,⟨Z3006,(R Z6456 u92 92),Z3006,Z3006⟩⟩,⟨⟨Z512,Z4008,(R (R (R Z7240 u30 30) u82 82) u94 94),Z512⟩,⟨Z1407,Z4856,Z1407,Z1407⟩,⟨(R Z2475 u40 40),(R (R Z5713 u100 100) u112 112),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3165 127),Z6667,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4320,Z7361,(R u15 Z726 15)⟩,⟨(R Z1815 u100 100),(R Z5165 u106 106),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u20 Z2660 20),(R Z5840 u106 106),(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨(R u127 Z3297 127),(R Z6819 u92 92),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3644,(R (R Z6991 u30 30) u94 94),(R u65 Z129 65)⟩,⟨Z1051,(R Z4528 u106 106),(R Z7686 u92 92),Z1051⟩,⟨(R Z2133 u106 106),(R Z5460 u112 112),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6171 u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z353,Z3827,Z7141,Z353⟩,⟨Z1274,(R Z4710 u112 112),Z7835,Z1274⟩,⟨Z2295,(R Z5583 u112 112),Z2295,Z2295⟩,⟨(R u127 Z3050 127),(R (R Z6496 u30 30) u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u76 Z604 76),Z4132,(R Z7261 u82 82),(R u76 Z604 76)⟩,⟨(R Z1496 u94 94),(R Z4898 u112 112),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2530 113),(R Z5737 u106 106),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3220,Z6721,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z746 79),(R Z4354 u112 112),(R (R Z7442 u30 30) u94 94),(R u79 Z746 79)⟩,⟨(R Z1844 u40 40),Z5329,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u49 Z2706 49),(R Z5858 u112 112),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3380,Z6839,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3488,Z6875,(R u65 Z19 65)⟩,⟨(R u79 (R u76 Z789 76) 79),Z4424,Z7596,(R u79 (R u76 Z789 76) 79)⟩,⟨(R u102 Z1957 102),Z5367,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2776 u38 38),(R Z5983 u92 92),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z232 65),Z3697,(R (R Z7041 u82 82) u92 92),(R u65 Z232 65)⟩,⟨(R u88 Z1106 88),(R (R Z4564 u100 100) u106 106),(R (R Z7726 u30 30) u94 94),(R u88 Z1106 88)⟩,⟨Z2154,(R Z5514 u106 106),Z2154,Z2154⟩,⟨(R u113 Z2946 113),(R Z6216 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3875,(R Z7179 u82 82),(R u1 Z426 1)⟩,⟨Z1324,Z4788,Z1324,Z1324⟩,⟨Z2348,(R Z5632 u106 106),Z2348,Z2348⟩,⟨Z3100,Z6547,Z3100,Z3100⟩⟩,⟨⟨(R u79 Z648 79),Z4184,(R (R Z7296 u30 30) u94 94),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5108 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2568 113),(R (R Z5771 u100 100) u106 106),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3250 127),(R Z6759 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3553,(R Z6907 u82 82),(R u1 Z36 1)⟩,⟨Z960,Z4470,(R Z7643 u92 92),Z960⟩,⟨(R u104 Z2004 104),(R Z5400 u106 106),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u102 Z2798 102),Z6028,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u102 Z282 102),Z3739,(R (R Z7096 u30 30) u94 94),(R u102 Z282 102)⟩,⟨Z1181,Z4646,Z7754,Z1181⟩,⟨Z2218,Z5540,Z2218,Z2218⟩,⟨Z2981,Z6283,Z2981,Z2981⟩⟩,⟨⟨(R Z480 u12 12),Z3966,(R (R (R (R Z7227 u30 30) u82 82) u92 92) u94 94),(R Z480 u12 12)⟩,⟨(R Z1388 u92 92),Z4827,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u102 Z2383 102),(R (R Z5665 u100 100) u106 106),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3128 63),Z6607,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z704,(R Z4288 u106 106),(R Z7341 u92 92),Z704⟩,⟨Z1765,Z5142,Z1765,Z1765⟩,⟨(R u113 Z2632 113),(R Z5788 u100 100),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u63 Z3267 63),Z6789,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3616,(R (R (R Z6971 u30 30) u92 92) u94 94),(R Z87 u82 82)⟩,⟨(R u20 Z985 20),Z4508,(R Z7665 u92 92),(R u20 Z985 20)⟩,⟨Z2090,(R Z5424 u106 106),Z2090,Z2090⟩,⟨(R u127 Z2846 127),(R (R Z6128 u30 30) u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z314 15),Z3769,(R (R Z7124 u30 30) u94 94),(R u15 Z314 15)⟩,⟨(R u88 (R Z1234 u84 84) 88),Z4676,Z7786,(R u88 (R Z1234 u84 84) 88)⟩,⟨Z2248,(R Z5569 u106 106),Z2248,Z2248⟩,⟨(R Z3014 u106 106),(R Z6464 u92 92),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4024 u106 106),(R (R (R Z7245 u30 30) u82 82) u94 94),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1464,(R (R Z4864 u100 100) u112 112),Z1464,Z1464⟩,⟨(R Z2479 u40 40),(R Z5725 u106 106),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3191,Z6683,Z3191,Z3191⟩⟩,⟨⟨(R u15 Z730 15),Z4328,Z7390,(R u15 Z730 15)⟩,⟨Z1822,(R Z5175 u106 106),Z1822,Z1822⟩,⟨(R u20 Z2666 20),(R Z5844 u106 106),(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3318,(R Z6826 u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3652,Z6998,(R u20 Z147 20)⟩,⟨Z1058,Z4534,(R (R Z7691 u30 30) u94 94),Z1058⟩,⟨Z2138,(R (R Z5469 u100 100) u112 112),Z2138,Z2138⟩,⟨(R u104 Z2891 104),(R Z6184 u82 82),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3831,Z7158,(R (R Z377 u24 24) u40 40)⟩,⟨Z1285,(R Z4720 u112 112),Z7840,Z1285⟩,⟨Z2316,Z5587,Z2316,Z2316⟩,⟨(R u127 Z3061 127),(R (R Z6504 u30 30) u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u76 Z613 76),Z4144,(R Z7271 u82 82),(R u76 Z613 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z4902,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2534 113),Z5742,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R Z3227 u94 94),Z6730,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z750 79),Z4362,Z7457,(R u79 Z750 79)⟩,⟨(R Z1892 u38 38),Z5334,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2719 49),(R Z5865 u112 112),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3395,Z6844,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3496,Z6882,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4440,Z7619,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5371,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2781,(R (R Z5988 u30 30) u94 94),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z239 65),Z3708,(R Z7047 u82 82),(R u65 Z239 65)⟩,⟨Z1129,(R (R Z4576 u100 100) u112 112),(R (R Z7730 u30 30) u94 94),Z1129⟩,⟨Z2159,Z5518,Z2159,Z2159⟩,⟨(R u113 Z2955 113),(R Z6223 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3879,(R Z7187 u82 82),(R u65 Z441 65)⟩,⟨(R (R Z1338 u82 82) u92 92),Z4797,(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2354,Z5638,Z2354,Z2354⟩,⟨Z3111,Z6553,Z3111,Z3111⟩⟩,⟨⟨(R u79 Z659 79),Z4257,(R (R Z7321 u30 30) u94 94),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5113,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2573 113),(R (R Z5775 u100 100) u112 112),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3254 127),(R Z6763 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3572,(R Z6912 u82 82),(R u1 Z40 1)⟩,⟨(R Z964 u84 84),Z4482,(R Z7649 u92 92),(R Z964 u84 84)⟩,⟨(R u104 Z2010 104),Z5405,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z2808 63),Z6063,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u102 Z288 102),Z3746,Z7102,(R u102 Z288 102)⟩,⟨(R u88 Z1216 88),(R Z4656 u106 106),Z7758,(R u88 Z1216 88)⟩,⟨Z2229,(R Z5546 u100 100),Z2229,Z2229⟩,⟨Z2989,Z6344,Z2989,Z2989⟩⟩,⟨⟨Z484,Z3992,(R (R Z7232 u82 82) u92 92),Z484⟩,⟨Z1393,(R Z4845 u112 112),Z1393,Z1393⟩,⟨Z2401,(R Z5683 u112 112),Z2401,Z2401⟩,⟨(R u63 Z3140 63),Z6615,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z712,Z4296,(R (R Z7347 u30 30) u94 94),Z712⟩,⟨Z1788,Z5146,Z1788,Z1788⟩,⟨(R u113 Z2636 113),(R Z5821 u106 106),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u63 Z3271 63),Z6808,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3620,(R Z6980 u92 92),(R u1 Z104 1)⟩,⟨(R (R u20 Z995 20) u24 24),(R Z4514 u100 100),(R Z7676 u92 92),(R (R u20 Z995 20) u24 24)⟩,⟨Z2104,Z5435,Z2104,Z2104⟩,⟨(R u127 Z2852 127),Z6139,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3792,Z7129,(R u79 Z331 79)⟩,⟨Z1248,Z4690,Z7790,Z1248⟩,⟨Z2256,Z5574,Z2256,Z2256⟩,⟨Z3018,(R Z6475 u92 92),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z551 79),(R Z4036 u112 112),(R Z7251 u82 82),(R u79 Z551 79)⟩,⟨(R Z1470 u30 30),(R Z4879 u112 112),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2518 49),Z5729,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R Z3200 u30 30),Z6695,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4341 u106 106),(R (R (R Z7423 u30 30) u92 92) u94 94),(R u15 Z735 15)⟩,⟨Z1832,(R Z5183 u112 112),Z1832,Z1832⟩,⟨(R Z2694 u100 100),(R (R Z5848 u106 106) u112 112),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3324,(R (R Z6830 u30 30) u94 94),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3658,Z7007,(R u76 Z172 76)⟩,⟨Z1065,(R Z4540 u112 112),(R (R Z7696 u30 30) u94 94),Z1065⟩,⟨Z2142,Z5482,Z2142,Z2142⟩,⟨(R u88 Z2898 88),(R (R (R Z6190 u30 30) u82 82) u94 94),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u104 Z386 104),Z3849,Z7162,(R u104 Z386 104)⟩,⟨Z1290,Z4732,Z7845,Z1290⟩,⟨Z2326,Z5602,Z2326,Z2326⟩,⟨Z3080,(R (R Z6516 u30 30) u94 94),Z3080,Z3080⟩⟩,⟨⟨(R (R u76 Z617 76) u92 92),Z4158,(R Z7282 u82 82),(R (R u76 Z617 76) u92 92)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5078 u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2538 113),(R Z5747 u112 112),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3233 63),Z6738,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4372,Z7485,(R u79 Z755 79)⟩,⟨Z1897,Z5338,Z1897,Z1897⟩,⟨(R u113 Z2733 113),(R Z5871 u112 112),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3415,Z6848,Z3415,Z3415⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3452,Z6854,(R u1 Z4 1)⟩,⟨(R u15 Z762 15),Z4400,(R Z7573 u92 92),(R u15 Z762 15)⟩,⟨(R u102 Z1906 102),Z5349,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2745 113),Z5959,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3666,Z7031,(R u1 Z200 1)⟩,⟨Z1075,Z4549,(R (R Z7718 u30 30) u94 94),Z1075⟩,⟨Z2147,(R Z5492 u106 106),Z2147,Z2147⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6199 u82 82),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3862,Z7169,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1298,(R Z4761 u106 106),Z1298,Z1298⟩,⟨Z2339,(R (R Z5610 u100 100) u106 106),Z2339,Z2339⟩,⟨Z3092,(R (R Z6527 u30 30) u94 94),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z630 15),Z4170,(R Z7287 u82 82),(R u15 Z630 15)⟩,⟨(R (R Z1628 u24 24) u30 30),Z5086,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u49 Z2545 49),(R (R Z5761 u100 100) u106 106),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3239 63),(R Z6749 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3524,Z6896,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4454 u112 112),(R (R (R Z7634 u30 30) u92 92) u94 94),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1968 102),(R Z5379 u100 100),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2790,Z6000,Z2790,Z2790⟩⟩,⟨⟨Z261,Z3725,Z7055,Z261⟩,⟨(R u88 Z1156 88),(R Z4624 u106 106),Z7737,(R u88 Z1156 88)⟩,⟨Z2199,(R Z5532 u100 100),Z2199,Z2199⟩,⟨Z2966,(R (R Z6250 u30 30) u94 94),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z452 65),Z3886,(R (R (R Z7216 u30 30) u82 82) u94 94),(R u65 Z452 65)⟩,⟨Z1344,(R Z4806 u106 106),Z1344,Z1344⟩,⟨Z2364,(R Z5653 u100 100),Z2364,Z2364⟩,⟨(R Z3121 u92 92),Z6571,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z689,Z4268,(R (R (R Z7332 u30 30) u92 92) u94 94),Z689⟩,⟨(R Z1733 u38 38),Z5121,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u49 Z2598 49),(R Z5781 u100 100),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3259 127),Z6776,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3593,(R Z6920 u92 92),(R u1 Z45 1)⟩,⟨(R u20 Z972 20),Z4494,(R Z7655 u92 92),(R u20 Z972 20)⟩,⟨(R u104 Z2066 104),(R Z5412 u112 112),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u63 Z2823 63),Z6095,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u102 Z293 102),Z3759,(R Z7113 u92 92),(R u102 Z293 102)⟩,⟨(R u88 Z1224 88),(R Z4661 u106 106),Z7763,(R u88 Z1224 88)⟩,⟨Z2240,(R Z5562 u112 112),Z2240,Z2240⟩,⟨Z2998,(R (R (R Z6451 u30 30) u92 92) u94 94),Z2998,Z2998⟩⟩,⟨⟨(R u76 Z497 76),Z4005,(R (R Z7237 u82 82) u92 92),(R u76 Z497 76)⟩,⟨Z1401,Z4853,Z1401,Z1401⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5710 u100 100) u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3162 127),Z6656,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z721 u94 94),Z4310,Z7353,(R Z721 u94 94)⟩,⟨(R Z1812 u100 100),(R Z5154 u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u20 Z2654 20),(R Z5834 u112 112),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨(R u127 Z3292 127),Z6815,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3639,(R (R Z6988 u30 30) u94 94),(R u65 Z126 65)⟩,⟨Z1038,(R Z4525 u106 106),(R Z7683 u92 92),Z1038⟩,⟨Z2122,(R Z5457 u106 106),Z2122,Z2122⟩,⟨(R Z2881 u24 24),Z6159,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z344 79),Z3817,Z7135,(R u79 Z344 79)⟩,⟨Z1267,Z4704,Z7807,Z1267⟩,⟨(R Z2267 u12 12),Z5580,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u63 Z3037 63),(R Z6488 u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 Z595 76),Z4126,(R Z7256 u82 82),(R u76 Z595 76)⟩,⟨Z1493,(R Z4890 u112 112),Z1493,Z1493⟩,⟨(R u113 Z2527 113),(R (R Z5734 u106 106) u112 112),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3209,Z6716,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z743 79),Z4348,(R (R Z7439 u30 30) u94 94),(R u79 Z743 79)⟩,⟨(R Z1840 u40 40),Z5192,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z5853 u112 112),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3372,(R (R Z6836 u30 30) u94 94),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3464,Z6871,(R u1 Z12 1)⟩,⟨(R u79 (R u76 Z785 76) 79),Z4419,(R (R Z7583 u30 30) u94 94),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5363 u100 100),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2764,Z5967,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z225 65),Z3683,Z7035,(R u65 Z225 65)⟩,⟨Z1086,(R Z4558 u100 100),(R (R Z7723 u30 30) u94 94),Z1086⟩,⟨Z2151,Z5509,Z2151,Z2151⟩,⟨(R u49 Z2932 49),(R Z6211 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3868,(R (R Z7176 u82 82) u92 92),(R u1 Z414 1)⟩,⟨Z1308,Z4767,Z1308,Z1308⟩,⟨Z2344,(R Z5616 u100 100),Z2344,Z2344⟩,⟨Z3096,Z6535,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z645 79),(R Z4176 u112 112),(R Z7291 u82 82),(R u79 Z645 79)⟩,⟨(R (R Z1655 u92 92) u94 94),Z5102,(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩,⟨(R u49 Z2549 49),(R (R Z5768 u100 100) u106 106),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3247 63),(R Z6754 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3540,(R Z6904 u82 82),(R u65 Z32 65)⟩,⟨Z917,Z4464,(R (R (R Z7640 u30 30) u92 92) u94 94),Z917⟩,⟨(R Z1999 u40 40),Z5395,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u102 Z2795 102),Z6015,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R Z273 u38 38),Z3735,Z7062,(R Z273 u38 38)⟩,⟨(R u88 Z1162 88),(R Z4636 u112 112),Z7744,(R u88 Z1162 88)⟩,⟨Z2212,Z5537,Z2212,Z2212⟩,⟨Z2977,Z6263,Z2977,Z2977⟩⟩,⟨⟨Z466,Z3950,(R Z7222 u82 82),Z466⟩,⟨Z1366,Z4823,Z1366,Z1366⟩,⟨(R Z2372 u38 38),(R Z5659 u112 112),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3125 63),Z6587,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z696 u30 30),(R Z4276 u100 100),(R Z7337 u92 92),(R Z696 u30 30)⟩,⟨(R Z1737 u38 38),(R Z5138 u100 100),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2622 113),(R (R Z5785 u100 100) u112 112),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3264,Z6783,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3613,(R (R Z6935 u30 30) u94 94),(R u65 Z66 65)⟩,⟨(R u20 Z979 20),Z4502,(R Z7659 u92 92),(R u20 Z979 20)⟩,⟨Z2084,Z5416,Z2084,Z2084⟩,⟨(R u127 Z2837 127),(R Z6123 u92 92),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z305 15),Z3763,(R Z7117 u92 92),(R u15 Z305 15)⟩,⟨(R u88 (R Z1231 u84 84) 88),(R Z4668 u106 106),Z7768,(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2244,(R Z5566 u106 106),Z2244,Z2244⟩,⟨Z3009,(R Z6459 u92 92),Z3009,Z3009⟩⟩,⟨⟨(R u15 Z525 15),(R Z4010 u100 100),(R (R (R Z7242 u30 30) u82 82) u94 94),(R u15 Z525 15)⟩,⟨(R u20 Z1409 20),Z4857,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R Z2476 u40 40),(R Z5714 u100 100),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3166 127),Z6672,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4322,Z7367,(R u15 Z727 15)⟩,⟨Z1817,(R Z5168 u112 112),Z1817,Z1817⟩,⟨(R u20 Z2663 20),(R Z5841 u106 106),(R u20 Z2663 20),(R u20 Z2663 20)⟩,⟨(R u127 Z3299 127),(R Z6820 u92 92),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3645,Z6992,(R u65 Z130 65)⟩,⟨Z1052,Z4529,(R Z7687 u92 92),Z1052⟩,⟨(R Z2134 u106 106),Z5461,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6172 u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R Z374 u24 24),Z3828,Z7142,(R Z374 u24 24)⟩,⟨Z1280,(R Z4712 u112 112),Z7836,Z1280⟩,⟨Z2300,Z5584,Z2300,Z2300⟩,⟨(R u127 Z3051 127),(R (R Z6499 u30 30) u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u76 Z606 76),Z4138,(R Z7262 u82 82),(R u76 Z606 76)⟩,⟨(R Z1497 u94 94),(R Z4899 u112 112),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2531 113),Z5738,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3224,Z6722,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z747 79),(R Z4356 u112 112),Z7444,(R u79 Z747 79)⟩,⟨Z1871,(R Z5330 u100 100),Z1871,Z1871⟩,⟨(R u49 Z2707 49),(R Z5859 u112 112),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3392,Z6840,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3491,Z6878,(R u65 Z20 65)⟩,⟨(R u79 (R u76 Z790 76) 79),Z4426,Z7602,(R u79 (R u76 Z790 76) 79)⟩,⟨(R u102 Z1958 102),Z5368,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R Z2777 u38 38),(R Z5984 u92 92),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z233 65),Z3701,(R (R (R Z7042 u30 30) u82 82) u94 94),(R u65 Z233 65)⟩,⟨Z1112,(R Z4568 u100 100),(R (R Z7727 u30 30) u94 94),Z1112⟩,⟨Z2155,Z5515,Z2155,Z2155⟩,⟨(R u113 Z2947 113),(R Z6219 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3876,(R Z7183 u82 82),(R u65 Z434 65)⟩,⟨(R (R (R Z1335 u82 82) u92 92) u94 94),(R Z4789 u100 100),(R (R (R Z1335 u82 82) u92 92) u94 94),(R (R (R Z1335 u82 82) u92 92) u94 94)⟩,⟨Z2349,(R (R Z5634 u106 106) u112 112),Z2349,Z2349⟩,⟨Z3105,Z6548,Z3105,Z3105⟩⟩,⟨⟨(R u79 Z656 79),Z4186,Z7299,(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5110,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2569 113),(R (R Z5772 u100 100) u106 106),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3251 127),(R Z6760 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3560,(R Z6908 u82 82),(R u1 Z37 1)⟩,⟨Z961,Z4472,(R Z7646 u92 92),Z961⟩,⟨(R u104 Z2006 104),(R Z5401 u106 106),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u102 Z2799 102),Z6031,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u102 Z283 102),Z3741,Z7097,(R u102 Z283 102)⟩,⟨(R u88 Z1210 88),Z4648,Z7755,(R u88 Z1210 88)⟩,⟨Z2219,Z5541,Z2219,Z2219⟩,⟨Z2984,Z6287,Z2984,Z2984⟩⟩,⟨⟨(R Z481 u12 12),Z3978,(R (R Z7228 u82 82) u92 92),(R Z481 u12 12)⟩,⟨(R Z1389 u92 92),(R Z4834 u112 112),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2384,(R (R Z5668 u100 100) u112 112),Z2384,Z2384⟩,⟨(R u63 Z3136 63),Z6608,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z706,Z4290,(R Z7342 u92 92),Z706⟩,⟨Z1770,Z5143,Z1770,Z1770⟩,⟨(R u113 Z2633 113),(R Z5818 u106 106),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u63 Z3268 63),Z6790,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨Z88,Z3617,(R Z6973 u92 92),Z88⟩,⟨(R u20 Z986 20),Z4510,(R Z7673 u92 92),(R u20 Z986 20)⟩,⟨Z2093,(R Z5427 u112 112),Z2093,Z2093⟩,⟨(R u127 Z2847 127),Z6131,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z317 15),Z3771,(R (R Z7125 u30 30) u94 94),(R u15 Z317 15)⟩,⟨Z1235,(R Z4680 u112 112),Z7787,Z1235⟩,⟨Z2250,(R Z5570 u106 106),Z2250,Z2250⟩,⟨(R Z3015 u106 106),(R Z6471 u92 92),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4028,(R (R (R Z7246 u30 30) u82 82) u94 94),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1465,(R Z4865 u100 100),Z1465,Z1465⟩,⟨(R u49 Z2509 49),Z5726,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3194,Z6684,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z731 15),(R Z4332 u100 100),Z7391,(R u15 Z731 15)⟩,⟨Z1826,(R Z5176 u106 106),Z1826,Z1826⟩,⟨(R u20 Z2667 20),(R Z5845 u106 106),(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3319,(R Z6827 u92 92),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3653,Z6999,(R u20 Z153 20)⟩,⟨Z1059,Z4535,(R (R Z7692 u30 30) u94 94),Z1059⟩,⟨Z2139,(R Z5471 u100 100),Z2139,Z2139⟩,⟨(R u88 Z2892 88),(R (R Z6186 u82 82) u92 92),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3832,Z7159,(R (R Z378 u24 24) u40 40)⟩,⟨Z1286,Z4724,Z7841,Z1286⟩,⟨Z2317,(R Z5598 u100 100),Z2317,Z2317⟩,⟨(R u127 Z3062 127),(R (R Z6511 u30 30) u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),Z4146,(R Z7278 u82 82),(R (R u76 Z614 76) u92 92)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z4903,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2535 113),(R Z5743 u112 112),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R Z3228 u94 94),(R Z6731 u82 82),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z751 79),Z4364,Z7458,(R u79 Z751 79)⟩,⟨(R Z1893 u38 38),Z5335,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2727 113),Z5866,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3397,Z6845,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3510,Z6883,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4444 u106 106),Z7620,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5372,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z2783,Z5991,Z2783,Z2783⟩⟩,⟨⟨Z244,Z3710,(R Z7048 u82 82),Z244⟩,⟨Z1142,(R Z4580 u100 100),(R (R Z7731 u30 30) u94 94),Z1142⟩,⟨Z2162,Z5519,Z2162,Z2162⟩,⟨(R u113 Z2956 113),(R Z6227 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3880,(R (R Z7190 u82 82) u92 92),(R u65 Z446 65)⟩,⟨(R (R Z1339 u82 82) u94 94),Z4799,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2355,(R Z5643 u112 112),Z2355,Z2355⟩,⟨Z3114,Z6555,Z3114,Z3114⟩⟩,⟨⟨(R u79 Z660 79),Z4258,Z7322,(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5114,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2575 113),(R Z5777 u100 100),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3255 127),(R Z6767 u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3575,(R Z6913 u82 82),(R u1 Z41 1)⟩,⟨(R Z965 u84 84),Z4484,(R Z7650 u92 92),(R Z965 u84 84)⟩,⟨(R u104 Z2013 104),Z5406,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u63 Z2811 63),Z6071,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u102 Z289 102),Z3747,(R (R (R Z7107 u30 30) u92 92) u94 94),(R u102 Z289 102)⟩,⟨(R u88 Z1217 88),(R (R Z4657 u106 106) u112 112),Z7759,(R u88 Z1217 88)⟩,⟨Z2231,(R (R Z5547 u100 100) u112 112),Z2231,Z2231⟩,⟨Z2990,(R (R Z6408 u30 30) u94 94),Z2990,Z2990⟩⟩,⟨⟨(R Z485 u12 12),Z3998,(R (R Z7233 u82 82) u92 92),(R Z485 u12 12)⟩,⟨Z1395,Z4846,Z1395,Z1395⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5687 u106 106),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3151 127),Z6619,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z715,(R Z4298 u112 112),(R (R Z7348 u30 30) u94 94),Z715⟩,⟨Z1789,Z5147,Z1789,Z1789⟩,⟨Z2645,(R Z5824 u112 112),Z2645,Z2645⟩,⟨(R u63 Z3272 63),Z6809,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3632,(R (R Z6982 u30 30) u94 94),(R u65 Z115 65)⟩,⟨(R (R u20 Z996 20) u24 24),(R Z4515 u100 100),(R Z7677 u92 92),(R (R u20 Z996 20) u24 24)⟩,⟨Z2105,(R Z5436 u106 106),Z2105,Z2105⟩,⟨Z2855,Z6147,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z334 79),Z3810,Z7131,(R u79 Z334 79)⟩,⟨Z1259,Z4692,Z7791,Z1259⟩,⟨Z2259,Z5575,Z2259,Z2259⟩,⟨(R u63 Z3023 63),(R Z6476 u92 92),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4040,(R Z7252 u82 82),(R u79 Z555 79)⟩,⟨(R Z1471 u30 30),(R Z4883 u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2522 49),Z5730,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R Z3201 u30 30),Z6703,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4342 u106 106),(R Z7432 u92 92),(R u15 Z737 15)⟩,⟨Z1833,Z5186,Z1833,Z1833⟩,⟨(R Z2695 u84 84),(R (R Z5849 u106 106) u112 112),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3325,(R (R Z6831 u30 30) u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3660,Z7008,(R u76 Z178 76)⟩,⟨Z1070,Z4541,(R (R Z7700 u30 30) u94 94),Z1070⟩,⟨Z2143,Z5483,Z2143,Z2143⟩,⟨(R u88 Z2900 88),(R (R (R Z6191 u30 30) u82 82) u94 94),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3854,Z7163,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1291,Z4752,Z7846,Z1291⟩,⟨Z2327,Z5603,Z2327,Z2327⟩,⟨Z3085,(R (R Z6519 u30 30) u94 94),Z3085,Z3085⟩⟩,⟨⟨Z618,Z4160,(R Z7283 u82 82),Z618⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5081 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2540 113),(R Z5748 u112 112),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3234 63),Z6739,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4374,Z7486,(R u79 Z757 79)⟩,⟨(R u102 Z1899 102),Z5339,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2738 113),Z5872,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3417,Z6850,Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3456,Z6855,(R u1 Z5 1)⟩,⟨(R u15 Z766 15),(R Z4408 u112 112),(R Z7574 u92 92),(R u15 Z766 15)⟩,⟨Z1912,Z5350,Z1912,Z1912⟩,⟨Z2750,(R Z5962 u82 82),Z2750,Z2750⟩⟩,⟨⟨(R u1 Z201 1),Z3668,Z7032,(R u1 Z201 1)⟩,⟨Z1076,Z4550,(R (R Z7719 u30 30) u94 94),Z1076⟩,⟨Z2148,(R Z5493 u106 106),Z2148,Z2148⟩,⟨Z2912,(R Z6200 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3863,Z7171,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1302,Z4763,Z1302,Z1302⟩,⟨Z2341,(R (R Z5613 u100 100) u112 112),Z2341,Z2341⟩,⟨Z3093,(R (R Z6528 u30 30) u94 94),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z631 15),Z4172,(R Z7288 u82 82),(R u15 Z631 15)⟩,⟨(R Z1629 u30 30),Z5087,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2546 49),(R (R Z5764 u100 100) u112 112),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3241 63),(R Z6751 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3525,Z6897,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4456 u112 112),(R (R (R Z7637 u30 30) u92 92) u94 94),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1975 102),(R Z5380 u100 100),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2792,Z6007,Z2792,Z2792⟩⟩,⟨⟨(R Z270 u38 38),Z3726,(R Z7056 u92 92),(R Z270 u38 38)⟩,⟨(R u88 Z1158 88),Z4628,Z7738,(R u88 Z1158 88)⟩,⟨Z2203,Z5534,Z2203,Z2203⟩,⟨Z2968,(R (R Z6252 u30 30) u94 94),Z2968,Z2968⟩⟩,⟨⟨Z455,Z3895,(R Z7217 u82 82),Z455⟩,⟨Z1355,Z4815,Z1355,Z1355⟩,⟨Z2367,(R Z5656 u106 106),Z2367,Z2367⟩,⟨(R Z3122 u92 92),Z6572,(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R Z692 u30 30),Z4270,(R Z7333 u92 92),(R Z692 u30 30)⟩,⟨(R Z1734 u38 38),(R Z5123 u112 112),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2610 49),(R Z5782 u100 100),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3261 127),Z6777,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3594,(R (R Z6921 u30 30) u94 94),(R u65 Z62 65)⟩,⟨(R u20 Z973 20),Z4496,(R Z7656 u92 92),(R u20 Z973 20)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z5413 u112 112),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u63 Z2824 63),(R Z6103 u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z294,Z3760,(R Z7114 u92 92),Z294⟩,⟨(R u88 Z1228 88),(R Z4662 u106 106),Z7765,(R u88 Z1228 88)⟩,⟨Z2241,Z5563,Z2241,Z2241⟩,⟨Z3002,(R (R (R Z6452 u30 30) u92 92) u94 94),Z3002,Z3002⟩⟩,⟨⟨(R u76 Z499 76),Z4006,(R (R (R Z7238 u30 30) u82 82) u94 94),(R u76 Z499 76)⟩,⟨(R u20 Z1403 20),Z4854,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5711 u100 100),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3163 127),Z6659,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z722 u94 94),Z4314,Z7356,(R Z722 u94 94)⟩,⟨(R Z1813 u100 100),(R Z5155 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2655,(R Z5838 u106 106),Z2655,Z2655⟩,⟨(R u127 Z3294 127),Z6817,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3641,(R (R Z6989 u30 30) u94 94),(R u65 Z127 65)⟩,⟨Z1046,(R Z4526 u106 106),(R Z7684 u92 92),Z1046⟩,⟨(R Z2130 u106 106),Z5458,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6163,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z346 79),Z3823,Z7136,(R u79 Z346 79)⟩,⟨Z1268,Z4706,Z7812,Z1268⟩,⟨(R u76 Z2278 76),(R Z5581 u112 112),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3045 127),(R Z6492 u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u76 Z600 76),Z4128,(R Z7259 u82 82),(R u76 Z600 76)⟩,⟨(R Z1494 u94 94),(R Z4894 u112 112),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2528 113),(R Z5735 u106 106),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3214,(R Z6719 u92 92),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z744 79),Z4350,(R (R Z7440 u30 30) u94 94),(R u79 Z744 79)⟩,⟨(R Z1841 u40 40),Z5316,(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨Z2700,Z5856,Z2700,Z2700⟩,⟨Z3375,(R (R Z6837 u30 30) u94 94),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3465,Z6873,(R u1 Z15 1)⟩,⟨(R u79 Z786 79),Z4420,(R (R Z7584 u30 30) u94 94),(R u79 Z786 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5365,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2768,Z5968,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z226 65),Z3684,(R Z7037 u82 82),(R u65 Z226 65)⟩,⟨Z1095,(R Z4560 u100 100),(R (R Z7724 u30 30) u94 94),Z1095⟩,⟨Z2152,Z5510,Z2152,Z2152⟩,⟨(R u113 Z2940 113),(R Z6212 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3873,(R (R (R Z7177 u30 30) u82 82) u94 94),(R u1 Z415 1)⟩,⟨(R Z1310 u30 30),Z4785,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2345,(R Z5628 u112 112),Z2345,Z2345⟩,⟨Z3097,Z6539,Z3097,Z3097⟩⟩,⟨⟨(R u79 Z646 79),Z4178,(R Z7292 u82 82),(R u79 Z646 79)⟩,⟨Z1659,Z5104,Z1659,Z1659⟩,⟨(R u49 Z2550 49),(R (R Z5769 u100 100) u106 106),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3248 127),(R Z6755 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3542,(R (R Z6905 u82 82) u92 92),(R u65 Z34 65)⟩,⟨(R u20 Z922 20),Z4466,(R (R (R Z7641 u30 30) u92 92) u94 94),(R u20 Z922 20)⟩,⟨(R Z2001 u40 40),(R Z5398 u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u102 Z2796 102),Z6019,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z276,Z3737,Z7065,Z276⟩,⟨Z1167,Z4640,Z7746,Z1167⟩,⟨Z2214,(R Z5538 u112 112),Z2214,Z2214⟩,⟨Z2978,Z6275,Z2978,Z2978⟩⟩,⟨⟨Z476,Z3954,(R Z7223 u82 82),Z476⟩,⟨Z1381,Z4824,Z1381,Z1381⟩,⟨(R Z2373 u38 38),Z5660,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3126 63),Z6591,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z697 u30 30),Z4282,(R Z7338 u92 92),(R Z697 u30 30)⟩,⟨(R u102 Z1757 102),Z5140,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2623 113),(R Z5786 u100 100),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 Z3265 63),Z6784,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3614,Z6942,(R u65 Z68 65)⟩,⟨(R u20 Z980 20),Z4504,(R Z7663 u92 92),(R u20 Z980 20)⟩,⟨Z2087,Z5417,Z2087,Z2087⟩,⟨(R u127 Z2840 127),(R Z6124 u92 92),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3764,(R (R Z7118 u30 30) u94 94),(R u15 Z308 15)⟩,⟨(R u88 Z1232 88),(R Z4670 u106 106),Z7782,(R u88 Z1232 88)⟩,⟨Z2245,(R Z5567 u106 106),Z2245,Z2245⟩,⟨(R Z3012 u106 106),(R Z6460 u92 92),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4012 u100 100),(R (R (R Z7243 u30 30) u82 82) u94 94),(R u15 Z531 15)⟩,⟨(R u20 Z1412 20),Z4858,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2477,(R Z5715 u100 100),Z2477,Z2477⟩,⟨Z3175,Z6675,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z728 15),Z4324,Z7387,(R u15 Z728 15)⟩,⟨Z1820,(R Z5173 u106 106),Z1820,Z1820⟩,⟨Z2664,(R Z5842 u106 106),Z2664,Z2664⟩,⟨(R Z3316 u112 112),(R Z6823 u92 92),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨Z139,Z3647,Z6996,Z139⟩,⟨Z1053,Z4532,(R (R Z7688 u30 30) u94 94),Z1053⟩,⟨Z2135,Z5463,Z2135,Z2135⟩,⟨Z2886,(R Z6175 u82 82),Z2886,Z2886⟩⟩,⟨⟨(R Z375 u40 40),Z3829,Z7144,(R Z375 u40 40)⟩,⟨Z1282,(R Z4716 u112 112),Z7837,Z1282⟩,⟨Z2312,Z5585,Z2312,Z2312⟩,⟨(R u127 Z3056 127),(R (R Z6500 u30 30) u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u76 Z609 76),Z4140,(R Z7264 u82 82),(R u76 Z609 76)⟩,⟨Z1499,(R Z4900 u112 112),Z1499,Z1499⟩,⟨(R u113 Z2532 113),(R Z5739 u112 112),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R Z3225 u94 94),Z6727,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z748 79),Z4358,Z7449,(R u79 Z748 79)⟩,⟨Z1885,Z5332,Z1885,Z1885⟩,⟨(R u49 Z2712 49),(R Z5863 u112 112),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3393,Z6842,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3493,Z6880,(R u65 Z21 65)⟩,⟨(R u79 Z792 79),Z4428,Z7604,(R u79 Z792 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5369 u112 112),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R Z2778 u38 38),(R (R Z5986 u30 30) u94 94),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z237 65),Z3703,(R Z7043 u82 82),(R u65 Z237 65)⟩,⟨(R u88 Z1118 88),(R Z4572 u100 100),(R (R Z7728 u30 30) u94 94),(R u88 Z1118 88)⟩,⟨Z2156,Z5516,Z2156,Z2156⟩,⟨(R u113 Z2952 113),(R Z6220 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3877,(R Z7184 u82 82),(R u65 Z437 65)⟩,⟨(R (R (R Z1336 u82 82) u92 92) u94 94),(R Z4795 u112 112),(R (R (R Z1336 u82 82) u92 92) u94 94),(R (R (R Z1336 u82 82) u92 92) u94 94)⟩,⟨Z2351,(R Z5635 u106 106),Z2351,Z2351⟩,⟨Z3108,Z6551,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z657 79),Z4188,Z7304,(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5111 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2570 113),(R (R Z5773 u100 100) u106 106),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3252 127),(R Z6761 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3561,(R Z6909 u82 82),(R u1 Z38 1)⟩,⟨Z962,(R Z4474 u100 100),(R Z7647 u92 92),Z962⟩,⟨(R u104 Z2007 104),(R Z5402 u106 106),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2801,(R Z6035 u82 82),Z2801,Z2801⟩⟩,⟨⟨Z285,Z3742,Z7098,Z285⟩,⟨(R u88 Z1211 88),(R Z4652 u106 106),Z7756,(R u88 Z1211 88)⟩,⟨Z2223,(R (R Z5544 u100 100) u106 106),Z2223,Z2223⟩,⟨Z2986,(R Z6304 u92 92),Z2986,Z2986⟩⟩,⟨⟨(R Z482 u12 12),Z3980,(R (R Z7229 u82 82) u92 92),(R Z482 u12 12)⟩,⟨(R Z1390 u92 92),Z4836,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u102 Z2394 102),(R Z5669 u100 100),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3137 63),Z6611,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z708,Z4292,(R (R Z7343 u30 30) u94 94),Z708⟩,⟨Z1786,(R Z5144 u112 112),Z1786,Z1786⟩,⟨(R u113 Z2634 113),(R (R Z5819 u106 106) u112 112),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u63 Z3269 63),Z6792,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3618,(R Z6976 u92 92),(R u1 Z91 1)⟩,⟨(R u20 Z990 20),Z4512,(R Z7674 u92 92),(R u20 Z990 20)⟩,⟨Z2096,Z5428,Z2096,Z2096⟩,⟨(R u127 Z2849 127),Z6132,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3773,(R (R Z7127 u30 30) u94 94),(R u15 Z320 15)⟩,⟨Z1236,Z4684,Z7788,Z1236⟩,⟨Z2253,(R Z5571 u106 106),Z2253,Z2253⟩,⟨(R Z3016 u106 106),(R Z6472 u92 92),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4032,(R (R (R Z7247 u30 30) u82 82) u94 94),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1468 u30 30),(R Z4866 u100 100),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2510 49),Z5727,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3198,Z6688,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z732 15),Z4338,Z7392,(R u15 Z732 15)⟩,⟨Z1827,(R Z5177 u106 106),Z1827,Z1827⟩,⟨Z2678,(R Z5846 u106 106),Z2678,Z2678⟩,⟨Z3320,(R Z6828 u92 92),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3654,Z7004,(R u20 Z160 20)⟩,⟨Z1063,Z4536,(R (R Z7693 u30 30) u94 94),Z1063⟩,⟨Z2140,(R Z5472 u100 100),Z2140,Z2140⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R Z6187 u82 82) u92 92),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3847,Z7160,(R (R Z379 u24 24) u40 40)⟩,⟨Z1287,Z4726,Z7843,Z1287⟩,⟨Z2318,Z5600,Z2318,Z2318⟩,⟨(R u127 Z3063 127),(R (R Z6512 u30 30) u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R u76 Z615 76) u92 92),Z4148,(R Z7279 u82 82),(R (R u76 Z615 76) u92 92)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5074,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2536 113),Z5744,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R Z3229 u94 94),Z6735,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z752 79),Z4366,Z7465,(R u79 Z752 79)⟩,⟨(R Z1894 u38 38),(R Z5336 u112 112),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2731 113),(R Z5869 u112 112),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3399,Z6846,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3512,(R Z6884 u82 82),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4448,Z7623,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R Z5375 u100 100) u106 106),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u102 Z2787 102),Z5992,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z247,Z3716,(R Z7049 u82 82),Z247⟩,⟨Z1145,(R Z4584 u100 100),(R (R Z7732 u30 30) u94 94),Z1145⟩,⟨Z2189,Z5521,Z2189,Z2189⟩,⟨(R u113 Z2958 113),(R Z6228 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3881,(R (R (R Z7191 u30 30) u82 82) u94 94),(R u65 Z447 65)⟩,⟨(R (R (R Z1340 u82 82) u92 92) u94 94),Z4800,(R (R (R Z1340 u82 82) u92 92) u94 94),(R (R (R Z1340 u82 82) u92 92) u94 94)⟩,⟨Z2358,(R Z5647 u112 112),Z2358,Z2358⟩,⟨Z3118,Z6559,Z3118,Z3118⟩⟩,⟨⟨Z669,Z4259,Z7326,Z669⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5116,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2593 u82 82),(R Z5778 u100 100),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u127 Z3256 127),(R (R Z6768 u30 30) u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3579,(R Z6914 u82 82),(R u1 Z42 1)⟩,⟨(R Z966 u84 84),(R Z4486 u106 106),(R Z7651 u92 92),(R Z966 u84 84)⟩,⟨Z2029,(R Z5408 u112 112),Z2029,Z2029⟩,⟨(R u63 Z2814 63),Z6083,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z290,Z3749,(R Z7108 u92 92),Z290⟩,⟨(R u88 Z1218 88),(R (R Z4658 u106 106) u112 112),Z7760,(R u88 Z1218 88)⟩,⟨Z2236,(R Z5548 u100 100),Z2236,Z2236⟩,⟨Z2991,Z6411,Z2991,Z2991⟩⟩,⟨⟨(R u76 Z486 76),Z4000,(R (R Z7234 u82 82) u92 92),(R u76 Z486 76)⟩,⟨(R u20 Z1396 20),(R Z4849 u100 100),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5689 u106 106) u112 112),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3152 127),Z6623,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z718 u94 94),(R Z4300 u112 112),(R (R Z7349 u30 30) u94 94),(R Z718 u94 94)⟩,⟨Z1791,(R (R Z5150 u100 100) u106 106),Z1791,Z1791⟩,⟨Z2647,(R Z5828 u112 112),Z2647,Z2647⟩,⟨(R u63 Z3273 63),Z6812,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3633,(R (R Z6983 u30 30) u94 94),(R u65 Z116 65)⟩,⟨Z1023,(R Z4516 u100 100),(R Z7678 u92 92),Z1023⟩,⟨Z2107,Z5446,Z2107,Z2107⟩,⟨Z2859,Z6148,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z340 79),Z3813,Z7132,(R u79 Z340 79)⟩,⟨Z1262,(R Z4694 u112 112),Z7793,Z1262⟩,⟨Z2263,Z5576,Z2263,Z2263⟩,⟨(R u63 Z3024 63),(R Z6479 u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4044,(R Z7253 u82 82),(R u79 Z556 79)⟩,⟨Z1490,(R (R Z4885 u106 106) u112 112),Z1490,Z1490⟩,⟨(R u49 Z2524 49),Z5731,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3202 u30 30),Z6713,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4343 u106 106),(R Z7433 u92 92),(R u15 Z739 15)⟩,⟨Z1834,(R Z5187 u112 112),Z1834,Z1834⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z5850 u106 106),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3326,(R (R Z6833 u30 30) u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3661,Z7023,(R (R Z190 u84 84) u100 100)⟩,⟨Z1071,Z4542,(R (R Z7701 u30 30) u94 94),Z1071⟩,⟨Z2144,(R Z5484 u112 112),Z2144,Z2144⟩,⟨(R u104 (R u88 Z2901 88) 104),(R (R (R Z6192 u30 30) u82 82) u94 94),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u88 Z391 88),Z3858,Z7165,(R u88 Z391 88)⟩,⟨Z1292,Z4754,Z7850,Z1292⟩,⟨Z2328,(R Z5604 u112 112),Z2328,Z2328⟩,⟨Z3086,(R (R Z6520 u30 30) u94 94),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z619 15),(R Z4162 u106 106),(R Z7284 u82 82),(R u15 Z619 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5083,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2542 49),(R Z5749 u112 112),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3235 63),Z6742,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z758,Z4380,(R (R (R Z7567 u30 30) u92 92) u94 94),Z758⟩,⟨(R u102 Z1900 102),Z5341,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2739 113),(R Z5886 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3418,Z6851,Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3458,Z6860,(R u1 Z8 1)⟩,⟨(R u15 Z767 15),Z4417,(R Z7575 u92 92),(R u15 Z767 15)⟩,⟨Z1923,(R Z5353 u100 100),Z1923,Z1923⟩,⟨Z2753,(R Z5963 u82 82),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z213 1),Z3670,Z7033,(R u1 Z213 1)⟩,⟨Z1082,Z4551,(R (R Z7720 u30 30) u94 94),Z1082⟩,⟨Z2149,(R Z5503 u112 112),Z2149,Z2149⟩,⟨(R u49 Z2920 49),(R Z6203 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z406,Z3864,(R Z7173 u82 82),Z406⟩,⟨Z1303,(R Z4764 u112 112),Z1303,Z1303⟩,⟨Z2342,(R Z5614 u100 100),Z2342,Z2342⟩,⟨Z3094,(R (R Z6531 u30 30) u94 94),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z633 15),(R Z4173 u112 112),(R Z7289 u82 82),(R u15 Z633 15)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5088,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2547 49),(R Z5766 u100 100),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3242 63),(R (R Z6752 u82 82) u92 92),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3536,Z6899,(R u65 Z30 65)⟩,⟨(R u20 Z875 20),Z4458,(R (R (R Z7638 u30 30) u92 92) u94 94),(R u20 Z875 20)⟩,⟨Z1977,(R Z5381 u100 100),Z1977,Z1977⟩,⟨(R u102 Z2793 102),Z6008,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R Z271 u38 38),Z3729,(R (R Z7057 u30 30) u94 94),(R Z271 u38 38)⟩,⟨(R u88 Z1159 88),Z4632,Z7739,(R u88 Z1159 88)⟩,⟨Z2210,(R Z5535 u106 106),Z2210,Z2210⟩,⟨Z2971,Z6255,Z2971,Z2971⟩⟩,⟨⟨Z459,Z3931,(R Z7218 u82 82),Z459⟩,⟨Z1363,(R Z4819 u106 106),Z1363,Z1363⟩,⟨(R Z2369 u38 38),Z5657,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R Z3123 u92 92),Z6579,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R Z694 u30 30),Z4272,(R Z7334 u92 92),(R Z694 u30 30)⟩,⟨(R Z1735 u38 38),Z5125,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2619,(R (R Z5783 u100 100) u112 112),Z2619,Z2619⟩,⟨(R u127 Z3262 127),Z6778,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3595,Z6929,(R u65 Z63 65)⟩,⟨(R u20 Z974 20),(R Z4498 u112 112),(R Z7657 u92 92),(R u20 Z974 20)⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),(R Z5414 u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨(R u63 Z2826 63),(R Z6104 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z300,Z3761,(R Z7115 u92 92),Z300⟩,⟨(R u88 (R Z1229 u84 84) 88),(R Z4663 u106 106),Z7766,(R u88 (R Z1229 u84 84) 88)⟩,⟨Z2242,Z5564,Z2242,Z2242⟩,⟨Z3004,(R Z6455 u92 92),Z3004,Z3004⟩⟩,⟨⟨(R Z510 u106 106),Z4007,(R (R (R Z7239 u30 30) u82 82) u94 94),(R Z510 u106 106)⟩,⟨(R u20 Z1405 20),(R Z4855 u112 112),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5712 u100 100),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3164 127),Z6663,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z723 u94 94),Z4318,Z7359,(R Z723 u94 94)⟩,⟨(R Z1814 u100 100),(R Z5156 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2658,(R (R Z5839 u106 106) u112 112),Z2658,Z2658⟩,⟨(R u127 Z3295 127),(R (R (R Z6818 u30 30) u92 92) u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3642,(R (R Z6990 u30 30) u94 94),(R u65 Z128 65)⟩,⟨Z1048,(R Z4527 u106 106),(R Z7685 u92 92),Z1048⟩,⟨(R Z2131 u106 106),Z5459,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6168,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z349,Z3826,Z7139,Z349⟩,⟨Z1273,Z4708,Z7833,Z1273⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),(R Z5582 u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,⟨(R u127 Z3049 127),(R (R Z6495 u30 30) u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u76 Z602 76),Z4130,(R Z7260 u82 82),(R u76 Z602 76)⟩,⟨(R Z1495 u94 94),Z4897,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2529 113),(R Z5736 u106 106),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3215,(R (R Z6720 u30 30) u94 94),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z745 79),Z4352,(R (R Z7441 u30 30) u94 94),(R u79 Z745 79)⟩,⟨(R Z1843 u40 40),Z5327,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u49 Z2705 49),(R Z5857 u112 112),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3378,(R (R Z6838 u30 30) u94 94),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3467,Z6874,(R u1 Z18 1)⟩,⟨(R u79 Z787 79),Z4422,(R (R Z7587 u30 30) u94 94),(R u79 Z787 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5366 u106 106),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2775,(R Z5982 u92 92),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z227 65),Z3686,(R Z7040 u82 82),(R u65 Z227 65)⟩,⟨(R u88 Z1105 88),(R (R Z4562 u100 100) u106 106),(R (R Z7725 u30 30) u94 94),(R u88 Z1105 88)⟩,⟨Z2153,Z5513,Z2153,Z2153⟩,⟨(R u113 Z2943 113),(R Z6215 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3874,(R Z7178 u82 82),(R u1 Z424 1)⟩,⟨(R Z1311 u30 30),Z4786,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2347,Z5630,Z2347,Z2347⟩,⟨Z3099,Z6540,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z647 79),Z4180,(R Z7295 u92 92),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5105 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2551 49),(R (R (R Z5770 u100 100) u106 106) u112 112),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3249 127),(R Z6758 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨Z35,Z3543,(R (R (R Z6906 u30 30) u82 82) u94 94),Z35⟩,⟨Z937,Z4468,(R (R (R Z7642 u30 30) u92 92) u94 94),Z937⟩,⟨(R Z2002 u40 40),(R (R Z5399 u106 106) u112 112),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2797,Z6023,Z2797,Z2797⟩⟩,⟨⟨Z281,Z3738,Z7067,Z281⟩,⟨Z1174,Z4644,Z7747,Z1174⟩,⟨Z2217,Z5539,Z2217,Z2217⟩,⟨Z2979,Z6279,Z2979,Z2979⟩⟩,⟨⟨Z478,(R Z3959 u112 112),(R Z7224 u82 82),Z478⟩,⟨Z1382,Z4825,Z1382,Z1382⟩,⟨(R u102 Z2382 102),Z5662,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3127 63),Z6595,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z702,(R Z4286 u106 106),(R Z7339 u92 92),Z702⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5141 u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2624 113),(R Z5787 u100 100),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u63 Z3266 63),Z6785,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3615,(R (R Z6960 u30 30) u94 94),(R u65 Z70 65)⟩,⟨(R u20 Z984 20),Z4506,(R Z7664 u92 92),(R u20 Z984 20)⟩,⟨Z2089,Z5420,Z2089,Z2089⟩,⟨(R u127 Z2841 127),(R (R Z6127 u30 30) u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3765,(R (R Z7123 u30 30) u94 94),(R u15 Z309 15)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4672 u106 106),Z7783,(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2247,(R (R Z5568 u106 106) u112 112),Z2247,Z2247⟩,⟨Z3013,(R Z6463 u92 92),Z3013,Z3013⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4020,(R (R (R Z7244 u30 30) u82 82) u94 94),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1447,(R (R Z4861 u100 100) u106 106),Z1447,Z1447⟩,⟨(R Z2478 u40 40),(R Z5716 u100 100),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3177,Z6679,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z729 15),Z4326,Z7389,(R u15 Z729 15)⟩,⟨Z1821,(R (R Z5174 u106 106) u112 112),Z1821,Z1821⟩,⟨(R u20 Z2665 20),(R (R Z5843 u106 106) u112 112),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3317,(R Z6824 u92 92),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z141,Z3649,Z6997,Z141⟩,⟨Z1057,Z4533,(R (R Z7689 u30 30) u94 94),Z1057⟩,⟨Z2137,(R (R Z5466 u100 100) u106 106),Z2137,Z2137⟩,⟨(R u88 Z2889 88),(R Z6176 u82 82),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3830,Z7151,(R (R Z376 u24 24) u40 40)⟩,⟨Z1283,(R Z4718 u112 112),Z7839,Z1283⟩,⟨Z2313,Z5586,Z2313,Z2313⟩,⟨(R u127 Z3057 127),(R (R Z6503 u30 30) u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R u76 Z612 76) u92 92),Z4142,(R Z7267 u82 82),(R (R u76 Z612 76) u92 92)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z4901,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2533 113),Z5740,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R Z3226 u94 94),Z6728,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z749 79),Z4360,Z7450,(R u79 Z749 79)⟩,⟨Z1886,(R Z5333 u106 106),Z1886,Z1886⟩,⟨(R u49 Z2717 49),(R Z5864 u112 112),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3394,Z6843,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3495,Z6881,(R u65 Z22 65)⟩,⟨Z811,(R Z4432 u100 100),Z7618,Z811⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5370,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R Z2779 u38 38),(R (R Z5987 u30 30) u94 94),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u65 Z238 65),Z3704,(R Z7044 u82 82),(R u65 Z238 65)⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R Z4574 u100 100) u112 112),(R (R Z7729 u30 30) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2157,(R Z5517 u112 112),Z2157,Z2157⟩,⟨(R u113 Z2953 113),(R Z6222 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3878,(R Z7186 u82 82),(R u65 Z440 65)⟩,⟨(R (R Z1337 u92 92) u94 94),Z4796,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2352,(R Z5636 u106 106),Z2352,Z2352⟩,⟨Z3109,Z6552,Z3109,Z3109⟩⟩,⟨⟨(R u79 Z658 79),Z4254,(R Z7320 u92 92),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5112,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2572 113),(R Z5774 u100 100),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3253 127),(R Z6762 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3563,(R Z6911 u82 82),(R u1 Z39 1)⟩,⟨Z963,(R Z4476 u100 100),(R Z7648 u92 92),Z963⟩,⟨(R u104 Z2009 104),(R Z5404 u112 112),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2806,(R (R Z6059 u30 30) u94 94),Z2806,Z2806⟩⟩,⟨⟨Z287,Z3745,Z7101,Z287⟩,⟨(R u88 Z1212 88),(R Z4654 u106 106),Z7757,(R u88 Z1212 88)⟩,⟨Z2224,(R Z5545 u100 100),Z2224,Z2224⟩,⟨Z2988,Z6311,Z2988,Z2988⟩⟩,⟨⟨(R Z483 u12 12),Z3986,(R (R Z7230 u82 82) u92 92),(R Z483 u12 12)⟩,⟨(R Z1392 u92 92),Z4838,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z5670 u100 100),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3139 63),Z6612,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z710,Z4294,(R (R Z7345 u30 30) u94 94),Z710⟩,⟨Z1787,Z5145,Z1787,Z1787⟩,⟨(R u113 Z2635 113),(R Z5820 u106 106),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u63 Z3270 63),(R Z6806 u92 92),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3619,(R Z6979 u92 92),(R u1 Z92 1)⟩,⟨(R (R u20 Z993 20) u24 24),(R Z4513 u100 100),(R Z7675 u92 92),(R (R u20 Z993 20) u24 24)⟩,⟨Z2099,Z5429,Z2099,Z2099⟩,⟨(R u127 Z2850 127),Z6135,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3774,Z7128,(R u79 Z328 79)⟩,⟨Z1247,Z4688,Z7789,Z1247⟩,⟨Z2254,(R Z5573 u112 112),Z2254,Z2254⟩,⟨(R Z3017 u106 106),(R Z6474 u92 92),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4034 u112 112),(R Z7248 u82 82),(R u79 Z550 79)⟩,⟨(R Z1469 u30 30),(R Z4867 u100 100),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2511 49),(R Z5728 u112 112),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R Z3199 u30 30),Z6691,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u15 Z734 15),Z4340,Z7396,(R u15 Z734 15)⟩,⟨Z1828,(R Z5179 u112 112),Z1828,Z1828⟩,⟨Z2684,(R (R Z5847 u106 106) u112 112),Z2684,Z2684⟩,⟨Z3321,(R (R Z6829 u30 30) u94 94),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3656,Z7006,(R Z163 u12 12)⟩,⟨Z1064,(R Z4538 u112 112),(R (R Z7694 u30 30) u94 94),Z1064⟩,⟨Z2141,(R Z5481 u106 106),Z2141,Z2141⟩,⟨(R u104 Z2897 104),(R (R Z6188 u82 82) u92 92),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u88 Z382 88),Z3848,Z7161,(R u88 Z382 88)⟩,⟨Z1288,Z4728,Z7844,Z1288⟩,⟨Z2319,(R Z5601 u106 106),Z2319,Z2319⟩,⟨Z3071,(R (R Z6515 u30 30) u94 94),Z3071,Z3071⟩⟩,⟨⟨(R (R u76 Z616 76) u92 92),(R Z4152 u100 100),(R Z7280 u82 82),(R (R u76 Z616 76) u92 92)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5077,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2537 113),Z5746,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3232 63),(R (R Z6737 u30 30) u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4368,Z7484,(R u79 Z753 79)⟩,⟨(R Z1896 u38 38),Z5337,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2732 113),(R Z5870 u112 112),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3412,Z6847,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3514,(R (R Z6890 u30 30) u94 94),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4450,Z7627,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5376 u100 100),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2788,Z5995,Z2788,Z2788⟩⟩,⟨⟨Z249,Z3718,(R Z7050 u82 82),Z249⟩,⟨(R Z1153 u24 24),(R Z4586 u100 100),Z7735,(R Z1153 u24 24)⟩,⟨Z2191,(R Z5528 u112 112),Z2191,Z2191⟩,⟨Z2961,(R Z6232 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z449 65),Z3883,(R Z7198 u82 82),(R u65 Z449 65)⟩,⟨Z1341,Z4802,Z1341,Z1341⟩,⟨Z2360,(R Z5648 u112 112),Z2360,Z2360⟩,⟨(R Z3119 u92 92),Z6563,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z671,Z4262,Z7328,Z671⟩,⟨Z1712,(R Z5117 u100 100),Z1712,Z1712⟩,⟨Z2594,(R (R Z5779 u100 100) u112 112),Z2594,Z2594⟩,⟨(R u127 Z3257 127),Z6769,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3589,(R Z6915 u82 82),(R u1 Z43 1)⟩,⟨(R Z967 u84 84),(R Z4488 u106 106),(R Z7652 u92 92),(R Z967 u84 84)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5409,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u63 Z2815 63),Z6087,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u102 Z291 102),Z3756,(R Z7110 u92 92),(R u102 Z291 102)⟩,⟨(R u88 Z1222 88),(R (R Z4659 u106 106) u112 112),Z7761,(R u88 Z1222 88)⟩,⟨Z2237,(R Z5549 u100 100),Z2237,Z2237⟩,⟨Z2992,Z6419,Z2992,Z2992⟩⟩,⟨⟨(R u76 Z488 76),Z4002,(R (R Z7235 u82 82) u92 92),(R u76 Z488 76)⟩,⟨Z1398,Z4851,Z1398,Z1398⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5690 u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3153 127),Z6628,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z719,Z4302,(R (R Z7350 u30 30) u94 94),Z719⟩,⟨Z1808,(R Z5152 u100 100),Z1808,Z1808⟩,⟨Z2652,(R Z5832 u112 112),Z2652,Z2652⟩,⟨(R u63 Z3274 63),Z6813,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3635,(R (R Z6986 u30 30) u94 94),(R u65 Z117 65)⟩,⟨Z1025,Z4522,(R Z7679 u92 92),Z1025⟩,⟨Z2108,(R Z5447 u106 106),Z2108,Z2108⟩,⟨Z2860,Z6152,Z2860,Z2860⟩⟩,⟨⟨(R u79 Z341 79),Z3814,Z7133,(R u79 Z341 79)⟩,⟨Z1264,(R Z4696 u112 112),Z7794,Z1264⟩,⟨(R Z2264 u12 12),(R Z5577 u112 112),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u63 Z3025 63),(R Z6483 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4046,(R Z7254 u82 82),(R u79 Z557 79)⟩,⟨Z1491,(R Z4886 u106 106),Z1491,Z1491⟩,⟨(R u113 Z2525 113),(R Z5732 u106 106),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R Z3203 u30 30),(R Z6714 u82 82),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4344 u106 106),(R (R Z7434 u30 30) u94 94),(R u15 Z741 15)⟩,⟨Z1838,(R Z5189 u112 112),Z1838,Z1838⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z5851 u106 106),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3352,(R (R Z6834 u30 30) u94 94),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z194,Z3663,Z7027,Z194⟩,⟨Z1072,Z4544,(R (R Z7702 u30 30) u94 94),Z1072⟩,⟨Z2145,(R (R Z5490 u106 106) u112 112),Z2145,Z2145⟩,⟨(R u88 Z2903 88),(R Z6195 u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u104 Z392 104),Z3860,Z7166,(R u104 Z392 104)⟩,⟨Z1296,Z4757,Z1296,Z1296⟩,⟨Z2331,Z5605,Z2331,Z2331⟩,⟨Z3087,(R (R Z6522 u30 30) u94 94),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z621 15),(R Z4164 u106 106),(R Z7285 u82 82),(R u15 Z621 15)⟩,⟨Z1606,(R Z5084 u112 112),Z1606,Z1606⟩,⟨(R u49 Z2543 49),Z5750,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3237 63),Z6745,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4384 u100 100),(R Z7570 u92 92),(R u15 Z760 15)⟩,⟨(R u102 Z1901 102),(R Z5342 u100 100),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2743 113),Z5955,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3420,Z6852,Z3420,Z3420⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36911 ok36911)
