import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s23683 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13086916632) (lf 57349) (lf 57349)) (node (lf 1368227) (lf 774704905331245084) (lf 1368227) (lf 1368227)) (node (lf 57729259987013) (lf 105013292859412) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990837) (lf 8117477196528920117260) (lf 1990837) (lf 1990837))) (node (node (lf 9597722763) (lf 864791194952532022) (lf 9597722763) (lf 9597722763)) (node (lf 59927477723149) (lf 864785693971841068) (lf 59927477723149) (lf 59927477723149)) (node (lf 1089988771729391762) (lf 891813887665029176) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2056431) (lf 1062942977795899428) (lf 2056431) (lf 2056431))) (node (node (lf 1187977) (lf 819734300642705424) (lf 1187977) (lf 1187977)) (node (lf 31339772796967) (lf 7084387493895012302902) (lf 31339772796967) (lf 31339772796967)) (node (lf 778331) (lf 8707493781512778776584) (lf 778331) (lf 778331)) (node (lf 3424567) (lf 8560118010396182773810) (lf 3424567) (lf 3424567))) (node (node (lf 8043618171440365453450) (lf 819749693805658136) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723839311901) (lf 138546787287112) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315742795) (lf 8117459179931387346952) (lf 7315742795) (lf 7315742795)) (node (lf 3375473) (lf 1044953873959944260) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1335435) (lf 89620667236380) (lf 1335435) (lf 1335435)) (node (lf 127005875298439) (lf 819740899725983772) (lf 127005875298439) (lf 127005875298439)) (node (lf 99740291179273090748661770) (lf 105014769303588) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023657) (lf 1044916484390027284) (lf 2023657) (lf 2023657))) (node (node (lf 42334217805837) (lf 1135014320964337722) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745419407) (lf 1135001672419770412) (lf 11745419407) (lf 11745419407)) (node (lf 135804116164807) (lf 127550328660028) (lf 135804116164807) (lf 135804116164807)) (node (lf 3293453) (lf 909834881834975268) (lf 3293453) (lf 3293453))) (node (node (lf 46731190542357) (lf 702640712344371216) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651826838) (lf 927841584434233398) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990885) (lf 828737101985251336) (lf 1990885) (lf 1990885)) (node (lf 3293509) (lf 972885284000137272) (lf 3293509) (lf 3293509))) (node (node (lf 121506840682645) (lf 837769590141796376) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564847) (lf 117655261069388) (lf 1564847) (lf 1564847)) (node (lf 68727060930605) (lf 8707908112678497615880) (lf 68727060930605) (lf 68727060930605)) (node (lf 3359103) (lf 8560280153176907939914) (lf 3359103) (lf 3359103)))) (node (node (node (lf 10000343173) (lf 94568939356204) (lf 10000343173) (lf 10000343173)) (node (lf 1333122668064718884) (lf 981870486714122268) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 51132458639373) (lf 127550328922148) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980599003) (lf 7453367392674450538516) (lf 16980599003) (lf 16980599003))) (node (node (lf 774704907278172292) (lf 13086916680) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 32439284441139) (lf 927837186387722286) (lf 32439284441139) (lf 32439284441139)) (node (lf 121510733439179) (lf 1062958370959122502) (lf 121510733439179) (lf 121510733439179)) (node (lf 3490073) (lf 6567806593440074252326) (lf 3490073) (lf 3490073))) (node (node (lf 3691192343) (lf 819734302656217104) (lf 3691192343) (lf 3691192343)) (node (lf 12953526453) (lf 105558754000960) (lf 12953526453) (lf 12953526453)) (node (lf 7047258181) (lf 8117315064743311228936) (lf 7047258181) (lf 7047258181)) (node (lf 3391821) (lf 8707854095871248138296) (lf 3391821) (lf 3391821))) (node (node (lf 188431) (lf 105560632983576) (lf 188431) (lf 188431)) (node (lf 1630403) (lf 105012487553032) (lf 1630403) (lf 1630403)) (node (lf 1957999) (lf 1062926485121433612) (lf 1957999) (lf 1957999)) (lf 837759150552727568))) (node (node (node (lf 13356032135) (lf 95668450951214) (lf 13356032135) (lf 13356032135)) (node (lf 129205167038635) (lf 7084360466799689891884) (lf 129205167038635) (lf 129205167038635)) (node (lf 1695889) (lf 1062954526560845862) (lf 1695889) (lf 1695889)) (node (lf 14020102025498287898684) (lf 1062968269248233492) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 13892968591) (lf 117660831105108) (lf 13892968591) (lf 13892968591)) (node (lf 1482805) (lf 864790089602433076) (lf 1482805) (lf 1482805)) (node (lf 68725718605909) (lf 129756868477023) (lf 68725718605909) (lf 68725718605909)) (node (lf 3424553) (lf 8707773021182350671910) (lf 3424553) (lf 3424553))) (node (node (lf 10330428900450345598984) (lf 79172354015248) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 9224227823600260169882) (lf 1135012667535818816) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16040927463) (lf 8117396129536604045320) (lf 16040927463) (lf 16040927463)) (node (lf 3490139) (lf 1044956066809086012) (lf 3490139) (lf 3490139))) (node (node (lf 2214830097) (lf 1135020364117164056) (lf 2214830097) (lf 2214830097)) (node (lf 1630279) (lf 76972189581324) (lf 1630279) (lf 1630279)) (node (lf 1657395039200723048) (lf 8560117989505461846028) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 94568939094040)))) (node (node (node (node (lf 155655) (lf 10939662360) (lf 155655) (lf 155655)) (node (lf 3020201989) (lf 783712102170083356) (lf 3020201989) (lf 3020201989)) (node (lf 1477237857281687620) (lf 105013293056020) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 138554707312820) (lf 1062968268711362572) (lf 138554707312820) (lf 138554707312820))) (node (node (lf 11476787339) (lf 100066497790006) (lf 11476787339) (lf 11476787339)) (node (lf 15906218155) (lf 94565516771372) (lf 15906218155) (lf 15906218155)) (node (lf 46734814781461) (lf 1044936275599810616) (lf 46734814781461) (lf 46734814781461)) (node (lf 137455464202430) (lf 101159096746020) (lf 137455464202430) (lf 137455464202430))) (node (node (lf 5570453523) (lf 79169937670160) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407757334) (lf 864791188845625398) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810593) (lf 6789068426640514777096) (lf 1810593) (lf 1810593)) (node (lf 3350935) (lf 8117450195821876772914) (lf 3350935) (lf 3350935))) (node (node (lf 51129237069837) (lf 94563637493784) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723570745373) (lf 119854284357704) (lf 68723570745373) (lf 68723570745373)) (node (lf 16846266603) (lf 8117477194329896861704) (lf 16846266603) (lf 16846266603)) (node (lf 3482023) (lf 8707908145663846449220) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7158066364012550996100) (lf 107212853313564) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 837755298235498524) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410416439435) (lf 12818284580) (lf 120410416439435) (lf 120410416439435)) (node (lf 1908953) (lf 801722101559345172) (lf 1908953) (lf 1908953))) (node (node (lf 81000834017453136398098442) (lf 107215269232704) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 8781505959233624260750) (lf 819750794793762862) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1108004270019068054) (lf 891820484734795844) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3440913) (lf 1044942872669356068) (lf 3440913) (lf 3440913))) (node (node (lf 83418980732527781374738436) (lf 774698308261478416) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3825655861) (lf 864793388137316410) (lf 3825655861) (lf 3825655861)) (node (lf 1990887) (lf 909801896485879816) (lf 1990887) (lf 1990887)) (node (lf 3227975) (lf 7453376419664914595896) (lf 3227975) (lf 3227975))) (node (node (lf 8117288054694580748428) (lf 100061195714584) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11806492703664705601592) (lf 963883575726997582) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 110016382146554406048989228) (lf 7453151215494289850380) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 95668450910254) (lf 8560280157574954451026) (lf 95668450910254) (lf 95668450910254)))) (node (node (node (lf 13221666949) (lf 94568939421740) (lf 13221666949) (lf 13221666949)) (node (lf 32438747504683) (lf 85767544733724) (lf 32438747504683) (lf 32438747504683)) (node (lf 1695823) (lf 801731999512805414) (lf 1695823) (lf 1695823)) (node (lf 16846250171) (lf 8560172037099036901396) (lf 16846250171) (lf 16846250171))) (node (node (lf 1140973575) (lf 138551552344136) (lf 1140973575) (lf 1140973575)) (node (lf 92484965266054652776169490) (lf 1135002771931168814) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 121510733373595) (lf 1044946177043005514) (lf 121510733373595) (lf 121510733373595)) (node (lf 3490077) (lf 7453286337776762372134) (lf 3490077) (lf 3490077))) (node (node (lf 5838921751) (lf 864770298124697616) (lf 5838921751) (lf 5838921751)) (node (lf 67624059232307) (lf 927847081589702720) (lf 67624059232307) (lf 67624059232307)) (node (lf 6778560549) (lf 765686707470549000) (lf 6778560549) (lf 6778560549)) (node (lf 3490127) (lf 118760409694268) (lf 3490127) (lf 3490127))) (node (node (lf 1319067) (lf 117653516124184) (lf 1319067) (lf 1319067)) (node (lf 46734412161093) (lf 860288693024784392) (lf 46734412161093) (lf 46734412161093)) (node (lf 7584210991) (lf 8560036924712169029644) (lf 7584210991) (lf 7584210991)) (lf 89619861962768))) (node (node (node (lf 4899086345) (lf 981880387217866798) (lf 4899086345) (lf 4899086345)) (node (lf 8633913990596238000266) (lf 9297969755648862617644) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 63227757764691) (lf 118758665084970) (lf 63227757764691) (lf 63227757764691)) (node (lf 16980484317) (lf 801731996492808228) (lf 16980484317) (lf 16980484317))) (node (node (lf 1224988445433233416) (lf 7516880963) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 33538661834789) (lf 98961147363380) (lf 33538661834789) (lf 33538661834789)) (node (lf 68725718605853) (lf 5460866824533992112136) (lf 68725718605853) (lf 68725718605853)) (node (lf 3309867) (lf 8707908129171172032550) (lf 3309867) (lf 3309867))) (node (node (lf 6107144219) (lf 1134986279256752144) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311931) (lf 113254932774984) (lf 68723839311931) (lf 68723839311931)) (node (lf 16040911047) (lf 891787497708158984) (lf 16040911047) (lf 16040911047)) (node (lf 3342685) (lf 7748524331441874059332) (lf 3342685) (lf 3342685))) (node (node (lf 4362346513) (lf 138546787287064) (lf 4362346513) (lf 4362346513)) (node (lf 56630687948871) (lf 801717705861644300) (lf 56630687948871) (lf 56630687948871)) (node (lf 8255332403) (lf 118756651532300) (lf 8255332403) (lf 8255332403)) (lf 98966985670680)))) (node (node (node (node (lf 1204357) (lf 783715955829489692) (lf 1204357) (lf 1204357)) (node (lf 88255274414894044026257412) (lf 7084360458003596869660) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1663051) (lf 909808494965243924) (lf 1663051) (lf 1663051)) (node (lf 2023655) (lf 747678904554389524) (lf 2023655) (lf 2023655))) (node (node (lf 13624500363) (lf 102265520750650) (lf 13624500363) (lf 13624500363)) (node (lf 1433647) (lf 94565516804140) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 108858027065404) (lf 1761367) (lf 1761367)) (node (lf 3162371) (lf 1044936275599491108) (lf 3162371) (lf 3162371))) (node (node (lf 14161191059) (lf 981863889643962384) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 9298023804341949300790) (lf 101717107859607) (lf 101717107859607)) (node (lf 876645) (lf 7748299118475156291592) (lf 876645) (lf 876645)) (node (lf 3473729) (lf 882806686598266936) (lf 3473729) (lf 3473729))) (node (node (lf 51131384569869) (lf 95663149137944) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564735) (lf 981897974504865868) (lf 1564735) (lf 1564735)) (node (lf 16040943787) (lf 8117513223126915891208) (lf 16040943787) (lf 16040943787)) (node (lf 3449251) (lf 8560235114981610897478) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630585349) (lf 783720904101576748) (lf 4630585349) (lf 4630585349)) (node (lf 7046750245) (lf 7600923335263932383260) (lf 7046750245) (lf 7046750245)) (node (lf 1053962173196812426) (lf 108858027065380) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 135255501242552) (lf 7453313349478921994260) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 95118293049483) (lf 981891934036115520) (lf 95118293049483) (lf 95118293049483)) (node (lf 12953428113) (lf 864786791604420654) (lf 12953428113) (lf 12953428113)) (node (lf 1794139) (lf 990899676537126980) (lf 1794139) (lf 1794139)) (node (lf 3178773) (lf 1062960569982205988) (lf 3178773) (lf 3178773))) (node (node (lf 99516339626117) (lf 7084360451406527102992) (lf 99516339626117) (lf 99516339626117)) (node (lf 3825655833) (lf 102259682246714) (lf 3825655833) (lf 3825655833)) (node (lf 1925315) (lf 1062924286098178056) (lf 1925315) (lf 1925315)) (node (lf 3424585) (lf 972888582535069752) (lf 3424585) (lf 3424585))) (node (node (lf 990879889489035404) (lf 864793387331960856) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12953526433) (lf 981902372551442516) (lf 12953526433) (lf 12953526433)) (node (lf 139104127639725) (lf 747674506507878412) (lf 139104127639725) (lf 139104127639725)) (lf 734172510832263184))) (node (node (node (lf 9597689991) (lf 981891932693938220) (lf 9597689991) (lf 9597689991)) (node (lf 58827831894059) (lf 7896134290838605381660) (lf 58827831894059) (lf 58827831894059)) (node (lf 12322920488879339913230) (lf 882796792805621798) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 70926889492573) (lf 972886381095862292) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 9731956875) (lf 119859854393420) (lf 9731956875) (lf 9731956875)) (node (lf 102816485367955) (lf 819754093328646196) (lf 102816485367955) (lf 102816485367955)) (node (lf 138003407855771) (lf 118761349439570) (lf 138003407855771) (lf 138003407855771)) (node (lf 3490079) (lf 972878685722312742) (lf 3490079) (lf 3490079))) (node (node (lf 14429642887) (lf 9298023783451228373008) (lf 14429642887) (lf 14429642887)) (node (lf 102816351084699) (lf 105560633081920) (lf 102816351084699) (lf 102816351084699)) (node (lf 1941733) (lf 972875385174114312) (lf 1941733) (lf 1941733)) (node (lf 3277139) (lf 118760543928380) (lf 3277139) (lf 3277139))) (node (node (lf 1269911) (lf 113254932774936) (lf 1269911) (lf 1269911)) (node (lf 97926681079912863791333380) (lf 118760074706952) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911055) (lf 8707628891700623392780) (lf 16040911055) (lf 16040911055)) (lf 107212048072720))) (node (node (node (lf 79174032212100) (lf 837768497676632116) (lf 79174032212100) (lf 79174032212100)) (node (lf 24741897609229) (lf 819749695819005996) (lf 24741897609229) (lf 24741897609229)) (node (lf 50033618214931) (lf 118760075051058) (lf 50033618214931) (lf 50033618214931)) (node (lf 1056879) (lf 909818389160312868) (lf 1056879) (lf 1056879))) (node (node (lf 9731956877) (lf 117658683834454) (lf 9731956877) (lf 9731956877)) (node (lf 33538930286613) (lf 98961684267060) (lf 33538930286613) (lf 33538930286613)) (node (lf 68725718491165) (lf 6789032397843495747592) (lf 68725718491165) (lf 68725718491165)) (node (lf 3408175) (lf 8707691958588081111082) (lf 3408175) (lf 3408175))) (node (node (lf 10537361547) (lf 864776894657298456) (lf 10537361547) (lf 10537361547)) (node (lf 33539064438813) (lf 7516815432) (lf 33539064438813) (lf 33539064438813)) (node (lf 15503777959) (lf 1062924286098374664) (lf 15503777959) (lf 15503777959)) (node (lf 3309923) (lf 8707755023276515573828) (lf 3309923) (lf 3309923))) (node (node (lf 12953329809) (lf 6715389547731715719196) (lf 12953329809) (lf 12953329809)) (node (lf 98531217821732469624815622) (lf 891789698409218060) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990867) (lf 7453367388276404027404) (lf 1990867) (lf 1990867)) (lf 102265520603160)))) (node (node (node (node (lf 1204359) (lf 837759151358033948) (lf 1204359) (lf 1204359)) (node (lf 6912663591) (lf 810733702350274588) (lf 6912663591) (lf 6912663591)) (node (lf 50032947060747) (lf 990873288258060308) (lf 50032947060747) (lf 50032947060747)) (node (lf 16577880247) (lf 882786895388770324) (lf 16577880247) (lf 16577880247))) (node (node (lf 24740957921293) (lf 107214866645050) (lf 24740957921293) (lf 24740957921293)) (node (lf 11142328850567594819598) (lf 94565516869676) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 135804250415315) (lf 14497079356) (lf 135804250415315) (lf 135804250415315)) (node (lf 3293443) (lf 14496006180) (lf 3293443) (lf 3293443))) (node (node (lf 14161240211) (lf 6641530507245635469328) (lf 14161240211) (lf 14161240211)) (node (lf 135801968320663) (lf 927841584031563830) (lf 135801968320663) (lf 135801968320663)) (node (lf 942187) (lf 8707529810309797806088) (lf 942187) (lf 942187)) (node (lf 3178821) (lf 1062950674377441336) (lf 3178821) (lf 3178821))) (node (node (lf 86322065875085) (lf 98961147199512) (lf 86322065875085) (lf 86322065875085)) (node (lf 516143) (lf 119852807913548) (lf 516143) (lf 516143)) (node (lf 1941613) (lf 1044953869933412360) (lf 1941613) (lf 1941613)) (node (lf 3416479) (lf 8707854103567829532742) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2483200005) (lf 837764099630121004) (lf 2483200005) (lf 2483200005)) (node (lf 3825508361) (lf 85767007830044) (lf 3825508361) (lf 3825508361)) (node (lf 59929625469003) (lf 14496292900) (lf 59929625469003) (lf 59929625469003)) (node (lf 8255332411) (lf 8560117993903508357140) (lf 8255332411) (lf 8255332411))) (node (node (lf 6346382602072256233604) (lf 10939367496) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105564794618000) (lf 1135002771931070510) (lf 105564794618000) (lf 105564794618000)) (node (lf 50033349713947) (lf 118760544133190) (lf 50033349713947) (lf 50033349713947)) (node (lf 3375385) (lf 129756868476964) (lf 3375385) (lf 3375385))) (node (node (lf 98966046916740) (lf 810727105280507920) (lf 98966046916740) (lf 98966046916740)) (node (lf 4362543129) (lf 1135009369000869946) (lf 4362543129) (lf 4362543129)) (node (lf 1597603) (lf 747672308961034248) (lf 1597603) (lf 1597603)) (node (lf 3195211) (lf 990910677626093624) (lf 3195211) (lf 3195211))) (node (node (lf 778273) (lf 1135009369000722456) (lf 778273) (lf 778273)) (node (lf 581699) (lf 138546787516500) (lf 581699) (lf 581699)) (node (lf 130307833233580) (lf 882782497342259212) (lf 130307833233580) (lf 130307833233580)) (lf 783715955024183312))) (node (node (node (lf 11208351879) (lf 819750800632234030) (lf 11208351879) (lf 11208351879)) (node (lf 90068884532267569981440010) (lf 6862972516317008347180) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714439) (lf 118758396649510) (lf 16040714439) (lf 16040714439)) (node (lf 14020102025499227553852) (lf 8707773011286746021908) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 11745222795) (lf 963883583041880142) (lf 11745222795) (lf 11745222795)) (node (lf 8929061901273753084066) (lf 837768491838160948) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1126020867820175514) (lf 120960775348316) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3260709) (lf 882796790993616934) (lf 3260709) (lf 3260709))) (node (node (lf 84626873552489231146975240) (lf 1134986279256653840) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 855786745484361882) (lf 9298086860234290741312) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7449944167) (lf 7231952413996934955016) (lf 7449944167) (lf 7449944167)) (node (lf 3359063) (lf 1062960569982206012) (lf 3359063) (lf 3359063))) (node (node (lf 1564823) (lf 7516815384) (lf 1564823) (lf 1564823)) (node (lf 13222035588) (lf 1044909887320743944) (lf 13222035588) (lf 13222035588)) (node (lf 13577380161132323242088) (lf 7305739392490930634764) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 107212048302096))) (node (node (node (lf 1138699) (lf 981891933230809140) (lf 1138699) (lf 1138699)) (node (lf 59926403964941) (lf 837764096207568940) (lf 59926403964941) (lf 59926403964941)) (node (lf 102158438020456222074355730) (lf 105015708975160) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 974959) (lf 1062940778772611108) (lf 974959) (lf 974959))) (node (node (lf 10805715085) (lf 702640708586242064) (lf 10805715085) (lf 10805715085)) (node (lf 12416622771) (lf 981883680853753908) (lf 12416622771) (lf 12416622771)) (node (lf 14832853149) (lf 7453115184498247565320) (lf 14832853149) (lf 14832853149)) (node (lf 3522863) (lf 8707746001783609655338) (lf 3522863) (lf 3522863))) (node (node (lf 14698111123) (lf 85767544340504) (lf 14698111123) (lf 14698111123)) (node (lf 35738221977629) (lf 981897974504865864) (lf 35738221977629) (lf 35738221977629)) (node (lf 7584161865) (lf 8117450172732132589576) (lf 7584161865) (lf 7584161865)) (node (lf 3260781) (lf 8560199085085080240196) (lf 3260781) (lf 3260781))) (node (node (lf 303139) (lf 7600833263271384809500) (lf 303139) (lf 303139)) (node (lf 1035945575865442498) (lf 118756651819020) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16846315731) (lf 8707745985290935238668) (lf 16846315731) (lf 16846315731)) (lf 10939367448))))) (node (node (node (node (node (lf 90117) (lf 117658683621400) (lf 90117) (lf 90117)) (node (lf 1400995) (lf 9297933718055750565916) (lf 1400995) (lf 1400995)) (node (lf 40136939708425) (lf 81370236092436) (lf 40136939708425) (lf 40136939708425)) (node (lf 2072805) (lf 8560199054298754662412) (lf 2072805) (lf 2072805))) (node (node (lf 10403029131) (lf 107214598111286) (lf 10403029131) (lf 10403029131)) (node (lf 11068532865973856059428) (lf 94563100852268) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1089990970752647314) (lf 118760075100216) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2056383) (lf 828760191729549348) (lf 2056383) (lf 2056383))) (node (node (lf 1204243) (lf 837748699420622864) (lf 1204243) (lf 1204243)) (node (lf 93694038668630720082395158) (lf 837769591081353270) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778327) (lf 666607514057605128) (lf 778327) (lf 778327)) (node (lf 3473719) (lf 118759201669170) (lf 3473719) (lf 3473719))) (node (node (lf 1286173) (lf 864785690750451736) (lf 1286173) (lf 1286173)) (node (lf 33538661785629) (lf 981902372551442504) (lf 33538661785629) (lf 33538661785629)) (node (lf 7315742763) (lf 8560181037701221892104) (lf 7315742763) (lf 7315742763)) (node (lf 3408241) (lf 1062968272469459012) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1597579) (lf 107212853280796) (lf 1597579) (lf 1597579)) (node (lf 819750800901554310) (lf 7084387479601361141788) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291233316286277107722) (lf 105015306240036) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 2023641) (lf 6567788569145960087572) (lf 2023641) (lf 2023641))) (node (node (lf 80999653353768227677749252) (lf 105564055601216) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040452263) (lf 6715425586424339398702) (lf 16040452263) (lf 16040452263)) (node (lf 118211661586583) (lf 127556167467068) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326221) (lf 945863679390810148) (lf 3326221) (lf 3326221))) (node (node (lf 46732801155093) (lf 774698305577123856) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653868811560468630) (lf 100063075008566) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876163) (lf 74770817515528) (lf 1876163) (lf 1876163)) (node (lf 3342661) (lf 8117450199120411656248) (lf 3342661) (lf 3342661))) (node (node (lf 121506840682637) (lf 864791188308672536) (lf 121506840682637) (lf 121506840682637)) (node (lf 1581121) (lf 119854284357708) (lf 1581121) (lf 1581121)) (node (lf 62129722466349) (lf 666609713080860684) (lf 62129722466349) (lf 62129722466349)) (node (lf 3383707) (lf 8707854105766852788298) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221568645) (lf 107213927055404) (lf 13221568645) (lf 13221568645)) (node (lf 1333122668064718856) (lf 85769423749148) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 59928551661581) (lf 129755190755364) (lf 59928551661581) (lf 59928551661581)) (node (lf 16980598971) (lf 7748515297854340235284) (lf 16980598971) (lf 16980598971))) (node (node (lf 774704907479523460) (lf 117660831105096) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 32439284424723) (lf 963865983540953134) (lf 32439284424723) (lf 32439284424723)) (node (lf 138003542139091) (lf 118760813355082) (lf 138003542139091) (lf 138003542139091)) (node (lf 3522841) (lf 765703200144965670) (lf 3522841) (lf 3522841))) (node (node (lf 5838675991) (lf 837748700360425488) (lf 5838675991) (lf 5838675991)) (node (lf 105565532897460) (lf 981890277923422272) (lf 105565532897460) (lf 105565532897460)) (node (lf 7047258149) (lf 8560036922513145774088) (lf 7047258149) (lf 7047258149)) (node (lf 3359055) (lf 8707908139066776682552) (lf 3359055) (lf 3359055))) (node (node (lf 778263) (lf 1135012667535654936) (lf 778263) (lf 778263)) (node (lf 1663171) (lf 74773166325768) (lf 1663171) (lf 1663171)) (node (lf 7584211051) (lf 6272640659568023879692) (lf 7584211051) (lf 7584211051)) (lf 864780748316999696))) (node (node (node (lf 1122313) (lf 95668450983982) (lf 1122313) (lf 1122313)) (node (lf 6862972516324592599178) (lf 810742496027377708) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1687696) (lf 105014769451050) (lf 1687696) (lf 1687696)) (node (lf 16980599021) (lf 8560280123490093989908) (lf 16980599021) (lf 16980599021))) (node (node (lf 1187857) (lf 119859854393428) (lf 1187857) (lf 1187857)) (node (lf 33538930286643) (lf 864790090139303988) (lf 33538930286643) (lf 33538930286643)) (node (lf 51133398294557) (lf 1044956066809110620) (lf 51133398294557) (lf 51133398294557)) (node (lf 3457321) (lf 8560235097389424853030) (lf 3457321) (lf 3457321))) (node (node (lf 10330428900450345582600) (lf 1134986279256686608) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 35738222026805) (lf 963875880890449984) (lf 35738222026805) (lf 35738222026805)) (node (lf 16577798375) (lf 8560117987306438590472) (lf 16577798375) (lf 16577798375)) (node (lf 3539291) (lf 1062970465587003452) (lf 3539291) (lf 3539291))) (node (node (lf 4362346525) (lf 117653516222488) (lf 4362346525) (lf 4362346525)) (node (lf 47834058006599) (lf 860278797688422412) (lf 47834058006599) (lf 47834058006599)) (node (lf 1657395039200706664) (lf 8707691942095406694412) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 107213926793240)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13087146008) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6778363941) (lf 783712102706954268) (lf 6778363941) (lf 6778363941)) (node (lf 1477220814650114056) (lf 81370236289044) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 7986896951) (lf 8560280119092047478796) (lf 7986896951) (lf 7986896951))) (node (node (lf 13624270987) (lf 864793393975787578) (lf 13624270987) (lf 13624270987)) (node (lf 130303739125901) (lf 1135001672419442732) (lf 130303739125901) (lf 130303739125901)) (node (lf 51132995510293) (lf 107764957872188) (lf 51132995510293) (lf 51132995510293)) (node (lf 8658067569) (lf 882806686598234148) (lf 8658067569) (lf 8658067569))) (node (node (lf 10134659219) (lf 927820693310210064) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957927) (lf 864791189114060854) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777825) (lf 666607515668217864) (lf 1777825) (lf 1777825)) (node (lf 3375425) (lf 8707746006181656166450) (lf 3375425) (lf 3375425))) (node (node (lf 33537050976269) (lf 94565516541976) (lf 33537050976269) (lf 33537050976269)) (node (lf 95507501207548606221221916) (lf 138546787516488) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15906726091) (lf 8560199052099731406856) (lf 15906726091) (lf 15906726091)) (node (lf 3506545) (lf 8117477228414757322822) (lf 3506545) (lf 3506545)))) (node (node (node (lf 872488965) (lf 107212853379100) (lf 872488965) (lf 872488965)) (node (lf 8486322024707295297670) (lf 9297996768450533867548) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053962173398212802) (lf 6375833636) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1908921) (lf 972875385979420692) (lf 1908921) (lf 1908921))) (node (node (lf 81000834017453136196747268) (lf 927848738507571264) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12953444525) (lf 837765193840148526) (lf 12953444525) (lf 12953444525)) (node (lf 1108004270018969750) (lf 909834883244310596) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3457297) (lf 1062957271447273508) (lf 3457297) (lf 3457297))) (node (node (lf 83418980840614172431630340) (lf 783705505100316688) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772813337) (lf 7600923351756606799930) (lf 31339772813337) (lf 31339772813337)) (node (lf 1892547) (lf 118756382900232) (lf 1892547) (lf 1892547)) (node (lf 3293511) (lf 7748524324844804292664) (lf 3293511) (lf 3293511))) (node (node (lf 990879889489084564) (lf 981884780365135896) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 96718788228421268288241696) (lf 113257214541902) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 110016824881924623630434348) (lf 972858892767887372) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 107215269134371) (lf 8707854110164899299410) (lf 107215269134371) (lf 107215269134371)))) (node (node (node (lf 882786900221427845) (lf 107213927120940) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 32438613270539) (lf 981870486714155036) (lf 32438613270539) (lf 32438613270539)) (node (lf 12322920488879339946054) (lf 860288695038050342) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16846119099) (lf 8707745989688981749780) (lf 16846119099) (lf 16846119099))) (node (node (lf 3154255887) (lf 113262784528460) (lf 3154255887) (lf 3154255887)) (node (lf 92487031319405306755432466) (lf 6863008549512073887796) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 138003542139035) (lf 1044946171204460618) (lf 138003542139035) (lf 138003542139035)) (node (lf 3522845) (lf 8560090982201348735014) (lf 3522845) (lf 3522845))) (node (node (lf 12282159251) (lf 864770298393133072) (lf 12282159251) (lf 12282159251)) (node (lf 33539064422427) (lf 105558754033728) (lf 33539064422427) (lf 33539064422427)) (node (lf 15906709733) (lf 8560054936911655288840) (lf 15906709733) (lf 15906709733)) (node (lf 3539279) (lf 990899676335603772) (lf 3539279) (lf 3539279))) (node (node (lf 1319063) (lf 119852807815192) (lf 1319063) (lf 1319063)) (node (lf 55531042054213) (lf 828737104602660872) (lf 55531042054213) (lf 55531042054213)) (node (lf 7449731119) (lf 6789167508031340363788) (lf 7449731119) (lf 7449731119)) (lf 107212048007184))) (node (node (node (lf 4899151881) (lf 95668451278894) (lf 4899151881) (lf 4899151881)) (node (lf 8633913991695749628042) (lf 6863008545114027376684) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 47834460741651) (lf 1044940128319766570) (lf 47834460741651) (lf 47834460741651)) (node (lf 139105000063196) (lf 828753594659684388) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 1224996691971784716) (lf 13087146068) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 33538661834773) (lf 98961684234292) (lf 33538661834773) (lf 33538661834773)) (node (lf 68725718556749) (lf 630578717038575624) (lf 68725718556749) (lf 68725718556749)) (node (lf 3391789) (lf 828755793951522858) (lf 3391789) (lf 3391789))) (node (node (lf 3959644179) (lf 774704900767711256) (lf 3959644179) (lf 3959644179)) (node (lf 33539064504365) (lf 5637767240) (lf 33539064504365) (lf 33539064504365)) (node (lf 16040911015) (lf 118756383096840) (lf 16040911015) (lf 16040911015)) (node (lf 3318163) (lf 972886384317087812) (lf 3318163) (lf 3318163))) (node (node (lf 10805813393) (lf 138546787516440) (lf 10805813393) (lf 10805813393)) (node (lf 98531217821735768226848834) (lf 860288693293219852) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7718199347) (lf 1044912086343712780) (lf 7718199347) (lf 7718199347)) (lf 107214463729688)))) (node (node (node (node (lf 1335429) (lf 810737553593761820) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 810733699665920028) (lf 1368103) (lf 1368103)) (node (lf 50033081294923) (lf 945837291984273428) (lf 50033081294923) (lf 50033081294923)) (node (lf 2023639) (lf 801722100888141844) (lf 2023639) (lf 2023639))) (node (node (lf 7453250302387237781643) (lf 927843788759089210) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11142112669538808283150) (lf 927836086876094508) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12617996332616565440534) (lf 111063492804668) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 3187075) (lf 1062950674377408548) (lf 3187075) (lf 3187075))) (node (node (lf 12013723795) (lf 79172353589264) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 100060658991158) (lf 135802102669479) (lf 135802102669479)) (node (lf 942181) (lf 972858892499451912) (lf 942181) (lf 942181)) (node (lf 3506497) (lf 909828284765143096) (lf 3506497) (lf 3506497))) (node (node (lf 85837127537679366701088780) (lf 819754091852234776) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 532543) (lf 113257214492748) (lf 532543) (lf 532543)) (node (lf 16846250187) (lf 8560235080896750436360) (lf 16846250187) (lf 16846250187)) (node (lf 3187075) (lf 1044953874094161990) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409392645) (lf 810742501865848876) (lf 1409392645) (lf 1409392645)) (node (lf 3825524745) (lf 864776895999770652) (lf 3825524745) (lf 3825524745)) (node (lf 51132458688581) (lf 115461539381284) (lf 51132458688581) (lf 51132458688581)) (node (lf 2056315) (lf 7748461254658811691028) (lf 2056315) (lf 2056315))) (node (node (lf 95117487743109) (lf 105564055928896) (lf 95117487743109) (lf 95117487743109)) (node (lf 105564794618000) (lf 95662612480046) (lf 105564794618000) (lf 105564794618000)) (node (lf 51133398278219) (lf 1044942878508122180) (lf 51133398278219) (lf 51133398278219)) (node (lf 3277077) (lf 118761349333028) (lf 3277077) (lf 3277077))) (node (node (lf 810733704834072708) (lf 810727102596153360) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4362543157) (lf 963872580610621498) (lf 4362543157) (lf 4362543157)) (node (lf 1925283) (lf 6272640657369000624136) (lf 1925283) (lf 1925283)) (node (lf 3457353) (lf 8707773031077955321912) (lf 3457353) (lf 3457353))) (node (node (lf 270363) (lf 102259413696536) (lf 270363) (lf 270363)) (node (lf 106115624272032) (lf 117655261069396) (lf 106115624272032) (lf 106115624272032)) (node (lf 139104127590573) (lf 765688905285795852) (lf 139104127590573) (lf 139104127590573)) (lf 878287698908119056))) (node (node (node (lf 10134560903) (lf 107213927350316) (lf 10134560903) (lf 10134560903)) (node (lf 90067113590792198824411146) (lf 981870486714220572) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893198023) (lf 909832139229970470) (lf 13893198023) (lf 13893198023)) (node (lf 70926889492541) (lf 8117459186528457113620) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 9731956871) (lf 10939662412) (lf 9731956871) (lf 9731956871)) (node (lf 133603213615283) (lf 819754093865517108) (lf 133603213615283) (lf 133603213615283)) (node (lf 1126020867820241098) (lf 990907373118521426) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3522847) (lf 8117396146029278461990) (lf 3522847) (lf 3522847))) (node (node (lf 14429905047) (lf 79169938063376) (lf 14429905047) (lf 14429905047)) (node (lf 138001260109995) (lf 1135012667535753280) (lf 138001260109995) (lf 138001260109995)) (node (lf 15906676933) (lf 8560090965708674318344) (lf 15906676933) (lf 15906676933)) (node (lf 3342675) (lf 1044943972181000252) (lf 3342675) (lf 3342675))) (node (node (lf 1269903) (lf 5637767192) (lf 1269903) (lf 1269903)) (node (lf 97926681115941660810297348) (lf 118756383383560) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911023) (lf 7231925394598193938444) (lf 16040911023) (lf 16040911023)) (lf 963877532305375248))) (node (node (node (lf 9195012228) (lf 107214463893556) (lf 9195012228) (lf 9195012228)) (node (lf 59926403964965) (lf 819749697698054188) (lf 59926403964965) (lf 59926403964965)) (node (lf 102158438020456222141603906) (lf 118759201955890) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1056863) (lf 118758396182564) (lf 1056863) (lf 1056863))) (node (node (lf 1187983) (lf 119857707090010) (lf 1187983) (lf 1187983)) (node (lf 31339638464533) (lf 981883680853688372) (lf 31339638464533) (lf 31339638464533)) (node (lf 12839352759550854397980) (lf 630578718649188360) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 3440943) (lf 1044928579018129450) (lf 3440943) (lf 3440943))) (node (node (lf 12550643867) (lf 85766739034136) (lf 12550643867) (lf 12550643867)) (node (lf 68723570860077) (lf 138546787221576) (lf 68723570860077) (lf 68723570860077)) (node (lf 9076870068535266164902) (lf 7453367386077380771848) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211625) (lf 7748542345840383574084) (lf 3211625) (lf 3211625))) (node (node (lf 1319057) (lf 7084324429206577840156) (lf 1319057) (lf 1319057)) (node (lf 98531217821735768159698950) (lf 909804096918732812) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990835) (lf 972885281047347212) (lf 1990835) (lf 1990835)) (lf 105564055535640)))) (node (node (node (node (lf 1335431) (lf 864780749122306076) (lf 1335431) (lf 1335431)) (node (lf 56628540203047) (lf 9297969746852769595420) (lf 56628540203047) (lf 56628540203047)) (node (lf 50033081278475) (lf 1044916484390510612) (lf 50033081278475) (lf 50033081278475)) (node (lf 16577781975) (lf 945837291111481364) (lf 16577781975) (lf 16577781975))) (node (node (lf 42333143965709) (lf 981886984287633466) (lf 42333143965709) (lf 42333143965709)) (node (lf 11745452199) (lf 1135001672419541036) (lf 11745452199) (lf 11745452199)) (node (lf 119311441748119) (lf 14496292924) (lf 119311441748119) (lf 119311441748119)) (node (lf 3318163) (lf 127550328635428) (lf 3318163) (lf 3318163))) (node (node (lf 14161436819) (lf 7084252365015470014480) (lf 14161436819) (lf 14161436819)) (node (lf 7010591510958326464662) (lf 100061195894838) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 106994141370981130044981282) (lf 747672307484622856) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195205) (lf 7305793459875714990136) (lf 3195205) (lf 3195205))) (node (node (lf 121506572230805) (lf 98961684070424) (lf 121506572230805) (lf 121506572230805)) (node (lf 1581247) (lf 7516880972) (lf 1581247) (lf 1581247)) (node (lf 62129722712141) (lf 1062968268442927112) (lf 62129722712141) (lf 62129722712141)) (node (lf 3473789) (lf 8707908146763358076998) (lf 3473789) (lf 3473789)))) (node (node (node (lf 4630683653) (lf 878307491996762156) (lf 4630683653) (lf 4630683653)) (node (lf 7046897701) (lf 927827290380369948) (lf 7046897701) (lf 7046897701)) (node (lf 51132458688525) (lf 120959097602084) (lf 51132458688525) (lf 51132458688525)) (node (lf 8255135803) (lf 118757188403220) (lf 8255135803) (lf 8255135803))) (node (node (lf 702640716170477700) (lf 13086851144) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12886327440) (lf 927837185985052718) (lf 12886327440) (lf 12886327440)) (node (lf 104576584825608357357961290) (lf 990900776048754758) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3408153) (lf 1044956066809085988) (lf 3408153) (lf 3408153))) (node (node (lf 810733704834072708) (lf 9297969740255699828752) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 106115288719541) (lf 102262098264122) (lf 106115288719541) (lf 106115288719541)) (node (lf 8929278100447367282850) (lf 7231871349203642138632) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244363) (lf 1044953873154637880) (lf 3244363) (lf 3244363))) (node (node (lf 221207) (lf 105557948629016) (lf 221207) (lf 221207)) (node (lf 614467) (lf 105014501302310) (lf 614467) (lf 614467)) (node (lf 138554371817644) (lf 909804095509135372) (lf 138554371817644) (lf 138554371817644)) (lf 810737552788455440))) (node (node (node (lf 13355835527) (lf 837765199141748782) (lf 13355835527) (lf 13355835527)) (node (lf 102816082665643) (lf 783720898799976492) (lf 102816082665643) (lf 102816082665643)) (node (lf 13893165199) (lf 990896932522786854) (lf 13893165199) (lf 13893165199)) (node (lf 14020102025499227422780) (lf 8117513229723985657876) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 13892706443) (lf 981897981551394894) (lf 13892706443) (lf 13892706443)) (node (lf 8929043885775664726162) (lf 837768492375031860) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1126020317460381850) (lf 127557845901416) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3309861) (lf 1044926379994873894) (lf 3309861) (lf 3309861))) (node (node (lf 10330320810210796666888) (lf 79170474967056) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1126004372998078634) (lf 963875879145603136) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7986815079) (lf 7305739390291907379208) (lf 7986815079) (lf 7986815079)) (node (lf 3424599) (lf 1044950569250865212) (lf 3424599) (lf 3424599))) (node (node (lf 1564815) (lf 138546787221528) (lf 1564815) (lf 1564815)) (node (lf 125357547602052) (lf 1062924286098661384) (lf 125357547602052) (lf 125357547602052)) (node (lf 13577380161132323242088) (lf 7453313345080875483148) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 1135014318145765392))) (node (node (node (lf 2885787659) (lf 98966986162228) (lf 2885787659) (lf 2885787659)) (node (lf 33538124849165) (lf 864785691287486508) (lf 33538124849165) (lf 33538124849165)) (node (lf 120410953375891) (lf 101161445589048) (lf 120410953375891) (lf 120410953375891)) (node (lf 909407) (lf 828755793682972708) (lf 909407) (lf 909407))) (node (node (lf 10805715085) (lf 774698303697911824) (lf 10805715085) (lf 10805715085)) (node (lf 12148170901) (lf 98963563380788) (lf 12148170901) (lf 12148170901)) (node (lf 139103053766813) (lf 972854494452875272) (lf 139103053766813) (lf 139103053766813)) (node (lf 3162419) (lf 8707773023381373927466) (lf 3162419) (lf 3162419))) (node (node (lf 12550627467) (lf 85769423388696) (lf 12550627467) (lf 12550627467)) (node (lf 68723839311925) (lf 117653516222536) (lf 68723839311925) (lf 68723839311925)) (node (lf 13282160193960349040712) (lf 8560172030501967134728) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3309933) (lf 8707773037675025088580) (lf 3309933) (lf 3309933))) (node (node (lf 319523) (lf 774704903452196892) (lf 319523) (lf 319523)) (node (lf 963883583311200390) (lf 990868890211549196) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16846315699) (lf 7453376395475658784780) (lf 16846315699) (lf 16846315699)) (lf 13086851096))))) (node (node (node (node (node (lf 155653) (lf 117660831105048) (lf 155653) (lf 155653)) (node (lf 1466531) (lf 6641611578635998052380) (lf 1466531) (lf 1466531)) (node (lf 57729259986953) (lf 860278798225293332) (lf 57729259986953) (lf 57729259986953)) (node (lf 2072757) (lf 8707773006888699510796) (lf 2072757) (lf 2072757))) (node (node (lf 11476770955) (lf 100066497495094) (lf 11476770955) (lf 11476770955)) (node (lf 11068532865973856010252) (lf 927836086473392172) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 51132995625029) (lf 118759604609080) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023663) (lf 97860561813540) (lf 2023663) (lf 2023663))) (node (node (lf 3422724115) (lf 864770297587499024) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407855654) (lf 837769591886659638) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778319) (lf 6124985639985762959368) (lf 778319) (lf 778319)) (node (lf 3359035) (lf 1044932977064640562) (lf 3359035) (lf 3359035))) (node (node (lf 15944730714125) (lf 94562832187416) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570810925) (lf 117655261069384) (lf 68723570810925) (lf 68723570810925)) (node (lf 7181262891) (lf 8707754990291166740488) (lf 7181262891) (lf 7181262891)) (node (lf 3441009) (lf 8560280149878373056580) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1335443) (lf 85767007526940) (lf 1335443) (lf 1335443)) (node (lf 1035927981531652258) (lf 837755297430192156) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 99740291233317385788735498) (lf 105015708942372) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023609) (lf 6789149498030877360148) (lf 2023609) (lf 2023609))) (node (node (lf 81000833945388945089052676) (lf 107215269199936) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 96218744414351) (lf 810743595539005486) (lf 96218744414351) (lf 96218744414351)) (node (lf 1108004270019068102) (lf 129755190755388) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3375377) (lf 118760409694244) (lf 3375377) (lf 3375377))) (node (node (lf 46732801187861) (lf 774698305845559312) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515577) (lf 1135007169977679926) (lf 1515577) (lf 1515577)) (node (lf 1876131) (lf 882780298319003656) (lf 1876131) (lf 1876131)) (node (lf 3162439) (lf 8560172056890246201400) (lf 3162439) (lf 3162439))) (node (node (lf 121506572181645) (lf 100060390408216) (lf 121506572181645) (lf 121506572181645)) (node (lf 35738222010401) (lf 1135026961187029068) (lf 35738222010401) (lf 35738222010401)) (node (lf 68726792233005) (lf 6124985642184786214924) (lf 68726792233005) (lf 68726792233005)) (node (lf 3441023) (lf 8707908148962381332554) (lf 3441023) (lf 3441023)))) (node (node (node (lf 10000375941) (lf 927836092177694764) (lf 10000375941) (lf 10000375941)) (node (lf 1333122668064702472) (lf 1134992876326420508) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 59929625468941) (lf 860280998456541222) (lf 59929625468941) (lf 59929625468941)) (node (lf 16846315707) (lf 972885281584218132) (lf 16846315707) (lf 16846315707))) (node (node (lf 1171471) (lf 119859854393416) (lf 1171471) (lf 1171471)) (node (lf 63225878470707) (lf 981880382318870574) (lf 63225878470707) (lf 63225878470707)) (node (lf 121510733439131) (lf 118760812568650) (lf 121510733439131) (lf 121510733439131)) (node (lf 3391773) (lf 8560054953404329705510) (lf 3391773) (lf 3391773))) (node (node (lf 3691175955) (lf 837748700628860944) (lf 3691175955) (lf 3691175955)) (node (lf 1531963) (lf 105560633049152) (lf 1531963) (lf 1531963)) (node (lf 7315693637) (lf 8707610875103090622472) (lf 7315693637) (lf 7315693637)) (node (lf 3408207) (lf 891820483057057852) (lf 3408207) (lf 3408207))) (node (node (lf 778255) (lf 5100863512) (lf 778255) (lf 778255)) (node (lf 1728707) (lf 860278797419986952) (lf 1728707) (lf 1728707)) (node (lf 7584211047) (lf 6789149493632830849036) (lf 7584211047) (lf 7584211047)) (lf 878307490117713936))) (node (node (node (lf 1677860873) (lf 95668451049518) (lf 1677860873) (lf 1677860873)) (node (lf 8633913991695816810658) (lf 810742496564248620) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1728595) (lf 882798991828877354) (lf 1728595) (lf 1728595)) (node (lf 16980599005) (lf 8707854076080038838292) (lf 16980599005) (lf 16980599005))) (node (node (lf 10035172900632860393480) (lf 7516880931) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 31339638579237) (lf 864790092018352180) (lf 31339638579237) (lf 31339638579237)) (node (lf 68725718605901) (lf 1062970465587028060) (lf 68725718605901) (lf 68725718605901)) (node (lf 3162411) (lf 1044953871946678310) (lf 3162411) (lf 3162411))) (node (node (lf 1269787) (lf 927820693713305616) (lf 1269787) (lf 1269787)) (node (lf 35738222026797) (lf 981890279399964736) (lf 35738222026797) (lf 35738222026797)) (node (lf 15638257863) (lf 8707691939896383438856) (lf 15638257863) (lf 15638257863)) (node (lf 3178845) (lf 1062977062656868412) (lf 3178845) (lf 3178845))) (node (node (lf 2214797329) (lf 119852807913496) (lf 2214797329) (lf 2214797329)) (node (lf 56630151028807) (lf 747674510333100044) (lf 56630151028807) (lf 56630151028807)) (node (lf 1990771) (lf 882782497342455820) (lf 1990771) (lf 1990771)) (lf 95668450738200)))) (node (node (node (node (lf 1106053) (lf 774708756574732316) (lf 1106053) (lf 1106053)) (node (lf 3557072901) (lf 6715425576528734748700) (lf 3557072901) (lf 3557072901)) (node (lf 1477237857281687560) (lf 882786897200971796) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 7986798647) (lf 8707854071681992327180) (lf 7986798647) (lf 7986798647))) (node (node (lf 11476885643) (lf 878307492936286266) (lf 11476885643) (lf 11476885643)) (node (lf 15906218125) (lf 927836086473424940) (lf 15906218125) (lf 15906218125)) (node (lf 1531274456545771588) (lf 107758515421244) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 8658067521) (lf 118759604289572) (lf 8658067521) (lf 8658067521))) (node (node (lf 10403094675) (lf 79170474541072) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957911) (lf 864791189650931766) (lf 101717107957911) (lf 101717107957911)) (node (lf 14765719712) (lf 7231790284410349322248) (lf 14765719712) (lf 14765719712)) (node (lf 3408193) (lf 972892980178993202) (lf 3408193) (lf 3408193))) (node (node (lf 51129237020685) (lf 1135001672419213336) (lf 51129237020685) (lf 51129237020685)) (node (lf 95509714816837451367415836) (lf 113255335444556) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15906726059) (lf 8707773004689676255240) (lf 15906726059) (lf 15906726059)) (node (lf 3539313) (lf 8707773038774536716358) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1409359877) (lf 963877533110681628) (lf 1409359877) (lf 1409359877)) (node (lf 3825524773) (lf 864776895194464284) (lf 3825524773) (lf 3825524773)) (node (lf 981897982089117834) (lf 107764957872164) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1777849) (lf 8560090972305744085012) (lf 1777849) (lf 1777849))) (node (node (lf 81000834017453136398098436) (lf 107215269298240) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 11745468561) (lf 864786790799114286) (lf 11745468561) (lf 11745468561)) (node (lf 1108003719927611542) (lf 118760410701892) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3490065) (lf 1044943972181000228) (lf 3490065) (lf 3490065))) (node (node (lf 83418980840616371454885892) (lf 783705505637187600) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4362543159) (lf 864793388674187322) (lf 4362543159) (lf 4362543159)) (node (lf 1892515) (lf 990866690986508296) (lf 1892515) (lf 1892515)) (node (lf 3342663) (lf 972886383511781432) (lf 3342663) (lf 3342663))) (node (node (lf 990879889489084556) (lf 100063074762776) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11806492703664705601568) (lf 8043744299713359953998) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 110016824868412175078228012) (lf 8117234002149041668108) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 13086818339) (lf 8707908158857985982556) (lf 13086818339) (lf 13086818339)))) (node (node (node (lf 4764803079) (lf 963877534184423468) (lf 4764803079) (lf 4764803079)) (node (lf 58827831877675) (lf 85769423781916) (lf 58827831877675) (lf 58827831877675)) (node (lf 12322848423038629232654) (lf 105014501015590) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 9298289549712696230074) (lf 7453376399873705295892) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5301739535) (lf 13086916684) (lf 5301739535) (lf 5301739535)) (node (lf 102816619602099) (lf 7084369478396991160372) (lf 102816619602099) (lf 102816619602099)) (node (lf 138003407855819) (lf 1062960569982378058) (lf 138003407855819) (lf 138003407855819)) (node (lf 3440927) (lf 828753594928267302) (lf 3440927) (lf 3440927))) (node (node (lf 14429642899) (lf 864770298930003984) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550665754) (lf 963875879145537600) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1908965) (lf 8707628889501600137224) (lf 1908965) (lf 1908965)) (node (lf 3162451) (lf 1044942872669356092) (lf 3162451) (lf 3162451))) (node (node (lf 1319055) (lf 7516782616) (lf 1319055) (lf 1319055)) (node (lf 55531042086981) (lf 74773166522376) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040943823) (lf 765688906493804556) (lf 16040943823) (lf 16040943823)) (lf 927848735286345744))) (node (node (node (lf 79174032212100) (lf 1135002774548742190) (lf 79174032212100) (lf 79174032212100)) (node (lf 1417261) (lf 7084369473998944649260) (lf 1417261) (lf 1417261)) (node (lf 63228026200147) (lf 105015306321970) (lf 63228026200147) (lf 63228026200147)) (node (lf 1056891) (lf 91263491948580) (lf 1056891) (lf 1056891))) (node (node (lf 1224996691971784712) (lf 138551552344148) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 29140480991253) (lf 98963563282484) (lf 29140480991253) (lf 29140480991253)) (node (lf 51132995575837) (lf 6124949611188743929864) (lf 51132995575837) (lf 51132995575837)) (node (lf 3506477) (lf 972878685990748202) (lf 3506477) (lf 3506477))) (node (node (lf 6107389979) (lf 819740897712504856) (lf 6107389979) (lf 6107389979)) (node (lf 33539064504349) (lf 117653516157000) (lf 33539064504349) (lf 33539064504349)) (node (lf 16577781959) (lf 990866690986704904) (lf 16577781959) (lf 16577781959)) (node (lf 3514795) (lf 8117459212916736180292) (lf 3514795) (lf 3514795))) (node (node (lf 12953329821) (lf 6420241642551826022428) (lf 12953329821) (lf 12953329821)) (node (lf 98530627489893313900199942) (lf 105012756185100) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2023667) (lf 1062926485121630220) (lf 2023667) (lf 2023667)) (lf 100066497314840)))) (node (node (node (node (lf 1597573) (lf 878300893853155356) (lf 1597573) (lf 1597573)) (node (lf 3691372583) (lf 810733699934355484) (lf 3691372583) (lf 3691372583)) (node (lf 58829174317131) (lf 118760074805268) (lf 58829174317131) (lf 58829174317131)) (node (lf 2023607) (lf 828743699055018004) (lf 2023607) (lf 2023607))) (node (node (lf 1155085) (lf 927848738104918074) (lf 1155085) (lf 1155085)) (node (lf 11142328850567594852390) (lf 8043708252224643252268) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12618104422856248573974) (lf 111057050353724) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3219847) (lf 107756703416356) (lf 3219847) (lf 3219847))) (node (node (lf 14161207443) (lf 1134986279256260624) (lf 14161207443) (lf 14161207443)) (node (lf 100617327796375) (lf 100063074910262) (lf 100617327796375) (lf 100617327796375)) (node (lf 876647) (lf 8117233999950018412552) (lf 876647) (lf 876647)) (node (lf 3522881) (lf 118759604322360) (lf 3522881) (lf 3522881))) (node (node (lf 85837127663781805736280084) (lf 864790088797028376) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516155) (lf 1135020364117164108) (lf 516155) (lf 516155)) (node (lf 16846250155) (lf 8707809033486695284744) (lf 16846250155) (lf 16846250155)) (node (lf 3375485) (lf 1062968272603676742) (lf 3375485) (lf 3375485)))) (node (node (node (lf 2483134469) (lf 878300894926897196) (lf 2483134469) (lf 2483134469)) (node (lf 7046897703) (lf 864776897878818844) (lf 7046897703) (lf 7046897703)) (node (lf 59928551710789) (lf 115455096930340) (lf 59928551710789) (lf 59928551710789)) (node (lf 8389615707) (lf 972878684514353172) (lf 8389615707) (lf 8389615707))) (node (node (lf 95118293082253) (lf 107215269527616) (lf 95118293082253) (lf 95118293082253)) (node (lf 12886327468) (lf 95663149350958) (lf 12886327468) (lf 12886327468)) (node (lf 67626206978123) (lf 1044942872669577284) (lf 67626206978123) (lf 67626206978123)) (node (lf 3293461) (lf 990907372917112868) (lf 3293461) (lf 3293461))) (node (node (lf 85771907383428) (lf 810727102864588816) (lf 85771907383428) (lf 85771907383428)) (node (lf 35737953542169) (lf 102262098165818) (lf 35737953542169) (lf 35737953542169)) (node (lf 1990851) (lf 6567788562548890320904) (lf 1990851) (lf 1990851)) (node (lf 3539273) (lf 972892980581646392) (lf 3539273) (lf 3539273))) (node (node (lf 270359) (lf 102259682131992) (lf 270359) (lf 270359)) (node (lf 1597507) (lf 1135024762163740756) (lf 1597507) (lf 1597507)) (node (lf 138554371817700) (lf 828739301008506892) (lf 138554371817700) (lf 138554371817700)) (lf 774708755769425936))) (node (node (node (lf 11208302727) (lf 1135014320024813612) (lf 11208302727) (lf 11208302727)) (node (lf 90068884478223274941366282) (lf 85769423847452) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714443) (lf 945860936248999974) (lf 16040714443) (lf 16040714443)) (node (lf 68726792364093) (lf 8560181044298291658772) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 11745239183) (lf 13087146060) (lf 11745239183) (lf 11745239183)) (node (lf 102816619585683) (lf 7084387492795500675124) (lf 102816619585683) (lf 102816619585683)) (node (lf 990912328639266970) (lf 1062964968028889170) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3178789) (lf 8560118003799113007142) (lf 3178789) (lf 3178789))) (node (node (lf 963870385950048390) (lf 79170474934288) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 138001260109979) (lf 927847081992372288) (lf 138001260109979) (lf 138001260109979)) (node (lf 1876165) (lf 8707664918298619166728) (lf 1876165) (lf 1876165)) (node (lf 3391829) (lf 990902974870536252) (lf 3391829) (lf 3391829))) (node (node (lf 1564827) (lf 117653516156952) (lf 1564827) (lf 1564827)) (node (lf 97926681115943859833552900) (lf 990866691188293640) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040714415) (lf 828739301277106188) (lf 16040714415) (lf 16040714415)) (lf 981891930814890000))) (node (node (node (lf 9664798854) (lf 98966985867316) (lf 9664798854) (lf 9664798854)) (node (lf 33538124898317) (lf 7084387488397454164012) (lf 33538124898317) (lf 33538124898317)) (node (lf 102157552558725185994768402) (lf 990889780932476978) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1007727) (lf 990883183660941348) (lf 1007727) (lf 1007727))) (node (node (lf 9731940489) (lf 119859854573658) (lf 9731940489) (lf 9731940489)) (node (lf 33538661720085) (lf 98963563315252) (lf 33538661720085) (lf 33538661720085)) (node (lf 12839492372788972978204) (lf 7231754255613330292744) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 3457327) (lf 1062942977796046890) (lf 3457327) (lf 3457327))) (node (node (lf 14698127515) (lf 85767007469592) (lf 14698127515) (lf 14698127515)) (node (lf 68723570860061) (lf 113255335444552) (lf 68723570860061) (lf 68723570860061)) (node (lf 1908841) (lf 7748515291257270468616) (lf 1908841) (lf 1908841)) (node (lf 3178861) (lf 972888583340376132) (lf 3178861) (lf 3178861))) (node (node (lf 1581217) (lf 774704902646890524) (lf 1581217) (lf 1581217)) (node (lf 118211393151111) (lf 945832893937762316) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577880275) (lf 8117450174931155845132) (lf 16577880275) (lf 16577880275)) (lf 107215269134360)))) (node (node (node (node (lf 1597575) (lf 864776894858919964) (lf 1597575) (lf 1597575)) (node (lf 100617059360903) (lf 6863008536317934354460) (lf 100617059360903) (lf 100617059360903)) (node (lf 99740291233317385855918146) (lf 1062930883168428052) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16577781943) (lf 118757188206612) (lf 16577781943) (lf 16577781943))) (node (node (lf 42334217707533) (lf 102265521045562) (lf 42334217707533) (lf 42334217707533)) (node (lf 11745452175) (lf 963864885774172204) (lf 11745452175) (lf 11745452175)) (node (lf 135804250415303) (lf 120959097602108) (lf 135804250415303) (lf 135804250415303)) (node (lf 3178765) (lf 129749620326436) (lf 3178765) (lf 3178765))) (node (node (lf 1220629) (lf 702640711539064848) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 100063074943030) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1892581) (lf 765686706262540296) (lf 1892581) (lf 1892581)) (node (lf 3227973) (lf 7453367412465659838520) (lf 3227973) (lf 3227973))) (node (node (lf 121506572230797) (lf 98963563118616) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564859) (lf 138546787287116) (lf 1564859) (lf 1564859)) (node (lf 62129722662989) (lf 8560280116893024223240) (lf 62129722662989) (lf 62129722662989)) (node (lf 3506557) (lf 1044953874362597450) (lf 3506557) (lf 3506557)))) (node (node (node (lf 4630814725) (lf 94568939323436) (lf 4630814725) (lf 4630814725)) (node (lf 7046733833) (lf 85767544700956) (lf 7046733833) (lf 7046733833)) (node (lf 59928551710733) (lf 120952655151140) (lf 59928551710733) (lf 59928551710733)) (node (lf 16980599027) (lf 1044916484390223892) (lf 16980599027) (lf 16980599027))) (node (node (lf 774698310208405636) (lf 113262784528456) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12886311056) (lf 95663149383726) (lf 12886311056) (lf 12886311056)) (node (lf 104576584825608357357961242) (lf 1044943978019749958) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3424537) (lf 1062970465587003428) (lf 3424537) (lf 3424537))) (node (node (lf 98966516703364) (lf 7084369458605781860368) (lf 98966516703364) (lf 98966516703364)) (node (lf 12416639157) (lf 1135009369000935482) (lf 12416639157) (lf 12416639157)) (node (lf 1876069) (lf 7453232278088559411208) (lf 1876069) (lf 1876069)) (node (lf 3260747) (lf 1062968271664152632) (lf 3260747) (lf 3260747))) (node (node (lf 221199) (lf 105558217064472) (lf 221199) (lf 221199)) (node (lf 680003) (lf 630578720997998600) (lf 680003) (lf 680003)) (node (lf 1135037413930598572) (lf 118756651335692) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 878300893047848976))) (node (node (node (lf 11208417415) (lf 864786796906020910) (lf 11208417415) (lf 11208417415)) (node (lf 96218878664843) (lf 783720900679024684) (lf 96218878664843) (lf 96218878664843)) (node (lf 16040714383) (lf 1044940128051331110) (lf 16040714383) (lf 16040714383)) (node (lf 114852675792889672121417788) (lf 8560235087493820203028) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 11745222791) (lf 113262784806990) (lf 11745222791) (lf 11745222791)) (node (lf 8929061900174174208146) (lf 9297996781644673400884) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1810525) (lf 127557845188703) (lf 1810525) (lf 1810525)) (node (lf 3326245) (lf 1062940778772791334) (lf 3326245) (lf 3326245))) (node (node (lf 10330428900450345598996) (lf 963849490866470928) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1126004372998078618) (lf 981890277923520576) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7047274567) (lf 7748461248061741924360) (lf 7047274567) (lf 7047274567)) (node (lf 3359067) (lf 127557845188668) (lf 3359067) (lf 3359067))) (node (node (lf 855771900466610318) (lf 113255335444504) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 125357547602052) (lf 666609717040283660) (lf 125357547602052) (lf 125357547602052)) (node (lf 1657386792662171752) (lf 972878683977482252) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 89620666875928))) (node (node (node (lf 5033271307) (lf 1135014320561684532) (lf 5033271307) (lf 5033271307)) (node (lf 59927477723173) (lf 864785691555921964) (lf 59927477723173) (lf 59927477723173)) (node (lf 1089990970954113218) (lf 882810542673657912) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 115457138689183988937637950) (lf 93462515236900) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1187981) (lf 783705503086870544) (lf 1187981) (lf 1187981)) (node (lf 12416622741) (lf 1135006070466052148) (lf 12416622741) (lf 12416622741)) (node (lf 16980353181) (lf 8117197971152999383048) (lf 16980353181) (lf 16980353181)) (node (lf 3277107) (lf 8707908131370195288106) (lf 3277107) (lf 3277107))) (node (node (lf 14698111115) (lf 1134992876326060056) (lf 14698111115) (lf 14698111115)) (node (lf 35738221912093) (lf 119852807913544) (lf 35738221912093) (lf 35738221912093)) (node (lf 15638249700) (lf 8707745983091911983112) (lf 15638249700) (lf 15638249700)) (node (lf 3342701) (lf 8117513256112264724548) (lf 3342701) (lf 3342701))) (node (node (lf 352291) (lf 7895981168451274506268) (lf 352291) (lf 352291)) (node (lf 1035941177349128326) (lf 1044912086343999500) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16309182643) (lf 8560181039900245147660) (lf 16309182643) (lf 16309182643)) (lf 113260637044760))))) (node (node (node (node (node (lf 90119) (lf 119859854393368) (lf 90119) (lf 90119)) (node (lf 3557138469) (lf 7084333436405832597532) (lf 3557138469) (lf 3557138469)) (node (lf 57729259970569) (lf 747678908379611156) (lf 57729259970569) (lf 57729259970569)) (node (lf 1876149) (lf 1044953870201847820) (lf 1876149) (lf 1876149))) (node (node (lf 13624254603) (lf 107214598209590) (lf 13624254603) (lf 13624254603)) (node (lf 11611234445) (lf 94563637723180) (lf 11611234445) (lf 11611234445)) (node (lf 51132995624981) (lf 990893079467360312) (lf 51132995624981) (lf 51132995624981)) (node (lf 1958079) (lf 118759201587236) (lf 1958079) (lf 1958079))) (node (node (lf 5570207763) (lf 79169669234704) (lf 5570207763) (lf 5570207763)) (node (lf 93696104730989123407855638) (lf 9297996782744185028662) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810649) (lf 6567707497755597504520) (lf 1810649) (lf 1810649)) (node (lf 3277117) (lf 972885283597484082) (lf 3277117) (lf 3277117))) (node (node (lf 33537051025421) (lf 94563100622872) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570810909) (lf 1135024762163740744) (lf 68723570810909) (lf 68723570810909)) (node (lf 16040960235) (lf 972888579313844232) (lf 16040960235) (lf 16040960235)) (node (lf 3457393) (lf 8707854102468317904964) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1597587) (lf 85767007789084) (lf 1597587) (lf 1597587)) (node (lf 1035923583015338118) (lf 837755297698627612) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129207314800843) (lf 101161445556260) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577798329) (lf 8560036929110215540756) (lf 16577798329) (lf 16577798329))) (node (node (lf 81000834017446539126980612) (lf 105564055633984) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131403384971407) (lf 810743596075876398) (lf 131403384971407) (lf 131403384971407)) (node (lf 972895731106496662) (lf 129749620613180) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3408145) (lf 990899676335603748) (lf 3408145) (lf 3408145))) (node (node (lf 83417800140907063963435012) (lf 774698306382430224) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35737953558581) (lf 864793387868880954) (lf 35737953558581) (lf 35737953558581)) (node (lf 1925351) (lf 891787497707962376) (lf 1925351) (lf 1925351)) (node (lf 3211591) (lf 8707746009480191049784) (lf 3211591) (lf 3211591))) (node (node (lf 720662262378037388) (lf 100060658843672) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11806208975238779568160) (lf 138546787516492) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 110016824881924623630630956) (lf 7231790286609372577804) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3539327) (lf 1062968273408983122) (lf 3539327) (lf 3539327)))) (node (node (node (lf 13221601413) (lf 927848737165393964) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 927827290380402716) (lf 1400875) (lf 1400875)) (node (lf 12249124504285601153092) (lf 860285396503117862) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16846250203) (lf 8117450179329202356244) (lf 16846250203) (lf 16846250203))) (node (node (lf 1140973579) (lf 13087146056) (lf 1140973579) (lf 1140973579)) (node (lf 63225878437907) (lf 95665028497454) (lf 63225878437907) (lf 63225878437907)) (node (lf 138003542139083) (lf 990902975072010314) (lf 138003542139083) (lf 138003542139083)) (node (lf 3473693) (lf 801731997163995174) (lf 3473693) (lf 3473693))) (node (node (lf 3691175943) (lf 837748701165731856) (lf 3691175943) (lf 3691175943)) (node (lf 33539064487979) (lf 1135012667535720512) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315693605) (lf 6789167505832317108232) (lf 7315693605) (lf 7315693605)) (node (lf 3440975) (lf 909834881834975292) (lf 3440975) (lf 3440975))) (node (node (lf 86441664369572614215221262) (lf 5637734424) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1613893) (lf 860285394489851912) (lf 1613893) (lf 1613893)) (node (lf 7584211023) (lf 747674507984289804) (lf 7584211023) (lf 7584211023)) (lf 107212047974416))) (node (node (node (lf 40133852274697) (lf 107214061338670) (lf 40133852274697) (lf 40133852274697)) (node (lf 8633859947400709554314) (lf 810742498443296812) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 50033618231379) (lf 118760074985514) (lf 50033618231379) (lf 50033618231379)) (node (lf 139105067180253) (lf 765703198936973348) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10035172900632860393480) (lf 10939662420) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 31339638579221) (lf 9298023803242437673012) (lf 31339638579221) (lf 31339638579221)) (node (lf 51133398229021) (lf 1062977062656868447) (lf 51133398229021) (lf 51133398229021)) (node (lf 3260715) (lf 8560280133385698639910) (lf 3260715) (lf 3260715))) (node (node (lf 3959660571) (lf 79172354080784) (lf 3959660571) (lf 3959660571)) (node (lf 35738222026781) (lf 1135012667536048192) (lf 35738222026781) (lf 35738222026781)) (node (lf 15638257831) (lf 882780298319200264) (lf 15638257831) (lf 15638257831)) (node (lf 3277149) (lf 7453376426261984362564) (lf 3277149) (lf 3277149))) (node (node (lf 4362346521) (lf 7516880920) (lf 4362346521) (lf 4362346521)) (node (lf 43435608825863) (lf 860285394758287372) (lf 43435608825863) (lf 43435608825863)) (node (lf 7986896947) (lf 909804095509331980) (lf 7986896947) (lf 7986896947)) (lf 107214061027352)))) (node (node (node (node (lf 1138821) (lf 878296495806578716) (lf 1138821) (lf 1138821)) (node (lf 6778429477) (lf 6862999529118679597084) (lf 6778429477) (lf 6778429477)) (node (lf 1477237857281671176) (lf 891794096455729172) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 7986667575) (lf 8707908114877520871436) (lf 7986667575) (lf 7986667575))) (node (node (lf 13624369291) (lf 107214866546746) (lf 13624369291) (lf 13624369291)) (node (lf 129753983303820) (lf 94563637755948) (lf 129753983303820) (lf 129753983303820)) (node (lf 1531274456545656852) (lf 108864469516348) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 8657969217) (lf 990893079265738788) (lf 8657969217) (lf 8657969217))) (node (node (lf 12013707411) (lf 963849490866044944) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669491) (lf 864791191529979958) (lf 135802102669491) (lf 135802102669491)) (node (lf 843877) (lf 7305577260705321746440) (lf 843877) (lf 843877)) (node (lf 3440961) (lf 8707908135768241799218) (lf 3440961) (lf 3440961))) (node (node (lf 51131384569877) (lf 95662612267032) (lf 51131384569877) (lf 51131384569877)) (node (lf 95509714830349899516968988) (lf 963883575726948428) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 16040943819) (lf 972892977360420872) (lf 16040943819) (lf 16040943819)) (node (lf 3252619) (lf 8117513257211776352326) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483101701) (lf 89620667564060) (lf 2483101701) (lf 2483101701)) (node (lf 2617548809) (lf 864776895462899740) (lf 2617548809) (lf 2617548809)) (node (lf 1053955576127045770) (lf 107758515421220) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15638143161) (lf 828743699323617300) (lf 15638143161) (lf 15638143161))) (node (node (lf 95117487743115) (lf 963877535526600768) (lf 95117487743115) (lf 95117487743115)) (node (lf 12953444497) (lf 864786791067549742) (lf 12953444497) (lf 12953444497)) (node (lf 1777879) (lf 118760409915460) (lf 1777879) (lf 1777879)) (node (lf 3522833) (lf 1044946171204288548) (lf 3522833) (lf 3522833))) (node (node (lf 99516339626131) (lf 6715425569931664982032) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737953558553) (lf 9298023806540972556346) (lf 35737953558553) (lf 35737953558553)) (node (lf 1990891) (lf 1044909887320260616) (lf 1990891) (lf 1990891)) (node (lf 3375433) (lf 8560181064089500958776) (lf 3375433) (lf 3375433))) (node (node (lf 990878240020267148) (lf 1135007169977434136) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11806492703664705568800) (lf 9298122896727891165262) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 110016824881924623227781164) (lf 8707529812508821061644) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 107212047581200))) (node (node (node (lf 4765048839) (lf 981879287706239020) (lf 4765048839) (lf 4765048839)) (node (lf 32438747488267) (lf 1134992876326453276) (lf 32438747488267) (lf 32438747488267)) (node (lf 12322920488879339945998) (lf 882810541465698342) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 2072701) (lf 7748524305053594992660) (lf 2072701) (lf 2072701))) (node (node (lf 5301985295) (lf 117660831105100) (lf 5301985295) (lf 5301985295)) (node (lf 100617462112403) (lf 819754093060210740) (lf 100617462112403) (lf 100617462112403)) (node (lf 120410684874907) (lf 118761350226002) (lf 120410684874907) (lf 120410684874907)) (node (lf 3473695) (lf 7231952430489609371686) (lf 3473695) (lf 3473695))) (node (node (lf 12282159239) (lf 864770300809052176) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550600218) (lf 981890277923455040) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15638241477) (lf 7453286321284087955464) (lf 15638241477) (lf 15638241477)) (node (lf 3195219) (lf 1062957271447273532) (lf 3195219) (lf 3195219))) (node (node (lf 1564833) (lf 138546787188760) (lf 1564833) (lf 1564833)) (node (lf 97926090784102505085681668) (lf 882780300131205128) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040943791) (lf 7231889365801174908940) (lf 16040943791) (lf 16040943791)) (lf 89619862028304))) (node (node (node (lf 79174032212100) (lf 819754099167117364) (lf 79174032212100) (lf 79174032212100)) (node (lf 33538124898341) (lf 819749695282135084) (lf 33538124898341) (lf 33538124898341)) (node (lf 50033483997203) (lf 882803389875388466) (lf 50033483997203) (lf 50033483997203)) (node (lf 1056887) (lf 882796790993436708) (lf 1056887) (lf 1056887))) (node (node (lf 1224996691971768328) (lf 981902379597906006) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 33538930286629) (lf 1135006070465953844) (lf 33538930286629) (lf 33538930286629)) (node (lf 68725718556701) (lf 6272523563778688778248) (lf 68725718556701) (lf 68725718556701)) (node (lf 3359023) (lf 8560118005998136262698) (lf 3359023) (lf 3359023))) (node (node (lf 10537361555) (lf 837755296490422296) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860085) (lf 119852807848008) (lf 68723570860085) (lf 68723570860085)) (node (lf 16577781927) (lf 1044909887320457224) (lf 16577781927) (lf 16577781927)) (node (lf 3162467) (lf 8560181070686570725444) (lf 3162467) (lf 3162467))) (node (node (lf 1319069) (lf 6641602571436743295004) (lf 1319069) (lf 1319069)) (node (lf 98531217785703672605851654) (lf 882782499154460684) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056435) (lf 7305793435686459179020) (lf 2056435) (lf 2056435)) (lf 107214597963800)))) (node (node (node (node (lf 1138823) (lf 819744752848519196) (lf 1138823) (lf 1138823)) (node (lf 3691307015) (lf 810733700471226396) (lf 3691307015) (lf 3691307015)) (node (lf 43435877294091) (lf 118757188689940) (lf 43435877294091) (lf 43435877294091)) (node (lf 16577880279) (lf 81367887282196) (lf 16577880279) (lf 16577880279))) (node (node (lf 42333143932939) (lf 102265520816186) (lf 42333143932939) (lf 42333143932939)) (node (lf 11142328850567594852366) (lf 927836088755142700) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 119311441748167) (lf 115461539381308) (lf 119311441748167) (lf 119311441748167)) (node (lf 3285391) (lf 111055640952868) (lf 3285391) (lf 3285391))) (node (node (lf 12013756563) (lf 6346382602065745772560) (lf 12013756563) (lf 12013756563)) (node (lf 135801968418983) (lf 1135007169977581622) (lf 135801968418983) (lf 135801968418983)) (node (lf 942183) (lf 8559955857719852957704) (lf 942183) (lf 942183)) (node (lf 3547567) (lf 1044936275599523896) (lf 3547567) (lf 3547567))) (node (node (lf 85837127663781805736280076) (lf 98960878764056) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516151) (lf 117653516222540) (lf 516151) (lf 516151)) (node (lf 15772246187) (lf 990910674404868104) (lf 15772246187) (lf 15772246187)) (node (lf 3391869) (lf 8560280150977884684358) (lf 3391869) (lf 3391869)))) (node (node (node (lf 4630618117) (lf 819749701120606252) (lf 4630618117) (lf 4630618117)) (node (lf 7046750217) (lf 9298023790048298139676) (lf 7046750217) (lf 7046750217)) (node (lf 42336231399437) (lf 14497079332) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389615675) (lf 8117396136133673811988) (lf 8389615675) (lf 8389615675))) (node (node (lf 95118293049477) (lf 1135014321366990912) (lf 95118293049477) (lf 95118293049477)) (node (lf 11678351504) (lf 95665028399150) (lf 11678351504) (lf 11678351504)) (node (lf 51133398212635) (lf 1062957271447494724) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326229) (lf 127557845188644) (lf 3326229) (lf 3326229))) (node (node (lf 98966516703378) (lf 810727103401459728) (lf 98966516703378) (lf 98966516703378)) (node (lf 3825639449) (lf 1135009369000837178) (lf 3825639449) (lf 3825639449)) (node (lf 1990819) (lf 6789149491433807593480) (lf 1990819) (lf 1990819)) (node (lf 3162443) (lf 8117513249515194957880) (lf 3162443) (lf 3162443))) (node (node (lf 270351) (lf 102260219002904) (lf 270351) (lf 270351)) (node (lf 565315) (lf 119854284357716) (lf 565315) (lf 565315)) (node (lf 1135037413930598572) (lf 76969840771084) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 878296495001272336))) (node (node (node (lf 13355786375) (lf 810743601377476654) (lf 13355786375) (lf 13355786375)) (node (lf 90068884532266470469812234) (lf 1134992876326518812) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 13893197967) (lf 118760074952742) (lf 13893197967) (lf 13893197967)) (node (lf 14020102025499227553884) (lf 972888580119150612) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 13892722831) (lf 113262784577614) (lf 13892722831) (lf 13892722831)) (node (lf 6863008549520194945170) (lf 837768491569725492) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1126020867820241050) (lf 120960776134748) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3227941) (lf 8707691956389057855526) (lf 3227941) (lf 3227941))) (node (node (lf 31337759285257) (lf 79172353982480) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001260044443) (lf 7896134310629814681664) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892455) (lf 828737102253850632) (lf 1892455) (lf 1892455)) (node (lf 3424597) (lf 1044946171204288572) (lf 3424597) (lf 3424597))) (node (node (lf 1237135) (lf 119852807847960) (lf 1237135) (lf 1237135)) (node (lf 15302435010) (lf 1044940126038065160) (lf 15302435010) (lf 15302435010)) (node (lf 1076488969238724782) (lf 7231952416195958210572) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 89619862257680))) (node (node (node (lf 9664798852) (lf 107214463991860) (lf 9664798852) (lf 9664798852)) (node (lf 59927477723179) (lf 837764093791649836) (lf 59927477723179) (lf 59927477723179)) (node (lf 102158438020455122562727954) (lf 1044940128856637490) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1007711) (lf 1044926379994693668) (lf 1007711) (lf 1007711))) (node (node (lf 9731940489) (lf 138551552344176) (lf 9731940489) (lf 9731940489)) (node (lf 101716973740181) (lf 1135006070465986612) (lf 101716973740181) (lf 101716973740181)) (node (lf 16980353243) (lf 7305541231908302716936) (lf 16980353243) (lf 16980353243)) (node (lf 3506479) (lf 7453367404769078444074) (lf 3506479) (lf 3506479))) (node (node (lf 12550627475) (lf 927827290380009496) (lf 12550627475) (lf 12550627475)) (node (lf 35738221977645) (lf 963883575726948424) (lf 35738221977645) (lf 35738221977645)) (node (lf 7584161893) (lf 972885280778911752) (lf 7584161893) (lf 7584161893)) (node (lf 3244397) (lf 8117477227315245695044) (lf 3244397) (lf 3244397))) (node (node (lf 1335331) (lf 774704902915325980) (lf 1335331) (lf 1335331)) (node (lf 127007486173319) (lf 118760074739724) (lf 127007486173319) (lf 127007486173319)) (node (lf 16577880243) (lf 8560172032700990390284) (lf 16577880243) (lf 16577880243)) (lf 13086818328)))) (node (node (node (node (lf 1204363) (lf 878307490923020316) (lf 1204363) (lf 1204363)) (node (lf 127005875364007) (lf 7084369465202851627036) (lf 127005875364007) (lf 127005875364007)) (node (lf 99739700883462732043010058) (lf 105014500835364) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16577650871) (lf 990873288056274964) (lf 16577650871) (lf 16577650871))) (node (node (lf 42333143932933) (lf 107214866874426) (lf 42333143932933) (lf 42333143932933)) (node (lf 16040452267) (lf 981879284283686956) (lf 16040452267) (lf 16040452267)) (node (lf 119311441649815) (lf 120952655151164) (lf 119311441649815) (lf 119311441649815)) (node (lf 3244301) (lf 891820483057057828) (lf 3244301) (lf 3244301))) (node (node (lf 29139004497941) (lf 702640711807500304) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653869361651925142) (lf 1135007169977614390) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925349) (lf 801715503818375176) (lf 1925349) (lf 1925349)) (node (lf 3260741) (lf 7748515317645549535288) (lf 3260741) (lf 3260741))) (node (node (lf 88521223348365) (lf 1135006070465789976) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564855) (lf 981902372551442508) (lf 1564855) (lf 1564855)) (node (lf 68727060930637) (lf 8707854069482969071624) (lf 68727060930637) (lf 68727060930637)) (node (lf 3539325) (lf 1062968272872112202) (lf 3539325) (lf 3539325)))) (node (node (node (lf 9463472261) (lf 107213927022636) (lf 9463472261) (lf 9463472261)) (node (lf 7046897673) (lf 963856087936204828) (lf 7046897673) (lf 7046897673)) (node (lf 59929625468997) (lf 127556167467044) (lf 59929625468997) (lf 59929625468997)) (node (lf 16980599019) (lf 7305793440084505690132) (lf 16980599019) (lf 16980599019))) (node (node (lf 774704907479523466) (lf 10939433032) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1466419) (lf 95665028431918) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357895706) (lf 1044943972181205062) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3473689) (lf 1062977062656868388) (lf 3473689) (lf 3473689))) (node (node (lf 1237015) (lf 819734302119346192) (lf 1237015) (lf 1237015)) (node (lf 12953526455) (lf 105558217130048) (lf 12953526455) (lf 12953526455)) (node (lf 7315726437) (lf 972868788104249352) (lf 7315726437) (lf 7315726437)) (node (lf 3342667) (lf 8560280143281303289912) (lf 3342667) (lf 3342667))) (node (node (lf 778267) (lf 105558753935384) (lf 778267) (lf 778267)) (node (lf 1614019) (lf 666607518017028104) (lf 1614019) (lf 1614019)) (node (lf 138554371768492) (lf 1044912086343516172) (lf 138554371768492) (lf 138554371768492)) (lf 819744752043212816))) (node (node (node (lf 13355901063) (lf 878307492130979886) (lf 13355901063) (lf 13355901063)) (node (lf 102815948431499) (lf 6715425585324827770924) (lf 102815948431499) (lf 102815948431499)) (node (lf 1071970524325265550) (lf 1044926379995160614) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 14020088513050138345532) (lf 1044953870738718740) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 13892706439) (lf 1135020368882270286) (lf 13892706439) (lf 13892706439)) (node (lf 8929061901273685835922) (lf 864790089333997620) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133398294605) (lf 129756869156972) (lf 51133398294605) (lf 51133398294605)) (node (lf 3375401) (lf 8560172046994641551398) (lf 3375401) (lf 3375401))) (node (node (lf 10330428896601853558792) (lf 981863889644388368) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1126004372998013082) (lf 105560633147456) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6912794663) (lf 972878683709046792) (lf 6912794663) (lf 6912794663)) (node (lf 3391835) (lf 129756868476988) (lf 3391835) (lf 3391835))) (node (node (lf 2214830105) (lf 963883575726948376) (lf 2214830105) (lf 2214830105)) (node (lf 125357547602052) (lf 105012755988492) (lf 125357547602052) (lf 125357547602052)) (node (lf 1657395039200723052) (lf 8117396131735627300876) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 107212852920344))) (node (node (node (lf 5033517067) (lf 837769597188259894) (lf 5033517067) (lf 5033517067)) (node (lf 59926403915789) (lf 864785692092792876) (lf 59926403915789) (lf 59926403915789)) (node (lf 981902380672499858) (lf 882806688410271800) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056439) (lf 1044928579017981988) (lf 2056439) (lf 2056439))) (node (node (lf 10805715081) (lf 810727101253746704) (lf 10805715081) (lf 10805715081)) (node (lf 101167217918100) (lf 1135006070466281524) (lf 101167217918100) (lf 101167217918100)) (node (lf 138553297944732) (lf 8559919828922833928200) (lf 138553297944732) (lf 138553297944732)) (node (lf 3359031) (lf 828760191998033970) (lf 3359031) (lf 3359031))) (node (node (lf 14698373275) (lf 810742494416699416) (lf 14698373275) (lf 14698373275)) (node (lf 68723839311917) (lf 7516880968) (lf 68723839311917) (lf 68723839311917)) (node (lf 1925227) (lf 972886380290555912) (lf 1925227) (lf 1925227)) (node (lf 3285391) (lf 8560235113882099269700) (lf 3285391) (lf 3285391))) (node (node (lf 417827) (lf 8043555121041219354652) (lf 417827) (lf 417827)) (node (lf 1035945575395639430) (lf 1062926485121916940) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2072819) (lf 972888579582279692) (lf 2072819) (lf 2072819)) (lf 113262784528408))))))
set_option maxRecDepth 524288 in
private def p23683 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf0c79945398a72410279cc2051e713fd61cf8ff48b5f08042d7404980920f7a35ec7910d79413601d83d28dc31e4437047018f221c02825c25b06b141260b981a68dbf401436f504782fa04da06cc0dd01b200a21e9c3b707a540ce295801d044d3a9e7538339206525b619c832d12d93a9e4dd8331161112061e284808d971c5c3654ea382da18ec23384bc9c37190c1ad4e199c363a8c70c84871d4d0f7602183dca08b02d40d7504396be2d8c2338b649adb35b4821818f032233a2821cd15031633f26b6cd0b19e606346b644818bfa046c24050418a560074114435d873a0d7281fc111090540f600a801d00d940ee00c806ca07315bc2b58688a06f12246bb4eb5878a04442404e1f8c860d7270dceb51c36121470f4eb58916122475a5035878a1202819c9a5065a26ea818c04100e53f4e100856704491bbe7e986eea05f032c14c435f873a0d7a815c39d0c860d7a7c9c17303593dae2e985cf0a750f3e1db83ce9c1b07f403d82569c03254c51c8099150537e66fc8f81080a3daa6fcc40708063e4a6face011bf237d421a8e0c9bf3380481584331bf140b6203854107a540ae21c8e019c0a380421f8df0a05319fc3185027887610dc7c35025806e4082811c1fd00fe095a810c54507a91c863b587208d6b1dac35a46b78e121ada80fc43f0882340280ec5270a5219327ddc5711f750ece1cd81f50765406e2e4839901960a5a80cc68b0c6a167c272865d202f177c3cb87990f050eae34683aa9b4702d40588da300b200a280ac5470b0607f403d873704aa3f2c36a5013a0021a22313c6270d11404603f82548df71e4c37d500fa01e08e41198e6ea01f3b3c1178e8aa01b14ec2ff85b4860f0e5c183500b80620f42804c0870859401e0ba8171085940163d186ee8d8b1e6436250039fa61d0a800c63f0c7a14ea061c58f0bad02fe05f800f0185089e10082269fff021c2174fbb84023eea7fec39b07653fee0de80ea9ff3190427d866a9fe705a425f4ff18b9217827f6c5c9042a0a627f5c08708613fa631d816d06993cf61ce864b0d110f6e02483da9e7317f408d82da836317b4308853a835f06bc0e481b09e6b0ce41988b0a9e63157c02783f081ff03fc7f84eed81ee02ea71ac0fd0179377607182b68eef1a4c36b47519f9e1c6239bc1f9006a09fc10847258b0216a2372c03f01ee02f234dc71d0d271e3c3bb40ff8a46147c2a885551e7a3a3479083b70dca1cdc07f86d50d361a4c2c085830e4a3cc4776842f1ff208c43a88d5f00aa3b4207fc6e51d1a1554790803d03f214f4292851d190637741088231047a3b446af8055044e0a8407f8e3505ea3c5207fc5250a46010407f4ddd9d1a15446ee8f3c8e6f3a342aa8f21076e154479e853d0a46147420084071e5a357c02b83fd0892114c79884350e6e1d447764ddd84fa3c523a8c5250a3a08c47f647378b0201fc1398ff28dcb3a342aa8f21007a0edc2a88f3d0a7a1cdc3728feb07a11b9674685511e7a3fa403c801703f2149428e87190d261b941188ed1044e0a6c14887511dd91cde21a84431e62021c6ee469b8db61a6c39086d50d261c9474685551e4200f41db854d1e7614f4291851f0e6e38d479a83d1086a10fc2218f311e7237740d28045017603dc6af842f1ff311242298f2d0aba01341f74f358aaa3c842a68f3b0a4a148c28e8c830802101c7968d5f00ae0ff4020845b01ff00a47ec80ff00dd1cde36d869b0e421b5434987371d1a1554790803d076e153479d853d0a46147479a8f31086a0f4420084071e5a357c02b83fd0892108403e8ddd1fef00fc7f14f358aaa3c84291851f1fee3cd42184ff79d1a1554790803d076e153479d853d0a4614741e98401080e3cb46af845300ae0ff279ac48909163ce42608f349feb187c0a9831e9fd73fd47f58f309feb0edc29e851d00f2008c00b85510a9a3cf479d8e8d0b0210047f48f2d07fa11247f9c4210e6e1a4c3ba85790b513fae7f58f2d08023fc62a68f3a9fd7147401180171fd53fbe39b87930e313fb6768829b044d3fae22983fc9fd309cc13f8eed010a37721ecc023001e0f627f3c017001e01c27f2c017001e3f8e07b806e9fc3187c0a984a88d6704b436c877f0d653f7e39b87930d3904f63108688826f190426b4077827a004409b407580ee003403a4fdd87863f722d7c5670622017411445ab8b5e14442d541339fb204ca7eec597012210ba7edc0850536099a7ecc10d021607727ebc5d508bd368e0cc819f016207740858201017600a40cc819f1b453ede10282fb1f6d1cae3b5872a9fab19f42f087a11fa71e8c3c04fd18f261cda7e7c6930e493f3608781389f971e4c372477385c204ea3a8c58304a91a5e34b87508d2b1a543b94fc9822204d27e3c01f02691bf634b86fc8e4f1a543934fc58b5a1cdc3c987749f871a2c2f04fc18a9e3efe1df83da87bf0efc2aa83de8d571e2435545bf829a054401445bb8b7e147c2dd4fbd829e052c0144fbb80c208a21d6c39307590a76044829d04d53ee617b810f05b53ede08785f305b53ed60e581d103593cce0b8817508613c767da8f3308863c727dac43d086e3c9a7d9c4431e8d06860cd81a103b93ec620084071afd3ebe02c8da380ba0772681c045027500b60168d03005600bc6d14d03805a340c01a8ce8805b00b4019803919d5) (q (ReplayFast.packedGroup 6 0xeba887c637069944360f7850ca217183c0a48308a0e70dd483951098b8e177a256c1530959441e6fa87911eee110c7d14115823204540ee4f9f9f3e382421b8f82931b26342cf898a93d7168c4f551058d1a18d42729096a2070e740b981dca20305cc1af50ff80ce430a0c4c149031143f604290718b1a099a31dc63b20e143ee0b98e1ea19313f40f78f92a16b0784345809b21911b4e36990b49fe7078435686c91fe543e612d835ea17342e407550f78d321af40ac50f580ce0582847c1e5211d43ce31a865ca1e319fc30c861f1d6a135a877c04100dd43b61608fe8a1d70b041a650e982a612aa873c3c507861352183c17303550626307830681cf1aac0c480e6a1cb43740b050e38d1607842d080991fb5424e8498746a1c31b343a550df8d96065a839c1670c6e41cc0cb50dd8d7a1a6286dc6cb0cb505ae0b5834c8e371a8c39146958d2a1c6a86cc6830cd5435e324826106bd010e02183dea1ab1af438783aea1a705d427c81aca1a304840c950cf83ca019407650cd875a065c3648712a19742241e950c98b3e427a863c5c91fda1bbc2ef50c582de05c401450c382820582860c175035942fe3578734a17b17c475a50bb8af201a42ee8ea301dd42e635586cea16f1d7c3a250b58f02177a806c57900d24032859d08d01d942c633f866a8efb1a8c3be50af822204e2856c6170d1142ae20985cb089d17de2fb8688852f172c14b50a983da3e4a853c03701554296802901aa147165413550a18c8213dc335509f819617247ed506b870241aa84ec6850551426e2c68264a1331a3484bc3ad0cba42563b8870ca1271d6c24a508fa11e03ba848c06701d9011e02383dea11f0584846c6bd0d51422e0de907aa1131b743915087a00a1a92842c63b082612fa841d04b02c142067de832089b7033c22840b38c96136a057c0b3015e00a283fc0cd08a210142f0507d808a02ea83dc3ad20aa03aa83cc5c920b641de82785dea0eb167c34584f102d218d4209865d20be12fa839c65d0d971b2c3cf46c7832e1b1c075507182da12fa837c567044d41b62a983d6a0d71a341d6506982ea1362833c5c7089d41962b883fea0c705a427490618c6a12fa82fc7090f39417613f87370eee16b23b1c17f0c961362338c1210329178e0ad86c30ec517762f186710bb9416e0f190598d1e0eb282bc6750bbd41563568712a0a71dfc2f050518b8e0f8c228504f8e2a1e32825c6c10e2540be1f1840ca05b119c25e50278af2171c2f050259d4603b2810c10100e940562bc8ff0a023172c14c500d81da3a8c2f046c78d561b1a805c6970e3d3fee31a84bc8da3004481a405380a2014c0ee400b80161b427f9cffb032d3f6e07585df1d471abc3c64da38c6a11ca3d3c0cd01d91e9608d85fd05b91e8e006801902751e860228da28f3315448064797873a412a3c9c5011d451e4621e90268f1f110c8124789806240b23c3c399205d0eae1c983aa8edb0edc810476b84fe40523b0c3b720151c5e2c2901088e714047f942c984063f6a0ffc1ff05910ebe1c983ae852f0e6414b425783fa095a12cc1fd04b109560fe8254884b0eec21243eb87720faa1f8c3b907e10c261cb830885330e6414c429387320a4a210c3bb08410c161cb830486070e5c181429587320a52129c1fd04a508460fc8210859707fc16543a987260ea21d3c393074d0f461db83d087ab0edc1ea43ed87720fb21f7c3b907dd0fce1dc83f2877b0ef42394479877a11e223ac3bd08e912fe28084be889f141422744bb8a0212ea366c7170d991c5638b87148df31c5c37c46c38e2e1b0a357c7170d5d071e3b681c68d931db436447498eda1d22384c76d0ec11ab63b686ac8d831db436046dd8e121b72351c7090d45002e3b5800a8d431dac350477f8f121e1a399c7890e651bd63c486f48dc71e2437147578f221d5a3adc7910eb51cc63c887308ee31e643cb475f8f321d7a3aac7990ea91d063cc87408dd71e6437546d38f461b4a3aec7a30eb91d663d187588e871e8c3a147058f461c1237fc7a30dfd1d9e3bf87668e0f1dfc383473b8f1e1cea34fc78f0d3d146e3c9851a8d231e4c348474d8f261d3233ec7a70cf91dbe3d2867c8da71e8433e451b8ede146a368c7710a35071e36881c68d9f1b3c0e346cd8da6071a34cc6cd038d002e34c800a8d231a44005434d872a0d321a7c395069d12f628084bc8927140c24944958a061252226c5050899112e282844a88a31414228441f8776107a211c3bb084510761dd841c88ef0ef423b4e1b873a386a1eec3bf07b9387e1ce8e1ea07f0f1481f50238b0a408a803c3c3200d40261e190089fd70f0c7f547378a8e1cda7f4c3951fd13ffe1e18ffe9e630ee479843db877e0f6a820c0471f7d0aa61d082a884c7080c13142678406099a132c20304c90f5e1df83d6885b0f0c216442b878610aa7dcc2051f710c761cf831c86430e7c1904323873e0c8a23ec3c508f90d861ce836086b70e741ad4359873a0d62114c201045108961008224845708041154269840609a214ec20305390b5e10282d685b7081416d447f878a11fa111c20104450ffe1e083fe86370e7c18d431f873e0c7a16fc20505bd0b6610282d885bb081416e426b840609aa1fec3c107f90fe61e083f887f70f041fd442f878610ba218c3c30861120e1e284829e67) (ReplayFast.packedGroup 6 0xe6c5808b07070228725ebc39d073e0e6c5658acd06ce28322acc0f70ab10fae89d8bd7187e30b45ef8c33224a0b8417d8c010b4e12241f58c6098d70a3405e4c61980230a45f18c211886160c13b8c61087e30ec2838c3698c300ec1ce839b07aa1c8c38e86b70d2604b42d6838118bb0dd459646b18d221ac261fcbd7185a150461f8629186d2f5e5eb912a98b7160c2d44c57802e02f22acc03f0ab13156008801f0175311e1ea869b0b512f5e093822d17ad169e08185a697af311c5eb8beb073a0e7c62a4bd7824e08bc07a8bd698ab17cc17c82d897af2f243158bd6989f09b4626c3a107360ad210dc21b04a2146a625c59f1fb5311e1188126869300fc1a44be3850e448a5e8c011003e2f1607e80ba95470e741d0858d15452cf607e912a8eef1ddc2d449a180aa43ba224c5f12069049e093857f089117a6297826a8b4f0e741cf85f305bd155e4d8832d134111262f484490aae150c2a08c2c8aaf32cc2a48c3e889317a40938b3d178a2f4489085a7197a32cc5eb8403009a00f41cf83a10736088c1128bbb002e149c2ab8c77056a0e741d0826b18d609b41088ca30daa0d1c7e58fcf20460fbc6648449085d2f460938bc517a22f8a60fc5270b692f8e11d823d22422f225e8c127224208f43168bd0978b307c8908c3f184a08fc5e04b3d978a0b8459e8c2317c631166128c1f8c5a30da5f1c2e318512f161708bc505d20b945f14c05801a006409c4be398f22f1e3168c98978b2cf463b823d22422f1a5ddc39d073e0e84111801905be14a41124b3d873a0e7c1d082d905ae14a400c822a954702141354a7580f6029a503c0fd057520761ce83a10edf165c048826a8bd3049c1cf83a10bd2147411246b58b0a108233ec527085d17a62f481268ca7141406781c68bd30e7c1d08fbf001a088a2d3c39f074215c4030822a8aff0e7c1d08fd28ab7162c7f54127824e30122acc06f0a7b005c05d43eb87420e6c14680fd05710e462a6857c871f114c7ee438b8aba0faa095c4c11fd5049e095913f183e00e455182e1071e1b6c35a9143024d07fe03f8585084504ae0958c5683f301f4055412b8c5a04ac08e8aa31896055c5e28043189e122462a913b05fd04ae626853d227e0e3c36a86fb15460b8460f80390db61ad4096812b228e0e2c630857f0dae1a4c89481f917760e741c883a106ce0e042d3868f0ab2312c17c8c4703fe17a42f3814106121c0455585c90edd156689f838f15460b8460f80390db61ad409581f9073a0e7c1978b048a7b44fc1c786d50df62a8c1708c1f00721b6c35a812d0256060c0fc839d073e31341b3818b05962f8c62382f90be6312c16f81570022007c7768bc48717307c01c913f15460b841c58c5b071e1b6c35a812d03f20e743348c4d07bb0d9c1c08b3c871f44a460f803915460b84108853d0a92313c1ee8558871744fc60f803915460b841c7855907161b6a2accbc5183e00e42ac854318ba08e43158c4a8ab3307c55182e1225208421c7cc1f00722a8c17083a10736010c6278549071e1b6c108826d226a311413882b301ea2f8a1c7cc1f227e00e455182e107171ad48a4812c83f307e4626434980ae3f8a0fcd129180a04741ce81cf03aa0e6c8a68c4707162f8c0d3818b13e6288c1a38c4505124534623839b180a04740e781d50716069c1ce8be30316288c1a38349073e287c1628c1f228231742a18aa305c244a401c82110db21c1c1c7881d0742281c36a81f917760e44630857f0ca6146c2ac855b0cf90e2e8a68c47225229d41c58347229d0e2e6028aa3183e450462e854305c244a401c82110db21c1c1ce839b07162cb409089b0a29f0a1c622514d983e450462e8aa305f24532602caa3180a0bf460f914118ba453611d8c4aa25344a4626514b84da0ad289ac26d183e448c8939134a293063c6265147983e1524627853d07ad45162778b52a28731340c78c5b0a0e315a8a0c62918ad44fe083810518aa44ec623513d8a9e0f5a89dc39d073e44e608d85fd05bd44de2c585b48aff160c2bf8c44a253307c136827d04de44a2896c289224d44ae1d0839b05751be63c085e08cfb0a5437c867c8d9f1bd43674a75873a0e6c53a912d22470e741d09122a25331846229127873a0e8484d4b1196220cc44e14add86ce2b72629c07b015515fe1ce83a10afe1604135809118a538361a385831c191a7e34f86d6943717c43348608941f284450783691435448e042826287e310142ae804d07e12b4624b8eb4959f2b3c4cb832f15bd2a8e1ce839f1546448c6234aa3983e0e7c1cd912b183e0e7c1cd8aa315a2153462e823b224d2a8e1cf83a122522a8c1ce8acb183e297c1248c4504ca098c2c68085226b318413f8be295a344a4626839f07362b341ce8acb039e07541a38367188a28341448287034e31845f183db15a2110c627512d868e3112894c39f07360d0c894839b225a312a899c32d15c544c61d0839b02020aea897c5f1207d44b61968331132944ae1729126a25344946238c1f05d23132893c343189544961ce839f224717cc16c5121873e0e8402a8222a23f17242ef511d8dfe1c2a88dc68f20f707a483d4ad794262bbc1ba8ad68bef17ec2fb465d8c6e197288cc09b03c2065a88bc58d0b6944560338d76a22706f425f44d782fe192c26b40d381a2034c0145111a0aa))) (q (ReplayFast.packedGroup 6 0x12ac8cd84a4a12702241335085a10a1d5685b90aa8d97033c0a4c1490ea9065632d86cb03291d561f1860f2125123e27583c90246057424787550d75469e27d9068a34b026c4fa51a3859a3fd250cc153064527be8d189ef1431468e08f812115f527be0918a54815b468c05689eea347047c0908a64941b28340908ad2a127424c22851a189be104c7bb519f8cde45ba06bc1eb01ad46761e4840ea33705342414e519c8a39442008e5ea3330b3470f519789b2134c0bc9034a32b412c8a75183879213b40908e469f63460c35c4df99bf23ec274fc407080a3a7a8c9c03d07a94646343868506460d440ee50dda1ba057278ec11703b9376e78e8de31bae10d46ed518f9b42362c21e8cfea31b157c1f9518b82fe05dc241518982a60c828c3c4510e861cba8c2c4af0c613e6e6d08f8908063e6a8c1c6ff06113e967d28e0f086e3e223afc75f0e19460608a8482a1bf05a486f90f29f2b366c7c184031f29058e08f815882bf058c0da815e837706ec0ca400180020f428bfc05d045145f67558dc1086e3ac25cecb9b0b422e728bdc5a116a545e62d085a316e545de0308226a2e701748b94fb19b323ec46bb51758b4602842098e049f1b0f8c20985a31f1945ce1888228a2e30f8c81784950eb21cba534ca690b3e298a8b7c3e3092945b608782da9e1f10142038f70815b048c4fd40a9815a000c0544ea182e60d726f3c3471e1d37966f384351bc936ee6dd8ea1087a36e26ddc443086a36ea8b5c4371bd945a604280bc8d631ac4096516783d6069a7ffc4551ffd459602b83fca2b7005c13347a184021e82373c5eb0dcd04161758104a1c301ec87046b3806a1aca636c43518d943fe0f290fea0f31a3c83c50fd8ac2456a7e2c5491f893f6e01b8fdaa09b15048264eed806e3bb2583c545160d194e1cc86529c1b09dc70650ab819e42aa842c16d21093fb61cc8feca1a715248b2425584f20952835c37d20b500be01e802e8f1f078c835478983de434a1dbc3b70f1d1c5e1db878883fb07f438b42c9850e0b22145c28b21f9459601e83d0a19b150486651638a92122c7e2425580f6160c12a503180ae40c2874c61f21d145862b085630d1130862b38c20a2bf096c63c40fb803e004407d81a30175457602f83faa2b7161c2a5853aa2b315a41fe51578d0e1a140a884ab22ab016c0ee5153a2a638ac1748e1ca2a70bd41758e86a2a317dc16e40d781ae07728a7c1e702b9201610083c10ae24002401c803100a14ea7aac1e303d2079c47c4f479e8e10fc21a8f549e8f3d2c21c8f46942328448a78ae3023e26fa8a7c12502422652508c9711422048c519514d9a5635441748d6aa293119c2718e5aa0ff171c06687130e221ab43a4877f20fe03b28a3c5cd0a75450e2d0868b0bbd45060fa850ca27f023c26484309f8b00f47e25135810a09a2899c065124d44ae0f68ffca09b10048265129851602f27fbd13315a51cae39586da80ab01547fb5125821e44860228138a1c309d40c880aa8d2b1a541e850cd880e1d8238dc71b07a1425e870844ea12b150c01a8210a11712cc18050658be6043c17d82dca0a70c2c7db4beb8a922faa1f7c04f0abe0fba7f1c18300ed154e2a983da9fb710dc1ea4fc587aa42245f54f318be60b72776c44107a90a5e0678296999332cc1d74cbd8d1e0ea2659d0530e21329684a865a9947003428e8fbe993b01548184c9786160d0a649c58b0855323e02b83fa991713f48864c7d89e2026c0f0868b0702422c8664c798c9605fc1af49b187020dd44d84c778d1a18d484b4c6d8b02311e2a28c4698c701848324c61822a40d2627c2711a9931162b283fc8d6709ec3594c438aaa0f5a61fc64109a530ee2c685b88d670bd40c586b3042130ce2c5842e9853149c1134c238b2e10c2610c29b044d302603e843d014d108603e8581084115762ae8405009a0fba210c43d0841300622183d0895b187c2564bed802e10ba5f5c03d04212a8e03e8581087a3f14210402f806a00bc67a46fd84be05ec1ac46e782120ba41658aa30421041601c8347020a095c3738fcb0dfa1b54165851304212f9e80583d497bf17c4260903e9597007c05e4aa38df61b5250ec127045a08c463e862f196508660fd82170432002a50dc1e3219911de07e80be860304242f58476843728741f5830118da322c6048bed007a15241768a6b0db61c8410d8ca514361db421f8c9d0a0e326250dca1b17c6318a50dcc090912325c2f88c990916327410d8ca5007a152463682ed14d61b5c34986d51f9e09cc2c18aa30c9e286c31682fe9547049c58385ad19260f24260900908fa114c2488f31191d286e2448c970be2049c304854d0462328a10dc03d0a9231b460482ed14d61b541db8aa318c62b2c10d84890916325c50d8c9c978f1544304421b824e07ec1ce839f07422b4c56d8aa7058a086a565cbc705fd0c0650e83eb039e075459e8be7034e0ba41808acb05fd2c1e21a85810b590c060938bd706022fac565c62d17ed29ae62782109437154450d4a1d87d628746224a5f8e2a0eba52cca6b042a296250ecbdf1596308c0938301064a0e741cf839b1852297c17f8be318420d1c5808b07143a0dfc0d28a6b18760a3432a8c429597308c614860514bf0b8c0938301073a0e7c1cd8acb159a0d1c1b28c21050e297a50ec39d073e) (q (ReplayFast.packedGroup 6 0x4d220fc087008a31aa001c7291f9e1cec38c841f00060f4292fc5050a02497a930c5050a02160420e438b8a0a140c1c5525f80fa107a805d00b24b549760c684f2a4b71404281810708e9496602683eca4af12147e252558bfe180c8a351a5873e18543444c238d1e48ca2b8c09118450186030857095970044565422b9f5e08aa756c04903513a7e04e91a49a4f349c74f8eaca4a7265c03289328ae315c41fe4d279a5e34942008d26a4a301ac03488fe9ccb01944b94e4b9cca392c2198e588beb17e42fa8688a49f159c11445ef938a01944a945ed8bde17b4344524d83c20e2404c81968b2f3fac324859706bd492e31a84e10cad49260f4924786fe0eb2922c12f02620362808c0cf2021320e64181dca48708543c3524183d20cbc86a90fea3f316c48fc523f868244aa888c1e9222148f630a84af02a646242548323067a1e92604cc091fbe108291dc1e900ca444688880eca1eb079487a504ba096481291cc66f075d10a6214845ea46f00842184cdb824e30dc1188cda850b081c1425235812a086a255c613095548ce2e480cb201948c61fc91dd245f15b4344522d84020aa2915c1e92439016e02d83faa38707a41d646ef8b92177c37782989f1f393c7c7848b1ed13dfe7c284871efd20fe29691c2907b20f441f8028a4530ecc15e52279cfe09dc74d40d3839a074c05a916723e604c406950778b2610aa25fc68f20ee0ea2227c4130b8e1a2c2cf84e50c6a17643c587090e9212fc0de844e965728c4595837516b1484e2bc85dc92371524909464583ca246a26dc5cb09b50b4e32282d2a34f19048d351898c3e46228bbc57122ed3ffe2c78ffea12f141484b50c78732431a906c33914f9456622c9158a41709fc73d4ded9b6637b2773c2430dc21c3a6d9cdb31dcd3afe75f920b1c1d36ce140827704fa36ca773cee71b6e09cc6e64ee784fe48322b0c5610bad3a4637186be9ccf2aac5588367141536c66d882751ccd39d67488e6a9a83350473a823d045e3b9a912c56b04492c3e587833113813a5e74b920494bf1a3c0f38a5f0f193a467488ee899db09ec6e8423599fe08d46764e79a44a3a4c73c8d30a44b489473c822d1a8948966b2822f1dad39e611c82331cf13bc67498de304e23bc2911cd991a7e08c4695520d84f20a0473e4e919d8a3a4413c8eae9dd3483413c827f1a3939ae7358ee91d7e08bc6d04e6b9cd634c41188d449cd708f473552218ad211642eb521f9dca08bc75b521d9d2e416290dc06b02c133de67b840119fd3a5e82792028d6b01fc35a4dc384f609bc6e14cef84de33ba74ace95086e3a5a823d047186535066a08d2d0462367290ccdbf045e372290bc1f11ff9432e13a8d1ca11333b41188cfe9d5f36fc11b8db09ceb3aec11b8e749d233b14117823d04e2372273bcbeb0a9200f48654e719d5e08dc7384e6b9cf208dc75f4d4397d642248694d1b9cd634dc6978d1b046a348269bcd37047608b46a14d379a6e358a735ce6b047e08cc11c8e769cd73b5473582371d213b5611e822f1da948566bd82311a75484e2a285411d7d150e2a185470a923e2269bc2311a6d39be7548e6f046e349276dcd4b046234ca69ccedb1ade348c1188d389db73b6c74d82371cd93b6e117823d1db548462b0920f8a9615f2768cd5f1d1a08bc7685157967e0ce44e245fd87f2456490385fd098a455a762cec5046e08f47334ec59cfe08bc762520d99de09cc675520b84e23bf2627cd01189e34c22fed159240e0064241411b8bfa046a904c6810cd532ce3478cb320b537b66f68ef504e23a7223fc11508fd030600980210181481e3428569235e4772902c68f075d480e34785de9bfb100c6fe45db8d1e176a8ddce1b2376387a900c25b2201123621a848ca20f13dc2c78455085537d6343859104d6477c04481dc8f2337d48838791088a11047bd467189de19c28ffc59f0cb928de1b6836f146d41a627c90689e273c4478c84351e251c0e37a87029237079c0ef891aa3fb161c2da51fb9c5e3bfc1768e88a3f316cc29d411b8236120a8c6c04f231947de0098021017547d632a838c8a7b003429e4a2586de2892506d1c9141947ce09781a6a3e31a8405351ef859a1bf28dfc681237d47b612f8092a3bf02348ef51eb86d2289a8f4c1410605479e1b48a24a3cb10dc72551e38be60b6a8f0cf5d1e92101c6b551df8b2209aa8eec56907f1476e0f9850ca35746b48d54a2b86c60de41bd8a2aa3b3163c21751d7914a208c1bc88728103020c04081dca3ab16441334189858206228e9c08d03b947460cc80c0a39f101c67d51cd808a3f1c06051cb9682048451651c9823e048c5104ea18b42168c57b42d385a63a82249c1e500ce124a8e3c83f107a14ea249c3e30286136c3a386bd0e621d6c0ad840b0912124a8e2c5610af9470e00d83fca38308546a151bf89fa19aa1d5c5290a5e175a0ddc12103ce0e0427783ab0e1e1c4c35e86c9037546f618f831d029e089a8ddc17b04cd0fa602683e9001506562778194a37312bc87451b78402081418e41bb837605728b5c5870b71451e2e891469eb328041c08aa09e9f3d648b58f4ea36b005401180c0a3670da41a751b1808a04d28d7c4a9094a05441fe51ad878a0f0425247e18fc21f8c29d4ead9d5a100c75451ab8b7e12aa8d4c1750905466e31b865aa16f) (ReplayFast.packedGroup 6 0x1cda36bce9f12451ace2c984c708611a0e22980608aa717d424144578116115c21644d99886110c2228f090a0e3c1a211c4c720ed0fae2b3857c87b317c42608482871b415407442cb86ce416a0cbc16706ea065a0ecc4e921bd073e28f852f0c11040e19790c2806732640ec8a1d039e07540818c15043600cc0c5804717ed086e02381a6806700cc10d8bd7024e0e8410a8a048437040c60a82f5186d04165078a2b146e288a081c1d900922872019c03318e2076450e839d073e17cc16f801107bd00ce61b8c9903b2287410d826d0066319c165838d182a00e40238bf700f6040c2888104871b076450e8553051e41042a78cda8597073c2864033843600cc01a828717ed00ce1d0839d0ede330c165803319bd0b2e144821a851701f40c8843b015500ce10d826d19320b842a382110db61a842a381d9143a011c5fb807d087a00cc2118c148437076450e839d0742086c63383d904c5086e64c821b024e0e741cf83a1068e296210dc27d04de337c8938c6683b7038c15d41d9986e0fac638803d0a921b5c66f8c9903b21364359810385d209ec10886d50df63f2c03d834704ae1b9c8118519199e330c16585f10982040c24141d9871a30dc1f58c7119321b5c66f8551007a15241e3812703b2076c0e781d507422fdc10d828b18ce0d1c13786e7045a333c64185f105fa18221c6cc3707d631c464c82e9007a152436b8cdf078e049c0ec81db039e07541d0864f0cd213645fb821b051629ac63386d9068e09bc38386e7045a0e346678c830306044417e8d0289b3335c61b83eb18e20ba401e85490d06075413d84410422495c8b186db199e3054350912f21c2136440e8c668d6744b463345a78a9616d21f5d13b199e0f1c1f58549073a419460a85a709121acc64c46d7878e0e741cf86d718e244ec1f590650be630dc6678443182a0b6413f848905c23f1236bcc370dae3f2c36a8be318ce151401e827320ba084236bcc371c1a02545f18c670a8a0f1c01e82730436417410886d90e0e1b5c0c181a51932335c1a391f48daf2f8c63382730a8a00f482e82110dae1a4c7068095078e086c02291d5160e330c0438bc4a3ab09cc64c83470caa1b9c8118cd7199e2f7c661505d85d23262706cbe318ce2fdc61b8c991c1a0ba47e586d50e6d2f8e5f1803d186d2f8e64c83a1073a1dbc66184350a8a47545f18bf7186e108e03e82810b020ba439b905d0daa1b6c7e886a1084602ac2588375225e1b9c66751d599320e841ce876f19860f1c60a82eb246a10d42a28bf7050201f40c580ab0d421b6c1088c3698970b0477f4c298d16312a164c5210b6903be14d8c29059103a607481b701dd431e0e8835c8de31a340b484e9143509064f391d51312431c4bc8241121a078415589910766032c19f89a91fda1bdc35686f101d547564e98241121a431c4bc809903c2168c85d89c68de3026c4e9424183e249f4157899b0de227a41588989040e431c4bc83830482091c0f88991049226dc8158e1b1ffa05dc19f82db135214a410a82251cd91bc637892ac9c3f1a2c8ff46f193ce387c37892ae9c3f1684345899b218e25e41c392ab0482091c32e90f3136e31e44f246f18b921e6c3bf9142852b0cfc1d94241848207c419f8ffc8483279c37889e9056226244d481f124fa266c19482071c3e4a8433c91d5255e085414a86df048147562bc89c69c3f07c493e899b05620e6c15f82c1136e190c70f8e1b1ffa023415791d52563189434452a1935207c493e899b06524a84957c2af13214a862e4821525420a52378c6f1255b0ac44c452aba18e4aac4bc46f193ce16848638979071226a40f882af132208542e482950de21bac141820724fa266a955c4f113a54a9628e85290c11431e86389e6a2b70894111852722b5431e91f899b254a27a44e990c70b3e0aac4c485bb070a081c74e50c793224a944f492ab13120ac448689e701961a2c2cf90c724e626a2955d2ab247e266a955c207254a27a41c285a504da16ec74e5003a00642aa954c175234e13ec7fc81ab083f107c0d652a781c246062fa9180a54b07b47fe92a38c5a322a8e9c08923a54a863818304a53f085406585c90f0e421e84380eca53b0cfc94dc6150c614a66293852f05ba46f294bc8a9114e00a23fdc7fb0ff200a294ac15f21ab079c86a5293877e4a2c61652918b1610c26e8c5c702911a7e6e0826f1ba1028e01a82110d3e028a947c5a30b4a2ee2946c5330a4a16d2945c5310a4616d2916c20324594a26874917723114a1e1cf814b1e3a4a1630a831e995b43140d34c2d8a0e1e4250ecc2d143a32b2019c033031602aa941c37516513e9e1ce839f05ee0b5a730ce611f0612247d346cb8b961b2a2d6c5830b591df63be8c52a50305d40f784f903551e4e2708792a24b43ec0b98f93224a06aa93fc613094949f61a08ffca4f70e842e98688a4f307ac05a81ac82fb15941fc417982fa05e2605cc9f191a122c6055277850e31e293ac5510b6949ce19f912aa4e30c941d9526f86760eca936c17f0c960d72935c79f0e2a0eb286dc38109de436c338526587861544932417982f200a291bd2370a7502ce0bf80b2a4d3004c01281349f8f003c7e35267853645da001c5050a02000a932c58b0a75161601b925f1fde0f42212c5050a0201fc2c28424a4c7149c2dc4c6b8032)))) (q (q (ReplayFast.packedGroup 6 0x207c1c482ad10750dce05d82af06e602ec2918531055a16e21b9c197103e30dc45580bb1152027c458841309ce0dcc45688a9077e0f0c45283c90a0e3dd21b9c3bf07820f0c05e8f771f1603dc6c484031149027e27b8c3e812f1eac1da83bf07820f0c1e280bd09ee22b445883c908263d9c7bd8f731be20f9c1f2859b0b3a11b4237809f012e002a0cbc0bb055a02ec157883b09a622dc45a8c371156148c29885b703d60f0c1e28373016605cc45888a9032e168429583c30826113c758823b0536383407e8ef086e720ec45b88b50d16171c44683731152450c80c878311621dc425c84dd0cb9134e05d82af0786469c458883b186e22ac45a8cdb09a622a414d85a308263ac477d80fd04e23812269c3c3234e22c408088a90b46104c7708eb1045e36320cbc8b51076148c29888b70b6e16840808e6b0c5639e205ec3bf07861e4445440bb89a6335c05d8cef017a14d429184fd0c1102f66778023002a2054155880f0172081c2918531077e0f0c41485b917ad02ee2698cd701760aac05e81970d8e026c42146c7986e211c066885503c2214c2e38c29108507661e183c5111e02cc4624197817a02640c18023002a02e40f084dd186e0f0c1e281d911ba23dc06680eb0d4e1b14926819702d2227c05988f483b302f404c81e109ba30dc0ec87cb11be2284066816706e21b1a3e5c09903c21a2c2d09073199e22520ecc3c5078602cc05e8cef01320784688887d10f21a2c2d0838903b102ee26980bb19ad1ede757823d243102ee0c180bd186e008c00a80bb055613dc2918531077e0f0c2dc87b7108e2144421841301361f2a3dbc4f7077e0f0c04c87b711ea237446a84130f9730b46ff47b7813213dc0f084dd004e007401180150f6e168c46688d1119605a406680eb0d4e1b1486887fa8f6f141c70440bd986e148c0118531002a0f0c3e687d905561edc05e87b301721f6c27b87cb0b7245d43ea47db8f6e1f6429185310fb616dc2d087cb07864a4c0508e08817b1edc2e38523004614c41df8015078613f427c87cb0b7a02f43ed87d50b3e2f5c80c841304f6381232ec5a10cb936ee0e48ffc99af134c66b8dba9c3b0efc1e083c51f2e3dbc2428f909b771f1c3ec8c370f9a148c29583c1228212bc3e9903d0f5e15f41f1806b0af2360a66bc4d31b76335a706c3a1054245cc0ee4dbb87660aac01180151b7602f40d74dbb804e005417e81389aeb148c29a860899af134c011801519ae0aac05c4d6da42601a48124d118706081c6db4cef86820eca66fccf319de33aa61fc3c3078a30fa66bccd70556336e29185310b71335e1df83c30f2220a4013801d0046005481e87fb00ca04d46b64ccf819a171c87148db9056236c4114c99877e0f047cc84031f0d320e1e488ac98cf13e425c4a6b8c2612bc8d644d3986e22ac3e2903d09a629ac45a88b70d160efc1e1928b1152167c6be8d8d221210dc3fac78b0d5a03a2269c3c3078a1fd4458864109ee134a3fac7c514d622d461b88ab019a319c833874b0d5e03b40f287f498cf009c00e8023002a104c94b4c378baa0f041e180e108bd29ae3e280650fe923ae7d484891cc5236e3ef801d077e00543d9806f00ce22644678d7909123452467c487090a343244cc3bf078a34446c8848b1ae91a661df83c50d320f2444c88cf11b6236426f84671ef9233e1e483bf07860f8c8d088ee91330efc1e083c51eda3da42438e3e8d330efc1e083c511a2232c467846707c63e3a25cc17521cd0e567c28d79080a3db2120c241072a20040f281e70fa222b41588a6a872b12e40e988eb190609040ba88e302e622641ca81650d321f4423088cd14d6235c2098c37019e0ab44334c3798ce425a34cc4b902ca05cc44c839502ea238c2808241035e074c4758c83186e16644768c67023a071c34c878b0d7a480c45683b3064a05744004c8387820f0c2e085c708be235a61bc3bf07861e444664a6b8a4614c41df83c314d62332120c0fd09721f4412088ad186e319e4438800986f05940f4817311320e540e988ed02ea238c28080952171090625c81d311da02540ba88e30a0205cc44c839502ca30dc85c81e5048130de443824091db0f041e180cb019a319a25ccc83012a200444384b9115a0ecc19280fd0fa2019484744b9919a439c4718c83186e4a2c476868d1002079c1c98887012a14041e183c509ca32643e888eb0b3e427c7d58fa310ce12e420990b911ae17546674c37986e181443b488787820f140a08143110d333e1e083c3018a117c46b84131199330e0708fd6993323b4291853124f2212c46685bd06fe16947b14c8383de06b2638c2cd2509221e44384ad11c1319e46b8fd710cd30de1708027002a04e40f781aa982b05bc09781aa97ef17e423e4be3808e3ab25ebcdbb22f92b761c08104945704145158adc978b0cf48d14b2f8aa216e22a9c689099a154a333c6670d1129ae2dc879082f705ec8f64a598792102a511c5870b121a224bdc9ef12f604944ce4a1d9d4a3acc2448e1c94330534053491b8be2120a2a1c6850c6114fe2a1891b1d5614fc7544a0f8bfe180c29d4a05870e2cba053c613095101f603e80a6937f00ec1e849238be2499240ec241137d1cde33492748e0f1e947fa46fb8df601a403588fa8df7248c03289848dcf187c50c464984c219241b046d985c2) (q (ReplayFast.packedGroup 6 0x233446b8f8d11c1090629182e10a6a30fc30440e78a46013c04f826d0a6216e400a802705c204e41df83c30fee230445d81230b46392a04fc09f003a0054039409f802a113c01382e10272141c535801d0046039c41e884d10961f8c09183b508ce214404f8c670f8a210a073c015004e0b8409c850714d6039c63383e9208a09021f4c015004e0b8409c8853078a230c3fb88c1118a048c233862d1c65090600a802705c204e409a8241079b0efc09183b5079a019c3e984670fa90f364678d14876b0efc1e083c51132393c2018e42826b14d429185310a562004401880708ce18b443340e7802a009c17081390a0e29ac29a85230a6214ac1e283b5026a07640738801100604948a488a9100d039e53588530f66047c1e684b911c2221c3e8850302ba019c3aa86bf1a2a039c86e43cd823e29ac1e6809f07d223bc42a87d287d30efc8c183c5229223421e6c2e11ae9076609a8015004e0b8409c8a6b10a60f1446187f71182050c3d9811f2292057446281d90d76027c43c836d0d8a19c446443b5802a009c17081390a0e29ac1da83bf07820f14230882b11861eb43fb88c1104622f445d812309da229468a8e471cb6394c20b841500620f34235846907d120ae2308015004e0b8409c8a6b115620ac40048ab88c2005401382e1027229ac29a85230d3222a604f860890570efc1e083c311ae2334470882b07c6047c7298e4d086638fa452c853078618b4718480b880a3c6a3d7c8a50f5e1fda027c80b002a0074039862d009d202e4058853003a148c1df852b002a0f0446380730afa01ac4508d588f5f01a43d748a580d601943e348a19ab610046b1488d8806101c797486790a60efc1e083c51e563c7c2018d5c90a7214c433844f1002223400a801d00e6148c1df852b078a15f440585790a0e227e6bd8d93090a3672429c867089e2004298852b0a4614d41e083c510a60cb43f784ad1006223411f80690f5e11843ff83e30afa141c70e47e18a6a148c298852b0fc122562e490032405223e0398d1a911b219c3fb488383963ff243ecee9189d21e60b68167118a319c41148678672214a42fc6150641215627180671a2904d60138015026a236a25cc393073212e2429c3250766025a423c325225520ee1b383ac8feb148c0118531077e00541e185b90fe920a60f39204903f370c6d848159af236042008d9c8fcf0ab43f3480f8b92171c3f38c370ffd1fd671a87908f67077c0f287b28fb732943c747d9859a0bfa3e6c7ff028623623e5cc2d088d1f162918531077e0f0c2de91b5185a113a378c3810de11eae34691108eab0314476474587c6136a3a0c247051d1b1e34785e08cbb0794032929e8cb71a341d445d98c6a1a3432d459d8132286a2cdc27f1d3114e601e854908662f9c84544d38c2a0c7225cc0bb10cd11e60b9835888e3140c280847888df2b7451544479f3e111c7ba843d1be5111e21a8446889f113c236c101009d113e81e804e888f110c6ff404f8a460efc29583c1009e15f46fc43ef859a0c7418d867f218d013e291852b009e14e41f7857d0837487c11e82371ce50fbe2279222809f0fbc027844f1b3208ec695404f809e0cf46af43ef809e0cf41f785230a563a3411e857d1e750fbe291852b047208fc2be8eb6809f0efc0278d771d4a0efc11e844f1f01013e4398535004e013c20d888305b63a1c160888f1d320fbc8a9441b809e21cc20d83370fed106e7468e9908360cfc04b441b90e60e8c1bd91d719162322027c04f10e6106c22382e9047a113c7ae441b809e106c11e8239045e113c79d830b1dc9113e291852b0af9111e2238027002a04e220dc535004e005416d841b0272111e1e28f0d1c561224460441b90e60ba41768e3b110621cc160888f0a6a009c16d83ef8a6a009c29180150c1243ec09d404f90e614d4013804f05b64532027cd2b089e357c2a4844710e645341e083c5095a230c1e18d871b1e35fc3d68535004e0ed418582dd1a7e0d1402781d908e2119c1e987191f9e1a4420d83ee889f0f146c788730a6a009c1e082e51aa20b6c16e84ad068a230c0ec84671181111e018803d1a550f9e6bb8d87086a366a1f2c68f0f9a1ebc2e381e719910dce0f383392409065e15e82b7074602ea05ec1d10272459a04bc8a507ca02f445b809f1162065c45480bb10be118445a88ab082642ac3a2874106e6207c27380970b32320c223437387ca02f445b809f116222a405d885f219222341b9908487cb03f40cb437389be22b20cbc0bb057502f605e88a90c9e22d4945859f0a0e22b40cb881f077e0f0c1e28e61034a3e7a05ec8a90c9e22d4945859f017a02540cb881f18ce22c427280bb10be0f0c7d184131156118445a87c5114a1a2c88f8c990fe9065e327928b115202ec42f83c3078a065c1ba888d01660dcc45588b5216a11843e24373916222a427880bb10be104c3aa8da2832f22a445a80bb10be42d43e2819708c222aa0cbc0bb10be167c2e4868b09e20efc1e183c5019e41d445880b3111a387c3ce879b0e921dfc26d85d9114a414420088af095e3e0a05dcc370176065c1b982af1156207c45b88b50b8e1a2c1f283e7111a22a4278859f202e387a1f3c3730176065c15788b7116a0f141e180b31162207c1f2801d002a009c0118c37115641d494b43e58176065c1b982af116e) (ReplayFast.packedGroup 6 0x1494299820304920dc42dc8ef4858721041028203077e386c41c80270a4a14cc2dc90a1109e139c84240b983b6081410183bf1c36009c01080130f6a1f0405c866083b7076c07182c28cc3092433041db83b6009c06583b3064a12cc3cf836d10f6092c35d87439fda1bcc3808027042a038c00d801300da1fa43a1834723d11e7e1df82050406386c259879f049621fa3cfc3bf040a080c70d8871004e00941008013042a225c09d81251c220ba47114755842a01943a183471a691d0e0138201040608540328d3283b7009c14881da8dbf229c15887c88d8f3efc76c46bb902e0db44374699896621ba338c20319da3a02330c20306e2373404c80a10f91197e1b183271895176e100865e877f0efc01382910bb60ad232fc1011a71176e1df8027052214942998203057616d407e828e8ae7009c29cc291057514d60138291056914c601b8c5281eb08041018ded1dba3a7407a822f1ae114ae0f690c08a4708547f686df04850efe25983be89d347dc1474417840a080c20b44b9846639ca259d23f040a0d0493482fe86d712cc1b58839070620621b5c36b06da2032259c83310e20dc4409449d840234e2236c68d249111ae3e187c106ce1ec2234c5c71d2d113e2ed904f197910560f3833900450d962bc8022826b07a4347813485970b2c406836710710b2e1b2837d1031082e0f49204804f009c10582ca87cb08041e6c7b7211233aa162cdc51b6a08bc678420b84160b121e1c01b002601b2161c01b0402004c16183c18a4a14b42be431b86d2470a105c5330416008421782ad01fa14cc29285b900263efc3e542cb804e149429982010a5a080c16582ad0b72210407e81010afa39d2165c027058b082c23142b3867248ea105c0e10baa48b2013c20b004e093629285330b71082e013820b056609341018027106203f46f6424d804e20c4105885d06ca0dfc42d83c310d9009e105885d058a21b4013838106d22044165885a804f21ac162886d04162174347802710220b2c42d824d0c6e19643cf8715197a082c42e820504020c943f2832f09a62162013c2c510da082c42e802710d20f3418d40278416217443582c510da1a3c013885b0c6e0f043ed43cd8f3e1c543c743bf8a6e1494304431b89d21762165c205040611e2162c2c5102221ac105885d040a080c70d885b06360efc165828f0e2216643bf921310c10b16162831a878b12741ff431b84160aea162c0250406004c05a828f0cd241143028138841707d4105883105620f9400d820100263ff431582c380da34e2126c59f10c5082e3f2824b10b20f941e2885b0f520cc410583e506820f3442b420b840a08041018e891dfe3bac1058ecc84970cfc102820111060c6a10cc68b0b421962105c24d04960b14161820b041208621f2c7e5082a0f9419f885887cb0f1442d844f10ae0dac418801b00260ac403687b900ca1054102820105820f9469a862b0462354a227c3410829105e6a583471aa51056102841510ae0bfc8959268882b0f1442d836d225620421f4c1e500ca05621f2c7b9040a006c00987e500da019468f43cd840e0f1442d8205067e21641608e84878b081410183c506b2072493e43c5840a080c29b85251c361822013c17f004d0f0e10282031c350f062778864877f1a3c04a82ad10c6204442d836702ce286c2768864876b0cfc8c443a98cc219b432f43618cfe36ec1ae424187c61d0c3ac84510cf245ba0ecc121024628520cbc49718c5057614d82b48293188c34440bb810e41f2059c48b09123cda04bc6110ae501ce3468ca5075101be1bd8a4e809f0dd45734027840a080c325836080471a3c664401d803a359c2028f4c803b100c2008d6e802b02cc04b8073089e013c4298027003a008c00a806f107a29ac46187f71182050c0f392050e1e1af40ae811d0242065c411406f80e629ac05d80b3012e01bc02788530a6a009c00e8523004614c41df852b002a0f041e181d90fc2203c3f587ff10060f8c1209205036e078c0a487df0fde02d419e8dd90ff63ca421b8f1a848301cc05d81d90ffe14c42958a6b0a4614d440183e30fc202cc389874909b61f9a0ecc04f10a6025c0f392050e1e1af4039844f14d602cc347806b252a058408e8143110e2134090882d032f141c82240bb88c202ce02780970d1e214c0598c3701761f1c45e80cd0f5e444209ad07f240902ee0598c37012e013c42980bb0af20f9205dca6b009e025c347885303d24814387907f0d7a1f3487a87fe8167025c1d182ba812f02ec04b8cef002a007403885230a56013c2be844f00de21cc3de857900d2141c05940bb812e02ec81982b10a4614ac2be807300de007400a88350682223a04fc06502c101ce039809f04da141c3fa88ba816702cc69740738782148c295804f0afa0efc00a801d00e6349c04f8507026a15e4059413580d604d2059c06f10a614d401383bf07860f146b18d931b1635ec6ce8485096614e443b88e31aa60cf405982de826b027c1368027003a008c00a85070fea1fea073ca5f0d8d027e136846d032d01be53582e110a6009c00e8015089e04e404f806f0a0e039c1208135079a1f44443806721ea1d540f290b281cf113c04f850714d6076463383e8813f118400a802705c2027c136844f027229ac02785230a620f041e185070b72039c120869911c6))) (q (q (ReplayFast.packedGroup 6 0x12041ae44b3813241ea24ec55b0862164c33540df81be00a2237c0b701620932235c0852251113e25290e90c2e0b6a041c08323a1105e345859f21e50f960918335028646541d343c3827a17b42ca824a877f15a49174015802a283a1ddc01523f105e600a817886e30054656436b802a4312069c01501a50d2e00a9244868f0054840431b802a4952182c015228d0c0e00a90fc85cb00547b540af802a02ba165c0150f410b0e00a9012857300543cc41b1802a06c2128c0152001093e00a8fbc849b00542df4029802a00a2125c0150a75009627c914080270094009813884930814100833d09a5083e7628edb1a3907de0ea8688838f1a3418d416f86fe196a0a3c3a308dd051621b8584827707a4611406d80da34da07ac33d18e103960878fa681b30054148802701b102f62b485fc817317c4630406d84723b52010c363146d006e0b791f2801702e401080f5016a02f401080f5001602e405a8203051e166400d806d004e220444488850d1e1bbc0db80e4801702e401080f5027602d400d800b0a4a004c0a28db7028e22147df8e94828f008407a80b9016a02f20a2c0f50172008405a8203051e166400d806d001608b411880bd004e220444485c9089d02f605c8205004a0804009861509a60c8c19e80bc81eb01b429a401b80da009c14882b50036009c0a2824f01ea0084071800b0172060c10285250402004c05a82151d8e39b46e382c10146152436341458016009c1008203028903d603680270522452a036c01b0016009c100820300da03d41248145842a3b0a07ac06d00420ac400d800b004e081410082151d8e0b04259883280db02e493980210562006c0058027040620dc1248e7d040e1a62010c3bf017215cc895800b191601d4317849c8037009c148801b00420ae400d806c8043080c10283bf1c3603d404a802700361f04065800b113a446c01040f5840a080c1df8e1b00361f040058027051e166444e85c924560086036888a8037009c1028203077e386c44e801b1116224400580b90a4a0084299801309fa118421788931f7e469c7a388951135006e1028203077e386c44e88910016149429982b1107216e42d180f48017002c07e80150036081410183bf1c36051c41c81c7068e210429985250b7202e400581eb0a6e14b4009814509f63efc4249237238e0f246e78ef9087a3bda0e3c01b028e210429985250b72081429b852d0026071c7df8849238e0f2478584d91ba5071e07e800a828f006c00580270a4a14cc0a382490b7203f41018db30ce1051e0a3801b0016081410183bf1c36149429985b91122168c07e867104de09d46e04147801603f4469801b0172002c0f583bf0a66093427e8145835e06b479980490f21006e005801b028a040407283bf017204ec8d388f3040213f41e08d4109be239a072c0b9016a04041df813b04060a3c15885250402004c07284fd078235041f288a31f7e10ec22085791ef1039601385c90b323a5c19c833301ca1fa20a2c00b077e080c07182051c36224436f836301ca21d209dc015077e02e429b85250a6614b4799923709f649e200dc00b0562081410183bf1c36006c44588b3028a0f04080813b1145051600582b10fe6006e01381e7101217240f381b70172002c05a8203051e1664012801b0042004c901878b0e921fec05c80b5077e080427e83c1020211841f28d410876419c3fe40e58c0a0efa060c06501c9002e2b9800b00db009c1028203077e386c3e080cb113a092c43f8fed0dee1ab486787f0801715cc25983bf017215cc895832503da4aa40138399040a0804060800b0fae23cc065850102da01b444486e711e220240a181e500ca4392036c027040a006c100801300d9002e2b980b922560304013820500360804009800b04961efc036c2c1042a39a43158ecb047a01b469a400b8ae6030405c83bf03da4aa4005814503ca02e493987ec828b02e41df81ed2552002c00d8203002649cc0a2806d0fda0ba41a380651a39051605c83bf03da4aa40058027019644ac19282050036004c939806d0fda01940768d1f0d520bd435e815e8017005401380cb0a6e14b42928533246e02e4895832505820b0c1608027073208140fb8201040608547f68c491d8239a476486f30dee0944127834b041e08341dd8701038e0c140a381450c1a182c00542c3804e032c05c912b064a06d410a8fed0e060c0a060c0270f76032c43d80b90ae644ac192824b0e8621ba05cc3c10172176c05c8201078634e205cc20504060efc70d80b9103203041b5881306c6206c15883b3058619a427442c390260d8c40d81db8c5a4502060c0c1040a080c1df8e1b0172206441781010fba208409dc57900d6105a060c02705220aec05c87b1040a080c1df8e1b1032009c100926f0786205c3aa87dc8173081410183bf1c36076c05c87c102760b0c1e180c109390b0e01380b90a7104ee05c81db05961eec1618205004a004c3e7813b024a38a470b82e50c5647ea165c02701720a4425982ba858702e40ed820504060efc70d87c108d603061b684b30f7502e607e80b904060f0414785db0182080408083e503223502060c669077d02e605c80c10586118442240c1877e030410282031c36009c1008db306e219841b582cb103e222c10a926f10fd19862928533040616e46f64371804e) (ReplayFast.packedGroup 6 0x166e140859a8d3f36cc34f48a991520b0a459c125024625d2037c06f15c228541c08af68b6716c42d9406f80de2d4c1c38a2e80df0de4037486f83a221ba089c1131e3922c630285ba915f3f6409c47d18cc61b9c15c47cf8f9e1f4421e84431c8116de2a88a230cc616da454c21f012d226644c88a8915b164c21544d189a24602455ca61067225fa454c99906722b82453d1e30be6203e08b8113101e0b62452c5930861228e19b83331305227619b83330652268a44dc9c715d6047c51e4899866e0ccc4de4897875617b22c9c58f0b25224e08f815e90cb07ac824460b8c16219456f4891839e49d23eed1a50fb9223e35e83e891170ccc19b881c91130e7c30a8a22910f147460f45a790fe169a442c6752131211643f87e2906f20dc53d467d88a619f48b2464786720cb44d745b38b662112216d1d9085e10b432392b08bd30d442f482de910748344c348818672262a43fc5270a3e15f241ec83d14da0cc44c1487b82e6212a3b7c57124da1dba43cc85b161a0cc440e487787022c9a43aca2914ae0da451945b98aa2288c2dc48738a3a498a164c52f059121c6008903a85db0bb417a82e91c590bb678282ed1c7921be0e581a68a530bd429444b386fa12ca249c5cb09250dc6005837090db3a8453445ad8a8e16b220bc4e5082d113e2f9844e90d71a3c8134535867e14d240fc5fb103d1b9e10986e690d31a3486d48678202106a2cec37d0b39217679a885c90cb0ce44cb4863863e46dc12742278a4e005c1134347a36e0d1a430cacf064e0cd44d24849867214dc424485d937a0cb44d3485b86720cb44d448599ab2110c6b24849867221244dc485785a20d6242ad1531c763a641768f02809f013c56a402180422812429c24d095121461b38b36909f213467c84351a01213622184371b19212e046826a90930d9c3f3461b8c361a22422c1b10cc61a22421c08f085921067d78226907b0ce41968980907304bc09880288837106c9114835828620d241bca8b070227d241ac16104821ae240dc81b106720cc74d82391add20ce11d823f1a4508b60938833046608b45e04833824e2f241178c2490633a3479d823d1abd20be11c822d1a7d20b610982250dcf049c81c45258a4a1b9a1f2c1e707c9135676782371ab105e60bc84d4905709c46a4482383a2024c127481f86aa045c16f481b9aae3a2411e8f169033375474482711dd50d7e1af81770f620d6a40bc7c903b9204e00f8c328d2b358479f823d1d1d15ee2a086950af5204610a90108fff1ffc559480f873a0772404d22704fa489c1398ef2900334c44008d4c84ef202468e82771a452026139827d1a91201e7ec91b0900739c4694469f9bda1a7c13a827b1d011e866de87a11bd120061378d708fff085458947fd8b2a1a223cfcf5f0f3e3ae23fdccf11a4209fc6b247f78fee37923f5c87d0fd608fc11c8ebf1b7e09e473f449f80be127c0ee47f7887a3eca3facf191baa110c78847f38dce018487447f19d6e08fc69547ef844e346a3f6c2251946088a3f5cef10fd609e490547eb9b6a09cc6e547e982a6187c16683228fcf14dc4be47e58c320c8a3f1c54b0b71020e02280828f93005c3e447e193de25ec4f347078e0e3f823efcfaf044508ae81c822a8fb71f6c67b84071bf91f7681c82288fb737bc6fb840519e9053679c814c8c3742b430d824a8faf24c447f832f125d1f5629782688fa717d463047d1a3ca39623e7cda71b5e10d46d447cd8b4a27aa1fec3bf07f9187630e8e491a2e100c72a461d8c3a101c2008d0e8c3b34342028e3e8c33187430c824a8b27164c34447cb9a563adc2038ea48f93007c0aa47c78bee3ee231ecf9b1e1e35f42008d848b7b16f431e824a8f7b028404e891c803b00743de8f448f8b381c8e78df28f87023c61941579ad6055c71d47c18426049c2fb83171446092a3ddc7c10f7628b23e0c37f06fa29123dfc1a3033a07723decf53080e35a23ddc389168d127e24f83fa81f3043c01440f181f203c40ee47b98f721eec47f812511f11eee090812312311ee64868937023e24823dbcf3105b2052c42f47b58226055203ec03500f91ece30991ae8f6317dc16d44d189a207da3d7c35704d11eb677383ae8f530d5c13541818c8206023d0c27d0f3f09ec704479982ee00a23aacd6b08063d423a1cc7902351be612086f886c30b341b04703a1e6417c7fd46f389ee1432377c4a109861314344805f22b115262a4919281b3036415446df898a246a363c01f02711aee06685c720191a660f69048833306645448a830b3e2a2a0ccd17916e216945c54133833204ca338c05f07f914a60c580a384f6028a290c5290a4215f22afc55f0a35198640e89e906d226da32dc29b051d185e07182bc8c1b240419389048b5b09cc2d6460b866e0ccc4dd45fd85360a1c15b45398a7229121eac54100760f522edc00d18d501c601f8c5700e116fe29785210b7116160068c568ae70a1c8b445698baa0e84953455b847608e48c7453b903e3b0c6e382711cd914e68f38a2c8a6f26c44b7836912e10d8619d836111060c7a29ac883250914ce1a092168a5b181c300824a8a4b45dc87444fb821e0bec09c444f98f20b7a0a6c44f029a129a274c68b0b3e447a26fc59f1d2d13662e4802289031534304405f80be45521aec09b1fe505fe0bf864b09ae)) (q (ReplayFast.packedGroup 6 0x45ac1e2845e944b25fc1a082bc86270c4c11246d78dae0f32415ccdf144a09ec415419383c2026c0c948c39186169453644ab9f761f7c0e884aa959b1ea411e8bd684cf1654133447b88f613fa546d28f173929b62d18b6691930c2c4074351861a0d440ee47cd8f9a2322276ca0109da2a62400cf591501126e24d8c608ccf17dc4008688878321fc1e0854b2422169c0d8866693d72bbc576859f15d1213e240866502790ffe1df83fe8ab7156c5eb47a9909e27aa194c23b047235ea0fbcff706660ca4586408d811a07dc2ca87a89307260c57447fd9c4e3b8c2448ede86af07dc1ab87fc94d73c8c0598e3691430a046914843811e10ba34ac8a10d291f565b58a870b462dfa1a8c08d06a21f5416e44c98992210a534cc63055208d48ee47f78fee3d3a530ca611bee383c21f8e0a94c329847c484411f59298622284431f0916de33f85b68bd3077408985e894bf3cf4187926c900710d440149eb9afa35cc21e8cf4829b43a40a6447d88fa204a3d8c9eb0f6125c67aa8970949f121c78f4799802a06c493d46fd86b21bf43cc481784d6212c0448816914322846ce823b1a5928de7e38fc9026e4a42515d2750c46288a124c2490a5904ce0ea8132839b002c0e648d79fba235a2f4c08d0bd10a9602c82a490d31a349234865851a11da411c0b510c90a9e2c882a68f2313743c840f9840a03e23dbc5f30f6d1be62e386f88f8308143e04133839204ca24ec0870939170e0f388688a37170c2e2851a8c33208c30c409383a2075c0494a25a196348a50fc383070e2a6a50dca65142e0e2457e4819821e45b42fd82d684eb206413d82748b1b026c49343c38b1a46ec84d42d98b1a426c84983c32375045e16d82d9022e40aa153c2a72125283e0228acb02710b2e10981270595281634a88d308822312447c68f075e0acc38781c1111d268e7dd8cc313450a9615282229063126c24c883093d70e7416b405780ae45624e1c1ef034d093602f8918834304c412681a0839b0d2c0e649b983de06b47c9884a9363288c2da49af8592221c2a8926523fa117a014c0b1016e00a2097c213024e04ba4d2cae3165a0db451941cd83a607340d34877811630ca428c68b24650d56186830f06aa07dc0ee453995ae14e45128a448a730e1c1b68b36828f14e44288877068a0dd429c4105968a2e2c1c08a42809f08c46824021809e04140a38020934745dc111922500b2117a027c147009e041206fc0db01bd264e5708a2f06da2ca24c1cb3f06f228e24bfc97f112218b42d9c00b0cd216cc4c0d1db08c516ce18d80330b6525fe302862d0c4a49d40198a229027411c649447d88fa40d440991968d8f003c363497d992630cc3c48fc68127024c126497b86d201ca2fdc5fb22010d560ee835505b925be50b8af109ce2be2497c64117ed246625783fa91ef08d415d485190a22d1a47ac2f700ed23ce15482ba8bf3271c032895486b731e408d835b06b217e48c5481f977608943ef881f0dcd23c604d80e88f4b046c8af87a4901f203c16d48ef856201d2476c2351f76330a3a1c7432271239e675823f1b7d060611286e70c86084c093822504461f7c373801700320602471d01f1afa111467a48a1847208fc75d47af811a1eba446c10f22a11b5e36b8e00906f184c8c247db8662287a306c60d0fad18f62f984d2872b18f43ed844508860e52405c3f907f6149c5f647bb8f7620da3dec80b111a228236bc7bd0dad236e6af88db1e410d86308836090c32b3c43089bb06562c22470c96b065e27c22abc55706720cc4580480186a6233a13bc2771001237e2c98fea8423160c10848dd888635e246dc4031e591ff689187fd2269216642c8cf090173c944058d5891b3160c623482383ae208a3f3c7e711b211042218f4091b3378c21f8dde91af440463c907691ab00c401e8d2091a73c946ac823d1d15233605b80b1068d1f9e7938f23088a375a3bbc4d3105d08462a3877704211f762fa847c8eab1d547a4412f825e0b2a29bc5370fce270c1b389b88857234c132913d119a0ecc43f82bd119611848ed80fd08561f7422388828fbb376c46a442b989a3f74217842b1182005c26387dc91ab2a0c53e8a91130e2a3452f886a919b2334469c3b3057a476c468c6690b75191e3238b1081432344050809d12412346524809912b5233e2ca864c919b23342cd456d80c215b2466c0fd24510f0e08982da8407080c1e148cb8a9a4712462ccf11bc208f46da489d8afa159c3f8483189a207723f8c4b91da1186630c83208adb46241fc915d0ada0c8211ac5d504690d8630983fe84cb20c43f8823b113908d607082a88467231411a823f04663722113c29b11960ad41b08265044e098a465c29b22b523264ec85a113b5231e2c88595027923166f08cf1046e3712461d17b16a117f607e85fc84eb09d473d48c1857a0ad407982a8917b42341f4489d84723662417c89d105e26541968992905f0ce41988acc897320bc25c48bb85ca0ada45bcfaf20dd15be7dd917f0955129e7f08fbb094a129c2b7917e916b16842ee48ab8af2358a25cc4b91a550b7608982dc9147228c45546f58c5a00ca149c0cb042a0a4c37a86be9153185417288a890eb2dcc59f838114711e8659c8b5306ce293a1eec3dd10ea31745b0479f8b3e484a2cdc79f0b361e821eec3dd10e9) (ReplayFast.packedGroup 6 0x1f344c641d583aa1342072c0e50f8d10a62c8854e80a32cf4028433183ce0cc204bc0e1012d0c3e342830e826703dc09940db81b610a20bbc17710ad0e7e1cf88a8873b4a344d7435f873a0d7a268c1c909a1161e1d1884882ff13e40bf453b83be07840f1890489370a242a88c3a8737181444c40d181a2126c302839a8937034459f80131472078c5b88599243a161c14480d1167e2dc40098a39117216c42cc907915661f4411a439b84ce004c4c140d181a201d41cd88450b762a0c068849b0a76004c36b45878b8e2da229dc39b1506034424d82b70536161a1cdc97f07650b661558ab281a30ac40f8839b150616ec2df9217055e14cc29d907101a20b6229dc53b093709b424d453b8a7601d42c3c5ef105514ee1368873242e0abc2c3833f044a14ea2c3c33f0ffd14be2c385d689070d0415d412b82561a3c3468ba682572d443458b5281f704ac260852f08ae120c07d8114851b0a3424d4561802616ea24dc5bb0026219202cc213024e14f402c805d0f7d0b1e2f8849a80b7318c11a805b14d105ae31c82c702d50a9e0f985c123b5099e5b98b3f06f62ba2044c089054e099c313445982e620641ac4203918e080c22c854f853e15821aac5f706a909c601a827114e9138e2758e1e88d71f248e943138cfe1b9c189430f861e1ec220fc06b03ce1a3c2bc8ee706610f0e1e187a10c0a264c20f8a2706c6285220fc36706f22b621fbc14303be138c2e681210bc50f163bf8461147221ac52343c3878647ac51743c387024a0a1ddcd8304723cba1c6c551029216242de4133807e11aa028c7a300a20034099819f00a50dae1c6820a86af23347da832084c712a4005846f10dd005614388f28027004c27e8015035d025e5348cc2802b098c00580970026322c28584fd06ae3fe48df80b7035619ac24e81d306d618fc22f83f700290d5e27e80972412098c0099281093a322c28581ab03a6117c8588357077612bc53443bb84c6118415b43a18a9e0faa134c5030a022e7a131c463002613f407e81ae812f13f400981af01fa118c00984fd035e0a340098c8b0a1613f40d581d503a606bc23083c50026322c28584fd0b163ccc0d540138026025c2c58f331916142c27e841f0026025c23080fd12f9025e64580130a1613f404b8461200e03f40d640978026322c28584fd2552436433590b111be18fc79981ac81070a6c68d40138c0a13f400980830cd618fc3018c8b0c46436400591bf0586142c89286290d8e12bc951809720ca098c05a804510c6268c23142639f6a0a3c942829b102d025e6028097123211848778d1a8107322c2ff80132546002c33183bb0dce18a48108d1a8027322c31680130c0a322c28584fd0c4616e40ea81ad01fa283a009d12b0c0a322c024850b09fa004c363912520ca188c301826321b2020c6168fb50d3e4a145318a7d14ee197c53740838106448450780f1821603c2131c26904c6149c2c883a105850d462c68a8e85b30b641a883c28cdf089443346178262012a1aac355101d17360b4902c8b83130c8c0458f8c26199434440e781ce25aa198c339075d039e198891713ee27ec07381f513ea310c1e4927d015a01dc03581011a19124e0a190f48663377419880e793e6079c07389fd14020ce4414870f0d7a27d41b2c14324350cc615783b3122e01945008341066227d403a85790c563662198c91700ca18bc4fa807500ee02b42bc8d1681cf27d450084af0b1e245c23089f901ce15e4157806b13da033c1b289f10662148a1b2c33f2511039e257858f122e27dc500846113f207cc4f981e701ce27b41b2832511c215b48dc43658d1e0ebc26f871314061d24379849281cf27cc23089f90b8e07cc07383a101aa170447083648b8312bc8dc87f300c215b42fb83550fd248f22c7c61700ce038c50084af0c26039c1cd91410d1201d456a85790cca27dc5008a030b76167c3158da089bf171c26f4493a15627fa073c58f01ce11844fc40e792d6124c25789fd01ce15d450089f50b8201ac0a1902f22e21cc433787850bc1163e4b58493095e27f40a189f5122e019c0f2858f13f2033606687a704821a922c7c5d5056d124e073849308c6173405f913d08aa27dc3f18446892727d44b589fb01ce040489e89f7079201ac6bb40e7892625ac58085cf13da17344fc80e70b1e14bc28f880d015a01dc30488bb01fa27dc6218a6c892725ac58085cf13da17344fc80e713ea1a1c34084af13fa48c424940e7819e28044fa85c101cd2c064b58a0113ea170458085d30ba227b44fc80cf1612039e07388370c0a27f4501814304821a2c3c085df0b3e27da584cb010ba227e42e989ed0d0e1a041df896b13ea2c2425789fd092727ec05680770926245c0808c430c392c2658086870d020efc4b589f5015a01dc6218e5096032c044b5880d13f600542968a03015a01dc58484eb13ed2c2650089f50af2398a073c325140227d42e0834113e615e40734b018a0e25ac4fa880d0a5a02b403b85091886394422c80bd0be2481a1b2c36513e522ee2ff860311752be62c58b2e8b07160c0f8839b115d160e315862d00820abc006833f0446106a12bc58304ad1c6e01b871b214d2b76253909d09492b5e22184351bf52b5603a842a87b304541ec4acf89f24432536cdab1cae10dc72243c58b0a154423188730b72))))) (q (q (q (ReplayFast.packedGroup 6 0x6d602f83fa82df26440b781b524e205ba0dac3391561064e1c1865e82df2af44c88103125a2ad4033816f095e2b0c24986bf0d561dfc4788a0b00262b243cf8ac682df040c496816f15622ad44c88067158e064c564859f036a2b0c24986bf0efe484a0c9d14109ba07d44c88103125a49f400986f3154e282c562811f11e205a435386c5032506d60b78ab122821374081892d1322019c345859f036a282c1c7c8f10d5a09363c59057049906d62cf816f1562450426e8025158a18d4126870903690936345879d0cad06d63098103125a264403381e50d821ab417b80e9037a070404e84bd02b2296c232811d04c505be081892d132207940b783a70e1e1c4c38686bd0d5a1dc455a806709262b0c25780e9157a026c5058013159e2b245628417158d05be0da87130d5a1c3c35e83a3020624b44c881e5158e05bc55a806701da0dac0e0809502b204740c58a0b03de41220dac99110522b1a0b7cab11556399c1b480131591040e126810313222b1c19c88290e221dfc55a886b08c22b02081c2ad0d0e0934081833913ce271c0b781b50e221dfc2308758836b21a483589e9002625e20b7c33913ce15e434781b7036a0e940f18979002627a43e689d324261e0c3b8841713ca2b3c23084af13ba1be44f1410388c2040c1c781e703c61d644bc878d00261c540b789e8871f113490287110efe21ac2bc838f17191d664e3886b13b911365ba85c70faa3a5a081c9e716fe079c3ac870f0d7a040c1b28bb28207118422689e703ce1d6438786bd16fe01ac08191b9164511364f381e70eb21c4c3a4870f16fe01ac2264759874e21a41be8bb900262952226c7310d7a0f844f381e717562dfc0b081c12042102c2268b9b086e12bc07e8cfa892b079c0a183650d721af43ac870f24721252343c24d15321a3c4c483310e221dfc543886b08c22a4a193c68713520c9c4cd4687866a0cbc56945df8dae2922225c4290c821cda1c7c5a30bb909360d7838f15622b8c1568a7f049a28cc03b8a1107061a1a126c2ad14fe2d7c57181eb00262d045a58b610b7617bc345838508c22d542e385df20321e2c5ae874902ea13e45678be3095e09345ad83e31ee23e64219844a871f06bc55887e316822d7c3028b610b4211845aa87e916b612bc1c747e996be15e41f18b5f103a17743c2873100d610321c7cc4316962d7c40e82ad01fa040453f88b10b463e5403587a9071e21f23f1c2ad14fd1f7e156842a893f142c24f47dd802601da3e9cfe9069a059c529413f827e0772188c46305120ecc47b403380660c422dec0330b7915ce019857281f700cc07d42a780660a9a163c033058d080e01982028fa300cc457446b806611aa2c7c0330b1d0936019824c871b00cc1c643ff80660ffa1aac03306a912ae01984aa87b300cc1ec47c98066201a3e3c033109d1efe01988408f6b00cc51547b1806620c20d0c03303411e8e01989b08f4300cc3ee42dd80660b723adc0331149044e01981128b6f00cc2db4747806631822c9c0330b251cde01988ac8ddf00cc44b442d806610b22dcc0330b71186e019861a893f00cc24f43fd80660ff2115c03304551a2601992b08ce300cc3ef466780661bba313c0331f5d17d6019867080bf00cc02f43bf80660efa0a4c0330291154e019855288ff00cc23f45ed80664542040c033010117a601985ec8b2300cc91845838066458208ac0330229014e01980528aaf00cc31342c380660b0a09ec033027910a6019868883bb00cc0ee43ab80661f4a187d035061b00cc1d585f484d700cc8e9826a8483171c82882410e8e1e043ad919f0bbd0bde0f29090829b045c70d410383ce040a078c64706ea155a072c0651379035e01980f08113039406b829f0111035e01980e505ee10a439b814d0392072c1d882bb01ae01da0a6c03301ca0bdc21485910e6e18bc910845d029a0c342f482f7180a1ed2072c03305ee189c446864301c90c36186830b232237d2072c03305ee043c18780e5111a297c333408980660bdc15a80890b060ada39bc03304b60a7c44646f5823e197a36bc1830dae274c45989988daf047c0908af088f711ec25442d580220b5443146cf887e3f12337c453101502e601984970171197e32f866f1c2d1a1e70b81011a1619be11e8e3d047218ac71743c180660f0232fd0211a151916151906e8c730ad40d782b685c70bbc17182f11c2518c60f2904b21e917de89e8dda86a302841a880e68bdf2d2c5b0859f16bd178e503828e8baf43a48bb87e88b9b00cc3348a2a8a7743548a741278a7619144b84033a04200cc09382130dea346a116c58b0e6d00ce898822d0c5e00ca2e0c5f115a115fe2bf88b68b7f199437345bda2c218c22d8c5ef00d201ac484455f9cca24721dcc3b90abd14ce1cc86cf1fd90c4618887de855f2b3408642238b621faa0d7c533035e485a0f8cceb114234c20d7c1af0c5a18ac157833f254a19ba0d7c1f1055e03f419f862b0c5a219c41682230302199460281ae8b63089c68d458d8b920a622b9c24b04a2288c33544398116037c217410d821a10f42b984390a0e381a2b9c10d086a011c21c85071f0103c607891b080b303f402c4439821a10f421a84391f0a011c705410d821a380c2228fa10a0e3e72086cf9d008e3de421f85071f4103c608680f118a9153e07e857289a3) (q (ReplayFast.packedGroup 6 0x49fa02fc4c90846142402f83fc857300d4282850317522e3c1e48b7680833edc17d804105722f7c282850307222ddc2838fe087232f7c280850308a612b45c184f900ed0ae67db906500821404281840509ae109c1c88b8284d300d4047844308823392020c269006a419417d85f31f6e13ec00780410c2a0ae43048643234a164c22a842e857315442a68ce7080e2f6a134c035078e0ae4047844304d1109e28285010a062eb42578fe084d341947db8269080b101400784fa880b17cc0878fb71d6a187c20284550aa510162c9842e84d3141428084d704d22e441c8c45309590ae617d85f31f6e2f7c7e6804104060ae42838fe10cdd0ae62838df88407120488387c68323023c01a803708021fa201acc430722023c2ad8cb1080a32d42a683eb18a20644655843b08e21cfc39c86a30e4e201c6548565185e080c01a849e832332c433d81b9038a19cc0058c8d03220ae465b8445084d0ae62a6858b226e0ae433185828867159c90744058ab632c41c8808f0cf606e40e28673080a32dc2228c8d0322109e32a828108661da43b386a30ef202a480685aa880b32bc2ad8cb10722023c2a89021179e00ac2028ca9084232ac21d925f0e7e1cf43518767084e445c24fcc6521c23232213c5010c9e1f3427a442188a621dc3e1849e883b121c92d407d8a0a10847e887750e7e1a8c33d81b9038a19cc2a3827f00fa4034392439d8fb632d20d4c4f902ea07bc0d443918722310c606808f0a0a1404281839d0ae632c40c68a3b1482208451c8461087611146558cb7084e154489b8641083915ce621855a873b310c2ad839d188632c41c8808f0a0a14040f781a902ea2de42298b6f087632aa1cecc4319620e4404785050a02004c0f781a903a605d45bc8b6f073a111465b4519a4be3f7c0fc451784f60bd484a44998316326a238c43b24bd10ce28081910caa13d21c8c391009210cc8108bce8867012461782390c5631fa20ec4630026115430d8a3e872301241c88cb5185e08c464e8c50872301243f140d18716205c5ec408f811e2f74068804917dd08162b2839081a32fe40688bff040a10fc3ea41098bd604242384205840a40845de420597f218a45fe80d117fe433411b871917ca3f3c7e8804d044a2fc43418bf281a3023c5ee8551040a10743da86690cc62fec005848517ea42f42f88ad109322fc42b984290b062ff420080d122d510763da82050aa2023c5ee86690cc62fec0058433090a2fcc5fa858b124642f430d85d1085e004c7e34205840a023c5ee8301a17a18a43168836840b15440478bdd0a0a14042818bf50cfa15fc38c8fcf1fa21d341de830108ea146428b85e517d2002420e820505f641941f98bf324ca182432183bf17e119f633e8bf30a0e1b44331881308aa0522368c551226d19f621987d48aff15245f0408f97f2023c3148bfc811f15fc5fd808f17e2310c5f7848b1031023e5fc857f17f6023c243848b17ea2fbc2f884970da20f7a047c08f177a15fc5fd867d18862fba33ec4071055023e5fc857f17f6140c0218bef0916023c1ea87190e9a496c5fa8497172d023e0218bef08662fcc045c67d08a6022c047849e905714145b58b750866114c5f9481988021be482645898b1204f240bc5050a06496223bc28708ed203e0d280d6901b03ec662480b8a0e3342403c5050a0646323ffc4031a851fc666e8bd30fdb08f461c47e98df209aa3f1ccb5179e1f6e11e8c2e8fab141c5fd47cd832232323d0c50719891e46280843b24b91d662838cb08ea310dc92f8fef1fb51cae24b866e8df31d441c5457f8a0e2fe22adc507195d147e28f8bc3047e3102296c23d1795147e11d823917b112f6200838a87b7192c83443a1806e09ae2a28c00809b1414281804d08060fb2112c43524c1088e39583f283d703dc03a41718cf619cc0b88b5082b7019c17b908d02b505c60b8850508c22d220b8cb3f03720714806894a812304040f580fd0122088c00982ad056209ac7e98671044a05c40ba85270fda217444384310ab509ae111809105621a1c0098647064a1d6442e859f0b4e39e2111c091035e088c458882e84470244135832501fa20bc111883c84d70c94124c629085502460d7809081473d946f38efc8123024430a8249055a004c37c80fd03d60c94079928704d6159c051426b83d61efc8de81d102e64a6413582dd05920a3a051c0fd0df2092400982ad0122226407981eb0a3a149c443828f10f612f41ed81dd0ab60c543b740918146004c04883250f6a4a6a051c0130b4e02460f580fd04920ab437c828f012215fc0b9887f1095024607e8249051e024430a83a081230c940f580fd0df20924156800b051e206c170917701c6060c31387bf22ce20e428e83db00f2024429f855b0146349c8ab40a3847208ec0518cfe87430ab40b991df0119092637c82b5043e03f40ae83250016004c2dd852d07420f5c3f5851f0492228a296c3250856141c192842b0c2a18a419287eb0d2a228c44187910b2614b237cc3250df2217c0e892790a0e1fc23acc3251a351be607e83250856217c2838fb48b4b21b45338af50b4a2bfa362c9cf06722d1a360c5370b0e1f6a343cb0f06720cb44d6447f9d16110c749445d88fe1e8422e84628caf1a047ff9068897b0a1c43d81a6889b06d41fc859102e6407220bc3b30575) (ReplayFast.packedGroup 6 0x146578007008204243a78727100e3144028807d179d014628183f10c5232d2020c11d18de043c0038035008a04e417d804918dd00d600380471819001600380050912121401a8c17101e336201ac005090a122401a81090e9e1c9c02b4035806a0104028823d180501460038045101e13ec63a4041800e010440781708083141c60c4035a042001c5df880f17a9001600287191f9e1d34026880724b600d2002c5010a06010492d810908ea0ef4002851307a6100420180512042014a028c007182e2f4c63980451fca0bec02880f880831d3c393804d100e010401ac03500af12f440380570c52001c60d8c5f00fb03dc4d04057809a18a45ec840101a101063a78727100e013440c80350082014e3148bd8808320643a78727100e001c314805518bd00d60038bd300aa3162003c08f006a0104003850700fa015c0298c170912496c40c874f0d2e3374393871f100e0edc62c843319c1014e02980070a120024405407d80a6114c02f800680af001c2838cb88013130422b83d8800f01040048007182d00260038cd9000e443402b8035011e11040c68a48800f015c029808f006a140405c8441000e00240c684f30eca1d9c3a6871f083a0edc1ea807d084218a465f407d80a633043958cd48013014c0208c0f0d06022c6038bbf046e0022003c08f006a1104020807d000e00263148c1a800f023c01a8441006e19ec33b85050a0206fc0dc81c3038a140c0c684f30eca1da43b38fcb1f9e1adc351871f009a201c1db85491dda0f3c288850f07e6001c00490a7014a04b409480ed0d521a9435386bd200a1c1437590f505320b9c178834d04b20a0a05cc057008200d460c80b9011632ec40c81708117022c02940b997aa30f40a280b90472321a0a2c0411832015c02980350daa3f3c3a6804d24b632ec3958cd2817302e43178ce28173010460c808f0a2e327a02bc03500ae122c66c848919a602e465d814519c610041c5872d0dba01041e3808f187a145c6054145806a015c245862919b1015e0208035011e306460b8441090a304c05c8c0f00fa015c60d40b98e56014a03ec0350a82023c01b84010df20f4202bc0410c52305a029c05302b6010404780350a02015c6638c11198a063424584f30ece1c7c1ea86291995015e029815b011e497c39e876700ae01f43148035011e1d442a0804119c61e4460d407d8a16023c029815b24be3f4438c8041006a02e460c8485182618a460d8541219a05145df840100fa303a05cc053006a122c2448cd3017205c63148ce28173142c029815b006a150486689bf17aa100465d807d892e323c22d80b880af010401a808f19b2305c245879080a7010401a808f0a0e05c460b8cc5086e497c39e869700a63344244925a80a7023c01a843724be3f4438c850709ee130c029807d19b9014e26184c50a0e010460b8509006a150486689bf17a610040298cb907fe015c0c8407d811e00d421b925f1fa21c6401b854d027a47f4670826b00fa30e20b8c035011e14042818171031610dc2218ccd0aa219a45d886130f45062e2808b9882e3141c0478035006e14040c58cc5086e14641368ba31496234427e81711749062e0c184ff0082141c101865f011e193c334818b183a0a040ca42038932023a0cac041011e00d401b85051822302460e418b808200d404785050a02026404d8b6f079606540c58c11154630720cac505194e2a8c64a4191898612842144171811e00d401b8ce1198a168428c415b806a023c21b8441198d01060208035011e056c21b84410f42331a0adc6770a0206fc0ad8b6b16de27140b884f909ee01dc51c820316e505c60ad850516d211844a9850116de010401a808f0ec61e2403b8a3905c20bf404c83b30786350c615415b8082047428285030322056c23089d1171e06543b1878920ca01dc17e83b31fea0f0c0b88391163106562828461171a274433b81bf09f213dc5238b95035e170c0b8415b8cf606e40e2867302b6242480689d882b704740c88677037e06e40e181c502b6256c0ca84f909ee01dc48f896304070bf42e183b302e10656281895d008204740e186730ec641943c4807705fa3fd41d9893f02e20cbc29d41918a0a14040dc81c3038a2e444eb846102b6257a020c11d0a0206e40e181c50322080c134819508c201044af89d702b62dba020c7890322080c134819508a611840208035011e01dc2ed90ef05c20bf41d9926d078632446158ca7179a09fc3ff4195840608b43c48194845b141428085710d3e0a3c54a4195840608b417e83b300821414850926d05723fd40ca89dd16aa0f745908391865e31ea0cac041045a49b410190a105fa0ecc08e86770a0a06fc0dc8673080a0e445188b5916560652202c6770a0a06fc0dc867312ee278429b8194872306441018269214214145ca8191040609a433b8505037e170c52342b98cee14140df8503175229445ab89df0b862eba116c0770026073c363842e8407162c2a88191040617c475a912f099a133c005861b08aa47648fe800f002628da101c191045a1154101422d8b16154440985b48407162c2a8846124ea2be44bf800b0cc617a412586e7062106460208bdf057211542298191045a0e420c8c5e90a0e023c6688c39197231cc08481910ea6337436e86d904050e462838ce085732f7c02f82b90a0e))) (q (ReplayFast.packedGroup 6 0x11844e888d704f605ec3c581a10e921d144ea421193b2086401182ad131e17240db89bd042211844e842118af221ac659878d00721c540488cbc804706dc4de8219004601d42d882bb1132217410881f113b60da41c089b5007204d60b982cd0f2d008e0db8219121227644de820b0e161c1409a89d103d207c44ed868b0b620aec2bc91110f5a03842ea8023037a084c1548675048e096c8d989b4836f08644ec81f113b61a2c1d981af12120aac137898f036e15e47f88781200a3fb419f89a6843307c44ed89d3043200e42778987071227642d082db0f061dc41d442db93b215e40f888b513b508664ec857903e2276c4c382db137a48fc4cc82190f0622d210cc1f113b60e144ec85a10dd61dc414283a90432025426e8637215226d20d9cc7703661c0a16dc1f113b6261c1bf89d90b4216ec16d890908c227442e382e52286487489e81010f1606dc3a4905108a227541f084af1f290b960f889db06fe27642d085c72286487425f878b036e0c943a49051106e275216dc1f113b6261c1bf89d90b421a2c236922b0e1a19d43b8865884df27640f889db0d160aac919898e83e309bc302889905b6004c01c807703e10b6e30289d9138a15e4009862b0c5a00e403b86d71cbd09be4ec826f0af22712137c3b307620c944ec927d067e06bc2d8826f134e2424155898f0196148a137c999130e004c01c8383030601dc137427b93b211844e2886b13a107c636b815a81ef03dc0f8827f04f635c202fc45300bd0b26283845b1bf10ae62838394850717a45e342818c061e6213ac4af0e0d00c6257910c805f096c147402b806200bc692802b1b7109ce03b8013039d09be36b865e84d7003c00b86c706e109a630a8346838709d40e142598d1a49ac2ec424982ce43aa116c65f23f60bcc1738e84844b15ac2974211864a206c101c6291ad5080604d809d01cd07ae2ee8ea311e1076603b815b038b031c44d41c39baa372c1378db4837f01dc508815a8217141c03140ff80ee056a078c67f0d0a44042f6406380c640846af405180a217fc164406380c603c479d80ff113903c62ba806304c902ce07886c0804329ac0598a4e80070174927805d0c8a000c100814b037e042c02e802910dd000e18c84290ace080400181d1062a06fc324854d04a2042c2d786290a6a0bfc0108f14837f18a42d790210855042e64e85af0492159c02e8c210216075c0e58201241e0a3c01487c8837327bc0cbc0770cbd065680e8582823304648d4419185ae17ec16d418f84e608420c6c00d0fdd062e4ce859f133d05e625484a502a2311208dd0e91fc2199c08d85250ad21fca0b5c77d18b5056e0ad8e15047a08bc71c8e250a9a0faa0add0211a1104ee0f68306827308543c38679061103363108593000500c601b8031007a33aa063c13902b625ca055c14303ca019c066403992ea29340bc818b1472247c0328a4d145e1a3c19887110efe1c2c382870f0dc20ce40f38825104e15e409d841f0d76091450482b30bc21774447836b0426291c11a80c7019209fc2a3803901560af434e825b0a361a4451383c302d5062e0bc8a2f0d1e25d419883c50e2105e64ba81f524fa285419b8a4903b205e415880e71472081c2bc806b048a3a440af417983ea29244ba927d142a0cdc0ec8077123e019451c80750af23424689862f1a2d05c612d82bc82b704840928996828b344c81b8d8e827304840918a1282670f8c8c38408825b49fc2f890b6825318b46fc4109825e035a07cc8031cdd03de6808ceb04fa33ca068c3790cbd02e634d85ac814b359c6bc818f1a19023e820828e811715342c1857c80fb10c422340558522009c1724001800214ca029c0010da501360008fd48083000487b403f80021b3201ac31b0d11001e3138228800b12cc0de859c800715342f4824a8003000410280028003000400186291971000e0008003197e00d411e8c308007001401a806304ca001401a80630082000c11e80348007141c026803f006a001c28285010a06310461a8c3d080e000c2428c03008a2dd445f8b7b16fa0fd42298178809b001401a804d188208fc613404d806a00140318265032e01b201fc03518860e72002c0350c5a001201ac035007e18b45e9403f83d6001a01ac001000e00d45e58349190100d628f8035000200fc11d8c30807f0d2400340358002001c65f834917b1000e244900b0e2d00060018001006a1fc2002c7ed19b900060008007007e000c01a800519a2337460b8c39215e0bf411d8c848003014c0018035000a001c6688cdd080212f440c872909161cec02a8001084a33840998c68800701342f8800300a3002c18180510ac6221c02bc66308510146181854d0b12092a001c003006a3382026c003000a0142001c035000a33440018101009a21c4224404d82023f9c0058007007e00d41f086132355000e029803517a6000c0008545009a3f3c38c8761087e00d40028cd1006a0156003880d19b1014e01a8c43195d000e01a8c43195e00d42018bd2800314142818545086a08940018fd107da1c640004051800e0a3466a4035a04200d431686290083147c64440358aea4084316851f0a5a309a002c007008e001401a8041181900d601a8005195e496c3a787270c52201c62880070a0a32d42ae8055179d00d60028caf008200d424387588083) (q (ReplayFast.packedGroup 6 0x4746778b5e80e3279c068810700e20312083cb7f13ce00fc4b383b305560c940b780cb05ee1aa43528701200a49cc0838b22827f2d7c01f813e820f050409c40d196be00fc08e4071802601c457d803f12ce03dc04e8bb9151a0e1414286ed0d5a00fc4b3830313cd01c613680130b7600fc4b380f7013a2a34038902113ce01946804071807e09b40388a8d12ce0344698806513cd0346104803f04da2b2c54682e1056e03dc0c1896711ca23a41d9926f13ce0bc459180652502346413b8bb7123615c414d8d951b1a35140838419042e1ac201fcb7f007e2ee406881af16be07cc4f381e70d1a0ebc38786bd06ca2ecc3859005020611842578bab23b6204408d8b2281a30c940bc921716bd00fe0688b7f035e2d7c0098a5513ce079c081839908c22eac0678241130212bc5d981430e8a1b2c3a58b2302ca00fa120c10308c22eac06785cb01ee0e6414889e709ba13dc2838bb702d2104c8429097167605040a18b230bae2eca068c1af16be004c52a8afb00ee1f8406841c980ee1f840ad413f93ce047609f8a5512ce019419c81e900262ee434683af0e261ab408e80e8827f03dc4b3809b039104764b382a704822eac19c81e914aa004c5dc868d075e1c3c35e81ef012a019400580f70f122edc1ce836906f62cec57d904902e6006c08e813101be04fc1f4439d83d21a341d787130e12139431a9105087a444c3d542a792ce026c07b424180ca07a43d341c98672259c0f481c90d561c443c783a717720de43028afa83930c0c4b3417d92ce1e9c5d540c1819603020b2c16502ce466459d41798672279a099c5c908290296052894d01fa03cc2ba8b5f103a040c2e48b4101ee11845aa80cf119605e45ad817d028604cc6e883e304822c3456b85ef0c2a112a0bcc613095e05e41538428814b20745a08629227a03dc0339021014a03a447880951466004c2d385ef1afa213416d805f1f29029689e80f716be40842ba86a50d5a1d743c585dd0bde168c0098a7f1466029426e84f716ba072423984351aed072633686750bc102960098a330b3203dc28682db03920a1c06b902b214202945968b5d086a10fc31d4395a26626221c8c28f056d0e2e542846914f50c461788076856b25fc15a85b70d110ad634285b885630e1c37a423587660c4415e419380ee1ee40ad417182e208d207bc0f7064a0ad41d98b4a81ef008c15a8b4b01ee06bc4ad40f785622dac03580e300ea064c1c58561012a03da1c5c0e303262dac03580e90d5a1e2c1588a8f0716004c546438b96d6484c5cd40f7856203dc547419380ea2dac03582b1151e02fc1a8819319e22bc451280f6856b0ac41d182b50522040c15e42b187160ac45a5802306722dac1568b9b12b61a3c31881c105650e2e1588b4b00460ce40f38b6b02de2e6c1bbc57909b10ac601182b112b60aac0b78b9b0cba0a5458d419385c200e42ef807703250dae2fc835d80d601a4486434da00a1bfc09c43319b1e141c6c841c78ebe071a006c00d002e08741a343098b2a1eba0c6c2ad227a0f5c1ef80430a3a06320abc1571e290b4e473823b047233fa062c025018a0af2012c025153a262c0628a8115120ce41698494818b33bc062898b153204840c18077035e24a405f834d0662141c6d540c581ce03140098aa0818b039c1848a81247e299c4c583371316039c1848a81247e299c54c8a91004a2a740a18a89091e079406243099102262c0f380e71522009454e814306122a8434683af0e1e1c4c38687570e121dc454c84eb0a7604749408a9f0c6a119c925848d09750d2631b897a8613004c07342d387c6118454b42c789f20c220ddc4f106b900964c584af004903160d78928804b2a240dd82d303de00948a081af1252118c16380c5019629742b4834900be15c456e42c785a606bc494806703ca2a6454883c9058e03b42ba86a90d7a1cc420583e121d229cc87f8325106d0d2616981af1252019c0dd8a91004a2a640f7856919863f841f08a7314b21cd4361884721fd0b4e54081bb00262a8454c834906f6299c1b48a7905a61a3430984af221a2f1454885bb159e29cc85b8a891886017c920844701fa24a21a4c1bb00262a8434681e7075a1c343b88349095e2b3c2ec8a9e869306ec0098aa109d62a420ddc0e706d62a841bb8a81069229cc19781bb15310d261b58aa101ce0ddc540878f0e1a1dc44008a9906922f140dc437781ce0dac5508cef14ce0e1c0dc436b86d61814533436b85c206e4170807701ce047c16a8a8101ce06bc5448929017e01d4033833119d10d3649480e7152202fc19884ed1b590d260738aa109de2a043468801233629e2198c20101322a4218cca8d1536167c5474309876607b40ba852b05e206aa183c78f0ebe418a16dc8e305b50c0e03280e885e318b40d2910c85cb116c23142db99fa23746cf401d803a349c17787bc85ab0de41bb80e6858f019c17b90bf081d09261b6824880670744019427b8c2216f20fdc1fb0771075619c841e83a7074c0ea426f803e0b5200ac0150579086619287768423002c37e41f18f620eaa0dbc1d7058d06860d08e631c92121472e41a19efe122c475417b910a4872069d25124a502d605b812f033e1f42011c9c5036e26f410c81f113b61fe401182ad131e08441bd8369070226644da803901a605cc41180b524f2) (ReplayFast.packedGroup 6 0x640f9862d0a1a0ad407e84610aea232c2ab802b0059005e2308019002e0c340f98024804f2b340868fa4802f07cc316850d056a0c9407e81af08c2040400b810301ee00fc0138061119644f4015855680c301846218df880c316440da86650996113427f4027938e2dd45a081e71052137c3898b810e921bcc8558b7c802f07cc31682b5003203f40d784610202009c007801707be0fec31c862b1bf201843638017001e0dc414780c71fba097c06d4061856a0cf4235828e804f18ac013402d805a008a013c461188610b40808461035e03f400c862d03e6143415a80271cc228740a282af047a008c035802d95662cfc0998b70804f0ad417e8077180a004c0cd83fb254a1efc6fc8e6b1a720abc133402581e61d1a00cc025020203f400c87df056a166a00cc2910032009c156802d10e60e32016c62d004a040407e82ad035e00443f5815d1a3500ae2118446804b040415680190522009c01282b510e60e3421540259886118400c8101035e0094008802b0c5a346a015c1f3055a035446082910fbe1434344866500560c240ee81b50946054c1a182fd02060514730819900d6039a012c101188601ec01286250fbd00960d780fd02020ab40128213005a11840308011003201ec3ef8df9064a29ec4c281e70716066422582ae80f706bc07e8101055a0094109802d0022141c316805b8166298411f82da805b008c53e81d5150500ae008802503e61f7c2868df9064a199453d8a85130a2a2c54181e709bd00660f9810101fa0ab423086850d02232c15185d3053e16e473a802b07fa016c2fa8019095e143436f9206805703f408086810b9e047403d802d009200aa08ec291004e0a0203dc0fd0202232c15686850b720a7c151829101c60f341078e6b00f609540cc8c430dd237e415c91f0822f0bc41d9410786160ec440f400380060c72075c0630a0e02ca073c4d10045036e32f87cf0785034689c8a1905ad030681088da817f371476b84431d9d02ce3f39021140a02cc2a583eb058a11047478d61045e3b4a059cd59201e10cc46940af85a62312000c1af000102b61788d028143062c011409988fe36d2045c07702ad00d618d82c280234084008808b1fa600d2045c62b00ab18848db86290022153481091c507d615f4045887f0a4210ac26983210aca07440e5814f029601540508605059a0bec7fe864d057602bc8b3804b04d2036c315862900a226042118099088e0f0a050c62b0a9a0fac2be84d301161edc32192a48133055c3fb802280ab1884315854d07d60c840a5814f0396134c31490210856022c8db801100aa1edc1a98ffd057641b404c405580921884315854d07d60c840e58629204210ac04580110fb23ff47e0800f20da428c2f140118c4218ac314854d0022015481083eb08561f7c26983210556075c154801504ba096c1a39065227a012a02ac055054618f201ac62909720272008c62b0c52408421582ab0a9a1f7c1f5801102e2118a008c62b0c52408421582ab0a9a15f42b2852107d600d43db82df0c0a00440ca8fc1013a028475340358c5618a4810842b055615341f580350a9a15f42b2862b0c523a9c10c82ff0c0a01240ca80a18eaa2b3c059409d8c5600d204cc0af051d0086010815a80e3079406040358c52018a001c003063d00061d1881d0082000401a923f00e22bf44b4809902de0aac54d8207111601945c08579048a1b843c28319242502665c0923f15fa172406583a3103a0bdc35290050f0e084c35486bd03ca222c32e8365164a0ed45da4071806a01c493982ab02de0ecc19280410d160dac04c894112aa08542bc82430dc21e1480a4099855605bc1d1881d03ca032c076816f00821ab43c584e901ed01c60388041006a00042dd8319013248fc53283a3103a2a1c0338a8700ea222c2bc8d9b1aca18bc6d0409981ee0e8c40e81e5247e027403a836b21762bac1c28d7080e300d491f8041126e249c2d0838522560ad44aa835d00ea35c201accef013228f41d1881d006a1ee4020800100e21a2c0f2923302de03dc2cf90bb0556080204cc04107462074000803500e21a2c3dc81e5023e02645328aeb24660aac0b740998132168485d8aea80e3295c08f8afc806b0ecc03b8001074620740208325006a197c0a0807114ae2bf44b48a1f07d20aac35c816f200a172492140718cbe050403883e90d72401437f813902de0aac50d82b1070a039a038c921070e24da01ac33f14422c941588ad2800307d41d1881d0082004c93e807701ee0ecc192833f00e202842ff82ab02de060405f865f015a0004510809b1281000600581410cba248449b81df030e0db40008947019e190c01a8964817f1ee432e8a0c815b197c0568921126e25041b68215128e3694143814c815b079406580eb0d4a401480d8247022e386c32e8a21160a0db456940a186a2249c1ca80ad14e203a40a088bc80e30ecc15a80f7002607d493e807707462074020826d0142168c05f8daf0f72019403a8d00808304fc02080d115f600fc4b3807114aa078400589e711160724032833f020e2c8c5dc81410c821a240b1831b0d7e1aac0be404180e229545db8169027e034457d803f12ce07844f387e111160724032833f164605041cb8041019605bc15581b907060312083c0d115f601c452a83870372279a068c03f13ce)))) (q (q (ReplayFast.packedGroup 6 0x2fe101881b0c5a35aa05ec017057902363389225011900ce14d831305760cec1d882a5244a00ca04cc1ef02ea13e404c90f1035502660d681ab182a0b2c1ab407585660ebc0e0908280a307944dd403f80ee00fa002c9cd00a202640028a43247e02fa002c0750306001204cc075017a001600283b3168900160618b8b0082290c27780990d1a005c0028956817b014491f8b4501862e2c04c837f04da01d42dd81991e31014604c80c31716273403a804115da048c1c280bd168a0cd41f281c902b62e143638837095e184c028910d159e2dc43ad81a50bed02664e6807501322bb40638b4522560302063c0c31716010404c8aed139a01d41bd83e5170a027e0088836813303140618b8b00ea0ecc5a289cd0082002c5b884eb013207bc3008607018e0d2459a817321ae092c0d8809f162a0fbc13791ef044200a441c9048813f27340a0809e818f273403a83b3017d030e30280c3168a004c4e6807515da0cd40e440c3939a004c03a8cef15da030619b81c8817f0ce45a240bd80ea0eca04fc0131716027c4e64075817a2e2c3028074817b02fc05e8b44817f27341928075067a2c540a0809f83ce1a341d7870f0d7a005c04f8956817b33bc03ac62d139a02f45218aed017e2d140d781ed12ae01d406380c105e2033c59a817304360354544838501850356020828706b601940a240cf86de030a060c9cd017e2d140d7807512ae01045768123018202f452189cd017e2d140f6826b018e06bc15a804904e6033c954807d16e1033e0d7895700822bb409180bd14860c945c5838506de49cc0628b35162a0aac22c8141156e091c14983e8818f273405f8b45035e01d44ab80651ad502fe0208aed024602f452180c70cbe0bc405f40c786f6030e0098b8a817f079c05e8a4300821e240098b891716138412c40bd8c5a2bb405e8379168a0e0c06281af12ae01040928183017e23d44e688ef0183019468940bf95da02f47f19152817b010457681250306065a05cc1e30de20c1c1c0843d18ed026652181e70d1a193c1d18105075a1c4c00b895703762dc2042c01708c501fe15a8017046900ee05c8f17204235bc01d82b51eca310c7a68443009b005c2d8403b9eba37ac05c8f17008e3d3415a8f65007610fc2838f608077005c05c8f170076013432f807f008e03ec7a68f5b091203da03fcf6101723c5c01d8017009a197c0238f4d091603da026c2f1017500ee01d80471e9900ee01d8287010a1b9404c403b809a197c01d85071eb9013605c8f1705e2035a01dcf611de602e478b82b51eca04347ab8ca10076122c3b687190e3a3f4434986b503fe12dc25a88091f9601fc2a2858118da2c1c12b81fd0b8e19440678fc3009a1e2c3c08749200a1c1426d8299221e179c0fd40b9a04220ca04cc287002e16140778d38812302e43b6407b905e40a48d24033806602340ee4061a04234e202fc1e31075015e197910a803f08b4171815b05ea0bac741400f803e003c06c825d057901564a48339120d012e00b82ba807f071432f402d81ee008c0908038804b167c01140198c2604b200bc017003218e200bc025002e06bc2308101005a00fc011885d0ada310c025839b2536141c07b809100d60ce401c91451029012e00b81af00aa217201fc03f0c5200b40d7804b105e00fc080913d040a00940f9850d0c0a0f043238f950b3e1a1a025c03f002e015201fc017031a00b40128017003203f40d78461020220dc01f850700be0ae424d80610c2a22248db87b50dde015c30180130c0a198c112807708fa012c30c406180c220ba02fc10108c2005c0128837007e03f40d7856d0cde0fe44178605110e30b201fcdf920521642016c02d002e03f40c680ea805b009400b8019035e11840808023005a2d4403585790022358a016c1e7005a2afc5c9806b019e20d45d0803f0dee1d2426d83e1188612bc060403fa02220441099189163900b60f388290e221dfc1bb886b1575009600b801901fa06bc2308101004a008c5598b69167e2dc406781e7007e09b4016915706e615d42bb870f0e261c2c41b8c430d7a1d248028b6d20ce404414b8143042608dc03f865309aa08cc0ac81850e3500fe0d780fd002e00640128ab308c22da42e5803f16e22cfc5418199002600e4835870b200a0a5c1239157038500fe5b88b3f0046079c8ab8e96804b06bc0128017007e017c30580618c0a1ed202fc1f31d4e14341e0929a807f0094836801701fa03aa012cc43004a005c07e81af0202017c16d8507007d017e01281af00be3a9c23080fd17ae3f740798017003207cc2b68615250e46e401587370b26141c421830f026e018475e8dc108823aaa030c28f0331017e11c8024807f3a9c015c0112535009600b801901fa07cc230810118861f9c6ed88590132141c21184c904f6030c11791a5045602fa00bc62b03e618b4286801718860094309801901fa06bc23081011bf21bbc02f802b0cce128c05e891b207e163c0e9916708f500ae6fc883f0f8a184c15a80e31fc21ecc0538343077e074430282fd22ce012c29f87cb23c213fc429864b00f214a406d4025802e07cc316850d056a006407e81af08c2040401286ef00563f84253927f014e0d0c02f81d10c0a0bf48b3802710ea34e2015c2b50012046c25583430c0a0bf40138d3910ea04640d34025835e) (q (ReplayFast.packedGroup 6 0x1bc01b848b090a056c03183011ab900de01b8d6100be07fc6b24037806e017c1468d64806f017c6b2849b013a358c2a08cf11dda1c8c3518037078e137405980bf21c2351a02fc3c700be348403380c080bf042c6b0843f1a42235405f865500be02446a385fd0181017e0408d21017e09f4022810b1ac210fc1e3848500be018c6ae807b013a170408887bd05961dcc6a14081878e3484040827d017d02066908d5902b6042c6b0848b01161b3a02fcd59013a346c037848b090a056c0318d5d008a47342f881b7033e42bc040805e81170bd405f407b813a346a037c10b1ac1019e2cc885919e2019c00882131ab200dc2a288ab07a21c643918fcb0d4601bc6a3829b03a501be13f825504e214c4065858d03c2421a033c59910b233c43fd8d591a42019c6a380370a8a499c03785a90a2a02746b187bd0af501be6ac877b0e42434c46d86290f79019e01b854502d623640c7818305c2049407f405f8232189c0e24043847a3b7a010d1c10299003e01180d900ca07940108b4d167e40840558b4900062d4c5a8812b0af248cc55780e10baa003c1f08c63081a05c402f80150e5e2ca43c4875d169e1e4c07b400f81b200845a68b3f01562d240f28b51000604ac9198aaf0baa03842bc902100ca003c6cc85070a1607c407b8c43113d003e06c8021169a2cfc0558b4903ca2d44001812b24662abc2ea80e1198621fc0218067001e00543c4843080cf159c066404381b200845a68b3f01562d240f28b51000604ac9198aaf0baa4084032803900be084c02180670c2a469479e8633169e0fdc07b406780422d340a180d91616217430780668087036403290210085019e7d8849280bf05c4021c3c3017d008681080d9167e01a40218021000602fc1e18bc500dd010e01081ef095e046c88640219616124406c802301ca21740f2814102c21afc35587330efe010c1708021056a40842578d9b1a562cfc06c8b510f4e000c09588c30af21784076840d081e2fac2e280c90445010e42e8343004312bc031400b95be2b942bc899502ca2b7c0338ae115ca000c573859f0bba1e14398919d15c5000e008805f00064504001862d0765000e021902100be000c301860500f6002c814850d0396061433f83d7017a012c1a1821f06461e94019400b8c0601ec02f8043000617fc302862d095e0f5c49780210016012c417856d0361002e31f86410cc6190c340800b053a15c422f850b100a0b7410c400b817a0a3c0058097009501ee302807b03e602140ca814880f7017c335403f807e40848f0405f8bfe180c0c386650d120ecc3028665027a0524344807b00c5010e30287dc8007059c30280010006047c0a481f30c061a248d2805f002603bc19380f7008641040058f128087064c3fa8dd50086026c045897881df081407782d482cf000c08f8689234a0004302801303ee06fa08fc5ff0c06061a02fc003000217fc30186050026285c571805f06fa0d9c5328adb030e03be8d2842906be09840cd405f8c0a004c50b800101ee2b8c020905b0e261ab44cd816f11e2019c57540038002181400986430c82000c50b816f15b62b8c020868f00be1c4c364896f06ce059c88c80f68007000c382870b0c8600043028013024e077c020820520b1000e30181850c7e190432186650c6619fc0008605002601dc0ef82050cbe047c10187d3057e0b9c10380ef0c56000a077c04103b218b428681cb01de06ea103d1c91351076601d857903b1077e03b81de823f26dc08f8a28840b0d8c1bc8a28840709248768a5280bf285c02f8ada8173139c05c4201816e185a028c1e900a107fe15a810a836f072c0db41d5850e26e20b5c27902d5039607280d8822b199c48d81d5022907664e3833503b107f6810826483f706bc0f9c0bd0b66004415a8543050506be15a83b281df087c0254035835e00d419a832b01dd062e309818a83433864010823b034107b64e781e380ca04da043c9c309fd002e00983b3008e15640c68087214212747f590090eb6149c31186150016078a0c3c1870109002e2ff8603032a002c3e383611bf1078e43081d883bf28444d2865e8067051450e823d045e1ff200bc0170065003e00b800e80ab005c02a4035802e1832005c00b0069034e00b80d282e3005c0b841d7802e0e420c9c0170325075600b82e483a7005c20b40cd80160332014c00b0051072600b845c824f005c09341c5801620e20e1c00b087106ee00587e48373005c2af41b5802e120a00ac0170029024e005809281bf002c06f40bb802e02ea0d8c00b073d06be00b87d68357002c23741a7802e41f20d2c0170df5066e00581b0832f002c1a5419580160c6a0c6c0170a79062e00591aa830f002c1824185801609420c0c00b049d05f600b890c82f3005c489416f802e24da0b4c0171275059600b893082c7005c499415d802e23fa0acc01711f5055e00b894282a7005c481414d802e24aa0a5c017121504fe00b89148273005c4a44137802e2562099c017120d04b600b89528243005c4a6411d802e253a082c017127d040e00b89388203005c47e40fd802e24d207dc017121d03ce00b890081df005c49e40eb802e23e2073c01712c1038e00b890481b7005c4a240d9802e252a06bc0171249035600b8950819f005c4b140c7802e2442061c7bb24ee051a060c0111a35) (ReplayFast.packedGroup 6 0x2400783c9024100d6004800f07920484004800f079202948108009001e0f2401880bd009628cc00783c9000620745b085ef03ca484c6d090bb1ada1e2c4488441086e06f4384801520c22d72019c59f03d50026018803320420024001800f227a41b401c80ab0b3e366a004c035204200cc0188003009600446bd8579015600fc2868b41028a00240208d7d0b3e003a020c2b500c64a6c4768084807f15e468681ef239626ea01cc5791b3100d68108033009235da019d0210062003c01980350af2103c39a87310d5e1e143cf8031000603540748445242500d600180ab09d62d02019c00f0062000c2838d7920da44f434a8d9f1b3a0c942cf857900e2273a018c003023a2d9c002806900622d945a88041079213ac81089c10066141c5a8811d1af2011c02481a919fa026c51a403398864452018c041000a2704810800316ce138431a84b1023a01a40188b6320860fdc51a81ef03920cc2018c0052042000c5b384e1023a01a42578d970096027c01884b10a1215a40424031895e40847f08c4306860bf40a2402d85e6197a012c2a1114d008617c88c8803f0bfc00f800a803309b400c401b822e473200cc0010179001e001813f0002008c00c80c7000e03ac05c80e280330004001813f000e03ac01184f1003205640598389004205e200cc179000604fc00c8101000e03ac00080e30702009483c40198032000c09f401980360062010c0e3024e05ea00dc133000e03ac01184f102f2167c1ba8e1f0f361dfc90981788033457c0a94007800205f4001813f000e002c071837b0042006400d802d018e1384039832504ea00d2016c4f9000604fc018801a8043000c09f863702a618d406382c7003205f2003c02d004605e4001813f0b3e48fc0be801b09d6001c00c8613095e054c567863709c6031c3ce8795004205b4384870508ca0d3c31d80a704c6091c20881ab0262024a016d23f0179006e07d801902a6001c0f78179004613ac271879d0e121e4c06384f902ea04cc5f180cc803302f400380e30036457c06384e102e643e4319864f0056224400c80728037001c0bc81010b92008c00d9019018d006e0b990d709f2075463c400781c60da40a9837f02b20dec005864f02f207bc011859f00560404003802d20921e2400d8131018e037c44a814a805b008c0b990d702f202dc01680df0386052c44a83db018d00b605b800b0a9e05da003c1790c9e0dec005837f02b20da40a9802b02021724011859f03de0e4c3459103000e02dc05881ab030203ec0bf80f30c1e031c31a8052800f07bc1b48153220605e42e4837f02b2008c2cf837b00160e4c345864f0f12031c31a802d02a2053c07d800701e500b60f79049038a47bc12f828f110e08a403f402b83de05cc3cb90f9026a096c16886810056440c154805d22fe00a4443828e8057037401481cc804305e434581b301c5002e010800100150086010800300562bfc002868d00d2267419c8074805700ac010868f01a644440e08003005a028431889ea805b00ac069802104161c443bf868f242601d44cb402b86720c940108003112207a41d1882f01a640844cb8023014215e485d8da1012a00ac283913d05b50086000800b02ba040c1b987110efe000c0b480fd0b3e484c0b14019864a480412d882f0cfe09bc0068029051d001e307805280030ecc14a834120420084000801103ea000c01680470622076c2838007254a15bc00c84ff007e11dc63c85391bf2199c01940198022141c00081f5058e006408a8032800f141c188804720420ad40fa800300720b1c0ce81c91cc2073c9528feb000e01ea01cc507008e021481081f5000613fc01f818d17a211dc0aa8c790a720b246fc81dd09960ffa016c1db0072310c01640398a0e0d0401082b50d8e01dc16380490006073c03e402d8a0e02141a08021056a000c0e78625088e115489f8429098e021a010c04d004640841a0829503ea000c00880bf004200b40088003058e03dc0918af515d22bdc579857909c236642838d9c8043027406780fd020a039c096836f070e0e142bc80db0072035c0b982ab0ce2008204ec325013a2bd458e8ba7070a050406283e905561ae41a68abe813b0ad419280d1013a15e46d0808501ca0aac07085d50b4a0d5406c8d2e81cb15e40f280e5163e214455440e5828219741f48aa50d7e1b8c1228fb701b30ba46a9409d813a2c4c574836f02820e1c1c28b3107d200e4541845905561ae412390a51565034668b8d190af22c4c0cc865d05b103361e48f4a802b05d427c81ef035a4a040978657032e0052064c3b3017902ce09f85a102f102ae4e7809d80e21b14938807183c6017c04e8b3703c60ad40558341204201c40b982c70166045c09d8b730b2e011c28383e681670b1c0fa86991f2601245b9826b0f5215c4359910080e3078c0558341204202fc57782b5026e0014522889307061ae435f8a8b200a1aac1558ab900e2406c04a8740813b0274055834120422e04577809d0156078c091815f0d721bfc19f8aef068a078c58b82c103122e1c25780d11aa102ae0f18137000a2d1c3478074813b078c02f407583ce01d2048c1a30225022e316914c810301a403580e280f703e4086823d046234f421a8d3a80df02fc11e803a80cf09b405e4063851210aa02fd021006f00dc6218d58806f))) (q (q (ReplayFast.packedGroup 5 0x408489e800b0053005c20d40278c560b8400a8311051e0834136800d005a0ba401482ab0762013c3b786250a6a02340249021004e008c0068e6b079a010c1d087230d4601dc0c180a903f201946a74029802a00b402482e106220a3c004804b06c60dec32d825b00062ce402190211cd6110c1e64015801a00a4315823d05d9004e81080af002a004c01b402f847200ba030d021047608f401b4059a04218b420d404f801a4084003808a8073000c3da4035a04202fc1778036805f0ba47804029801a408405f82f505d2341a010c10705420082012d02108350036621800c802b408411d82391a961dac6d04013a04202bc11e8f430ed63bba006c0110032013c0068013005202f41d8802d005e3edc00582f5004a0052017c00d00520cfc05e40298026003402782ab005100b6810806e8053002c15a804f20420d0c1858d3905ea00540879065015a00ba00ad0210069004e17c800d8192013c009802d021e00740fd906504b60a3c0068d02802707f417d82e1009e0aac8108013010601b41508743002a1d0c810806d006239dc0d085cd051e016411485bf00720244014403989fe2f442274015a04201b47dd8031000e18743de823b007221e2009c04f204201b410e8083059e005400980290f6a0a3a00ad021009e01b440d8015059a0aac0018146802b0c5418b821f05460b341558009000e000c30380370f8200542c3404f80ce074c15a804f021e018404480ad03ad0186033804f003a0184025404380d208bc0214069a0424852030d29d1f6d013e00881d30096041c033800b2042018417a8035806a08f4027406785f2074a016d021001600b40ad82f5103500c68108030805b0bbc016405d8096196c05e4057856a02fc17a82e91a32414c6aa402b805600fa029c2cd01ea07441ac4051838e1e4a020c32f00ae4474105403f8002012a01cc4891b2500d67108e27045e345a019c38109de096200ec033003900361438029032203c4006401d80ee0124810800b002218b4001912b00120074055837b103500ce257903118c618b4060400780d201ac00340318652234a00ac21d063e0b3c014865a801f096c47640098012020409c80651375002601880330af2003c00180ab0b3e04e43458b4109d600241c78a2c8013003c0018031006615e40558b4109d6167c345806714f60024810824d0272014400180ab078e1ab438480e9002a03b2019c031001e00241e3800300ce00d409c80ab00a229ec2cf80330bba28b43c586ad0e1240845a080e901da13ac00ac095086e06f40659061155a2d0c27c801511220b6a01ac031001e002400183c9006a00e40198b608073) (ReplayFast.packedGroup 4 0xb8464b885480270ec442a85f30041003e316800b001e0d0405e400fa042002c014800d0016003c6958605001a1f2c002804d03da167c75c400f8aaa023a006c00f00720032007c00d056a40840d780630096000c2a89137056a021404f8096801b0044009800f001a018401a802f0075004e00880150016003c8108d1b002e18e405e82270522006c00940178016005400c800f009200c45f586d51f96408440d8d1b00c2005c0fe850702124084007869500c2346c8bb83bb003201240188beb0db61a8401e881b001a02bc147805b05161dbc6a184031b15005e00682910cb60a6c15082ab008a02d405d81a7031a084403c83c3021a028c1298efc802b003c006801e801f003c05e8017002a0d04005401585c2007400a4017817a00348108341000614d4008800b00320054024841b20423eec6fc81a50332015a007c62d004e002c01b8017004a0d040048003036a0cf41438325001a40841098fbb001e08040588479031618ac094802d000a02ac1b48b031366055c0208b32801f0024810818d024e08a49278527005a37e400280ab10ea030c0a3838109be3fac0078a3a804b18ac0124017806e009c005828f002e0d040da800304b60a7c02180590aae148456788ce808718ac810802d1cd60f340218443078500de0138047051e)) (q (ReplayFast.packedGroup 3 0x2aa002c00f0766000c0078009001602ac002805f001a0da41c081b9003a26cc0328156800b003c04f8003001602ac0048ea700aa0ce44e489c7000a007400d89b300a2272a002c00906720154055800512e631f48ab400b8012003c003805f0672408405f8003001600743308c4300460f2400b400b80120e9419c832d000614dc00a8019001626ac323896d0066216a007c2b50022003a005c05300150076015800a803702640054019a2be00fa006c00d1d11005e0068d24802b096c01f401386660022007d021000218b420d800f00260bc400a401380ba106a007c62d083618b400782e100ee003c0098015801e) (ReplayFast.packedGroup 0 0x1e0ecc05e8001000a003c004801300be001c001800d06f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23683 : (runProg 6 (evenMask 217) (s23683,get4 s23683 0) p23683).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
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
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h20 h44 h76 h82 h84 h88 h94 h100 h102 h104 h106 h112 h120 h122 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u124 (R u112 Z3296 112) 124) 127)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s23683 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4096 u76 76) u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5085 u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1821,(R Z6102 u82 82),Z1821,Z1821⟩,⟨(R u124 (R u122 Z2995 122) 124),Z7012,(R u124 (R u122 Z2995 122) 124),(R u124 (R u122 Z2995 122) 124)⟩⟩,⟨⟨(R u65 Z221 65),Z4426,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1096,(R Z5370 u120 120),Z1096,Z1096⟩,⟨(R Z2133 u106 106),Z6459,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3254 127),(R Z7200 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4738 u76 76),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1343,Z5587,Z1343,Z1343⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6729,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3575,Z7575,Z3575,Z3575⟩⟩,⟨⟨Z669,(R Z4939 u76 76),Z669,Z669⟩,⟨Z1516,(R (R Z5773 u100 100) u106 106),Z1516,Z1516⟩,⟨(R u49 Z2706 49),Z6852,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3826,(R Z7760 u44 44),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4150 u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z963,(R Z5120 u106 106),Z963,Z963⟩,⟨Z1894,(R Z6174 u82 82),Z1894,Z1894⟩,⟨(R u124 (R u122 Z3099 122) 124),(R Z7050 u82 82),(R u124 (R u122 Z3099 122) 124),(R u124 (R u122 Z3099 122) 124)⟩⟩,⟨⟨Z267,Z4512,Z267,Z267⟩,⟨(R u88 Z1161 88),(R Z5416 u120 120),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2229,(R Z6521 u94 94),Z2229,Z2229⟩,⟨Z3378,(R Z7249 u82 82),Z3378,Z3378⟩⟩,⟨⟨Z472,(R Z4761 u106 106),Z472,Z472⟩,⟨Z1392,(R Z5625 u106 106),Z1392,Z1392⟩,⟨(R u113 Z2527 113),(R Z6752 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3639,(R Z7647 u44 44),Z3639,Z3639⟩⟩,⟨⟨Z710,(R Z4979 u76 76),Z710,Z710⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5804 u102 102) u120 120),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2768,Z6881,Z2768,Z2768⟩,⟨Z3880,Z7812,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4278 u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u20 Z992 20) u24 24),(R Z5152 u100 100),(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,⟨Z1942,(R Z6223 u82 82),Z1942,Z1942⟩,⟨(R u127 Z3153 127),Z7129,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4564 u100 100) u106 106),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1236,(R Z5481 u106 106),Z1236,Z1236⟩,⟨Z2326,Z6595,Z2326,Z2326⟩,⟨Z3437,Z7294,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z518 15),(R Z4831 u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u124 Z1433 124),(R (R Z5710 u100 100) u106 106),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R u49 Z2544 49),Z6775,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3672,Z7683,Z3672,Z3672⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5009 u76 76) u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5962 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2806,(R Z6915 u82 82),Z2806,Z2806⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4330 u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1058,Z5329,Z1058,Z1058⟩,⟨(R u112 (R u104 Z2065 104) 112),Z6286,(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,⟨(R Z3203 u58 58),(R Z7165 u44 44),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4652 u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1288,(R Z5533 u102 102),Z1288,Z1288⟩,⟨Z2354,(R Z6683 u44 44),Z2354,Z2354⟩,⟨Z3510,Z7375,Z3510,Z3510⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4873 u102 102) u120 120),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1499,(R Z5737 u106 106),Z1499,Z1499⟩,⟨(R u113 Z2621 113),Z6825,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3739,(R Z7727 u94 94),Z3739,Z3739⟩⟩,⟨⟨(R u15 Z760 15),(R Z5035 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1765,(R Z6035 u82 82),Z1765,Z1765⟩,⟨(R (R Z2884 u24 24) u40 40),Z6979,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,(R Z4058 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4110 u76 76) u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u20 Z876 20),(R Z5093 u102 102),(R u20 Z876 20),(R u20 Z876 20)⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z6126 u94 94),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u122 (R Z3016 u106 106) 122),(R Z7029 u44 44),(R u122 (R Z3016 u106 106) 122),(R u122 (R Z3016 u106 106) 122)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4458 u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1106 88),(R (R Z5379 u100 100) u120 120),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2145,Z6483,Z2145,Z2145⟩,⟨(R (R u127 (R Z3263 u111 111) 127) u128 128),(R (R Z7227 u82 82) u94 94),(R (R u127 (R Z3263 u111 111) 127) u128 128),(R (R u127 (R Z3263 u111 111) 127) u128 128)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4742 u76 76) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1366,(R Z5598 u100 100),Z1366,Z1366⟩,⟨(R u112 (R u104 Z2495 104) 112),Z6736,(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,⟨Z3613,Z7593,Z3613,Z3613⟩⟩,⟨⟨Z680,(R (R Z4945 u76 76) u106 106),Z680,Z680⟩,⟨Z1520,(R (R Z5780 u100 100) u120 120),Z1520,Z1520⟩,⟨(R u113 Z2731 113),Z6859,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3830,Z7766,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4156 u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z967 u84 84),(R Z5131 u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1912,(R (R Z6190 u82 82) u94 94),Z1912,Z1912⟩,⟨(R u124 (R u122 Z3111 122) 124),(R Z7096 u94 94),(R u124 (R u122 Z3111 122) 124),(R u124 (R u122 Z3111 122) 124)⟩⟩,⟨⟨Z271,(R Z4520 u102 102),Z271,Z271⟩,⟨Z1181,(R Z5434 u102 102),Z1181,Z1181⟩,⟨(R Z2238 u111 111),Z6535,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3394,(R Z7254 u82 82),Z3394,Z3394⟩⟩,⟨⟨Z481,(R Z4796 u120 120),Z481,Z481⟩,⟨(R u20 Z1396 20),(R Z5654 u102 102),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u113 Z2531 113),(R Z6756 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3645,Z7652,Z3645,Z3645⟩⟩,⟨⟨Z719,(R (R Z4984 u76 76) u106 106),Z719,Z719⟩,⟨(R Z1628 u24 24),(R Z5817 u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2776,Z6893,Z2776,Z2776⟩,⟨Z3915,Z7837,Z3915,Z3915⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4286 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1025,(R (R Z5158 u102 102) u106 106),Z1025,Z1025⟩,⟨Z1977,Z6243,Z1977,Z1977⟩,⟨(R u127 Z3165 127),Z7134,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4588 u100 100),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1256,(R Z5493 u106 106),Z1256,Z1256⟩,⟨Z2330,Z6618,Z2330,Z2330⟩,⟨Z3456,Z7324,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z531 15),(R Z4849 u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1454,(R Z5717 u102 102),Z1454,Z1454⟩,⟨(R u49 Z2551 49),(R Z6782 u94 94),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3686,(R (R Z7692 u44 44) u94 94),Z3686,Z3686⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5015 u76 76) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1723,Z5982,Z1723,Z1723⟩,⟨(R u63 Z2815 63),Z6929,(R u63 Z2815 63),(R u63 Z2815 63)⟩,(R Z4014 u102 102)⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4350,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1074,Z5339,Z1074,Z1074⟩,⟨Z2086,(R Z6331 u44 44),Z2086,Z2086⟩,⟨(R u122 Z3220 122),(R Z7175 u82 82),(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4663 u106 106) u120 120),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1293,(R (R Z5542 u100 100) u102 102),Z1293,Z1293⟩,⟨Z2358,Z6713,Z2358,Z2358⟩,⟨Z3524,Z7395,Z3524,Z3524⟩⟩,⟨⟨(R u15 Z622 15),(R Z4888 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1504,(R (R Z5753 u100 100) u102 102),Z1504,Z1504⟩,⟨(R u113 Z2632 113),(R Z6830 u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3749,Z7735,Z3749,Z3749⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5041 u76 76) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1782,Z6051,Z1782,Z1782⟩,⟨(R u49 Z2930 49),(R (R Z6987 u44 44) u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩,(R Z4066 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4130,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z889,Z5104,Z889,Z889⟩,⟨Z1871,Z6139,Z1871,Z1871⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z7037 u82 82),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4478 u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1129,(R (R Z5387 u102 102) u120 120),Z1129,Z1129⟩,⟨Z2189,(R Z6499 u94 94),Z2189,Z2189⟩,⟨Z3317,(R Z7235 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z441 65),(R Z4746 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1375,Z5607,Z1375,Z1375⟩,⟨(R u49 Z2510 49),Z6742,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3617,(R Z7633 u94 94),Z3617,Z3617⟩⟩,⟨⟨Z691,(R (R Z4959 u76 76) u106 106),Z691,Z691⟩,⟨Z1553,(R Z5791 u102 102),Z1553,Z1553⟩,⟨(R u113 Z2739 113),Z6870,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3861,Z7784,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4254,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z974 20),Z5140,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z1922 u102 102),(R Z6199 u82 82),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R u124 Z3122 124) u128 128),Z7110,(R (R u124 Z3122 124) u128 128),(R (R u124 Z3122 124) u128 128)⟩⟩,⟨⟨Z281,Z4536,Z281,Z281⟩,⟨(R u88 Z1222 88),(R Z5457 u106 106),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2295,Z6555,Z2295,Z2295⟩,⟨Z3412,(R Z7270 u82 82),Z3412,Z3412⟩⟩,⟨⟨Z502,Z4815,Z502,Z502⟩,⟨(R u20 Z1402 20),(R (R Z5663 u100 100) u102 102),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u113 Z2535 113),(R Z6762 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3654,(R Z7662 u44 44),Z3654,Z3654⟩⟩,⟨⟨(R Z723 u94 94),(R Z4991 u76 76),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u88 Z1649 88),(R Z5838 u106 106),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2788,(R Z6901 u82 82),Z2788,Z2788⟩,Z3978⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4296,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1038,Z5166,Z1038,Z1038⟩,⟨(R Z2002 u40 40),Z6255,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3191,(R Z7140 u44 44),Z3191,Z3191⟩⟩,⟨⟨(R u79 Z328 79),(R Z4604 u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1267,(R Z5512 u102 102),Z1267,Z1267⟩,⟨Z2340,(R Z6655 u44 44),Z2340,Z2340⟩,⟨Z3465,(R Z7338 u44 44),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z556 79),Z4858,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1490,(R (R Z5722 u102 102) u120 120),Z1490,Z1490⟩,⟨(R u122 (R u113 Z2572 113) 122),(R Z6813 u44 44),(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,⟨Z3703,(R (R Z7700 u44 44) u94 94),Z3703,Z3703⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5021 u76 76) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1735,(R Z6010 u44 44),Z1735,Z1735⟩,⟨(R u127 Z2849 127),Z6944,(R u127 Z2849 127),(R u127 Z2849 127)⟩,(R Z4024 u106 106)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4374,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1082,(R Z5345 u106 106),Z1082,Z1082⟩,⟨Z2096,(R Z6430 u44 44),Z2096,Z2096⟩,⟨(R u63 Z3234 63),(R Z7180 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4682 u120 120),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1300,(R (R Z5552 u102 102) u106 106),Z1300,Z1300⟩,⟨Z2368,Z6719,Z2368,Z2368⟩,⟨Z3538,Z7432,Z3538,Z3538⟩⟩,⟨⟨(R u79 Z646 79),(R Z4910 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1508,(R (R (R Z5758 u100 100) u102 102) u120 120),Z1508,Z1508⟩,⟨(R u113 Z2636 113),(R Z6837 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3773,Z7739,Z3773,Z3773⟩⟩,⟨⟨(R u79 Z792 79),Z5075,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1789,Z6067,Z1789,Z1789⟩,⟨(R u122 (R u113 Z2946 113) 122),Z6993,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩,(R Z4074 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4142,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z926 20),(R Z5112 u120 120),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1880,Z6155,Z1880,Z1880⟩,⟨(R u127 Z3057 127),(R Z7043 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z261,(R Z4488 u106 106),Z261,Z261⟩,⟨(R Z1154 u24 24),(R (R Z5400 u106 106) u120 120),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2218,(R (R Z6514 u44 44) u94 94),Z2218,Z2218⟩,⟨Z3325,(R (R (R Z7243 u44 44) u82 82) u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z450 65),Z4754,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1387,(R Z5617 u102 102),Z1387,Z1387⟩,⟨(R u49 Z2518 49),Z6746,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3632,(R Z7641 u94 94),Z3632,Z3632⟩⟩,⟨⟨Z702,(R (R Z4970 u76 76) u102 102),Z702,Z702⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5797 u102 102) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2753,(R Z6875 u44 44),Z2753,Z2753⟩,⟨Z3875,Z7792,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4266,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z984 20),(R (R Z5148 u100 100) u102 102),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1932,(R (R Z6215 u44 44) u82 82),Z1932,Z1932⟩,⟨(R u63 Z3137 63),Z7115,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z294,(R (R Z4554 u100 100) u102 102),Z294,Z294⟩,⟨(R (R u88 Z1232 88) u120 120),(R Z5472 u100 100),(R (R u88 Z1232 88) u120 120),(R (R u88 Z1232 88) u120 120)⟩,⟨Z2313,(R Z6583 u44 44),Z2313,Z2313⟩,⟨Z3432,(R (R Z7285 u44 44) u82 82),Z3432,Z3432⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4823 u120 120),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u20 Z1411 20),(R Z5679 u102 102),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u113 Z2539 113),(R Z6768 u94 94),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3663,(R Z7678 u44 44),Z3663,Z3663⟩⟩,⟨⟨(R u15 Z730 15),(R Z5001 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5851 u106 106) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2802 u102 102) u120 120),(R Z6907 u82 82),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,Z3990⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4318,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1049,Z5315,Z1049,Z1049⟩,⟨(R u104 Z2009 104),(R Z6275 u44 44),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z3199 u58 58),Z7150,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u79 Z340 79),Z4628,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1283,(R Z5523 u102 102),Z1283,Z1283⟩,⟨(R Z2345 u111 111),(R Z6675 u44 44),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3493,(R Z7343 u94 94),Z3493,Z3493⟩⟩,⟨⟨Z586,(R Z4867 u100 100),Z586,Z586⟩,⟨(R Z1494 u94 94),Z5731,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2595 49),Z6819,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3716,(R Z7710 u94 94),Z3716,Z3716⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5026 u76 76) u102 102) u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),Z6019,(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨(R Z2880 u40 40),Z6973,(R Z2880 u40 40),(R Z2880 u40 40)⟩,(R Z4040 u120 120)⟩⟩,⟨⟨⟨Z194,Z4404,Z194,Z194⟩,⟨Z1086,(R Z5360 u120 120),Z1086,Z1086⟩,⟨Z2109,(R Z6450 u94 94),Z2109,Z2109⟩,⟨(R u63 Z3241 63),(R Z7186 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4733 u76 76),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u122 Z1318 122),(R Z5567 u106 106),(R u122 Z1318 122),(R u122 Z1318 122)⟩,⟨(R u112 Z2378 112),Z6723,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3543,Z7451,Z3543,Z3543⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4914 u76 76) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1512,(R Z5763 u100 100),Z1512,Z1512⟩,⟨(R u20 Z2666 20),Z6844,(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3814,Z7745,Z3814,Z3814⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5080,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1812 u100 100),(R Z6083 u44 44),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2955 113),Z6999,(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R (R Z4086 u76 76) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4098 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5087,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1822,(R Z6103 u82 82),Z1822,Z1822⟩,⟨(R u124 (R u122 Z3002 122) 124),Z7013,(R u124 (R u122 Z3002 122) 124),(R u124 (R u122 Z3002 122) 124)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4432 u100 100),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1098 u24 24),(R (R Z5373 u100 100) u102 102),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R Z2134 u106 106),(R Z6474 u44 44),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3256 127),(R Z7215 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z406,(R Z4739 u76 76),Z406,Z406⟩,⟨Z1362,(R Z5588 u100 100),Z1362,Z1362⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6731 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3577,(R (R Z7583 u44 44) u94 94),Z3577,Z3577⟩⟩,⟨⟨Z671,(R Z4941 u76 76),Z671,Z671⟩,⟨Z1517,(R Z5774 u100 100),Z1517,Z1517⟩,⟨(R u49 Z2707 49),Z6853,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3827,(R Z7761 u44 44),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4152 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z964 u84 84),Z5127,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1896,(R Z6182 u82 82),Z1896,Z1896⟩,⟨(R u124 (R u122 Z3100 122) 124),Z7055,(R u124 (R u122 Z3100 122) 124),(R u124 (R u122 Z3100 122) 124)⟩⟩,⟨⟨Z268,(R Z4514 u100 100),Z268,Z268⟩,⟨(R u88 Z1162 88),Z5418,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2230,(R Z6522 u94 94),Z2230,Z2230⟩,⟨Z3380,(R Z7251 u82 82),Z3380,Z3380⟩⟩,⟨⟨Z475,(R Z4789 u100 100),Z475,Z475⟩,⟨Z1393,(R (R Z5635 u106 106) u120 120),Z1393,Z1393⟩,⟨(R u113 Z2528 113),(R (R Z6753 u82 82) u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3641,Z7648,Z3641,Z3641⟩⟩,⟨⟨Z712,(R Z4980 u76 76),Z712,Z712⟩,⟨Z1606,(R (R Z5808 u102 102) u120 120),Z1606,Z1606⟩,⟨Z2769,(R Z6884 u82 82),Z2769,Z2769⟩,⟨Z3881,Z7813,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4280 u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u20 Z995 20) u24 24),(R (R Z5154 u100 100) u120 120),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z1943,(R Z6226 u82 82),Z1943,Z1943⟩,⟨(R u127 Z3154 127),Z7131,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z299 u102 102),(R Z4568 u100 100),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1247,(R Z5488 u106 106),Z1247,Z1247⟩,⟨Z2327,(R Z6610 u44 44),Z2327,Z2327⟩,⟨Z3439,(R Z7296 u94 94),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z519 15),(R Z4839 u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5712 u100 100),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u49 Z2545 49),Z6776,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3680,Z7685,Z3680,Z3680⟩⟩,⟨⟨(R u15 Z737 15),(R Z5011 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5963 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2808 63),Z6917,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z4006⟩⟩,⟨⟨⟨Z141,(R Z4334 u102 102),Z141,Z141⟩,⟨Z1070,(R Z5331 u102 102),Z1070,Z1070⟩,⟨(R (R u104 (R (R Z2079 u100 100) u102 102) 104) u120 120),(R Z6306 u94 94),(R (R u104 (R (R Z2079 u100 100) u102 102) 104) u120 120),(R (R u104 (R (R Z2079 u100 100) u102 102) 104) u120 120)⟩,⟨(R u122 Z3208 122),Z7167,(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨Z353,(R Z4656 u106 106),Z353,Z353⟩,⟨Z1289,(R Z5535 u106 106),Z1289,Z1289⟩,⟨Z2355,Z6691,Z2355,Z2355⟩,⟨Z3512,Z7385,Z3512,Z3512⟩⟩,⟨⟨(R Z591 u44 44),(R Z4875 u102 102),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1501,(R Z5740 u120 120),Z1501,Z1501⟩,⟨(R u113 Z2622 113),Z6826,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3741,(R Z7728 u94 94),Z3741,Z3741⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5036 u76 76) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1770,Z6038,Z1770,Z1770⟩,⟨(R (R Z2885 u24 24) u40 40),Z6980,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,(R Z4060 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4112 u76 76) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z877 20),(R Z5095 u106 106),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z6127 u94 94),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u63 Z3031 63),Z7031,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z233 65),Z4470,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1112,(R Z5381 u100 100),Z1112,Z1112⟩,⟨Z2154,(R Z6494 u94 94),Z2154,Z2154⟩,⟨(R u63 Z3266 63),(R Z7228 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4743 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1369,(R Z5599 u102 102),Z1369,Z1369⟩,⟨(R u112 (R u104 Z2498 104) 112),(R Z6737 u94 94),(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,⟨Z3614,Z7595,Z3614,Z3614⟩⟩,⟨⟨Z688,(R (R Z4949 u76 76) u120 120),Z688,Z688⟩,⟨Z1521,(R (R Z5787 u100 100) u120 120),Z1521,Z1521⟩,⟨(R u113 Z2732 113),Z6860,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3831,Z7772,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4164 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z969,Z5137,Z969,Z969⟩,⟨(R Z1918 u102 102),(R (R Z6191 u82 82) u94 94),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u124 (R u122 Z3112 122) 124),(R Z7102 u44 44),(R u124 (R u122 Z3112 122) 124),(R u124 (R u122 Z3112 122) 124)⟩⟩,⟨⟨Z272,Z4524,Z272,Z272⟩,⟨(R u88 Z1210 88),(R Z5447 u106 106),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨(R Z2240 u111 111),Z6539,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3395,(R Z7255 u82 82),Z3395,Z3395⟩⟩,⟨⟨Z483,(R Z4804 u102 102),Z483,Z483⟩,⟨Z1397,Z5655,Z1397,Z1397⟩,⟨(R u113 Z2532 113),(R (R Z6759 u44 44) u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3649,Z7654,Z3649,Z3649⟩⟩,⟨⟨(R Z720 u94 94),(R Z4986 u76 76),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1629,(R (R Z5820 u106 106) u120 120),Z1629,Z1629⟩,⟨Z2777,(R Z6896 u44 44),Z2777,Z2777⟩,⟨Z3930,Z7838,Z3930,Z3930⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4288 u106 106),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1031,(R Z5160 u102 102),Z1031,Z1031⟩,⟨(R Z1998 u40 40),Z6246,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u127 Z3166 127),Z7135,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4592 u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1260,Z5509,Z1260,Z1260⟩,⟨Z2331,Z6619,Z2331,Z2331⟩,⟨Z3458,Z7329,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z550 79),(R Z4850 u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1455,(R (R Z5718 u102 102) u106 106),Z1455,Z1455⟩,⟨(R u113 Z2568 113),Z6790,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3688,(R Z7693 u94 94),Z3688,Z3688⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5016 u76 76) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1726,Z5983,Z1726,Z1726⟩,⟨(R u63 Z2826 63),Z6934,(R u63 Z2826 63),(R u63 Z2826 63)⟩,(R Z4016 u102 102)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4358 u120 120),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1075,Z5340,Z1075,Z1075⟩,⟨Z2087,Z6338,Z2087,Z2087⟩,⟨(R (R Z3227 u94 94) u128 128),(R Z7176 u82 82),(R (R Z3227 u94 94) u128 128),(R (R Z3227 u94 94) u128 128)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4664 u106 106) u120 120),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1294,(R (R Z5544 u100 100) u106 106),Z1294,Z1294⟩,⟨Z2365,(R Z6714 u82 82),Z2365,Z2365⟩,⟨Z3528,(R Z7423 u94 94),Z3528,Z3528⟩⟩,⟨⟨(R u15 Z630 15),(R Z4905 u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1505,(R (R (R Z5754 u100 100) u102 102) u106 106),Z1505,Z1505⟩,⟨(R u113 Z2633 113),(R (R Z6834 u44 44) u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3756,(R Z7736 u44 44),Z3756,Z3756⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5055 u76 76) u120 120),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1786,Z6054,Z1786,Z1786⟩,⟨(R u49 Z2932 49),(R Z6989 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4068 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4134,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z917,(R Z5105 u100 100),Z917,Z917⟩,⟨Z1873,Z6147,Z1873,Z1873⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z7040 u82 82),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨Z244,Z4482,Z244,Z244⟩,⟨(R Z1150 u24 24),(R Z5390 u106 106),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2211 u44 44),(R Z6502 u94 94),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3318,(R Z7236 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4748 u76 76) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1376,(R (R Z5608 u100 100) u102 102),Z1376,Z1376⟩,⟨(R u49 Z2511 49),(R Z6743 u44 44),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3618,(R Z7635 u94 94),Z3618,Z3618⟩⟩,⟨⟨Z693,(R Z4966 u76 76),Z693,Z693⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5793 u102 102) u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2743 113),Z6871,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3866,(R Z7788 u44 44),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4258,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z978 20),(R Z5141 u106 106),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1929,(R Z6210 u82 82),Z1929,Z1929⟩,⟨Z3124,Z7112,Z3124,Z3124⟩⟩,⟨⟨Z285,(R Z4542 u120 120),Z285,Z285⟩,⟨(R u88 (R Z1229 u84 84) 88),(R (R Z5464 u100 100) u102 102),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨Z2300,Z6558,Z2300,Z2300⟩,⟨Z3417,(R (R Z7278 u44 44) u82 82),Z3417,Z3417⟩⟩,⟨⟨(R Z506 u76 76),(R Z4816 u100 100),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u20 Z1405 20),(R Z5666 u100 100),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u113 Z2536 113),Z6764,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3656,Z7665,Z3656,Z3656⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4992 u76 76) u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5840 u106 106) u120 120),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2797,(R Z6902 u82 82),Z2797,Z2797⟩,Z3980⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4304 u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1044,(R Z5173 u106 106),Z1044,Z1044⟩,⟨(R u104 Z2004 104),Z6262,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z3192,Z7141,Z3192,Z3192⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4610 u102 102) u120 120),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1268,(R Z5514 u106 106),Z1268,Z1268⟩,⟨(R Z2342 u111 111),Z6659,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3467,Z7339,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4859 u100 100) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1491,(R Z5724 u102 102),Z1491,Z1491⟩,⟨(R u113 Z2573 113),Z6815,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3706,(R Z7702 u94 94),Z3706,Z3706⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5022 u76 76) u102 102) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1736,(R Z6011 u44 44),Z1736,Z1736⟩,⟨(R u127 Z2850 127),Z6961,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z4028⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z4384 u100 100),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1083,(R Z5349 u120 120),Z1083,Z1083⟩,⟨Z2104,(R Z6431 u44 44),Z2104,Z2104⟩,⟨(R u63 Z3235 63),(R (R Z7183 u44 44) u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4698 u120 120),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1302,(R Z5554 u102 102),Z1302,Z1302⟩,⟨(R Z2370 u48 48),(R Z6720 u94 94),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨Z3539,(R Z7441 u94 94),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4911 u76 76) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1509,(R (R Z5760 u100 100) u102 102),Z1509,Z1509⟩,⟨Z2645,Z6840,Z2645,Z2645⟩,⟨Z3794,Z7742,Z3794,Z3794⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),Z5077,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1791,Z6071,Z1791,Z1791⟩,⟨(R u122 (R u113 Z2947 113) 122),(R Z6996 u44 44),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩,(R Z4078 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4146,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z935,Z5114,Z935,Z935⟩,⟨Z1886,Z6159,Z1886,Z1886⟩,⟨(R u127 Z3061 127),(R Z7047 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z262,Z4494,Z262,Z262⟩,⟨(R u88 Z1156 88),(R Z5402 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2219,(R (R Z6515 u44 44) u94 94),Z2219,Z2219⟩,⟨Z3326,(R (R Z7245 u82 82) u94 94),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z452 65),Z4757,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1388,(R (R Z5618 u102 102) u106 106),Z1388,Z1388⟩,⟨(R u49 Z2524 49),(R Z6748 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3633,Z7643,Z3633,Z3633⟩⟩,⟨⟨Z704,(R (R Z4972 u76 76) u106 106),Z704,Z704⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5799 u102 102) u106 106) u120 120),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2756,(R Z6876 u44 44),Z2756,Z2756⟩,⟨Z3877,Z7794,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4272,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z985 20),(R Z5149 u100 100),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1933,(R Z6218 u82 82),Z1933,Z1933⟩,⟨(R u63 Z3140 63),(R (R Z7123 u44 44) u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4556 u100 100) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u120 120),(R Z5473 u102 102),(R (R u88 (R Z1233 u84 84) 88) u120 120),(R (R u88 (R Z1233 u84 84) 88) u120 120)⟩,⟨Z2316,Z6587,Z2316,Z2316⟩,⟨Z3433,(R Z7287 u82 82),Z3433,Z3433⟩⟩,⟨⟨(R Z510 u106 106),Z4825,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1421,(R (R Z5690 u106 106) u120 120),Z1421,Z1421⟩,⟨(R u113 Z2540 113),Z6769,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3665,(R Z7679 u44 44),Z3665,Z3665⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5002 u76 76) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5891,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2803 u102 102) u120 120),(R Z6909 u82 82),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩,Z3994⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4322,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1051,(R Z5320 u106 106),Z1051,Z1051⟩,⟨(R u104 Z2010 104),Z6278,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z3200 u58 58),Z7159,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u79 Z341 79),Z4632,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1285,(R Z5525 u106 106),Z1285,Z1285⟩,⟨(R Z2347 u111 111),(R Z6678 u44 44),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3495,(R Z7350 u94 94),Z3495,Z3495⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4869 u102 102) u106 106),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1495 u94 94),(R Z5732 u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2596 49),Z6820,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3719,(R Z7720 u94 94),Z3719,Z3719⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5028 u76 76) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6023,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R Z2881 u24 24),Z6974,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z4048⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4410 u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1093,(R Z5363 u100 100),Z1093,Z1093⟩,⟨Z2122,(R Z6451 u94 94),Z2122,Z2122⟩,⟨(R u63 Z3244 63),(R Z7190 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4735 u76 76),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u122 Z1324 122),(R (R Z5569 u106 106) u120 120),(R u122 Z1324 122),(R u122 Z1324 122)⟩,⟨Z2384,(R Z6726 u44 44),Z2384,Z2384⟩,⟨Z3553,Z7466,Z3553,Z3553⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4918 u76 76) u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1513,(R (R Z5768 u100 100) u106 106),Z1513,Z1513⟩,⟨(R Z2668 u60 60),Z6845,(R Z2668 u60 60),(R Z2668 u60 60)⟩,⟨Z3816,Z7746,Z3816,Z3816⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5081 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1813 u100 100),Z6087,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2956 113),Z7001,(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R (R Z4088 u76 76) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4100 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5088,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1828,Z6106,Z1828,Z1828⟩,⟨(R u124 (R u122 Z3004 122) 124),Z7014,(R u124 (R u122 Z3004 122) 124),(R u124 (R u122 Z3004 122) 124)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4434 u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1102 u24 24),(R Z5374 u100 100),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2141,(R Z6475 u44 44),Z2141,Z2141⟩,⟨(R u127 Z3257 127),(R (R Z7216 u82 82) u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4740 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1363,(R Z5591 u106 106),Z1363,Z1363⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6732,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3589,(R Z7585 u94 94),Z3589,Z3589⟩⟩,⟨⟨Z676,(R (R Z4942 u76 76) u100 100),Z676,Z676⟩,⟨Z1518,(R (R Z5776 u100 100) u120 120),Z1518,Z1518⟩,⟨(R u49 Z2719 49),Z6854,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3828,Z7763,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4153 u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z965 u84 84),(R Z5128 u100 100),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1897,(R Z6186 u82 82),Z1897,Z1897⟩,⟨(R u124 (R u122 Z3101 122) 124),Z7056,(R u124 (R u122 Z3101 122) 124),(R u124 (R u122 Z3101 122) 124)⟩⟩,⟨⟨Z269,(R Z4516 u100 100),Z269,Z269⟩,⟨Z1167,(R Z5422 u102 102),Z1167,Z1167⟩,⟨(R Z2236 u111 111),(R Z6526 u94 94),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3392,(R (R Z7252 u44 44) u82 82),Z3392,Z3392⟩⟩,⟨⟨Z478,(R Z4790 u102 102),Z478,Z478⟩,⟨Z1394,(R Z5637 u106 106),Z1394,Z1394⟩,⟨(R u113 Z2529 113),(R Z6754 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3642,Z7649,Z3642,Z3642⟩⟩,⟨⟨Z715,(R (R Z4981 u76 76) u100 100),Z715,Z715⟩,⟨Z1618,(R Z5810 u102 102),Z1618,Z1618⟩,⟨Z2773,Z6885,Z2773,Z2773⟩,⟨Z3883,Z7815,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4282,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u20 Z996 20) u24 24),(R Z5156 u100 100),(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨Z1944,Z6234,Z1944,Z1944⟩,⟨(R u127 Z3163 127),(R Z7132 u44 44),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z300,(R Z4572 u100 100),Z300,Z300⟩,⟨Z1248,(R Z5489 u106 106),Z1248,Z1248⟩,⟨Z2328,(R Z6611 u44 44),Z2328,Z2328⟩,⟨Z3452,Z7304,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z524 15),(R Z4840 u102 102),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1447,(R (R Z5714 u100 100) u120 120),Z1447,Z1447⟩,⟨(R u49 Z2547 49),Z6777,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3682,(R Z7688 u94 94),Z3682,Z3682⟩⟩,⟨⟨(R u15 Z739 15),(R (R (R Z5012 u76 76) u100 100) u102 102),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5966,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2811 63),Z6920,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z4008⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4342 u106 106),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1071,(R Z5333 u106 106),Z1071,Z1071⟩,⟨Z2083,Z6311,Z2083,Z2083⟩,⟨(R u122 Z3209 122),Z7168,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4661 u106 106) u120 120),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1290,(R Z5539 u120 120),Z1290,Z1290⟩,⟨Z2356,Z6695,Z2356,Z2356⟩,⟨Z3517,(R Z7389 u44 44),Z3517,Z3517⟩⟩,⟨⟨Z618,(R Z4876 u106 106),Z618,Z618⟩,⟨Z1502,(R Z5744 u120 120),Z1502,Z1502⟩,⟨(R u113 Z2623 113),Z6827,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3742,(R Z7730 u94 94),Z3742,Z3742⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5037 u76 76) u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1771,Z6039,Z1771,Z1771⟩,⟨Z2912,(R Z6982 u94 94),Z2912,Z2912⟩,(R Z4062 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4126,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z878 20),Z5102,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R (R Z1843 u40 40) u44 44),Z6131,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u63 Z3036 63),Z7032,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z237 65),Z4472,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 Z1118 88),(R Z5382 u102 102),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨(R (R Z2157 u44 44) u58 58),(R Z6495 u94 94),(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨(R u63 Z3268 63),(R (R Z7233 u44 44) u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4744 u76 76) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1370,(R Z5601 u106 106),Z1370,Z1370⟩,⟨(R (R u112 (R Z2503 u111 111) 112) u128 128),Z6738,(R (R u112 (R Z2503 u111 111) 112) u128 128),(R (R u112 (R Z2503 u111 111) 112) u128 128)⟩,⟨Z3615,(R Z7618 u44 44),Z3615,Z3615⟩⟩,⟨⟨Z689,(R Z4951 u76 76),Z689,Z689⟩,⟨Z1525,(R (R Z5789 u102 102) u106 106),Z1525,Z1525⟩,⟨(R u113 Z2733 113),Z6861,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3832,Z7774,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4168,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z972 20),(R Z5138 u100 100),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R Z1919 u102 102),(R Z6194 u82 82),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u124 (R u122 Z3113 122) 124),Z7104,(R u124 (R u122 Z3113 122) 124),(R u124 (R u122 Z3113 122) 124)⟩⟩,⟨⟨Z273,(R Z4528 u106 106),Z273,Z273⟩,⟨(R u88 Z1211 88),(R Z5454 u100 100),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨(R Z2241 u111 111),(R Z6550 u44 44),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3397,(R Z7262 u82 82),Z3397,Z3397⟩⟩,⟨⟨Z484,(R Z4806 u106 106),Z484,Z484⟩,⟨(R u20 Z1399 20),(R Z5656 u106 106),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u113 Z2533 113),(R Z6760 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3651,(R Z7655 u44 44),Z3651,Z3651⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z4988 u76 76) u120 120),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1630 u24 24),Z5823,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2778,Z6897,Z2778,Z2778⟩,⟨(R Z3934 u100 100),Z7849,(R Z3934 u100 100),(R Z3934 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4292,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1032,(R (R Z5162 u102 102) u120 120),Z1032,Z1032⟩,⟨(R Z1999 u40 40),(R Z6250 u94 94),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z3175,Z7137,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4596 u102 102) u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1262,Z5510,Z1262,Z1262⟩,⟨Z2338,Z6623,Z2338,Z2338⟩,⟨Z3463,(R Z7332 u94 94),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z551 79),(R Z4852 u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1470,(R Z5719 u102 102),Z1470,Z1470⟩,⟨(R u122 (R u113 Z2569 113) 122),Z6791,(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,⟨Z3697,(R Z7694 u94 94),Z3697,Z3697⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5018 u76 76) u100 100) u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1729,(R Z5987 u94 94),Z1729,Z1729⟩,⟨(R u127 Z2846 127),(R Z6935 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z4020⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4366,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1076,Z5341,Z1076,Z1076⟩,⟨Z2089,(R Z6406 u94 94),Z2089,Z2089⟩,⟨(R u63 Z3232 63),(R (R Z7177 u82 82) u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4672 u106 106),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1296,(R (R Z5548 u100 100) u120 120),Z1296,Z1296⟩,⟨Z2366,Z6715,Z2366,Z2366⟩,⟨Z3533,(R Z7429 u44 44),Z3533,Z3533⟩⟩,⟨⟨(R u15 Z634 15),(R Z4908 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1506,(R (R Z5755 u100 100) u102 102),Z1506,Z1506⟩,⟨(R u113 Z2634 113),(R Z6835 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3763,Z7737,Z3763,Z3763⟩⟩,⟨⟨(R u79 Z787 79),Z5073,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1787,(R Z6058 u94 94),Z1787,Z1787⟩,⟨(R u122 (R u113 Z2940 113) 122),(R Z6990 u94 94),(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩,(R Z4070 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4136,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z922 20),(R Z5106 u102 102),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1874,(R Z6150 u44 44),Z1874,Z1874⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z7041 u82 82),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z247,Z4484,Z247,Z247⟩,⟨(R Z1151 u24 24),Z5392,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2214 u44 44),(R Z6503 u94 94),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3320,(R (R Z7238 u82 82) u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z447 65),(R Z4750 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1381,(R (R Z5614 u100 100) u120 120),Z1381,Z1381⟩,⟨(R u49 Z2514 49),Z6744,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3619,(R (R Z7638 u44 44) u94 94),Z3619,Z3619⟩⟩,⟨⟨Z694,(R Z4968 u76 76),Z694,Z694⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5795 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2744 113),Z6872,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3873,(R Z7789 u44 44),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4260,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z979 20),(R Z5145 u120 120),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1930,(R Z6211 u82 82),Z1930,Z1930⟩,⟨(R u63 Z3127 63),(R Z7113 u44 44),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z287,(R Z4544 u120 120),Z287,Z287⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u120 120),(R (R Z5466 u100 100) u106 106),(R (R u88 (R Z1230 u84 84) 88) u120 120),(R (R u88 (R Z1230 u84 84) 88) u120 120)⟩,⟨Z2303,Z6559,Z2303,Z2303⟩,⟨Z3418,(R Z7279 u82 82),Z3418,Z3418⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4817 u102 102),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1406,(R (R Z5669 u100 100) u120 120),Z1406,Z1406⟩,⟨(R u113 Z2537 113),Z6766,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3660,(R Z7673 u44 44),Z3660,Z3660⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4993 u76 76) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1659,(R Z5842 u106 106),Z1659,Z1659⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z6905 u82 82),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3986⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4312,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1046,(R (R Z5175 u106 106) u120 120),Z1046,Z1046⟩,⟨(R u104 Z2006 104),Z6270,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z3197,Z7142,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4612 u102 102) u120 120),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1273,Z5521,Z1273,Z1273⟩,⟨(R Z2343 u111 111),Z6667,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3488,Z7340,Z3488,Z3488⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4861 u100 100) u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1492,(R Z5725 u106 106),Z1492,Z1492⟩,⟨(R u122 (R u113 Z2575 113) 122),Z6816,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,⟨Z3708,(R Z7708 u94 94),Z3708,Z3708⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5023 u76 76) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1737,Z6015,Z1737,Z1737⟩,⟨(R u127 Z2852 127),(R Z6971 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z4032⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R Z4386 u102 102),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1084,Z5352,Z1084,Z1084⟩,⟨Z2105,Z6435,Z2105,Z2105⟩,⟨(R u63 Z3238 63),(R Z7184 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4700 u120 120),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1305,(R (R Z5556 u102 102) u120 120),Z1305,Z1305⟩,⟨(R Z2372 u48 48),Z6721,(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨Z3540,(R Z7442 u94 94),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4912 u76 76) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1510,(R (R Z5761 u100 100) u106 106),Z1510,Z1510⟩,⟨Z2647,Z6842,Z2647,Z2647⟩,⟨Z3810,(R Z7743 u44 44),Z3810,Z3810⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R Z5078 u100 100),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1809,Z6079,Z1809,Z1809⟩,⟨(R u113 Z2952 113),Z6997,(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4080 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4147,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z960,Z5115,Z960,Z960⟩,⟨Z1892,Z6163,Z1892,Z1892⟩,⟨(R u127 Z3062 127),(R (R Z7048 u44 44) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z263,(R Z4502 u120 120),Z263,Z263⟩,⟨(R u88 Z1158 88),(R Z5405 u120 120),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2223,(R Z6518 u94 94),Z2223,Z2223⟩,⟨Z3372,(R (R Z7246 u82 82) u94 94),Z3372,Z3372⟩⟩,⟨⟨Z459,(R Z4758 u100 100),Z459,Z459⟩,⟨Z1389,(R (R Z5622 u102 102) u120 120),Z1389,Z1389⟩,⟨(R u113 Z2525 113),(R Z6749 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3635,Z7644,Z3635,Z3635⟩⟩,⟨⟨Z706,(R (R Z4976 u76 76) u120 120),Z706,Z706⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5801 u102 102) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2765,Z6878,Z2765,Z2765⟩,⟨Z3878,(R Z7809 u44 44),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4274 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z986 20),(R (R Z5150 u100 100) u106 106),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1934,(R Z6219 u82 82),Z1934,Z1934⟩,⟨(R u127 Z3151 127),(R Z7125 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4560 u100 100),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R u88 (R Z1234 u84 84) 88) u120 120),(R (R Z5474 u102 102) u106 106),(R (R u88 (R Z1234 u84 84) 88) u120 120),(R (R u88 (R Z1234 u84 84) 88) u120 120)⟩,⟨Z2318,Z6590,Z2318,Z2318⟩,⟨Z3434,(R Z7288 u82 82),Z3434,Z3434⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4827,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u124 Z1424 124),(R Z5692 u106 106),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2541,Z6771,Z2541,Z2541⟩,⟨Z3666,(R Z7680 u44 44),Z3666,Z3666⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5003 u76 76) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5955,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2804 u102 102),(R (R Z6912 u44 44) u82 82),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3996⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4326,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1052,(R Z5324 u120 120),Z1052,Z1052⟩,⟨(R u104 Z2013 104),Z6282,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z3201,Z7160,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z343 79),(R Z4640 u120 120),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1286,Z5531,Z1286,Z1286⟩,⟨Z2348,(R Z6679 u44 44),Z2348,Z2348⟩,⟨Z3496,(R Z7351 u94 94),Z3496,Z3496⟩⟩,⟨⟨(R Z588 u44 44),(R Z4870 u102 102),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1496 u94 94),(R Z5733 u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2597 49),Z6823,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3733,(R (R Z7724 u44 44) u94 94),Z3733,Z3733⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z5029 u76 76) u106 106),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R (R Z1762 u100 100) u106 106),Z6031,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6977 u44 44),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,(R Z4050 u76 76)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4420,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1094,(R Z5364 u102 102),Z1094,Z1094⟩,⟨(R Z2130 u106 106),Z6454,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3247 63),(R (R Z7191 u82 82) u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4736 u76 76),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R u122 Z1330 122),(R Z5571 u106 106),(R u122 Z1330 122),(R u122 Z1330 122)⟩,⟨(R u112 Z2390 112),Z6727,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3559,Z7486,Z3559,Z3559⟩⟩,⟨⟨(R u79 Z659 79),(R Z4920 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1514,(R (R Z5769 u100 100) u106 106),Z1514,Z1514⟩,⟨(R (R (R Z2696 u84 84) u100 100) u120 120),Z6846,(R (R (R Z2696 u84 84) u100 100) u120 120),(R (R (R Z2696 u84 84) u100 100) u120 120)⟩,⟨Z3817,Z7755,Z3817,Z3817⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5082,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1814 u100 100),Z6091,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2958 113),Z7006,(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4090 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4104 u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u20 Z875 20),Z5091,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1834,Z6107,Z1834,Z1834⟩,⟨(R u124 (R u122 Z3006 122) 124),(R Z7028 u44 44),(R u124 (R u122 Z3006 122) 124),(R u124 (R u122 Z3006 122) 124)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4444 u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1105 88),(R (R Z5375 u100 100) u106 106),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2143,Z6479,Z2143,Z2143⟩,⟨(R u127 Z3261 127),(R (R Z7222 u44 44) u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4741 u76 76) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1364,Z5597,Z1364,Z1364⟩,⟨(R u112 (R u104 Z2491 104) 112),Z6735,(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,⟨Z3602,(R Z7592 u44 44),Z3602,Z3602⟩⟩,⟨⟨Z679,(R (R Z4943 u76 76) u102 102),Z679,Z679⟩,⟨Z1519,(R Z5778 u100 100),Z1519,Z1519⟩,⟨(R u113 Z2727 113),(R Z6858 u44 44),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3829,Z7764,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4155 u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z966 u84 84),(R Z5129 u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1911,(R Z6187 u82 82),Z1911,Z1911⟩,⟨(R u124 Z3106 124),Z7065,(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨Z270,(R Z4518 u102 102),Z270,Z270⟩,⟨Z1171,(R Z5424 u106 106),Z1171,Z1171⟩,⟨(R Z2237 u111 111),(R Z6527 u94 94),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3393,(R Z7253 u82 82),Z3393,Z3393⟩⟩,⟨⟨Z480,(R Z4792 u106 106),Z480,Z480⟩,⟨Z1395,(R Z5653 u100 100),Z1395,Z1395⟩,⟨(R u113 Z2530 113),(R Z6755 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3644,Z7650,Z3644,Z3644⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z4982 u76 76) u102 102),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1627 u24 24),(R (R Z5815 u102 102) u120 120),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2775,Z6891,Z2775,Z2775⟩,⟨Z3886,(R Z7835 u44 44),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4284,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,(R Z5157 u102 102),Z1023,Z1023⟩,⟨(R Z1945 u40 40),Z6242,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u127 Z3164 127),Z7133,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4580 u100 100) u120 120),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1254,(R (R Z5491 u106 106) u120 120),Z1254,Z1254⟩,⟨Z2329,Z6615,Z2329,Z2329⟩,⟨Z3455,(R Z7321 u94 94),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z529 15),(R Z4842 u106 106),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1452,(R Z5716 u100 100),Z1452,Z1452⟩,⟨(R u49 Z2548 49),Z6781,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3683,(R Z7689 u94 94),Z3683,Z3683⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5014 u76 76) u100 100) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1712,Z5978,Z1712,Z1712⟩,⟨(R u63 Z2814 63),(R Z6921 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,(R Z4012 u100 100)⟩⟩,⟨⟨⟨Z159,(R Z4344 u106 106),Z159,Z159⟩,⟨Z1072,(R Z5337 u120 120),Z1072,Z1072⟩,⟨Z2084,(R Z6330 u44 44),Z2084,Z2084⟩,⟨Z3211,(R Z7173 u82 82),Z3211,Z3211⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z4662 u106 106) u120 120),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1291,Z5541,Z1291,Z1291⟩,⟨Z2357,Z6703,Z2357,Z2357⟩,⟨Z3522,Z7392,Z3522,Z3522⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4886 u106 106) u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1503,(R Z5751 u120 120),Z1503,Z1503⟩,⟨(R u113 Z2624 113),(R Z6829 u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3746,Z7733,Z3746,Z3746⟩⟩,⟨⟨(R u15 Z764 15),(R (R (R Z5039 u76 76) u106 106) u120 120),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1772,Z6050,Z1772,Z1772⟩,⟨(R u49 Z2927 49),(R Z6984 u94 94),(R u49 Z2927 49),(R u49 Z2927 49)⟩,(R Z4064 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4128,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z879 20),Z5103,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R (R Z1844 u40 40) u44 44),Z6135,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u63 Z3037 63),Z7034,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4476 u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R Z5383 u102 102) u106 106),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R (R Z2162 u44 44) u58 58),(R Z6498 u94 94),(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨(R u63 Z3273 63),(R Z7234 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4745 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1371,(R Z5605 u120 120),Z1371,Z1371⟩,⟨(R u49 Z2509 49),Z6739,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3616,Z7630,Z3616,Z3616⟩⟩,⟨⟨Z690,(R (R Z4957 u76 76) u102 102),Z690,Z690⟩,⟨Z1526,(R Z5790 u102 102),Z1526,Z1526⟩,⟨(R u113 Z2738 113),(R Z6869 u44 44),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3854,Z7783,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4178 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z973 20),(R Z5139 u102 102),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1920 u102 102),(R Z6195 u82 82),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u124 Z3117 124),(R Z7107 u94 94),(R u124 Z3117 124),(R u124 Z3117 124)⟩⟩,⟨⟨Z276,Z4532,Z276,Z276⟩,⟨(R u88 Z1216 88),(R Z5455 u102 102),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u124 (R u112 Z2274 112) 124),(R Z6551 u44 44),(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,⟨Z3399,(R Z7269 u82 82),Z3399,Z3399⟩⟩,⟨⟨Z491,Z4813,Z491,Z491⟩,⟨Z1400,Z5662,Z1400,Z1400⟩,⟨(R u113 Z2534 113),(R Z6761 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3652,Z7657,Z3652,Z3652⟩⟩,⟨⟨(R Z722 u94 94),(R Z4990 u76 76),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1631 u24 24),Z5827,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2779,Z6899,Z2779,Z2779⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4294,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1037,(R Z5164 u102 102),Z1037,Z1037⟩,⟨(R Z2001 u40 40),Z6254,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3177,Z7139,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z320 15),(R Z4600 u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1264,(R Z5511 u100 100),Z1264,Z1264⟩,⟨Z2339,(R Z6654 u44 44),Z2339,Z2339⟩,⟨Z3464,Z7333,Z3464,Z3464⟩⟩,⟨⟨(R u79 Z555 79),(R Z4856 u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1471,(R Z5720 u102 102),Z1471,Z1471⟩,⟨(R u113 Z2570 113),Z6810,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3699,(R Z7695 u94 94),Z3699,Z3699⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5020 u76 76) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1734,Z5991,Z1734,Z1734⟩,⟨(R u127 Z2847 127),Z6936,(R u127 Z2847 127),(R u127 Z2847 127)⟩,(R Z4022 u106 106)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4370,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1081,(R Z5343 u102 102),Z1081,Z1081⟩,⟨Z2090,Z6411,Z2090,Z2090⟩,⟨(R u63 Z3233 63),(R Z7178 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4676,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1299,(R Z5550 u100 100),Z1299,Z1299⟩,⟨Z2367,Z6716,Z2367,Z2367⟩,⟨Z3536,Z7431,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z645 79),(R Z4909 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1507,(R (R Z5756 u100 100) u102 102),Z1507,Z1507⟩,⟨(R u113 Z2635 113),(R Z6836 u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3765,Z7738,Z3765,Z3765⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),Z5074,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z1788,Z6063,Z1788,Z1788⟩,⟨(R u122 (R u113 Z2943 113) 122),Z6992,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩,(R Z4072 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4138,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z925 20),(R Z5108 u106 106),(R u20 Z925 20),(R u20 Z925 20)⟩,⟨Z1875,(R Z6151 u44 44),Z1875,Z1875⟩,⟨(R u127 Z3056 127),(R (R Z7042 u82 82) u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z256,(R Z4486 u106 106),Z256,Z256⟩,⟨(R Z1153 u24 24),(R Z5394 u120 120),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2217,(R Z6510 u94 94),Z2217,Z2217⟩,⟨Z3324,(R (R Z7240 u82 82) u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z449 65),Z4752,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1382,(R Z5616 u100 100),Z1382,Z1382⟩,⟨(R u49 Z2515 49),Z6745,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3620,(R Z7640 u94 94),Z3620,Z3620⟩⟩,⟨⟨Z695,(R (R Z4969 u76 76) u100 100),Z695,Z695⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5796 u102 102) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2745 113),(R Z6874 u44 44),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3874,Z7791,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4262,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z980 20),Z5147,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1931,(R (R Z6214 u44 44) u82 82),Z1931,Z1931⟩,⟨(R u63 Z3128 63),Z7114,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z290,Z4552,Z290,Z290⟩,⟨(R (R u88 (R Z1231 u84 84) 88) u120 120),(R (R Z5470 u100 100) u120 120),(R (R u88 (R Z1231 u84 84) 88) u120 120),(R (R u88 (R Z1231 u84 84) 88) u120 120)⟩,⟨Z2304,Z6563,Z2304,Z2304⟩,⟨Z3420,(R (R Z7284 u44 44) u82 82),Z3420,Z3420⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4819 u106 106),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u20 Z1408 20),(R Z5671 u100 100),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u113 Z2538 113),Z6767,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3661,Z7674,Z3661,Z3661⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4995 u76 76) u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5844 u106 106) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2801 u120 120),(R (R Z6906 u82 82) u94 94),(R Z2801 u120 120),(R Z2801 u120 120)⟩,Z3988⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4314,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1048,(R Z5177 u106 106),Z1048,Z1048⟩,⟨(R u104 Z2007 104),(R Z6274 u44 44),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R Z3198 u58 58),(R Z7147 u44 44),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4624 u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1282,(R Z5522 u100 100),Z1282,Z1282⟩,⟨(R Z2344 u111 111),(R Z6674 u44 44),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3491,Z7341,Z3491,Z3491⟩⟩,⟨⟨Z579,(R (R Z4865 u100 100) u120 120),Z579,Z579⟩,⟨Z1493,Z5726,Z1493,Z1493⟩,⟨Z2594,(R Z6818 u94 94),Z2594,Z2594⟩,⟨Z3710,(R Z7709 u94 94),Z3710,Z3710⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5024 u76 76) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),Z6018,(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨(R Z2855 u120 120),Z6972,(R Z2855 u120 120),(R Z2855 u120 120)⟩,(R Z4038 u120 120)⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R Z4396 u106 106),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1085,(R Z5354 u102 102),Z1085,Z1085⟩,⟨Z2108,Z6438,Z2108,Z2108⟩,⟨(R u63 Z3239 63),(R Z7185 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4728 u120 120),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1317,(R Z5558 u102 102),Z1317,Z1317⟩,⟨(R u112 Z2377 112),Z6722,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3542,Z7445,Z3542,Z3542⟩⟩,⟨⟨(R u79 Z656 79),(R Z4913 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1511,(R Z5762 u100 100),Z1511,Z1511⟩,⟨(R u20 Z2660 20),(R Z6843 u44 44),(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3813,Z7744,Z3813,Z3813⟩⟩,⟨⟨Z811,(R Z5079 u102 102),Z811,Z811⟩,⟨Z1810,(R Z6082 u44 44),Z1810,Z1810⟩,⟨(R u113 Z2953 113),Z6998,(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R (R Z4084 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4148,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z961,Z5116,Z961,Z961⟩,⟨Z1893,(R Z6170 u82 82),Z1893,Z1893⟩,⟨(R u127 Z3063 127),(R Z7049 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z265,(R Z4504 u120 120),Z265,Z265⟩,⟨(R u88 Z1159 88),(R Z5409 u120 120),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2224,(R Z6519 u94 94),Z2224,Z2224⟩,⟨Z3375,(R Z7248 u82 82),Z3375,Z3375⟩⟩,⟨⟨Z471,(R Z4759 u102 102),Z471,Z471⟩,⟨Z1390,(R Z5624 u102 102),Z1390,Z1390⟩,⟨(R u113 Z2526 113),(R Z6751 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3637,Z7646,Z3637,Z3637⟩⟩,⟨⟨Z708,(R Z4978 u76 76),Z708,Z708⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5802 u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2767,Z6879,Z2767,Z2767⟩,⟨Z3879,(R Z7810 u44 44),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4276 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z990 20),(R Z5151 u100 100),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1941,(R Z6222 u82 82),Z1941,Z1941⟩,⟨(R u127 Z3152 127),Z7128,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4562 u100 100) u106 106),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1235,(R (R Z5478 u102 102) u120 120),Z1235,Z1235⟩,⟨Z2319,Z6591,Z2319,Z2319⟩,⟨Z3436,(R Z7290 u82 82),Z3436,Z3436⟩⟩,⟨⟨Z512,(R Z4829 u102 102),Z512,Z512⟩,⟨(R u124 Z1427 124),(R (R Z5708 u100 100) u102 102),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u49 Z2542 49),(R Z6774 u44 44),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3670,Z7682,Z3670,Z3670⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5005 u76 76) u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5959,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2805 u102 102) u120 120),(R Z6914 u82 82),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,Z3998⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4328,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1057,Z5327,Z1057,Z1057⟩,⟨(R Z2029 u111 111),Z6283,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z3202 u58 58),(R Z7164 u44 44),(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨(R u79 Z344 79),Z4648,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1287,(R Z5532 u100 100),Z1287,Z1287⟩,⟨Z2353,(R Z6682 u44 44),Z2353,Z2353⟩,⟨Z3508,Z7359,Z3508,Z3508⟩⟩,⟨⟨(R Z589 u44 44),(R Z4871 u102 102),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1497 u94 94),(R (R Z5735 u106 106) u120 120),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2610 49),(R Z6824 u44 44),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3735,(R (R Z7725 u44 44) u94 94),Z3735,Z3735⟩⟩,⟨⟨(R u15 Z759 15),(R Z5030 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z6034 u82 82),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6978,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,(R Z4052 u76 76)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4422,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1095,(R Z5366 u106 106),Z1095,Z1095⟩,⟨(R Z2131 u106 106),Z6455,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3253 127),(R Z7199 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u104 Z397 104),(R Z4737 u76 76),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z5585 u120 120),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R (R Z2399 u102 102) u106 106),Z6728,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3572,(R Z7567 u94 94),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z660 79),(R Z4938 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1515,(R (R (R Z5771 u100 100) u106 106) u120 120),Z1515,Z1515⟩,⟨Z2700,(R Z6851 u44 44),Z2700,Z2700⟩,⟨Z3823,Z7756,Z3823,Z3823⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5083,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1815 u100 100),Z6095,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u124 (R u122 Z2992 122) 124),(R Z7011 u44 44),(R u124 (R u122 Z2992 122) 124),(R u124 (R u122 Z2992 122) 124)⟩,(R Z4092 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23683 ok23683)
