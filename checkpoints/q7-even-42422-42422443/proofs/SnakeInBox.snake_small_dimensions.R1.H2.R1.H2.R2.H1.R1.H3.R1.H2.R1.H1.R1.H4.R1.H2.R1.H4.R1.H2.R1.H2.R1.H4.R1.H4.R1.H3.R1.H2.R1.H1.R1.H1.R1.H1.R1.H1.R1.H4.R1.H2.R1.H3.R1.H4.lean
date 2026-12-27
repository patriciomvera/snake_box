import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s25918 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900827139401121836) (lf 57349) (lf 57349)) (node (lf 15772115115) (lf 8264961094718503436332) (lf 15772115115) (lf 15772115115)) (node (lf 1071978771065200838) (lf 107761535320076) (lf 1071978771065200838) (lf 1071978771065200838)) (lf 8255135803)) (node (node (lf 5033271307) (lf 136352529055856) (lf 5033271307) (lf 5033271307)) (node (lf 64325255864357) (lf 1117015860944044084) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510733439131) (lf 1098976173398310948) (lf 121510733439131) (lf 121510733439131)) (lf 8658034785)) (node (node (lf 963870385950048390) (lf 1117012562409111576) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 138001260109995) (lf 1004406080392364044) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925315) (lf 7231970451485188653106) (lf 1925315) (lf 1925315)) (lf 3440955)) (node (node (lf 122056529363094) (lf 6715389554328785485864) (lf 122056529363094) (lf 122056529363094)) (node (lf 8486466157489772093634) (lf 15839518828) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040943823) (lf 9003002003250161090620) (lf 16040943823) (lf 16040943823)) (lf 3277173))) (node (node (node (lf 1597587) (lf 107214597963828) (lf 1597587) (lf 1597587)) (node (lf 59927477723173) (lf 963864884029259820) (lf 59927477723173) (lf 59927477723173)) (node (lf 15101206729) (lf 129751768203276) (lf 15101206729) (lf 15101206729)) (lf 68726792364093)) (node (node (lf 11610988683) (lf 900812289282998296) (lf 11610988683) (lf 11610988683)) (node (lf 101717107957927) (lf 1008906379606097974) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605853) (lf 990899676335603748) (lf 68725718605853) (lf 68725718605853)) (lf 3326217)) (node (node (lf 12550627475) (lf 9297915703657241051164) (lf 12550627475) (lf 12550627475)) (node (lf 8389107765) (lf 122608700391460) (lf 8389107765) (lf 8389107765)) (node (lf 16040911047) (lf 7231970454783723536440) (lf 16040911047) (lf 16040911047)) (lf 3342661)) (node (node (lf 1400995) (lf 1116985074618105896) (lf 1400995) (lf 1400995)) (node (lf 114912455598217) (lf 6936777487219280986120) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577880275) (lf 9003074065242245660740) (lf 16577880275) (lf 16577880275)) (lf 3539325))) (node (node (node (lf 10000375941) (lf 900827140340645946) (lf 10000375941) (lf 10000375941)) (node (lf 368681) (lf 9150593961442522431532) (lf 368681) (lf 368681)) (node (lf 8929206034056095482002) (lf 6936804515414115024916) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 139104664527069)) (node (node (lf 1204243) (lf 1116987273641295896) (lf 1204243) (lf 1204243)) (node (lf 3825655849) (lf 1008919572671742028) (lf 3825655849) (lf 3825655849)) (node (lf 1135030266232520860) (lf 15838576676) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3490077)) (node (node (lf 85837127663781805736280084) (lf 85769423585308) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1135011022429847708) (lf 14966669354) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7315742763) (lf 8707773031077955321912) (lf 7315742763) (lf 7315742763)) (lf 3359063)) (node (node (lf 12282306727) (lf 92366493548584) (lf 12282306727) (lf 12282306727)) (node (lf 8634058124478159274122) (lf 111059801817096) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2023543) (lf 8707854105766852788298) (lf 2023543) (lf 2023543)) (lf 119859854393368))) (node (node (node (lf 891803995751907463) (lf 13087146060) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 1089971177395601554) (lf 109958679560244) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134155184144532) (lf 120956211920916) (lf 134155184144532) (lf 134155184144532)) (lf 2105591)) (node (node (lf 10182728842672787832836) (lf 109956263641112) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 136351858475176) (lf 138546787516492) (lf 136351858475176) (lf 136351858475176)) (node (lf 1153045214564942032) (lf 114360350015526) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3309867)) (node (node (lf 8117288054694580748428) (lf 981870486714155036) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 97926681079912863791333380) (lf 1004418178241675324) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 68727060930605) (lf 9002893916859104002108) (lf 68727060930605) (lf 68727060930605)) (lf 3473761)) (node (node (lf 31338833158153) (lf 9298275998224501112872) (lf 31338833158153) (lf 31338833158153)) (node (lf 59928820162573) (lf 1062926485121433612) (lf 59928820162573) (lf 59928820162573)) (lf 2039929) (lf 1135014318951071772)))) (node (node (node (node (lf 77978150488493595035746308) (lf 927848737165393964) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3020251173) (lf 7379535393577343860780) (lf 3020251173) (lf 3020251173)) (node (lf 53331750412365) (lf 108861046964236) (lf 53331750412365) (lf 53331750412365)) (lf 16980598971)) (node (node (lf 11476770955) (lf 774704900767711256) (lf 11476770955) (lf 11476770955)) (node (lf 64325524299797) (lf 1135043453861691444) (lf 64325524299797) (lf 64325524299797)) (node (lf 120410684874907) (lf 12348489764) (lf 120410684874907) (lf 120410684874907)) (lf 1056865)) (node (node (lf 10330428900450345598996) (lf 1135043453861691416) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1126003273486450842) (lf 1004418175020449804) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1089999768120737954) (lf 9002857882564526833714) (lf 1089999768120737954) (lf 1089999768120737954)) (lf 3375425)) (node (node (lf 6509830173) (lf 7895981175048344272936) (lf 6509830173) (lf 6509830173)) (node (lf 8486466157489704943750) (lf 7231754255613330292744) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958095) (lf 8117477227315245695044) (lf 1958095) (lf 1958095)) (lf 3375481))) (node (node (node (lf 1409359877) (lf 117660831105076) (lf 1409359877) (lf 1409359877)) (node (lf 130303739125901) (lf 1116987273641558060) (lf 130303739125901) (lf 130303739125901)) (node (lf 50033618214931) (lf 828743699055018004) (lf 50033618214931) (lf 50033618214931)) (lf 139105067245805)) (node (node (lf 11611119757) (lf 1116985074618007576) (lf 11611119757) (lf 11611119757)) (node (lf 100617327796375) (lf 102262098198586) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718491165) (lf 1098987168514752548) (lf 68725718491165) (lf 68725718491165)) (lf 3260685)) (node (node (lf 14698373275) (lf 774704902915325980) (lf 14698373275) (lf 14698373275)) (node (lf 33538661785629) (lf 1826852) (lf 33538661785629) (lf 33538661785629)) (node (lf 15503777959) (lf 8117414170323392626744) (lf 15503777959) (lf 15503777959)) (lf 3162443)) (node (node (lf 88253503491431971867082756) (lf 837761894768394280) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1663051) (lf 7674674271766769500168) (lf 1663051) (lf 1663051)) (node (lf 16309182643) (lf 8707800060372300988486) (lf 16309182643) (lf 16309182643)) (lf 3539327))) (node (node (node (lf 1006706695) (lf 1116999922454822970) (lf 1006706695) (lf 1006706695)) (node (lf 167133283975208) (lf 9298276000423524368428) (lf 167133283975208) (lf 167133283975208)) (node (lf 16443400389) (lf 103364025614356) (lf 16443400389) (lf 16443400389)) (lf 9445872513900345131228)) (node (node (lf 10134659219) (lf 109955995041816) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136297) (lf 1008923970718318668) (lf 66524279136297) (lf 66524279136297)) (node (lf 778327) (lf 1099008059235991588) (lf 778327) (lf 778327)) (lf 3522847)) (node (node (lf 103914386186389) (lf 819740901605031964) (lf 103914386186389) (lf 103914386186389)) (node (lf 1597507) (lf 1004411580500721714) (lf 1597507) (lf 1597507)) (node (lf 15906726091) (lf 9002947957855609290808) (lf 15906726091) (lf 15906726091)) (lf 3539287)) (node (node (lf 12282290311) (lf 927833889731887144) (lf 12282290311) (lf 12282290311)) (node (lf 44535388921869) (lf 8707800026287440527368) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121147447) (lf 120960238452816) (lf 8121147447) (lf 8121147447)) (lf 136352529055768))) (node (node (node (lf 9740205152082650513412) (lf 113262784806990) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 31339638579221) (lf 117653516156980) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804116164807) (lf 936839987327189028) (lf 135804116164807) (lf 135804116164807)) (lf 2056431)) (node (node (lf 10537312389) (lf 113254932774936) (lf 10537312389) (lf 10537312389)) (node (lf 16644513960) (lf 1117005965339525198) (lf 16644513960) (lf 16644513960)) (node (lf 1153045214564843680) (lf 129753513033766) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3277107)) (node (node (lf 8117414157133615890572) (lf 1134992876326453276) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 109964384813188) (lf 1099000917779185732) (lf 109964384813188) (lf 109964384813188)) (node (lf 110016382146554406048989228) (lf 111063291478076) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3162467)) (node (node (lf 11342766217) (lf 927836086473228332) (lf 11342766217) (lf 11342766217)) (node (lf 59929625468941) (lf 7231952416195958210572) (lf 59929625468941) (lf 59929625468941)) (lf 1693423836756623416) (lf 878304193193394216)))) (node (node (node (node (lf 1335429) (lf 1008900885470511148) (lf 1335429) (lf 1335429)) (node (lf 24741897609229) (lf 7600959372857044434988) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192783) (lf 8707773006888699510796) (lf 62128917192783) (lf 62128917192783)) (lf 16846250171)) (node (node (lf 909820593553113227) (lf 1008892084880637976) (lf 909820593553113227) (lf 909820593553113227)) (node (lf 93091568025198314593222676) (lf 900819988549009462) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9224371956933029609626) (lf 882808885621522468) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 141304157634784)) (node (node (lf 1269787) (lf 7379454319987958022172) (lf 1269787) (lf 1269787)) (node (lf 4094124085) (lf 122605478903828) (lf 4094124085) (lf 4094124085)) (node (lf 7852564549) (lf 9002902918560800620594) (lf 7852564549) (lf 7852564549)) (lf 3506497)) (node (node (lf 1319069) (lf 9150359772062875484200) (lf 1319069) (lf 1319069)) (node (lf 44535120453641) (lf 9002641686692668473352) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852679251) (lf 8117504248913009967172) (lf 7852679251) (lf 7852679251)) (lf 3506553))) (node (node (node (lf 2483134469) (lf 13087146036) (lf 2483134469) (lf 2483134469)) (node (lf 129753983303820) (lf 927836088755142700) (lf 129753983303820) (lf 129753983303820)) (node (lf 16309215443) (lf 9932406804) (lf 16309215443) (lf 16309215443)) (lf 139105067180221)) (node (node (lf 14026907785) (lf 837764092583575576) (lf 14026907785) (lf 14026907785)) (node (lf 1107986675685277862) (lf 927851479636213832) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 123709890977949) (lf 1062960569982205988) (lf 123709890977949) (lf 123709890977949)) (lf 3293461)) (node (node (lf 18143888187405) (lf 774704905331245084) (lf 18143888187405) (lf 18143888187405)) (node (lf 103916399599773) (lf 1004400584578973734) (lf 103916399599773) (lf 103916399599773)) (node (lf 16711753897) (lf 7674728341350577111096) (lf 16711753897) (lf 16711753897)) (lf 3359055)) (node (node (lf 88255274414894044026257412) (lf 7600959370658021179432) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 58829979607051) (lf 103363220307976) (lf 58829979607051) (lf 58829979607051)) (node (lf 13724936103172250681444) (lf 134153707094086) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 107213658325016))) (node (node (node (lf 2617368583) (lf 963880284506996808) (lf 2617368583) (lf 2617368583)) (node (lf 92487031319405306755432466) (lf 1116992771199516724) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14832672917) (lf 107762072190996) (lf 14832672917) (lf 14832672917)) (lf 9335178535360133824700)) (node (node (lf 12013723795) (lf 136347495333912) (lf 12013723795) (lf 12013723795)) (node (lf 8120639541) (lf 1008926169741606988) (lf 8120639541) (lf 8120639541)) (node (lf 1827031) (lf 103365233573926) (lf 1827031) (lf 1827031)) (lf 3260709)) (node (node (lf 103914654638229) (lf 9150422815860589019164) (lf 103914654638229) (lf 103914654638229)) (node (lf 680003) (lf 14966734898) (lf 680003) (lf 680003)) (node (lf 16846250187) (lf 134152767569976) (lf 16846250187) (lf 16846250187)) (lf 3490139)) (node (node (lf 2751782949) (lf 8265123222106065813544) (lf 2751782949) (lf 2751782949)) (node (lf 59929625469003) (lf 81373255860236) (lf 59929625469003) (lf 59929625469003)) (node (lf 16712130775) (lf 9003002014245277368400) (lf 16712130775) (lf 16712130775)) (lf 774708756574732316))) (node (node (node (lf 11342520455) (lf 117660831318102) (lf 11342520455) (lf 11342520455)) (node (lf 64325524299827) (lf 136347495530548) (lf 64325524299827) (lf 64325524299827)) (node (lf 1108007568553951382) (lf 1062942977795899428) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1958111)) (node (node (lf 3691192343) (lf 7516815384) (lf 3691192343) (lf 3691192343)) (node (lf 11584825526706189451290) (lf 9298167939321234718810) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 876647) (lf 107763548586026) (lf 876647) (lf 876647)) (lf 3424565)) (node (node (lf 221199) (lf 8265105201110486532124) (lf 221199) (lf 221199)) (node (lf 56630687948871) (lf 14966931530) (lf 56630687948871) (lf 56630687948871)) (node (lf 139104127639725) (lf 8117504244514963456060) (lf 139104127639725) (lf 139104127639725)) (lf 3342691)) (node (node (lf 10994736873683535806474) (lf 1116987273641361452) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 43435743043599) (lf 8117396131735627300876) (lf 43435743043599) (lf 43435743043599)) (lf 16712130745) (lf 927848736896958504)))) (node (node (node (node (lf 1335431) (lf 107213927350316) (lf 1335431) (lf 1335431)) (node (lf 3020201997) (lf 900814490990870572) (lf 3020201997) (lf 3020201997)) (node (lf 62128917192777) (lf 8707800028486463782924) (lf 62128917192777) (lf 62128917192777)) (lf 70926889558125)) (node (node (lf 9887797121271134789642) (lf 774711497837576216) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 11437233557518980268054) (lf 100063074943030) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 68725987057755) (lf 1098981670956531748) (lf 68725987057755) (lf 68725987057755)) (lf 3318163)) (node (node (lf 10537361555) (lf 8043537106642709839900) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860085) (lf 14966489108) (lf 68723570860085) (lf 68723570860085)) (node (lf 1958119) (lf 115460666966066) (lf 1958119) (lf 1958119)) (lf 3195205)) (node (node (lf 319523) (lf 900812289283096616) (lf 319523) (lf 319523)) (node (lf 13490512069) (lf 9127100424) (lf 13490512069) (lf 13490512069)) (node (lf 16577896691) (lf 120959433146436) (lf 16577896691) (lf 16577896691)) (lf 3375485))) (node (node (node (lf 4630814725) (lf 900827140072210486) (lf 4630814725) (lf 4630814725)) (node (lf 1392806) (lf 963864885774172204) (lf 1392806) (lf 1392806)) (node (lf 16309182611) (lf 6936777493816350752788) (lf 16309182611) (lf 16309182611)) (lf 141304224719037)) (node (node (lf 114359947853960) (lf 963864884028997656) (lf 114359947853960) (lf 114359947853960)) (node (lf 1515577) (lf 927851481917931592) (lf 1515577) (lf 1515577)) (node (lf 16980386013) (lf 1062963868517138468) (lf 16980386013) (lf 16980386013)) (lf 3490073)) (node (node (lf 51131384569877) (lf 900805692213329948) (lf 51131384569877) (lf 51131384569877)) (node (lf 103916332482716) (lf 14966636582) (lf 103916332482716) (lf 103916332482716)) (node (lf 136354878521512) (lf 108863999754296) (lf 136354878521512) (lf 136354878521512)) (lf 3162451)) (node (node (lf 10846928731713944436742) (lf 927833887450169384) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1053962173398212802) (lf 107761266884616) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16712114419) (lf 115462277578826) (lf 16712114419) (lf 16712114419)) (lf 109964249595928))) (node (node (node (lf 13355786375) (lf 1135017070347386952) (lf 13355786375) (lf 13355786375)) (node (lf 133602945163411) (lf 102262098051124) (lf 133602945163411) (lf 133602945163411)) (node (lf 120960373522580) (lf 114359142055956) (lf 120960373522580) (lf 120960373522580)) (lf 1007735)) (node (node (lf 14161436819) (lf 100063074762776) (lf 14161436819) (lf 14161436819)) (node (lf 8120639513) (lf 123152819290188) (lf 8120639513) (lf 8120639513)) (node (lf 12987084341976450695200) (lf 107763280150566) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3211559)) (node (node (lf 121506572181645) (lf 900805694897848348) (lf 121506572181645) (lf 121506572181645)) (node (lf 1728707) (lf 1004418177973239864) (lf 1728707) (lf 1728707)) (node (lf 62129722712141) (lf 7674728343549600366652) (lf 62129722712141) (lf 62129722712141)) (lf 3318163)) (node (node (lf 2751782921) (lf 9150593959243499175976) (lf 2751782921) (lf 2751782921)) (node (lf 59928820162629) (lf 909804095509135372) (lf 59928820162629) (lf 59928820162629)) (lf 16577781975) (lf 963877533110681628))) (node (node (node (lf 13490266249) (lf 1117012567442522202) (lf 13490266249) (lf 13490266249)) (node (lf 33538930286629) (lf 1117005965339246644) (lf 33538930286629) (lf 33538930286629)) (node (lf 67626072694859) (lf 891810587452260388) (lf 67626072694859) (lf 67626072694859)) (lf 8658067569)) (node (node (lf 14429642899) (lf 113257214492696) (lf 14429642899) (lf 14429642899)) (node (lf 103916399648939) (lf 1004384090159480844) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990887) (lf 6936804531906789441586) (lf 1990887) (lf 1990887)) (lf 3506487)) (node (node (lf 1826977) (lf 1008892085954936860) (lf 1826977) (lf 1826977)) (node (lf 127007486189767) (lf 14966997074) (lf 127007486189767) (lf 127007486189767)) (node (lf 138554371817644) (lf 120958896275516) (lf 138554371817644) (lf 138554371817644)) (lf 3441009)) (node (node (lf 15772000427) (lf 819749695282135084) (lf 15772000427) (lf 15772000427)) (node (lf 131405666967751) (lf 103363488743436) (lf 131405666967751) (lf 131405666967751)) (lf 17249018041) (lf 1116999921246863400))))) (node (node (node (node (node (lf 90117) (lf 94568939356204) (lf 90117) (lf 90117)) (node (lf 15771984011) (lf 819749697698054188) (lf 15771984011) (lf 15771984011)) (node (lf 1071978770998051014) (lf 8117450174931155845132) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 16980599027)) (node (node (lf 2885804043) (lf 138551552344176) (lf 2885804043) (lf 2885804043)) (node (lf 64325255864341) (lf 1135030259721961524) (lf 64325255864341) (lf 64325255864341)) (node (lf 138003542139083) (lf 846777889042399268) (lf 138003542139083) (lf 138003542139083)) (lf 1056889)) (node (node (lf 31337759301641) (lf 123152819290136) (lf 31337759301641) (lf 31337759301641)) (node (lf 138001260044443) (lf 1004411577950584844) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990851) (lf 7305757427780161077298) (lf 1990851) (lf 1990851)) (lf 3506491)) (node (node (lf 1318945) (lf 7379472340983537303592) (lf 1318945) (lf 1318945)) (node (lf 7896134315035445444742) (lf 16376389748) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1958123) (lf 108864805060676) (lf 1958123) (lf 1958123)) (lf 3309941))) (node (node (node (lf 7158066364012550996100) (lf 109964249595956) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926403915789) (lf 981879282807177260) (lf 59926403915789) (lf 59926403915789)) (node (lf 123159329751240) (lf 8707854071681992327180) (lf 123159329751240) (lf 123159329751240)) (lf 114852675792889672658419772)) (node (node (lf 95118293049483) (lf 92364077334552) (lf 95118293049483) (lf 95118293049483)) (node (lf 101717107957911) (lf 1116992771199991862) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725987057741) (lf 1062957271447273508) (lf 68725987057741) (lf 68725987057741)) (lf 3178765)) (node (node (lf 14698111123) (lf 774704901304713244) (lf 14698111123) (lf 14698111123)) (node (lf 4094009373) (lf 122608834625572) (lf 4094009373) (lf 4094009373)) (node (lf 16040911015) (lf 7453331383668640809016) (lf 16040911015) (lf 16040911015)) (lf 3162439)) (node (node (lf 1466531) (lf 819747498674798632) (lf 1466531) (lf 1466531)) (node (lf 13490495625) (lf 7231925392399170682888) (lf 13490495625) (lf 13490495625)) (node (lf 16577880243) (lf 7674755370644922777670) (lf 16577880243) (lf 16577880243)) (lf 3359103))) (node (node (node (lf 13221601413) (lf 107214866579514) (lf 13221601413) (lf 13221601413)) (node (lf 7583670313) (lf 9298167914032467279916) (lf 7583670313) (lf 7583670313)) (node (lf 14832787653) (lf 101165002326036) (lf 14832787653) (lf 14832787653)) (lf 139104664527037)) (node (node (lf 3422724115) (lf 1135001672419213336) (lf 3422724115) (lf 3422724115)) (node (lf 3825655833) (lf 113257214492748) (lf 3825655833) (lf 3825655833)) (node (lf 1826911) (lf 16375513124) (lf 1826911) (lf 1826911)) (lf 3522845)) (node (node (lf 85837127663781805736280076) (lf 1116978477548339228) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 138551150084252) (lf 1062972119015325738) (lf 138551150084252) (lf 138551150084252)) (node (lf 7181262891) (lf 114361557975096) (lf 7181262891) (lf 7181262891)) (lf 3424599)) (node (node (lf 11342766215) (lf 1116985074618302504) (lf 11342766215) (lf 11342766215)) (node (lf 44535388921925) (lf 8117477194329896861704) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121147507) (lf 9003074068540780544074) (lf 8121147507) (lf 8121147507)) (lf 123158389325848))) (node (node (node (lf 1122313) (lf 136352529055820) (lf 1122313) (lf 1122313)) (node (lf 1089973376418857106) (lf 1117002666804314164) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1761367) (lf 129752305074196) (lf 1761367) (lf 1761367)) (lf 2105583)) (node (node (lf 10182836929063844724740) (lf 1008916274136809496) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16644513974) (lf 1135043453861691468) (lf 16644513974) (lf 16644513974)) (node (lf 1013431976714698912) (lf 8707800042780114944038) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3178801)) (node (node (lf 8117414157133615939732) (lf 1008892084881031196) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11953940559313576148996) (lf 14966816828) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129722466349) (lf 108864268189756) (lf 62129722466349) (lf 62129722466349)) (lf 3490145)) (node (node (lf 3825541129) (lf 819749693805723692) (lf 3825541129) (lf 3825541129)) (node (lf 59929625468997) (lf 7231871351402665394188) (lf 59929625468997) (lf 59929625468997)) (lf 1693423836756623476) (lf 774711505823563816)))) (node (node (node (node (lf 1106053) (lf 963877534184423468) (lf 1106053) (lf 1106053)) (node (lf 4094009387) (lf 9150422824656682041388) (lf 4094009387) (lf 4094009387)) (node (lf 62127843434573) (lf 7674755338759085572108) (lf 62127843434573) (lf 62127843434573)) (lf 16846315739)) (node (node (lf 13624254603) (lf 85765396856856) (lf 13624254603) (lf 13624254603)) (node (lf 64324987297813) (lf 837769591349788726) (lf 64324987297813) (lf 64324987297813)) (node (lf 9224371956933029675210) (lf 990893079265738788) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 17249050873)) (node (node (lf 10330428896601853558792) (lf 6346436651858344083484) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1126003273486385306) (lf 14966423564) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 7852630117) (lf 7674728338052042227762) (lf 7852630117) (lf 7852630117)) (lf 3408193)) (node (node (lf 270361) (lf 8043555127638289121320) (lf 270361) (lf 270361)) (node (lf 1646665) (lf 7453115184498247565320) (lf 1646665) (lf 1646665)) (node (lf 7584194641) (lf 8707773037675025088580) (lf 7584194641) (lf 7584194641)) (lf 3424633))) (node (node (node (lf 2483101701) (lf 119859854393396) (lf 2483101701) (lf 2483101701)) (node (lf 130304812884109) (lf 1135001672419475500) (lf 130304812884109) (lf 130304812884109)) (node (lf 12470512451469747699730) (lf 846758097832935444) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 139105067245789)) (node (node (lf 95118293049477) (lf 1134999473395925016) (lf 95118293049477) (lf 95118293049477)) (node (lf 135801968418983) (lf 1116994970222952506) (lf 135801968418983) (lf 135801968418983)) (node (lf 12839492372788972978204) (lf 936859778536783908) (lf 12839492372788972978204) (lf 12839492372788972978204)) (lf 3293453)) (node (node (lf 8043618171440365453450) (lf 7600833263271384809500) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570810925) (lf 129757338239012) (lf 68723570810925) (lf 68723570810925)) (node (lf 16711999689) (lf 8707709980683172020280) (lf 16711999689) (lf 16711999689)) (lf 3244363)) (node (node (lf 88255274414894044227608610) (lf 8264979106917989695528) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 50033081294923) (lf 101164197019656) (lf 50033081294923) (lf 50033081294923)) (node (lf 9224480056519836713138) (lf 115462009143366) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 107213926793251))) (node (node (node (lf 1543577607) (lf 109962102145096) (lf 1543577607) (lf 1543577607)) (node (lf 1466419) (lf 900819985864507444) (lf 1466419) (lf 1466419)) (node (lf 14161584277) (lf 8707709960891962720276) (lf 14161584277) (lf 14161584277)) (lf 9445872513900345131196)) (node (node (lf 10403094675) (lf 5100699672) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136281) (lf 117655261069388) (lf 66524279136281) (lf 66524279136281)) (node (lf 778319) (lf 7674674288259443916838) (lf 778319) (lf 778319)) (lf 3178789)) (node (node (lf 103914386186381) (lf 837755297698627612) (lf 103914386186381) (lf 103914386186381)) (node (lf 565315) (lf 1004413779524010034) (lf 565315) (lf 565315)) (node (lf 15906726059) (lf 115461069619256) (lf 15906726059) (lf 15906726059)) (lf 3359067)) (node (node (lf 15503646887) (lf 8265105207707556298792) (lf 15503646887) (lf 15503646887)) (node (lf 51132458688581) (lf 120955406614536) (lf 51132458688581) (lf 51132458688581)) (node (lf 7986667575) (lf 129756331606096) (lf 7986667575) (lf 7986667575)) (lf 138551552344088))) (node (node (node (lf 79791760605869319544422404) (lf 1117005970372755534) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 64325255864371) (lf 119852807847988) (lf 64325255864371) (lf 64325255864371)) (node (lf 118211661586583) (lf 11140382756) (lf 118211661586583) (lf 118211661586583)) (lf 2056415)) (node (node (lf 85771907383428) (lf 117653516156952) (lf 85771907383428) (lf 85771907383428)) (node (lf 1531963) (lf 1135020364117442638) (lf 1531963) (lf 1531963)) (node (lf 843877) (lf 134151559610406) (lf 843877) (lf 843877)) (lf 3309875)) (node (node (lf 270359) (lf 8265069172313467502620) (lf 270359) (lf 270359)) (node (lf 47834058006599) (lf 1004418178912763974) (lf 47834058006599) (lf 47834058006599)) (node (lf 110016824881924623630434348) (lf 8117477222917199183932) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3195235)) (node (node (lf 12416524425) (lf 963864884029063212) (lf 12416524425) (lf 12416524425)) (node (lf 100344827939109294114947140) (lf 7453313345080875483148) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1693423836756607032) (lf 900827139132686376)))) (node (node (node (node (lf 1597573) (lf 1008900880973979692) (lf 1597573) (lf 1597573)) (node (lf 59926403964965) (lf 7896107278036934131756) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750395977) (lf 9002920912068589207564) (lf 53331750395977) (lf 53331750395977)) (lf 16846119099)) (node (node (lf 1155085) (lf 85769423388696) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 963870381587398710) (lf 1499191) (lf 1499191)) (node (lf 9224371956382669815962) (lf 936852081955274788) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3162371)) (node (node (lf 3959660571) (lf 756690504405811228) (lf 3959660571) (lf 3959660571)) (node (lf 4094124061) (lf 1004400583371014164) (lf 4094124061) (lf 4094124061)) (node (lf 7852564517) (lf 111062620389426) (lf 7852564517) (lf 7852564517)) (lf 3522881)) (node (node (lf 15100813469) (lf 9297933724652820332584) (lf 15100813469) (lf 15100813469)) (node (lf 44535120437257) (lf 81372987424776) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852679219) (lf 8707800059272789360708) (lf 7852679219) (lf 7852679219)) (lf 3539321))) (node (node (node (lf 4630618117) (lf 136350381572148) (lf 4630618117) (lf 4630618117)) (node (lf 1062952877763674252) (lf 9150512896649229615148) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14430134419) (lf 1098959680723779604) (lf 14430134419) (lf 14430134419)) (lf 139105067049149)) (node (node (lf 14027071629) (lf 900814488306286616) (lf 14027071629) (lf 14027071629)) (node (lf 1107986675685277846) (lf 1008916274136842312) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 16980353243) (lf 1098989367538040868) (lf 16980353243) (lf 16980353243)) (lf 3326229)) (node (node (lf 51129505521685) (lf 9150359765465805717532) (lf 51129505521685) (lf 51129505521685)) (node (lf 139100906021037) (lf 1004411579695415334) (lf 139100906021037) (lf 139100906021037)) (node (lf 16644882632) (lf 107764488110136) (lf 16644882632) (lf 16644882632)) (lf 3457359)) (node (node (lf 1368103) (lf 8265042157312772997160) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 8117414143935113560072) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13724918087124272316468) (lf 114362765934666) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 94568939094040))) (node (node (node (lf 4765048839) (lf 981894683016511560) (lf 4765048839) (lf 4765048839)) (node (lf 92487031319406406267060242) (lf 900822184887795764) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 16443482261) (lf 108861583835156) (lf 16443482261) (lf 16443482261)) (lf 9445872510601273245884)) (node (node (lf 14161207443) (lf 138546787024920) (lf 14161207443) (lf 14161207443)) (node (lf 66524279119897) (lf 119854284357708) (lf 66524279119897) (lf 66524279119897)) (node (lf 1827023) (lf 9002857875967457067046) (lf 1827023) (lf 1827023)) (lf 3309861)) (node (node (lf 103914654638221) (lf 9297996768450533867548) (lf 103914654638221) (lf 103914654638221)) (node (lf 1614019) (lf 1062972119552196658) (lf 1614019) (lf 1614019)) (node (lf 16846250155) (lf 8707854095871248138296) (lf 16846250155) (lf 16846250155)) (lf 3539291)) (node (node (lf 31338833174565) (lf 981877085260431400) (lf 31338833174565) (lf 31338833174565)) (node (lf 51132458688525) (lf 8707529812508821061644) (lf 51132458688525) (lf 51132458688525)) (node (lf 16712130743) (lf 9003074071839315427408) (lf 16712130743) (lf 16712130743)) (lf 107212853116956))) (node (node (node (lf 13490004103) (lf 1135024766928781398) (lf 13490004103) (lf 13490004103)) (node (lf 29140480991253) (lf 138546787221556) (lf 29140480991253) (lf 29140480991253)) (node (lf 1108007568553853078) (lf 1098971775351734308) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1153058960071049438)) (node (node (lf 5838675991) (lf 136347495530520) (lf 5838675991) (lf 5838675991)) (node (lf 11585104750433446281258) (lf 1117015860944175200) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 942183) (lf 108863060230186) (lf 942183) (lf 942183)) (lf 3359031)) (node (node (lf 10551960966120767406094) (lf 8265123215508996046876) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 47834057990151) (lf 1062972121162809418) (lf 47834057990151) (lf 47834057990151)) (node (lf 16913375466) (lf 8707800054874742849596) (lf 16913375466) (lf 16913375466)) (lf 3244397)) (node (node (lf 90068884532266470469812234) (lf 1135001672419278892) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 100949364644900102929432590) (lf 8707691942095406694412) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 17249018101) (lf 1008898686447255592)))) (node (node (node (node (lf 1597575) (lf 1116987276527599660) (lf 1597575) (lf 1597575)) (node (lf 7315234853) (lf 9150485875051465343020) (lf 7315234853) (lf 7315234853)) (node (lf 12396716465226540220488) (lf 9002947933666353479692) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 68727329366109)) (node (node (lf 81000834017453136196747268) (lf 92362466721816) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11437512781245968695334) (lf 1116992771199696950) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 53332555816989) (lf 909834881834975268) (lf 53332555816989) (lf 53332555816989)) (lf 3326211)) (node (node (lf 10537361547) (lf 8264898035527627112476) (lf 10537361547) (lf 10537361547)) (node (lf 68723570860061) (lf 1099000914557960212) (lf 68723570860061) (lf 68723570860061)) (node (lf 2023655) (lf 120958225186866) (lf 2023655) (lf 2023655)) (lf 3227973)) (node (node (lf 352291) (lf 92364077432872) (lf 352291) (lf 352291)) (node (lf 14027399367) (lf 91268592222216) (lf 14027399367) (lf 14027399367)) (node (lf 16846332147) (lf 129755526299716) (lf 16846332147) (lf 16846332147)) (lf 3391869))) (node (node (node (lf 9463472261) (lf 1008913531129298998) (lf 9463472261) (lf 9463472261)) (node (lf 15973302438) (lf 9150548925446248644652) (lf 15973302438) (lf 15973302438)) (node (lf 120410953375891) (lf 7305712375291212873748) (lf 120410953375891) (lf 120410953375891)) (lf 141304224653533)) (node (node (lf 13959790728) (lf 981879282806915096) (lf 13959790728) (lf 13959790728)) (node (lf 3825655861) (lf 1008916275210747976) (lf 3825655861) (lf 3825655861)) (node (lf 15101304989) (lf 1098992666072973348) (lf 15101304989) (lf 15101304989)) (lf 3522841)) (node (node (lf 51131384569869) (lf 85767007666204) (lf 51131384569869) (lf 51131384569869)) (node (lf 138551150198956) (lf 1004400584847409194) (lf 138551150198956) (lf 138551150198956)) (node (lf 16644636840) (lf 9002902921859335503928) (lf 16644636840) (lf 16644636840)) (lf 3227987)) (node (node (lf 10847144912192706764834) (lf 963862685006004264) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 981897982089117834) (lf 8707745983091911983112) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16980549875) (lf 120959835799626) (lf 16980549875) (lf 16980549875)) (lf 10939367448))) (node (node (node (lf 11208417415) (lf 117660831105100) (lf 11208417415) (lf 11208417415)) (node (lf 133603213598867) (lf 1116994970222805044) (lf 133603213598867) (lf 133603213598867)) (node (lf 134155184259220) (lf 8707800032884510294036) (lf 134155184259220) (lf 134155184259220)) (lf 974959)) (node (node (lf 7748434236364146507923) (lf 1116992771199516696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279021593) (lf 1117015860944044108) (lf 66524279021593) (lf 66524279021593)) (node (lf 106390194929471084095471648) (lf 8707745999584586399782) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3309863)) (node (node (lf 121508719730837) (lf 9298059818845317169180) (lf 121508719730837) (lf 121508719730837)) (node (lf 1613893) (lf 14966784056) (lf 1613893) (lf 1613893)) (node (lf 68726792478765) (lf 107764756545596) (lf 68726792478765) (lf 68726792478765)) (lf 3375457)) (node (node (lf 31338833174537) (lf 9298167911833444024360) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535388872717) (lf 936825693676011532) (lf 44535388872717) (lf 44535388872717)) (lf 16577781943) (lf 1008913529384468508))) (node (node (node (lf 900812293645844612) (lf 123158389456992) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 33538930286613) (lf 1008926169741606964) (lf 33538930286613) (lf 33538930286613)) (node (lf 104576584825608357357961242) (lf 936846584397053988) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 8658067553)) (node (node (lf 12282159239) (lf 1117005965339246616) (lf 12282159239) (lf 12282159239)) (node (lf 138001394393267) (lf 122604942032908) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892547) (lf 101167015591986) (lf 1892547) (lf 1892547)) (lf 3522871)) (node (node (lf 1269911) (lf 9298167905236374257692) (lf 1269911) (lf 1269911)) (node (lf 113812943986823) (lf 1062972121699680338) (lf 113812943986823) (lf 113812943986823)) (node (lf 16913375404) (lf 129754989428796) (lf 16913375404) (lf 16913375404)) (lf 3457393)) (node (node (lf 102815948431499) (lf 7600878308063751618604) (lf 102815948431499) (lf 102815948431499)) (node (lf 131405532717255) (lf 8707709956493916209164) (lf 131405532717255) (lf 131405532717255)) (lf 1153058410315284664) (lf 107213926858796))))) (node (node (node (node (node (lf 90119) (lf 107213927055404) (lf 90119) (lf 90119)) (node (lf 8633913990596238000266) (lf 9150404810258172526636) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1712209) (lf 8707745985290935238668) (lf 1712209) (lf 1712209)) (lf 16980599019)) (node (node (lf 5033517067) (lf 1135043458626453624) (lf 5033517067) (lf 5033517067)) (node (lf 33538661720085) (lf 136347495825460) (lf 33538661720085) (lf 33538661720085)) (node (lf 121510733373595) (lf 891813885987192868) (lf 121510733373595) (lf 121510733373595)) (lf 8657969249)) (node (node (lf 31337759285257) (lf 1117015860944044056) (lf 31337759285257) (lf 31337759285257)) (node (lf 846779546229620890) (lf 1004413776973873164) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1990819) (lf 103366038880306) (lf 1990819) (lf 1990819)) (lf 3522875)) (node (node (lf 2214830105) (lf 774711499985092648) (lf 2214830105) (lf 2214830105)) (node (lf 8486430125394151096454) (lf 630578717038575624) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911055) (lf 7674755369545411149892) (lf 16040911055) (lf 16040911055)) (lf 3342709))) (node (node (node (lf 1089541) (lf 13086851124) (lf 1089541) (lf 1089541)) (node (lf 103915460059277) (lf 1008900880974053420) (lf 103915460059277) (lf 103915460059277)) (node (lf 1728595) (lf 9003074034455920082956) (lf 1728595) (lf 1728595)) (lf 114852675792889672658288700)) (node (node (lf 10537246853) (lf 1008898681950502936) (lf 10537246853) (lf 10537246853)) (node (lf 135802102669491) (lf 963872580610654266) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332555702301) (lf 1098986069003108388) (lf 53332555702301) (lf 53332555702301)) (lf 3195149)) (node (node (lf 12550627467) (lf 6715389547731715719196) (lf 12550627467) (lf 12550627467)) (node (lf 8389107757) (lf 122609103093796) (lf 8389107757) (lf 8389107757)) (node (lf 16577781959) (lf 7674692312553558081592) (lf 16577781959) (lf 16577781959)) (lf 3293511)) (node (node (lf 29140078338053) (lf 9150404808059149271080) (lf 29140078338053) (lf 29140078338053)) (node (lf 14027399305) (lf 97865662087176) (lf 14027399305) (lf 14027399305)) (node (lf 16846315731) (lf 111063962566726) (lf 16846315731) (lf 16846315731)) (lf 3383707))) (node (node (node (lf 13221666949) (lf 1008913531397734458) (lf 13221666949) (lf 13221666949)) (node (lf 925741) (lf 1116987273641852972) (lf 925741) (lf 925741)) (node (lf 16443482323) (lf 8707691946493453205524) (lf 16443482323) (lf 16443482323)) (lf 139104664395965)) (node (node (lf 5570207763) (lf 100059182432280) (lf 5570207763) (lf 5570207763)) (node (lf 8120639543) (lf 1135020364117164108) (lf 8120639543) (lf 8120639543)) (node (lf 794719) (lf 1062970465587003428) (lf 794719) (lf 794719)) (lf 3359007)) (node (node (lf 85837127663781805736230924) (lf 1134992876326256668) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 499769) (lf 1004406082942500914) (lf 499769) (lf 499769)) (node (lf 16040960235) (lf 8117504242315940200504) (lf 16040960235) (lf 16040960235)) (lf 3473751)) (node (node (lf 15503532199) (lf 1134999473396219944) (lf 15503532199) (lf 15503532199)) (node (lf 51132727140427) (lf 8707773004689676255240) (lf 51132727140427) (lf 51132727140427)) (node (lf 8121147495) (lf 115462680232016) (lf 8121147495) (lf 8121147495)) (lf 13087146008))) (node (node (node (lf 40134926082057) (lf 138551552344140) (lf 40134926082057) (lf 40134926082057)) (node (lf 33538930286643) (lf 1135017065582231604) (lf 33538930286643) (lf 33538930286643)) (node (lf 12618104422856248672278) (lf 134150351650836) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2105567)) (node (node (lf 10182836931262867980292) (lf 109958679560216) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 136351858475176) (lf 963883577471844430) (lf 136351858475176) (lf 136351858475176)) (node (lf 1153045214564941984) (lf 9002947947960004640806) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3162419)) (node (node (lf 8117414157133615939724) (lf 85769423781916) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11953940561512599404548) (lf 1004417079266902084) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 68726792233005) (lf 9002902924058358759484) (lf 68726792233005) (lf 68726792233005)) (lf 3514795)) (node (node (lf 101716168335497) (lf 900814488306352172) (lf 101716168335497) (lf 101716168335497)) (node (lf 51132458639373) (lf 91268860657676) (lf 51132458639373) (lf 51132458639373)) (lf 13872528070710259515448) (lf 878296496611885096)))) (node (node (node (node (lf 1138821) (lf 981891932693938220) (lf 1138821) (lf 1138821)) (node (lf 3020251149) (lf 9297996777246626889772) (lf 3020251149) (lf 3020251149)) (node (lf 53331750412361) (lf 111060070252556) (lf 53331750412361) (lf 53331750412361)) (lf 16846315707)) (node (node (lf 13624369291) (lf 900805692213133336) (lf 13624369291) (lf 13624369291)) (node (lf 93089501971846011145191444) (lf 900819986133090358) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8191345281055680184474) (lf 1062950674377408548) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 17249050849)) (node (node (lf 10330428900450345598984) (lf 756690502795198492) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1126002723126591642) (lf 1062972117002059788) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7315693637) (lf 107764085456946) (lf 7315693637) (lf 7315693637)) (lf 3440961)) (node (node (lf 6509830169) (lf 8264916056523206393896) (lf 6509830169) (lf 6509830169)) (node (lf 44535120453701) (lf 76974940848136) (lf 44535120453701) (lf 44535120453701)) (node (lf 13577380161132323242064) (lf 9002920942854914785348) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3449251))) (node (node (node (lf 4630585349) (lf 123158389325876) (lf 4630585349) (lf 4630585349)) (node (lf 103365704237196) (lf 7896134299634698403884) (lf 103365704237196) (lf 103365704237196)) (node (lf 12470512453668770955282) (lf 891794094777729044) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 139105067245757)) (node (node (lf 774704907278172292) (lf 94561490010136) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 135801968320663) (lf 1135009369000869946) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101305051) (lf 13556596772) (lf 15101305051) (lf 15101305051)) (lf 3326221)) (node (node (lf 1286173) (lf 7895981168451274506268) (lf 1286173) (lf 1286173)) (node (lf 68723570810909) (lf 134155384815652) (lf 68723570810909) (lf 68723570810909)) (node (lf 16711999657) (lf 9002857885863061717048) (lf 16711999657) (lf 16711999657)) (lf 3293515)) (node (node (lf 88255274378863047984037892) (lf 9150422822457658785832) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 58829979639883) (lf 7231970428395444469768) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007157) (lf 120959567364166) (lf 2007157) (lf 2007157)) (lf 13087146019))) (node (node (node (lf 2617319431) (lf 109964249628744) (lf 2617319431) (lf 2617319431)) (node (lf 32439284441139) (lf 100060658843700) (lf 32439284441139) (lf 32439284441139)) (node (lf 16443400341) (lf 9002857866071852417044) (lf 16443400341) (lf 16443400341)) (lf 9445872513900345000124)) (node (node (lf 12013707411) (lf 123151745187864) (lf 12013707411) (lf 12013707411)) (node (lf 3825639465) (lf 1117010363385823308) (lf 3825639465) (lf 3825639465)) (node (lf 1843423) (lf 101166210285606) (lf 1843423) (lf 1843423)) (lf 3195173)) (node (node (lf 121506572230797) (lf 8264979100320919928860) (lf 121506572230797) (lf 121506572230797)) (node (lf 581699) (lf 1004417078058942514) (lf 581699) (lf 581699)) (node (lf 16040943819) (lf 120958627840056) (lf 16040943819) (lf 16040943819)) (lf 3391835)) (node (node (lf 8486322021408760414342) (lf 963862686750916648) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59928551710789) (lf 129751499767816) (lf 59928551710789) (lf 59928551710789)) (node (lf 16712130803) (lf 134154378182736) (lf 16712130803) (lf 16712130803)) (lf 756694358065217564))) (node (node (node (lf 9740205152083657170950) (lf 981902379597906006) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 33538661834789) (lf 123151745384500) (lf 33538661834789) (lf 33538661834789)) (node (lf 1108007568553951430) (lf 882798990016725028) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2023663)) (node (node (lf 1237015) (lf 119852807847960) (lf 1237015) (lf 1237015)) (node (lf 33539064487979) (lf 8265123247394833252438) (lf 33539064487979) (lf 33539064487979)) (node (lf 876645) (lf 101166478721066) (lf 876645) (lf 876645)) (lf 3326259)) (node (node (lf 270351) (lf 927827292662120476) (lf 270351) (lf 270351)) (node (lf 56630687899719) (lf 14966898758) (lf 56630687899719) (lf 56630687899719)) (node (lf 110016824868412175078228012) (lf 8707773033276978577468) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3260771)) (node (node (lf 101166412513416) (lf 1008900880973856812) (lf 101166412513416) (lf 101166412513416)) (node (lf 1695823) (lf 7674674273965792755724) (lf 1695823) (lf 1695823)) (lf 16712130805) (lf 92369916100648)))) (node (node (node (node (lf 1138823) (lf 1008913530458210348) (lf 1138823) (lf 1138823)) (node (lf 59926403964941) (lf 8043681230626878980140) (lf 59926403964941) (lf 59926403964941)) (node (lf 62127843418185) (lf 114358605185036) (lf 62127843418185) (lf 62127843418185)) (lf 2072701)) (node (node (lf 42334217805837) (lf 1116978477548142616) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339772796967) (lf 981884780365316150) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810525) (lf 12616957988) (lf 1810525) (lf 1810525)) (lf 3187075)) (node (node (lf 6107144219) (lf 7600815248872875294748) (lf 6107144219) (lf 6107144219)) (node (lf 8389107771) (lf 1004411578487455764) (lf 8389107771) (lf 8389107771)) (node (lf 6778560549) (lf 7748569357542543196210) (lf 6778560549) (lf 6778560549)) (lf 3547567)) (node (node (lf 1843361) (lf 819747494782468136) (lf 1843361) (lf 1843361)) (node (lf 1477224663142154248) (lf 846751500763168776) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 8255332403) (lf 9002947964452679057476) (lf 8255332403) (lf 8255332403)) (lf 3187075))) (node (node (node (lf 2483200005) (lf 136352529055796) (lf 2483200005) (lf 2483200005)) (node (lf 129754989961356) (lf 8043744281021662281772) (lf 129754989961356) (lf 129754989961356)) (node (lf 16309248211) (lf 91269397528596) (lf 16309248211) (lf 16309248211)) (lf 141304224719085)) (node (node (lf 14027071625) (lf 94563100622872) (lf 14027071625) (lf 14027071625)) (node (lf 1107986675685179542) (lf 109958679593032) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 14832853149) (lf 13959299108) (lf 14832853149) (lf 14832853149)) (lf 3408153)) (node (node (lf 33537050976269) (lf 9297933718055750565916) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100906021021) (lf 1004413778718703654) (lf 139100906021021) (lf 139100906021021)) (node (lf 16644882600) (lf 8117450199120411656248) (lf 16644882600) (lf 16644882600)) (lf 3490127)) (node (node (lf 30239321546759) (lf 900812291967615016) (lf 30239321546759) (lf 30239321546759)) (node (lf 99740291233316286277107722) (lf 9002857859474782650376) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13724936101522781798452) (lf 8117504252211544850506) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 107213926793240))) (node (node (node (lf 10134560903) (lf 1008916280780783688) (lf 10134560903) (lf 10134560903)) (node (lf 102816619585683) (lf 102259682132020) (lf 102816619585683) (lf 102816619585683)) (node (lf 16443285653) (lf 9002902902068126203924) (lf 16443285653) (lf 16443285653)) (lf 1056891)) (node (node (lf 12013756563) (lf 900819985864507416) (lf 12013756563) (lf 12013756563)) (node (lf 3825541145) (lf 1117012562409111628) (lf 3825541145) (lf 3825541145)) (node (lf 1843297) (lf 7453367402570055188518) (lf 1843297) (lf 1843297)) (lf 3326245)) (node (node (lf 121506840682637) (lf 900805692481929244) (lf 121506840682637) (lf 121506840682637)) (node (lf 1630403) (lf 1099000916571226162) (lf 1630403) (lf 1630403)) (node (lf 15772246187) (lf 9003002001051137835064) (lf 15772246187) (lf 15772246187)) (lf 3244381)) (node (node (lf 22542605918217) (lf 9298140890235679752232) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551710733) (lf 765688905285795852) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577880279) (lf 134154512400466) (lf 16577880279) (lf 16577880279)) (lf 900827138327379996))) (node (node (node (lf 11342520453) (lf 1008926176385433690) (lf 11342520453) (lf 11342520453)) (node (lf 64324987412517) (lf 1008919572671742004) (lf 64324987412517) (lf 64324987412517)) (node (lf 9076798001593970114710) (lf 828760191729549348) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2105473)) (node (node (lf 5838921751) (lf 138546787221528) (lf 5838921751) (lf 5838921751)) (node (lf 11585104750433446281242) (lf 1135030259722092640) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 106994141370981130044981282) (lf 129753781469226) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408183)) (node (node (lf 1319067) (lf 981870488190664732) (lf 1319067) (lf 1319067)) (node (lf 98531217785703672605851654) (lf 1099000918181838922) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 138554371817644) (lf 9002947960054632546364) (lf 138554371817644) (lf 138554371817644)) (lf 3342701)) (node (node (lf 12550774955) (lf 6863008545114027376684) (lf 12550774955) (lf 12550774955)) (node (lf 114912858300615) (lf 7231970430594467725324) (lf 114912858300615) (lf 114912858300615)) (lf 141303956283577) (lf 1008913530189774888)))) (node (node (node (node (lf 1204363) (lf 1116999921515298860) (lf 1204363) (lf 1204363)) (node (lf 7315365933) (lf 9298059827641410191404) (lf 7315365933) (lf 7315365933)) (node (lf 14027448521) (lf 115458116829196) (lf 14027448521) (lf 14027448521)) (lf 68727329366077)) (node (node (lf 9887797121271134789636) (lf 819747494782369816) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 11437512781245968695318) (lf 1135007169977614390) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 68725718605901) (lf 936856480001851428) (lf 68725718605901) (lf 68725718605901)) (lf 3178761)) (node (node (lf 12550643867) (lf 756690506821730332) (lf 12550643867) (lf 12550643867)) (node (lf 4094074925) (lf 122606955348004) (lf 4094074925) (lf 4094074925)) (node (lf 1892551) (lf 134152364916786) (lf 1892551) (lf 1892551)) (lf 3260741)) (node (node (lf 417827) (lf 1008898681950601256) (lf 417827) (lf 417827)) (node (lf 13490512009) (lf 93467615510536) (lf 13490512009) (lf 13490512009)) (node (lf 16443662547) (lf 134153572876356) (lf 16443662547) (lf 16443662547)) (lf 3416479))) (node (node (node (lf 10000343173) (lf 107214598438966) (lf 10000343173) (lf 10000343173)) (node (lf 1949866) (lf 9298122878036193493036) (lf 1949866) (lf 1949866)) (node (lf 133605092909203) (lf 97866467393556) (lf 133605092909203) (lf 133605092909203)) (lf 141304224653501)) (node (node (lf 13959954572) (lf 1008900880973791256) (lf 13959954572) (lf 13959954572)) (node (lf 31339772813337) (lf 963883575726948428) (lf 31339772813337) (lf 31339772813337)) (node (lf 139103322218653) (lf 14093533220) (lf 139103322218653) (lf 139103322218653)) (lf 3375389)) (node (node (lf 85835946946058649289785356) (lf 963856087936040988) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 138551150198940) (lf 1004413778987139114) (lf 138551150198940) (lf 138551150198940)) (node (lf 1925227) (lf 111063023042616) (lf 1925227) (lf 1925227)) (lf 3277139)) (node (node (lf 10847144904496058220550) (lf 981877083783921704) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1053955576127045770) (lf 9002893888271801679880) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16980582645) (lf 129755928952906) (lf 16980582645) (lf 16980582645)) (lf 13086851096))) (node (node (node (lf 13355901063) (lf 119859854393420) (lf 13355901063) (lf 13355901063)) (node (lf 837769598262853778) (lf 1135009369000722484) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 134154513055892) (lf 9002947938064399990804) (lf 134154513055892) (lf 134154513055892)) (lf 14093889000144529899614)) (node (node (lf 1220629) (lf 102259682131992) (lf 1220629) (lf 1220629)) (node (lf 136901614297257) (lf 1135030259721961548) (lf 136901614297257) (lf 136901614297257)) (node (lf 12987084341976450596896) (lf 108862791794726) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3162411)) (node (node (lf 121508719730829) (lf 927827290380402716) (lf 121508719730829) (lf 121508719730829)) (node (lf 11953940561512800755778) (lf 1004411581171810364) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 62129722662989) (lf 8117450201319434911804) (lf 62129722662989) (lf 62129722662989)) (lf 3408225)) (node (node (lf 3825541157) (lf 1116985074618597416) (lf 3825541157) (lf 3825541157)) (node (lf 59929625501773) (lf 9395535884) (lf 59929625501773) (lf 59929625501773)) (lf 16577650871) (lf 107212853608476))) (node (node (node (lf 1006739467) (lf 1117015865977405536) (lf 1006739467) (lf 1006739467)) (node (lf 64325524332597) (lf 1117012562409111604) (lf 64325524332597) (lf 64325524332597)) (node (lf 104576584825608357357895706) (lf 11945787428) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1056893)) (node (node (lf 14429642887) (lf 1117010363385823256) (lf 14429642887) (lf 14429642887)) (node (lf 138001394393259) (lf 1004396184787566604) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892515) (lf 8707691962986127622194) (lf 1892515) (lf 1892515)) (lf 3359035)) (node (node (lf 1826971) (lf 1116978477548830748) (lf 1826971) (lf 1826971)) (node (lf 127008023060679) (lf 1099000918718709842) (lf 127008023060679) (lf 127008023060679)) (node (lf 1957999) (lf 134153036005436) (lf 1957999) (lf 1957999)) (lf 3482023)) (node (node (lf 129205167038635) (lf 7896026213243641315372) (lf 129205167038635) (lf 129205167038635)) (node (lf 999913480378728646) (lf 7453367388276404027404) (lf 999913480378728646) (lf 999913480378728646)) (lf 8389615707) (lf 878301994438541356))))) (node (node (node (node (node (lf 155655) (lf 927836092177694764) (lf 155655) (lf 155655)) (node (lf 1417261) (lf 9297978762848117375020) (lf 1417261) (lf 1417261)) (node (lf 44535523156041) (lf 9002893890470824935436) (lf 44535523156041) (lf 44535523156041)) (lf 16980599003)) (node (node (lf 10403029131) (lf 756690501989793816) (lf 10403029131) (lf 10403029131)) (node (lf 64325524299813) (lf 138546787516468) (lf 64325524299813) (lf 64325524299813)) (node (lf 138003407855819) (lf 936849882931986468) (lf 138003407855819) (lf 138003407855819)) (lf 1056881)) (node (node (lf 84626873552489231146975240) (lf 136347495825432) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1126003273486450858) (lf 1004417075508805644) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1597603) (lf 8117414167024857743410) (lf 1597603) (lf 1597603)) (lf 3350935)) (node (node (lf 270365) (lf 7600833269868454576168) (lf 270365) (lf 270365)) (node (lf 8486466154191170060422) (lf 6567671468958578475016) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958119) (lf 111063828348996) (lf 1958119) (lf 1958119)) (lf 3252619))) (node (node (node (lf 872488965) (lf 113262784528436) (lf 872488965) (lf 872488965)) (node (lf 130304812884139) (lf 94565516804140) (lf 130304812884139) (lf 130304812884139)) (node (lf 63228026216531) (lf 801722100888141844) (lf 63228026216531) (lf 63228026216531)) (lf 114852675792889672121417788)) (node (node (lf 11610988677) (lf 92366493253656) (lf 11610988677) (lf 11610988677)) (node (lf 101717107859607) (lf 1008908577555447866) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725987057693) (lf 13288128548) (lf 68725987057693) (lf 68725987057693)) (lf 3244301)) (node (node (lf 14698111115) (lf 7379472334386467536924) (lf 14698111115) (lf 14698111115)) (node (lf 8389107741) (lf 122609640030244) (lf 8389107741) (lf 8389107741)) (node (lf 16577781927) (lf 103366441533496) (lf 16577781927) (lf 16577781927)) (lf 3424585)) (node (node (lf 55528894341157) (lf 7379535391378320605224) (lf 55528894341157) (lf 55528894341157)) (node (lf 936859236700815496) (lf 6936804508817045258248) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16846315699) (lf 114362497499206) (lf 16846315699) (lf 16846315699)) (lf 3408255))) (node (node (node (lf 882786900221427845) (lf 107214866874426) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 925737) (lf 1135001672419770412) (lf 925737) (lf 925737)) (node (lf 14832787605) (lf 7674692292762348781588) (lf 14832787605) (lf 14832787605)) (lf 139104127525053)) (node (node (lf 5570453523) (lf 102258474123288) (lf 5570453523) (lf 5570453523)) (node (lf 31339772715033) (lf 981902372551442508) (lf 31339772715033) (lf 31339772715033)) (node (lf 778331) (lf 1098999263142838308) (lf 778331) (lf 778331)) (lf 3490079)) (node (node (lf 86322065875085) (lf 819740899189112860) (lf 86322065875085) (lf 86322065875085)) (node (lf 1441222253529727008) (lf 1004410480989077554) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 16846266603) (lf 8707800052675719594040) (lf 16846266603) (lf 16846266603)) (lf 3490135)) (node (node (lf 100616656707719) (lf 8265069178910537269288) (lf 100616656707719) (lf 100616656707719)) (node (lf 59928820162635) (lf 114358336749576) (lf 59928820162635) (lf 59928820162635)) (node (lf 8121147479) (lf 8707809073069113884752) (lf 8121147479) (lf 8121147479)) (lf 136350381572120))) (node (node (node (lf 9740061028098481635332) (lf 1008919579315667022) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 31339638579237) (lf 113254932774964) (lf 31339638579237) (lf 31339638579237)) (node (lf 12618104422856248573974) (lf 8707854076080038838292) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 2056439)) (node (node (lf 10537312403) (lf 1117002666804314136) (lf 10537312403) (lf 10537312403)) (node (lf 136351858475176) (lf 1008919573745631310) (lf 136351858475176) (lf 136351858475176)) (node (lf 9445746397716005126304) (lf 115459861659686) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3195187)) (node (node (lf 8117414155484147122316) (lf 1116978477548535836) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13490495621) (lf 14966882372) (lf 13490495621) (lf 13490495621)) (node (lf 110016824881924623630630956) (lf 7674755365147364638780) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3539297)) (node (node (lf 12416524455) (lf 94563100688428) (lf 12416524455) (lf 12416524455)) (node (lf 59928551661581) (lf 8707628891700623392780) (lf 59928551661581) (lf 59928551661581)) (lf 1693419988264583224) (lf 107213658423336)))) (node (node (node (node (lf 1204357) (lf 1008900880973791267) (lf 1204357) (lf 1204357)) (node (lf 7315234859) (lf 900814488574951468) (lf 7315234859) (lf 7315234859)) (node (lf 62127843434569) (lf 8117477196528920117260) (lf 62127843434569) (lf 62127843434569)) (lf 16846250203)) (node (node (lf 13624500363) (lf 85767007469592) (lf 13624500363) (lf 13624500363)) (node (lf 93091568025198314593337364) (lf 8265042165009354391606) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9224371956933029675162) (lf 1098979471933243428) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 17249018081)) (node (node (lf 10330428900450345582600) (lf 6862945485923151052828) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1548349) (lf 1099000914021089292) (lf 1548349) (lf 1548349)) (node (lf 7315693605) (lf 108863597101106) (lf 7315693605) (lf 7315693605)) (lf 3473729)) (node (node (lf 794657) (lf 774711502401011752) (lf 794657) (lf 794657)) (node (lf 40136939708425) (lf 8707493781512778776584) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990771) (lf 114362363281476) (lf 1990771) (lf 1990771)) (lf 3473785))) (node (node (node (lf 1409392645) (lf 10939662388) (lf 1409392645) (lf 1409392645)) (node (lf 129754989961386) (lf 8265069181109560524844) (lf 129754989961386) (lf 129754989961386)) (node (lf 14698602707) (lf 936830091722522644) (lf 14698602707) (lf 14698602707)) (lf 139105067180253)) (node (node (lf 10805682313) (lf 819749693805658136) (lf 10805682313) (lf 10805682313)) (node (lf 828762948696850582) (lf 1008908578629353530) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 139103322218715) (lf 990902974870536228) (lf 139103322218715) (lf 139103322218715)) (lf 3277077)) (node (node (lf 15944730714125) (lf 8264916049926136627228) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570745373) (lf 1004396186532397094) (lf 68723570745373) (lf 68723570745373)) (node (lf 15503794345) (lf 7453367412465659838520) (lf 15503794345) (lf 15503794345)) (lf 3391821)) (node (node (lf 88255274414891845003001860) (lf 900812289551695912) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 50033081278475) (lf 7674692286165279014920) (lf 50033081278475) (lf 50033081278475)) (node (lf 68727597867061) (lf 129755660517446) (lf 68727597867061) (lf 68727597867061)) (lf 107212852920344))) (node (node (node (lf 4764803079) (lf 927851487487967304) (lf 4764803079) (lf 4764803079)) (node (lf 92487031301390908245950482) (lf 100063074762804) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16443482309) (lf 7674728321559367811092) (lf 16443482309) (lf 16443482309)) (lf 9445872513899808129212)) (node (node (lf 14161191059) (lf 7516618776) (lf 14161191059) (lf 14161191059)) (node (lf 3825639449) (lf 1135024762163740748) (lf 3825639449) (lf 3825639449)) (node (lf 1827035) (lf 7231970444888118886438) (lf 1827035) (lf 1827035)) (lf 3227941)) (node (node (lf 88521223348365) (lf 837755300114546716) (lf 88521223348365) (lf 88521223348365)) (node (lf 614467) (lf 1004418177570586674) (lf 614467) (lf 614467)) (node (lf 16040943787) (lf 129754720993336) (lf 16040943787) (lf 16040943787)) (lf 3440987)) (node (node (lf 1384489) (lf 9298122875837170237480) (lf 1384489) (lf 1384489)) (node (lf 42336231399437) (lf 134149546344456) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712130791) (lf 8707854109065387671632) (lf 16712130791) (lf 16712130791)) (lf 878294296783290396))) (node (node (node (lf 9740205152083657170948) (lf 1008923977362178134) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 33538661834773) (lf 7516815412) (lf 33538661834773) (lf 33538661834773)) (node (lf 999917328870719638) (lf 11408850980) (lf 999917328870719638) (lf 999917328870719638)) (lf 2023647)) (node (node (lf 1677910035) (lf 123151745384472) (lf 1677910035) (lf 1677910035)) (node (lf 67624059232307) (lf 1008926170815397978) (lf 67624059232307) (lf 67624059232307)) (node (lf 942181) (lf 103365502009386) (lf 942181) (lf 942181)) (lf 3391797)) (node (node (lf 221207) (lf 8043744272225569259548) (lf 221207) (lf 221207)) (node (lf 47833655336967) (lf 1004418179181199434) (lf 47833655336967) (lf 47833655336967)) (node (lf 110016824881924623227781164) (lf 114361826410556) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3309923)) (node (node (lf 1400875) (lf 94565516607532) (lf 1400875) (lf 1400875)) (node (lf 44535523139655) (lf 101164465455116) (lf 44535523139655) (lf 44535523139655)) (lf 136905775554745) (lf 107213658619944)))) (node (node (node (node (lf 1204359) (lf 94568939651116) (lf 1204359) (lf 1204359)) (node (lf 4094009381) (lf 8265042159511796252716) (lf 4094009381) (lf 4094009381)) (node (lf 62128917192781) (lf 8117504218126684389388) (lf 62128917192781) (lf 62128917192781)) (lf 68727732084797)) (node (node (lf 9887797121270128132100) (lf 1134992876326060056) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 30239992635415) (lf 1008906378532192310) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332555817037) (lf 990895278289027108) (lf 53332555817037) (lf 53332555817037)) (lf 3285391)) (node (node (lf 6107389979) (lf 7895963154052764991516) (lf 6107389979) (lf 6107389979)) (node (lf 33539064504349) (lf 1004413777510744084) (lf 33539064504349) (lf 33539064504349)) (node (lf 6912794663) (lf 114361155321906) (lf 6912794663) (lf 6912794663)) (lf 3178821)) (node (node (lf 303139) (lf 837761893560385576) (lf 303139) (lf 303139)) (node (lf 114912455614661) (lf 936823494652755976) (lf 114912455614661) (lf 114912455614661)) (node (lf 7718199347) (lf 115461874925636) (lf 7718199347) (lf 7718199347)) (lf 3219847))) (node (node (node (lf 4630683653) (lf 138551552344116) (lf 4630683653) (lf 4630683653)) (node (lf 16040419495) (lf 8265105209906579554348) (lf 16040419495) (lf 16040419495)) (node (lf 14698569875) (lf 6789203541226405904404) (lf 14698569875) (lf 14698569875)) (lf 141304224719069)) (node (node (lf 10738565256) (lf 927836086473162776) (lf 10738565256) (lf 10738565256)) (node (lf 1107986125593821334) (lf 8265069196502723313736) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 139103053766813) (lf 990906273405468708) (lf 139103053766813) (lf 139103053766813)) (lf 3424537)) (node (node (lf 51129237020685) (lf 837755296490618908) (lf 51129237020685) (lf 51129237020685)) (node (lf 139100905906333) (lf 1004418176765280294) (lf 139100905906333) (lf 139100905906333)) (node (lf 15436677288) (lf 8707746009480191049784) (lf 15436677288) (lf 15436677288)) (lf 3211601)) (node (node (lf 56628540153895) (lf 9298059825442386935848) (lf 56628540153895) (lf 56628540153895)) (node (lf 129207314800843) (lf 7453367386077380771848) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104933028083) (lf 8707800062571324244042) (lf 139104933028083) (lf 139104933028083)) (lf 13086654488))) (node (node (node (lf 11208302727) (lf 109964249923656) (lf 11208302727) (lf 11208302727)) (node (lf 133603213631667) (lf 1008908577555300404) (lf 133603213631667) (lf 133603213631667)) (node (lf 134155184259268) (lf 111060607123476) (lf 134155184259268) (lf 134155184259268)) (lf 1056887)) (node (node (lf 14161240211) (lf 100060658843672) (lf 14161240211) (lf 14161240211)) (node (lf 8120639529) (lf 1135026961187029068) (lf 8120639529) (lf 8120639529)) (node (lf 12987084341976450695248) (lf 7674728331454972461094) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3162407)) (node (node (lf 103914386137229) (lf 7600959364060951412764) (lf 103914386137229) (lf 103914386137229)) (node (lf 1663171) (lf 1004406083345154104) (lf 1663171) (lf 1663171)) (node (lf 1941613) (lf 7453367414664683094076) (lf 1941613) (lf 1941613)) (lf 3277149)) (node (node (lf 3825541159) (lf 1008898683024703528) (lf 3825541159) (lf 3825541159)) (node (lf 51132727140421) (lf 882782497342259212) (lf 51132727140421) (lf 51132727140421)) (node (lf 16577880247) (lf 129757136912476) (lf 16577880247) (lf 16577880247)) (lf 107212853313564))) (node (node (node (lf 13490004101) (lf 119859854573658) (lf 13490004101) (lf 13490004101)) (node (lf 64324987412501) (lf 113257214492724) (lf 64324987412501) (lf 64324987412501)) (node (lf 51133398278219) (lf 846774590507466788) (lf 51133398278219) (lf 51133398278219)) (lf 8658067577)) (node (node (lf 12282159251) (lf 1008919572671741976) (lf 12282159251) (lf 12282159251)) (node (lf 11585104750433446215706) (lf 14966390792) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1925351) (lf 134151828045866) (lf 1925351) (lf 1925351)) (lf 3424567)) (node (node (lf 1319063) (lf 9298140883638609985564) (lf 1319063) (lf 1319063)) (node (lf 98531217821732469624815622) (lf 14966980688) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906717868) (lf 115461338054716) (lf 15906717868) (lf 15906717868)) (lf 3285391)) (node (node (lf 11611234443) (lf 7379517379178834346028) (lf 11611234443) (lf 11611234443)) (node (lf 131405666967755) (lf 7453331359479384997900) (lf 131405666967755) (lf 131405666967755)) (lf 16712114361) (lf 107213658914856)))) (node (node (node (node (lf 1597579) (lf 1135014320024813612) (lf 1597579) (lf 1597579)) (node (lf 7315234829) (lf 927836086473424940) (lf 7315234829) (lf 7315234829)) (node (lf 15101206735) (lf 120955675049996) (lf 15101206735) (lf 15101206735)) (lf 68727329235005)) (node (node (lf 10537246859) (lf 837761893560287256) (lf 10537246859) (lf 10537246859)) (node (lf 11437512781245968597014) (lf 927841586313281590) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 51133398229021) (lf 13153894436) (lf 51133398229021) (lf 51133398229021)) (lf 3211529)) (node (node (lf 14698127515) (lf 9150341751067296202780) (lf 14698127515) (lf 14698127515)) (node (lf 4094074909) (lf 122607492284452) (lf 4094074909) (lf 4094074909)) (node (lf 1892519) (lf 9003001997752602951730) (lf 1892519) (lf 1892519)) (lf 3293509)) (node (node (lf 1368227) (lf 92366493351976) (lf 1368227) (lf 1368227)) (node (lf 14027399365) (lf 9002776794681489833992) (lf 14027399365) (lf 14027399365)) (node (lf 16443662515) (lf 8707854102468317904964) (lf 16443662515) (lf 16443662515)) (lf 3506557))) (node (node (node (lf 13221568645) (lf 1135014320695902262) (lf 13221568645) (lf 13221568645)) (node (lf 1949862) (lf 1008900882047959084) (lf 1949862) (lf 1949862)) (node (lf 133605361344659) (lf 9002812830075578630164) (lf 133605361344659) (lf 133605361344659)) (lf 141304224522429)) (node (node (lf 13959954568) (lf 94565516541976) (lf 13959954568) (lf 13959954568)) (node (lf 66524279136309) (lf 981897974504865868) (lf 66524279136309) (lf 66524279136309)) (node (lf 16980353181) (lf 14764703780) (lf 16980353181) (lf 16980353181)) (lf 3391773)) (node (node (lf 85837127537679366701088780) (lf 1008892084880834588) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1135011022429847708) (lf 1004418177033715754) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7315742795) (lf 8117477220718175928376) (lf 7315742795) (lf 7315742795)) (lf 3342675)) (node (node (lf 88859811120682653817520134) (lf 1008898681950797864) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1053962173196812426) (lf 108860778528776) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 138555110105330) (lf 134153975529546) (lf 138555110105330) (lf 138555110105330)) (lf 113262784528408))) (node (node (node (lf 13356032135) (lf 123158389325900) (lf 13356032135) (lf 13356032135)) (node (lf 1089973376620322978) (lf 109956263641140) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1098999269451923604) (lf 115458653700116) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 2105595)) (node (node (lf 29139004497941) (lf 1116994970222805016) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416630952) (lf 136347495825484) (lf 12416630952) (lf 12416630952)) (node (lf 123709890896033) (lf 7674755353052736733222) (lf 123709890896033) (lf 123709890896033)) (lf 3195179)) (node (node (lf 6936696433977169445004) (lf 963856087936237596) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11953832472922519257092) (lf 1004413780195098684) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 68727060930637) (lf 8707746011679214305340) (lf 68727060930637) (lf 68727060930637)) (lf 3440993)) (node (node (lf 2751766537) (lf 1134999473396514856) (lf 2751766537) (lf 2751766537)) (node (lf 51132727140365) (lf 990868890009763852) (lf 51132727140365) (lf 51132727140365)) (lf 9150697582724241866934) (lf 1116999920441557020))) (node (node (node (lf 2885787659) (lf 1135030264486920288) (lf 2885787659) (lf 2885787659)) (node (lf 31339638464533) (lf 123152819290164) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510733439179) (lf 990889780730806308) (lf 121510733439179) (lf 121510733439179)) (lf 8658034801)) (node (node (lf 14429905047) (lf 119854284357656) (lf 14429905047) (lf 14429905047)) (node (lf 102816351084699) (lf 1004400582834143244) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990891) (lf 9002839868166017318962) (lf 1990891) (lf 1990891)) (lf 3391803)) (node (node (lf 1826967) (lf 774711498374479912) (lf 1826967) (lf 1826967)) (node (lf 118210990497927) (lf 14967079004) (lf 118210990497927) (lf 118210990497927)) (node (lf 7584211023) (lf 8707854098070271393852) (lf 7584211023) (lf 7584211023)) (lf 3178869)) (node (node (lf 12550758539) (lf 8043600165833586163756) (lf 12550758539) (lf 12550758539)) (node (lf 1071978771065200842) (lf 7674728317161321299980) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 8389615675) (lf 900814494413422636))))))
set_option maxRecDepth 524288 in
private def p25918 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e7437f46ef8f3a1bba3b6c7a50ed91d2e3d2874a8e831e943a047318f4a1cc237ec7a50df91bce3d286f28ee31ddc3c047578eee1d5a3aac7870ea91cae3c3872a8d4f1e1c35347378f2e1cda3b4c7950ed11a4e3ca86928e731e5439c465d8f5219723b7c7a70cb91db63d1865c89eb1db427a476b8ed613d23b4c76909e91b263b884f48d8f1dbc27a41738d8e05ca34dc6c902e5002634d80088d271a4c004447b898e11ea232c4c908c9119e264846687e7132c1f94ddf882a377a1dac34f076910b61a8842c89b3131426c44d7898a135a753c18f1d4d38162678e048a4f067c2934e9383423a4a0f9c54303e5395e1ab8e569cbf16a472f4e4986ae392270fc1a31c3d392e1ab8e4a86ef0d341bb4e3d86a638f2708c3531c21391e2678e468807134c201436986a60da2245c4cf09150f061ab83c087770d5c1dd43b986ae0ee26f9c1a31be50ff626983fc8803134c20041cd833e0732102c1a1040909760d1825c84c3068c130444186b211021c3c355070d11d6268847488e71344239447189a211c212fc1a304bd098e0d1826287130d541c4438586aa0e121c0c35507010e0e1aa8382877b0d5c1de43bf86ae0efa236c4d108d911be268846e89cb13342724493899e124a247c4cf091d1236267848c8923133c24844e3899a138a270c4cd09c1139e26684e69d230d547544e8583423a12283c5071d2138662688e1882d3068c0b4472d80861cb22b7c19f0add3ae60848eb78ebe1ade3c686b69d6b125422b4eb3806e0d8a758c4f90b7d1d1e3b287468def1e3437b4eaf8b660d8c3c1c71f0f053ab60618e8e9d571ac43c14ea980be14a41c4436386960d8a753c4c50d121362752c4b909c93a8e0c3831302260502750c1890ece0504361c7150d853a7e304830689bb131426e45398a3e14e274ec75f0f171e343c54e9b85ae0b64162889c9d33147c29a4c13879a0f9c6094e978cc2199c3244e8f869600dc0718e6f06c526964d28e8e9d2b0d641a9845c9d270d5c2aa85089d2313ec00d81cc934b0b5416189a49d1f236c16088a89d1b148c293c0570399148e29385230ce53a2e0fa8306849f06741274e898c120c22743c60906153a162aa808f04093a0e33b85af0c493a060c880a9017939fe11d8e7d8b0e160c284435f86960d7a607cc0f1cfa300c1e68c229cfb303c73e83cb180939f61e88c0f9822303c1f18bfc9cf71b743514e799bda39e416182d914a139e66f688d1058a231273bcad315c2126456c4e7587a60f3c6cf41f3833602140f94e738a1a0d9238fc7590e3d1ac63ac86b085b70b6c2d94e718c8616fa737c7210d671c1c3594df78a5237da736c51f1ca139ae33e83469cd31b743654e679ca21a2c3394e6586aa134c26883889cc7065405f4ca58be217e433946e58f2a1b92521ca430ac2158c56e4a43944a157c521450b8a16144c2878da08a17328c2858ca49ba7398c6c985111ba5398e285850d1b29398628485b70ae5397e06c84409cbb1a7c38c4e5b805a0d8272cc0231bf209641594e5781160eea72ac4d11bf6008c08c8180827f131426d813f1ca71d7435fc79d0d7d394630286030a11392e04583bc9bef067c6fb4c0b9816364c7258d849817302c1e783cd1831302e6db83e71815393e2fb85349c9b045423e4e4b87aa0f345ff43ff89a60ffa724c08b077d391e3058435091d39167228d9307ca3062722c3e307d22ffa60bcc171b9e0f9c6c84e438a9215da720c7110ec71d943b14e3f808237fc0114e3d808a0da271dc5bd0c9905a62d480d904c1059e0b3817502d138e613b80c301c90dde28b805306ed38de0ea8e35835a38ce0348e318d9a1a7e3cb869e9c5f01040754e2d819a38ae0208e2982ae03aa713c08503e138960588d429c470d842b68e218e361dce3c387728e531ca43ca87169c3f169c30982629c3b03140724e1b8a260a2c0d84e198bba03fc23846c5831205cc26c86c50f4a1d6a70bc6d10d5f1ddc3574e158e521e543514e138bda17cc3394e1180860da2707c0f30b8e0434706c5e91c171ae43b287909c1305dc11f866d0569381e07885c9053e17a437987a50f113816303848e89d313342744e0186ae38022b7c51f03ce0a9c02d81cc8ad715bc276856a9c0737fc0754e018aaa023c1de4dff819603240c043ff8b120ffa329c4d30b12100a328c6510cbe194a39ec4d307fd1c963ac87248e471e5439446958d2a1c8a36ec7950db91a5e34b873c8dd31a5c37446d98db21e5c3734dfd8f2e1b62396c353073e0da234cc6990e591b7e36c87970dbd1b5e3ca86d69bf703e407e80229bf303ec07b80229bef017c0e64df58dfa1e943cc4df3819a09826f8c07100ea008a6f7c1f7047937b616882bb059e236a5f3c21b043208245f34deb9982087c5ee4de982ee05ec0b24de79bce34d41e78d3e9bcf0f4c1f28d2e9bc7378c6a083e71a5d378e1ea83cf1a6d37861f38d569aab047408d8de2991735541438c8a99ff0a8417141ad832e06b2132c2651bc2379c64c82671a11099667f827d04ca09e46404de784d60a0463b4de588ee21726f0ccff1bc1378e06680230a06098a67fccff04e20a1c63a4cff991e09b467f4de1990633e413a8d2c9bbf10642078ac09bbb0b3c16887c8956f105420b840b156d376e6ed8c2107ca375a6edc3e707c6307a6ecc18f068d) (q (ReplayFast.packedGroup 6 0x8a468ce2709b10cbe19788d10152250a468c8d1065e064405e49f1823e12c40b2432f865e250e4f8824515090cbe542832f11a2250c52d8a809287091c4d0868714fa29c44a18187094a0dd47298f1a94fb250c0c388d114e22a1434380bd032a2a04252837514fa3c641898f090459296e0ca88338d1a13a2197c94311a229f45448a71106627c419785650af635ca419c94315120c9c4a18a8914e220cc542483583f6296a419c67d030e234453e88351066157c1238d7313423c647818a81032a398c05e82291dda08e40f28d249e33061c3b38713068e20d441982471dda268278bc6c10e213bf677a8362897b1a3425e4efb8cd23b72722c7410eb61372711c1c914b7095401148d191a22a1453e88351066391412289a113e2388c4a1818714b5388e0ca84cd015202dc11681f714f337c408c8dff02bd296e542824513e2234472289a114e2107c53c842114fa20d4419894314b63c640498943150a09144f88687032a0c4c7118efb15121a3477e4efb862617fc25486270d863c6a711ca8514fa155c2af8a890d1a3bec3278669047e07142994a5b848a27c4343857f14fa20d44198eed1c4608b40fa8a5b06260d1c3878ec18ef61632711c24513e229f42ab823494a31a34760411b8232046c6f848d1950a20d44198a810d0a29c40c78247048a26844f88f171286064405480b71c463bb4031807906ea2344211875f0b121adc086823f01e207045284f17950a09144f8824713422a040c78a710d0a29f441a8833094a0dd43ae87670d7e1c4c78d8eed1e2e37640ba8313064e296c5448f1d83ea3a1a78dca7d106a20cc0498f051e33296c76e81f50cd208e418581c302423b8a78bca8515021a1441a8833016e3bb403c8dd908460c4c2c48edd14b53c560528e549e2707bc764c1131d913c4608c811b0045388e53e8495092e388a764c31b1d913c3e08c80e702c53ade26e8eb7021d3c3633086670c9d1dd635687748b47168c3394f0b823a3c02784c1f514b5388e71181649e0f1a4c36581b09e0b044c18981429e07129c33d83749e0307d476e866906153be60898ec98bfe0bda763c18f0d12137275dc7770e1529f65388ebb1df2064c2668a851d8e0c3c41a88330d0e09144f88337066202a45448a5b016e157c2ff88d11dda018c0c58e6b0e1a1c2c35b87770c4e125424e8a7d023e06040b080ed01ba041a0b8c1711d913be65428ebb15023bac78083371df13c065448a81150a29c4251818f0d0a3b1c187883510660dd4122876713e21c4c7768e6a9dff137475b810c9dfb139477dc113092a12bc0a18a7d0d7a1d2c23e4ebb950a3aec77cc24513e13bde11c823f0b06081277ac6d50e413bce25784e488fb18041d5847c9db701d405380ba9d773aec5408edb1de31a340ca878c9ddb0ae473c8eed038201d40f64eef868e39cc0864eed857239e40e08239047e07dc3368df905693aee5428ebb1dd7105c5384ee980f202ea75dca851db60ccc52d89431d761a1c08981871d8e0c3c1ba875b0ece1bf43898dd9057239e40e08239047e07bc33682f104960ac276dcedb06853b9e30984929db73b6c5424ee5845602ea771c0a70142008a770c36b0b9603d42334edb92862a2476d8a8114e2129c33d81891d8e0c3c20b855f06ea1d743b387770e26189c2ff8a5b1cd607d411c8edf838239e276dcedb0cc60d0c19e8edd83ea08f276dca85068639d45448943067a29c42668ec7061e0654210841f14f23b6453e81290c2607d411e818104720c34336858700b607040b480d1070a11b40804ed98abe19e425481150bfa0eac313879f08f93b5e35b81088f43189c361c6c30f41298e202841514c63b5603c8e629c6f045c30082f689cf38dc1ba44bd832612f42734ed3823e1242768c529070d3b3e2fe847c8f3f1c1c3cf4ecd8c861182765c66d08e53b2617b81ef04793b1e542824713413b163888ec38ec61372760c4bd1cd93afe72981429d7b39041ba4ebb894a29c2757c60709213aa62bf836b07e53a9634987169d3706542724e8d884239d60ca84e89ce71ae43884e6d8326139272dc36b072939362c4823c9c8b091c5424e3b8d2e1c7271cc5fd08f538de3138e278eee1d72711c11f14f9015602a81809c37147429a4e078a223aba6aac5fd0e29305e25384d8934b1c143b347a981b216a413147a7812602ea362c4c50d891e961a58e228f47067c746413f831204fa3cec02b1c6d1e6e1658e068f2f391460b4795834635523c6c4cd1d491e1e1ea8e748f033a6c4d2477d833e39b23b2c34b1ce51d661a58e5a8ea3150c7134715898e393226dc0351c3510ae01b8e3887671a2c71d41a9832e06a20f8c19b03e10dd626284da837f06640df41bb833206ea0dec199037906e60cc81b8869f0d3c1d941af832e06ba0d5c197035506c60cb81b084a706741294251833a09421b0c34b06c10d761a5835c86cb0d2c1b2435186a210aa1a6c34d06e911f6263847c8d371c5434d47138e2a1c4a382c7150e091bee38a86fa8d771c5435d41738eca05ca360c7650d811cd63b287348e0f1d943a846b98eca1ae2004c70700111b5638386d48d5b1c1c35646a18e0e1a82376c7070dd91aae3ac86aa8ef71df43bd47338efa1cca378c78d0de11d0e3c687428e4f1e3439347778f3a1e6a3a6c79d0e991cbe3ce872e8dff) (ReplayFast.packedGroup 6 0x2bf282ece6f01c940060fa8f6c938f102c4e34e699cd207ca29ec6e5033a1da4128853d2001416e7cb81aea0b3079429350578dae1a727d9c0391f65414e3219052a0ab0a8412f505382ae0d0a828c2cf209f0424739ce73068d2d0e00e80ea8f3b01343ce4223844608445a1504d8ce208f2825c0cd01d541261f787049f9b0c5c7e650478a861da2822c96709362b6a821c2191651410626884d316723a445b6503f807a079481ec05700f5402e26884cf201540ee13a8b50a07311dc7e950378b3e40d606682629fbf14547ef4ef9825a03aa3a9c4cf09a6395a3a7c4cd099e1904260470580a6145c1a6469b9d3a17a22cacadd097e258a028c5930d6614441a582770856030c2da85b3030a04542ca8251049e128423d831b01e21d3c3a986f70e0a1a6c7aa80511df140ce079818d0cf63ae426c4697879a14fc39d86970e561c741da80030ec940c6536893b093629aa817c3cf06c90e861d0803ea05b0d9477a8fdea0570bac19e5029899e134c04785550781409e2cf8262a04b133426790238c2a1302810c409082223c280fc8e9082e23e280ec4d1099e397a80dc2f90671406624d88eca02f0adc171501587ca0d92809c2b31cf1404626884cf158e1264567500f9c2202da806c18f0d1217f424c83211f1e3aee75d86249c6338c4037500b819e1102060c4d1099e030406280c316122bfc2d48440a0132c2457f8e5f86b2397a803c4cf09a640162a483b8870701641c150038c2604a418545698a7e14342b445958b2a17fc1284ed180be3b42800c2eb04093ffe02981bc9ffb147c7f24ffb89ee14ca7e2c08107a63f127fcc22309b53fde36986ab1fcd3fd636e81f09fe715cc27b85470a8a32942994ff18a3a0e12354c6af0d513fbe303848a9fdb152c2bb4feb8a920ef27f4c555077d01f603e81729fcf02041ea80969fc3020429f8fe09fcb0a840e64fe39faa06b27f0c3d5069d3d3e2ee8f4e9fbf00e40d84fdd806200ac5c44fdb83f604941824fd9803a02b271dce3b06c93f5e0e881ac9fab37f43664fcd863616d236ccfcf0bc913be37286ca83773f3436581af09de13ac12786d903753f3636b86e51f993f4e063859708593f461e6853f0ad93f3e389879281070c9c50640518332020c02880089f9b06ec279824e9f970e6c2994e218dae06f22b4c3651c4215a22bcc6470af13f261c98fbc9f8f088c0d64fc588ee0ed27e1c6a30e460d3a7e0c1af1dea0d827dfc15701593ef601683631cba01a27ddc4f70ae53ee627f85729f6f03cc7a68e0b9c1604227c8c5491c9526567c8899480d700d408281e100d53ed627f85be9f673bf40d74fb180fe025a7d7c543069d3b0e76186f89f5b11dc4b04fab9202125c4824e319c6206b27d4c5491c913e9e1cf8e3c9f4b1aac04b4fa387ea38027d0c47f1c913aae042854307691bae2a48572807f00fc1b446b18586281216dc59301860b6c12786eb0dca1ac43bf80e305b216ca16dc2c505863aaa163c59301860b1c12786eb0dca1ac43bf82c985b6038a163c2c705923aae0718eab0b653e7e2cf825e94bb0c4c52e46a78d4e1b3a49bc937062a251270bc03501c6385c0d74f9d8a3a0e1a7cdc597018e0d42525ca4b058623227ccc1b10b663e5e3b886d09f2b00fc1d183689f27164c2d94f9185820b0c44d4f8f864239aa7c6c5ff0ed93e2e37987089f133bd40d64f878342067c11d45a7887a11d22d1c5a70b453e162ff86269bdf37bc0114f83806a06a27c0c5bb1cf93dfe11e823f03f207142844f7d8cc613a27bdc2351ef3152c2b9406b80d638c40d74f778252184c2474f758d1616f42fd4e278cf6389a7b9c68f0bf53dc625d868f1cd93dbe08985ff05e93db61998e869ed7176c15b4f698b9603d414f4f67894e050a7b2c0f30b8e11927b1c6d50d913d862af88a29ebf24243d088de9ebb104445b4f5b8a2a0d8a53ec113063629f23d0c31b0f413d6624c8ad494fb29f477c4f578ebe1d843c5877b0cb717a432d858c9ea737ec2394e3f8112068471f4a439ea6290c51f4ebf8312045424d8ebf09b13d5616580f10b920a7a7a9ca4315ea159456c4f3382260c6c2ff8f3297a304e409d8bd09bd737ac10d821918413d462ff857f0ed93d3e07f84749e9b171c2f24dc181e203cc4fe4d89981e1e1c6c483e71b81034e06b80d303013d2e6de8c21079e366a4bbc4a3094a125c4bb4f498806108a6edcddb1b313d1e1d2853a9e8b03c40798a929dff063477f4f43801600540564f3f83163cfa7a0c1930976138a79fc3210cfa0b3c1a34f3d823a060279dc11d06153ce62c484009e6f1e0c2d84e5381ea394a78ccf1904c93cd637f870a9e671bf417b4f31823a3a2253eca7d02853c7608e8f1c9e5f10bc2384f219e42048c12e4f2d809a06fa795c589047d3c860b48f2104bd3ca62a982049e4f037c0c281409e4b17f43134f2394fa0502790c5a7091d3c7e07b82ae9e37093417a4eed81ea3bb278cc0cd04b93c2607f84729c4f136471386249ddb13242e5824d053a1bec32e44e78cf6139a246c35906ae1232775c57d02e1394e2e5829c9513005c0754a8582460602540c6c3028529f636087028f43044c2ff87a1028529c60e0823894c7070411f49a183ea39324a1c0970d5a1c82197ca85065e091c4d089431502298c53849439dd60cba02ac03d00aa))) (q (q (ReplayFast.packedGroup 6 0xb6486746238b5e188a8a9c6f7053933d6104821b19e92f9e16c82d1115908365f3820c9da70b3c18e90ce896f12dc76951519c1617928a7c68109b93bde07f82b69d53431c77b4ea19d420dd23bccea90ef2171c51b46238c4619642f2514d8db63ffa8a5c175091d45260ca84e5097215ea8a3c2d905862a8a8a2c4a7064e39028a1c4bf0c9945063318e8ca27f1044754c18d1d811d1606e845e8e6703c41b585cb08ce1d143a487330d763aa40b6810ca2231064888513581e644d289ec17b056d44ee0789090a273293c5509137863a42fa54fc4a5153d3af63448a9f9d7a37624a4ca9f15422a642048948a26b0dac2e384669293236455089490646433a899c68509b930ee34284d6985b30ec61647798cfe1de2898c4af09213b0e7618f6893eb278c18889f4a25f278c18f8924a25b0c7c85f512b848a2392894c03906c9449e6ff8100a177010485d51258ce219b415b82ff0301448e20f8e749d831a1476084dc9eab105c2088a1e8e6313743af875b0dee1cc41f98f55146538c60158e30a24319f463c511f8d123bfa739c18b01be0c7c739810aa23b03540c0511b8abe3d2a88bc68508323bfa6f1c2cf0586278a5e2cde317e62fa41e68bea971f445c5e283cf171d44662c490e2a22f0f345e051159b4e0e3c6c75113a226103c20c8589145d444e50b911188221624508510f861e192a7f1c0391fc63ffa85ed0bd03593f567ff8fd5035d443607f82b49eab3d544fd510b8cfe1e6a884c039035d388671086caa20700e488150bda17a1b2a7ffc5171ffd441e0c383271cd5438e05b90e3017544163a6870aa2073e2484151018822263287fc0310d4e3ec2792c03100061a9e35381ac950304545408f24a1fb2f346cd838f1b5d041e06f81069efb06547be50fb8812289a87ccec106e9043e3388df91e7a060477b81190392008a085c10f02d6042a87bc16f028142ae74882389ddf04846f849a3848a268a658ccb1065e293c16588ce996332c416982bf11b132c655182bd120d32a602f85892109328e4e490f313ad2fde12090aa9347229c16189a297ab09045fb420d97aa083263cc18b1ddd30b66548c2d04ee31e25f0cca317c20f3c658421f9972087c5ed50f5973232d41c98c9e998b04a41864099813232c465183cb198943ce20489c0a1e319c42b781808dbf1b7c5cc420f9982083c6374c71809a3972106cc71041a2f825eac21f041e2f527c5c68303163e2a877c34721db3f3c2f450b98cd2198c85c43418252047c1a050eb831a1724078868109ba1d7c35b86f70f16424408482770bc943a62c48422a1cf107c73150e58322108c05f50e3832a108a870c6770b5e179286fc00d002a01ea86ec68121b7063426e4725883a02fa36fc1d918d506f636f81bc8db71b6c3928376a1b3091c4c150d78dee3da286acb99193e0e3c65350d385b2286a7c5cf551f160d1a868c2c5115d39ee73d8fb0a19f062c76250cd848e2262865c713068d43264f9855f13cd431e0448238a18b037c75cceb909b9430e1b58466a183091c4bf50bf831e3b1285ec6dd0ea142ee33881571c05405e11c80bf20e60be40bb90169c833a9c7208dd89d8b1a247628dd8a17312e432450b781a6110234dc69b09b942d607f81c1056942ce1fb8e00813b17242f44099813232841e88c9a81330f341f18cae8007027400180989cbb00b472e4059873a01647f850b1848e261272ec0691cba1d62857ce9d09b91de62c685e90f161de2760cec10ec142b685682d1059e241a856c32f05b2233a855c2d9114d2fde12289dc941b0c841888a0c97eb2fdc1e68bf4a15302b4853c191017d42968528c9b07aa2f5a852c3e7079a2f626e1c3cf17f536860ba80b6984b36846e183cf1849428e0c8815ea1430fdc725509f8dca0942543c325063a2a1a84ec191016d426e061906a858f0a0c16342db85060b6a6f7cf871bdd3dfe73e8f7e9d6f063475b4e238346388a72cc5031cb11e9628687a486ff17541bf4569879a15a2035c27f00d53d9e0c48f66a10f1464843502d8a2a40b27e3c0311f8d40be019902e9ff3065c7fc5015806640527e8c50d1fa13c2e1988f0a88fb045c23e4ea9881e3aa284cc6810f35420e28a90989fbb03ec8414f6f80723f722d3c5d50b4d3c7618d8f6e93e30ccc78e4193832627c2781c1891e051d460cd875089b7065c26d4dd98d12376284cc03906c1425e0ba80bca12b11fc1df437f8a0a140c6fd802306fe11ca784c5dd1e11424e28c851b0ce542462e4829ca00707d4801508f811208f2846c4fb0a65422e84583930722360a845cbbf071a2ee2844c17b02ee0582843c5450a1142162908384a107071c15a4d119a2230f41368c309a230a141378c7c98ab06440c04c3b987609d41398c54987730ec1458d10a103134c0c0507f8316042283ec3cb08ee40e425587550e7535ae0c7818b120935766ae83e3079a35aa6aecd5d07a2355a83dc311062624fa83cc24d051d41de2c08508a0eb023424283bea05b00e4816507381120812838c6630cd21922542c4cf150941be0c481409e0b061c782506d8d023d32835c593049d3916340818d1c8a3d92834c28b04ee2c7a4b8c4d1099e129424d8ac692df133426884cf12be25bc24b8970a0cf395c5b850658b3a1102831c54b047941862118b76a0bf167c2df4afd8426) (ReplayFast.packedGroup 6 0x1ecc7708a0b1171156615d912c86e3063c899875f0e4e162433683710ab2018c45b8e5b1171156645784c583820b740f6437186e222ba232c2ef22da1a14014838b222617ac2c185870b1219b40c691330ebe1d0c26280f10ab20b0c77f806321ca185c8bc85b908c9185e2c485870cda282a2f2c0f1031a0af48624559900e1424770835906aa45ba262c18d22661d9c389875f0e4e45b4342838b0b12131473e83950bca156487245e59bc644bc85f455980c6378c85f89f51d6d0e562c185890cda070416e837104720ad470482b101da095c83980b700c60e5477f82cf13d60dac4f444c586b20d543fe8f4f03820b7440580f30ff60b3c0f68063222d119e1ac835510163d3c3fe437183820b7488642ef805201262c3838b0a6500a62f58049142e14c4014410f81be0c7c8274029809222f40248589145e0bbc2f580490d0e043c5208a3705b2062c2c385831022163c2c48a2f101e204c0e7857d144a171c07987791c1e17a42ac855d0f221d1c35c846702120dc41b980290ed61a7c034446383820adc11c825720e50bbe2058a24821f012450b85eb00f2161c2c188110cda043c05f8177054710c4238410f809219b42c385830bd6285c0878a0108c6290416c8687039e0b8c3cd914d073634e2087c1c11035012608780490bd614c4459410f8092043c15185891eb90a8e0c791330ebe1e2c34288c11172171c5f385e91181043e02485891eba01242f588b30cda1a14460818f22661d7c3ad878b021e0ae416290b5115d043e2c188c1098a19a4331857d217e0c3c08788af0b921db42f285ad0c2e45cc461410f8cda0704886810f115a0c7c444404980920a8c17785eb142614c48894a139b82063434291330ebe1bdc29889f714260b0c7298eb9217e09bc4f249f5861e03744f1912f13ea3cfc0c8811d02c612fc5034a0b88622826238846d01fa0e12177c5eb00920a8c50485891eaa0bba504c53113fb0b0c4fb42efa2da063489987670e261a142c1858705de03c475c8531100242fc284830f13ca19a43318f3f01be287449385b7228527ee1ac835508d90bbe4fb90bf00f2286a151c5eb0b06161c33681c105ba0ac40d18531100244444f282cf0a12095c5048311217d01260c686850b120a8c3588a491b820124202841121ae28cc4fd8063013a02fc3c8879303221d8c35c871312563a9c08481391bb1012652482a31b821ac40c68685098a17ac0e785830b0e16242be91331d721d7c3ad86f713fa28ec5028815217e172c729858f0092282c3b680c305de427c34e49fd94920634899875f0f160a8c34286b1013a06348ba89fc9493292467ac5870a6529262c482a30d62160c2c3866d1492104486688068d630b643584a49831a0a8c3428f3b140a42fc0788eb9065e282e06e830f06420c4467a8a491416064408e84bf02c53cee0c691330ebe1e2c2f582a300f21a1486790d914370c3c8b686690ce21ff489789f503223cf479d81ff016e02946fd42a3831a1a142f585830b0e19b40e082a310021ffc86991111436433c284901722ea284a80bc0ff056e095c4f2831114110a8e2f581c105463d3603c81ec854717ac0e085830b0e1624334866d22d601e411c82a3080a104405f80bb100e05d4839901722ed0a8e15c818d0d0a44cc3af878b1e9a043e0e0823900f245b42c18669032202fc05b808920e60294892811d021e0e7c1518309217605748bdc35908b13d360c6917901e63ae48bd80df126642fc1448f4ca2f706348ba832ea2f324b489689eaa2d717ac0e085830b0e19b440dc0ff056e3864398c1a306b216a42844049831a370477f8eb9005201a4024804f009a1cc23d9c7b30f6a142240ac81b103a1422403c80710121422408c811102a142287dc14d01594366162809c8bd7161c2f5838b0a6d262686c8a1888cb172c07a86690cda1d0c37b84648bd7198c2f589891d1a28624c4c5eb0cc63a3486c45eb931222fc50c8a3f22d6280c336916d103239f44c785891462433451c868905aa43ec2f5516b917e263c8b688191cfa16245188735147203cc51a85b913de43ec8b5517784ae0c228b5c68905aa063477f8ec51d72077c887c289198528d62c385349313262412385890cc619b44c6898722d6104451a85b905be17ea866d16708620e6c1ce917108e128d651a89909313091c4c450c184ee31f24c4d0cd0b1219a4331857d0cda26344c3916b0d0e062c2088735131244cc3b3871322ee26442dc85fb21820ae479f913f1d8a264c2ab910ea2ef062c16c9175a29e1d7c3c591688bd703c40c685eaa2e715dc325517182ee02fa51ac89905b22604875897e945b28b4510892d147a3b6451a516f88da202a3a0c5c70e821e242f44a15943a3b6450a516d8342067c11c50d7831a1a142088a331c1e28b2232c4651ca6109412585aa8bd7435c26e45e78bd6195c2f350d79dfe1d7c0ec90d6a2d71f8c3f28e7ca2d3171c2f45167886211b28b2c5830aed1cd62188e1887e70d0c6b1416d8cf645920b5c6810b9217943c887890ec61cd437984dd02da05ac1f98fff053d2a7e0c7831f153d459625184d6a2c71d7c3ae878b0eee17948b0c6591d05457e04a8ebea2bb0b3c197515b87d2300267ac0df126643ac492420f99ea083a8acc5ff05e5455e19282d91cd523464688f84a2ab1e2c3bb8622a19f)) (q (ReplayFast.packedGroup 6 0x31426e1c683068d37065fc8d691a770f3c6ad429981e20a62658c437092532162cf826092d7102c4b546238d0643ba21cc6690cda10e43114c2d809e2fde0158e3480d7143c0354be7805638cc0d44bd5809e013466e439785a60e5a4bac4a5092e25d2579cd9917960e3c6d64aa39b3a09d46864a87a11644545e34a59820a3162524c191015202da523ce9b084529162908380948705dc05b4a4181f6018251ec019002a002c0e38df900c128ee7ee8e58947327ec7a94a379bba0cbc16c87b69467068c28482591dc5254e188831f0642254a2b4c0390ad122460c58187031e2242024c0f3009128b616c82d11191203e2cf880e943706841184145863e1d0478b8144942b12a42508ad09427143472e4a11830e0c7c3a08f170279254618f831112a1253e334866d0a0616ac21c80229283253c4a0831314b1253e18f8311129d282e186833c93eb15341de49eb8faa0c7c41149e9810e06024bec08721f52526865874891ff051c056489382ea02fa409c54d1c95203e398845c8e4b05dc05e46d985b21b62361cdf51f09188e2dd85aa8b0b01e439242498bfa128408a86c2813b128c24c8a6a812b00a404e8095101e240c1208813114d025667a91410c46203c04e802915e60b64341818b22da21ec73e8f8104920c3c1a387110d82459456c858520e225e424a84b3012a050c08a8aee8ffb27ec43846238ffa203c04e802915e62bd433b832505b2062c1a3870d0e161ddc521878b0cee188c53f47fd8ffa33d240dc5c701e6382c2f4481780f2108a409c46519e91ff62328a3488c715842b18a72813b33d42c180290cda1ff4407809d120e1a0412088a700f2204c23180bf017623640ba819101260b1444983231d7e390447f84951c8d204e20288cf05a244da04ec80f0ffa160c014866d013a2f5403c88131546451c078832f0d120c746ec87110ec6205c05f8191009225f240bc18d080a1372409c079031a118c1978405059e0c74762409d901e1624014809d00f22fdc1748813048243cc4e448139026433a04ec80f0ffa13542c18589005219b451a809d080a118c05f8cb105c606440f681b32132252204ec4d5102e32c404e9138902f06348a7875f0f1619a4331866d0382459440b881b0c960c3c867481b8b5a167c2f382b90561205e54390ce88c702fc05d817708c5204e014821d042e4594646480f848a00a23fec029146a45b403c8e7d0ffa204c40b8245101d205e51a881300f21ff48b68e7d0b1200a4122883d0f8a21a404e840910c1204e8b68e7d102e00a23fed16d1cfa00a40e087fd102e07b401482b91025205e122888090271a04122883110e20c742e385e91f9e3762407c83d05961f12405c24504821fda403c49508bd1ff633680ff0ffa3d3c1aa8e7d033e068c15b47fd8b06161c33683590e6239f40cf82b68e9b146429b4741830e0c7c1a34733833e07b2393c1df17351b8e06f832e8213037c18f81088db3171c0c58683064e43b47354395899611f43008394821306141a3870d0e221adc36081088d8705043618e828d7703c42e491508d3712cc723461785b23cfc2d786d8813b06348a78e9d0d0202721cbc677072d17ae0bd8e04872f06241cb45858cd2198c25f85bb0c9113160cf81a305610926334866304910e5e196839687e71ea470c4109a1ee04221cbc4a70b5e458c26c43958e9a1dba1b8cf1d0636044c7914249a2ca192a0b5c58520ed00a633185890b0e17ac0e78029102e20645188e7d04921b8c36b816b0d7628e445f853114320e041b58371147e06547b884e5126227bc25c831f07e50dc60c5858914621a2420684dd0ebe1c9c3a183951dc2280a0b5c817103239f42c48a310b06161c3368a4502d628fc2328a190aee13145238677141628e445f82d906e105ae45f8a4502d628e4079818d0d021624518861717ce27bc202840d009228644988079214d05ae0c68a450d02205c40c8e7d0b1228c439a8a03059617240b58a19081a1a6a0b5c2cb01e210c40c68681039e15f4336807922ce11c40bb80bf080a0e5c75c816b01ba16b422e46bb8cda14c4505461781e6453c3af878b0d6e27bc5f390cf02120a2483640298bd6162433180290e663dc40ca84e5097212b435d85891ee2198c0ca84e5097212b433685870b0645b423287fd10160e041dc86172292201c73e85b91ee60ae416e81eb03ce370405b8e11218e02b4020845d0b52203c1b5892b0e8227a2407cdaf185a4322405c92d147a0c9c516480780260d4c00f881f100a02b488d47fd941627ec28447b39ada370c6af47798026007c056476b859e01223a0c68700911aee44488c3064e1aea30bc5830aee162440086171cf91cce2c385eb005211942994617941e28742af8927064e12a430b84ad1c8e35fc094833e8d7722dc45a810f1111185e5088927142a283a262cf81217111962108ed4821f043c46143718e8244d2177cd4f1a660f9c5f7410f9db222ea024c18b021d00a62f5802905de22f402486870b0e160c4088589145e0e2c3368617146e0e04079836b06e2018c2328a0105861cca232c1c105ba0ac44f6859f059e321463c82871a750dc6079818b0b1228bc2628a010586172c86187490df61c4c35d8e53068e41fc13789ec85df00a41c591130bd6160c2c385890cda0bbc232818f22661d7c3a18371116e) (ReplayFast.packedGroup 6 0x6440b14f2d809e076428b806920ae3cb2691c515202923de691890311de102c47b4d23a042407a3dec65905e90c6633c8d22857f0c6415f47bb8f7a1eec01151a1a342457447951a185a20b644654c0587be0f74602424f818e093a8cfc52d0a11449e89381808d530f643544803834208344015103a33e440c6d983d51829467e6e58c21079236f28cec4f70a69466e27d8534a2ff13f429a515589fa14ca88ec5010ae5438670c8df6a0b70b4419085af051d3fd607b911d0377174c15941b9805e04d404d400783761b2c00386d703711aa61ad879707b60f5c611456d8a8215b2071c6a901c528be20b8a2e8eb3250c3ac4e6b8a26416c8794e21882e45fa278c67d05a239ac38691550e1506f627884ed09d606f40f844f1835a362436584f11fe9362671081ac857f0afc12685c90bfe36243c490e09b131bcc37e8d88a333129c0c48e26a32f16e42844b918b0e19ca5c3c191015205925c2cb87172209d45c243818a3a0e02270c68d095e13828c9c127232512463078509076e12428cac1290c260c220a2c2cf0289464e0918022968700345a151919e2e0d1a271c19509c5463e01f80ba9dcf04a4773460f8c16183c284518d83d202fa8c5c08d077d462628d85d50a11461e27b8576a30b02bc840518381161cf28c0c1cf00f5093e2cb824e9faf14547eb4e35805602b41038e34a2ff1a141ba4ebd831e3af28bec5d30ce545e62e0866d053e06cc11f4fe9811e3fa2235c46b210145de02f8529070917662ec84729e530bf479451758b46097a7ccc5131f311696700823c8b4316942d0867288eb175433985a508e945ce28f81cca2df166c2cc86728a73079c29c516b857609346ec8f3505e52d6e5ad8180a2cf173c2e68508a2c715c428451619352091c55451518a5639423bac68b0c9115ae2b5877500053bb667d8d5104ea322221fc5d108e501be21f849280db0aec776400180de000403647558eaa12aa739c2cf1ce50f062a483c0a29f424c2995149a29214ea75fcd9d1d7e2f3a522ced1047e1624522514d8d1e13927c3cf870046015c11f482f905e20c473e506588c2419422c514983da451e28f8532a28713e4299514193ca0c8450e47ff8ffe20040114ebb864219f475d8f3ea27712fc32844e98d1e13a270bc515018a385a89cc51d073a14da898c4f70a8e329429a4fc783be3f1a4d3c9a70626244260cc55718310a8e2ea82a2a22b181c898510d859644ea7e3c50f1f8d43ee3478e8c896f181c25b50a18bba4432798c54d2141169e07c85a698170cd479843f987f242125feccd903a6327a4dacc0b136a0f641f083c717f92fce87d82d722292fb65f98bed07b20f845f44bed97da0f9c6984bf39a8e34dc1ed8bf2a26b366460f83cf1b7544b61e78d32a24b0f941eb8beca237411456a511585aa23ca888c00f002e01ea7e0c4810255377e05882349b1709044ac4a1f943e28942088a269823244c18989a8958715341dc49b5936a0f241ed8d8a936b30141e18c10936726d44d98417135d10368888ddf1f82103456140198022006403d5113982a36cc1e78d8e937325644dc824710c126e64dc8958a223377c7e08ad8a19710544eb4fc19bbe104c2038ae6994705ec24747558eaa1c6a244c08d091204aa4aad0cb12a9271e28a80391f81261e4c3898e9373091c434840910f5256665189b9082e271a4abc2d7120925564ab89590816255287cc68521f1440644c82d91321261e8808986937326fc20889b8a2070f841e38c0ca1ff019408650bba1762ad27d7c0851f5d39ee77a8fde996739ec3a84c7399661d446394efd9fbe145401c8efc97cf077c5f350fb91460b644e14e8f818a3a3a87bcfdf1dea420a655ccb9079a32aa86bc1d521ad3f660078fd8a1e716442da49b1935e26d420589b0a1df2eac64481d519992ade55b8ab2a1db246c18989aaa1cb2f1c65a81d519c116062c08e4907f9103e20789b89573102455c50d7809a38ca869cc31020a3222719c02b1c6606ba78ec1a31e39434601b8e06a19f144c85c4c198a1a142a10fc21f0436306410c821ea19b083401450cba1961054207895ca1972594203896c95771ac486888c08a4319b42908a0914892ade55b8aba911b062c0c3888ca0df045424d906ea18b145488150bb88222ac285cc21121fd42d61aa8353074d42be0fb80a10461036606c845ca13f07d408e833106151e7e24e879ea12307d4199822ea11719a40908e5b061941de0c581871129205e7408817149141b61ac801306a60084827c0eb08b11cbe397875c934b3c0c4d28ec8a02f3cbc2604cb1824632c27eec681215e41b27e7cc43191209cc67d4f5d871e3002736c54d07ee0ee26c4d09102de0bd2607c4b30c911e1e6078d890f0e0fa41f28d8a896312c4736479f8cfa0c5423e879f1f0906fe02981be982f19dc60b4f558dfa3c4a691c55f1f091b0e3618ec8865b348469583cd1a4509261968248828b037c0a24f53a2c2438262ec28518b93cee2a285729e47063c26e4f1d9cb6008a77fc689153d3bbe34091749dc312bc3244ebf871e36c274ecd8f1b963afc74e4ed59b1e372c75fc3cd1b653ade067845694b32f1c52c8d429d3b363c6e58cb50a1a440a468c4a711a139762028efe9cb719c4068911c824b04947774e53832a107c05e4e0b8d0e0d1a6eec039006a)))) (q (q (ReplayFast.packedGroup 6 0x1fa418987ce837f145c0df483f907e3d3c43951c3904e102441251c186aa0d5c20e83fca37f03ac74a51bd895e46b2312c1c104c115963128564a3770d5c1ac88411dce214a8dcc83b1e9e21ba8dbd1b710fa1a1444051b78cfe1a0443d51b58abe158440251b38a060d4c1ac85bf08ad46c624c885c9b6b0f346da51af803e14043348609040a08f28d6c35706b23fba8d5c1f50459469e2c4835506ae100a8d2c17b02ee058a8d1c5d113f5463608f848ca2d7409c3d480d51c09438687089bea14b37dc7954be1a14a2f8252ec32705e5254e179895314b932066a48cbb04f235d2613c9c1048a2612137c26f050e1592137c26f186609c4613426f84de0a2464050859e56421411f4edf83ea3b7a89fc63b0c5e19ca361c31b0d854386489914513893a860c4849b1d41139e253818909cd41de65683cf17b913a60ca84e8a0c715142a38672a05714547485021812a08fa61ecc65186209d461e4fb3850209e46be4fab867a08b27c4ce7d20c614227c2cf110322060405e809f1bf13e062e98f749ebf15148314f5587fe2252789cf2b13ea3c4a101c2031e6b160c11e4f139c0208ea72ac1f9045d236646c82c31ca93bde21980f911f93b7e19e82349db316dc2844e9180723e241b14e7f990e086c6a34e7b832a02f272ac2bb119d394e7958e00949f17442ee82e491b3293c16788d89beb0f6c01983609bdb17841744d6b8ba60ada684c4c108ff11fc22e4cf99962130261fc081012d159e27f8566887b350c1ec8d4e86fb0d541be80f908e210f42844c39a11e02b25abc3c3079a372a53ccd6f078635a24a8ca7912a12a0611a8089045d29e61e183cf182925466d983db181924de4e39083048639ea484d08f1f0d241e28a8fb283e300cc03f80970d461ab436e872103e213b41b049018c8215ca47ec5d108e123ee2bf913e91bf1a3c89148db8bba3bda2b3c1f91cfd0dc61b88566912b438474847c78aa2120c1df47a187ea45da3cfcfe91c9a0eea3ccc03d00ae07a403d478d87ea0e12312c275050e0a2c61c45658aca09cc1428d088acb31341368c3e89ab12a43d084d50aae1af47aa822e89ab044c18d814289631284540431987960f446cd42f392a624da0c9c207067501b618c8193120e09144608edd11be01b412fc311065d01b60c9890700da09144608edd11be1f1c3e4825f047a152c11f82471152071428481c111b607bc19782e31cf245ac1268b5719f21a342d1425f85e6241c0c9823f0632091c12288a91182070476e88db11be08d419782e31cf2097c0548951049a33e218cc193047e01b448382471152070446d830f047a07bc343824511823b7419b88df065e39e444a824d0e82044c79a82f085e7241c036819306321a3412382451152230476e823f05e608f218cc19300da180c483823f047a07bc18c84b10c96091c454824511823b7411288df017a0cbc0ca916a896345bc0bc918d1d310c660368603080a450c21089050b76064c11f890700da192c324830f048e125445481c123450bce0f788df22d60cba036c319112a0644036890511e60bcc2028413017e3a0447388c100f2090445442f391e624240368905234e13546b5867b06ea12c475e875b0eba159437e87771182064c11e81ef1dba237c2ff82f30c4a09ac19744d583260c9418a88c11dba237a258c06d120a35ac4848193047e08f475e84e70bfe237c0fa88c104823b7c4544319920e2424193806d120a129c0c9823d03de19ec12288c11dba46ac46f858b0d8501b6266890903261f243e38195047a07bc483806d048e091445488c11dba07dc47988df062a0c640548a79149101b6484867d061e064c11e81ef047e06543e487c7048e091445488c10386070476e81f7044a236c47988df1ca602dc2ff88fb00ea15fc18c8e55065e01b447e4319921222548108ec91bea0c620c9c4d5120a064c48481950cc61e320c9c9070326091c45441938962225483b81928963241c26a89050b1223ec04a88f30abe19a4331909f11be12c43cf4193920e162447d809511e6157c30a868703260c3c2c1866909523b644808799012608947258f5f04723b9c094830d038205a23ccc193061e241c2c488fb09aa241404a88f31db2240430a81950b0619a43e487c7016e01c403a91930f32237c0fa830d1e3a15cc8574799825a18548158193920e162447d86871bda242404a8193112a41dc1938f8111e612a476c89012006237c7af8f8501261e6437e8f1304593e064838ded234a24220c9c58911f6241c26a89051bda242404a8669213e237c8d288f30152064c3cfc79f120137b626a8905097219a433187c90f8e3e0432644d589aa3eac6f651ab83de07d44d288dea35307bc1794ded812a241c2c489051bda22541238817115137b62c488fb120e1044342818906ea1d6c3b386fd0e260254483866d065e091c18f8e0b1bda22a415c81c114e20ac40f781f50496237c08982f09f57241c12388a9012a24142c488fb08223eac11c81c1065e39e447988171dfe22527d5c905012a07dc7d591a712113eae2c4890523523fac47984a51f5612dc44a51a9892a1f243e38f8120e145ae48281b3038245ac46d51a7894623ca8b5c24d062235ac3448ded22d60d1c32c870d0dee0a6a8d2c55f11e5468e73c8ebca0af118484a845ca04324242548894a03f) (q (ReplayFast.packedGroup 6 0xc641ea8af3180202b40ae8d5b043a0d1440c80291a6646d465291af103d064e0b6835306aa360c1ab8d870206469c42783ef1b1e064c4298857084646f442c911d0abe366a0c9c10306a605b41ab8d8707561c520b6c16d020621340b681030042006c00f801303261ffc1228856832705b408184d90faa064c18985791081064e0c98761039e05b400f835300260d541ab84b08af315e40c987610c12140c01081f51d161896312823889b315e40b6810306ae12dc528885310aa1a240c7849709b21d6c3a5872708fa1c568d3884e8af305b40818859040e064c3b081cf0af20c844114579a0563252258cc951ac62ec46b48515009e38d43f2419382da040c18781932376210438a857901261ec43ea8779030e045424f83330286216435e867d09621d2c1e68d548af31c54081816d032621043b081cf06a60d5c3ec91350af22004199911d20562f822bcc501040e15e46f5419382da040c0c9884c872b0d5c1ac8cad08ee32f20c9c16d02060e543ea835306ae1ec43ec9135032641da3ecc3cb07ca30320c9c51502da040c1ca87d505d61d840e78e91097e064a3d8c35306b2055c0ae8458872b040c0b6884d025a0bac19c810302da469c42784cb0ec2073c1a98357040e1ec411e823910ae438c336857d0cc60704343840b012608ac4fd88391d3a214421185cb1d36125478283950d7a214c7c691bd10b11ec68d38103044a438a3b0c16d02061fac12388568ea332540ef8bb08e4f27c44204715820605b442646df87ce30320b6c6df06aa0d4c28090d502da1c5409f8727071e2e6c0df86d70d963f5c103821b0aee43f2393c715027e0d4c1aa90d50a2a05b41ab8da50ea21c9c0f68d390ec21f9a3a8c10321191c9e1a9835521aa1c541ac8dab027e05b40818503004213ec2fb8db10b221c9c13a8d0f04c20b7429b4715820613ec38a81e70a6d1c561a9835521aa14540b686df06ae1d441c781df1b4a34e438a876184fe0a04133827918a636c46878d63206e0be4175876119e51d461a9835521aa14540b6835717822eac0ee875104fe0a04133827917262f3c5d28bb1206e0be41758b9d0ec3082473481ac8ea30d4c1aa90d503ba1b7c38ac7e70382208236fc35506a6006c27d829321aa1d8436f81cd03ce1d445d546df86aa0d4c28182930042098486a8761174a14540b6810309f61b7c38a82750f622f3a3b0c35906aa0e3c6d58503052600841308d0f0b2e00b408184fb03be1d8436f872704ea36c43d8c5f70a651c9e28a8355020606bc84686d10bc217dc3b887268ec30d541c78293003613ec0e681e71a721d4615d82c30f6d1c9e2d98db08e2b0d545df813f1faa2e6a36fc3550dbe0e3c6878d39052a337236fcba517560a545cd46cd8dba07ca2f4c3ef1a85178e22e864508b10fc61ac83531b2e0d5c6c388230a06008441c82611a1a09d4139824d1b3a31448dd847708a636620b6c02d00722e6209fc6df03a21c9a081d0b5020610142808247048220642108a4910f621843ee8689094a04fc2b9816d153e20c20b6c1e3068a2f2c3238bb0827f42d41a98103048e090440c8a490fba2184210887b080a0d5c09f81e317722f041e68bcc827f1a2479187670e2642fc8838313110642444234103a16a040c09f816d07e244742f1855f084221fa1f8c103071642d41aa8353027e05b412283f10bc615742f48d831772013c5fb8c9e8bd30d541ab83cd178236940278fbc8bc7040c1c5835506a609145e68daf1b36013c01680690d3e1b3466085638a2a06b21f8c103071642d41aa83530f6204fc0b682450a020d5c2bb83f11b06361c5dc804f193e00ac034869d0dba1b5c3a88fff19e23364114822703ce1f941a28d3287e3158c85a8355027e05b41c58357195a2e6465383cb009e32fc32083f11985158e081838b048a40aa0b6c42110bd04fe08187b10a6242d420280210036007c0098685027e218c0b685630ebe1e2c2f482d90f75158e3428f2282db17042e389fb10b504fe08186850f6214c485a8405027e05b461d87610ef6178c2c685630abe22122b1c7b10a6204fc08190b5080a05b438a8563096621e22b1c16d18761d843bd86850bc616342b1881d0aae1d6c3a591a7212221ac23e88488bc715fc2f1471586ae36ec8d688790756178e8d3886a82db12542518497110a46b443c413f820642d42028357027e1e443b1816d226630ec86e8189092e1ebc3e584b70f8104fe2f185c113f6171c32c81030d0a0d4c85a840506b21fa42f385ad1d2a115c06e849518761d6c7ab874b0abe21cc25984bf10da1f6408a871507aa04fa3f4c5c113f6171c16888288fcb34ec5fc45e382061a142f487b10a6228da081c35506a61ec429890b5080a0e2c1ab886111021f948e0842110d246dc43d810310ee125c1d584d71782361c6d2875f009e1e2c1f885e282070d5c1ac8ee7108e040c3ee86c5896a4632081c35506a61ec485a8531084221ec8db91c110d222043f28861080a0e2c1ab818909ba1d7c3ae878b0d7e17a42f181031782361c6d2804f07e314447de4103822612941a983550fd2360c5dc83f10d8a040c3e247e9879e3c123f2c5c10b8e1ff23d8c7b110161f923e7c6670cbe17ea3d8d0b50f9e1ec416787e68f9f1fdc20291c108421fc43fa857f217e063c1878ec10aae08bc11a81f50152) (ReplayFast.packedGroup 6 0x6c03d81cf0a2a00e40d686d30e3e0d940f9c06706a60d5c0c983cb07ae02c46d940e18136019c1a9835506ae32fc6cc8dad1b76145401c838d1b9202c40c98c1f0102025c356872106c9026e033835306ae03840f9837101360ed46cc8dbb078602c46e443b5a31a019c281850109f602a4058880d1e82125c40843af94a220b204dc37103e6026c05487fa8633469c413409b86e207cc0ac80e101360d4c1ab83af050a0dcc6288c57079a318c3208318875f0dc40f9815d01c2019c05883ae86e30d4c1ab80e1020607cc280857306a60d5c25f819283e700841a9801306b20dc40f943ad86a60d5c4a891131b0e0f246004373850e0a14632437181c2019c1a9835906e211641b983ad01620ebc1da85bd0c8228dc4f5807905d20fc621e8d32876b140c1ab83590b7e13a42608ee706ed0ebe1a9835714f2356a1d6c50106a60d5c480810286ef29744a9437386b20d4c070837108b20d5c3228373223a040e7a581031b0e0f5460043738a0619142df806706ae0d6405884e906c31304773833c832744d43ec8d8707a63002070c09b00420d4c009835901c2064c1b08373209e217c2d687d7061e0d5c1ac864510ca13048cc8ee70bfe210a1b9c36103262134281835306b20dc422c84b921f616fa1b8c021002603aa1b0c19300420d4c009835903e703ac22e4193900a0cdc0c9885f03e60d761a983590976115a0f9c5031ee216fa0c9c805066e219419888430bfe0c3c0c781930b5a389c24a8499231a21720c9c825061e0d4c1ac819305723ad472041938a0600841a9835703260a041338d1d1b7e3674131908305d60be438b86cd19ed064e281802106a60d5c0f98d3304c6420c17582f90e2e1b740c941f399f609d46a841939a7a07cc67640e18136064c1a98d5b21061c8436a8fdf0e361dcc35987170d2a43140e7803906b20d546b180210036007c27d801306ba03846be828109b609d46938d051fca115c25f8cd10f76125425d886506ee40cc42f40e18a060d8443285bf1ee2217c070918d236235e2070c5ad025a0d646bb83571ad2125422984b51892217406280e108f20634713435d86a6356c7ef80210036007c00987d706ba35f483684531892037c3dd436186b235dc1ab8d6906a6356c30a8fd11af619046bc91ad1bc90d76010801309b603ac62441938326209418f87d686330a1413c8d111d2a310c176c5f720bd06a61a980131a1a412c62841938136006c1a9801306ae0bb40d48d8721061c8436a8fdf050e09b41428dbf1a26064c62b42ed80360d4c00983591b2e420c39086d51fbe0a1c13682851baa346462f81938f2a114c0c941a9813606a441281970a0600841a4835306aa0d5c1ac8279050e09b414282ed18a234446218c530a2a420c13182610e2e1c7c7738f4f05421a5442e885b186a109c28b8705075a1b1a176c4950a06008400d801f00260d541ac87bb097e114c25d88651a3a217c13090331e9e216a0d4d18d1bca006c1a980131b32420c39086d51fbe09b41428d1b18c21e540c9cb871009026e0c9880503260bb418c8c9506b232f41ab8cad06a6327c0108501002606a45ee808101361a8c35687230e420d840dcc4ed1f8a05b465f409b8372026c77c8c308353064c0d48c6f05da0c6464a8357195a0d4c64f85030452330429f87a50c2a187466185bf0bee0d14644431986a6327c0108013006600dc5ee8c3101d6051c0ac848d197e0e5442e42ed86a6327c0108013063206a4637819306aa329c1ac8cbd06ae32b41a98c9f003e14041a482ed044a1eac10291a71dce0be4404880d18fa0ebc1d6837085db0d5c6568bdd01020d4c64f819312860d7a0d4c19306aa329c1ac8cbd06ae32b41a98c9f0a0600841a4819b010a150c0d486e103e60bac1318c7d05da32541ae8371818e0d7c38b87230e721a4c1a783731f350d761a98c9f0042004c18cc033006e2f747148c3083530d5c6568543010a0d6465e8353193e140438f8699076a11dc65f835d02db14440b6419386ae32b41a98c9f00ce0f3c1e18bdd016232d20b6ccc30a1a24046604103879a1b7a033c103211a0d4c0b68c9f0632040c281802100ce34cc2fb82dd1b3a0fc413085131a1a09d4418824509b1019e1a9816d193e019c1a9816d1772314413f81050f6d019e0b68353068a356c0338c010042004c714406786a605b45dc802b0632073c0c983551b06013c1ab8d870432020404b86a50d561a7c3698067059e06a218cc35302da2ee418c81df193d0c663f781938962081c08184fb06aa0d4c0c98537039e05b45dc8d83009e0d646cb83571b0e0d242ae87ad0af243f418c853f07aa300405487dd030e1c546ad822521aa33c4015850f010a06b436586cf0dba1a4c3b981f3018e03141b84715863e20c22bcc55d0962040c1aa8353032642341ab816d1b0e44742bc90d51ab60d1469985f710620a1c6ce455d8962081c081835506a6064c84684fb0a6e0d5c0b68d870aba43f488e90d50af2356c1a28d330bee13642898d9c8af308ac3238c0107a636622aec4b1040e040c27d835506a6064c29b81cf02da2ee41ab8d8707aa157460084d91a660d146ad822521aa33c401590bc89b3073c1aa835302da2ee46c1804f03ce435466c802b0a2e3622258c10306aa0d4c0c9908d02da2d9c1ab8d87003e1404009857721fa))) (q (q (ReplayFast.packedGroup 6 0x1b94127825105260bac82c820519b20024678405386b202140b683630e2e1c843728052810b165c2c98dd480a7001c0d4819d0006081c033801f0a020d2427d835506ae0d647038dbf1baa36c4063824f04a20a4c1759059040a33ac67b800980a6021400440078352001c1a98359191234cc6a58d510a2a00e42cb85b31c0e1e1436a80e1039e05b214ac29503520cbc2de800706aa34e41ab8d3d0352019c00d801306d6073c03d91c1074a17a4413436b83520cbc8d18829000e0d646a58597018e32241a98d330a2a0d5469c8003040e007c28083492212241c365836d0a7a15d41074295835217dc19741a9800e000c28181a9034a09b40d3827304ea0c641b5829508a619141348c42852b0084009829518c90dae1b5836e86e30d4c1ab83591a66352c69e826b1a990dbe1a9917a86d7000c0d481a504da069c139827506320084009835901d6055c1b7836b043230721b7c013004203ac0ab800306ae0864606436b8026008407580030352069413681a704e609d418c815706a60dac10c8c0086d70d4c1ab80030352069413681a704e609d418c8013004203ac0ab819306ca1c5c39c90390432307a18cc35306ae0d646ad8d771afa35a46248453060b35e4135c3cb1c7640e20d4c24b00060d4c1ab8359193e32b465e81a9192a0ca419582711a2241f46618453197d06a60038c890042004c0d4826b198609dc618829582b603aa135c5030c8a09a62fb85be83530d6465e8357195a0d4c64f8003040e140465f839520721a5c22b8cc10c8615d2003c003040e007c280835306ae0d640d4800704d2099c6188c9f195a32f466180c70b2e114c65f8395079640e439f873b0dda1cac7558c6f040a0bac15d8252800f001c120800283730e9429b40e18a2a4422003c1b904d6000c003829500ce07a4405400786aa0d640038cbd01c2329a003c5150072001c884429586b231ac6738515049e13bc884426b800609143fb8295037206a4001820700ce0d64161834503d233ac6358ce719a2086c10c8e1719d22f948298c348373019c1a981b905260a5466c81e90a0d06e61a981b906b2365c1aa8d8300ce093c3738dfd037e33640f481f39016000a0dcc35303ba327a0d4c003048206a20d8c5110b26093c37687850b6506a60d4826b0fcd06be2e982b0835309ac033835306aa0d640e781a91b06365c0f48cd9052a0386070824e8353073c135859300ce14440d485b30efe1e1437286d5049e0a5488481e918d506a60e7806706aa0d646d58cbd007207a40d78ce70d960a5436b81be81c31b9c6fe81be81370e341f78df50e523f8201ac11d0609000e04d8035000603840b6806706aa07ac69c8bef071a38920b6c06700260e2c00d807a81c3000c04d838b00ce006c00980e103523222070c0350066000c04d838b00ce006c009835700f6073c0f585631a7a1b4c1e780811f49000e01a809b0716019c00d801306aa01ec0e780e10006329c28a80390ac61b4c355871f02da06c4604416d86aa019c0588da707860d92001c0670026026c1c5801b00f607a40e78035071a000c0dc8ce102da32d2001c00301c30d1407041b980ce026c1c5801b002602c403d81e9039e00d45ee8be502db14547f1400380ce004c04d838b003601ec0e780350006140401983cf0102025c35686ab0e421b4c2b1816d205d06c61e78c3e81c300d4001809b00ce0d541ab83591b7236946568d69071a145401c81dd1b6606b405886d30e3e06c41b2850106a60d5c07041b1807218543228dbf050239aa070c573020500d61a98c9f0006038401a8d9d036209cc2298c5083630d4c01a8d9d01c2327c001809b0362143c6cd845306a6065c1c580670036004c6ee8c5103721b2c8c08f8283730d641a98d97018e165c1ab8d8706aa360c00f850106921b9439c825106a20bac1b78693010a02046788c01045208120d8c35906a6365c07080c70b2e327c0cb83571b0e0d546c1809b069207cc6ee81b10d961ce47e9835106da0dbc0dc876883e70d4c01a8d9d08a6000a01ac35906a6365c0708c9f06ae361c1aa8d8301360e2c03383490a2609d401a8c5103e634cc18c81ab0f322ff218cc35906a6365c03386cb0dca093c14a879919b107ce1c580670036004c0d4c1eb00f503861a98c9f06b2365c1ab8d8706aa360c001809b069234340708d9d006a31440f982871ab6056c0d441f386a60d2404d83551b060d5c6c383591b2e327c68680e11b3a00d428981970006140c010826104c63d3c773882910560dbc21481f3180200c40408f0683e70d4c0108c510026056407540358b22144c0cb803509b6031436586d50e720d44216836d06de1b240dcc3b10d2503861a9800308a6314464f8ddd01360e2c03385030042006c009835506ae0d6413082631e9e3b9c070905f037209fc69982dd00f506e61a983551b0620a41b5831881c30d4c64f819706b2365c1ab8d8706aa360c001809b069219143208d5b1b360a14287853f105620a40d8842706da3d8a001c0e10136019c280835306aa0d5c1ac8003193e32b465e8ca703e60e3465a80b117ba00cc04080970d461ab4391872103724052001c0e101360e2c033802100360d4c009835706b201ec0e783711b0e365c23b845901d604b48c6880d0152064c6008f25000613b435187231f890dc603380130716) (ReplayFast.packedGroup 6 0x9ba1cac4050d510dc633f916886ab181c60740498d0601221a9c50506a908162828352832f04840cb406f824601ba044c08904090146263805086df19ec468436b8a0a253a1aec4f9101d0d662068ab686af1604200404985b201220a2c18b02890d562eb8a3a82130b3c08443538bae39621a4c185182d0ca61618f8a860b1a0c86c42cb9c9a42aa163c2d321d509a62828268858b0f5c6af41db83b631aa14aca1b10050a3e6c08c9704ea341a12fc7bd053909560ea8bb4802704a400941f39ca608e20cbc255061903d62c489f480f7147c0f4852680cf00dc28882c68043000c8a8401f864225a200dc2751f31004e0d181a10c260c32003c0030b723dfa001c007000500262888362800f09140cb85030042098400485e1000e019c009801f03d633ea009c197003e002414a883d00260a3c8e090fb10e21f1443d80f5031a043435b875f0d1226e426e40138036004c03d41978012065c16e81f2840b089479441978f8a0d541ac8f4f10e203cc0338063003e002400185d310623dd418e9121110501ee03d8066803f0c1400f81970f69007e03382d5059e007c03c87e6803f0c14009801b00f6097c00f8501040a0a460f48238851f468c004426b8cd2193212fc2c3059e208416a82cf0a061f9c5388a6303ea20bc12287fa84a7174c15a41a78d02135a0b6cde717e1042e333864c81df30946098d8d07aa301a029cd5d1ada357c1e58d7e801300244408009021621f402987c9031a03bc28180210a0213ec1228815048e1fe451b8ec5061e05b40fa86251d3d05b6004825f1091014e004835506ae10141fe886b0812218a004c00913f619b4033919b03d208fa004c0670012014c42d850106a60d5c00182070aee02c40814053801221c4085805310b6105c280835306ae000c6c78db3040e15dc5ab410b81de12e4010835300260d64528904e80a70024077835506b20dac4378f4f10761f0c16591b710f6069c02987db1c1a1f0c0c2835506b23d3c41d80f10215014e41d805310ea131c1b58503004220b41308c0b108a1804126865d0df64432085c2950219014e25991ac801300240858013004203ac1a983591d2a014c22c410b801203bc3db8a370216101425e882d06aa0d5c1fe91c2821703bc25f83af01e60d4c1ac8681031a3f7475c85ad0e89002651b800902161f0c010801b003e004c3dd816d226e000a0b6c41308121ee48e087be8217042c52880ee821741b400480ef0042006c00f8013097e12e425987af0f861eec3e0868100060ca48af400981de1854010801305a603cc0018207001212fc25c80eb0ef23a54085864501be0ca4624410b80ce018c0b687db075a1a0472e400980ce018c00182d306a60d6422b84590b5a002406e810b0d6a1bbc18e828e81df000c0778837110a1f2c169826b0a0616fc1a983590d060a440c5831d0fc20d1c828871101ba1d8c22f849509763a9c43f40ef860a140c2df8021002628dc16280ef065e1edc0c591570e221d8c129882d06ba46fa129cea70932451441586c50fa503be162867d146e0dbc28185bf01de1f2479f87110ec60a443ef82530d8a21f443c84991d4d0a46010835300260d64096810901d6201a129c35d0fbd03be0778197848a1f12077c5af0cfa0d241a983591e7e062c30b870d0e1213c432c85c30b8a172435b86f10dfa156c60c8ebb092a117c06e907f05220a3c0b780ef032e084c27a82f70dd2094a162c67d0a06140427d87fb0f6a2054162861686df0c8419287fa86db07bc125915886d70d541ac85c70b9246e218cc2d9220d0c161038002858b171c2e48466852b018c033426b86aa0d6407980f1107d06c68a9870083531afc78241a78afe469c43341a58d8241ba0cec3271e4e3c5c79f416d8fae12fc432414187563552063c187022a0502004c0070bc2092c2818009018e16fc0018207003e14043208c0b040a083a063c009000e1784125850308a6031c68885bf0c8a32541398c48818f002400385e100a7000c103850306a60d5c2df86410ef2040c4124009800e0024029906d0bc246cc1a9835914a2116415c85ad06aa0d6406e882d0f6e1a040c686bb1f6e20847a7882880a716b400385e10496000c10385030042007c280835300260d642df861508b20374075812d1816081402981a504da069c18c8e7102ae0832029c35306ae0d6464f8cad197a41f465f4009800e0024168800900a60d4c1ab8d871b320d646cb800720721cfc37682c5049d014e0018207003e14041ab835900a632b465e8cbf0796031c2cb8477085a1cfc39d86ed0e56094475582eb040a31ba029c00306a60d6422c816d042e014a0b6c003040e007c1a9801306ae3efc0c98824810b00e428a826a80a700e428a835706b235dc1828d6880130d4c6448d330a2a00e41b8400783520674001820700ce007c1a4835309f60d541ab8359052a001c0428009193e32b465e8ca71986031c28881b10b660a4c3bf905918d6145c3b4853d0a8631ba004c359052a021400381a9033a000c1038067003e14041a4835309f60d541ab80091b06361c6cb8d9d018e144c2d9877f0dca093c128829305d641641028cd919e2145c8234009800e019c28a803903d60d64042800703520674001820700ce007c280834906a613ec1aa835700a6360c6c38d971b3a031c2d9877f0f0a)) (q (ReplayFast.packedGroup 6 0x3cc63c90bf00c605c620280be813b02140998337013a133c1e28117059e1b9a099c133010a1254338866b0cca126c3664133861e0f1426684cf0266446c08b86c70d760f1426782d10d7e42fa099c30f022e02141e284cf066e027409982d1217e10147404117822e11dc26683c514da05fc553831102e2133c568849502f205f4269816516c2395c198411788ee13341e2817f154e29b4042904d099a0cdc56e8311099e2b4408b860103de0bdc37e88ef0e123cfa23bc3c5099a05fc5538a6d010a1254338866b0cca1b344b1818708ee12ac24d8ada89570c4426884cd1592171c16886831b8612ac3844477899a0f14536817f154e0c440b884cf15a21254335866509a62d843278477200a2d7a198c47716bd05fe042866b02fa427c0fa8f6d0d9905c626683c5203a0cc45538a6d09a22b240bf831102e22b6c2e3868309561c241a3866f831623ba255c4cd099e2b4430084d31582130c3b6857f15b105c680e83c5099a0cc45538a6d092a19ac0b88add076613341e2808514da40741988aa702e22b7424a86710cd6199424dc5bd0c92089c11e4171862213342678ad1022e18042688ac90ce2130c47780f303163cfc388870902e61bf40b84331810a19ac0be830906660cc4366417f878a05fc266866f05720acc54b82bb14d90ee62d685bd05a62b521b2d019111d0cae2268b7108ee2de2109c17f02f205f45ad41339eb22b8a042c13301ba0f1426686db010a0f14267849b0da5021609980dd078a133426780851cee084c36286890dce02741e2901101e6134c1958ac508223b4a195c18d06564142109c4cd048a2892042c6150d9e04cc1e28495099e134c3748085089a16f45948b6716f200e428a83650e3a1d5c255847716e2401c81483b91702084c5a04085892a0f1409986cf0dd2039c30a866b0cca133c26986490c9a40141058157066a1b248058263010a2c9c58f8b2120fa2c92042c6ed04ea2df45b4808516e91bb657f8b4f16962d1c69184770ea91ba6073866b0cca1154324864d17062ca410583350d92098c81d46db944a2b6453684cd11de062c2688ac901e61a1c18e90508d9f0f1436d4133878a12540bc817d0266058436786db925209144b242d3831a0b4c7ee46cf892a05f40bc813302c2133c1e286db09362c6436786c68db72c6424a817d02f204cc0b083c5099a258c36380df11dd1b361e284cd099e126456e8ad10942258a24cc6e112d212644b0413396320f1409986cd0db51b9e47a849911d91b8624d84a715ad02761e284cd099e027453946cda03a2e0459486cd16a21b7e1398b288db71b6c26784d320cd1b6e5bc83c5099e11dc369cad3048a288a367c0df11d91b3610d89e68d8f0f1426684cf20611b165118499145504ce26783c509a204cc36486c71cbe1b12363c6c716362c4413a8b128d9329bc12289e68d8f41a45aa827316591b1624a813308b51afe208896509362b4a105c4ff0aed04ce2bd8557099e1254268817902fa190c2bb816309ee13fc2a58fd91e861104732849502f205f40b184cf09a6395c1e2820b02662c545ae8b6b02723eb2099c49502f205f40b186bb07de04ca35dc3c5099a133c2698abf1582126c4ae4133963212540bc817d02c604cc1e284cd099e2b444b1847702722d82099cb79078a133c269847715a6258455f857f02663b02105c17d092a05e40b183c5162e2d7c59e8139041624a21e2c3c50d762dc21e2c4cd09a60f141e983cb0d7e108c5b28e11160d1afe1e58b67073e1afa35dd0070d751afe1e28b768d77133c2698e5717020fa458546b592e225ba357c4a31d790d4606283508bab175407c846e813b0274536849d14f51aae1458c368d5317442fd46a581e64142349c4a10d25017602e81808d4714ac21e469f8b7610d422b411d823a0cd480f4699993209dc63b4697882e3bfa2f5c42f1e5e12cc2f546818d023dd2349c1151c72441488346818b7a329427d90708cbb0ffc8bb43fb8a9214741cc8369001600341c28387077e0fec2a1855b0ce614cc34586ea8c4b086c1ec90c48c2f08640158ff71f8d17562368f090baa09822b6cf970355084e109850f0e361dcc2b686151f69183e5e68d9b0726372a2f4c4fd0a3e147403080228b8b021c47f45c3895a13940bb8f2e8b5f1b6c0df45978a3e067c1da41b98a3e07a40dc400380063e222c0c0031f0915e60018ed88ad3000c8b145678006159a2b1c003233d157600191968923000c248455b8006183a2a1c003231114f600191928a4f000c7c3451780063c52286c0031e21142600191668a0f000c78e4505800620d2092c0030249046e001811a8a07000c51e4501800628ca0b5c00302d513ee001908689eb000c6f744ef80063dfa26ec0031c7d136e0018e7c89b3000c71140558006015226bc0031dc5131e001877c897b000c73344b180063982246c0031ca111e60018df888d7000c6fd4467800637c2011c003004510f6001850884bf1c3438486f70dfa097a216ce01158608f2214cb8116ee2d9c5b8821b0b1615a2048d097012102f60018077121202f2213c0f3223d0ed60018e130aa6465a1d8c23704624332164c2830ee21abc164401b8b26006a1d7c3d507ce33521d6c34b1bea00cc75243ab88d63fc21b7c1a3033e35aa0c4c18906dd050624e81408137143404d426f861e) (ReplayFast.packedGroup 6 0x380a028c97709310016594832b083600141ed8117205a410c002c05108360cac05c84d300b200141c68b6c800b134c05c8059010a2dfc5948005088e0cac01c803b022e19c44838f5b0e2e1b940338b6b03a22ccc0cf805700f60a4c127807d1691019e3a9806716e101f6066836480cf106c19583c3165200e47ad83ef0e321cdc20d832b022e0592002c0051631014657d841b065602e408b84cf09a614540288b0d200a2c1402c83c3160644a41c683ef0e321cdc0b24051865600e428a808516fe001457c84471612106c08b84cd099e0f643b2902d0e3a08843b88b0108a6056c3528b0e800b0cac08b80052052401c3a986db165240b41118afd161900160028b8300a203141958383006e106c08b808516fe019c1ec83c316e61d3c367812d20ba3d6a033cb710656014401b838306be1c5c372869509a602e402c841b080a0d6c08b8b6d20922ce40cf807b0a3e0a4c1278b510b3e000c2148b2880a31b4c002c41b0656019c00283d907861b6c02882d280cf16b423b4005800a0cac2888383006e0d8c38b87230d2a134c05c80590956073c20d8117099e01f4028817f1692401416980c12092085459881a10a96147c21e858f21a2178474c4051865614441c1803706c61c743b887210d661c5c37284ab0172018c08b84cd09a2133c2c986b50186019c215825121a216d47e681850cee0144707818915d901f634a84d301720164255838308361344267824b1cbe05fc5b5900505a6412459b80570d8a2d640ee8b26800b0cac2888383006e0d8c38b872309a602e402c84d1099e01f404b80050336150404d80c10ea64022060c41b080a134426782d31f5e04cc1f783c481370cac2888383006e0d8c38e87710e2e1b94255834b022e164c35a80c320d643442da87690cee06dc3cd400580fa0cac2888383006e0d8c38e87710e421acc38b86e5022e021400285930d6a030c21582510b6a061453e4005812e0cac2888383006e0d8c38e87710e2e1c8c34a84d30172016420d8117042a40a4169853f013616d42798b6d07de0d3c002834c8137025c03e832b0706045c0428b7f0c3a1b1c109812d02ba03040724097865614441c1803706c61c743b887210d661c5c39c84ab0172018c08b80c50b2238748798e8f05920d4486881850c32383a03ec32b0a220e0c01b83630e421b547fc8097050a01f409786190262026a097c32b0a220e0c01b83630e3a1dc408b817d0b69026e26980b900b2106c1958b1d20520b4c04d8b2280fb06641958511070600dc1b1871d0ee21c8435987170dca12ac20d81170986164c35a80c320d610ac14b82510b6a06140da812f1d920eb403e870282630cac2888383006e0d8c39086b30e2e1ce438e84ab0172018c08b80c50b223874747835121a20b240988e0e850b025c1958511070600dc1b187170dca16b426980b900b2106c08b847716da026c35d807b0526426c1699029042b0a1459f4097865614441c1803706c61c84356807f042a025a36dc32b08360f6c1ec90070ea62c32369c08516fe2e0c2228b788d9f106c19583c307b2133c2698b2b200a2c9235dcb3520522cba255c4ab16510e0e195841b0172134426983828957106c19580b909a2134c255838387160e341c18b6c8957045c483832a883702e420d83a516ed11de19580dd06b6109422e441b899a134c830432b96ce3e5405c417989f214da0b2c937083502e60bc80bf017205941cf8b6682cb11dc57b8b29022e145486b9041009e059205cc47715ee2ca408b832b16da013c05c86bb16ce14540b2c1df1c6502e65bb847706562db40bc80b91c222d9c25584cf09a6395c0b28ab08957133c26983c320cd11de1c584ab06561aec23b8b6c8d9b045475046c99c360e9a363cb61203a2d1235dc1790e5a02da35ac5110d691a9681190f289570e2c19584ab16d90a1680e8b3a842702148128b7e822f1aec5a886c716320334142808516fe056c3648af71652084c35f8e2f08a22d9c35286c516da2ce425581d5022d1b2614286bb010a2dfc3638b51163203340ad83b88d8f1b1c5c1828b1651045e08b902a8d8f0a140428b7f0c8a084c35d82ed16a10a1659486c7010a2dfc2298b63050a2c62363cb8316c60a1c59446c583ce3ff224dc5f705d1084e24d82128d771b7c35d8b188d7f002c54446bb810a2dfc2298b2904ea2e0a24dc6bb093602142298b7e8d772e0c1408b288d6b09dc75646a589a2134c35241d983b23f22352c51d071119ae11a82310ccb07f419e4601859a0b3c45044ab95ee0e3c5b3449b965209fc58c447795ee0e445bb43c59cbe2daa1dcc03d01d50d9684780228663147c29b432b89a2134c1c040e5806e0394737835e85ef00c47cc417d8b22164c0be8b2685a713442678b4b1cbe2dba0bfc4d1099e2d4c72f8b7a82fb407458f40e181c2145477a912882cb0fbc5b8413396962d341f78b48822f410c585409d83161a92042c4cf078a045c0bf8365010a04cc335809d0cca1254327867102f205f40b28229047905fe24a83c5022e0274099866b0cca19342d6864f099e134c80284cd02f205f41d9817f0656058c35d86b50d8e1afc169904482ff134426784d3158e2afc5358ad308220ee2099c09d022e02141e2849502fa133c5c38498813b045c04283c502f2133c1878133066e4044344809d0dce))))) (q (q (q (ReplayFast.packedGroup 6 0x450438f473f8e7e27ca278c32109e11cae72d825c89a71cac4f643bb8c520302046c08d0775075e0eb84d28eaf2f2c0ef8cbe8677027c052802282fb0d0c0be833a8eab2eac0ef8c888ea70c9c85f474f85aa0b044574745924e0c7c4f240838626020a39fc3271245193e334864e8e77230c19388888e73287419389268e6f0c8418f89348e5727cc8a289228e530b5c16a88c08e4f2264161898083a707840e98b9a8e4742fc50b471f8d5e283a12bc25705bd176618e83251289125e24b84a51231128e25185d88e3711e401180b901aa0ada38cc53d23151c0e4e8849f12351766254891a8447088c2ec843c8dbf0b3416b832e8db744946a283db17e11b1606180d308b9184623584790c211a9666b83cd19bd1a668b680228c4b2fd41ea8de08c33226c16888a885e70c8c17946118a36177a15fc8f511ba0afc46b45a78bb60aca120c58300f9082636d8a7e8133176c15b405d840e16d46f582070b6a081c104805d0132169c362916d05d217dc2f886110cd2136c838833904820b7c12b85ab088e1332308c23d011204ba2d3d16d0322027c0a580a501720dfe23c82de86fb0dfc1be85a68beb10d426042e58c22183435142438312393a10dc073017d083e23c82e481330174103916d04121a641078191013e05740ab814b014a02e436f8479047e3cac75481f3047240848b2862505f243ec12082431b1617d473f821b0e5a0262121c8d90486268a107c61900ba081c7a1820f040e0824044870322da08fc810866d0cc6136c35285fa8e07147c11b81cd0a6a1aec1a146df8a3e10a41c1469980ba19c63a6860f866208fa2e2c5110a2a306466445238c5a0882142c1b70b7d09163478e9a842f2e347ae8c08820b0b4c2bb405d8c32017204ac0cf1c5d017602e8dea80e3041470b405da2da081c02e81e9047e02542c3858309b61574038405d8d3214c41048207042e06543478e9b22460574338912b048a0824103815d1e8614b429881ed00ba070402085c5050a111c29142178d3214c4708852d22da0824103860f0166108c7268f2b0b12085c0f381c30e0629142e8812d0dbd183e34c85311c2214b48b68209040e429c307912b0e3209160f385f704723aa42d0824505f2133238cd0a7040e017402090a91872080c331807c8e070174381912a8d33081c04a823f0382079c73c86988e2b0f2c6de46719c22082410387031d36448c7f8815d1e85017602e821b0ce1021604280c08e0b08dc0f64703a1aa086c87e46fb847e1bb633686630bf51ba628e85d88c1f183c87a46e78c1a0c32372cc9f071a329a36fc3430a2f027c28b46db9206037c4bc46d388f20b8a309c46b017109263098cc4842b037c124412b8d9e085409542fb8cce0bec15b46ad8c661ab2367c0b301711b1e451891301be266a13bcc8f18ea09dc61445f5991a17d46224131846e066c09846c58412081c1a146bb8d16066a2d0cfd91c5d090612085a08d6b244c4d289a88d6704cc0e645d582d21752266cc3d099a430466144318b56034c21881008d5b18fc06045db8bb6175c21e46a78aa20302352c5b70685183e10d860e8d33353c10d8c888beb09cc67e45ef8bde17d406045078a9610f2038c23f0cd219b4038807522da431c05784670a0e034c2d54245848a2982340c6310c7a0302255c4ab1ab5187630e8bb08cef36848514671979a19c46a746739c0226d2338c10518c518961038241184d18760828c488a1b1a2c3254383839a143423c80b8843b1a240a24155864a0c8c4ad414d82aa053405c420984120e0a10bc0b3042d0826104821d0c33081c2dacf5f0aed0e0e1048c94842f01041c185c50851082610d8217041235ea2d1c2370a3e165a12dc25b08791686122899e899f133c6ba45978a66164e284812c8b031a2c2fd42098412152c10385768acb18d40db453f836e10f2104c21704110a0e1418c9884130824677421d843a3302276c0cd0045122e2ad848a81a30344080421984a60ad428d85328103086429f84ed010114fe01886a70a7d02060408fc30a7d150606880b88a7f00c461f45238ba2282203ec55d00f913ce64481d11999137665a8dcd04ea345a269cc8703a2332a268c74d047d075e0eb81dd18d1133e1458c4681c70a2c6be40858ab60212017c02f01c63f9a266cc3d0516130e1398d1c897b0e4c0ef862489572ec41c78d6289330b0c16c8a9a833306647a1448f9c22463a23bc4191d8d05f60c8817c88eb159434c8c2a88571a34779442980b602e220dc02d07b61d621fdc40b145d0f162888eb2877b0aec6ec43b58a623fc2083c187059e041a1d6c3bd0776154424743838166059202ed0d317310016002805c86cb00142cb4351800a1a021a7c00507f50d2e00283b4865700148ba42d3800a418a164c005227d0a5e0028580850b00148934251800a2e42127c0051fe9088e0028474844300148a74215800a27a2109c0050b4106de002916e836b0014898419b800a45f20ccc00518a906260029092830300147f9417f800a168a0bec0051e79059600284dc81a700140694055800a0152099c0050a4504c600287a2825f0014652412d800a12f208bc0051c2503960028e02818700146ff40c1800a19ca05cc0050301026e0c3831323223a8a04bcbc3176e0f945c54085800a168485b407d8a1217ea033c005028e) (q (ReplayFast.packedGroup 6 0x1164069869883a3194c3cf87c7090d04c635383be80ef24043208fb480ab415c22e84ff076e1102019cf95006500e62a68551025e4672019d13900720834019872501b20ae489c80552222081429b821909f2147c133825304c1015601980d900aa152415c916d0a5616042b94033806644e401cc055085a3ce436f403380aa1524106805d03ae0e4c6a180551c86152474087250ae618548b685090bc2083416f85f707820e2c35180770b1e00e464e8bdb1976144401985b10f06002201cc5e100ba083401c8bff1b2a00c47cc801b0516342c8258c4e80731a2c30a85e100ba1454815803903a21c743b885b1183633941f281311ba10e4e10683931a850f0686f91110e9a1fd429b812f0782147c35d4393841a017402a854903ae13a489c82df1e12018c1c980550bee0b7c10681f3054213720ebc2e90a7614d474c8a351a62321c1c5851b03ae431436d82c90ae508367ca820d22720f7c216c80710090f7e02a842d041a0f7c89c85490ae6036427087f50802178c37644e18ffa138480243df87be2fb43758e430c8e08b43de8e008fff1bb451a47f58e9a44e4200420d8f7a08322f1c5b722da1a8a106c20d0fea1b7c02a420d8bc61ffc73d805500ba08348578a1e8fff44e48b69097085a01542a487ff0d461524802869b0ae51ffe02e87fe8feb437c3fa45818a1212c42c047f59fd60152216c055085a437c3de87ca885b3e543de82df05d21c941b7807700e6015470087cb003a0a5c1dc81f3085a08f41d885490f6e11fe23f84608f9738044fa823c8f7b44e479c47b78b7a15ca353c54d0d4d121e2438458841b38047f5820d0462287a397c9b3138210644df46fb8046096415b46df8f7e106a35dce1f056d103e20789c08d673ed42b94619881a1fd2300ca6714de104453642198a6e147c10c81d71329178e73d87fc87fb0b3c44c41318c5e191c1648131045a00a214aca7f081229da102c7b70c021ef206cc6df0ec2186202ace7b00a9033635d82de80ab3e5402a409183361aca02ac091136a0a5439280d9212e106c7408231046a07d419e90af046a16f402a82050ba63e0415b80cd004218cc81f8460840b01ec16f86fa819b174c35d83b1056d015606680550bc5024604884d10122036403980770a560ff411f4091a2da036402b8f5f00f6147c29b843d00ee1f2c11b80910e5e081412c85f706d51f2e28f8f5f22da03642c9857287fb151479d916522da08e426d81f70962008c066843887b745b40964055807a015482540d99f2a44e41fe8e9901b21f2c88940d9a2723a6402e82e917e60f6a066c0cd01b117d62fa845c8f9725644a887ca90231f04131480f8aa6153c2f742239d96088a406cde717d10ebe66d83af17c5202e20a840713912026345864c900b00a4402823c900f08c4402cf390ce5200e8528f388e9f307c09a8c608e4f00a411e46218e9e1c9a2b5c621027615aa400c4f70a6d1ffe74c83da8ffb23dc16a89588a4f437c88885268ff73cac21147f998b2305409a8d6e8fef194c21147f5a1762aca3f8c4f90a691fbe4d78247156901560c880548fd7091c56c47e9a30e14da3f3c1b50aed1f960b584008fc3136c11f47df92ca257420889628fbb259456c914515c1041631a81048fb725941938ae08fb3118422e84ad0881109e33682b6883701748588a2687a7106c2138ca107a62f5a213c3cb079e2f7a20dcbd919360f94657439394d229b421388ca82bf05dc0af4081879202020ecc3930835013602681d8800f45b40034003a2da000a3ebc05d17cd118e23190c88e6f0c7439b46e1894a1b8234fc4b30d3d0d7627f835c89df45b4277403980723d6a037c60b00dd1f5633f8f568fa7062c82841b58a8a06d2282c1a30a0900a602e80288e53228c167899a8dcb350c5f783c91a7913ce394910089a7134c693425b8242096a1ebc3d70dc90b9e173878107e313cc1f843db89e60f6a3e5cc9f03a2336225ac45d08c212d422040e181c2363a1c6c38d137d1f2645189c31376244c024899a842b061410a4271850e09c463f47c58f8a0b3c16688a48f8b233416a899c8f7b0b5446447bb83be2f1a262c2b3098a11e22d3c7bd0f750abe2d3819f055d1cbe048802287d70fac39783748f632ea40ef8c8687af1ec41eb83dd1a6d1f0e5f990e08f8308c417c82348f7f380411847bd85aa255a3ddc9d905b222923dccc87205634c23dbc60113311206260848108b91d9669c8bab009e1d922f1c3330f52178a3dac2cf11cd1ec66a38d3107c635123b2cd4f1a662eac6448d390a1e0e3c5fb43f187e21d923bfca4906790f7e36d877f07be2fa2109c21308e10afe15f88f28f5f32248158d3287b72fbc6998d4307b61d923d6ca4b05760b3c46a47aba17e26fa3d2cc8303be2e9a3d1c3cd1a7d1e666958d2507b2348212dd16d04b60c2a372cd531a6a0f646a246a58d4a338a35ac14513390e3635a89c484cf0e3465a82671a2d0e3637282671a1e0e34686479582421b3a3c2c911064e26da3bfc6db1a691df63be907b063e295a3bed07b12991de609084d68ee70f4c04b476d9ad235ec1e68d5a84e734446248c9504e6341212dc1fd04b60c223b4c46b08e11d966a18d391a6632241c690c48ec30b648ae475b816a02e23a2c7450e451c7e38f8a1689a71cdc269475980ae224c214471f943a) (ReplayFast.packedGroup 6 0xa3a091c42322da029c0508cf50a6614742018fa90246381428e81e7086e135c52082e2824705ec09185e88daf1a640f387fb01751b2e34c81e70c5e18ec35d80bb0442108c2c4812e8d331a640f386bb845208e234cc1e70d32089c11c469983ce14bc8b6856901760e6c29881cf045a45b45218061040e08fc0fb866d05c60a4c15b82590046009434c902b19b2360c7968bb88d3331ac6538f2d17310df61d3837d0595194e314863503120fa2310c94121f21df230fc1b3213112d636284b48c3740ac5514619832a02da2f7ce4d1fd2194a2f2c6870211178e6e087aa8bb706840e282370b250d661ac8619082e2ae2055c0a30156008a2d8ce2f0192032c36745af8622243a2d2ce4d22ee08e22c0c569091a16aa2bacfdb04e115ae7da809905c5156e1e08a868aa33dbc00d454d8c3e39aa12ac2a10b5507560ea8c91001232620eac2550012333c0ea8bac84ab09546694543a056363a2a0c417128109ae331826a8a4f125c381410b8cc2042a279c1330ad1131e83a80b8801300242888f368913062429a428fa2da1234326427188f20ada137c4c7101109b6136828e81af035c24441b5836a15ca136c271198e09b468f426181aa0982101c20304de32ec1448c2e89c3265c189890c8927156c24943c787b20f1c6ab44dd891a192a035c04f00d50c96191832482ab055439c44d391120b0c4924325864a225a267c9fd1165121e6ac8d67079a35ca23aca2d0f6a0cba205c475059e102a23ac32f05b22332205c2d112090f7e20583df07c61e8a231c0e7028e0014011440b9a6e354c1e58d4087fb191c76643e98b7610f21efcd3507a234ba0d7c1af0371094e12981b884271ba421e854304250f5e373822506110efe0ee81e3172d076e12484c08373076c0dc42679a664314644404b80960f5c3f4404b80960f5c133853b0a6e146c7b9853b0d1e113c74d426780ba099c02583d70a761a3c74d83df083e06543a68153083608f42d283bf178a002c4be842887bf012c274853a87af012c2108e63009506e60dc8994877f45cc11b85d307730d947b9439da05634821cac39d07290d2e0d0834a87471d541d181e30ea90d0664490f71a650b360158f98858f062421e41bf837e43ba15ac7810bb60ad2160c3cd1b75005600a80171f820012158c5db05610a2e35181d38a9e154c08b4065850e3492025c04b00ba13cc03281d311310196025805d09e601941c581d3132225fc4c6818d0a6a28d474c851d199a34e414582c71dde16ba145c4050802261a0e9ce9921dd012e02e804a83730b3c0dc404b84ce074c4c6889900ca263c295838b1756322402585ed0fc60a2c014812c851716b44c6897f0fc6264c190900d1a4e390485f898b0b7212544c383410921012e4bf8d510516144c14386850fa6012c5fb41d380ba074a0edc2cd05aa0b0446241d384ce1d520dfc1d303b5019629d805d00ca06fc4c6826712fe125464483b91aa20a1c72043b98e9a14dc2f685f3089e045c28e83bf0ec9019629d806500ba260c0dfc3b907ae14da032c0650bda17cc02e83b90a6e147c877851d0a3e25fc4c68899131e1a1420c8d431a9a2eac6448ccd1a720624015838f077e34cc6a7872d0a1e2fbc0d683e90d963c9436b85e5037d0f5e28f90ee874707745cc40658a76019437683a3077235446a687cf0eea353c30d85370a3e43bc02e89928783147429b43b980ba099a0edc1db17310e8e40085750a6e146c340439d9f66325413e8cc2872b322469382871aa10e0e06a826280cb0e0c708805d04ce05e440085770ca201941eb841a80cb099c5d5840501661c7c6938395115a01944bf4395a2da099439b80d504c2054c0e4833a84cf099c16683fc870714ec40085770ca201741c183951c7a059c2694395900215dc3288bef1912349c6a68d511a9e0bbc14384630ad50e0e31085370a3e290c12942e788c627ba14bc31106422ab2137c28718b9080e2678c9283a31e5c1ca8c051b3e0f84601415f85a615ca05ecaa3193d021e20b840b14e9007e00f893b064e29ca03bc26f08e9007e18f801e80e705ec0af40578826432a01dc41314fd006600c805700761d342934057a2da015c00c8073015e030c0434073817a006402b80af010e01cc2fb824f00f616e43f04073803200ec1ce8057014202bc03980bd040e02c41d185351d3201dc28d871b05cd02f600c80af0032015c1d186c5010f01cc26b4057803202bc8b6801903a2015c295855d00e600ec04382030159021e04f838302a5015e0e8815307460064058803b033e015c3628023017a021c87886ec83a3408400c80b122fe00ec02b807b052e00a461c4153805208fa0a5c153029602e205ac0d51e3d01562048a30806704142bd4019803200f401983a5207a3d1c88883b91ee21fea00ccf9500660154210801902f202d20dcc2bb1139015602a807b00660e943fd4055878245b401980550b7202d60dc87e080ab00cc89c83c103a202d412783a521be3c24376842300aa100a0e8c3df2222437c89c82df1e120f0401984230b120742216c80f0ab9074621181d1080617bc02a43df874a00ca0b6cde702da20341e58bea87833d1c01943bf85a618a42ba43939dbe08c210cc2cd0431099e45682d512fd086616a88ca833b04540ce420d9dee29a20ebcc8501ab03542a0407780ee))) (q (q (ReplayFast.packedGroup 6 0x38448a18ffb0a8e0e0417f84cd0006073c1ac8e4b04061c0a213ce89232a1302181c23f03ea19b433486e9056e33e413142ff814213348b680a705c611e4001822f03ce02cc38f86cf084e0c0c17f864b0cc215d2381ced501c10e0670881e702a606548a184cd22da079c001822f05c602fc05080a708f2439c0ca83808a8f384423043818d9e109c3ca82ff09ae236c1c08a40884f0e0c213823e899b1e0c05d85470a6210841cf87030f620b8c05d8405061e0ae426682a50e291ec63818783148605f2381c7830176151c1cf804703ce290c1cd80610a621c0c00186fb85c608fc2c090af0cda1bea3d5c029025d151e3c180bb03ce18643fd44cd899a01742a347158e2a11823d1c1e70ff51e0e3c1879783ce054a3c1c1e705f7089411c4197844a02a4171833d05f60c340cb81a309ad1cfe081873e8f030f446c347698ed2249a2f2cad90bca23ba3b9c8e5082e238a01dc773082a00ea3b9ca6d083229ba3b4c41912610b366498d75059a2eba3b2c04318711d5e0438dc88e73286420b8a16891f123c00147378e721cda39fc73f138e336486b8bb88e7f327c6358c7117311ce62098415147d1cde5128419144d1cbe15082608e4b10840ca900f000517562ea80d08c1b19a4044823c8bc71b7c21144b58bc625d4306414d88c2053423584b48e3f028405482e308f21204367471d803635e238dd00306ed1c5e374823e8e2b00a435647038006286a098c1310fed1ba633186690c950f565f081df07a90ebe1d78be10f3a0f52373ccab19390f565c783d48dc330444ac87aa80af015c397450d8c1214322e2cd0117420e3c68144fd89fa14da285c5c50a150f760cf805f00450b161ee82c48dbf29142f746dd92d625e2191c73706451b5e7ce8a868d3f01744c442e780ba0b9a242c3e30e290c8e191873e811b1214046469986ee1802349c003046103be30080ef050e2f82312c6610cce3c34229864a8c0318943d942958a262fda043c601010e0a52219cfbb0dd610ca310c09b1355015e02b89b287f7135c5214055943e0fec02a8a3e8c1b127c577448b89ae02da0fec1fd045d10ce245801a87ab2eec5db83d51711007600e84330ed1175678485d48bb307047954323864617622a3d0bf13d9076e0ed833c89472f3c5d2827517310efe1df87b084a315e4284825087a7151c08b4289874a07b2028c4a30512248200dc01b00a2258c4bd849d12e50a2625289da84fb14ac03e427987a60a2413e8279198d118e231817f04c90de61bc87e48bc725d44bc45a39a9a2fbc1f28d3289e716ec314863509e5103678c827a86b310341ac401b8dc2006a1ebc60d07ad16068b687e0863b0c745064567a2da159a276c1a309d9141e0d08506825702cc0954543833e168a1d5c3ab1f39148e31c852280cf05d4033453d80be07b226dc52f0879134613d904b04c9118e13d8df304c911061bd840081cf03a4073802282c724f449f8e451115047e0b18119023e110221bc1c121410dce0e08152862b136c11e4289992e0a046c0428394e60c5452a427b85120dcc13d8283185509ee13e827b186501960328c8104fa0a0464941bf9d3206fa032cc8100ca321a1edcc831dfa34821cec39d19050f4e6458d2886e709fc13c828118990a266a88d270512310a071c0e306e6443c618401b942a006a071cc4901c632521bec39f00050d7e2128692860f070c27a42e182161602137c26b1e75000e001825983d6006212bc1f708cd08ee29e849281c3038465a420f8a8632d20dac1e51e5501e603c80188303079400c400380060e2c0c080030716048c35d81b500060e2c09184d1000615c48b6852d0b260e2c88c41b580060e2c09181b483e32e94686838f1a1d07563468e9a836b0e2c67a823e832740d446d415f9c9a108a091c1e70661025e22b85e9088100266b08d65071e2ed2001c00900061a3404b815f0a6e1d3428d812282bf000c3468e8c82470b2474d4097812e08ac0018123097210da091c09704521a640f38cf50475025e30c8002804b053c2314009804a0ba40f3800880372b7424f8af08007006c00181b4804b17e42f8815e801345b4004401ba2da079c00180098ace15ca001ca490006002411582290246006c2fb826b04de08ea00dd16d014e028474c85350a76083c28e851b00c20e9c059871b05c1000e00482290246000c3a6823c800718ec3178009045645b4114812300060c1c0c482570ad1000e31d862f0c8245b405380a1045215c411e82390312000c336856f06fa02cc34f86c5025500266d09001024619c405d84051b42048c2b882070d9617dc2fc85f10a560f6c8b686a305be0754147822704720a840e48009001a0074075846080130c3c2c785e10c2a0ae407a8eaf07a60dac0128193012e40c4004801b18da2f5c6598c9a8037077c5d1801b17790026004835f0e2e1b7463981df170a07c45cf409784b2025c3b983cb17110f4e18782b90eae064a12cc1df07a5064e0c987aa83ab048c3658571017614ac2f883db22da1a8c2c78a4305be22442be839b0bee178420286150aae0ae424a86470c421b5c030823903e60adc0fb8259004600940ea85e28daf08dc11646cb9d3228d411f412383ce1a6436586d7045645b421b8533024614748b8806109ae17a436dc6290c6a08822f4ceb708c110de2fb85f90a5a) (ReplayFast.packedGroup 6 0xc4449d42ff86260c7c52a427f87ce284a0f0c05d03be2fda038c1e104fe01c216dc05d05b50b860f4801885b70e445fb42d38bfe0c6c27342c18582375a166c07914910b1e8b6868b0a5a1372148c03714910a0619b913a836f18dc31581b7058d09be171850305d1041632486050c06158a071c66d04d60414071423b803207940a9416982d23ddc79042198ca23ca43ba41fd87e6236a0c9c7350325043644481fd021a086411d410d847604342988926821b248c086892f025a24d433d89310832436c3b387131e7d04b6096823b9216091c498412d83fa04b410cc933021a24bc763875f0f160dcc1828924825b1a2c10c810d125e1a2401487d10a6214b43b4848d21b6066c3af89250dee03c48bc812c83fb07f4086c931021a091c485421f81e643fa086c18b043e24b4079802908ca08fc0e089270366249426985cb1ed21be43a386b921860434495806321cd087e11d821f1266237c3478e9b071617440a99177087e11b4222856f1ee508ee4938931048e1194485421f926219fc0148247121608fc0d981c10f36249210cc2cf124507f649781fd1251080e00c804a83fb105c49841d39dd206be00c80ba8357006405f406780ce1b3a0c7c3a10005058616a88f681c3086439440ad835e036201bc01900f201d41b4803680b3063c3374037840600dc0b08079084500de00c807903d607a40b081fd0406016401b80ad0a5a038411c85070b9a3dd47dc40e183e60d6410f81cf136a37340708cb505020fc2056c52d22da15740e98238806f00640fe81e9006e16e42c040378476080c00c81fd02c207a40f5803680cb01e41ac4037806e431c00c807505f602b201bd0c722da02bc00c85e1039e01e423380d31fb20d6410380c301aa019413781ab190e32746178c7b0a2200dc16d426f9a920d146ba41ab8a2606ac36887710b663e4c2c88d14847700640f48e8102a5080e00c81e91e5507ee1188a8103f60cf20fec1fd0031033e0678dda82c300640b081fd80f2450c0f4858082c3058400c81eb0a5a07f410181a10476152c28484b11ee508ee347841f00f2291c11d8dde84db0b0c1678a4c847706843478f7100fa12e4332420383fa00640f4820309fe1602101c1a10a5a07ac2848f7300520d2a0fec2910031066633e8626832f364c6c283d11b21058e1f18db482c300640f48f7d047d04c61ec83cd1b4503a65d58bef1a663bb469e83cf01d20e2c1c783871a7103a66998c890682271c10381cf0095038e331864e819f033c8ad8d9a808703a40b0804308b1033e1f283e3184102f628e839b0f190216256842f0b861394333914a809b0304152832a801302f405d8009009a021405e90a700822d0c0568531091d02f6004804d010a17c42fc8fa705a6000c2bb40858012021405d90a70082079c5a186bf209602f2042c009009a14c42fc85f10a5a079c067830322da38f402080b30b6202a404f8159028e1b3c235845700520212067c009019e427402680e306860ce430487aa81c7013400486bf1686033c2fc85f10a62079c11f866907f2038c30c8775096604c2071c009019e08c40fa877e819f055c2d840bd847e0dac2c0404d801201340f380bb1f4e02f40019165047d02f6026909d03ce054c0048b43009a02ec7d381e7057202f411a830f0462081c28580bb080a073c11f8f2b1e2607d4331866908460cf4324838b0c2a1cfc0678be120560eba067c495217e17942ca40bd8c320136004804d22da02f44499171019e038c2d08199013e039a071d16d008202a4001848f2096114422583990a5e09bc271840105c210cc1368756819f02f40048163017a079c004804d01c614bc02080a91c5e033c8b686bf209608bc729823b22e2224c17182b703fa1984333862506ee39d467c871c81c7002405480412096079c35f8207017a45c40e78e1105c60adc46d86610cda39d40714163a14e168205ed16d0012010405985b100ce02e404f86d280ef1cdc39c8a0e809b00240ab85b102ae1684112822b040e38bc06480cb0d7e38b418781cf05720b8c03b81e7032e0adc46d85c10cda3a5c228850b01c60e2c1078163094602f430d804d18d5058e4488623065d038e7ce86d708020d641074077832a39d4419865f141500260f380e30a6217c42fc800905a615dc24787250ff500260f38153099a45b407185f90a5a137429885e103ce08d4054822f1c22142c00487fb040e3cac0fa84ef06b20ddc2c782030599002607185311c22024c05485f90be20b742f084cd03ce065487384e5047e07d427780090cd21cac2d580150769002610381cf047e07d41bb872b00ee0024530893914ca297c529888d0d0e1352004c5c521aa00242b68f9281c7079c0a9838105fe02ec2028a43099a19dc11687250006152c1cf8cf50ae614cc28d851d0592116c23980e3084a0f5c0b1832e87af0f5c5e8874e87af31245fc81371af10e0617f84cd03ce0c0e11a815285ff0bfc0f386bb02a50bfe3cb84cd03ce1c5c266838105fe141411781e71ca60b8c8b883d7045e02a40f384610bea0c0a282c2ff07020f5c053916d0e3e11821ebc1e70e5a0e648b8806122e2029c8b686fa8703119417f41fd845e45b40fe850507ae10f217fce1103ce073c1c082ff0a8e224c8b881991e560d647f8805d0aeb2a1c107454787021e8a17fc1e71e56)) (q (ReplayFast.packedGroup 6 0xa3c1c582670aae0ebc52482d51dba11cc3ed83d100b215f487c4267861e0064133822e85ab292417f428f848a108c7268267949207d417f4245832a06ac21080890bc214ea10fc05d0eaa099a0b0cded011300dc044846f06d6106c52483fd051e0dd404980a70142058424a8245032a43ec3f7821f114605144cd421f830e0c9c8b6824711e20b54883870d0e221adc360821f02862b2c0888612848b058424a841b06ea024c044828f006e29241fe836b08de45b402c83d1098211ec2028245091208f476e81ef14fa4582122c037112602848b684f909fe05e42e6860b086a16e424985ab1c9603d440184410a01058620d8089051e00dc52483fd06d609141e8847b071a16244ac8161048e1f721c6c089006e106c524824508e60ff4147832706ea08f41c68225192e077c5d944898b12160c351835888f7061c23d8f02848b0914237437581120a3c01b841b14920ff41b584330c32101402c83d108e60dd423dc7670e260c9c070834688e70f441fe84a7051d0ff6239891287a31fac4df428f95c2091c4e2408988360a4423d89c10d0e0f4476e89a90112125448980e10d8e026a044c41b05220f4476e82ff047e147c11e81f908de0d94110847b13821a1c48980370d1645b414783fd0112181c36384330c3226f420286cd137d0f4623d841b0522244c237916d0b0e16242c1857901c2266c18f874d071643ec1d789bf12b20f44838447b88360a44237847308f61d3412388f114de037c2c1916d0b0e15e416a838b21f60ebc3f586e920e21a24199849501362aa223dc41b08de45b411e823f03f2147c2c94473848e25921c6c9c5003201744c28a49122626fc25389c10cf208f476e81ef13520e342c586c288df2b7c12389c288db037c18f876b1ce642fc0b78063080a1e9c50840f381e61a243b543cb8d1616f41dac5d10769058e0b18db70796373a22dced11dee0f72228c38f1859112628e83990a6d10ce01b80ba81030fb4040419981ea08f2018c3ef006104560fa823909b2070405380191b41031e0fa8a70818b07d411e8239038619a48d58779061500be25085fd022a061c388870b0d821c1c3bb80c702863b3c23d81991d0603142b0802e881f17dc67a43818036007c6b842f7881e26c206dc44901b504ee2c782f6826b04d4086413787021df209ac13518962f4c09d8c66826b04dc09c8135184504de5fd81371afd103e405840e8823104486e41338c8204ca0b1c3d902c50076007801c8857067c27943e58d1a0f92204d05f0ad506fe0e781be804b010401244018322145a1d5c00507550c968b68314852f0c9439d4283852e0a0a1fec5790ee90fe60ca842a87e716f43ba43f1832a12b48a643e7846a088411643e58c0e3b821e8c4951d790b2636e8417081225b20b5c20b0af605ac52d805484433fb401b8221032a08a405b422780120b7a110c0370442152c2bb8229017508862a585731fda089c11082c904d604cc87482c9806e06842a58221059200240f6851f012e165a1dac5fb006e0022164c54b03420ed434585930a12062428e852b0592181c5238fe908050ed600c83b505d206fa1dac2e91fda089c11081f501b20e547f682271a4e3fb414884e0844300dc110854b03423de431486351fda06242b485790fe21c142b242218a9615cc2fb86290c6a3fb4114800301760e7c11043af8ae20ebc1da80970bee16ec8b684db05d10ed61d783b500f21ccc0f684f3012d0ed636583af0ae21a2c8b6852b0a1212c42fd43af956a091c4d78291109615c401b84ef09f2450c2cb84b10b12438c52f822b014e0024268416b9c8605ac39e438588e211bc292838487432d0c27643899c22000a1b5c6870cfa2b821abcf2b0a523ce2018cfaf1c2a00c21a9ce4709210cde1cf8122863704bc0254309839e0062166c1590ca10ac674c919d05610b2e2fb82e2856f09c415b80a714850ad65228f3884470e2c03c839f00ba0e8c3d7410b80f203a600482e8812f04cc2da8097045608a4135823c812f16d403c809700060e7c05d40978b6a0b340998079021603a413580970cbe02ec6d0841d073e115c111869b0b524014184816d0635088e8b682138ad2147c11f4097826603a4135916d0b6a15c4147864d09f2181c03c80bb14860e7c109809681d3042c2da82cd0ae204cc03c86310c7a0ccc05d8a4303120e6c20e839f07fa17a422b8b430d7e03ac3d48feb0022088c074410b8b6a0b342b8813300f2042c31e83330176290c1cf83fd0bd2115c07587a900220abc13ec27d1cf1042e2da8571026601e48b6810b051e09f42978a430569042e099810b22da16d42b880790d1602ec521839f08ae0ad4297873120250ad674c82b484ab070474c41338b6a0cdc09982cb073e18ec8b6838b040e15c413e8e99039e0d043d741338c5e18ec099916d03ce12243f385f10ad2000c16f844304a90b2e2da86470c760cdc317813322da12cc25c80790ae215a413e8e991db602ec44991710452028474383531cf210341658357010e350a165c2a305950d0673c81c101b10cde03c833706821f9c03c804a868318bc31d834106d645b42b8827d09110dae03c8003073e0daa1c0c54105fd0dae35d80ba868301e419bc0091e9900c601882111f610cae238838886370bfc6934311885e12b47bb43039df63a2a17fc2ff1296) (ReplayFast.packedGroup 6 0x1b4017801d15362a4c0248a4c80db00bc00e8089020e03b403681f5047207044a38a9b149a0e5c10a8a9706222a52036c06d0112252c5558a8b220e070446d870d04961bc452a80df20b503b6083802f00da007404e809b06d60224076818b068e251c38481c111b61bf41b6823881db041c017806d003a03b2083c09b01e7064c53940ed8112441c38887090ec61bf476481ef1c9a08f411c866d0cc6161c0e08a9b06922a5c23285c3152a0d7c504406d81120ae421b8498805f007404d836b0112223c47888d711ea17640e0828311d208e403684cb0afe07bc0fa88dd0bfe3b2437e86ff0e121dbc88385c7057210dc475401d813a026c1b58089003a223c47888f511960aec3a0829b0e1a237437b81f51dba08e4336866303663da447580cb00da1724017829f11da03b479740cb800e0ed200ec0f10526027404d836b0112062c1618347003a1c3438486b70dee1bf407980cb03de07cc19e8007024a041c03182270819049652a8ec914e5048601b870481970224161809b06d6062c04e83470e1a1bdc0798fab0586026c1b5818b013a0d1c38686f7047202240e180f322da029c05084d70196393411e85831c96024c161836b03160d1c38686f7047206cc7b4866922da07cc19e8121032a02cc6588cf90702006c0a280868243039405c8c4908d6037c53440cb8586026c1b5818b013a0d1c38686f7047206cc7b4808901e60074065833d189207cc06f820c81e745b40fa8edd047219a40d981c30532092c18681250242135c6d0409d81120c3c06282fe803b0b0c0c5809b06d60d1c38687090f161bf400e823903de07d4182896715c63b24555401d858603c404d836b03160d1c38686f722f21adc044916d0366070c19482991ed2259c1258acd065e04f40838aab00c600740fa8edd09ae19a46d0830c8137026c149808901e60bfc30a81f3013a29bc46581870d0e09b41a3870d0dee07f40d983291ed20cbc1e58a6883fb0a4c465826d030e29bc34383470e121bf4386878b011203cc52a8239047e07bc11086631c6e29ac0fe8305065d07f604482d106a907ce14982ff111e25944a5893b031609b40788e0b049a1c3438486f70dfa0a6414e81b30cb246a411c409b811203cc17f809b0bb207041418239047e07cc8d081ef044219b40fe888f12ca259c4a5895d0316382c38887090ec61bf42088e3712c6258488a83e5095e45ac89e41fd8112026c0e0823903de0a0c8d085d901e60bfc30a809d14de0cbc4658a6714aa061c70587110e121d8c37e84111c6e29b41fc8a6a813702240798a8b128e235c04d8a4c832725a404ec1fd0326468404e808901e62aac46e828d1de22a9a146c68308d907f604e8089003e2ab40fa8239051a070454e4193813a064c0fe801f155a0a360fa82bb030e3b7411c8ae106d623d433481b31c16037c078870d0d6e1bdc083829900c6092c18681111b42024c50841fd8506022434582d101e60bfc55488dd030e0aec70580f10e1a1adc37b810722f2018c11385fa83270a0c0448a8b153a03ce19980c4813b064c146809d0506235c04dc09d0506022454c868701be09b404d849503aa2a5c07983cb1525027608991a105aa037c04e8a9b0d06284404986831ce611b40318619152d02768d082eb011217640e081fd01be0c5c1788adf159a1a1c04e42f181be061418b86830092370c04d8acb157a1c4424a87630822075456442d5830e468418b8113011245b446b806d0382370c38486fd047208fc0f781f70cda0bc412582b700ea09c209ec24d062e044c04481cf02790a361268317022602240e7829b027b061406f80f1057a04f414e865905ea3b5c380413d849a0c5c08986f90dea1b0437786ff027a41e414690cf05e10a6e1268317022623c40c382bb1c161c3438486f70dfa0bc417a81ef0cb208e40d9829a85a316dc2774193862e044c0c98ae305062a7415d824d11ea03c412f836b0e810a0e04482dd048b070405ace090169064e0c382eb067a0c5c044868305a20d1c38686f7048a2a740e088f501be01246248193159d09162f082eb05260934886824484cf0fa4328424f849e1e5c044424f861e022402e805905fe0314086831f13cd03168b680c4816b45b453881c1016a07dc11f84670e090166141824f04ce0a4402c8191011245b402e8a27116a28940a989f90d0a06cc0e182c305aa283c03c8585016e01542008ec314410b5607882c3032245b402e911708ee018c3af80b70dee10047b48a2084cf3dc41414257806e398a127c089032245b453881c1049e054c12b8266850702248b682d514a20dac1838a491d023c2c031807502361d6c076828314e207dc23c428394a20a0c8d08c7904890c1e044805d116a28a40a981b303821e6c4fc42d581120a440148a6300ba00a445a89f9144a28a430f823e857f07040f6428f86ce011a133c1ed0111091615f88ca82c30c1c11f408982c20064025828f080a02242f08bf3048a0f4413390be851f099c00c8161011217845f98a49051e0dd469282d5044234ac3d2858b13810b5604485e117e6099c00c824502c239343d282d486eb0a3c0d78019149202242f0824502c2089472681bf05ab2fcc370428f8032224c52480890bc22fcc12283d104ce07d47b684731c81099e00c830f0836099c16a88931e01099e2028019048a)))) (q (q (q (ReplayFast.packedGroup 6 0x12600c872702a645b401481e50636154c024907305ca0cc2024c019009607942f88029063617840a9851f1c9e1c9c2da916d00ba10cc84e8337011e03bc02482e5060207fc34f81f1148a37dc3d0845b1c32046c223804683e307c486a85511d7d01263938019213a16d40248e850c020072077c7270b6a0064014831b0be2054c84e8433066e023c02e851f1c9e1824742801d01de0f544bf408f80523ca417e808f067e1ab408d41e58032012c0a9851f1c9e03a20f0c2010671071e3dd8cb4837f1064899417f8bda1a9c29f40fd8ce60072076c2d705b222aa067c68b0b7a008404b8648818743a400ac037032a05fc0148195083e198c0c780a90186005427240c38052063c05080a7019e0654336803701da1bb48aa853b228628e40f681c30346030c24540ed8052063c05480cf032a00dc00480ed09fa05e407e81a3018638ba0d1c1950d8a1f620c7c19503c9033e28c86690cc600dc20780cf19ea1ccc12040fd887e290c07e818e82ff33d43a6817f0bee00220cbc3f7084505fe8a6844f0dd905d6029801c82cf0cf43e08342826b017411a8167026905ce724821482c70f8c1ec8cb6829b05fc408414b82c6065a090c21500390476699810588a234e2057cdeb015e2f745cc8c9f198207cc65340afa18a2ee46cd8d830a1e013c0f0407582e6138418f85ae809b167c0268609029901362cf81c7024204740ba80e300ea0414185822f009901d60a5811d032a038c0198079003201d4057904b00ba0f9c08680770ff1052e2cf81bf0296082c0d1880f04a104160d185f704860624171810507d2153c060420b8b3e071e34581bf99fe16020a6d0550b01052e08e817502ee1b3c09080e3006601741858233021a40dc026863707ad0136014804c8243167c0d1811f84420c5208ec59f0e5e160208cc2c90fbd038e2cf81a301c63e7c17c831481c700cc07185bd0c8a18e408c811d00960ccc3d4916b1c323a6c06c81bf0f92149c6a6411d8b7a0ba208cc59f09de00cc80d8a70820b0a9415581ec81c701e431686430c8a0fcc29140cf831214da038cdc71972351c62d8d9300e22f22063c0cf0039029627684c480cf1a2c082403382420a0c04f80b10152064403385bd0066051c061916d06760094214826f018d00ce03385bb0b7a00cc25f8283013e02940c8811d0706047c17182e901c602e40a5811922da3c3419d81c704e1038e03385bd023e0b8c141809f014a038a08fc1210506019c2dd84bf0b7a02a4058804b013e029405881910e6607b4396851f0a6609d41118e7908b23c2423c814b023d019e01984bf02420a0c04f80a50ca2052c03380b1044e038e8b6847880cf0a0c01984bf0ca20cd483880a900ce13fc14640678506048405880a900960a0c04f8033014a04840c8827f01621ccc396814c8067048452882210066025c0af403382420a0c054820b097e027c0528a510c8600cc72185bd22da038c25b872d05261844033429383223c3c05480330526177483242939c8600cc10591870bbe0b8c73c845908d2088c7a4428da0e608f2145c10300390a0e0c881e484ff055c166427780ba22fc014824714c6226210ac24b042909d628e8fca845345b427d822909ee146c7dd8275077508a627d853307a610f2046c2291fd902160428661011909d631a85728137152437587b70db5023632f809a800b0fd405e808d0846137c002426d844208f2127c0971c2106b602e81df0359092e24287811b3508561608d98837706e40dd80d8841b013c16d41fd87160e7c177821e83e7013c13f402f896600ba0f2c037016d06d601b8e11000607b4110851f0a6645b411e86ed0a8a15e479d41a1800608d20c9c0051fe1063e07c84d682e7091c4a0413d892a0752092c4012139048601b90a682371e1c00e4107847e048411c40ed806e002429d4015a2ee169411f908503ea005429040cb831a3bba063c1ed009502d613b80b50986319205ac2750d55027601e80792079026e797842f1945022611b836481070684145405983d22a1a024c2f30106043200ec049003a0164014808922da08fc11e81c503ca01b6216800880b30074014808914c6017400e88b513f203c4024802901120164513824f021a08fc11e81850586382c38687110dee1d8c8bc83b9144a11dc2988a0e8093017400e88b5005202245148a27047e06cc0e0910b13f100be2f78422803b00bc044801d00b245b45248e8100ea046c0c782e30eb642bc23c402f803a02240248f71005d012602c801c805f29240da8816803b026c00e80490506251c54e802f220e1c2437e806c805f0124141826d005d01b600e8049050602240368a8b1dba198c065801d00920a0c5268947005e026c1b58f450ed501b604d801d00920a0c54e8947005e0dac0448ec903de08f433180cb1e8a1dac5264049805e007404e809b06d601b402480c7030a044c05a8a9d15363d1454985ff063213242e387110e1205cc7c686fd1dd502d6017809b013a00740368049018e06141b58089038203b437e8709068e0ae405a40f385b2370a076c089038208e40f780490136027400e802f00da031c76480f2818f0dac044896512d2251c4b3895f0316176416c8dc30992171c4ae8f510e11012600e80890092252c0638946809301b4017808901da070411c81f515562a940248a5481db) (ReplayFast.packedGroup 6 0x27fa01ac0290092298c02e89e300ba00a40248a63140e08fc11e808d140a026c190809d0b5a281c457818b1f1e1c443b18a03006a14c40be846313ee1a3c23b8a00813b00d41b2817d1a59026e0f38048811b00dc014804914c60174457818b05b2026c6e1870d0f1602342f3409b809200a4531805d225e01740198a070642278a046c5ad00120012044ce79000902060898f1a80fb450c2df407b915a3b1c3b3871300fa00cc086855900f501f64618321077a01ee13b88ae80d32a345488417151d00c63b988e0804f22fc45a810f116d001600280371755001600e8063074601740138005013a32246998d4f097a350c1e68d3d006234e428e87a103da14da018cc89004e34cc28a8063074601742284005800a02340138d3300620e2c1c785a51a7100c60138d3300ba322403183a32055009e02e800500c601a439681cf0e66350c013838b073214c469c804f191207b45fb82950a1e35446a786b3085605aa013ce11000b01ec044805d19122fbc03183a300fa33b403f80271a8600bc699851508a242e40028d38804f018c03d8027011201fc29b81ed0e6601f467683a319122fbc0a98d33006234e41a79177010234f2018c07d19da32245f7808900f601fc03183a3041a00c42898d3d0136354203fc0ef03a5009e5f7807d19da01fc03183a300ba3224013851d0a3e2f540de8ccc80fb088403dcbef1a9e01f46a782ef1a663224287805d17de018c0ef8617043e12f42288d3d00f6350c69c853d0179022602e8c8917de018c02581cf03da02246a784330a1e185c0fe802f1a7a34cc3d08104811300745f78e430af634f43728213225900166998bef0b460f3c0028d3c80d302242028bab089234e4027807b191200ac1d1820d00d213ac287869d1a9e1a541a683ed07de34f47c880ba811300bc6a1407d805e07646a1407b975601ec03e8d430722112469c407d805e01ee1c58bab1a660e3c1e08d3880b7022429940358a3e016c01a81cd016a03dc0cf817705c2122a01ac0d5024a00d405a807d00b615bc0bb81c109de17341ae87cf086100d6091856f00f60b8401a851f0a660e2c09a407b816a016c0bb819f019203fc07c807b0915032605a82070ade016c28f816722e6073c277859b01a2045c06440d180b6059c0809173016a05dc27780d100f6081c01a856f0a3e08dc84584390b7214cc1c58a490239059e0b382550cc615bc28f819f0481059e0b381c10be63a620b3c2ad0182147c0cf853f0aa608f208ec33d06ee0f6a05ac0b502ce0474092c17703d214c480740b582ce04742b780b503d201f401a805b0382075c354868b00ba016c0bb819f017e10140d18125003a0c8c0ff41d782ee1b1408041a39ee617442e681a2823b059c0f481cf0ade02d40bb851f017e02dc02e85330e5a06241cd850b1756047464441678ade080a05ac0b51d3203560f4851f0a660e2c2b7803501aa04d61cc8bab191234e402787d681ab3a640e7851f0ade0174064c533013b0e2c3d7407d81aa02740bb807d008202da03ec0c900b615bc06a851f039a0aa404e804b09ea160c331819f0a3e073403e82b081ab07a406a8135073e45c209ac0d5039e15bc1c5805d0f5d03562b780d50416354206ac5ad00b605dc06a81650ade147c11e86ed0a6503560f48a42806b016c01a82a9026a07a42ea80d5073645c206ac0350ade05dc154805b01aa175412e81d70b4a0be41ca4035826a05dc0f48035016d02d601483650e4d00d62b78035016a03240b34035806a15bc0648fce806b15bc0cf805b006a02ac7178fce806b04d4105838b039e016c2b78177043211547158e2f02ca017401a839d00660c7210cc56f1f9d082e28f81230a65059e05a8e2b04c904d628f805b039a0aa42b78eed0a3e14d4091c0890b720c92042c14902a202e2033c4ad010900be017872d031d00be1cf802f0ce100fe3458354805f0e7c21180c30446048c10583690022002c01f872d0a5a00bc5248a431b4208c41a5813506a6019c7f48f491f3a0a8c335843c826b08c41f3803f1486108c52483690022002c22188fd0f9e0e1c2018e930aaa17342d5859302cd00be111839f0a5a108c061812304160da4008800b007e38f4396840506b6393405b8a431b4242741a58183026a125422188fd070e1b7c201802f076e0ea41a1807d00ba09ec33a82e713ce0fac4f6413586d200440068e3d06a6086400d834304f20b9c09a422382460e7c1114123873e048c29985190a7208fa091c39f0246030c09741238cd2048c11f4223807e4522105c39f06d2004410584fb04263de411e4213873e0da4008820b09f6084c1cf83690022082c7f6831484170e7c1b4801109f213fc8a18fb90186164a100c955082a101c5728ae911f21b64575418981de16d2066c0cd05d103be100837d01dd05b607b83fa81df15c4148838b075e01e420e820b044608ac318863d0c86290c1cf846108ae17a40c48b4301d603bc7f5801104fa05b2111c22322da15c4105839f0ca61182111d16d0416088c11485710ca6115a114c44d012d088e1108455049e08b2108c2630375082e0998201a2da08847dc831483ff27b435789f283e7233c2af88d283e322ac7b088a683cb08a42dd8fb883b30f8400e4031879200c20bfc5350be605fa0a9c07f0a2a08440ec40ef8e620aba047c31f1881)) (q (ReplayFast.packedGroup 6 0x349a047c08f012e023c8b685bb023d023e2bd826d1e7609b403c81891dca04cc2b8916d04d614641f4407d890e0f1c6b683c31abd0116022803d00a201f424e84a91232247444383f10abe062c00884f1121901f601e80511242277c455849f0d0e06144ea807d07e200442e380ed0c4604e440d403d892a023c04c813d0a4e012445281850c0e1fcc01e8571013a0ecc284822b0032368434d8350813b08842ab89d70d0e229400885a7013a04a405190ed068e1c34387878b0ef6027c02b865a813f01e420e8892813b38147b6809f21da252201ec8a5030a00fc00885a70a7602740518e051d5e027c70087491eda1c4c876803c8147275c34388a50252049c87683470e1a1d0c04f87cb1fdd02763f9841d0042027204fc425085e3d944e5409d9c9a06bc0fc822504cd0266047813d1235023e24a84a5092e181c443808f07e6004448e841705b2004444380cb122e17ac5278004811f155c443818d0c0e247420b808f071606fc04c83b3013a173c29b409d8e9a1a0204cc91d00220b643ea408f922224742ab87cd011e23ec48a408f883a008402485690b76025a03ec9d500ce273a020c25301b100ae0f38098804b00ac012916d028e010404f86cf0162002423c82ca805700948b68147008200ac1bf86ce804b053c12c8171004a02a4024402b81460122012d16d011e00ac012809d014600a2015c08f00ba00cc0f381cf02ae056403e85f7005501f603e802b8056112c2ba408f83ce055c0ac808f074e1154225802a811f0e2c02e81cf0732083a015c08f005502768b68147029e00948c18192811f373465a82871add00ae8728cb51ade2f1c6e48dcd1b8a00ac2a64089845e055c1184081862e020201fc5bd007d00562108014810b00ac0d6406d81c6417a01ec18b01e5008627c8378802301b44ec89dd0d0e012401e8195123e008400c80b70126021419989ad065e036400881131421021603689d9032a012400c80b7035600f448f832f01b20ba400885b1011d01b606c89dd008a247c197869713850116024803d80322922010c9e1123e19f401088a90032186400e809309520514197402193ba247c4f089d911520c9c3e184170ec21aba008c8a90dc6247a007c6bf00160e82006c1dd1729002e013804500da000c0368089004e011402082350462002c0a4815b02a2046c04e8e528017002c01380410725002e013804104620224007800b008a0044006868b0042066c11b80bc801f002c0368089004e00f402280410022003c0e0852f0ace000c042839307d20022042c02700da0114020800f01121a4c0e081a10006056c042409d854e02e2007c2e900d9002e0368089004e00f40228041000606840058393001e0b742918008801f02740208027008a01b40018089007a0044007800d0a7605e42e98811056d0276020802700160114036800307261a4c04480110762072c0e081f90b260ba2042ce53023501fe06c800480db01b404e867080db009c020807f004e010411880450112027404281f5046a01b40ad839301fa18fc31985890182175c79582ad01690216020803d148602b404480850566175c0138041046207d404e80b5801e08440024085813a009c0208231046e07d411a8089001e40d4154814d0fe21a2c0428392815b009c020823103ea027401e800f03fa02b481387ff047d027604e8089811202d401e82cb0011022604480b5007a009c0208531017e07d406140bf807a02d42988027008202fc061c2310176030c13640bf804e02d401e81ed013601047bd803d004e07b404d800b067902f6789828a816b0b7c0dc8004813b00f415f400b8022003400580e6813707e42ed408d83ce00242fb853305c63ac40268f6a80b7147c02d407b8bee14ea03bc6e91db901b60e8801c806b0d2c2fd4027809200a4531802705c600a40248a63006a009e0248531009200a4531802700da01ec02e8033099e01dc3a2407b9de2009a036c049005208fc0f3838b004e00cc0248029047e08f4136806d06ca0b1c0f0854280db01240148a63006b017455d8004804f009c024802914c60b8c014804914c6009c02e80350d62001201ac037004e0174461806d012600d446085c9117e00a411e81ef009208fc0e181b314c645b455d807b080222e47b486f30f120dc203dc8c3021a0a5c0c391070e1a1c4438486f70d821bf47b4829f1d9222e40b788b102863d9c25088bd062222ea036c0290092298c02e80b7213a02ec55d8195021a10143a988bc804f01b4013805d003a22f445f841700f5009e02e806d0d1e3dc41f89123021a0a5c013406d809200a411f81c5047a45b40468f7100da00dc0ca823f038a070c11e80b702ca1d941a581a280db08ec036408d809200a411f81c5047a45b401b806d006e0124014823f038608f48b6808d017e02dc0b283650a621cb4362846108ba0cec684848107563d22046c09b016600dc0c8807702ee012401a8029047e071411e8a6304da00bc024853100520d942f0805d011a3b447d185d1202e046a046cf49011a001475f8e93042e435415e813a813700dc0c880770176168452c408d899e05543914077809201742988076806b00a40248a6300ba00d46f188ae806b0174014804914c6280c0468a050d0e22bc1368035006604b434589e301be1d0418f8ef10b7a0d543888a01034a) (ReplayFast.packedGroup 6 0x2c20e8e0103b608ca005c009004e002c223800f08a62d0c00687c70b56005401284c10d7e011c0038a1b006e290c2118013076e006c15c85630375006e002800b16861afc00484530026003400a81970f8e04ba006c009088e00540238007004a00bc0064013806e03a400280a51cf100362608361003a3b9c34c4009800e011c01780c6800f009c00382251e6a009c0038225004a02a419e80b3005200bc00a8037001213040ed812900261b3c036835d04c100260138007044a0094054833d0012009c01b812900260924367806d02d100267248047005e0482003c02701520094023802f002a00cc003801f007e13040b94007803a00240118027001200cc023802f006e349c00680531c960fd420e84ab08ea001c102400d8066349c01780470eda45b401380b3005e00dc72583f5083a131c255806d0f5900260198027015202cc01480a1008e00bc004801b003a003482b832c801b00dc0068097005500360f1800c805709ec01380a9004a0054202889b119a234c015888b05a60314463401b8012009c0548025008e00bc00a801b007f009c05480250e35006e00f84c11c920d141ef4009a2da009c05480a1014e009401b822708f21b3c0048377022a0c0a004c027014e45b40508037044e11e436780a9016600a40128047005e005400484950036117c09480d702e9002601380a722da028401b822708f21b3c08880090572009c05480b30052312400a88910126101475e82091c161c443608143048e246a019c027008e3952012c0330b7a0094019c0270066018406c82b9048a00fa030c03305723e0401fc03303720ae473c868b0d5214c4023803f002a178a019c027008e0a040198005008e009c01b800901d201ac03a4033806600bc2028ebd092a11842f4800b01d500ce00e803300c200140238027006e03a4035803f044e00bc0818027005e00dc05986c5025645b4036c0fb02d9018603080dd005e11fc03080dd004e011c01780371fd239b40028009019a1184319822e80c30184002406b86661432030c047006e03a401f80090066009c030833300ed018600a877d007b00f44bc8aaf096a2bbc75186bd0dfa1d2c71b847d03de3934573403d8d0e091c48d803d0c410136023802f0515011e110808f002a057a00bc01701f20e1200ac18f008e108400a860e808f009c01b80470097008c00440478842011c0da8015006e384439981950096395428f80a7013e1b140b0404b844a08f2023c015047d010e18481c6806b091473c402b83e60072012c02301020e7c1d2839b0716008c01580250be617b429585310096023c1d180af0462040c8598034805700940158023074a14c4054804a80570e7c1d2839b0716008c01285310096081c01583a3008640ac5dc40438716012c103808f074600142d8902b1b36360c0358c5080570094047839f193e330400e83e3079a32fc6568f3101161f1c08b4025804600141a0802305120362011c023005617dc12c80430842009429786c88087008c015839f089e138a012c42121ce39d42718195074e45c4330844504360caa011c027005600948b683e7093607ac0f3802308aa01341cf839922e2224c03080db09ad008e01580430736101424d852f03ce07ac01283e7000608bc8b680230bee0ae42d6804d083a394c2d88273065e00742f3824b0f221e4c3c787630e261dec0d38a7f127e233453a867f030a15fc2c6855f1506123413784d71c16096c3be40438056126c0f381eb039e000c012822f040e0e2c011804d1126394c107801d042a01f42138136805717dc29c8f2b005600dc03d9171011900ae21185f71ff645b429985191d6206dc0ea4025804a009a014c00b01c900962fb82e903ce0bec00185f700460b8c12c82e903ce0094118801d1ca61e1c1119102804b286c036844f0c8a114c02385bf03f6166413840238bee000c04880230976126c0f581e7006609a42df905f0b32114c012815d0d220a3c142802904620b8c0fb8270804b008c2fb849b0066114c13481e709760b8c204869101f603dc0398285015600a2011c5f7004a00cc7da826900da0b8c174802b01f603dc011833b2111008e2fb802500660ba41348fb500da0b8c01581770b7e16740bd804301ee03ec011800306e607dc04440258bee45b417481e7006610246f48025234902462fb853300663ac2026c04d05d9020601b914880b3147c1c58059066214cc708809b046101661c580590b4a07e42a1405980b200dc1c5853b0d162a1c7688df700be32a432e80ff01220204051c60d01750206400853b0ca2020447e8fa10341020629d868b0d51019e08982cf030e0c7c078824d04be0d1c32a865703620202001c003006e019c0044003811e01240018389005e06ba04fc53f0be614ca033c08f03c900460088ef1015a247445389d70d1202d2008c0ad123a229c4ef867d0022275c25380b080230064056891d114e028c87380111382272418c86d90e2227343838067013d02b605680a3002102b605688a705b2267c1908f3f0e1a1c2c3c58777138201147a940b593820114058c109133d028e0518048815b00cc4ef40a3933e02b434780a2815b267c45389d70d120b3c00c846d14922472051c8a71ee23bc41f88e9b123a277c4e984950339027e0a089d2813b42b420b840a8133052c00e40978c3a))) (q (q (ReplayFast.packedGroup 5 0x29c00e841508260034795858906ae39341ff8f39056a268402f826d09ea07bc0fc82250f3e11ac38c9185150a398c0c18979155e0c4c0898e11058a027c0a180590d7a3ccc57a400d804e00740508001000e3a048b6800b06b2065473181ab08ce034c2748a5b002e0802005c0070016073c00c9171009206bc05380a10002398c1ac8f2b1c9a0ffc79c82b5100607e472483dd0bba10ec238400b801e009c0098221046a009c0008007001600340c08e6303ce015a006c0071e56095c006400b804e00040058f2b020e0bda005c00f004e0074009822122da002c00080071d0200540188057048a01a41618e110f32016c1bb82c7228d005600382568027009c003823d1c9a198c73a800c801f001c12b8027000e00347268225086500361ac80008017000476e89a103ea08e41ac8007032a39ec845875909ad0006003800b00c602ec0038cb50016077c00580630002001c103801d001a3b941128e111b1e14542288001000e169411e8e4d1b52204c098400d800e35bc006800b00c6012c1a28004801b001c000800b0152018c449800d1c22156a006c9a720021e12005c0370015000603c80010017001c5e340018026001c00e800d0002003c6c78079011e0e2c10383a700161b9c7aa85150f3a1a92005c013001a081c00580790716001c17480d9077e1ee2005c00d000e01e400983a70002002c007801501421f1c07a9171014e0e2c103812f077e1ee400d88950081006e003807922e203d4097837b09da06ea00ac00700f2224c00580a1011e02641d6916d004203d40bf8456801f002c0548094800300340058007003a004c6c7802d0142023c1c5800f0002008c6e983630e421b540428cb90dce058c01c90948003003c00680070026363c03c808f0716081c1df80151ba6000200ac00700f2167436480830649003e006800b000e007403c88930026023c00a83bf00e229640f88a5b001d000652c8000802b004c011845c801b073c00380131b1e0e2c103902b0019000600380011c621a846178cbb0e420f12009c207001a001c0478dcb000e010c1c5850f17ee013c1cc8da6801f011400381ab030600440548093110e07c445290011c42227c0d4875c801b001c65a400b80f2002605d8007800e00242f88005000e00242e985cd004e13bc0dc4009806e001c33680250cc20a140748005004e001c33080370cda009414280e9006a00dc003866d004a198414280e900fd001e013803714920024012802f002a002c0068007032e130424180c10d22045c23f4007800e0132006c02f008e001c1458027000e011c20e87be801700240038025004e011c00a800f001a) (ReplayFast.packedGroup 3 0x2e00a80010022005c02b800b0032125402289c5019e1b2a00cc0010022006420b801c8033005400480110126229448d86870d69005e30a80150032014400b4019802219e40048093002a006445286b51235006630a80110002105c00bc015000a0ae48704013800a008c085400fa2e2224c02e908100a9002e3f984170fd90016007800b000a004c07085312341004e00a8013000214c43e28417002200dc1d14013813a00060008026801f0e2c0064009806e0022006c0270002001c00680bb1cf601940d785d913423a04005801d082a104c550890312f22abc033803a801b009c00080071d0245b400580930142)) (q (ReplayFast.packedGroup 2 0xdc09f800505be0a840248003001600540008037060604dc3a84003800a0b7c0038037009200248b8836f044a224c18780a1002a024c00182b90002028c11e82391c9a06642c18587054207240438359023223dc18684d701be0cf42bc9071092a08740a2868715b200f403786a2801f000401b8007001d) (ReplayFast.packedGroup 1 0x1a004c87d8007006e02ec00081910152003a000c005006e012c00282e90016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25918 : (runProg 6 (evenMask 217) (s25918,get4 s25918 0) p25918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H4 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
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
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  intro h24 h32 h44 h72 h76 h82 h87 h88 h90 h96 h102 h106 h108 h114 h116 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u15 := Z724
  have u79 := Z725
  have u23 := (R u87 Z1129 87)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u71 := (R u87 (R u79 (R u72 Z334 72) 79) 87)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s25918 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4276,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u87 Z1064 87),Z5348,(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨(R Z2028 u71 71),(R (R Z6996 u44 44) u108 108),(R Z2028 u71 71),(R Z2028 u71 71)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u1 Z201 1),(R Z4724 u120 120),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1303,(R Z5582 u90 90),Z1303,Z1303⟩,⟨Z2328,(R Z7226 u82 82),Z2328,Z2328⟩,(R u63 Z3270 63)⟩,⟨⟨(R Z562 u76 76),(R Z5049 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1491,Z6060,Z1491,Z1491⟩,⟨(R u113 Z2535 113),Z7578,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3593⟩,⟨⟨(R (R u79 (R Z757 u71 71) 79) u95 95),Z5195,(R (R u79 (R Z757 u71 71) 79) u95 95),(R (R u79 (R Z757 u71 71) 79) u95 95)⟩,⟨Z1812,(R (R Z6684 u44 44) u108 108),Z1812,Z1812⟩,⟨(R u127 Z2846 127),Z7729,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4372 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1094,(R Z5384 u102 102),Z1094,Z1094⟩,⟨(R u72 Z2074 72),(R (R Z7029 u44 44) u108 108),(R u72 Z2074 72),(R u72 Z2074 72)⟩,Z3197⟩,⟨⟨(R u72 Z276 72),(R Z4927 u76 76),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1369,(R Z5647 u120 120),Z1369,Z1369⟩,⟨Z2358,(R Z7253 u82 82),Z2358,Z2358⟩,Z3359⟩,⟨⟨(R u79 Z656 79),Z5072,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u32 Z1513 32),(R Z6196 u82 82),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u113 Z2632 113),Z7633,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3641⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5233 u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1857,Z6807,Z1857,Z1857⟩,⟨(R u113 Z2952 113),Z7768,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4476,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u32 (R u24 Z1193 24) 32),Z5413,(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨Z2135,Z7107,Z2135,Z2135⟩,Z3220⟩,⟨⟨Z406,(R Z4950 u76 76),Z406,Z406⟩,⟨(R u32 Z1399 32),(R Z5792 u102 102),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2398 u102 102),(R (R (R Z7285 u44 44) u82 82) u108 108),(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3456⟩,⟨⟨Z694,(R (R Z5112 u90 90) u120 120),Z694,Z694⟩,⟨(R Z1551 u90 90),(R (R Z6332 u44 44) u108 108),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2707 49),Z7665,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3716⟩,⟨⟨(R u87 Z948 87),(R (R Z5282 u102 102) u120 120),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1923,(R (R Z6858 u44 44) u108 108),Z1923,Z1923⟩,⟨Z3018,Z7813,Z3018,Z3018⟩,(R Z4104 u76 76)⟩⟩,⟨⟨⟨(R Z139 u71 71),(R (R Z4612 u102 102) u120 120),(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R Z1285 u90 90),(R (R Z5548 u90 90) u120 120),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R (R u106 Z2188 106) u108 108),(R (R Z7163 u44 44) u108 108),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,(R u127 Z3249 127)⟩,⟨⟨(R Z481 u42 42),(R (R Z5012 u76 76) u102 102),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z5815 u102 102) u120 120),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R Z2501 u108 108),(R (R Z7378 u44 44) u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3524⟩,⟨⟨Z719,(R Z5160 u102 102),Z719,Z719⟩,⟨Z1735,Z6512,Z1735,Z1735⟩,⟨Z2768,Z7696,Z2768,Z2768⟩,Z3761⟩,⟨⟨Z984,Z5312,Z984,Z984⟩,⟨Z1940,(R Z6915 u82 82),Z1940,Z1940⟩,Z3071,Z4188⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4284,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1077 24),Z5353,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2032,(R (R Z7004 u44 44) u108 108),Z2032,Z2032⟩,(R u127 Z3154 127)⟩,⟨⟨(R u65 Z226 65),(R Z4905 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1307,(R Z5586 u90 90),Z1307,Z1307⟩,⟨Z2339,(R (R (R Z7233 u44 44) u82 82) u108 108),Z2339,Z2339⟩,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨(R Z588 u44 44),(R Z5056 u76 76),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1496 u95 95),Z6080,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R (R u113 Z2540 113) u114 114),Z7587,(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,Z3614⟩,⟨⟨(R u15 Z762 15),Z5202,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1817,Z6721,Z1817,Z1817⟩,⟨(R u127 (R u87 Z2852 87) 127),Z7744,(R u127 (R u87 Z2852 87) 127),(R u127 (R u87 Z2852 87) 127)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4400 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1112,(R Z5388 u102 102),Z1112,Z1112⟩,⟨Z2096,(R Z7041 u82 82),Z2096,Z2096⟩,Z3208⟩,⟨⟨(R u72 Z287 72),(R Z4935 u76 76),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1381,(R (R Z5677 u102 102) u120 120),Z1381,Z1381⟩,⟨Z2368,(R Z7264 u82 82),Z2368,Z2368⟩,Z3376⟩,⟨⟨(R u79 Z660 79),(R Z5079 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1517,(R (R (R Z6216 u44 44) u82 82) u108 108),Z1517,Z1517⟩,⟨(R u113 Z2636 113),Z7639,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3661⟩,⟨⟨Z885,(R Z5249 u102 102),Z885,Z885⟩,⟨Z1871,Z6822,Z1871,Z1871⟩,⟨(R u113 Z2958 113),Z7780,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4508,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 (R (R Z1205 u8 8) u23 23) 24),Z5417,(R u24 (R (R Z1205 u8 8) u23 23) 24),(R u24 (R (R Z1205 u8 8) u23 23) 24)⟩,⟨(R u106 Z2170 106),(R (R Z7123 u44 44) u108 108),(R u106 Z2170 106),(R u106 Z2170 106)⟩,Z3224⟩,⟨⟨(R u65 Z434 65),(R (R Z4969 u76 76) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1403,(R Z5803 u102 102),Z1403,Z1403⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7292 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3467⟩,⟨⟨Z703,(R Z5124 u120 120),Z703,Z703⟩,⟨Z1659,Z6416,Z1659,Z1659⟩,⟨(R u113 Z2732 113),Z7672,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3724⟩,⟨⟨(R u87 Z960 87),(R Z5289 u120 120),(R u87 Z960 87),(R u87 Z960 87)⟩,⟨Z1928,Z6867,Z1928,Z1928⟩,⟨(R u63 Z3025 63),(R (R Z7823 u44 44) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4116 u76 76)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4640 u120 120),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1291,(R (R Z5553 u90 90) u102 102),Z1291,Z1291⟩,⟨Z2229,(R Z7181 u82 82),Z2229,Z2229⟩,(R u127 Z3254 127)⟩,⟨⟨(R u106 Z503 106),(R (R Z5021 u76 76) u102 102),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z5835 u120 120),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R Z2505 u108 108),(R (R Z7390 u44 44) u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3559⟩,⟨⟨Z723,(R Z5164 u102 102),Z723,Z723⟩,⟨(R (R Z1761 u102 102) u114 114),Z6568,(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨Z2776,(R (R Z7707 u44 44) u108 108),Z2776,Z2776⟩,Z3765⟩,⟨⟨(R u116 Z1006 116),(R Z5332 u90 90),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z1944,Z6972,Z1944,Z1944⟩,(R (R Z3096 u44 44) u52 52),Z4208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4298,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1082,Z5374,Z1082,Z1082⟩,⟨Z2038,Z7014,Z2038,Z2038⟩,(R u127 Z3165 127)⟩,⟨⟨(R Z244 u71 71),(R Z4917 u76 76),(R Z244 u71 71),(R Z244 u71 71)⟩,⟨Z1314,(R Z5614 u120 120),Z1314,Z1314⟩,⟨Z2345,(R Z7238 u82 82),Z2345,Z2345⟩,(R (R Z3316 u96 96) u120 120)⟩,⟨⟨Z618,Z5063,Z618,Z618⟩,⟨(R u32 Z1501 32),(R Z6104 u82 82),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u49 Z2549 49),Z7604,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3618⟩,⟨⟨(R u79 (R u72 Z786 72) 79),Z5206,(R u79 (R u72 Z786 72) 79),(R u79 (R u72 Z786 72) 79)⟩,⟨Z1825,Z6730,Z1825,Z1825⟩,⟨(R u49 Z2920 49),Z7750,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4412 u90 90) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z5394 u120 120),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R u106 Z2112 106),(R (R (R Z7048 u44 44) u82 82) u108 108),(R u106 Z2112 106),(R u106 Z2112 106)⟩,Z3212⟩,⟨⟨(R u72 Z392 72),(R Z4940 u76 76),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R Z1389 u95 95),(R Z5753 u102 102),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2378,(R Z7270 u82 82),Z2378,Z2378⟩,Z3418⟩,⟨⟨Z682,(R Z5085 u120 120),Z682,Z682⟩,⟨Z1534,Z6244,Z1534,Z1534⟩,⟨(R u116 Z2693 116),Z7645,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3680⟩,⟨⟨Z889,Z5269,Z889,Z889⟩,⟨Z1891,(R (R Z6834 u44 44) u108 108),Z1891,Z1891⟩,⟨(R Z2986 u42 42),(R (R Z7790 u44 44) u108 108),(R Z2986 u42 42),(R Z2986 u42 42)⟩,(R Z4056 u76 76)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4568,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1260,(R Z5519 u90 90),Z1260,Z1260⟩,⟨(R u106 Z2180 106),(R (R Z7132 u44 44) u108 108),(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3228⟩,⟨⟨(R u65 Z446 65),(R (R Z4977 u76 76) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u32 Z1407 32),(R Z5807 u102 102),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7348 u44 44) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3493⟩,⟨⟨Z709,Z5136,Z709,Z709⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6432 u44 44) u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2743 113),(R (R Z7681 u44 44) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3739⟩,⟨⟨(R u24 Z971 24),Z5303,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1932,(R (R Z6896 u44 44) u108 108),Z1932,Z1932⟩,⟨(R u127 Z3050 127),Z7829,(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4126⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z4684 u120 120),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1295,(R (R Z5557 u90 90) u102 102),Z1295,Z1295⟩,⟨(R Z2238 u108 108),(R Z7200 u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u15 Z518 15),(R (R (R Z5026 u76 76) u102 102) u120 120),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1468 u31 31),Z5865,(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u49 Z2514 49),(R (R Z7448 u44 44) u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3566⟩,⟨⟨(R u15 Z732 15),Z5179,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1782,(R (R Z6612 u44 44) u108 108),Z1782,Z1782⟩,⟨Z2788,Z7714,Z2788,Z2788⟩,Z3774⟩,⟨⟨(R Z1046 u23 23),(R Z5338 u90 90),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z1990,Z6978,Z1990,Z1990⟩,(R u116 Z3106 116),Z4224⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4304 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1088 24),(R Z5379 u120 120),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2047,Z7020,Z2047,Z2047⟩,Z3188⟩,⟨⟨(R Z271 u8 8),(R Z4921 u76 76),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨(R Z1362 u31 31),(R (R Z5622 u102 102) u120 120),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2351,(R Z7247 u82 82),Z2351,Z2351⟩,Z3326⟩,⟨⟨(R u79 Z645 79),Z5068,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1507,(R (R Z6152 u44 44) u108 108),Z1507,Z1507⟩,⟨(R u116 (R u113 Z2621 113) 116),(R (R Z7618 u44 44) u108 108),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3633⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5225 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u116 Z1847 116),(R (R (R Z6759 u44 44) u82 82) u108 108),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u113 Z2940 113),(R (R Z7759 u44 44) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4432,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R u87 (R Z1176 u71 71) 87) u88 88) u95 95),(R Z5405 u120 120),(R (R (R u87 (R Z1176 u71 71) 87) u88 88) u95 95),(R (R (R u87 (R Z1176 u71 71) 87) u88 88) u95 95)⟩,⟨(R u106 Z2119 106),Z7096,(R u106 Z2119 106),(R u106 Z2119 106)⟩,Z3216⟩,⟨⟨(R u72 (R Z401 u71 71) 72),(R Z4946 u76 76),(R u72 (R Z401 u71 71) 72),(R u72 (R Z401 u71 71) 72)⟩,⟨Z1394,(R Z5765 u120 120),Z1394,Z1394⟩,⟨(R u106 Z2386 106),(R Z7276 u82 82),(R u106 Z2386 106),(R u106 Z2386 106)⟩,Z3437⟩,⟨⟨Z690,(R Z5105 u90 90),Z690,Z690⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z6276 u44 44) u108 108),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u116 (R Z2697 u114 114) 116),(R (R Z7655 u44 44) u108 108),(R u116 (R Z2697 u114 114) 116),(R u116 (R Z2697 u114 114) 116)⟩,Z3697⟩,⟨⟨(R Z938 u23 23),(R Z5277 u102 102),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R Z1918 u102 102),(R (R Z6843 u44 44) u108 108),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u106 Z2994 106),(R (R Z7803 u44 44) u108 108),(R u106 Z2994 106),(R u106 Z2994 106)⟩,(R Z4084 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4588,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1277,(R (R Z5529 u90 90) u120 120),Z1277,Z1277⟩,⟨(R (R u106 Z2184 106) u108 108),(R (R Z7153 u44 44) u108 108),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u65 Z452 65),(R (R Z4988 u76 76) u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u32 Z1413 32),(R (R Z5811 u102 102) u120 120),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R Z2477 u44 44),(R (R Z7357 u44 44) u108 108),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3500⟩,⟨⟨Z715,(R Z5154 u120 120),Z715,Z715⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6472,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2756,Z7690,Z2756,Z2756⟩,Z3756⟩,⟨⟨(R u24 Z976 24),Z5308,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1936,(R Z6909 u82 82),Z1936,Z1936⟩,(R u127 Z3061 127),Z4168⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4704,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1299,(R Z5564 u90 90),Z1299,Z1299⟩,⟨Z2312,(R Z7218 u82 82),Z2312,Z2312⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z551 79),(R (R Z5033 u76 76) u120 120),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1478,Z6032,Z1478,Z1478⟩,⟨(R u113 Z2531 113),Z7567,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3578⟩,⟨⟨(R u79 Z746 79),(R Z5187 u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1797,(R (R Z6656 u44 44) u108 108),Z1797,Z1797⟩,⟨(R (R Z2804 u102 102) u114 114),(R (R Z7723 u44 44) u108 108),(R (R Z2804 u102 102) u114 114),(R (R Z2804 u102 102) u114 114)⟩,Z3828⟩,⟨⟨(R u87 Z1053 87),(R Z5343 u102 102),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z2009,(R (R Z6987 u44 44) u108 108),Z2009,Z2009⟩,(R u116 Z3115 116),Z4248⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4278 u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u87 Z1065 87),(R Z5349 u120 120),(R u87 Z1065 87),(R u87 Z1065 87)⟩,⟨(R Z2029 u71 71),Z6997,(R Z2029 u71 71),(R Z2029 u71 71)⟩,(R u127 Z3151 127)⟩,⟨⟨(R u1 Z206 1),(R Z4728 u120 120),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1304,(R Z5583 u90 90),Z1304,Z1304⟩,⟨Z2329,(R Z7227 u82 82),Z2329,Z2329⟩,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z573,(R (R Z5051 u76 76) u120 120),Z573,Z573⟩,⟨Z1493,Z6068,Z1493,Z1493⟩,⟨(R u113 Z2537 113),Z7579,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3595⟩,⟨⟨Z758,Z5198,Z758,Z758⟩,⟨Z1813,(R (R Z6688 u44 44) u108 108),Z1813,Z1813⟩,⟨(R u127 (R u87 Z2847 87) 127),(R (R Z7736 u44 44) u108 108),(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4384 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1095,(R Z5385 u102 102),Z1095,Z1095⟩,⟨(R (R Z2077 u102 102) u120 120),Z7032,(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,Z3199⟩,⟨⟨Z281,(R (R Z4928 u76 76) u102 102),Z281,Z281⟩,⟨Z1370,(R Z5650 u120 120),Z1370,Z1370⟩,⟨Z2362,(R Z7255 u82 82),Z2362,Z2362⟩,Z3372⟩,⟨⟨(R u79 Z657 79),(R Z5074 u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u32 Z1514 32),(R Z6200 u82 82),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u113 Z2633 113),Z7635,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3642⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5244 u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u116 Z1860 116),Z6808,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u113 Z2953 113),Z7769,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4480 u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1195 24),Z5414,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R u106 Z2167 106),(R (R Z7113 u44 44) u108 108),(R u106 Z2167 106),(R u106 Z2167 106)⟩,Z3221⟩,⟨⟨(R u1 Z414 1),(R Z4951 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u32 Z1400 32),(R (R Z5793 u102 102) u120 120),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2401,(R (R (R Z7286 u44 44) u82 82) u108 108),Z2401,Z2401⟩,Z3458⟩,⟨⟨Z695,(R Z5113 u90 90),Z695,Z695⟩,⟨(R (R Z1552 u90 90) u96 96),Z6344,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u49 Z2719 49),(R (R Z7668 u44 44) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3719⟩,⟨⟨(R u87 Z949 87),(R Z5283 u102 102),(R u87 Z949 87),(R u87 Z949 87)⟩,⟨Z1925,Z6859,Z1925,Z1925⟩,⟨(R u63 Z3019 63),Z7817,(R u63 Z3019 63),(R u63 Z3019 63)⟩,(R Z4108 u76 76)⟩⟩,⟨⟨⟨Z141,(R Z4616 u102 102),Z141,Z141⟩,⟨(R Z1286 u90 90),(R Z5549 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2189,(R (R Z7165 u44 44) u108 108),Z2189,Z2189⟩,(R u127 Z3250 127)⟩,⟨⟨(R Z483 u42 42),(R Z5017 u76 76),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z5816 u102 102),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R Z2502 u108 108),Z7381,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3545⟩,⟨⟨Z720,(R Z5161 u102 102),Z720,Z720⟩,⟨(R Z1736 u42 42),(R (R Z6516 u44 44) u108 108),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2769,(R (R Z7700 u44 44) u108 108),Z2769,Z2769⟩,Z3762⟩,⟨⟨(R u24 Z987 24),(R Z5327 u90 90),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z1941,Z6922,Z1941,Z1941⟩,(R (R Z3092 u44 44) u52 52),Z4190⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4292,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1078 24),Z5361,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2033,Z7009,Z2033,Z2033⟩,(R u127 Z3162 127)⟩,⟨⟨(R u65 Z227 65),(R (R Z4907 u76 76) u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1308,(R Z5589 u102 102),Z1308,Z1308⟩,⟨Z2342,(R Z7234 u82 82),Z2342,Z2342⟩,(R u127 Z3291 127)⟩,⟨⟨(R Z589 u44 44),Z5057,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1497 u95 95),(R (R Z6084 u44 44) u108 108),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u49 Z2546 49),Z7590,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3615⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z5203,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1818,Z6723,Z1818,Z1818⟩,⟨(R u24 Z2875 24),Z7746,(R u24 Z2875 24),(R u24 Z2875 24)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4404 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1122,(R Z5389 u102 102),Z1122,Z1122⟩,⟨(R Z2107 u42 42),(R Z7042 u82 82),(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z3209⟩,⟨⟨Z290,(R Z4936 u76 76),Z290,Z290⟩,⟨Z1382,(R Z5678 u102 102),Z1382,Z1382⟩,⟨(R Z2373 u42 42),(R Z7265 u82 82),(R Z2373 u42 42),(R Z2373 u42 42)⟩,Z3378⟩,⟨⟨Z669,Z5080,Z669,Z669⟩,⟨Z1518,(R Z6228 u82 82),Z1518,Z1518⟩,⟨(R u116 Z2681 116),Z7641,(R u116 Z2681 116),(R u116 Z2681 116)⟩,Z3665⟩,⟨⟨Z886,Z5254,Z886,Z886⟩,⟨Z1873,(R (R Z6824 u44 44) u108 108),Z1873,Z1873⟩,⟨Z2961,(R (R Z7782 u44 44) u108 108),Z2961,Z2961⟩,Z3910⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4554 u102 102),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1235,(R Z5511 u90 90),Z1235,Z1235⟩,⟨(R u106 Z2171 106),Z7126,(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3225⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4970 u76 76) u90 90) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1404,(R (R Z5804 u102 102) u120 120),Z1404,Z1404⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7336,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3488⟩,⟨⟨Z705,(R Z5129 u102 102),Z705,Z705⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6420,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2733 113),(R (R Z7673 u44 44) u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3733⟩,⟨⟨(R u87 Z961 87),Z5299,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1929,(R (R Z6874 u44 44) u108 108),Z1929,Z1929⟩,⟨(R u63 Z3037 63),(R (R Z7825 u44 44) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4120 u76 76)⟩⟩,⟨⟨⟨Z165,Z4644,Z165,Z165⟩,⟨Z1292,(R (R Z5554 u90 90) u102 102),Z1292,Z1292⟩,⟨Z2230,(R (R (R Z7183 u44 44) u82 82) u108 108),Z2230,Z2230⟩,(R u127 Z3255 127)⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5023 u76 76) u102 102),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1447,(R Z5836 u120 120),Z1447,Z1447⟩,⟨(R u49 Z2509 49),(R (R Z7391 u44 44) u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3560⟩,⟨⟨(R u15 Z727 15),Z5168,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1770,Z6580,Z1770,Z1770⟩,⟨Z2777,Z7708,Z2777,Z2777⟩,Z3767⟩,⟨⟨(R u116 Z1016 116),(R Z5334 u90 90),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z1945,Z6974,Z1945,Z1945⟩,(R (R Z3097 u44 44) u52 52),Z4216⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4299,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1083,Z5376,Z1083,Z1083⟩,⟨Z2041,Z7015,Z2041,Z2041⟩,(R u127 Z3166 127)⟩,⟨⟨Z247,(R (R Z4918 u76 76) u120 120),Z247,Z247⟩,⟨Z1341,(R Z5619 u102 102),Z1341,Z1341⟩,⟨Z2347,(R Z7241 u82 82),Z2347,Z2347⟩,Z3317⟩,⟨⟨(R u15 Z621 15),(R Z5064 u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u32 Z1503 32),Z6120,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u49 Z2550 49),(R (R Z7607 u44 44) u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3619⟩,⟨⟨(R u79 Z788 79),Z5207,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1831,(R (R Z6743 u44 44) u108 108),Z1831,Z1831⟩,⟨(R u49 Z2921 49),Z7752,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4414 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1126 u88 88),Z5395,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u106 Z2113 106),(R Z7052 u82 82),(R u106 Z2113 106),(R u106 Z2113 106)⟩,Z3213⟩,⟨⟨(R u72 Z394 72),(R Z4942 u76 76),(R u72 Z394 72),(R u72 Z394 72)⟩,⟨(R Z1390 u95 95),(R Z5757 u102 102),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u106 Z2380 106),(R Z7271 u82 82),(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3420⟩,⟨⟨Z684,Z5086,Z684,Z684⟩,⟨Z1535,Z6260,Z1535,Z1535⟩,⟨(R (R u116 (R Z2694 u114 114) 116) u120 120),(R (R Z7647 u44 44) u108 108),(R (R u116 (R Z2694 u114 114) 116) u120 120),(R (R u116 (R Z2694 u114 114) 116) u120 120)⟩,Z3684⟩,⟨⟨Z917,Z5273,Z917,Z917⟩,⟨Z1894,Z6835,Z1894,Z1894⟩,⟨(R Z2989 u42 42),(R (R Z7798 u44 44) u108 108),(R Z2989 u42 42),(R Z2989 u42 42)⟩,(R Z4058 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4572,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1261,(R Z5522 u90 90),Z1261,Z1261⟩,⟨(R u106 Z2181 106),(R (R Z7140 u44 44) u108 108),(R u106 Z2181 106),(R u106 Z2181 106)⟩,Z3229⟩,⟨⟨(R u65 Z447 65),(R (R Z4978 u76 76) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1410,(R (R Z5808 u102 102) u120 120),Z1410,Z1410⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7352,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3495⟩,⟨⟨Z711,Z5137,Z711,Z711⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6444,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2744 113),Z7683,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3741⟩,⟨⟨Z972,(R Z5304 u120 120),Z972,Z972⟩,⟨Z1933,Z6899,Z1933,Z1933⟩,⟨(R u127 Z3051 127),Z7832,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4136 u90 90)⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4692,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1296,(R (R Z5558 u90 90) u102 102),Z1296,Z1296⟩,⟨(R Z2240 u108 108),(R Z7201 u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u127 (R Z3263 u95 95) 127)⟩,⟨⟨(R u15 Z519 15),(R (R Z5027 u76 76) u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1469 u31 31),(R Z5869 u120 120),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u49 Z2515 49),(R (R Z7456 u44 44) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3572⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z5183,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1783,Z6624,Z1783,Z1783⟩,⟨(R (R (R Z2800 u102 102) u114 114) u120 120),Z7716,(R (R (R Z2800 u102 102) u114 114) u120 120),(R (R (R Z2800 u102 102) u114 114) u120 120)⟩,Z3813⟩,⟨⟨Z1048,(R Z5339 u90 90),Z1048,Z1048⟩,⟨Z2002,Z6980,Z2002,Z2002⟩,(R u116 Z3108 116),Z4238⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4306,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1089 24),Z5380,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R Z2053 u8 8),Z7021,(R Z2053 u8 8),(R Z2053 u8 8)⟩,Z3194⟩,⟨⟨Z272,(R (R Z4923 u76 76) u90 90),Z272,Z272⟩,⟨(R Z1363 u31 31),(R Z5623 u102 102),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2352,(R Z7249 u82 82),Z2352,Z2352⟩,Z3327⟩,⟨⟨(R u79 Z646 79),Z5069,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1510,Z6168,Z1510,Z1510⟩,⟨(R u116 (R u113 Z2622 113) 116),(R (R Z7623 u44 44) u108 108),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3635⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5226 u90 90) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u116 Z1850 116),(R (R Z6774 u44 44) u108 108),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u113 Z2943 113),(R (R Z7761 u44 44) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4456,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),Z5406,(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨Z2122,Z7098,Z2122,Z2122⟩,Z3217⟩,⟨⟨(R (R u72 (R Z402 u71 71) 72) u88 88),(R Z4947 u76 76),(R (R u72 (R Z402 u71 71) 72) u88 88),(R (R u72 (R Z402 u71 71) 72) u88 88)⟩,⟨(R u32 Z1395 32),(R Z5783 u120 120),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u106 Z2387 106),(R Z7277 u82 82),(R u106 Z2387 106),(R u106 Z2387 106)⟩,Z3439⟩,⟨⟨Z691,(R (R Z5106 u90 90) u102 102),Z691,Z691⟩,⟨(R (R Z1548 u90 90) u96 96),Z6300,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R (R u116 (R Z2699 u114 114) 116) u120 120),Z7659,(R (R u116 (R Z2699 u114 114) 116) u120 120),(R (R u116 (R Z2699 u114 114) 116) u120 120)⟩,Z3701⟩,⟨⟨(R Z939 u23 23),(R Z5279 u102 102),(R Z939 u23 23),(R Z939 u23 23)⟩,⟨(R Z1919 u102 102),Z6846,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u106 Z2997 106),(R (R Z7808 u44 44) u108 108),(R u106 Z2997 106),(R u106 Z2997 106)⟩,(R (R Z4086 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4600 u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1280,(R Z5530 u90 90),Z1280,Z1280⟩,⟨(R (R u106 Z2185 106) u108 108),Z7156,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,(R u63 Z3241 63)⟩,⟨⟨Z455,(R Z4989 u76 76),Z455,Z455⟩,⟨Z1414,(R Z5812 u102 102),Z1414,Z1414⟩,⟨Z2478,Z7360,Z2478,Z2478⟩,Z3505⟩,⟨⟨Z716,Z5156,Z716,Z716⟩,⟨Z1712,(R (R Z6476 u44 44) u108 108),Z1712,Z1712⟩,⟨Z2762,(R (R Z7692 u44 44) u108 108),Z2762,Z2762⟩,Z3758⟩,⟨⟨Z978,Z5309,Z978,Z978⟩,⟨Z1937,(R Z6910 u82 82),Z1937,Z1937⟩,(R u127 Z3062 127),Z4176⟩⟩,⟨⟨⟨(R Z191 u76 76),(R Z4712 u120 120),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1300,(R Z5577 u90 90),Z1300,Z1300⟩,⟨Z2318,(R Z7220 u82 82),Z2318,Z2318⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z555 79),(R Z5034 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1480,(R Z6036 u82 82),Z1480,Z1480⟩,⟨(R u113 Z2532 113),(R (R Z7573 u44 44) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3579⟩,⟨⟨(R u79 Z747 79),Z5189,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1798,Z6668,Z1798,Z1798⟩,⟨(R (R (R Z2805 u102 102) u114 114) u120 120),(R (R Z7725 u44 44) u108 108),(R (R (R Z2805 u102 102) u114 114) u120 120),(R (R (R Z2805 u102 102) u114 114) u120 120)⟩,Z3829⟩,⟨⟨Z1057,Z5344,Z1057,Z1057⟩,⟨Z2015,Z6990,Z2015,Z2015⟩,(R Z3120 u108 108),(R Z4260 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4280 u102 102),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1074,Z5350,Z1074,Z1074⟩,⟨Z2030,Z6999,Z2030,Z2030⟩,(R u127 Z3152 127)⟩,⟨⟨(R u1 Z213 1),Z4732,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1305,(R (R Z5584 u90 90) u120 120),Z1305,Z1305⟩,⟨Z2330,(R Z7229 u82 82),Z2330,Z2330⟩,(R u63 Z3272 63)⟩,⟨⟨Z579,(R Z5052 u76 76),Z579,Z579⟩,⟨(R Z1494 u95 95),Z6072,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u113 Z2538 113),(R (R Z7583 u44 44) u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3596⟩,⟨⟨(R u15 Z759 15),(R Z5199 u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1814,(R Z6714 u82 82),Z1814,Z1814⟩,⟨(R u127 Z2849 127),Z7741,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3849⟩⟩,⟨⟨⟨Z35,(R (R Z4388 u90 90) u102 102),Z35,Z35⟩,⟨Z1110,(R Z5386 u102 102),Z1110,Z1110⟩,⟨Z2083,Z7036,Z2083,Z2083⟩,Z3200⟩,⟨⟨(R u72 Z284 72),(R Z4933 u76 76),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1371,(R Z5674 u102 102),Z1371,Z1371⟩,⟨Z2363,(R Z7256 u82 82),Z2363,Z2363⟩,Z3373⟩,⟨⟨(R u79 Z658 79),Z5075,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u32 Z1515 32),(R Z6204 u82 82),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u113 Z2634 113),Z7636,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3649⟩,⟨⟨Z881,Z5245,Z881,Z881⟩,⟨(R u116 Z1863 116),(R (R Z6813 u44 44) u108 108),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u113 Z2955 113),(R (R Z7771 u44 44) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4500,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u32 (R u24 Z1197 24) 32),(R Z5415 u120 120),(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨(R u106 Z2168 106),Z7116,(R u106 Z2168 106),(R u106 Z2168 106)⟩,Z3222⟩,⟨⟨(R u1 Z415 1),(R (R Z4966 u76 76) u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u32 Z1401 32),(R Z5795 u102 102),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7288 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3460⟩,⟨⟨Z697,(R Z5114 u90 90),Z697,Z697⟩,⟨(R u32 (R u24 Z1617 24) 32),Z6408,(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨(R u113 Z2727 113),Z7669,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3721⟩,⟨⟨(R u87 Z950 87),(R Z5284 u102 102),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z1926,Z6861,Z1926,Z1926⟩,⟨(R u63 Z3023 63),(R (R Z7818 u44 44) u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩,(R (R Z4112 u76 76) u120 120)⟩⟩,⟨⟨⟨Z161,(R Z4620 u102 102),Z161,Z161⟩,⟨Z1289,(R Z5550 u90 90),Z1289,Z1289⟩,⟨(R Z2212 u44 44),(R (R Z7166 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u127 Z3251 127)⟩,⟨⟨(R Z484 u42 42),(R (R Z5018 u76 76) u120 120),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5825 u120 120),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R Z2503 u108 108),Z7382,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3553⟩,⟨⟨Z721,(R (R Z5162 u102 102) u120 120),Z721,Z721⟩,⟨(R Z1737 u42 42),Z6544,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2773,Z7704,Z2773,Z2773⟩,Z3763⟩,⟨⟨Z1004,(R Z5330 u90 90),Z1004,Z1004⟩,⟨Z1942,(R (R Z6927 u44 44) u108 108),Z1942,Z1942⟩,(R Z3094 u44 44),Z4192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4296,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1079 24),Z5362,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2035,(R (R Z7011 u44 44) u108 108),Z2035,Z2035⟩,(R u127 Z3163 127)⟩,⟨⟨(R u65 Z238 65),(R Z4911 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1309,(R Z5608 u102 102),Z1309,Z1309⟩,⟨Z2343,(R Z7236 u82 82),Z2343,Z2343⟩,(R u127 Z3293 127)⟩,⟨⟨(R Z590 u44 44),(R Z5059 u90 90),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1499 u95 95),Z6096,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2547 49),(R (R Z7592 u44 44) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3616⟩,⟨⟨(R u15 Z765 15),Z5204,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1819,(R (R Z6726 u44 44) u108 108),Z1819,Z1819⟩,⟨(R Z2880 u52 52),Z7747,(R Z2880 u52 52),(R Z2880 u52 52)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4408 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1123 u82 82) u88 88),Z5391,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R Z2108 u42 42),(R Z7044 u82 82),(R Z2108 u42 42),(R Z2108 u42 42)⟩,Z3210⟩,⟨⟨(R Z298 u102 102),(R (R Z4938 u76 76) u90 90),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1387,(R Z5679 u102 102),Z1387,Z1387⟩,⟨(R u106 Z2375 106),(R (R (R Z7267 u44 44) u82 82) u108 108),(R u106 Z2375 106),(R u106 Z2375 106)⟩,Z3380⟩,⟨⟨Z671,Z5082,Z671,Z671⟩,⟨Z1519,(R Z6232 u82 82),Z1519,Z1519⟩,⟨(R u116 Z2682 116),Z7642,(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3668⟩,⟨⟨Z887,Z5256,Z887,Z887⟩,⟨Z1885,Z6829,Z1885,Z1885⟩,⟨Z2965,(R (R Z7787 u44 44) u108 108),Z2965,Z2965⟩,(R Z3962 u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4556 u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1236,(R (R Z5512 u90 90) u102 102),Z1236,Z1236⟩,⟨(R u106 Z2172 106),Z7127,(R u106 Z2172 106),(R u106 Z2172 106)⟩,Z3226⟩,⟨⟨(R u65 Z440 65),(R (R Z4975 u76 76) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u32 Z1405 32),(R Z5805 u102 102),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7338 u44 44) u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3489⟩,⟨⟨Z706,Z5134,Z706,Z706⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6424,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2738 113),(R (R Z7678 u44 44) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3735⟩,⟨⟨Z967,(R Z5300 u120 120),Z967,Z967⟩,⟨Z1930,(R (R Z6876 u44 44) u108 108),Z1930,Z1930⟩,⟨(R u127 Z3045 127),(R (R Z7826 u44 44) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4122⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4676,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1293,(R (R Z5555 u90 90) u102 102),Z1293,Z1293⟩,⟨(R Z2236 u108 108),(R Z7192 u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u127 Z3257 127)⟩,⟨⟨Z512,(R (R Z5024 u76 76) u102 102),Z512,Z512⟩,⟨Z1452,Z5853,Z1452,Z1452⟩,⟨(R u49 Z2510 49),(R (R Z7429 u44 44) u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3561⟩,⟨⟨(R u15 Z728 15),(R Z5169 u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1773,(R (R Z6584 u44 44) u108 108),Z1773,Z1773⟩,⟨Z2778,Z7710,Z2778,Z2778⟩,Z3771⟩,⟨⟨(R (R Z1017 u82 82) u88 88),(R Z5336 u90 90),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z1977,Z6975,Z1977,Z1977⟩,(R u116 Z3099 116),(R Z4218 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4300,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1086,Z5377,Z1086,Z1086⟩,⟨Z2042,(R (R Z7017 u44 44) u108 108),Z2042,Z2042⟩,Z3177⟩,⟨⟨Z267,(R Z4919 u76 76),Z267,Z267⟩,⟨Z1343,(R Z5620 u102 102),Z1343,Z1343⟩,⟨Z2348,(R (R (R Z7243 u44 44) u82 82) u108 108),Z2348,Z2348⟩,Z3318⟩,⟨⟨(R u15 Z622 15),Z5065,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u32 Z1504 32),Z6136,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u49 Z2551 49),Z7612,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3620⟩,⟨⟨(R u79 (R u72 Z793 72) 79),(R Z5222 u90 90),(R u79 (R u72 Z793 72) 79),(R u79 (R u72 Z793 72) 79)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z6753 u82 82),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u49 Z2930 49),Z7753,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4416 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1128 u82 82) u88 88),Z5403,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R u106 Z2115 106),(R (R Z7063 u44 44) u108 108),(R u106 Z2115 106),(R u106 Z2115 106)⟩,Z3214⟩,⟨⟨(R u72 Z397 72),(R (R Z4943 u76 76) u102 102),(R u72 Z397 72),(R u72 Z397 72)⟩,⟨(R Z1392 u95 95),(R (R Z5758 u102 102) u120 120),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u106 Z2381 106),(R (R (R Z7273 u44 44) u82 82) u108 108),(R u106 Z2381 106),(R u106 Z2381 106)⟩,Z3433⟩,⟨⟨Z688,Z5087,Z688,Z688⟩,⟨Z1536,Z6264,Z1536,Z1536⟩,⟨(R (R u116 (R Z2695 u114 114) 116) u120 120),Z7648,(R (R u116 (R Z2695 u114 114) 116) u120 120),(R (R u116 (R Z2695 u114 114) 116) u120 120)⟩,Z3686⟩,⟨⟨Z925,(R Z5274 u120 120),Z925,Z925⟩,⟨Z1896,Z6838,Z1896,Z1896⟩,⟨(R Z2990 u42 42),Z7799,(R Z2990 u42 42),(R Z2990 u42 42)⟩,(R Z4060 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4576,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1273,(R (R Z5523 u90 90) u102 102),Z1273,Z1273⟩,⟨(R u106 Z2182 106),Z7144,(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u63 Z3232 63)⟩,⟨⟨(R u65 Z449 65),(R Z4981 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u32 Z1411 32),(R Z5809 u102 102),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨Z2454,Z7354,Z2454,Z2454⟩,Z3496⟩,⟨⟨Z712,(R Z5148 u102 102),Z712,Z712⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6448,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2745 113),Z7684,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3745⟩,⟨⟨Z973,Z5306,Z973,Z973⟩,⟨Z1934,(R Z6902 u82 82),Z1934,Z1934⟩,⟨(R u127 Z3056 127),(R (R Z7836 u44 44) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4152⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4696,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1297,(R Z5562 u90 90),Z1297,Z1297⟩,⟨Z2241,(R Z7215 u82 82),Z2241,Z2241⟩,Z3264⟩,⟨⟨(R u15 Z531 15),(R (R Z5028 u76 76) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1470 u31 31),(R Z5870 u120 120),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u49 Z2524 49),(R (R Z7481 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3574⟩,⟨⟨(R u79 Z742 79),(R Z5184 u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1788,Z6628,Z1788,Z1788⟩,⟨(R (R Z2801 u114 114) u120 120),Z7717,(R (R Z2801 u114 114) u120 120),(R (R Z2801 u114 114) u120 120)⟩,Z3817⟩,⟨⟨(R u87 Z1051 87),Z5340,(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z2004,Z6982,Z2004,Z2004⟩,Z3110,Z4240⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4308,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1091 24),Z5381,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R u72 Z2063 72),(R (R Z7022 u44 44) u108 108),(R u72 Z2063 72),(R u72 Z2063 72)⟩,Z3195⟩,⟨⟨(R Z273 u8 8),(R Z4924 u76 76),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R Z1364 u31 31),(R Z5624 u102 102),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2356,(R Z7250 u82 82),Z2356,Z2356⟩,Z3351⟩,⟨⟨(R u79 Z647 79),(R Z5070 u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u32 Z1511 32),(R Z6176 u82 82),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u116 (R u113 Z2623 113) 116),(R (R Z7626 u44 44) u108 108),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3637⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5231 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u116 Z1854 116),(R (R Z6788 u44 44) u108 108),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u113 Z2946 113),(R (R Z7762 u44 44) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4460 u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R u87 (R Z1179 u71 71) 87) u88 88) u95 95),Z5407,(R (R (R u87 (R Z1179 u71 71) 87) u88 88) u95 95),(R (R (R u87 (R Z1179 u71 71) 87) u88 88) u95 95)⟩,⟨Z2125,(R (R Z7102 u44 44) u108 108),Z2125,Z2125⟩,Z3218⟩,⟨⟨(R (R u72 (R Z403 u71 71) 72) u88 88),(R Z4948 u76 76),(R (R u72 (R Z403 u71 71) 72) u88 88),(R (R u72 (R Z403 u71 71) 72) u88 88)⟩,⟨Z1397,(R Z5790 u102 102),Z1397,Z1397⟩,⟨Z2390,(R (R (R Z7278 u44 44) u82 82) u108 108),Z2390,Z2390⟩,Z3451⟩,⟨⟨Z692,(R Z5109 u90 90),Z692,Z692⟩,⟨(R (R Z1549 u90 90) u96 96),Z6320,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2700,(R (R Z7662 u44 44) u108 108),Z2700,Z2700⟩,Z3703⟩,⟨⟨(R Z940 u23 23),(R Z5280 u102 102),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R Z1920 u102 102),Z6847,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u106 Z3003 106),(R (R Z7810 u44 44) u108 108),(R u106 Z3003 106),(R u106 Z3003 106)⟩,(R (R Z4088 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4604 u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1282 u90 90),(R Z5531 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R u106 Z2186 106) u108 108),Z7157,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,(R u63 (R Z3247 u31 31) 63)⟩,⟨⟨Z459,(R (R Z4993 u76 76) u102 102),Z459,Z459⟩,⟨Z1429,(R Z5813 u102 102),Z1429,Z1429⟩,⟨(R Z2479 u44 44),(R (R Z7365 u44 44) u108 108),(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3517⟩,⟨⟨Z717,(R Z5157 u102 102),Z717,Z717⟩,⟨(R Z1733 u42 42),Z6500,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2765,Z7693,Z2765,Z2765⟩,Z3759⟩,⟨⟨(R u24 Z981 24),(R Z5310 u120 120),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1938,(R (R (R Z6912 u44 44) u82 82) u108 108),Z1938,Z1938⟩,(R u127 Z3063 127),(R Z4180 u120 120)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4716,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1301,(R Z5579 u90 90),Z1301,Z1301⟩,⟨Z2319,(R (R (R Z7222 u44 44) u82 82) u108 108),Z2319,Z2319⟩,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨(R u79 Z556 79),(R Z5045 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1482,Z6044,Z1482,Z1482⟩,⟨(R u113 Z2533 113),Z7576,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3589⟩,⟨⟨(R u79 Z750 79),(R Z5190 u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1799,Z6672,Z1799,Z1799⟩,⟨Z2806,(R (R Z7726 u44 44) u108 108),Z2806,Z2806⟩,Z3830⟩,⟨⟨Z1058,Z5346,Z1058,Z1058⟩,⟨(R Z2025 u71 71),Z6993,(R Z2025 u71 71),(R Z2025 u71 71)⟩,(R u63 Z3127 63),Z4264⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4282,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1076,Z5351,Z1076,Z1076⟩,⟨Z2031,Z7000,Z2031,Z2031⟩,(R u127 Z3153 127)⟩,⟨⟨(R u65 Z225 65),(R Z4904 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1306,(R (R Z5585 u90 90) u120 120),Z1306,Z1306⟩,⟨Z2338,(R Z7231 u82 82),Z2338,Z2338⟩,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨Z586,(R (R Z5054 u76 76) u120 120),Z586,Z586⟩,⟨(R Z1495 u95 95),Z6076,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u113 Z2539 113),Z7584,(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3613⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z5200,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1815,Z6718,Z1815,Z1815⟩,⟨(R u127 (R u87 Z2850 87) 127),(R (R Z7743 u44 44) u108 108),(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4392 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1111,(R (R Z5387 u102 102) u120 120),Z1111,Z1111⟩,⟨Z2095,(R Z7040 u82 82),Z2095,Z2095⟩,Z3201⟩,⟨⟨(R u72 Z285 72),(R (R Z4934 u76 76) u120 120),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1375,(R Z5676 u102 102),Z1375,Z1375⟩,⟨Z2364,(R (R (R Z7260 u44 44) u82 82) u108 108),Z2364,Z2364⟩,Z3375⟩,⟨⟨(R u79 Z659 79),Z5078,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u32 Z1516 32),(R Z6212 u82 82),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2635 113),(R (R Z7638 u44 44) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3654⟩,⟨⟨Z882,Z5248,Z882,Z882⟩,⟨(R Z1866 u108 108),Z6818,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2956 113),(R (R Z7777 u44 44) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3882⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4504 u120 120),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u32 (R u24 Z1200 24) 32),(R Z5416 u120 120),(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨(R u106 Z2169 106),Z7121,(R u106 Z2169 106),(R u106 Z2169 106)⟩,Z3223⟩,⟨⟨(R u1 Z426 1),(R (R Z4967 u76 76) u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1402,(R Z5802 u102 102),Z1402,Z1402⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7289 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3465⟩,⟨⟨Z702,(R Z5118 u102 102),Z702,Z702⟩,⟨(R u32 (R Z1629 u31 31) 32),Z6412,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u113 Z2731 113),Z7671,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3722⟩,⟨⟨Z951,Z5288,Z951,Z951⟩,⟨Z1927,(R (R Z6864 u44 44) u108 108),Z1927,Z1927⟩,⟨(R u63 Z3024 63),Z7821,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4114 u76 76)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4636,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1290,(R (R Z5551 u90 90) u102 102),Z1290,Z1290⟩,⟨(R Z2214 u44 44),Z7168,(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u106 Z492 106),(R Z5019 u76 76),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z5832 u120 120),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2504,(R (R Z7383 u44 44) u108 108),Z2504,Z2504⟩,Z3555⟩,⟨⟨Z722,(R Z5163 u102 102),Z722,Z722⟩,⟨(R u106 Z1753 106),(R (R Z6552 u44 44) u108 108),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2775,Z7705,Z2775,Z2775⟩,Z3764⟩,⟨⟨(R u116 Z1005 116),(R (R Z5331 u90 90) u102 102),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z1943,Z6944,Z1943,Z1943⟩,(R (R Z3095 u44 44) u52 52),(R Z4200 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4297,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1080 24),(R Z5373 u102 102),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2036,Z7012,Z2036,Z2036⟩,(R u127 Z3164 127)⟩,⟨⟨(R u65 Z239 65),(R (R Z4912 u76 76) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1311,Z5613,Z1311,Z1311⟩,⟨Z2344,(R Z7237 u82 82),Z2344,Z2344⟩,(R u127 Z3296 127)⟩,⟨⟨(R Z591 u44 44),Z5061,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1500,Z6100,Z1500,Z1500⟩,⟨(R u49 Z2548 49),(R (R Z7600 u44 44) u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3617⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z5205 u120 120),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1822,Z6729,Z1822,Z1822⟩,⟨Z2912,(R (R Z7749 u44 44) u108 108),Z2912,Z2912⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4410 u90 90) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1124 u82 82) u88 88),Z5393,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R u106 Z2110 106),(R Z7046 u82 82),(R u106 Z2110 106),(R u106 Z2110 106)⟩,Z3211⟩,⟨⟨(R u72 Z390 72),(R Z4939 u76 76),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R Z1388 u95 95),(R Z5702 u120 120),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2377,(R Z7268 u82 82),Z2377,Z2377⟩,Z3417⟩,⟨⟨Z676,Z5084,Z676,Z676⟩,⟨Z1520,Z6236,Z1520,Z1520⟩,⟨(R u116 Z2683 116),Z7644,(R u116 Z2683 116),(R u116 Z2683 116)⟩,Z3672⟩,⟨⟨Z888,(R Z5268 u102 102),Z888,Z888⟩,⟨Z1886,Z6832,Z1886,Z1886⟩,⟨Z2978,(R (R Z7789 u44 44) u108 108),Z2978,Z2978⟩,(R Z4052 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4560,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1259,(R (R Z5518 u90 90) u120 120),Z1259,Z1259⟩,⟨(R u106 Z2179 106),Z7130,(R u106 Z2179 106),(R u106 Z2179 106)⟩,Z3227⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4976 u76 76) u90 90) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 Z1406 32),(R Z5806 u102 102),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7343,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3491⟩,⟨⟨Z708,(R Z5135 u120 120),Z708,Z708⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6428,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2739 113),(R (R Z7680 u44 44) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3737⟩,⟨⟨Z970,Z5302,Z970,Z970⟩,⟨Z1931,(R (R Z6877 u44 44) u108 108),Z1931,Z1931⟩,⟨(R u127 Z3049 127),Z7828,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4124⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4680,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1294,(R (R (R Z5556 u90 90) u102 102) u120 120),Z1294,Z1294⟩,⟨(R Z2237 u108 108),(R (R (R Z7197 u44 44) u82 82) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u15 Z513 15),(R (R Z5025 u76 76) u102 102),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1454,(R Z5863 u120 120),Z1454,Z1454⟩,⟨(R u49 Z2511 49),(R (R Z7439 u44 44) u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3564⟩,⟨⟨(R u15 Z731 15),Z5178,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1774,Z6608,Z1774,Z1774⟩,⟨Z2779,(R (R Z7713 u44 44) u108 108),Z2779,Z2779⟩,Z3773⟩,⟨⟨Z1023,(R (R Z5337 u90 90) u120 120),Z1023,Z1023⟩,⟨Z1978,(R (R Z6977 u44 44) u108 108),Z1978,Z1978⟩,Z3101,(R Z4220 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4302 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1087 24),Z5378,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2044,Z7018,Z2044,Z2044⟩,Z3184⟩,⟨⟨(R Z270 u8 8),(R Z4920 u76 76),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1355,(R Z5621 u102 102),Z1355,Z1355⟩,⟨Z2350,(R Z7244 u82 82),Z2350,Z2350⟩,Z3324⟩,⟨⟨(R u15 Z634 15),Z5067,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1506,Z6140,Z1506,Z1506⟩,⟨(R u49 Z2610 49),(R (R Z7613 u44 44) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3632⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5223 u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1845,(R Z6757 u82 82),Z1845,Z1845⟩,⟨(R u49 Z2932 49),(R (R Z7754 u44 44) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4420 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1168 87),Z5404,(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨(R u106 Z2116 106),Z7095,(R u106 Z2116 106),(R u106 Z2116 106)⟩,Z3215⟩,⟨⟨(R (R u72 (R Z400 u71 71) 72) u88 88),(R Z4944 u76 76),(R (R u72 (R Z400 u71 71) 72) u88 88),(R (R u72 (R Z400 u71 71) 72) u88 88)⟩,⟨(R Z1393 u95 95),Z5764,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2384,(R Z7274 u82 82),Z2384,Z2384⟩,Z3434⟩,⟨⟨Z689,(R Z5103 u90 90),Z689,Z689⟩,⟨Z1546,Z6272,Z1546,Z1546⟩,⟨(R (R u116 (R Z2696 u114 114) 116) u120 120),Z7650,(R (R u116 (R Z2696 u114 114) 116) u120 120),(R (R u116 (R Z2696 u114 114) 116) u120 120)⟩,Z3690⟩,⟨⟨Z926,Z5276,Z926,Z926⟩,⟨Z1911,Z6840,Z1911,Z1911⟩,⟨Z2992,Z7801,Z2992,Z2992⟩,(R (R Z4068 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4580 u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1274,(R Z5528 u90 90),Z1274,Z1274⟩,⟨(R (R u106 Z2183 106) u108 108),(R (R Z7147 u44 44) u108 108),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,(R u63 Z3233 63)⟩,⟨⟨(R u65 Z450 65),(R (R Z4982 u76 76) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1412 32),(R Z5810 u102 102),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R Z2475 u44 44),Z7355,(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3498⟩,⟨⟨Z714,Z5149,Z714,Z714⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6452,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2753,Z7689,Z2753,Z2753⟩,Z3746⟩,⟨⟨(R u24 Z975 24),(R Z5307 u120 120),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1935,(R Z6907 u82 82),Z1935,Z1935⟩,⟨(R u127 Z3057 127),(R (R Z7844 u44 44) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4156 u102 102)⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z4700 u120 120),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1298,(R (R Z5563 u90 90) u120 120),Z1298,Z1298⟩,⟨Z2300,(R Z7216 u82 82),Z2300,Z2300⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z550 79),(R Z5032 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1471 u31 31),(R (R Z6012 u44 44) u108 108),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u113 Z2530 113),(R (R Z7482 u44 44) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3575⟩,⟨⟨(R u79 Z743 79),Z5186,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1789,(R (R Z6636 u44 44) u108 108),Z1789,Z1789⟩,⟨(R (R (R Z2802 u102 102) u114 114) u120 120),(R (R Z7718 u44 44) u108 108),(R (R (R Z2802 u102 102) u114 114) u120 120),(R (R (R Z2802 u102 102) u114 114) u120 120)⟩,Z3823⟩,⟨⟨(R u87 Z1052 87),Z5342,(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨Z2006,Z6984,Z2006,Z2006⟩,(R u116 Z3112 116),(R Z4244 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4312,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z1092 24),(R Z5382 u102 102),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u72 Z2065 72),(R (R Z7027 u44 44) u108 108),(R u72 Z2065 72),(R u72 Z2065 72)⟩,Z3196⟩,⟨⟨(R u72 Z275 72),(R Z4925 u76 76),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R Z1366 u31 31),(R Z5629 u120 120),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2357,(R (R (R Z7252 u44 44) u82 82) u108 108),Z2357,Z2357⟩,Z3352⟩,⟨⟨(R u79 Z648 79),Z5071,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u32 Z1512 32),(R Z6184 u82 82),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z7629,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3639⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5232 u90 90) u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u116 Z1856 116),Z6792,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u113 Z2947 113),Z7764,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4468,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R u87 (R Z1180 u71 71) 87) u88 88) u95 95),(R Z5412 u120 120),(R (R (R u87 (R Z1180 u71 71) 87) u88 88) u95 95),(R (R (R u87 (R Z1180 u71 71) 87) u88 88) u95 95)⟩,⟨Z2128,Z7106,Z2128,Z2128⟩,Z3219⟩,⟨⟨(R (R u72 (R Z404 u71 71) 72) u88 88),(R (R Z4949 u76 76) u120 120),(R (R u72 (R Z404 u71 71) 72) u88 88),(R (R u72 (R Z404 u71 71) 72) u88 88)⟩,⟨Z1398,(R Z5791 u102 102),Z1398,Z1398⟩,⟨(R u106 Z2393 106),(R (R (R Z7283 u44 44) u82 82) u108 108),(R u106 Z2393 106),(R u106 Z2393 106)⟩,Z3452⟩,⟨⟨Z693,(R Z5111 u90 90),Z693,Z693⟩,⟨(R Z1550 u96 96),Z6328,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u49 Z2706 49),Z7663,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3706⟩,⟨⟨Z941,(R Z5281 u102 102),Z941,Z941⟩,⟨(R Z1922 u102 102),(R (R Z6851 u44 44) u108 108),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z3013 u90 90) u114 114),(R (R Z7811 u44 44) u108 108),(R (R Z3013 u90 90) u114 114),(R (R Z3013 u90 90) u114 114)⟩,(R Z4092 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4608 u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1283 u90 90),(R (R Z5542 u90 90) u102 102),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u106 Z2187 106),(R (R Z7158 u44 44) u108 108),(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R u127 Z3248 127)⟩,⟨⟨Z471,(R Z5000 u76 76),Z471,Z471⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R Z5814 u102 102) u120 120),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2495,Z7370,Z2495,Z2495⟩,Z3519⟩,⟨⟨Z718,(R Z5159 u102 102),Z718,Z718⟩,⟨(R Z1734 u42 42),Z6504,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2767,Z7695,Z2767,Z2767⟩,Z3760⟩,⟨⟨(R u24 Z982 24),(R Z5311 u120 120),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1939,(R Z6913 u82 82),Z1939,Z1939⟩,Z3068,Z4184⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4720,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1302,(R (R Z5581 u90 90) u120 120),Z1302,Z1302⟩,⟨Z2326,(R Z7223 u82 82),Z2326,Z2326⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z557 79),(R (R Z5048 u76 76) u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1490,Z6052,Z1490,Z1490⟩,⟨(R u113 Z2534 113),Z7577,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3591⟩,⟨⟨(R u79 Z753 79),(R Z5194 u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1800,(R (R Z6676 u44 44) u108 108),Z1800,Z1800⟩,⟨(R u63 Z2814 63),Z7728,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3842⟩,⟨⟨(R u87 Z1063 87),Z5347,(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨(R Z2027 u71 71),Z6994,(R Z2027 u71 71),(R Z2027 u71 71)⟩,(R u63 Z3128 63),Z4274⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25918 ok25918)
