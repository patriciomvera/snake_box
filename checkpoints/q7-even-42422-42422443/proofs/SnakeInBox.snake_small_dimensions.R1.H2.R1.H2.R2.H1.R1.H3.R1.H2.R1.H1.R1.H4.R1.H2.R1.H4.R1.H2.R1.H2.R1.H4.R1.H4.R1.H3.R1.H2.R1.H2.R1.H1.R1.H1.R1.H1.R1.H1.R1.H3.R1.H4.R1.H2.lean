import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s34748 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490077) (lf 127550328922204) (lf 57349)) (node (lf 6509830173) (lf 85771570872336) (lf 882806688208945208) (lf 6509830173)) (node (lf 12027736550504854511682) (lf 8265069178910537269288) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15503777959) (lf 122605478772748) (lf 15503777959) (lf 15503777959))) (node (node (lf 79174032212100) (lf 3359055) (lf 81369229328396) (lf 79174032212100)) (node (lf 127555698237576) (lf 954842293893496848) (lf 9002920943954426413126) (lf 127555698237576)) (node (lf 102158438020455122562727954) (lf 105565330604086) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16040943823) (lf 1098983322371915796) (lf 16040943823) (lf 16040943823))) (node (node (lf 82814444134824463330082835) (lf 3449251) (lf 7305739396888977145876) (lf 82814444134824463330082835)) (node (lf 7852154901) (lf 14630469656) (lf 7852154901) (lf 7852154901)) (node (lf 8191327264458147414166) (lf 981890279936835648) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577781943) (lf 1004410481391730744) (lf 16577781943) (lf 16577781943))) (node (node (lf 6107144219) (lf 107214061633582) (lf 945847186716491814) (lf 6107144219)) (node (lf 9224227824150620029098) (lf 8265006121918684200988) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332555800609) (lf 1008922872817385556) (lf 53332555800609) (lf 53332555800609)) (node (lf 2105567) (lf 1044943978019749958) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1335435) (lf 3309863) (lf 846751500762972168) (lf 1335435)) (node (lf 1466531) (lf 9297915697060171284496) (lf 972878680488017976) (lf 1466531)) (node (lf 12175256455500754599946) (lf 7084369475098456277038) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1080992019110461608) (lf 111063492804620) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 15944059559947) (lf 3424599) (lf 945857082320945164) (lf 15944059559947)) (node (lf 1933482) (lf 783712100156669976) (lf 1044950569250865232) (lf 1933482)) (node (lf 1744981) (lf 9298167919530025418806) (lf 1744981) (lf 1744981)) (node (lf 141303419347177) (lf 1044957720237375526) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1946361877) (lf 89620667195420) (lf 8560136008302017871892) (lf 1946361877)) (node (lf 101717107957911) (lf 1008923970718318616) (lf 101717107957911) (lf 101717107957911)) (node (lf 12691792317210438565912) (lf 119860995244116) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 8389615723) (lf 1099000916973879352) (lf 8389615723) (lf 8389615723))) (node (node (lf 51129237069845) (lf 13087801408) (lf 7453367404769078444074) (lf 51129237069845)) (node (lf 106115557187741) (lf 8043735265026314502172) (lf 106115557187741) (lf 106115557187741)) (node (lf 942187) (lf 1080987063925211232) (lf 942187) (lf 942187)) (node (lf 8658067553) (lf 1004421477716131914) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 10000343173) (lf 3506487) (lf 7453250292487068925960) (lf 10000343173)) (node (lf 6715398561535624495238) (lf 8855256889685120040976) (lf 8707908139066776682552) (lf 6715398561535624495238)) (node (lf 15839346884) (lf 8265006131814288850990) (lf 15839346884) (lf 15839346884)) (node (lf 16846250155) (lf 134153237331980) (lf 16846250155) (lf 16846250155))) (node (node (lf 11745239183) (lf 3440993) (lf 118753162035212) (lf 11745239183)) (node (lf 3154452497) (lf 837765192095219736) (lf 1062968266563747928) (lf 3154452497)) (node (lf 64327403610133) (lf 954865383637680186) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443662515) (lf 1004421475568648234) (lf 16443662515) (lf 16443662515))) (node (node (lf 1677910023) (lf 1008895936393117712) (lf 81370035126292) (lf 1677910023)) (node (lf 35737953558553) (lf 7822176177757792567324) (lf 35737953558553) (lf 35737953558553)) (node (lf 1126021967331868874) (lf 138553498501216) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 68727732084845) (lf 909834889686761540) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 87971467575444) (lf 16107462768) (lf 828760193340211250) (lf 87971467575444)) (node (lf 1564855) (lf 6862972514117985091624) (lf 1564855) (lf 1564855)) (node (lf 1876069) (lf 1004384089891045384) (lf 1876069) (lf 1876069)) (node (lf 3187075) (lf 6376095824) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355835527) (lf 3227973) (lf 74772965359624) (lf 13355835527)) (node (lf 860201) (lf 9298023783451228373008) (lf 7969885260326791331908) (lf 860201)) (node (lf 62128917192783) (lf 8855392014166615818286) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175177957) (lf 105013293219860) (lf 16175177957) (lf 16175177957))) (node (node (lf 5435957261) (lf 3195245) (lf 6567806583544469602324) (lf 5435957261)) (node (lf 7718002739) (lf 12482723864) (lf 7718002739) (lf 7718002739)) (node (lf 972894631594852500) (lf 119859653066816) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 139104664461525) (lf 97862910869554) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 48930482233365) (lf 819744752848519196) (lf 9003056024455457079316) (lf 48930482233365)) (node (lf 12886417590) (lf 9297942725255005323292) (lf 12886417590) (lf 12886417590)) (node (lf 12839366271999406669852) (lf 8855419053356566134862) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1153060609606975676) (lf 1044957722250641476) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1564833) (lf 756683904919994384) (lf 1062947375842721842) (lf 1564833)) (node (lf 1630403) (lf 8855274917277769089064) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 1004418174752014344) (lf 16443547845) (lf 16443547845)) (node (lf 3244301) (lf 1062972121699680338) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 155659) (lf 3440927) (lf 134148203995228) (lf 155659)) (node (lf 4362346513) (lf 8855139796094808195088) (lf 891813886658396216) (lf 4362346513)) (node (lf 127008023109831) (lf 8043744278822639026216) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500738601) (lf 105015306240012) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 92368641532036) (lf 3178833) (lf 1098959680723648524) (lf 92368641532036)) (node (lf 1342130966965346314) (lf 8855401004873196158992) (lf 972886377337913414) (lf 1342130966965346314)) (node (lf 133605361361107) (lf 117659958689846) (lf 133605361361107) (lf 133605361361107)) (node (lf 16040714415) (lf 1004400584578973734) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161191059) (lf 3219847) (lf 7969822183543728963604) (lf 14161191059)) (node (lf 7852204053) (lf 16912449560) (lf 7852204053) (lf 7852204053)) (node (lf 1777753) (lf 9298167925027583557696) (lf 1777753) (lf 1777753)) (node (lf 66528306077785) (lf 1004413779926663224) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 85232590957988797898440714) (lf 12215148598) (lf 1062940778772955174) (lf 85232590957988797898440714)) (node (lf 1548349) (lf 116558702215196) (lf 1548349) (lf 1548349)) (node (lf 106390194929471084095471648) (lf 8265123247394833252438) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2056415) (lf 1062958370959122502) (lf 2056415) (lf 2056415)))) (node (node (node (lf 7158066364012550996100) (lf 3359023) (lf 6789068426640514777096) (lf 7158066364012550996100)) (node (lf 56628003266567) (lf 7822203192758487072784) (lf 1098979471933440056) (lf 56628003266567)) (node (lf 14698537163) (lf 8264961095818015064110) (lf 14698537163) (lf 14698537163)) (node (lf 1925227) (lf 14965932044) (lf 1925227) (lf 1925227))) (node (node (lf 1206973497100812292) (lf 3227993) (lf 1062950674377408524) (lf 1206973497100812292)) (node (lf 3154468903) (lf 954848888546885656) (lf 1062968266563715152) (lf 3154468903)) (node (lf 48933972369429) (lf 864793391090106426) (lf 48933972369429) (lf 48933972369429)) (node (lf 140753663541484) (lf 1004400584847409194) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1946329093) (lf 756694357259911184) (lf 7969876226739257507860) (lf 1946329093)) (node (lf 100617327796375) (lf 1080983764853276696) (lf 100617327796375) (lf 100617327796375)) (node (lf 123159866687700) (lf 138552693194836) (lf 123159866687700) (lf 123159866687700)) (node (lf 8255135803) (lf 1004413780195098684) (lf 8255135803) (lf 8255135803))) (node (node (lf 51129505521677) (lf 1008911880586788928) (lf 909820588586516522) (lf 51129505521677)) (node (lf 139100906021021) (lf 9298113862040845713436) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990885) (lf 122606687084582) (lf 1990885) (lf 1990885)) (node (lf 8658034753) (lf 1044946171204460618) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1006706695) (lf 3440955) (lf 828737103596027912) (lf 1006706695)) (node (lf 8486322024707295297670) (lf 7822257235954015617040) (lf 9002893916859104002108) (lf 8486322024707295297670)) (node (lf 44535523106831) (lf 113261375242286) (lf 44535523106831) (lf 44535523106831)) (node (lf 13429788193594314408036) (lf 860280997248581652) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11745222791) (lf 3539297) (lf 134148203872268) (lf 11745222791)) (node (lf 7583686673) (lf 981880382318559256) (lf 1062977062656868444) (lf 7583686673)) (node (lf 64327135043605) (lf 963872582892437562) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315699) (lf 1062972119015325738) (lf 16846315699) (lf 16846315699))) (node (node (lf 5838659603) (lf 1134996725959720976) (lf 7969939277134040809492) (lf 5838659603)) (node (lf 4362543129) (lf 756690507358601244) (lf 4362543129) (lf 4362543129)) (node (lf 9224371956382669815962) (lf 7896161339924160348238) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658419804) (lf 107764957970500) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 103364831715476) (lf 1008923975214694486) (lf 846774591849726002) (lf 103364831715476)) (node (lf 96718788228421268288241696) (lf 8855220874082240544808) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 860261) (lf 1004400582565707784) (lf 860261) (lf 860261)) (node (lf 3285391) (lf 127558314950736) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7305658333200028598407) (lf 3162439) (lf 945830694713180168) (lf 7305658333200028598407)) (node (lf 3825541129) (lf 119856431841296) (lf 1044942872669454404) (lf 3825541129)) (node (lf 1513271053890756686) (lf 963865985822670894) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16980484325) (lf 945837291984273428) (lf 16980484325) (lf 16980484325))) (node (node (lf 87970662170760) (lf 3342701) (lf 7969759133148945661972) (lf 87970662170760)) (node (lf 133602945163411) (lf 1080966172666970136) (lf 133602945163411) (lf 133602945163411)) (node (lf 1098997070629994644) (lf 138551351017536) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 134706416615636) (lf 972882534818578482) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 48930482233353) (lf 927831143905607708) (lf 9002812839971183280166) (lf 48930482233353)) (node (lf 94902964506261946789871642) (lf 7600878299267658596380) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1826911) (lf 9298167932724164952142) (lf 1826911) (lf 1826911)) (node (lf 1056891) (lf 1098986069003329604) (lf 1056891) (lf 1056891))) (node (node (lf 1564827) (lf 864770297587499024) (lf 1044932977064902706) (lf 1564827)) (node (lf 1459221260487139394) (lf 8265006128515753967656) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7986815079) (lf 74773166784520) (lf 7986815079) (lf 7986815079)) (node (lf 3424531) (lf 118760074346584) (lf 3424531) (lf 3424531))))) (node (node (node (node (lf 1204357) (lf 3195173) (lf 1062977070374420584) (lf 1204357)) (node (lf 12953329821) (lf 6715371526736136437776) (lf 8707755016679445807160) (lf 12953329821)) (node (lf 1035945575865442498) (lf 981877085797302312) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13282160193960349040680) (lf 103360468844556) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 5033271307) (lf 3293521) (lf 93463857414156) (lf 5033271307)) (node (lf 12550758539) (lf 981863891657768976) (lf 1044946171204337738) (lf 12550758539)) (node (lf 120410953375891) (lf 138550679928886) (lf 120410953375891) (lf 120410953375891)) (node (lf 7584211049) (lf 1004410480183771174) (lf 7584211049) (lf 7584211049))) (node (node (lf 14161240211) (lf 3506557) (lf 9002839851673342902292) (lf 14161240211)) (node (lf 11363716799950966112276) (lf 1080977167783411736) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 66526963769431) (lf 116562057658446) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643749955258445950943320) (lf 1004418177973239864) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14698127515) (lf 864793393975787578) (lf 1098969576328888358) (lf 14698127515)) (node (lf 4094124061) (lf 131951865233436) (lf 4094124061) (lf 4094124061)) (node (lf 140752589668512) (lf 8855446079352376918102) (lf 140752589668512) (lf 140752589668512)) (node (lf 2023615) (lf 1099000917913403462) (lf 2023615) (lf 2023615)))) (node (node (node (lf 73733) (lf 3375413) (lf 7969660047360073564168) (lf 73733)) (node (lf 10847144912192706764806) (lf 783705508053106704) (lf 9002956965054864048184) (lf 10847144912192706764806)) (node (lf 14698504331) (lf 102266258800686) (lf 14698504331) (lf 14698504331)) (node (lf 8255266891) (lf 118753631862796) (lf 8255266891) (lf 8255266891))) (node (node (lf 1140973575) (lf 3195229) (lf 103360267517964) (lf 1140973575)) (node (lf 96218744414351) (lf 85769960259608) (lf 134148203970640) (lf 96218744414351)) (node (lf 64327135158341) (lf 119859250413626) (lf 64327135158341) (lf 64327135158341)) (node (lf 7852679251) (lf 891817740988891178) (lf 7852679251) (lf 7852679251))) (node (node (lf 117108525670533) (lf 878307490117713936) (lf 9002902902068126203924) (lf 117108525670533)) (node (lf 9076653869361651925142) (lf 123153356161048) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1794139) (lf 14362280022) (lf 1794139) (lf 1794139)) (node (lf 16980598971) (lf 972882535489667132) (lf 16980598971) (lf 16980598971))) (node (node (lf 51131384569869) (lf 105561169879104) (lf 93464663031850) (lf 51131384569869)) (node (lf 16980091037) (lf 981870488727535644) (lf 16980091037) (lf 16980091037)) (node (lf 1990887) (lf 107764958093380) (lf 1990887) (lf 1990887)) (node (lf 17249050865) (lf 1098989367538212938) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4764852231) (lf 3375425) (lf 7231970428395444469768) (lf 4764852231)) (node (lf 2751782921) (lf 9297996761853464100880) (lf 1044938474622943292) (lf 2751782921)) (node (lf 100949364644900102929432590) (lf 123156980039726) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1639378441600868452) (lf 860288693830090772) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 1187857) (lf 3260771) (lf 1098997064119549964) (lf 1187857)) (node (lf 7583834129) (lf 1135002771930857496) (lf 7583834129) (lf 7583834129)) (node (lf 134704470319301) (lf 8855446063959214129210) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727597867123) (lf 1004406082942500914) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14429642899) (lf 102265520603160) (lf 972858889547218964) (lf 14429642899)) (node (lf 8120639513) (lf 95667980976156) (lf 8120639513) (lf 8120639513)) (node (lf 68725718605909) (lf 954876378753957966) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792886373586534460) (lf 945863680263340100) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 221207) (lf 1080987066810892384) (lf 9002893911361545863218) (lf 221207)) (node (lf 1153027620231151800) (lf 100066832859176) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852564549) (lf 1004410478170505224) (lf 7852564549) (lf 7852564549)) (node (lf 3457287) (lf 134155384815696) (lf 3457287) (lf 3457287)))) (node (node (node (lf 79790579942186610048679940) (lf 3293511) (lf 1098953083654471688) (lf 79790579942186610048679940)) (node (lf 128105521160359) (lf 138548129792016) (lf 945863680062013508) (lf 128105521160359)) (node (lf 1728595) (lf 8855446057362144362542) (lf 1728595) (lf 1728595)) (node (lf 1957999) (lf 1004421474092253204) (lf 1957999) (lf 1957999))) (node (node (lf 10738606216) (lf 3539315) (lf 7231925398996240449556) (lf 10738606216)) (node (lf 1089971177395601554) (lf 981890277923356696) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 48934106488855) (lf 927847084408291392) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147495) (lf 1044940128856637490) (lf 8121147495) (lf 8121147495))) (node (node (lf 84628054252200188107210772) (lf 89620667629596) (lf 828753597075750950) (lf 84628054252200188107210772)) (node (lf 103916399648939) (lf 8264961085922410414108) (lf 103916399648939) (lf 103916399648939)) (node (lf 778319) (lf 8043744303011894837332) (lf 778319) (lf 778319)) (node (lf 1007727) (lf 1004413780866187334) (lf 1007727) (lf 1007727))) (node (node (lf 1826967) (lf 1008885487810838544) (lf 9003074055346641010738) (lf 1826967)) (node (lf 11953940565910645915652) (lf 113260972589096) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040927463) (lf 1044957718224109576) (lf 16040927463) (lf 16040927463)) (node (lf 3375385) (lf 1044957723592818776) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1204359) (lf 3326245) (lf 1099008059235991647) (lf 1204359)) (node (lf 15101075617) (lf 7822176171160722800656) (lf 7969903268128231079992) (lf 15101075617)) (node (lf 8486466157489704943750) (lf 1080956277599633448) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789404841) (lf 122608700391436) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11476787339) (lf 3227987) (lf 1098976173398310924) (lf 11476787339)) (node (lf 8633913991695749628042) (lf 9298167898639304491024) (lf 1098989367538188362) (lf 8633913991695749628042)) (node (lf 8043744303020015894674) (lf 8855401025763917086774) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8657969257) (lf 122606687223846) (lf 8657969257) (lf 8657969257))) (node (node (lf 1677893651) (lf 3408255) (lf 846758099175309332) (lf 1677893651)) (node (lf 93696104730989123407855654) (lf 1008922871206674456) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287332377) (lf 131955220676686) (lf 53332287332377) (lf 53332287332377)) (node (lf 113643749955258445145505848) (lf 1044957721445335096) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14698111115) (lf 102265521111098) (lf 7453313361573549899818) (lf 14698111115)) (node (lf 8389140541) (lf 8043708243428550230044) (lf 8389140541) (lf 8389140541)) (node (lf 942181) (lf 8855446081551400173658) (lf 942181) (lf 942181)) (node (lf 9445859000902036996286) (lf 945866978798223434) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4630618117) (lf 3359031) (lf 6567788562548890320904) (lf 4630618117)) (node (lf 100616656707719) (lf 100065222246416) (lf 9002983986652628320312) (lf 100616656707719)) (node (lf 15839346884) (lf 9297996778346138517550) (lf 15839346884) (lf 15839346884)) (node (lf 15906726091) (lf 127556167467020) (lf 15906726091) (lf 15906726091))) (node (node (lf 5301723143) (lf 3342685) (lf 1098987168514752524) (lf 5301723143)) (node (lf 1071961176664260750) (lf 11274616856) (lf 972892974407680082) (lf 1071961176664260750)) (node (lf 64327672078421) (lf 138550948364346) (lf 64327672078421) (lf 64327672078421)) (node (lf 111830139851395719213236274) (lf 105014769614890) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 116558232961156) (lf 954870333050617872) (lf 909808494763917332) (lf 116558232961156)) (node (lf 4362543159) (lf 138546787581976) (lf 4362543159) (lf 4362543159)) (node (lf 67626206978123) (lf 14630715482) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846250171) (lf 1099000917242314812) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663781805736230924) (lf 14362632278) (lf 9002983978956046925866) (lf 85837127663781805736230924)) (node (lf 516151) (lf 1080949680529866780) (lf 516151) (lf 516151)) (node (lf 1925315) (lf 105012487356424) (lf 1925315) (lf 1925315)) (node (lf 17248952513) (lf 122609640030288) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 10134560903) (lf 3522881) (lf 882780299124572168) (lf 10134560903)) (node (lf 7046766631) (lf 8043645186436697161744) (lf 9002983988851651575868) (lf 7046766631)) (node (lf 1071978770998051014) (lf 8265069182209072152622) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16980484331) (lf 1004410478975811604) (lf 16980484331) (lf 16980484331))) (node (node (lf 1140957193) (lf 3211625) (lf 6789149498030877360148) (lf 1140957193)) (node (lf 1369155863667081232) (lf 1008906378532012056) (lf 1369155863667081232) (lf 1369155863667081232)) (node (lf 119311307415701) (lf 9298239979323086733370) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121131093) (lf 891817741525762098) (lf 8121131093) (lf 8121131093))) (node (node (lf 963870385950048390) (lf 131952334995480) (lf 1044916484390486036) (lf 963870385950048390)) (node (lf 66524279021593) (lf 8043564128240474112028) (lf 66524279021593) (lf 66524279021593)) (node (lf 53332555767837) (lf 8855401038958056620110) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224653501) (lf 107758515617860) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 86441664369572614215221262) (lf 131952335061104) (lf 945853783786258482) (lf 86441664369572614215221262)) (node (lf 581699) (lf 819747499211669544) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 909801897895477256) (lf 16443580645) (lf 16443580645)) (node (lf 3293449) (lf 122609640112210) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9740061028098951421956) (lf 3244363) (lf 828743699054886924) (lf 9740061028098951421956)) (node (lf 127555698237606) (lf 7896161305839299887120) (lf 9002983993249698086980) (lf 127555698237606)) (node (lf 63227757748243) (lf 9298239972726016966702) (lf 63227757748243) (lf 63227757748243)) (node (lf 16175194347) (lf 1044957719029415956) (lf 16175194347) (lf 16175194347))) (node (node (lf 5570207763) (lf 3277173) (lf 8707664924895688933396) (lf 5570207763)) (node (lf 3825623061) (lf 1135012667535654936) (lf 3825623061) (lf 3825623061)) (node (lf 119311441748167) (lf 8043744292016778559552) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986667575) (lf 1098976173398679602) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269787) (lf 11275624488) (lf 882796791798988838) (lf 1269787)) (node (lf 138001394393259) (lf 102265050841116) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827023) (lf 8265123246295321624660) (lf 1827023) (lf 1827023)) (node (lf 115457138689183988937637950) (lf 1004418178912763974) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1318945) (lf 6420169578360718196752) (lf 846777891189915704) (lf 1318945)) (node (lf 1026937276495052932) (lf 123156577386536) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911047) (lf 1098953083654496264) (lf 16040911047) (lf 16040911047)) (node (lf 3244315) (lf 1098997069152944216) (lf 3244315) (lf 3244315)))))) (node (node (node (node (node (lf 90117) (lf 3522845) (lf 127558314950748) (lf 90117)) (node (lf 2214797329) (lf 7822122127965194256400) (lf 8560172056890246201400) (lf 2214797329)) (node (lf 12027664488512300269574) (lf 8855392010868080934952) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9076870068535266164902) (lf 122606686879756) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 756683911430455428) (lf 3457359) (lf 945837291111350284) (lf 756683911430455428)) (node (lf 1400875) (lf 9298113855443775946768) (lf 972886377069412422) (lf 1400875)) (node (lf 120410953392339) (lf 8855301946572114755638) (lf 120410953392339) (lf 120410953392339)) (node (lf 16040943791) (lf 1098959680724262932) (lf 16040943791) (lf 16040943791))) (node (node (lf 10134659219) (lf 3506553) (lf 7453313349478921994260) (lf 10134659219)) (node (lf 499769) (lf 15033171992) (lf 499769) (lf 499769)) (node (lf 9076798002144061571222) (lf 9298140903429819285568) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577650871) (lf 891817741928415288) (lf 16577650871) (lf 16577650871))) (node (node (lf 3959644179) (lf 1135002774548742190) (lf 972868784883367974) (lf 3959644179)) (node (lf 9224227824150620029082) (lf 8855301932278463594524) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 70925010313297) (lf 9298167936022699835476) (lf 70925010313297) (lf 70925010313297)) (node (lf 2105535) (lf 1044943972181205062) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1597579) (lf 3162411) (lf 972852292208394248) (lf 1597579)) (node (lf 160535408869380) (lf 6715398548333900709904) (lf 101161244426296) (lf 160535408869380)) (node (lf 12175328513094792527882) (lf 100067235512366) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 128108541542568) (lf 111057050353676) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 15944059559941) (lf 3539287) (lf 972878680487821324) (lf 15944059559941)) (node (lf 15839232170) (lf 864776894657298456) (lf 1098993765584617552) (lf 15839232170)) (node (lf 51133264076883) (lf 1080963974181027894) (lf 51133264076883) (lf 51133264076883)) (node (lf 1153054011731837160) (lf 1062972118746890278) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 46731190542357) (lf 123156241842243) (lf 9002857866071852417044) (lf 46731190542357)) (node (lf 135802102669491) (lf 1080981565829988376) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709622509781) (lf 123159530176596) (lf 123709622509781) (lf 123709622509781)) (node (lf 8389615707) (lf 882810542942093372) (lf 8389615707) (lf 8389615707))) (node (node (lf 51129237069837) (lf 927847087293972544) (lf 882798990822244394) (lf 51129237069837)) (node (lf 139101174472891) (lf 8265096193911231774748) (lf 139101174472891) (lf 139101174472891)) (node (lf 13060808272824844976194) (lf 9298240000213807661152) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 8658067521) (lf 111057050501194) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13221568645) (lf 3522871) (lf 801715505831755784) (lf 13221568645)) (node (lf 8486322024707362447522) (lf 819734305072136208) (lf 9003074058645175894072) (lf 8486322024707362447522)) (node (lf 1933508) (lf 8855301942174068244526) (lf 1933508) (lf 1933508)) (node (lf 15772246187) (lf 134148203995148) (lf 15772246187) (lf 15772246187))) (node (node (lf 13892722831) (lf 3473761) (lf 6174670860) (lf 13892722831)) (node (lf 7583686697) (lf 864786790262095896) (lf 1098997064119582808) (lf 7583686697)) (node (lf 64327672045637) (lf 8043744288718243676218) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880275) (lf 122606955757610) (lf 16577880275) (lf 16577880275))) (node (node (lf 3691192343) (lf 1080953530431176720) (lf 1044916484390387732) (lf 3691192343)) (node (lf 66524816023607) (lf 7895963154052764991516) (lf 66524816023607) (lf 66524816023607)) (node (lf 999919527894007962) (lf 16107110512) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 68727732084829) (lf 909834883244310596) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 846764701413228692) (lf 1335416) (lf 7969822200036403380274) (lf 846764701413228692)) (node (lf 1564847) (lf 7084333443002902364200) (lf 1564847) (lf 1564847)) (node (lf 7315726437) (lf 1004393985495842824) (lf 7315726437) (lf 7315726437)) (node (lf 3219847) (lf 14966030416) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208417415) (lf 3260741) (lf 1044909887320621064) (lf 11208417415)) (node (lf 3825541129) (lf 113259361976336) (lf 945863679390908484) (lf 3825541129)) (node (lf 53331750412305) (lf 9298113871936450363438) (lf 53331750412305) (lf 53331750412305)) (node (lf 16980517101) (lf 81370236452884) (lf 16980517101) (lf 16980517101))) (node (node (lf 5435957257) (lf 3244397) (lf 6789167512429386874900) (lf 5435957257)) (node (lf 11289920815357227327506) (lf 927843783054671896) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 1098997070630109332) (lf 123158187999296) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1135041812513980628) (lf 122607492530226) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 31337759285257) (lf 837759151358033948) (lf 9003074038853966594068) (lf 31337759285257)) (node (lf 12416630952) (lf 6863008536317934354460) (lf 12416630952) (lf 12416630952)) (node (lf 12839492374438441861148) (lf 981897976518230094) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1153060609606910140) (lf 1062957277017636932) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1826977) (lf 783705503086870544) (lf 1098976173398556722) (lf 1826977)) (node (lf 1663171) (lf 837761897721184296) (lf 1663171) (lf 1663171)) (node (lf 1099008067021611204) (lf 972882532000006152) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3293453) (lf 1098993770618060882) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 9518817189505810874372) (lf 3490079) (lf 134155384815708) (lf 9518817189505810874372)) (node (lf 6509830161) (lf 702640714760290320) (lf 7748524324844804292664) (lf 6509830161)) (node (lf 118211393151111) (lf 8265105207707556298792) (lf 118211393151111) (lf 118211393151111)) (node (lf 66528037642281) (lf 122607492284428) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1138699) (lf 3211601) (lf 828753594659684364) (lf 1138699)) (node (lf 12550791339) (lf 963849493148254224) (lf 1098987168514932806) (lf 12550791339)) (node (lf 120410819158163) (lf 123157516910646) (lf 120410819158163) (lf 120410819158163)) (node (lf 8855513644349823500462) (lf 860288695038050342) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12013723795) (lf 3375485) (lf 828743701471100948) (lf 12013723795)) (node (lf 499733) (lf 963883575726948376) (lf 499733) (lf 499733)) (node (lf 53332287348821) (lf 1080969471739166784) (lf 53332287348821) (lf 53332287348821)) (node (lf 66528306077753) (lf 105015709139000) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10537361555) (lf 1008906383028650038) (lf 1098969576328790054) (lf 10537361555)) (node (lf 4362575931) (lf 117658213859356) (lf 4362575931) (lf 4362575931)) (node (lf 106390194929471083827036192) (lf 8855419057754612645974) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2056383) (lf 1062972120894373958) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1089541) (lf 3211569) (lf 6936642379230459625480) (lf 1089541)) (node (lf 10846928735012546469894) (lf 7895990169053459496976) (lf 7969939296925250109496) (lf 10846928735012546469894)) (node (lf 15772278987) (lf 8855256906177794457646) (lf 15772278987) (lf 15772278987)) (node (lf 7315742795) (lf 115455096930316) (lf 7315742795) (lf 7315742795))) (node (node (lf 1206980094371930122) (lf 3277145) (lf 1098979471933243404) (lf 1206980094371930122)) (node (lf 3154436111) (lf 981870486713761816) (lf 1098997064119550032) (lf 3154436111)) (node (lf 51132995625029) (lf 113262180548666) (lf 51132995625029) (lf 51132995625029)) (node (lf 140753663541480) (lf 860288695306485802) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5704491029) (lf 819744752043212816) (lf 9002893894868871446548) (lf 5704491029)) (node (lf 135801968418983) (lf 119854821228568) (lf 135801968418983) (lf 135801968418983)) (node (lf 14564376788) (lf 119861129461846) (lf 14564376788) (lf 14564376788)) (node (lf 16980599027) (lf 105015977574460) (lf 16980599027) (lf 16980599027))) (node (node (lf 33537050976269) (lf 1008911876090257472) (lf 8560199070791429079082) (lf 33537050976269)) (node (lf 12953559197) (lf 8043744272225569259548) (lf 12953559197) (lf 12953559197)) (node (lf 1876163) (lf 122607492390962) (lf 1876163) (lf 1876163)) (node (lf 8657969249) (lf 1044957722653294666) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1543577607) (lf 3506491) (lf 7969822176946659196936) (lf 1543577607)) (node (lf 1384489) (lf 7896044212248988041232) (lf 909830484996472892) (lf 1384489)) (node (lf 61028197556295) (lf 116559910174766) (lf 61028197556295) (lf 61028197556295)) (node (lf 1639371844329750628) (lf 1004396185324437524) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 13892706439) (lf 3162467) (lf 115454895603724) (lf 13892706439)) (node (lf 4362412049) (lf 1008901980485435416) (lf 1099008059235991644) (lf 4362412049)) (node (lf 119311307530437) (lf 8265123232001670463546) (lf 119311307530437) (lf 119311307530437)) (node (lf 16309182643) (lf 1099000916034355242) (lf 16309182643) (lf 16309182643))) (node (node (lf 3691175943) (lf 1135014318145765392) (lf 945837291782946836) (lf 3691175943)) (node (lf 8120705081) (lf 6715398554930970476572) (lf 8120705081) (lf 8120705081)) (node (lf 53332555817045) (lf 8043735292514105196622) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792889672658419772) (lf 107758515519556) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 270363) (lf 1135024764781297750) (lf 846774592655032370) (lf 270363)) (node (lf 106115557171361) (lf 783718702192640040) (lf 106115557171361) (lf 106115557171361)) (node (lf 7852630117) (lf 860288693024784392) (lf 7852630117) (lf 7852630117)) (node (lf 3293443) (lf 129755190755408) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1122313) (lf 3211591) (lf 9002956938666584981512) (lf 1122313)) (node (lf 7046897705) (lf 123154966773776) (lf 1062957271447371844) (lf 7046897705)) (node (lf 1513262256791076880) (lf 9298122879135705120814) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16980484325) (lf 1004418175557320724) (lf 16980484325) (lf 16980484325))) (node (node (lf 9731948680) (lf 3285391) (lf 9002776801278559600660) (lf 9731948680)) (node (lf 133603213598867) (lf 102262634922008) (lf 133603213598867) (lf 133603213598867)) (node (lf 1761367) (lf 7896134310629814681664) (lf 1761367) (lf 1761367)) (node (lf 1135041812513980628) (lf 1004421476105519154) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 48932092846089) (lf 963859940924637212) (lf 7453313359374526644262) (lf 48932092846089)) (node (lf 94905178124558541550665770) (lf 7822239228152575868956) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 794719) (lf 1080977168320561230) (lf 794719) (lf 794719)) (node (lf 1056887) (lf 1099000917779185732) (lf 1056887) (lf 1056887))) (node (node (lf 1826971) (lf 9663873040) (lf 1062947375842820146) (lf 1826971)) (node (lf 1459212463387459588) (lf 8855301938875533361192) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7047274567) (lf 122604674056200) (lf 7047274567) (lf 7047274567)) (node (lf 3227925) (lf 118753631895640) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1335429) (lf 3227941) (lf 1099005865245966440) (lf 1335429)) (node (lf 15100813469) (lf 6862945479326081286160) (lf 9002902921859335503928) (lf 15100813469)) (node (lf 963883583311200390) (lf 8855446054063609479208) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13282196222757368004648) (lf 122608163454988) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 2885804043) (lf 3342673) (lf 972870983906312204) (lf 2885804043)) (node (lf 15772115115) (lf 9298140877041540218896) (lf 1098989367538090058) (lf 15772115115)) (node (lf 133605092909203) (lf 8265069186607118663734) (lf 133605092909203) (lf 133605092909203)) (node (lf 62129722695761) (lf 1004411579695415334) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14161436819) (lf 3539325) (lf 7231970434992514236436) (lf 14161436819)) (node (lf 1499191) (lf 113257751363608) (lf 1499191) (lf 1499191)) (node (lf 53332287348761) (lf 117661569302606) (lf 53332287348761) (lf 53332287348761)) (node (lf 113643749955258445950943288) (lf 972882535221231672) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12550627475) (lf 12483584058) (lf 9003074048749571244070) (lf 12550627475)) (node (lf 8389107771) (lf 10469965852) (lf 8389107771) (lf 8389107771)) (node (lf 1153045214564909216) (lf 9298167937122211463254) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 1958111) (lf 111063492853834) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4630585349) (lf 3391797) (lf 666607517815701512) (lf 4630585349)) (node (lf 100617059377319) (lf 9297942718657935556624) (lf 972878680756518968) (lf 100617059377319)) (node (lf 129207314800843) (lf 8264979110216524578862) (lf 129207314800843) (lf 129207314800843)) (node (lf 7181262891) (lf 122610042732556) (lf 7181262891) (lf 7181262891))) (node (node (lf 3154255887) (lf 3244381) (lf 1098981670956531724) (lf 3154255887)) (node (lf 131403384971431) (lf 1134992876326060056) (lf 1062977062656868432) (lf 131403384971431)) (node (lf 46734814781461) (lf 123157785346106) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852679219) (lf 1004411579963850794) (lf 7852679219) (lf 7852679219))) (node (node (lf 85771907383428) (lf 10939924496) (lf 909808493958610964) (lf 85771907383428)) (node (lf 9076653869361651826838) (lf 1135030259721961496) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398278219) (lf 138552827412566) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315739) (lf 1004421476776607804) (lf 16846315739) (lf 16846315739))) (node (node (lf 85835946946058649289785356) (lf 107215269593152) (lf 1044928579018293290) (lf 85835946946058649289785356)) (node (lf 1135012671898730652) (lf 9298140883638609985564) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1892547) (lf 122608834625599) (lf 1892547) (lf 1892547)) (node (lf 17249050849) (lf 1099000918181838922) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4765048839) (lf 3408193) (lf 846751502105542664) (lf 4765048839)) (node (lf 7046766631) (lf 105562780467216) (lf 1062952873400860732) (lf 7046766631)) (node (lf 131405532717255) (lf 131953073193006) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104396091627) (lf 1004406080929234964) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1140973581) (lf 3309923) (lf 134148203970572) (lf 1140973581)) (node (lf 1369129474180055056) (lf 837769590141796376) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 117112149942421) (lf 1008908579166224442) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389566579) (lf 882810542271004722) (lf 8389566579) (lf 8389566579))) (node (node (lf 12282159239) (lf 107215269134360) (lf 8560262109091584475156) (lf 12282159239)) (node (lf 35737953443865) (lf 7600842270470639566876) (lf 35737953443865) (lf 35737953443865)) (node (lf 51133398294557) (lf 9298113889528636407886) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067245757) (lf 1004418178778546244) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 221199) (lf 123156242038880) (lf 891810588123512882) (lf 221199)) (node (lf 1153027620231151776) (lf 7896026211044618059816) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 958565) (lf 891817738707189768) (lf 958565) (lf 958565)) (node (lf 3178761) (lf 972892974609006674) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9740061023700435124228) (lf 3342663) (lf 8707908112678497615880) (lf 9740061023700435124228)) (node (lf 128104447402121) (lf 7896134284241535614992) (lf 9002956971651933814852) (lf 128104447402121)) (node (lf 50033618231379) (lf 1008901982096457774) (lf 50033618231379) (lf 50033618231379)) (node (lf 7584211023) (lf 81370236551188) (lf 7584211023) (lf 7584211023))) (node (node (lf 1204243) (lf 3178869) (lf 801722102901522452) (lf 1204243)) (node (lf 1089973376418857106) (lf 1008911876090232856) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 65426781003847) (lf 8855392024062220468288) (lf 65426781003847) (lf 65426781003847)) (node (lf 8121147479) (lf 1044957721042681906) (lf 8121147479) (lf 8121147479))) (node (node (lf 84628054252196339615170568) (lf 1134996726765027356) (lf 8560118003799113007142) (lf 84628054252196339615170568)) (node (lf 103916399648923) (lf 8855256896282189807644) (lf 103916399648923) (lf 103916399648923)) (node (lf 1843423) (lf 8265105231896812109908) (lf 1843423) (lf 1843423)) (node (lf 1007711) (lf 108864469598278) (lf 1007711) (lf 1007711))) (node (node (lf 1564815) (lf 1080943082922508304) (lf 7231970454783723536440) (lf 1564815)) (node (lf 15369674949) (lf 116559507521576) (lf 15369674949) (lf 15369674949)) (node (lf 16577798375) (lf 1062924286098661384) (lf 16577798375) (lf 16577798375)) (node (lf 3408153) (lf 1062968272133914712) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1335431) (lf 3162407) (lf 1099008066416705644) (lf 1335431)) (node (lf 1008911880453062800) (lf 8264898028930557345808) (lf 909828285973217336) (lf 1008911880453062800)) (node (lf 1663051) (lf 9298239969427482083368) (lf 1663051) (lf 1663051)) (node (lf 132506789388457) (lf 108864469516300) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11476885643) (lf 3277139) (lf 891813885987192844) (lf 11476885643)) (node (lf 15906349227) (lf 1080943083460100112) (lf 9003074068540780544074) (lf 15906349227)) (node (lf 8929188018558074372242) (lf 8265123229802647207990) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7584161873) (lf 1004418176765280294) (lf 7584161873) (lf 7584161873))) (node (node (lf 46730922074131) (lf 3441023) (lf 7748479269057321205780) (lf 46730922074131)) (node (lf 93696104730989123407855638) (lf 1080980466318344216) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526426865689) (lf 13825409102) (lf 66526426865689) (lf 66526426865689)) (node (lf 113643749955257345633878072) (lf 1062972119954849848) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14698373275) (lf 1135009371618508858) (lf 828755795293700138) (lf 14698373275)) (node (lf 68723839311901) (lf 8265069172313467502620) (lf 68723839311901) (lf 68723839311901)) (node (lf 876647) (lf 1008926171352268890) (lf 876647) (lf 876647)) (node (lf 2105473) (lf 1004418179181199434) (lf 2105473) (lf 2105473)))) (node (node (node (lf 172037) (lf 3408183) (lf 6789149491433807593480) (lf 172037)) (node (lf 127005875314855) (lf 7822239221555506102288) (lf 1044936275599786040) (lf 127005875314855)) (node (lf 1654980) (lf 105564793733166) (lf 1654980) (lf 1654980)) (node (lf 15906726059) (lf 127550328922124) (lf 15906726059) (lf 15906726059))) (node (node (lf 5301985295) (lf 3318163) (lf 111056043720716) (lf 5301985295)) (node (lf 1071961176664227982) (lf 1008898681950502936) (lf 9002984000946279481426) (lf 1071961176664227982)) (node (lf 51133264076821) (lf 8265069188806141919290) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577896691) (lf 93464864358442) (lf 16577896691) (lf 16577896691))) (node (node (lf 954848892909928580) (lf 963859940119330832) (lf 9002920916466635718676) (lf 954848892909928580)) (node (lf 3825655849) (lf 6420223628153316507676) (lf 3825655849) (lf 3825655849)) (node (lf 51133398212635) (lf 138553095848026) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846119099) (lf 891820491177246788) (lf 16846119099) (lf 16846119099))) (node (node (lf 103914386186389) (lf 14631067738) (lf 6936804531906789441586) (lf 103914386186389)) (node (lf 516143) (lf 9298239962830412316700) (lf 516143) (lf 516143)) (node (lf 1990851) (lf 74773166129160) (lf 1990851) (lf 1990851)) (node (lf 17248821441) (lf 118753631862864) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11208302727) (lf 3547567) (lf 7969876220142187741192) (lf 11208302727)) (node (lf 57727112241161) (lf 8265006115321614434320) (lf 1098981670956793916) (lf 57727112241161)) (node (lf 999912930287337614) (lf 8855364992568851546158) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1941739) (lf 1004411578487455764) (lf 1941739) (lf 1941739))) (node (node (lf 44531361882121) (lf 3309929) (lf 747678907372978196) (lf 44531361882121)) (node (lf 1466419) (lf 1080963973643681816) (lf 1466419) (lf 1466419)) (node (lf 134704738771093) (lf 113262583201856) (lf 134704738771093) (lf 134704738771093)) (node (lf 8389566549) (lf 1004411580500721714) (lf 8389566549) (lf 8389566549))) (node (node (lf 13745439023113) (lf 131954482479128) (lf 1062930883168403476) (lf 13745439023113)) (node (lf 106115288719529) (lf 8264925057125391384604) (lf 106115288719529) (lf 106115288719529)) (node (lf 68725987057693) (lf 963883578008715342) (lf 68725987057693) (lf 68725987057693)) (node (lf 139104664527037) (lf 122608700588100) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1319067) (lf 1135039058432458864) (lf 972875381953134642) (lf 1319067)) (node (lf 614467) (lf 102265856147496) (lf 614467) (lf 614467)) (node (lf 15638241477) (lf 1004413776705437704) (lf 15638241477) (lf 15638241477)) (node (lf 3326217) (lf 1044950569250971730) (lf 3326217) (lf 3326217)))) (node (node (node (lf 92918464454791) (lf 3260747) (lf 846758097832804364) (lf 92918464454791)) (node (lf 127554691580040) (lf 8043735258429244735504) (lf 1098986069003305028) (lf 127554691580040)) (node (lf 102158438020456222141603906) (lf 1135002771931463726) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175194343) (lf 1062930883168428052) (lf 16175194343) (lf 16175194343))) (node (node (lf 5570224147) (lf 3252619) (lf 9002812830075578630164) (lf 5570224147)) (node (lf 499763) (lf 13825064984) (lf 499763) (lf 499763)) (node (lf 135804250415303) (lf 8855401031261475225664) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577880279) (lf 1099000916571226162) (lf 16577880279) (lf 16577880279))) (node (node (lf 1946378259) (lf 1080956280485314600) (lf 8560172046994641551398) (lf 1946378259)) (node (lf 102816351084699) (lf 8855274910680699322396) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843297) (lf 981901275053113428) (lf 1843297) (lf 1843297)) (node (lf 2105595) (lf 1004421477447696454) (lf 2105595) (lf 2105595))) (node (node (lf 2214830105) (lf 6715317483540607893520) (lf 9002857885863061717048) (lf 2214830105)) (node (lf 1630279) (lf 131952670539816) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 1099000913752653832) (lf 16040911015) (lf 16040911015)) (node (lf 3375389) (lf 1098997064119607384) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 155653) (lf 3359007) (lf 129749620613212) (lf 155653)) (node (lf 4362346521) (lf 8043483056850111528976) (lf 9002893914660080746552) (lf 4362346521)) (node (lf 12027736546106338197510) (lf 954855488033030184) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1908841) (lf 105014769303564) (lf 1908841) (lf 1908841))) (node (node (lf 92368171745412) (lf 3490127) (lf 972858889278226444) (lf 92368171745412)) (node (lf 1342130966965370923) (lf 8043744265628499492880) (lf 1098987168514834502) (lf 1342130966965370923)) (node (lf 133605092925651) (lf 864791192066850870) (lf 133605092925651) (lf 133605092925651)) (node (lf 16040911055) (lf 1099000914557960212) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403094675) (lf 3539321) (lf 828743700665794580) (lf 10403094675)) (node (lf 466965) (lf 16107044888) (lf 466965) (lf 466965)) (node (lf 9076798002144061472918) (lf 8855446067257749012544) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528440393833) (lf 1004411580903374904) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3959644171) (lf 1135014320159031342) (lf 91265639776294) (lf 3959644171)) (node (lf 9224227824150619963546) (lf 864776898415689756) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 106390194929471084095537232) (lf 1080980466855444564) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 2056439) (lf 1044957722384859206) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1335443) (lf 3195179) (lf 74772964802568) (lf 1335443)) (node (lf 1368103) (lf 7084333429808762830864) (lf 1044936275599687736) (lf 1368103)) (node (lf 12175328519691862294538) (lf 7822239238048180518958) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 131957033582760) (lf 12818448396) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 9887580933094851559428) (lf 3178841) (lf 101161244229644) (lf 9887580933094851559428)) (node (lf 1933500) (lf 10469212184) (lf 118753430536272) (lf 1933500)) (node (lf 48933972369477) (lf 9298239977124063477814) (lf 48933972369477) (lf 48933972369477)) (node (lf 1153054011731837160) (lf 1098969576328912934) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1677893637) (lf 89619861536784) (lf 882786896194338836) (lf 1677893637)) (node (lf 101717107859607) (lf 1135024762163740696) (lf 101717107859607) (lf 101717107859607)) (node (lf 123159866687700) (lf 131955623329876) (lf 123159866687700) (lf 123159866687700)) (node (lf 8389615675) (lf 1004410481660166204) (lf 8389615675) (lf 8389615675))) (node (node (lf 51131384569883) (lf 963875884313002048) (lf 7453376411968333201450) (lf 51131384569883)) (node (lf 12685107357) (lf 8855392004271011168284) (lf 12685107357) (lf 12685107357)) (node (lf 1892581) (lf 1135030259722158176) (lf 1892581) (lf 1892581)) (node (lf 8658034801) (lf 122609103241290) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13221666949) (lf 3359035) (lf 8560090965708674318344) (lf 13221666949)) (node (lf 8486285992611741450374) (lf 9297978747454954586128) (lf 882808886426894396) (lf 8486285992611741450374)) (node (lf 1695823) (lf 864786794020339758) (lf 1695823) (lf 1695823)) (node (lf 1941613) (lf 134155384815628) (lf 1941613) (lf 1941613))) (node (node (lf 11745222795) (lf 3490145) (lf 127550328799244) (lf 11745222795)) (node (lf 4362461201) (lf 11677319192) (lf 8707908156658962727000) (lf 4362461201)) (node (lf 51132995510293) (lf 8265105217603160948794) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880243) (lf 1044940128319766570) (lf 16577880243) (lf 16577880243))) (node (node (lf 5838675991) (lf 89619862323216) (lf 1062930883168305172) (lf 5838675991)) (node (lf 66524279136281) (lf 8264898035527627112476) (lf 66524279136281) (lf 66524279136281)) (node (lf 1126021967331868826) (lf 138554572243056) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 68727329366109) (lf 1004413780731969604) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 103364831715482) (lf 16912769148) (lf 8707691962986127622194) (lf 103364831715482)) (node (lf 1581121) (lf 95668786282536) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 860280996443275272) (lf 7852597349) (lf 7852597349)) (node (lf 3227907) (lf 127556167467088) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13355901063) (lf 3293509) (lf 1062924286098538504) (lf 13355901063)) (node (lf 7046897705) (lf 116557896908816) (lf 972885277557784644) (lf 7046897705)) (node (lf 62127843434513) (lf 8265105211006091182126) (lf 62127843434513) (lf 62127843434513)) (node (lf 16980517101) (lf 122605479264276) (lf 16980517101) (lf 16980517101))) (node (node (lf 82209907356971112272592904) (lf 3260781) (lf 7453250299084138692628) (lf 82209907356971112272592904)) (node (lf 102816619585683) (lf 981886979388424216) (lf 102816619585683) (lf 102816619585683)) (node (lf 9002984002601856041108) (lf 131954281152576) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 138554908754148) (lf 945860937054306354) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 48929945329673) (lf 864780749122306076) (lf 7453250308979743342630) (lf 48929945329673)) (node (lf 12886417576) (lf 7084369465202851627036) (lf 12886417576) (lf 12886417576)) (node (lf 12839492372788973043740) (lf 9298140911126400680014) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1139548161054703804) (lf 1062957271447494724) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1269911) (lf 819734300642705424) (lf 9002956961756329164850) (lf 1269911)) (node (lf 1728707) (lf 105564391079976) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 972852292678778888) (lf 1892455) (lf 1892455)) (node (lf 3326221) (lf 1098993765584724050) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1106053) (lf 3522847) (lf 1062977068226936936) (lf 1106053)) (node (lf 6510092321) (lf 9297861653864642740240) (lf 7969885253729721565240) (lf 6510092321)) (node (lf 127007486173319) (lf 9298122875837170237480) (lf 127007486173319) (lf 127007486173319)) (node (lf 13282196226605860044900) (lf 105015708942348) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1006739467) (lf 3244369) (lf 1098969576328445964) (lf 1006739467)) (node (lf 11745452171) (lf 9298122862643030704144) (lf 9003074066341757288518) (lf 11745452171)) (node (lf 133604958691475) (lf 131953610063926) (lf 133604958691475) (lf 133604958691475)) (node (lf 1974385) (lf 1004403883113906214) (lf 1974385) (lf 1974385))) (node (node (lf 14161207443) (lf 3391869) (lf 8560117993903508357140) (lf 14161207443)) (node (lf 958525) (lf 981897974504865816) (lf 958525) (lf 958525)) (node (lf 66526426882133) (lf 9298239982621621616704) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528305946681) (lf 101161445752888) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10537361547) (lf 1080963977066709046) (lf 8560262118987189125158) (lf 10537361547)) (node (lf 35738222026781) (lf 119857237147676) (lf 35738222026781) (lf 35738222026781)) (node (lf 140752589668568) (lf 981902374564741206) (lf 140752589668568) (lf 140752589668568)) (node (lf 2023663) (lf 1098987173548294214) (lf 2023663) (lf 2023663)))) (node (node (node (lf 872488965) (lf 3244337) (lf 666607517010395144) (lf 872488965)) (node (lf 10847144912193109426215) (lf 8264925050528321617936) (lf 945857082992246840) (lf 10847144912193109426215)) (node (lf 13893197963) (lf 819750797746552878) (lf 13893197963) (lf 13893197963)) (node (lf 7315742763) (lf 122609640030220) (lf 7315742763) (lf 7315742763))) (node (node (lf 1206980094170578948) (lf 3440987) (lf 882808885621522444) (lf 1206980094170578948)) (node (lf 7449468967) (lf 1008892084880637976) (lf 127550328897616) (lf 7449468967)) (node (lf 64327672045651) (lf 116560715481146) (lf 64327672045651) (lf 64327672045651)) (node (lf 140753663525096) (lf 882810541734133802) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 83418980732527781374738436) (lf 837759150552727568) (lf 891794095449096212) (lf 83418980732527781374738436)) (node (lf 7010591510958326464662) (lf 1135026961187029016) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15034163414) (lf 123159664394326) (lf 15034163414) (lf 15034163414)) (node (lf 16980599019) (lf 103360469008444) (lf 16980599019) (lf 16980599019))) (node (node (lf 51129237020685) (lf 1080969474624847936) (lf 9002920928561263624234) (lf 51129237020685)) (node (lf 16980123837) (lf 8265123215508996046876) (lf 16980123837) (lf 16980123837)) (node (lf 1876131) (lf 122608163479612) (lf 1876131) (lf 1876131)) (node (lf 8657969217) (lf 1062960569982378058) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2617319431) (lf 3522875) (lf 8560117987306438590472) (lf 2617319431)) (node (lf 335911) (lf 8264979093723850162192) (lf 972880879511273532) (lf 335911)) (node (lf 43435743043599) (lf 117659421818926) (lf 43435743043599) (lf 43435743043599)) (node (lf 1639378441600868458) (lf 860285395295158292) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 13892968591) (lf 3195235) (lf 1098993765584617484) (lf 13892968591)) (node (lf 7583834153) (lf 1080959575597105176) (lf 9003074085033454960744) (lf 7583834153)) (node (lf 134704738771155) (lf 981886981401952314) (lf 134704738771155) (lf 134704738771155)) (node (lf 9224480056519836713138) (lf 860288695843356722) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5838921751) (lf 89620666875928) (lf 8707809040083765051412) (lf 5838921751)) (node (lf 3825541145) (lf 6862972507520915324956) (lf 3825541145) (lf 3825541145)) (node (lf 68725987057755) (lf 8265096221399022469198) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658288700) (lf 122608700489796) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 270359) (lf 119857707155546) (lf 9002857882564526833714) (lf 270359)) (node (lf 141300197728441) (lf 9297942731852075089960) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315693637) (lf 882810539452432392) (lf 7315693637) (lf 7315693637)) (node (lf 3318163) (lf 129749620613200) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13745036271623) (lf 3227975) (lf 972852292477452296) (lf 13745036271623)) (node (lf 7046766601) (lf 131951059927056) (lf 1098986069003206724) (lf 7046766601)) (node (lf 12396716473473078771728) (lf 8265123225404600696878) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1941733) (lf 972882532805312532) (lf 1941733) (lf 1941733))) (node (node (lf 10738606222) (lf 3457393) (lf 6789203541226405904404) (lf 10738606222)) (node (lf 837769598262853778) (lf 12885426200) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 48934106587207) (lf 8043708263219759530048) (lf 48934106587207) (lf 48934106587207)) (node (lf 138554908639444) (lf 105015306584114) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 84626873552489231146975240) (lf 1008892084880957468) (lf 828753596270444582) (lf 84626873552489231146975240)) (node (lf 94905178124558541550665754) (lf 7896026204447548293148) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778331) (lf 9298239990318203011150) (lf 778331) (lf 778331)) (node (lf 1056863) (lf 909835989198389318) (lf 1056863) (lf 1056863))) (node (node (lf 1237135) (lf 954842291477086224) (lf 1098976173398655026) (lf 1237135)) (node (lf 1459221259480481796) (lf 864783495485456424) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7047274535) (lf 1044940126038065160) (lf 7047274535) (lf 7047274535)) (node (lf 3293461) (lf 122610042765400) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1597573) (lf 3260709) (lf 1099005860212703327) (lf 1597573)) (node (lf 12953329809) (lf 7084306408210998558736) (lf 909828285167910968) (lf 12953329809)) (node (lf 1035941177349128326) (lf 1008898683561574440) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13282196226605860044840) (lf 107764957872140) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 5033385995) (lf 3162451) (lf 1098971775351734284) (lf 5033385995)) (node (lf 15771984011) (lf 8855446040869469945872) (lf 9002956974950468698186) (lf 15771984011)) (node (lf 133605361344659) (lf 8855392018564662329398) (lf 133605361344659) (lf 133605361344659)) (node (lf 7584194665) (lf 1004413778718703654) (lf 7584194665) (lf 7584194665))) (node (node (lf 7748434236364146507923) (lf 3359103) (lf 7305757411287486660628) (lf 7748434236364146507923)) (node (lf 31339772796967) (lf 1135020364117164056) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526426882073) (lf 119860592590926) (lf 66526426882073) (lf 66526426882073)) (node (lf 113643749955258445950812216) (lf 1004421476508172344) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14698111123) (lf 12482797626) (lf 7453286339975785627690) (lf 14698111123)) (node (lf 68723570860061) (lf 138548935098396) (lf 68723570860061) (lf 68723570860061)) (node (lf 843877) (lf 1080981566367072342) (lf 843877) (lf 843877)) (node (lf 1958079) (lf 111057050402890) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1409392645) (lf 3424565) (lf 8559955857719852957704) (lf 1409392645)) (node (lf 96218610196615) (lf 6863008529720864587792) (lf 8560262128882793775160) (lf 96218610196615)) (node (lf 8634058124478159274122) (lf 8855274920576303972398) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040960235) (lf 6376095756) (lf 16040960235) (lf 16040960235))) (node (node (lf 5301739535) (lf 3277149) (lf 107757508788236) (lf 5301739535)) (node (lf 855780147877691534) (lf 783718697226534936) (lf 1099005860212703312) (lf 855780147877691534)) (node (lf 64327135158293) (lf 131953878499386) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986896979) (lf 909832139498405930) (lf 7986896979) (lf 7986896979))) (node (node (lf 954848892909928580) (lf 13087408144) (lf 7748542319452104507412) (lf 954848892909928580)) (node (lf 9076653868811560468630) (lf 131949449314328) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 67626206978131) (lf 123159932829786) (lf 67626206978131) (lf 67626206978131)) (node (lf 16846315707) (lf 122608163717180) (lf 16846315707) (lf 16846315707))) (node (node (lf 85837127663781805736280084) (lf 1135012670153392192) (lf 1098971775352045610) (lf 85837127663781805736280084)) (node (lf 532543) (lf 8855446047466539712540) (lf 532543) (lf 532543)) (node (lf 1892515) (lf 122610042732607) (lf 1892515) (lf 1892515)) (node (lf 17249050817) (lf 115461539381328) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 79187223900077411688054791) (lf 3440961) (lf 7969840191345168711688) (lf 79187223900077411688054791)) (node (lf 3825541159) (lf 7822284257551779889168) (lf 1098981670956695612) (lf 3825541159)) (node (lf 113813078204559) (lf 11677925422) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175177963) (lf 882810540257738772) (lf 16175177963) (lf 16175177963))) (node (node (lf 1140973577) (lf 3342691) (lf 1099008059235991564) (lf 1140973577)) (node (lf 1369155863667130408) (lf 864791188308672536) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 134704470319253) (lf 9298167921729048674362) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727597867093) (lf 882803389875388466) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14429642887) (lf 1335320) (lf 8707836061681529323540) (lf 14429642887)) (node (lf 66524816023593) (lf 7822203199355556839452) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725718605853) (lf 8043744299713359953998) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067180221) (lf 972885278027612228) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 778267) (lf 123158389522528) (lf 9002902918560800620594) (lf 778267)) (node (lf 1153027620231119008) (lf 8264961092519480180776) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 827461) (lf 1004411577682149384) (lf 827461) (lf 827461)) (node (lf 3211529) (lf 1004421478253002834) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9740061028098481635332) (lf 3162443) (lf 9003056017858387312648) (lf 9740061028098481635332)) (node (lf 128105521160329) (lf 8855364976076177129488) (lf 972885277826285636) (lf 128105521160329)) (node (lf 63228026216531) (lf 9298167915131978907694) (lf 63228026216531) (lf 63228026216531)) (node (lf 7584210991) (lf 122605479362580) (lf 7584210991) (lf 7584210991))) (node (node (lf 1812111379) (lf 3195253) (lf 7969795161945964691476) (lf 1812111379)) (node (lf 8929061901273685835922) (lf 1080969471201902616) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 47834326425623) (lf 954868682172563520) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147447) (lf 1062972119552196658) (lf 8121147447) (lf 8121147447))) (node (node (lf 84628054252200188107210760) (lf 783718705078321192) (lf 8707691956389057855526) (lf 84628054252200188107210760)) (node (lf 138001394393267) (lf 9297978754052024352796) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827035) (lf 963886876543598676) (lf 1827035) (lf 1827035)) (node (lf 974959) (lf 108858027147334) (lf 974959) (lf 974959))) (node (node (lf 1826959) (lf 79172890460176) (lf 846777890384609336) (lf 1826959)) (node (lf 14295801989) (lf 117659019165736) (lf 14295801989) (lf 14295801989)) (node (lf 15638257863) (lf 1062972116733624328) (lf 15638257863) (lf 15638257863)) (node (lf 3424537) (lf 1062968266563772504) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1597575) (lf 3211559) (lf 666607512983797768) (lf 1597575)) (node (lf 1368227) (lf 8855193839290336739344) (lf 9002920936257845018680) (lf 1368227)) (node (lf 58829979639883) (lf 1134999473396580392) (lf 58829979639883) (lf 58829979639883)) (node (lf 131957033582820) (lf 108858027065356) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 13624500363) (lf 3342675) (lf 909828284765110284) (lf 13624500363)) (node (lf 1540266) (lf 9298239956233342550032) (lf 972892974139195472) (lf 1540266)) (node (lf 8929206032956583854226) (lf 8855446061760190873654) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 111225898279995991999184976) (lf 1004421475300212774) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1946329107) (lf 3506559) (lf 7969840197942238478356) (lf 1946329107)) (node (lf 93696104730989123407757334) (lf 1135023662652096536) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526963769369) (lf 138552290541646) (lf 66526963769369) (lf 66526963769369)) (node (lf 2056315) (lf 1098983324787834936) (lf 2056315) (lf 2056315))) (node (node (lf 8043618171440365453450) (lf 12886237248) (lf 7969822195638356869162) (lf 8043618171440365453450)) (node (lf 8389107741) (lf 8855364982673246896156) (lf 8389107741) (lf 8389107741)) (node (lf 942183) (lf 9298167939321234718810) (lf 942183) (lf 942183)) (node (lf 8658067577) (lf 972888583004946506) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4630683653) (lf 3424567) (lf 747672310303211528) (lf 4630683653)) (node (lf 100617059360903) (lf 7896026197850478526480) (lf 1062950674377703480) (lf 100617059360903)) (node (lf 15839346884) (lf 7822284274044454305838) (lf 15839346884) (lf 15839346884)) (node (lf 16040943819) (lf 127558314950668) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731956875) (lf 3375457) (lf 1098989367538040844) (lf 9731956875)) (node (lf 8781505959233624260750) (lf 1080956277062172696) (lf 1098993765584699474) (lf 8781505959233624260750)) (node (lf 64327403610181) (lf 8265096210403906191418) (lf 64327403610181) (lf 64327403610181)) (node (lf 16846332147) (lf 1004418177033715754) (lf 16846332147) (lf 16846332147))) (node (node (lf 116558702747780) (lf 963877532305375248) (lf 945837291111841812) (lf 116558702747780)) (node (lf 3825655833) (lf 7084306414808068325404) (lf 3825655833) (lf 3825655833)) (node (lf 104576584825608357357895706) (lf 131956428636256) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9298289549712696230074) (lf 891820484734795844) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 103914654638229) (lf 15033720928) (lf 7231952437086679138354) (lf 103914654638229)) (node (lf 1581247) (lf 1134992876326813724) (lf 1581247) (lf 1581247)) (node (lf 1990819) (lf 860268901815189512) (lf 1990819) (lf 1990819)) (node (lf 1157563658807279808) (lf 122610042732624) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 13355786375) (lf 3178821) (lf 8560172030501967134728) (lf 13355786375)) (node (lf 466985) (lf 8855301925681393827856) (lf 8707908141265799938108) (lf 466985)) (node (lf 1071978770998050958) (lf 927837188803641390) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 139104396091621) (lf 909808494965243924) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 2214731789) (lf 3342697) (lf 7969741118750436147220) (lf 2214731789)) (node (lf 3959873587) (lf 100063611633688) (lf 3959873587) (lf 3959873587)) (node (lf 134704470204565) (lf 116561118134336) (lf 134704470204565) (lf 134704470204565)) (node (lf 112434676557187077582389332) (lf 1004413779524010034) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 48929945346069) (lf 138549404860440) (lf 1098959680724238356) (lf 48929945346069)) (node (lf 105565532897448) (lf 8855220867485170778140) (lf 105565532897448) (lf 105565532897448)) (node (lf 68725718556701) (lf 9298122896727891165262) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153060609606975724) (lf 1044942878508122180) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1319063) (lf 138549404860536) (lf 97862709542962) (lf 1319063)) (node (lf 680003) (lf 7896044225443127574568) (lf 680003) (lf 680003)) (node (lf 16443613413) (lf 105012487913480) (lf 16443613413) (lf 16443613413)) (node (lf 3178765) (lf 1044957723190165586) (lf 3178765) (lf 3178765)))) (node (node (node (lf 92918464454789) (lf 3293515) (lf 882786895388639244) (lf 92918464454789)) (node (lf 1044936279962468488) (lf 8265096187314162008080) (lf 8707908145663846449220) (lf 1044936279962468488)) (node (lf 102157552558725185994768402) (lf 102266795671606) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16175194319) (lf 1062972117538930708) (lf 16175194319) (lf 16175194319))) (node (node (lf 5570256915) (lf 3375481) (lf 6936804515414115024916) (lf 5570256915)) (node (lf 417813) (lf 14227767320) (lf 417813) (lf 417813)) (node (lf 119311441649815) (lf 963875881427320896) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577880247) (lf 860290895269298232) (lf 16577880247) (lf 16577880247))) (node (node (lf 1946378251) (lf 11678277678) (lf 9002902911963730853926) (lf 1946378251)) (node (lf 138001260109995) (lf 9297996768450533867548) (lf 138001260109995) (lf 138001260109995)) (node (lf 53332555800657) (lf 9298140914424935563348) (lf 53332555800657) (lf 53332555800657)) (node (lf 2105591) (lf 108858027245638) (lf 2105591) (lf 2105591))) (node (node (lf 2214830097) (lf 6862891436130552741904) (lf 882806687403638840) (lf 2214830097)) (node (lf 56630687948871) (lf 11275272232) (lf 56630687948871) (lf 56630687948871)) (node (lf 16577781959) (lf 105013292728332) (lf 16577781959) (lf 16577781959)) (node (lf 3391773) (lf 1099000919121363032) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 90119) (lf 3408159) (lf 129757338239068) (lf 90119)) (node (lf 6509830169) (lf 8264843985735028801552) (lf 7453376419664914595896) (lf 6509830169)) (node (lf 12027736550504384708614) (lf 9298113868637915480104) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66527500754985) (lf 93464864047116) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 92368641532038) (lf 3539279) (lf 81370034634764) (lf 92368641532038)) (node (lf 1342130966160039946) (lf 8265105194513416765456) (lf 9002956972751445442630) (lf 1342130966160039946)) (node (lf 118211795902611) (lf 116560447045686) (lf 118211795902611) (lf 118211795902611)) (node (lf 16040911023) (lf 1004396186532397094) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013707411) (lf 3187075) (lf 7748461254658811691028) (lf 12013707411)) (node (lf 958521) (lf 983064) (lf 958521) (lf 958521)) (node (lf 9076798001593970114710) (lf 1008911877701107776) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440295481) (lf 909828284765167672) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 6107389979) (lf 864791194952532022) (lf 1044926379995037734) (lf 6107389979)) (node (lf 9224227823600260169882) (lf 113260167282716) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106390194929471084095537184) (lf 1135023662652391508) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2056431) (lf 1062958376529264710) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1597587) (lf 3326251) (lf 6567707497755597504520) (lf 1597587)) (node (lf 30239724216359) (lf 95667175669776) (lf 1062950674377605176) (lf 30239724216359)) (node (lf 99740291233317385788735498) (lf 7896026214343152943150) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131957033566376) (lf 6375997452) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 9887580933094851559428) (lf 3211609) (lf 1044936275599491084) (lf 9887580933094851559428)) (node (lf 1433647) (lf 927827290380009496) (lf 1044953867785797712) (lf 1433647)) (node (lf 64327403610195) (lf 105565599039546) (lf 64327403610195) (lf 64327403610195)) (node (lf 132507124990184) (lf 1099000915765919782) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 5704458261) (lf 734172510832263184) (lf 7748515297854340235284) (lf 5704458261)) (node (lf 135802102669479) (lf 1008926169741606936) (lf 135802102669479) (lf 135802102669479)) (node (lf 123159866687700) (lf 14228062292) (lf 123159866687700) (lf 123159866687700)) (node (lf 8255332443) (lf 1004411581171810364) (lf 8255332443) (lf 8255332443))) (node (node (lf 51129505521685) (lf 981890282822516800) (lf 9002902914162754109482) (lf 51129505521685)) (node (lf 16980091067) (lf 954848890963263516) (lf 16980091067) (lf 16980091067)) (node (lf 1925349) (lf 1135039055815180400) (lf 1925349) (lf 1925349)) (node (lf 8658034785) (lf 1044946177043005514) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1105927) (lf 3391803) (lf 9002812823478508863496) (lf 1105927)) (node (lf 8486322021408760414342) (lf 102264245534736) (lf 7969876248729490063420) (lf 8486322021408760414342)) (node (lf 44535523139655) (lf 9298023799943902789678) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727060930667) (lf 1004393986301149204) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13892706443) (lf 3514795) (lf 129749620490252) (lf 13892706443)) (node (lf 7583834159) (lf 927837185984806936) (lf 9003074076237361938520) (lf 7583834159)) (node (lf 64327672045589) (lf 8855401027962940342330) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846315731) (lf 1044957720505810986) (lf 16846315731) (lf 16846315731))) (node (node (lf 3691175955) (lf 107212048367632) (lf 1098959680724140052) (lf 3691175955)) (node (lf 4362543145) (lf 8855193845887406506012) (lf 4362543145) (lf 4362543145)) (node (lf 1126021967331803290) (lf 16912449656) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 68727329235005) (lf 107757508788287) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 103364630364308) (lf 1008919577168183374) (lf 9002839868166017318962) (lf 103364630364308)) (node (lf 4362575929) (lf 8264925063722461151272) (lf 4362575929) (lf 4362575929)) (node (lf 7047258181) (lf 860285394489851912) (lf 7047258181) (lf 7047258181)) (node (lf 3252619) (lf 127550328922192) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13356032135) (lf 3342661) (lf 1098953083654373384) (lf 13356032135)) (node (lf 7046766601) (lf 117657408552976) (lf 107758314192964) (lf 7046766601)) (node (lf 62128917192721) (lf 8855401021365870575662) (lf 62128917192721) (lf 62128917192721)) (node (lf 1974509) (lf 945860935041040404) (lf 1974509) (lf 1974509))) (node (node (lf 87970662170760) (lf 3309933) (lf 765693305882492948) (lf 87970662170760)) (node (lf 133603213631667) (lf 1008908577555300376) (lf 133603213631667) (lf 133603213631667)) (node (lf 1098995421161226388) (lf 12885884992) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 138554908754132) (lf 1004418177570586674) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 48932092846101) (lf 10940022812) (lf 801731998506172454) (lf 48932092846101)) (node (lf 1531963) (lf 100066027552796) (lf 1531963) (lf 1531963)) (node (lf 12839492374438441811996) (lf 1008919574282502222) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1153060609204256956) (lf 1098986074036666436) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 1269903) (lf 837748699420622864) (lf 9002983983354093436978) (lf 1269903)) (node (lf 1613893) (lf 7822284270745919422504) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 1004421473286946824) (lf 7449944167) (lf 7449944167)) (node (lf 3457297) (lf 1099000918718709842) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1138821) (lf 3178789) (lf 1062977062656868447) (lf 1138821)) (node (lf 10805813393) (lf 6420223621556246741008) (lf 891813887463702584) (lf 10805813393)) (node (lf 127008023044231) (lf 8265123222106065813544) (lf 127008023044231) (lf 127008023044231)) (node (lf 108807751488355205487820840) (lf 122607894986764) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 2885787659) (lf 3260753) (lf 909820588183601164) (lf 2885787659)) (node (lf 15772016811) (lf 8265123208911926280208) (lf 972888576092667978) (lf 15772016811)) (node (lf 133605361377491) (lf 12214796342) (lf 133605361377491) (lf 133605361377491)) (node (lf 62129856946281) (lf 1004406082137194534) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12013756563) (lf 3416479) (lf 8707691946493453205524) (lf 12013756563)) (node (lf 958485) (lf 1008919572671741976) (lf 958485) (lf 958485)) (node (lf 48934106603545) (lf 1135012667536113728) (lf 48934106603545) (lf 48934106603545)) (node (lf 66527500640313) (lf 122607895183416) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12550643867) (lf 1135007172595253302) (lf 9002983976757023670310) (lf 12550643867)) (node (lf 68723839311931) (lf 123155772080156) (lf 68723839311931) (lf 68723839311931)) (node (lf 123709958062240) (lf 9298140915524447191126) (lf 123709958062240) (lf 123709958062240)) (node (lf 2023647) (lf 1098987168514957382) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1409359877) (lf 3162419) (lf 7748299118475156291592) (lf 1409359877)) (node (lf 10847144907794660253702) (lf 8855220860888101011472) (lf 8707809059874974351416) (lf 10847144907794660253702)) (node (lf 15772377291) (lf 9297978763947629002798) (lf 15772377291) (lf 15772377291)) (node (lf 7449960491) (lf 118760074313740) (lf 7449960491) (lf 7449960491))) (node (node (lf 1206980094371930116) (lf 3178845) (lf 103359462211596) (lf 1206980094371930116)) (node (lf 91277957943849737030778894) (lf 1080949679992307736) (lf 129749620588624) (lf 91277957943849737030778894)) (node (lf 51132995624981) (lf 117660227125306) (lf 51132995624981) (lf 51132995624981)) (node (lf 1990771) (lf 1004410480452206634) (lf 1990771) (lf 1990771))) (node (node (lf 117108525670547) (lf 864780748316999696) (lf 7969885233938512265236) (lf 117108525670547)) (node (lf 9076653869361651925158) (lf 1080987063388209176) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15034163412) (lf 131955757547606) (lf 15034163412) (lf 15034163412)) (node (lf 16980599003) (lf 1004418178241675324) (lf 16980599003) (lf 16980599003))) (node (node (lf 51131384569877) (lf 105564055994432) (lf 972870983906623530) (lf 51131384569877)) (node (lf 139101174472861) (lf 8855419025868775440412) (lf 139101174472861) (lf 139101174472861)) (node (lf 1925351) (lf 122608700391487) (lf 1925351) (lf 1925351)) (node (lf 8657838145) (lf 1062972121162809418) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4764803079) (lf 3350935) (lf 9002839845076273135624) (lf 4764803079)) (node (lf 3825541159) (lf 837748703581650960) (lf 103360267681852) (lf 3825541159)) (node (lf 100949364644900102929465358) (lf 119858445107246) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1639378441399517284) (lf 1004400583371014164) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 7600842263877932630150) (lf 3228003) (lf 1062968266563715084) (lf 7600842263877932630150)) (node (lf 7583637521) (lf 95665565057048) (lf 7583637521) (lf 7583637521)) (node (lf 119311307530389) (lf 9298140900131284402234) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007157) (lf 1004403883919212594) (lf 2007157) (lf 2007157))) (node (node (lf 12282159251) (lf 107214061027352) (lf 9002956945263654748180) (lf 12282159251)) (node (lf 8120639529) (lf 7084333436405832597532) (lf 8120639529) (lf 8120639529)) (node (lf 53332555816989) (lf 8855392031758801862734) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672121417788) (lf 945863686705791044) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 778273) (lf 119859854639194) (lf 882803388868755506) (lf 778273)) (node (lf 869299194305118368) (lf 7084369471799921393704) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 893029) (lf 882780300131205128) (lf 893029) (lf 893029)) (node (lf 3326211) (lf 134148203995216) (lf 3326211) (lf 3326211)))) (node (node (node (lf 22541666230281) (lf 3260743) (lf 8560262102494514708488) (lf 22541666230281)) (node (lf 101716168335497) (lf 9664659472) (lf 7969939303522319876164) (lf 101716168335497)) (node (lf 1513271053890756624) (lf 981880384332185646) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 2072813) (lf 972858889748545556) (lf 2072813) (lf 2072813))) (node (node (lf 87970662170760) (lf 3482023) (lf 6936777493816350752788) (lf 87970662170760)) (node (lf 1089973376620322978) (lf 954868679756480536) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 65426915254343) (lf 8855365002464456196160) (lf 65426915254343) (lf 65426915254343)) (node (lf 8121147507) (lf 122607492628530) (lf 8121147507) (lf 8121147507))) (node (node (lf 84628054144109948558278664) (lf 1080953531236483100) (lf 7969822193439333613606) (lf 84628054144109948558278664)) (node (lf 94905178124558541550600218) (lf 8043600157037493141532) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778327) (lf 1135020364117508174) (lf 778327) (lf 778327)) (node (lf 1007735) (lf 909835982755938374) (lf 1007735) (lf 1007735))) (node (node (lf 1564823) (lf 963849490866044944) (lf 9003056040948131495986) (lf 1564823)) (node (lf 11953940565910645915652) (lf 9298023796645367906344) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6912794663) (lf 1044909887320743944) (lf 6912794663) (lf 6912794663)) (node (lf 3326229) (lf 1044953867785855064) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1138823) (lf 3309861) (lf 1099005867393450088) (lf 1138823)) (node (lf 15100813457) (lf 92368640737296) (lf 7748542339243313807416) (lf 15100813457)) (node (lf 1035945575395639430) (lf 9298167911833444024360) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13282196226605860028456) (lf 107758515421196) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 5033517067) (lf 3195219) (lf 97861903990796) (lf 5033517067)) (node (lf 102816082649227) (lf 1008885489422041104) (lf 9002983996548232970314) (lf 102816082649227)) (node (lf 8929206034056162730178) (lf 8265105215404137693238) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7584194641) (lf 91265841102886) (lf 7584194641) (lf 7584194641))) (node (node (lf 1220629) (lf 3383707) (lf 7453331363877431509012) (lf 1220629)) (node (lf 93694038668630720082395158) (lf 981901273039798296) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 66526963769429) (lf 123159127523406) (lf 66526963769429) (lf 66526963769429)) (node (lf 113643491687329514818043960) (lf 1044940129259290680) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12550627467) (lf 1080966176089964602) (lf 9002812842170206535722) (lf 12550627467)) (node (lf 4362575901) (lf 7896134290838605381660) (lf 4362575901) (lf 4362575901)) (node (lf 876645) (lf 1135024762164019286) (lf 876645) (lf 876645)) (node (lf 1827007) (lf 122609103142986) (lf 1827007) (lf 1827007)))) (node (node (node (lf 106501) (lf 3506485) (lf 9002677715489687502856) (lf 106501)) (node (lf 127005338443943) (lf 7084369458605781860368) (lf 8707836081472738623544) (lf 127005338443943)) (node (lf 15906463941) (lf 837765196256067630) (lf 15906463941) (lf 15906463941)) (node (lf 16846266603) (lf 14966030348) (lf 16846266603) (lf 16846266603))) (node (node (lf 5301723147) (lf 3293533) (lf 972885277557686284) (lf 5301723147)) (node (lf 1071961176664260774) (lf 864783491727163416) (lf 1099008059235991632) (lf 1071961176664260774)) (node (lf 51133264076869) (lf 12483231802) (lf 51133264076869) (lf 51133264076869)) (node (lf 7718199347) (lf 1004413778987139114) (lf 7718199347) (lf 7718199347))) (node (node (lf 116558702747794) (lf 927831143100301328) (lf 7969903248337021779988) (lf 116558702747794)) (node (lf 1515577) (lf 1135039055815114776) (lf 1515577) (lf 1515577)) (node (lf 51133398278171) (lf 131956025983066) (lf 51133398278171) (lf 51133398278171)) (node (lf 16846250203) (lf 1044957721713770556) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127663781805736280076) (lf 13825761358) (lf 972870984175124522) (lf 85837127663781805736280076)) (node (lf 516155) (lf 9298167905236374257692) (lf 516155) (lf 516155)) (node (lf 1990891) (lf 127558314950719) (lf 1990891) (lf 1990891)) (node (lf 17248952545) (lf 115455096930384) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 9597689991) (lf 3506497) (lf 9002857859474782650376) (lf 9597689991)) (node (lf 2751782921) (lf 7896071233846752313360) (lf 8560262131081817030716) (lf 2751782921)) (node (lf 131405532684431) (lf 138550143057966) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175177963) (lf 882786897200971796) (lf 16175177963) (lf 16175177963))) (node (node (lf 44531361898505) (lf 3178857) (lf 6567788569145960087572) (lf 44531361898505)) (node (lf 1369155862459121680) (lf 12214255640) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 134704738771141) (lf 1080966173204283450) (lf 134704738771141) (lf 134704738771141)) (node (lf 8389599349) (lf 1004410480989077554) (lf 8389599349) (lf 8389599349))) (node (node (lf 14429905047) (lf 123156241842200) (lf 9002983966861419020308) (lf 14429905047)) (node (lf 66524816023577) (lf 7895990175650529263644) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725987057749) (lf 8265105228598277226574) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224719037) (lf 1004421477313478724) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 778263) (lf 1135030262339436640) (lf 9002920932959310135346) (lf 778263)) (node (lf 565315) (lf 8855256902879259574312) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 909832137216704520) (lf 15906709733) (lf 15906709733)) (node (lf 3227913) (lf 115455097012306) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9740061028098951421958) (lf 3195211) (lf 9003074032256896827400) (lf 9740061028098951421958)) (node (lf 101166412513416) (lf 9298086833846011674640) (lf 8707836088069808390212) (lf 101166412513416)) (node (lf 50033618214931) (lf 1080959576134516782) (lf 50033618214931) (lf 50033618214931)) (node (lf 7449731119) (lf 1044916484390510612) (lf 7449731119) (lf 7449731119))) (node (node (lf 3422724115) (lf 3228021) (lf 8560090972305744085012) (lf 3422724115)) (node (lf 466995) (lf 105561169854488) (lf 466995) (lf 466995)) (node (lf 103367511432038939215052822) (lf 9298113881832055013440) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986798647) (lf 1098983324385181746) (lf 7986798647) (lf 7986798647))) (node (node (lf 84628054252200188107194376) (lf 864783498371137576) (lf 9002857875967457067046) (lf 84628054252200188107194376)) (node (lf 103916399583387) (lf 7084387479601361141788) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827031) (lf 9298122900026426048596) (lf 1827031) (lf 1827031)) (node (lf 974943) (lf 122608834707526) (lf 974943) (lf 974943))) (node (node (lf 8191210140627507527822) (lf 1134986279256260624) (lf 7969840217733447778360) (lf 8191210140627507527822)) (node (lf 15369543813) (lf 119858042454056) (lf 15369543813) (lf 15369543813)) (node (lf 15638257831) (lf 1098983321566609416) (lf 15638257831) (lf 15638257831)) (node (lf 3490073) (lf 1062972122102333528) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1204363) (lf 3227943) (lf 828737101985054728) (lf 1204363)) (node (lf 1400995) (lf 756683910288834576) (lf 945857082321141816) (lf 1400995)) (node (lf 12175328519692063694914) (lf 6863008546213539004462) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1080992019110461608) (lf 122608834625548) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 909820593553129611) (lf 3359063) (lf 101160438923276) (lf 909820593553129611)) (node (lf 15839232170) (lf 1134986279257047056) (lf 115454895603792) (lf 15839232170)) (node (lf 8929206034056095482002) (lf 1008906380142968886) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 132507192107241) (lf 122606687322150) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 46731190509587) (lf 3539327) (lf 846758099980615700) (lf 46731190509587)) (node (lf 101717107957927) (lf 981902372551442456) (lf 101717107957927) (lf 101717107957927)) (node (lf 12691900407449987498068) (lf 117661971955796) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 8389615731) (lf 1098979471933562936) (lf 8389615731) (lf 8389615731))) (node (node (lf 1286173) (lf 12885450816) (lf 7453331375972059414570) (lf 1286173)) (node (lf 12953559227) (lf 9298086840443081441308) (lf 12953559227) (lf 12953559227)) (node (lf 843843) (lf 9298239996915272777818) (lf 843843) (lf 843843)) (node (lf 8658067569) (lf 972888576562495562) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 565253) (lf 3473719) (lf 8560036922513145774088) (lf 565253)) (node (lf 127005875364007) (lf 8264961079325340647440) (lf 1098979471933538360) (lf 127005875364007)) (node (lf 1933514) (lf 7896071250339426730030) (lf 1933514) (lf 1933514)) (node (lf 16040943787) (lf 129749620613132) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731956871) (lf 3408225) (lf 115454224498700) (lf 9731956871)) (node (lf 4362461225) (lf 819750793317302296) (lf 9003074072938827055186) (lf 4362461225)) (node (lf 48933972254741) (lf 8855392020763685584954) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662547) (lf 972882534281707562) (lf 16443662547) (lf 16443662547))) (node (node (lf 1237015) (lf 981874338628845584) (lf 972858889278717972) (lf 1237015)) (node (lf 8120639543) (lf 92369446043676) (lf 8120639543) (lf 8120639543)) (node (lf 138003407855819) (lf 15033368672) (lf 138003407855819) (lf 138003407855819)) (node (lf 2072701) (lf 1004411581708681284) (lf 2072701) (lf 2072701))) (node (node (lf 846764701413228692) (lf 15033983072) (lf 7305739413381651562546) (lf 846764701413228692)) (node (lf 1564859) (lf 6715398561528040243240) (lf 1564859) (lf 1564859)) (node (lf 8929278100447367282850) (lf 666607518017028104) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162371) (lf 12818546768) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208351879) (lf 3195205) (lf 972852292208951304) (lf 11208351879)) (node (lf 335881) (lf 864770301345923088) (lf 891820483728162884) (lf 335881)) (node (lf 1071978770998018190) (lf 8265096203806836424750) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175177957) (lf 1004413777510744084) (lf 16175177957) (lf 16175177957))) (node (node (lf 44532435656717) (lf 3178861) (lf 9002758786880050085908) (lf 44532435656717)) (node (lf 3959840787) (lf 864793387331960856) (lf 3959840787) (lf 3959840787)) (node (lf 1098997070630109380) (lf 117660629778496) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 139104664576213) (lf 105015306485810) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 18143619751945) (lf 138546787147800) (lf 8707908119275567382548) (lf 18143619751945)) (node (lf 105565532897448) (lf 783712105122873372) (lf 105565532897448) (lf 105565532897448)) (node (lf 12839492374438441861204) (lf 8265123242996786741326) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9445872513900345131196) (lf 1044942872669577284) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1319055) (lf 702640708586242064) (lf 1044932977064804402) (lf 1319055)) (node (lf 1614019) (lf 8264979106917989695528) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 74773166686216) (lf 15906676933) (lf 15906676933)) (node (lf 3195149) (lf 1062964968028889170) (lf 3195149) (lf 3195149)))) (node (node (node (lf 756683911430455428) (lf 3342667) (lf 909808493555515404) (lf 756683911430455428)) (node (lf 1044936279962468488) (lf 8855391997673941401616) (lf 9003074065242245660740) (lf 1044936279962468488)) (node (lf 102158438002440724053245970) (lf 8855274924974350483510) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194287) (lf 1098959680724000788) (lf 16175194287) (lf 16175194287))) (node (node (lf 5570453523) (lf 3424633) (lf 7231952420594004721684) (lf 5570453523)) (node (lf 958515) (lf 14362001432) (lf 958515) (lf 958515)) (node (lf 9076798002144061571270) (lf 8855419045659984740416) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577781975) (lf 882810542673657912) (lf 16577781975) (lf 16577781975))) (node (node (lf 3959660571) (lf 13087653934) (lf 9002920926362240368678) (lf 3959660571)) (node (lf 7010609527555859234970) (lf 105563585773596) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 70925010313305) (lf 8855446078252865290324) (lf 70925010313305) (lf 70925010313305)) (node (lf 2105583) (lf 122608834805830) (lf 2105583) (lf 2105583))) (node (node (lf 4362346525) (lf 7084252365015470014480) (lf 7969876246530466807864) (lf 4362346525)) (node (lf 47834057990151) (lf 138549740404776) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577781927) (lf 81370235961356) (lf 16577781927) (lf 16577781927)) (node (lf 3440925) (lf 127556167467100) (lf 3440925) (lf 3440925)))))))
set_option maxRecDepth 524288 in
private def p34748 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf9424d47d991761f629d5c04101094ea61f085f508294e9e85c90bd088e4322121c21d0bee090a1c2c3bf07094e961df873107094e8e0c781c4a7431e7436b874ca73f083c07642bb87860aea9cec3bd04220f3a9cdc5c70c254e6615b86838d0e1a0c2df43eb87ae0faa9cbc08f05114e5628a85131a7d0f563dd83d4a72714549c8cc5519ce0b14537538fa60a1f7280fc0e101c6407a9c6c79f0e9941c637386bf09c1219645d88648fdb22ec3f6506b8bba1d6c37247ef909e1fba834d069098e12bc8355069a0d212d4838538b8b5e16c439e52eb8c024baa9c4c12b03694e1e28b8586a70b1eec2c853838f6a1d8a9c0c7bb04320f4a9bfc0c101d94df61d7937b8f6a0f4a9bcc7a307914dde2b587ab08ce16229bac21507a54dce1eb85cd07d94dc604787c2a6df0f842bc85770831164e3dd8592905f025c14340f1920e20ba075c0f103be03aa512c2c3059a28922c9c5730432164a9b6c5d30b9e49fa9b5d36b24d6174495b536b8b96173493653698226127a18dc3b906354d9e3e6885ea6cb00cc1f65363863e4baa9b0c02925de0ba41984829922e20a29afc8bf26bb243c3fe413d8a3a04f29adc72d0e5616fa122c21d04894bae10e92eaa6b30ef41ea5357842a03c222ec579019a11729aac733091215129a9c0c101d54d4642b88c5918e23129a7c729030e0db29a6c575077e1cec3cc534b8d96044c17853498182085407341c98d761ba20e3c1c703b60722194c5a30652193a9a3c5ef00a6101a999c223238701cc3eac8110f9b24243ea43f18cfe1aa2010c021246a176c8ff85d90bae48dc1f890a28043008482580310042412c99992390b821f341eb91c2a6571ec43ae47cd8042412c99992390b821f348e1d1ff0bbe48dc133923324421d1434982230c9a21d699b88128f9b21d443287cd102e00848258267265a428a8cec72f0eb9238e0cf813291b3227c48b87f090eb17041f6482384ce088a3e3c7450c9d1f0e01680db01511f063e388e30c95008601092370b824ccc91c85df23fe4cac43287cd102e23648fb40218c8a1f0c99986050bc621d4010432991be241c46540218c0a191499985e32472428c01b802110461f04407832905fe470a010c7c3243202748ce862d0c0a191499985e301160a241b38020a68b1a54325534381a202029a0c693267f18ac32547c3a66648e43e18041061e44223e1c7c3266648e42d685ab00520c3c17f9109020e470a99ec62d0c951f0e3e18037214523662ef803f23fd1f0e3e188d8a6770fb4327933990c24cde47d88e291b3016c8b785c104a6088a3e1c7c30cda48da3e1c05b22de094c2e088110f86236402e920d0bd64cd634a8610a66717042f091ff07ae00fc99988170f9a21941f653338bc247fc01f85c123ef098411143298bb648d42e085ad0b5616a42d28f131e2a0c3c11191090496099c129830d008a041c825916f05e60bc48fb805b065209141b98029018a07dc0de813287e3191401b92390b8216b42d483d707ce178c999830f23864424186810705e647dc1b38371233a023c316828910461f0442e88df07e21b6c32753338bb20bfc91c53318e06055c19840218b52008400f85e124720bfc17991c290eb177c91b862b07b6178491c85c10b52022c011801f2662442499992330e8a4c3c46f87c110ea10942988533093a48aa999c5df246e18ac1ed85e124721704269923324561d14299930f25f21092998c5e1061e48e2997c017001e0202996c0390baa088a995c3d707d2130c91953298d421a7c3cc53278d921cec17953258e06055c281532390ea241c3ee5321835a02ba98fc1450de64c760ba871926371fdc4638902a633136c04453178cfa1aa298ac1df03ba0aec3c68332a62719fc15d413d8772050c37a831d0e3220e448b88fc826f1cbc2a24089827a004409b40878112003404353118ae6164a328c5f704e20c9403182468c9b19442cb864c8d5b4c2c09946a78d4e1dfc356530f8c56193a986c59b0c214c2e082810303ed1176344845c8ecf0f0c15c47658eca1dec3b352e184424b82984c57908b921c645d8870a60f241c43a48698f8221a2982c90710454c0e4358876a603000c44dc62d050d1f263e4889aa5ff17ac20252fd8f862362435c7c310d54bee43c88fb11314be643a890711bd2096412822e903b242440e42b587860ad243ec7cd10f9209640e890910494bde26c92f49037241c40d52f587be0fe2979c109099e04ea3f3c8ef0fcd4bc60a8815500514bbe0a9814f00510f4e1de83d2a5db1aa42eb86aaa5d7019c12352e98aea10a422e52e7874208441e952e5908a245c48552e3820e0bc25ecc07b00fa00a2376c7830efe0a3415c46e78dda16a43734bcf979e0d2c19c834717b12f3e5e78c8506762fb25e7c33f069e2f3a56ad2e325ca0d4419f8ad4a5cb4b8c642833d15ed4b8e1a5833906922b72920c69b0d2e4902970c1070d820bc296fc1dd03ca071200ec21d003a16cc12452d983be079c0e252d7a5b24b7c96b52d5a5aa0c0c17b91c8a5bf0c1c17b91cca5b30c0c96c52dd8f061dec0c78382a5af4b6496b52db820e00a42dd82f2a5b30c3417d91c6a5af46ec17f91faa4bb1a5c34d925ca5ab470417d91f4a5a70b1c1688a30a5a34b4428b850d1b114b466cd850b1b194076018803b006e4072967c20d0791) (ReplayFast.packedGroup 6 0xccc0f69312a7c74f8c21480cb018e150c2458028a8930644a0454478c8a1102a22c58b27ba05d2a21c13103814e663d5939926ed51063d993f4a87f1cbca08543d9032219aa1dc07d01d550e61e493f302e950de05d845082f705ec0da54358cc216faa19c6670d4d50c63db93f4a85f1cd40c982eb070d50b6060942b85161d9a489d34b0a89200e4018912a853085c06180eea84f061c394836ea84b0b94196542385320a82a10c0c1273d507e02d8244a83b4e642c4541b8bee0912a0cc14502e9505e1098590a82b17d422c54138322151aa08c4830a81503e339844ea81b1914221540b83ce03a2a04c4290a8d501e43a864ea80b10a422e5403818603b2a00c42903361cec2a353ff824606d23b8c77106dd4ff60608766a7f74d7c0db53f9a6a216229fbc5d90c454fd610b8590a7e71fdc42b53f181820a2c9f7c67f0ecd4fb63448766a7d7148c20b53e98bb617d431153c18c8a0a829d8c7c910c54e663a7938791aa22fa1eac3bd07a94e164138804a6f3232c45e53658f9e22f29b0c05700b207da99dc5d70c3d233e0ec88cea64319f422f531f8cfa1a8a98ac667262d4bfe33383f0a5b719fc15b52cf909a2322512c84506d9247e08986cb05e524763a685cb0e9d246e1e0936092330f5c99d42b9843a0ae248bc3c32731245628a931e921f449c9e0490d8f4e4e1a484c03526411f1e2e587c6827b0d1409e490784424b6a480c3c3276123ee1678a2491f315cc9c248f1876a4de2477c3d726c920be319882e91db1ee435448c783c24c5245dc3d925fd22162e491f6884f0f6c21345898ad61622200c3d90801101e1ec8406863b0ee418e442387b6108a18cc3b906310c5e1dc831686d70edc1b542af87760aba42dc3b5259d0f261da83c887db0f5c1f643e987ae0fa223fc3dd08fd100e1ec8402880b0f64202447b87ba11ea23ec3dd08f914f62b6853c889f15c422747e990b61fa242cc85b10b1213642d884c9087216c42141d9918e0762400c8c71001213e46388848fef231c3fb400b909e002a40cc84f10311f9642787e48fb7213c3ed47cb91761f2a45bc8bb116d224645d88908fc722ec3f1405591de0152475c8ef11d9220e4778882820324040804835920220d2450c90111412356487890c908f243c4234833921e20ca465c91711951f3e48b87ce913f245c44f4881922e2202422c917108920e648b883891a723ac47c48b591d622d2455c8eb1155062647d8188916723ec459488d91f6223243cc8fb10f120b647d882c8fc323ec3f048a79212229a445c909111520ae484882a9013241c40447bf920e1efa44ac90711291de648f877891a324643bc48cf923a1de2466c91b0ef1232e48a87788d7323c435c45a391a2168a406c8cf0b45202e46685a29013232c2d1480591aa168a3fcc8d30b45076640581d88fd320340ec47d1901207623e7c80503b106263fc818882031fa408040558fa20152005c7cf00151f2e3e5800a8f8b1f1400547bf8f7e002a3fec2010ad6162445f890f0ffa05fc0da890d0e4a1d3445e8917108a0c041b64369876e0da21b6c3b706d90dbe1db836e89ef15bc27b44518ae21142210c3db084110961ed8424883f0f6c20f448187ba12022c3c56b0b0d16162b58584a29308348a44381877e0e021fcc3df07f104de2ba813687ab08641ea53b9843e4ee29dbc3e5276d4d8e3009362a6ef082c9bb53e7842a4dfa9b4c6cb26d14c9e1109326a69f0edc9a7534787b24d1a9aac57526a94c4e1e19312a7cb176c97b42b787860ada15ec3c3057915062ba8540886b0f8c21a52e384424b8a22dc57908b511662bc845888bf15e422f432f87820cba199c3c106650cd61e08334870f0efc1c3437f877e0dfa123c21d048d092610e824885db088417642f184420bc224fc3e5093d12661f2849884830874120441787c2105a283c5770a0d14162bb85048a0715dc281432d87820cb2198c3c106611bb606286eca5cf0efc97342f584420bd2177c22105dd0bce11082f28533087c14c441987c2106220ac3e1082910461f0841088270f84209449d87ca127227fc57709fd14062bb850087a30ef41e843cf877a0f3a9f1c67d25d115262ba85488a8b15d42a245438aea150a2a3c5750a8d163e2b9858e8b1b15cc2c645918ae616429ecc3e127b1125e1f28496a6fb08449be53258aee4c929a5c22126954cc61e093308ca3087432853e18bb21b929efc17127bb23043fac9010fe90ae612082470bf60ae29edc1090275201e40381d8907b16c4372465d920220f2329c6530cba16fa9ecc0670c0210629ebc0c9018a00a21f7c3d707dd45262b587af0b0d449e8a484a7098212f48935149a29212d42589128a2934524264926e89370f9424d53d58786030498953d3817a07da9e8c5d70c454f1e3d385170ab24f1c9e7c201119206d4401c85b10050e0639883808b1715ac2c543f980860fe29e6c5f70c454f2e33d86790b7d4f2646088ff920223fa9e3c56b040215642c353c58bee187a9e1c05b008201fa9e0d12b24f212a493953bf8efa1e143ae449b8d96126a9dec7b10cca1d7a24dc11309354eee583806f14dd4ee61f186430b7d0e0e1df8382904f213c41353b7821212729dac5770ae614a224bc5750aee125a9d9c5ff0bf61e629d8c28b070131161648c44a75f0f94084849aa75b)) (q (ReplayFast.packedGroup 6 0x712a8ec19b0e761512a5cc7a12971546e05e80bf005154663d98590aa2f05fca8ac72506d9544e1d393a4aa231ecc337950f874e1d8aa86c70106694e1e1d583d2836f156c0db48eb8cba2122461d3870ea11dd612f826120991a7646088c311fe23ac38c87750d39365e28e85131b2d542e2668506aa1315542a98d82a9bb53746a1550788c22e42a82c5090a3a144427f8afea7f708040c0854f27f6161a0c5c34503150c761a281430dea0c72a81cb032a034e5469654efa9de2c1aa7fc1570a0d511610394449567153455954fd8e462752a7dc20702e953e6a7b8d310a3a2bfaa7bc5110a262c1aa7ac6f30e29062e0a194ea8223062c0df410d822204340fb54f380860212a78c5191a4d53be28b8afca9db003c00b8084a9d71e9c103851d288953a62aa8424a9cf08141cc87a306920f22a72c3bf031e07daa71ca6f1a86119468d54e194be118c67854dfa8862f8c01454dd88c2346aa59c689019a117a0a6c14d2965536e0de930a82b305640fb54a3a9460fb2a6cca6f08c6346aa6bc3b10cde0a92a6ac4dd0dd1534e36086e88c4f06042a993888c4b18942d286268df3053437c81d910820c6a11ec0c9047a0aea9b2c4830a051fee2b58513028a4d942c540d582fe0edc0fe80d50366034c06c87d10fea05b206ac7ff0ff61fd43e780d502d953462ee86e4a99f013411851cb8d12472aa66c1ed0669532e0da94c983a205b2a63c12103f606d2a62c7f71081530e42387f2923b244c0da40a38146247467354c180820202a5fc14f065952f622788839106230aa5ac3a527452f8e0c5812f0381247639f891d0dce2f8c54d8a810db652d41d09381152e155c92d54b5949e52d44fa54bb85ba0db2a5ac7250db61e7c6c29399152d36162ab820729752f8e5f183a1274532160a694b497c74e6448e94bd1b0a0eac5f18c850e7e1b9c6c08cd31662327c36d812705ba448c8e69483820e0bb2642d4830aae3212a41cc850a9a07140c88d7a97c70d6c5f1537782ae14125f1c2cf290630145f186db0aae1c949bb938c9b0b36843d08d84a6ef4e1c9bb54bd87560f3a6c2cda119ae2cd46c2820b0e4a155c36d94bb8a3252e62c394b7a70e1d32a5ac56f076e1be416e941d8636210c3bc491d923a4e661d5938098bb02d40598c5c98df127c273491d923a29ba4eac7a12839273615d8235047a0d8a48ecd43123a27344ea4c11a7ae0aea4eac9d513a60eac1e992d9038a071c3bf818b031a04c401482cf059230549cc8c72939b15344e646478c8e120c3c28544939f0f941f18542939b0eac1e992d9038e07143bf812f026206440c689cf139a00a416782c9182231bc9ccc2350575472e06682ba923b4e641d5891d2906334c64f82dd038e472c09782eca7330eac642d3a3038a064464293990c8a0a92a59c6f90635191e24185430a0610c497840a38146191c67354b180820204a57c019026534062148d00a95b1b6c095915c910f1fa44435483859e0b2460a89b118e534063bd877f19eb151c654c1e7261132163928723199926c61ad93590efa1dfca56491d8592529c63949139002212a323c8f91a7d04a63fa87d08147191c0518b851772282ca53811d85922d7a051ca6f0c8e350c4898c450ab64ddc45f88d526ba23043fa846704021e84145811d27da33d467880b50ce6028c642812901ca0b3c5f649138ab64ddc45f820126ba23043fa94828ffb200c3a647e78ab61ff2323c64717251bde14687668c8f29bc3238d428da70edc42287cf06da04fc16d83308c8f156c3d08467295d05f60f3854682530cdc57b8121036a06e40e894b0823b1b6c9e0875081cb08cc15b82b50f1a05f2051c9b10f42156c3fe8ca90402517445f88d50da64d7408e88c30fce230432e88bd0ad60c4c1dc891327324e3448e88cb0146191c37b81b9036e0394094880492271c743918d010336244c1c340a3814602841dc89b10ab608043d0856b2732247446586470dee1be44028cfd0016052c3e781790302340439d94b4a9070b24167839f079e520c19b8bcb06b62b3ca598c2ca96b120c2a254b38242050c0dc94b181b205b2a57c7fd196d52b611982bb02fb07b4199412982520c2418081d102fa002c0268316a957120c99254a98c02019c20b54a7873e520aa52c28b27db03349f646d38da61c7c9c6417b8fca219a08ec11d02f5528e30994a1a5fa217aa4fc06b044a181413f549d80821764a4b5471877e51c2a4dc04126c200a2923d259223a132492354098e5e5022a4cc6650d51525e26e92f4a92b041c09c549383360e0aa48c5a70b6e1ba2a3fc29128fd523e33382a4a91b418c129903ca9171eec10c8590a913200442b54878f66505aa42c7b10cca0fc2a27c67d289d520ea2d828b07a6076c0ef9456a9031e1ca15547f85ca00a2a3ec7b926e951ee0c5818d17b151560bf9454a8f3062c0c68028a8ab0e54a2a537b842a4deaa3bc19103894f762c593dd02ed51d63f288e8a8e71bec3cc54718e6a0e0c362c6c50f3151be3dc83d2a8db08449d1546b8c2651a697e8810a8cf1dfc15d546590ae518e462858aa8b3063ca2c546180ba0202a2fc28b2856079c9d2545d8ab61e842c4545b85161dec3bf838503ce50aaa2cc28b28af50ac3c38384a8ab1c941b754538bc24bd2a28c7b7282d513e3dc86aaa89b2354429544b8466) (ReplayFast.packedGroup 6 0x1e0c3558dc71d723aac070869b1bb9371601583bf07860a6c14c808b015202b40708df694eb1e546e587831b7a1aac0f981e101da10dc0158dc70b923a2cac283bf078629d413380d90446205c3f195a10152371404595a69bef3efc0d88f2a9b8b00ac6e385c91d1656147028eb11b8a3ae4027826701b64cca6dec02b1b8e172474595851b7a3cec2f58df71b9a5504125822310224bf47a48e398d3618426fbcdc71d16561479d85eb0b92099c0278223101e205c40888690fb24bf420280730c2211947a44dbd8056371c2e491f71b8e1724aad402b806200fc01582f705fe38e46de8dcd292e37da71cce8b07820f0c02d8ef704923bfc7208f1d0b4a16c4a6a4dc79b963a2c6e38ef71e2e0bdc7784ded91de219c40c93e49b8f372c6f68e391e0640346e385971d99371e6e58e391e0640346f68e8b1dca18a47e28ec50c663e9c21b8dc69f8b00c41df83c30532022c12f8f8181b255ac1114ecd9b963a2cac28f81009e1654aa184371f8a3e9c22380911d9a1012772cdcb1e06403471c8ded00623ffc11182631dc93ffe6e58e8b2b0a3e044078817260e21944778f5d086e3f147d384470122108a781cdcb1c7237b401885cf1e064c0c7d380912b5e203c40b8813260e1f8c99b8425015a193c2aa8ffeab5f173c9f2c03127c94c0e6e58e390b9e37b4018959b1d8a4c0c9f2c25f04454c0e04788170fc63c2e06c80a89e0718b43158ec52b363e9a6dccdb9006600b470a4db99b9a00e46dc4ddd87820ef430a8a5d068629026ebc5eb0c21374e3ee9307084529d60f9879508be374c6ee8dd70d3603842238a749d9b4c0c2114e51859239361688c3a95870b241688ac29b97372c74583c10786090c1388e41ab4a390472882fd1d9939061828e4c9b7b00ec0188dbc9c1b176426b92f49b970f0474583c3048609c41398e411c1a0c1c6e54e0d9d160f041e18e41048609c470683071e15383674583c1078617dc124800d003204cc01883c11d160f0c121824b04e209ccac2819f2b5e3834781901f0fae1f840574f678d521872720c3c11d160f0c121827303e6078407382710bee09240068f6727ca0064ad995b11bee3fe4720816b01b227aaad8c019001a56c2ad9cf1d2b63137409c5597877e0f0cad44f67ab2e3a2c1e083c3048609c477f8f6725c20bdc7695597ab2e3a2a726c2f72b4a3932ad7c3c1077a2b52ad6c08f01223ab4acd8f40ab5700cc1f7936700e556a6152829d2b4f18ec14c559787820f0c1219589807e092c2ea9557aab6088a3fcc8710ff13c0e7818e0d1c93013c7244ef1ab4a3bc2aa1c5c90baa3d72809c65d0fa13e3697e860e9e9f0514a7a8efda63605c261ec2d1059230f2776c04f00e9392606c80729bfb16dc3724dc7ab0a56946e38f3b1da6569c1ec82fb05fa0bdc7b38f231dca395477f85dd0eb63bdc8098dcd09aa0a6c018804f1e9e3854ac48eac9b8f0f041e1803f2b52371c17d82fd05ee3b9477685dd1f1a3bf414d8223102e1f8c4328dfd1c92016c12485b120d53926aa18dbc9bfb0efc1de83b3033e550c6fe8e4901b2023c0525543a02612841f7501387820f0c37585b10492003400c81389f1b1d6c77ed5571df93bde13795409ddb3b9401f95851f1a404c78e85eb2a8609bc6fb804f2b2e0fb2772c24b07820ef4130835d1e2d371ead28ef71de23b9412582672a82371a772c03f0446177440b886507de128437486bf1dca12ac77655a9807e5694ac282ff060e3b3476c8ef12a86092c11188171022219497e83ef0db24e6aad3c2ff1da556961df83c107860bbc17685b100320922ad1c3bf07823d9cab38ed2ab43023c054559fa5fa1842aced58507820f0c2f285eb0492016c6e9559b877e0f0caccc643013a0a62acbc3c1077a219c42f87db25fa01d4309835106c23c72acad4690c21518ea3188409f6b111c7df85331f6939867df81ad1cc1564e28e8d88880f101c23f87c910dd56462898d9aab1f145428e8a86ab1b2a2c4fa8513152d1f563ea8222ab171c245835589811e03fc11187cb102d561e3ca87830d5607cc22f8e391c363884223869b14e956161e083c32b0718040338248ab030244a7480acaaeb0244aba557f8bd61002abec4f92af7017420b5579812e18cc2125577812202b2abac8170fc602b2ab9c6bf0dc555c61df83c12adf044c36582f4aadb01149f2556baabe02a2ab4c5c32689559e36082eeaacb023c0565563803e04e2ab0c62d272d557e3f08812aabb0114a4b555b902e21941f655598082553aaabc3c1077a0d82aaac5eb009e101a9cdc5eb2735554e27c93aeaaa31adc07f847eaa9f042409c554d8bc2135c1fc54978bc2525a745c3c1077a0d8456a8e8aaa971374aa4c04525e9551e2f083f8aa8b176c1fc554387820ef41ae554187820f0ca9fc05b048154f61cc88f0aa770edc39288caaa73077c0f381beaa6f0e4c1cc8ca6aa6b20e44285533aa6654d468b846514d554d6233846114c554ce5368d1908c634f2a98c03f287b0fa4a1e8222aa5f16c420a952aaa5b087c10e82b6aa57124c28346c58d921b12a94c6f505ba0cfc18c474f8e4a1d3aa93d105061e48a237bc02927ae1bdaa92c6df0dc21a0a11bc76705760a3c11b85beaa471df4282552183be4c22a5bc54d0e461e84100945d073a52daa5ec20b016a52f42c5551f841e))) (q (q (ReplayFast.packedGroup 6 0x15cc2ba8aab2b3a0e9414d9483063e3b1c3c981f50ae63a8415e8aa90a9a0aa45654aa98aea0aa4564495f954e39e480185730aea0ff45558e3d202e067cac38579165a257c58a8b330a962c7409782ff006e3bccae08fdd08ee14cc7d58aa905e616c42db84350116005c04e936f1d8e3e14ab283ff2b452aa680183fd0ae615d455583a509eb405c1868f3687fb389473c95b50e7e400cac3803b09ea067c1d48aa905fa3bcc36095c105e63f7407984af025a1fac45983fd2b5e159a1fed0031c4a39e455482fd1de657047ee84af0d8256d427a83a905e603cc3ad90110b9e00ecac385750af257145898b2b1f0a14cc23a83fd1f5556be2b985772b5d2aa67128aa71cf113d67128e7909ea2a9e187901689eb389473c803b2b6a567419b90032b0e36dc2b985690aea15e4367875b20220bf42e78ef32b823f741ee80f9095e2aa4ae28f8509da13d47f884d71ec20fbc42e88670fde04b40d381a1154e2c9c5868b2b07fe1e9c38d87bf120602dc0ec4aa79c4a39e417e8ef32b823f748018aa72b712aa62b98575155157168018e251cf20bf477995c11fba15d4ade8fab2b8714cc58055c18aee15d4a834aa7a0062a9c7128e7905fa3bccada875b2022173c01d95870aee15d41f193691fba03e4239847507fa56fe7c295bd8aee15d42bc8411082616bc00b843487fb0f742b985770aea15e427683ff07fa3fc429484d71ec20fbc42e88090f7e18a40458434954f15cc2bc8aa70a9e2c3aadcc5331f553896ace95b52b7202243c487811c4a19bc3ae4e25875a12843ad84dd20220d947b085cf1c4956ee19a8360ab730ec4ada55b7808a136409c55b583c607ac0e295b50f121e043b0959d2b0e07c42bb81e30f1e15e498c80891fe213547ee84ed1f0a4f64adb8107066a0f4c1b055b78af215dc099800d082556d679b830b1cf156ce0078434ab3b567480b83071e3156c659986d716612aae55595b1164e156c59655b18a9e15545994aa9962e2c642a78aa8ab5f1444ad3c52d1fe1567678c959d06060c1417b8f371cf23bcc3608107074a0bcaaced5871e3207c42bb878f0af20c1417b8e791de64c6404492e11fe2135419993d91fba13b47c2558fab1e5672453c8a710bd56962b985790aee299c69684631a25568e3f087c4ab3b15cc2bb8d2cab1f15dc2bc958f0aee34baac7c4611a25561e2bb8afeab0308343d787230a9a0e64a9e944d0e9955c601680d90faa01e2a80c5730aee1474a804e139c7a171ca758e331c2655c4ac09530ab0b016c042558189421294aa08e2caae3098471e555b8212127a709ce011c260c3c7224e139c02556c709906b0d820bf4705555b86163802aa0c5770aea5502aa1c6bf092d55060848498aa0f0f949b454eb8ae615dc2964e1f9c3e4f6470154d580ba104aa50cba9283b15345d0540b843a09e2486c56b0aae1b544869335a7921c52559d507170d2aae5558ab315594c3e26883f8a6075284308502784da4cd2806c1db28153ffeac7958c9fc7014c1174fcb81c202a27e2c6f528393efe4688fb5908e0db245bc2ff061e409a3f6c5a10901037e25a86b101f206b43e388df11ce239444a87ed116e234c23f812d028a172c25a86b101f206b43a287c7025a159c36e80df061253aa06fc745035a172c25a86b101f2237c47388e5112a1fb43f188b711a611fc09689090ace1b7418480df0b0624527d3c7870a813e4e319808f084a21fc41387e510320a1c05482c104453e1e384851e9ee7203c1114f6d8b863714795d46904453c7606d80ae9e2f02440544ef781223bda781c5eb009e101277bc62b08453bc618f82468ebf1cc43af4ee58bda533a76fc5eb0c253b6618f82f09d9b1c0ca7f481f845e0b5c416881e9d030f041de8e809d8b4ec41f74eb9849a088a40ec81d10213ac601f83ea9d571ea4745c3c9120a1c52740c24b06bd399e3e788509cc31afc3744e5581fe1adc2404e419bba0bec7694e218c5a193a482c8591209333e6678cd50a9e2df270dc5b70dc537de40d822e9bbb0b6c6ee85d50ba6568a6eecdf71bba3884ab88e1b096613247048fe29c37390418783bf07820c1470d4e4187820ef41af8e25807e092ca1e4e21aae2399c7048e81096200fc00e824d2879386eab38f1c9c130efc1e095669bef377472a830f05b6568a6eec3bf0782520a6ded3371b79371e31687c694eb0244299842480572064111401d9bba0074745802b003a3a2c53a80372b4a382253acdc71bee1724111881125fa29d26fbc01d1d1656146fb4e058bd6013c308807308ca10126fbd5a51db1372e43a864a8057569476f401d8056371c2e48e8b2b0a00746ee82231b96204c99b95690c5a18ac758959b1ed937761308dc69b97371c2f5801d00561724111881125fa4cd26e2c5eb0d2618426dec425015a15549874c5ba61e18acac0401d803a3a2cac28f870056371c2e482610446204497e8fcb14eb17ac71c401d9b7a371c6e58e8b2b0a1e540f9878303c20f0c1de843708be03b4355801d1c36389471095870d36111c67782c518b500760f981e11b7a03b421b802b1b8e1724745958507820f0c00e821d03d229d4035954100b63bdc021959d0496092411185af101e205c40893070fc64bf46e2809f0052377404795a12aca03847b98f931cc218cc08484251f6a108a6eec7951b96) (ReplayFast.packedGroup 6 0x238e01b829b1f26392a43fc807113a226440c887914ea165c01b91f6900f14cc72a46b78122128401a85c30c561adc73584d11cb200e41f7885d10ce218498387e51b791ade315803514ea4c1c46f862b2ad10fae26e8441006a128426e84d509b60fac471808f100e3fb47ec8fa51eb60f7431985c700720fbc42e8867260a22546d68bb11dde03fc35b847f0016202427680470bca4dbc7bf4807806a128426e84d509b60fac471808f03d61e2443f8f9b1f423d142e3803907de217443388951be2168471e88071db938f626a8f9b07ba136c7d084a10aee15e407f847f001613b402384131ee137c644a930507ba023c6d68bb11dba03fc35b847f0016202427680470bca4dbc7b8487f8c66316c7a9853314ea21fc43d88270f92395476b8bb11b5b0d9c9cb4c5b8b8e00e41f78867103222125d8c6c11233041c17948e38f1207ac7578eb71d7a3b0c2e380390a660fbc42e886710c24c1c44a87e5266e395462d8ea91d92201e360810705e641ac1c243eb89ba110401a829b07d51966433881923ed0fae25084dd09aa136c2bb81e303d615d40e283eb1eae3d4c7a28f5b1e4a14cc0d88bb117550fae01b85c907de0af601b85c910ba219c98388950fca2064111824b04ca094c1338659012202b405480d107d63cd479785330579196679482fb0cb10af63678e55057a196674a8f091dba0ff618f92e0857b39540488421015a109405485a101a207f405a848101f603f415e83eb836237ac9e18e9e857b15a46d683111066201a01ac8e31be23d8471e803907fa128401a82bd0baa0fac0cf89191cf213547ee83ef2a62217444a8e551de60d3497081071e320c7c32c813292330fac09082bc87d737c47b085d51c7a00e41fe84a107de0fac8018e791be23d8471e803910ce1f9480b80ad1d8e024475043eb91c637c47b08e3d00720ff42508035057a135426d8fdd20063fc41f5885d10ce218c44a87e5116a02b42b080090a2611f2471d00307fa238c01a85770aea14cc7ee83e526d2135477982fd1cf1238e7d590031c7a2c54763808f1be23d8401c83fd09420fac43387e5202e39e447190110b9a18b405685551231238e71e8b151d8e023c6f88f61007215d42bc8639086a02b4007801f11c5405e71e8df11ec200e40d695648e231c4447f88cc9f9334b42308d2e9f0b218c1f54f378afa34b26f8c3fd006a13447ee84d71fe20af426e8e7902ca37c4a268f8509da400c2bb81e303d638f40e08ec5835a2e2a1fec03507fa3d842f08f37006a0ff47b085e1057a4ed47f8816507f237c21fec0352a863f741fe84ab20053a8658a8faa9b6f014c2f784048cb33a8402082511be10ff615e85730aee149c68f8d230a263fc2028c4611a8900d60288f61202e0af42b983fd006a3fc49ca901700a23d841fe80351fe21e04ac986591f561e242b98577086e400c7e490110eba15f43a28d928cb3400c1ef85770aea14cc7ee93691c4a571c77940359c7a15cc2bb81e303d615d429384cb09b2400c7ee8e79038206b401a8fab0a662e3201ac5730aee149c26c8e7909963f74801806b0069037e2ba8579088e14cc5cc4035806a2c5421b8ec7202218b406f43fd80a23d8432c83fd276919667f88df11c7a0af40fa85730aee078c7e480e901b63ffa1fecdf1200638f40fa81e303d6136473c81c1035a3f2407480db1401014680b805109420ff2028c03f202e0c3c0284567a7921c62028d5cb1cf2405cae486b108e23b142e883ef10c622d442e889507ce0f5c15e8db70f121e042b985770ad215d42bc83510dae400c29985371f562c5476395a70ace067c0fd808909be1424028847f1b2603cc3ae86592b6604ca028c1450de611dc0b887f1113e1f3c27b809300a21efaad3c2bd0ae615dc28e95a6ab97405cae486b11d8a17441f7886311a6219c3f286dd200615d42bc85330aaa1d147d590110c7210d471e808b0159572680b85770aea3f741f2936905fe3bca762d0170aee15d47628fdd07ca4da477995932b8a571e1808e78914322843e855c5899e5502ac9c2bd0ae615dc2ba8ff12b2656446c655938ae615dc2ba85152b253b1680b85d107de217444a86b108f657149da8ec4ab8b11c41f395bfa9d6137aadcc359122956d602e936e87fb132425883fd1cf156be3f7812c892f126424b80112b4716a497a559d89a2550aa26c5770af2535279bd5491cf13b162b985751af23fc42888d7a976315cc2ba8bad0a222ec2712c4d32a812ea626583f8962f15cc2ba8ba91afa153c6c14b158aea15e4589c09d0c8610d2578c6c105e52b263518ab29553537469f43fdaa823f7205cc5730af20ff205bc0b701721efa553c8d30db90ff6587851116250af615e83fd16110af680185730aea0ff455581e303d6070456490030ae615d41fe8aab154e0eac55487a32b3a0af41c486cf066e045c71e8af10a9a155c42d8b1710aa135426e88351fba3d841888e550b9a00e47624af1a00615cc2ba8ac90c8a0af4ac38b270aa22c6426d84d509ba3fc47ee844109da56fa564d0030ae615d41fe8aab154e0eac55483a507120af4367959d066e2c0c3d1854d10b62b94429872511aa1d2a554c5730aea2bcc2a68af0954f400c2b9857507fa2aac4afc1e303d6071227ad44d0e950af680183fd202e13d45538e7912be1d1480882ff1de6)) (q (ReplayFast.packedGroup 6 0x136c9da4e5389aa5502727ce131c3138f602d94f29c0302e47004e39863e0bba6f8c5c904c238e26e0c03f07d919662e4803f0cb20fb26dec3491b5f05c46d5d3f307912e865d08bba9b0f3acc9ec8e869aeb1d1436e413b803e04ea07dc5770af217b42f580fa974f0c4441a88489743367c2a78da2817300dc01a85c9017215d42bc8885102e1f8c4328ba10c7210dc21a83ed01163f2c7a64ba181722c541504aa7833e02b2467c1070265221601b8884910f51ac1114823888e36da2c0c5c9104511362e4822281f73e2c9ec8ea28173078c0f580fb017239d472f81c1089a3a1473a88870b023a1473a8e59098615d423884e71a4116062bb85750b01221e2bb85750a66160673583e526d215fe17f8e4e892f15dc2bc85ed0bd6391c9ec8e5a889b3a1401a8573092e39c4384844d1726153c69f449787fe39ac29981f503c615d473284971cb651344438dc0892f15d42bc84471a290ffe2bb85750996125a05cc0fb07fe02e42bf85810a72389429d85751faa14cc69c458187fe03ec05c857f1c4a00d429c85810e123f5429981f503c615d42bc8d15154e3deca268de71f7a221e07480db14d116062b985751ffa3f9c2998d350aee15d42888d2a8aff00d47d985810e1215fa2c0c53b0aff14e47d0453b8ae615dc69f94f71a6114e626c93b489e315dc2bc85ed0bd63a549ec8f7089df1fc40ba4407910e113a05cd4eb01710ea62bb85790bda17ac74893d91e7d02e61ff80fb006a0ea47a28f6b1eae1c242038e9101723d5c226c5730aee15d46c68d9b0a262caa05cc5ed0e1217141ed85331ea6159405c86af10164bf4225c2530c25101e7b58f570e1236bc2bb857927b23cfc2b985770ad215d42bc8d1b1a7e34e4698844d089616042bf853b0a7213c427788ce875303ec1ff80350b8e00e45d083ef10ba21a420383a90e161c2478a8ba71aea379c12d804d2b56036c7de4d7580820bfc77595c1020e137c09c4ba7806a107474e8fa11af6379c7818aa7888e3ef21d4caa7075110762bb85791d3a4f647bd4407806a101c2f685eb0d65101e01a8ffd0072171c5d083ef10ba4c1c7d9840710ce1f6c43483d707521c3c7908ba70aca16c46ba8809083a3a9ca808d7b1bf636061338eec9af701041379584883b15cc2ba93471b6e144420e8d349aeb15dc2bc84111f212e9e7fe85730aee15d426f8fe70a6635e42888d709743130c25b8ffc954f00e42e385730aea16742f685eb0d662e8426184df07de35ec6c088630a9a2a9a5d0c5770aea15e41f293690e8e21fe9ec880785fe3b6a3a3c2ff1d111ace2bb85791d4e4f647c843a98072171c1eb857507523ecc7fe84b707de21749838407101234e405cc5730aee15e420e8d671ab6144c05c45658aee15d4aad44078aee15d42d086af14ea556c7f343a98072171c3c487810ae615d426183ef10ba218c469840709be35ec6c0854d0a9e1b746c38ba70d5e1acc35887610752246477344078986171c1eb85770aea0f949b48109093e1abc36e87450e8e0bfc4048ef51dba3b44319829b1d510ffe07d85770aea402c1ff8fd907ca4da417f8eee87ff03ec1ff8fa5012200d480584070aca11c4adf4565806a402c2e28e2509b23f647f6870907d60f6c2b985770aea15e42b284ed1efe4f64a268e9f1bd6013412d861311ae236c3df87d908ee564403a45658aee34c2203c4a107d600040028039005a3d6c6f58e2509b251347ec8fed1efe1ac4276840687ff00dc80595411fb21ac401a83eb0b8a3e9404883db0aee15d42b290070c564ed47f684a70e1235d46bd847709da20141ff800a8acb15947ad86b7808a18c62ef92f48acb55047ec86b107d617147d2809107b612c41f7885d10ce1f9440486330aca3b0c2ba866f053602b46be839d1e691596aa08fd907b615dc2bc8631083a35221f5c5770af217b42f582bd9d3e4f647bf40fb806a0facaa186b711c603ec7ec8f5b057a12942b243ff87fe3dfa15ec3eb006a1adc4718dbd01f63d6c01c85c72a863f6404883ef10ba4c1c44a8807084a39543198eef1d862ec41b882bc900f550c7ec83db0c6215dc68f463188ee1efc1ff8f7f09da15969da8fec87ff011c2bb8579082503ee07d83ff0956128c9da8f5687ff550c2b985771ea612dc07ec5271fa903ee2208dbd0122550c07d85331ea6171c01c83ef10ce1f94056819f03621554797875b162d03ee6de80912a8603ec7a985c700720fbc43387e510fe02b207dc4411b7a078c0f5857501f603f40e28f2503622e8207ec5750aee35c42bc8d4b0bba02441ed875b0dd600dc2d886c11dae201c07f889d0016011c1ff936f1e7d03ee2bc85751a9615cc6bc84410bba19146de80910d9e078c0f585690b8e00e41f7885d10ce218c98388950fca22d453a88070b4218c424080fb01fa21fc5d08565014e071439f87a1016a082c1c4874b0dd624443608dab03b121fe43f84409b7b511c62d8fae9b5b15cc6914c5b8cde1b9a471c5e12a9121fe2b9857510fe35e42ad866f1af921fe2b985750ab215743378d9c8d6f550c0f181eb1cea397c0e08e6b0a661adc73e85c30c5629d498388df26891ade35b81b11ca6172447146b78ae615d45d08bad0aae19bc5d943eb806a12841f58e751cbe1adc73e887f09a2316c72c487f9cea17742508e6b10fe393c360866f0dc9) (q (ReplayFast.packedGroup 6 0x143c69644978b8e01249cd860d0d2a14ea0adc4a5096e3f6205bc605007a380472994eb0096393c15c824125c20c7c049c5c701263fdc78a803f04ca3ef424b937281271e4c3c085730aee15e430286a301261c3c6988d3f29ba13b47dc40938f261e0430286a30aee3c4478d8f0f09da1a4c697403d857202dc0ad85e90126171c01e83ef10be4bf402583fb0c2657042b9878f0d3117a615c80930b8e00f41f7885f25fa012417e8df11dc5056ea75887f048217a4a75830502b63c5234cd5051605184e130939a88ff03e407b8ee6880f1afc24f40b7848217a402d82b9012653ac02585c7007a0fbc42f92fd0aee15d405b86bf093e00442039501010a092c9cd44078b8e00f41f7885f25fa101c34d8fbc816f0ae404994eb0096171c01e83ef10be4bf442e889510d21b3c02485690d6636d47ea80f9080e02dc200847d08fe19cc39386b50d3209844668613060a1fb647f8714880f01241308610816f0514a7586b31faa03e46da82b90126012c2e3803d07de217408b83d90ae615a42ba85791fda13846918d211a22081c29985370ce602dc23084068d67024ca75811709c215cc2bb889e8bd30ae404994eb0b8e00f41f7885f25fa219c3ed885d022e15cc2bb85e90fda1acc270889f9a3e144c69147ed8aee15d41f293690fda21fe17e8eea8fdb15d42bb83e526d214e60b285388d6721a401e85c729d6012c6f3826d1c0a3ef22f4d4eb0572024c2e3803d07de219c3f785730aea2bf45808b030bd215cc581857715fe53dc7f645e9822e15dc2ba854f09c204b435f80f3093d0ae6a7585730aee3d5c2f486b3057237423f4c26f01091ace0ae85e9a9d63d5c02586051c02394c7a984ed1eb615cc2bb8d2d0afa3d322cfc6c10dc91676a508ba28a77099c6fa453985fa3722278d4f5113e23f224bc85f25fa37121f5c5330fda29d21afc7930f0215cc2bc843715922e3a120c24129d63a7215cc165160653dc57f42418c0a090405c8e0284833a7c08b85730aee078c0f58575048234ac696854f03822e2a120c04b0aee15d42768e9b07ca4da417e8e8882b71e040f1805b04de0c7c778835f0b620bbc1e9831f0f2e07d40ad415d8f2e07d4187830b060a0bf40ae8ea71e723c8477d805b04de0c7c77885b10571057617e830502ba55347488f011dae09bc18f836282bb0bf4182830b07d605747488f251e023b5c13786c10481057602582fd060a15dc0ae8ecf2b823c442768aff2a0234c20aec5e10086057497a441d8516544a0aec04b05fa0c2c2bb85750af2134420e86c102ba3a3c79a8f2f00b609bc18f8ef109da0bc42d7801f086a3ca413085331811057636084d10096057474d826f04810576276815d04823a7c2b985771e6e3a62120c79303ea016c120415d8f2607d413782bb1b523a7c2b985770ad215d42bc8aff189a344c6958d2d02ba058405d86770a6614dc2be8406883b045c2bb81e303d63bbc77384ed03823b1470543fd8aee15d42998d2a87d70bf4182830b0f2607d478a8e9d1e663bac137805b0d82090618f824105de0dc43b3409389424ed404943a99e0603ee438881681271284049954301f6402c2608fec81f7131c25d8ffc8127024c25d84af1fa9024e7ec84a91fd9012e75194eb0096370c20e81650096370c13385c92ae2384a025d44d01263c9c3028e9301f6012c1858e0080970bec181804b07fa21fa049c6051d425134749805b012616c43cb81f505fa0c14025887f063e09bc15cc2ef02b70dc415c40fba89a1acc1878e93012616c43028e0105fe0c1c025887f063e4b8a049d5b51d2618140498ea0809317942f685eb0092370cada8eaf0bda17ac0248dc30bca3a4c049c2fd060a012c74a887e8093099c2f685eb0092012c30282fd1d41012602485eb0bda024c43f816b1c3d024e02485eb0bda024c0b280fb2b161aca07dc0930d820c2c2f685eb0bca38643c981f51d263c9c18f82f105de00641b887670491024e2f585ed0bca1814700853b01261acc970831f1d19024e01880fb00923a1c2ca859d0e12088c40a88d31aea0faa024c5eb0bda181475085eb0bda012418786b2809715dc2bc8e78809317ac2f6841d0a720ea40198db30bd216542ce859f0aee15a42bc8e65092e228425084cd07de0fac6ea885d01f2225423f84810a6614dc2788b150096057c0ad84f711461fa402487bf0126361a025c5ed0bd6107445084cd1baa0fac2ce84a11cca125c07c8539075200cc2ca83ef10ba2254240853708fe219c3ed87ef1b6617a42b98569025a153c0258607166122862f585ed276a1072025c07900ea07f40258049114213da757c5eb0bda3a8e3028ea18172384a29cc6050a72179470c85eb0bda0c3c35984d70bc21ba436082fd1db514e629c8e009b6715dc2bc8db327b236a274ac26f00b63bc2746ce191d253a1e2f585ed1d1a3a1c3594e8d89720faa743c4a10bd617b4aa18dd509460faa73ccedb27b23a2270fc70f160d37562bb85791d364f647bc4dc38aee15e46ea93d91b8538662bb8579082121fe2bb85791e0a4f64746453b8a76393c01a85ed0bd61acc3a380350bd615dc2bc887e9c2715dc2bc8e1e8a77393c05c8e451c02041c70080b9006a384c70c80450272136471987090a75393e05c8e791c9d08b6153822c9cf338042ee954a9acb352c2ab8d649ccb) (ReplayFast.packedGroup 6 0x56ce9be86e69bef37dc40755ab80320202ad3c0d92b21555e01f9556a60318b432588df11d24c1440c930104453f8e2f78fe2ab430bc41c150d7a1ae0bfc86f53f3821e4fcaac9c21701d9564601b95172b41562e01b80032a2f557c1114911824205b245bc8b7206e0bf482347ff8efe4fd23a8c6d70f3e1ffc40088ff12224e843a8876f2a2d55c601d8222aab71b5c76293c90e25554e241951c82ef1c6c48187f702e705dc0e68172a78f04ac9e354cb83fa156c762952b118222fc06c87f526ba532aa98c1d1036954be2918592aa57156c762935f0371545e34a8712aa231b5c0909122aa131e843f35505882a032415a4f39a8ba019c79c4d959b422cd42898d94845f17bc0298821045d53fe6468341160953f60c98bd8a9ef1ea4a1c54f1a9e20d4419f89e4a9e3290c19e89f4a9df53bc1a8833f15b553be651833d166952f692092270d2a4892826d04d04b240eaa56c26d04ae45caa1cc2052871528e02c8506a9432ae40908b3ea7bb4f7469e549798a2315456293c3184551ae6a18b051a7a14746a28ce51a7a2e442ad9016a8cb066c1c3545d80ce0912a2ccb05288f350c28e8d3ca66b20cc41d530fa91654ca6bfc7a9040a4c3a58dc2050f8b0f24482871883b301347e541898db2049c28d9156824b049459785171635049628e851b1afd03d63d386f501471b5c99a858a812b028c6d3406d8dae1e7405a857104061c5448188fd0fee213c0ec953b119605c40ba844f01ea02543918121024a01b40c487c4a833019427e8416a7e70dcc17953df9de253ba9eecc8d2787081c28e86f502861e9c2c588c1272f1fd432e88ff272d4e6e3928c84a72f3a3c0b883010e294e563e98072a6ef1a54935515fa2be4dda9c3d2a70d2a4aa28afc69b0d2e457a9bbd1450d2a450a9b7c79d0dae1c529b4c05b00b20cd29b3c7a7040e14742c54871909e240a410c82110e24d1a9a8c5090b254d1628a9418a6830834808532184660d82987c31d2a6a0f22981c0e32b5547de10b9310a04f081481351b3824245269ef858aa1ef05c40e881b2a04f14748085017a2924d4442d50118f5e519442d5003842a4d627f8c10d093d159e2b3858a815f1f8c78b40ab8dea1c62001c0af000602aa7e5c0331f953f7602e93a89f9701cc7d9d36711dd3ebe9e4858a9f57022c0544f9381820ad27b0cf6106960d2459a4f619a160d4457a4f538dae0d2c8fd4f4f85661a2a7a6c20f037d3d1602e84149e731a247014f37a6060fb279ac7870efe1d8a6c3c0311b0d3cce2e394a29e5f14547a746f7aa5a1bda11bc683046d1be62b786f89e53081c9ee47fb840e1fea4e6c0c91399246e2dd891a9e4f00dc7b64d758b9635d2792c03907d924363ce890c9e3b00b478e4f218b86409a78dc54d29f93c662ea95309e23118ca5e41b7840206da6c2c7a11b093c3e2ae94ac8fcf0e4c3f34e0b8be2382a451c20111453c2601b82229e0b00e41f74f038b864d02779c54f2a113bc628e94f09ddb0e94a2c413d8f4e04f26e0c5d51b813b963dc93589bab054c6ea4ac98e062b222c0c0310b01096e12d8ee49da317849874ecf8df654aa765c3952a2d3b2626795529d8f1cc4a884ec58402517247cc21511f1216e3d7885a9d7b030c9904eb7a3660aa48c34eaf83b6079c076477584ba1dd244dc08f11353a8e02081389d430104a4b4e9b8e064dda74cc5f10be61e6274ac7c50fc204ac0564e9184224e1a486c51712193a3e37a831a9107162444184509d1b120c73c4e879a6a29a42318d149cf306442a24e658426163a729c0430101393e3c687870d9a4f2a716c0650825387e0f281dd0381386624785449c2700640a8952e8c7b18f421a4e0b8c6a175c2df4e0584ea021a701c5f9082937d603081f69bab08e41994dc59b8a374607180e12045371682f80d92181370e10780bf03ed36ce6d982fd061e478a6d9d14705fe43ca6d4cda923de0c3c87b4da985fe0bf48b04d8784a21f540384d81849a00726b9c6c505e535c62bc80c303ed30261028170959353fc0ab84cd0a09228e2a78586914307fc104820513bd056e288815a913f22cc44c47e985ba0c42393d141061e4ac235ac3ad26f51ace34085be8d3310a4309cd010b22076c0ef85470c1b1e1c98445e98efe1e1c3ae449782fe0e443d382010a9e161c46088bd117e23fc422935d0e364d3c18081b486bf030c15cc21501d9090610081b482bb07d40f180ec82b71e9ca7a40df9f662c5476540b78ae615d469a8b8d0ab634ea01ec04b03c607ac30294eb007a567405b8e331faa02e408b81c10c0a02e47f681ad0c0a3ef406f835f1f4102de01e959d016e3f6401e85e12a96012c27686051c0200f405b83e702ba15dc6f5816515fd02de025803d0c0a02dc25184ed0ae615dc0f181eb02b62e2c0e0811709ba02e46b9857d1c51056e27685730aee15d4695854f1a5902de01e959d0482078c0f586051c5a02e40d68117038202dc02d804302b6059c3f48f1082b7078c0f58605007a567471680b9022e07040d68aa4816f37840b28aa48127128c6b8403da9d6181401e80b91c6602dc302803d1c02394ca758e4f057218147008497009609040498d7b0b8e00fc1f6885d10ce22543ed815b1b0237846e4853b89da554224bc5c7009609042b985772a02024c6bd849711b6219401f83ef0a32))))) (q (q (q (ReplayFast.packedGroup 6 0x339ab61d6c319c55aeeb5d8d04ad875b0c69e56e38f521eb46a156e197220b1c5a856df9a4a0b1c62554898a2231320dcc3972d0a52240dc45b9820e16e2b6ec5f12db717ec13d56d998aa0b1c6a156d7858e3152b6ac5d72c855b4e5af82c717715b3eb678bb4ada31e543c387930efe3a64b2185a70d155b3e1638b5aad9b2dfc674966319c533360c0817f199916e62dc951aad4f216c42a85e911fe5a9ab65c39717293d4e1cc8f52836707fc1cb9685291206ca2dcc5bb05e116ce2d985b8ad8f5b1c16396c9872e0e645b056c7872e0e645dd56bd8f2a1e1c3c9877f2d795b166d08d07058e31cab61c2c718a15b060308414ad7f0b740a656bda7660922b5dcd0d2cc62e0ab5cc2f306695ade9ef9502ad6b089415756b38a3a598ab58c4e109d21afc372550baa1614b2778cef11a7d5abe33d867d01d63d143c693cb1c264f24a8d81dd01d95ab61078eaf038126fe28e89bead570484b3d56a9868a58b2b53c6cf0e2d59760ee965caa630d5ca9852e5a5ca1d3aa98c51b2a615a963028716926b19ec33e878d0a36145449a893314ca59f453356a3891e393ab50ca392d3a2802b4fd67d18995a7609081fb0f3a1b5cb3c49bf8cf619f43c685090a36540c0aa89bf1a4626f424293ca91d723ac1b4569b8cfa19c43ce8fc4acf71c8c2aa81812cf534a636b87a71a515a660a186f5040e1b5c9e180e32b8d58ee0a286f31dfb146c1a8963a8e333bf438c562d8f3a58b27e2ccb31a82322c68b83b71f895a5e28d963aac5b07ec28d81230daa59e2524c4892a3920ce0a18a492c5a27f45018e8f0db2049c41d88330fd158b652482dd13f929260fd81430dea0484b1d817114921fc416e962cad2b118457d53c9a792141ab49c6bf0dbe14bc0aa5691a7862dca092c57b0a1214440929669164502ae1a280aaa72f050c37a9396ad1f1564b26568d872e189ab45c78d1baa4cc40ab8e0328c6141ab44c75b0dd540f612f903cad0f006c20a568583fe0e5c1e45683843a09dab40c1430fd20b74afe8830acff16c42db868aaa63048c102839b0aba23c442a88570fea2004a98567dac724f2ab3dc1b51007200c9d0567982861bd4b045677a3861c5a197c39b0e4a05fca2a874b0366173cac8415386620cbc0a98244aceb1e1c3bf9664ace71e84090855b2c9959c60f680eeacdf03ac0768eaf17c60704020951aacbb07b407656338f0e1e34173965d06694f26b1985048157081cb0193c9015559b63319658acd70e4406a40ab8a3a1e9c0555669890a140ab33c19126a95996331875cac431574b1056638f3a0804b2545b98b721a2ab30c4151d99597e0bf8391271159760f28386acb7083ca0156598f0e1dfc36f875ca98b048416e8171298a3a3ab2bc4892cab10a42a055e78a3a081c0a187a52786048434d95e702e1594e03580eaaca30874110832eac9f4f2438b564b873a592ab26c1fb0b0e230445f87f526ba54c6a988170ac97156c36b8d299a52161ab24c5f10c3d591e2ae891d9d960e540bf891cac8b380c76656438be218728e1c03123861602b20c35b20051ace34286b2ac73148cb1c563f90aa20d41884daf840a36bab1ec6d71e5d58ee09386d92c1136be09083971b5d58e624281558a0613fc0aa8414a93f0f941f084fea8c708841f286cb0b7d26c61ad89b1031708cc46340aba8c6062ca4f80aaac6f098491a56358b9e088ab19c4850a5d58be093962eac63087c10e8f92ac5f1b640bb518da5e2141238dc261049a463238bc71b0ed61c5a2c2c6d70f4e1612b16c8391d1d301e36c86d7180d16162c28d29918222fc47f88d50e2a1dbc9d04bbd9a8e1b646944b75977a4f0c5ba562b8a9207942834b41824e2d02b14d3c31921589e625818918a9589663a8c7b278630bab11c723030258863a688030369587e0a29438ac3b1c941b5561b91fe2354af6502786ae409ab0cc41b0a9157b636b95ecac2f197418d560f8a5a583c297561584c2093481f5613873653dab08c4cb0a0d5836130960cac1f120c766560d849a461ab05c6e10bd13616103890d0daa1dbc6c256099dfa1c52b03c351278628e2b02cc2905ba30caa95c1212a55580e28e96018f4e162aafec8392bf957fe00f8019019d3f162b8872505ba050c7e255fd908a0c5c154836aabf7186c32fc65f0d4d57e60ab833484830864a8c416f82420e74762855b118222fc3fa935d02de0744120552b873a54aaafac2612569230e3d386d70ab63b141ce88c2974b04840938ba498ff14743d382072786162c63f8ca52bea22faafbc06b04f557d646a86d70e4a1d2aaf9c2070b1622fc9ae812122923ca40e880d903654f3e9e78588abe308cc13c55ef8f4e30623f9c6d70f3a1fcc3fb88d5120657b63a5876f0e2957ae02e845aabd3050c3d2818b29f61a6caf3c7f7120602aaaf2c2ff2089578e3d085570b0d57860ed854491b323640ba55df8ab60e6c80b55db84c2576aaeec1431d1d4eb62a38541032a4eb2aedc25f20c54fe63d793f910b557663d39462abaf1bcc27b5463840e518aaeac7ab0fcd574e13d823306c20a02a31c31d0a3a518aae8c51d19cd04a60bf812902e136ae1028121072e36ac0b955cf821e07daae6d31b02e94c86990827a8e831d0446555cb8a5e120c29655c98062160402791c2ab8f14743d3817526361c52adac1570665) (ReplayFast.packedGroup 6 0x125c16c882b1022246c3534b658f3a342248dc07b0cfa380c12582750c3659744df96ed214648dc488c0372c69125e35387a92dce01f430d84972d5e32223ffc0eb034a2b543ff83e307be10f23ffcc8f19ce34fc0a187af0d4e125eb73807d00d6186c15296af071253e4a1c41a5892e06943bf8e911221125e3ff81a50efe125cb208911adee2c1224bc1a5092e2c123a1c33720062b5224bc0eb034a1d0c59c807b2d7a125cb6a877f2dee4dd435a839f0536244448d8ac496735a54581491ba3d23ada488cb3129ba2ce23a1c1a50e862c123e8c66f166d1d0e0d2835f2ded1a2e17283b28b670e4465341a58ffe069218ec36104f1069607584972daa18d40d2831d0b66502cb2e820f00fa01ec3ca87930f1a0cc434580c31ae25394ae7818d12360bca2d9c31d01d60694b2e826f041e01f403d878d27a60cd414e8221074a596cb3f85b3123251ec0e0431d81d61dfc0d28e91092e5b5403d83612e45069664f9447092e19143ca877f19a606949ba82152006590435a839f07120cdcb55965d18fe3abc6b88ab32ce63512155d6631ad9069624b866f01d6327c7b08cd32e36511c24b96d500f601ac338878d2e2a0694b5d89112dea2d9409f81d124a6409c42a87f51b2a19b40b98eaf174a0aac18e97352e490c76b5d925310a2211480b971b04420b6c35982e726aa0ecc14e828306d22decb258cce8557048455941a5ae3641cc0a181a51a0a2ed4b098da2834b050c37a83b90ad6081ca7d95c70fe21fd441c88cb11820c742c387431a1a2eec63c94f7055606943e84cd3993e511c3bf8cd326ea400c35a8389066e5c62669cc9f01d62ee46d0944700d6342c3d78f611b55327e6698c9f092e18d4b2d868a993f327c1a8877f19a6400cb724cd381d601f403d806b0efe0cdc1378c9f1d220d84669972d288a0ec414e92df27a7087c10787950f1a0cd49e9818f28fe35c42d954458efe3a44b6187a50efe3a4410787950f1a597419a822105b651ac1c483a5288a1a6c2308d951d5e03b4b178d71017a537c6885445840e5114813960303a233a465388bd0e4a2892a35c20f053a4e8c9e94cd3866e327c3bf8e912dc9327e24b80eb00d61dfc64f8cd326ea590435a839f071251ac5c78c511a825c346458cb32bd304843929680abab1c94afe88fca8d71474af48c912cc62d9a669d72d0cde1e94b7c8dab2d99327eaea93752c820e7c35a96c5171e327c6698da503f604840a182dd28d63b2ab62c207191e351c65b8b9305ba156cb7555d5ad8a5b4cb959730ab9f1e543c9810b2b9d125e3bf849726ea08541cf82a12cba4f4a8f4c69516062c244618aa4a2b3456417e91e896732cc45588b392baa2baab67c12117215aae5da8da32d3a3272a61c1fb2d5551aea61816c892f5b3c0758497041e5974a3556cfacb6125aa35c07d05420a94a3593d292235bd492988550fea2444b7c4497ad9e510424b53d38f2a1e4cb88973327a55b3e24b96a701d601f4152946b076553f60cb94fca8d716ccb73878d054218fc148837128d61a2ab53c217280551ae137836125de0cd236fc7ad0791125eb7380eb00d65bec24b8f6128d65a9ca2c8b0519ca5c6c3c3877f2dea494c42a87f502e62e945b290271b2a582c3ae86df0d6636ac55956a787120a92a35cf6116ef5c54a354497adee125c1a896fa892f5bdc07596fb2e5a5bf41528389074e3abcb2e82a105065c4405e80ed03f2125cb614b659b565b3a24bc7a50f1a5a9c5b2869b08c25be46538cdb092e50246704b6580d63ca42c5944516ca22f40e8884516ee0da416d973786625cd6137833496ef04845bb56a7a04e1a6cb53573381365c42b7ed6fb2e5a5b0c152838917035b34163901718ae156c5a84b6596ca04849e18b80adf703ac03596c52df65b4cb7e8f611a16511c3d78daaadfb03acb7d96c500d65cacb9896fd19cd5cc63d58dab19cd5cbe2978020ae5b5b0c28e96f68d175b4434585fb04f15caeb7d96c52dae5742b94c51d13795c9e10395c6ae4b1e341989723ad7a09e2b8fc41708b5494e3d483c89b2b0f84b8f4d919a8e2e4caef8ce6964736546c88b23165d364628e85151b212c8e2888b22a4a3494c34a925096cb04845b2425b9036096a839cc83194a2dccaef8c9ca0c7418c34d869520c9418e831869720e55c8636082f0ae2b5b1cb8a571f87c616ccb8ec0c308b55c6e3d387a91a095c666d08b35177259cc6d350f985fe43e23e2c7a90f895bf61a596fca66700c49994b1b8f522c6aa81d2372a0647fa9c3c4870a054b169c3869b0d2e4b12b8bc20d0402081c55157159a1a0e745c157138a36145468f4aff95fa2bfc2868b06ae2318fc14c570fadf25b1c1ce8ce8ae1b34fc36b8d40ab770bccadd570b82c644fab84ce9b29f15c1e2ec9642ae0b176cb215423801e508ab81c20f01cd5c0600f82f2adff17e420856fd86925beeb7d8b34ada75b4c5c256fb95ee0b1c56756f9adc22dfab7bcaed058e2b12b7ac1ff040a2abc1638aa0aa07173caab54f9a9f2540ab79c171191305140a18c88ade3375448d518da93e4632b77c38b072e0e645be56eda79214b2b38c1dd2ce14f263c6850727920f949e556eb82422472b74c2a1054a0e9414c550b828a36ba2f1c52f0a5a1e349e4950b0a0e132c2f193caadcf087c15056db8d165b44b6d56e5adae)) (q (ReplayFast.packedGroup 6 0x1acc092964a9147118c23380e311462eecb4c8b728fa31dfc1e981f9053a0a0c15286452b1a2b4455788c30fa12b4632282c91542230c3378ad0ab1b1e9cb2083370f0e19c428e9603117a20a4b1282c901665a441578121044a57dc7944c9f834a29ac15296d12c820cdcb1381a50cde563464f56d5a7a629bab69cc612da35b541524af995a20b1457c4c65858a31d463283772d295b163f788dc96cb1ea45b256bb816a02cc62c56af9ca22a5ab55d18d29f15a861ce967aacb307741e941b9824206e2b05d60b2cb24f2ab4fc69b0d2e4b32b4ac6d70f3a08241a5953d120a53d2b45c30b228d31861b09640987b30f46308cf2ad0308140fd89fe944b2a845688ac1144a2afab3ecc47058a31e2630c2c518c128a65148a54acab48943849228a7f74884955870b254d28a653f82c7145146ee1a591baa023082c16290112a7a0e2c61c51bb84160b14b6490109b3f43f417e91ba85570d4428e87a727f6592c15596551b3d50062338b04914714743d3812102e61fd446088a32706082c3d3851d2c9604842b582ab194a367c0a194012cd63362b12d3c30a3a082c3d3857b1696592c9c19624acbf081c28e87a72c96579c5225641850209e402d96bcac6b23543a4562b8cde1d8a4c0c2c526820e2c61b49479302251ab13d3d319f5584e33286a6970b2e141628b5ea7070eb433793829a1f31ec1628d0eabd341ccae848038f4e573c5578ae9166e05fc2ad8725100606daae7c2c908ce2a8456087e715a130b61648c2c951314249928a88ab1b14744f545678f4e1bcc2888566892f563424b8af6ab8f044c24e558d8696540e1a88aeca8d751ac52f835113d151ae1a4834b13e94e4e1a5946aa04f19f43c693930a3625fc81354e598fe3112a6fcb8305922d3a623cd0d0592311aa67c2c51589530e2ea9556a92f17c430d86790cfa5a2aa35c9f50682290a5abc4631a392d3636b86d9150528de1cc8397141926ce162820924a62a841cd8ad0930326cc162898092a728dc5308a552c5a27fa4a7c953058a253a4bfc97f058a268251ac943058e24ba512c6f526de05fc39282dd144a23f2504cb4b169a2d849cd8b56906728243d2883313f628ec5228a3503f615743a8965ea1ef07ec09090f6a88b5aac1648b5b18525a7463a53ddacc635126d0cc73059236829e9cd430592315264fcc9f1d6d4b4e56291e9858a2bb2813c99d19ba59f466f4f618cfa1e344bf897d2d3e312a67dc1a514dd31a636b95e8970331a467d82c9170133ee67d8c689c9b247c9924cfb9c9a314a634c1a5188b294c6228a6c987f1a7cb6a4a899ffe5634778851113dd28ae61f8a891455319e6338c68987f30fc16482c519f5319e81382d11ec130fe61f82d118cd31a66348a949513295c1638a88a3672bcc1628acaa0e70b1462a4e5198e60b146834af795ee0b145674c7f9ca231fa813cd05058a31c2622c2c7144d2dde5bb8c451a160b1463b4c45a5a631125bbcb7715352cd656d82c9157d2b3659a8acf059227d23eac7d500e92b0e5668ac313d20b1c4f14f6185923102566caf513e60b145664ef195962cbc16489f09d6f27ac58282c9158936466c882c52d9136461cb8a0698d328b41638a5a96ef4b4c52f481da7be3bc428d8d228f8b144c63443778a3a1454632415986ee199c1bb86a706ee19f4b7f94f90a5a0694152838902b21f141d68dc51b211f16a7c852d16ee37443e2415984961e543c98271054220741cf835b07965c44b998017003e02640ac481da9f214b45bb83611ba20c4c40e4d9194de28045358a7106a259ca64dd05f2e1648823e2d4f90a5a1f14910481da1824aa482f9283230600b42e785ef04462074a674b77a9f229bc5008a6714d6294c0a287a706a236ba31acc51058a29aa1bbd4f90a5a06945bb8f61193618d41d68281066e0d6c1bb8dd1193f327c5384c9ba9f2326a31ac1a51d6e3d8431a8b7729f214b43c3877f2dba0a0413d96db053a364464d83d306b607e40ed96bd0706003400c82f126961b0409984e32c4e0b245378a6714ca1e94b1d413d8d3604f27b0cb7729f214b40d292c51d6f53e42968a6d1a8634bc69e8b91040637443d3814506a246ca5bbd4f90f2a1e1c3c9877f1d325b44b6a82a5054236441cf83a716ed3646acc9711002e0264b8f4c9b8cde2dda504ca09153531fe6298b81858a33925bbd6c319363644b878b8116ed0dde1e2838918fd0c963ca879305420a0413d8361064a0ddc0fb4d9598460d1462a4a0994122a74b4e8a4099a736846d3855b1771333e54b8a9f0ab6282a64dcf6106a25b9263fc3cb06b6525c63f8c9b0592327eb508a6e99374f7404a4c7f94e20b246a24b71951e36641648c6c8f8b0d4424bc34919cd06960d29431092d1d0e3c3878d2c55125e07581a50f1a1d0c24b437786ee5cca3a1d4332cba09d41398332892f1dfc3a1849701d601ecb5e81a50cfa380c34680d104962c1c33394332dce5974152860504ea186cb7693c9071253e491b90a322de483401b85cf2b16014c2f78223101e204c40d882d04620b6437a81ff0f89246ea7c9220892f069433380eb034a1dfc24b900304ea1a9a3ffcb711942530c64d45ab806e421224bcad50ffe03ac0d296e7092e0f7c2d589bf0d4e01ec33e8e03049609d4b2e96ed2a05125e07581a50ffe5b9c34680d10496) (q (ReplayFast.packedGroup 6 0x59ac48f81452c8a364a157c1b5034a29aa0dac1b9012a19f40da87d116120abc38f846315f51c7e33e868d154a1e84105877f04961e1c338878d0ab63b1445e88810dae230c3f394b70c8a1d0c05a8883089e106c38f8337067e0f449ac839f03b607745728ad30662247c2a4471f87b2156c1ce8ec5117e23549d087210e3e1dbc46187a12ab617ac2e18dd71012235a3a1cae3073e0a92157c7a1012a19f40d294d915621f9c575839f291d06d60dc80950cfa081c48e81b50f4e14744d982af08c60d44b258b86855f14743d382070efe025433e87870ce21e34b0188c1117a22fc47f88291102235440183510dae5a64a7a82af016a3c44228841b07f61d0c1ad83d126b20e241cf81db03ba34a4198854d123e151c7668baa8e8719c41039603117a220422883fb0a3a1e9c46088ff06a21b5ca7a8b6d13ee0e246948d850a9a2dac3a18b6e93ef1e1c3bf878d07a6076c0ee850726960e0c5b183931a5215342a38b6e855f1b5ca7a877f0ce21e345a98b69172e02cc1ad95b507a208941c482af2bda0a0c9e049b3836a14743d3891d040e1dfc0dc80950cfa1e1c338878d16ae580c4d988bd173e2114788835108362dd41ad83d126b20e241cf81db03ba2df419882db123e4d3c2a48bb2936706d428e87a7123a1dfc0dc83512be60e241e8835b2c5106d648e81b9012a19f40d28d4729b22e4c090839d0ab61e84103877f0f1a54ac3f38ec52996036445f833702de4d741e893590a12144c28c81b5073e07746648cc126ca33323a1c4830e8524760d28cfb14e22804401c3512d650aae48f8ecc8373025433e81a5100606e48d981a5012a19f440181b91ca22d941558ce306a2080cb5d82c51b223194a738b5b18b2215442b953102421fd44278c5f2cf631b4241874301c2038ca6481b28e8719c4228844f07f6106c3a141b9834a025433e88030ce206e448e8af913662bb24f3c053046126ce1a582c513662a84563885708c62314762491d8ce2069404a867d100606e428e891d06a25b3248ec2c5237623362318c4883735c5c57b8b851a1e3174090839d0f42156c0dc8cf129c254ac44194cb01b20fec56a816f0a12144c74d8cfc8373156c3d0839d02420d240dc80e12995200e125946b1006296c54b89f116ca2a6450388a1146e494c36b8751024254c442b885110a62a1cb3d8a7d1002211446a8a8f09060cbca8e8a4c900751acb8b89eb100627fc53096b314bd200e51b87af0792215442b88ff118a200c28e8a710dae5a94a19480394162a7ca6c8ec4855734241628c7483f30514ae694f4812b1dfc04a8e91170104761d887870efe58aa04ac1a50f0e1dfc3c6809517020d6c1e8935907aa0e241cf83ad03f2076c0ee833105b6247c466811d159a3bc43d388032b9e03845578ae90fce2cda08ec2ab023a24741648bbb16f62ed436b87250a3a52e42a68545175d24765ad8b6106a21474694854d0a8a2d6208ec11d17710aae48e89e702420aac6d1967b0a8a2dc2155c3510f4e1474af980e108c60aaa4f3c2c906a204844f38c7518661b5c5d38eca93cf0d443d2851d08ce57ca48ecda10242247466b89fb1b4d247616487ab08ce30dc3f38c7a919b2a244668acd13be279c4fb8ef10dae1c942ad94b8919b27e4466891d153a27f454a49f99416283450383511a5215342a28a04923b23343d28351024224742a289f9153259ec54749f9ace6153c549491dac9a2a6448e8a4c919b293c54f8ccf2dd520ce2ae93fe8ea31454a8541258a4652aa04ac1a50ce204941c48b81073e0eb441980950ea22cd41dc86f5067e23345578ae9166e0b74392879d13f1233619f87a50592573c51293511de11d4610188cd0ea253bc5b98ca502421e7436b89fd1e5e327464c952f01121b9c7878c948ea3080c3d282c91696307c617812106a205fc36b8f2f184e27f4614952f184a15743a8938893fb0d4428e9672919b19c41dc83450dea27f45048bbb16f61e7416e87252bba20ec32e8847119a07541b64a09868a080c09089e519b21e74b1696990dae32fc6688f2f2a5e331a4f2c12102860d144f249fd82861bd41a282030ce21e9416489fd16c25a5cb4c8a0916aa54bc5ad49fd85920d144fe95e702425a7436b85090b260d1461996050fd24cd4aee49fd82860d1461c812113cb0b740bf966b2bba1dcc10ccfb5107502565668095185a328a04ac203078a27941648bb9012a335c6d3812104320b744fdccd3123927960a1833d186e2d7c63d82dd02423b2cb3588490eee585a419c67129e2290c41989f313ca277c4f389f70f4a0ee437a82dd0e4a27e67658849108e197446881d71d1d20ce3388a4329e227e452089fb148a1e940fd965f02421b5c51f8f2f147a54bc04486e7106628ec284818893f319c452194f113f2142428e8593153229345038c69145927e60a18a430dea53c452889f9141a27f49b782dd2ba92946b4e81fb028653145284a43a9e22b3454d8a431416293c54f81fb02420b74392879f123a591c6428ccf150254bc545495ba5ca5152092c125270231fc0d2938118891f460d289ea824b069415296d12c820cdcb138c9f024a3bc43e888a3859231423e8d4470cde5112092cc9f054a0a7410f96d12c820cdcb69877f07a607e40ee96270f0e1e343d387d108ce118c337866d1146256c5578b11166e) (ReplayFast.packedGroup 6 0x8e0bb82c518a205dc16280950cfa23340d28177004605020d2c1770406025400a877f1d2219f40d296af29b206d4af487a10b16232442c94e719cd05de0d289eb034a1dfc00a8e9114a606945378a6b034a1dfc00a8e9128d6025428e86a70c0a29c40b8c6d70e2a539a0a0c2032c06232442c851d06ae4042011c015074a0a9200ac095002a1994011813f875a0a92011c095002a19940a080230e865b9c09f80950cca19e4a1187e6827f25fcb05402380463b1c00a40238282005404a86652dce19ec33c81a50436008c57b832f129e05c418882af02fe16fc1c894cf15e64f1cb368aee80471c7c1a8814102ee025400a866502821c7c0d2821b02e20abc0118389137e19f409f8ce30f4e57cc0acc46319b5008e04a80150cca5b9c33e867b0cf206943c3878d277a0a8cb888023265e16fcb498158855f025419282ae8e3f050400a80950cca5b9c33e8679034a1e344a396af29b205c4a11871f066e2b546ea8e0301020564a4b85e382ae178c74d471fabd226046734141834a27ac3908171034a005404a946b0fa21d0c50089352d02199433c94232dce1c7c1c481411262582c3f3d2f50885050612587870efe1ea49298daf1b5621540a088ff0eba1b3cb3b47d1812a0054332867902e2508cb7381a5128e582c22195fb25e91c860d289eb034a28040d28095002a1994a35817114de086c390832514a604fe04a89bf002a1994b73867d0cf61e1c3bf878d0f5236bc6d5813f00d605643ae969327920f849e54325812a069430d82a12e22026499783248e43025438fc6651e6905c604a80150cca1dfc3c3950e802b05c4a458014855f19841524015802a4b4c1574715920a1c5a24bc90526dd0cbe55182c515410c4656f82c515810abe3e88015802a522c0b84015802a0694500817796fe0b145a84015812a199c00a8497054a0e240d280950cf60cbc0b88743002a0abc81383110f3a50cc30286d702421c5c0bb890301b220043fb90f68b77427c06c9048865f0abc188801502e2025416295fb2a6219ec7b083570f3a1d42188c09502e20abc00a8ce90cfa19ec33c878d06ae0b143d496c9130626143a8968518d6215442b87f5100257ec2df963918c6146c6d580d921ed005615781fb02e2025433e867b0cf20694125878d28d61c5438f879d0e86005449789310b7e1b5c090967b1e5e296452b848f2c72254c37387211c9e0b9c1d940158f3a1c54a359531065e0ecc00a8311004f199cb73401587ca00541ef80270b7624e409986e50ea21394291893c862307ec4788855106a54c43ce867d0cf619e43c685bf0dae04843a883112cf60b6c3f396390dce5a8c53d47e794f22924542432f8fce0cbc3ffc21f05391f9e00a80270b7604cc3729510865f1e3433c867b0cfa1e740fd88f110a62354428884510ae20042df87ff0dae04843a887e72c720cbc52547ff8cf619e42df81fb11e2215441a879d0cfa1e1c3c686d702421d443f383112cf658e416d949315091d0eafd80948e3f069438a946b055e07ec0b880950cfa19ec33c878d129229844a58a3314ee1ea492980bb02421d4442a885710a22a3441a880110521c7c2df96390dce2d3454183112d1a0b6cb518a928e432d343f3471f812a19c43c6861b0cc2318415282a102ae0ecc14183712d6a0cd238aca370da70e7453042af99ce41cc67d41b98286399a0dacd0f153d05c604a867d034a1e1c3bf81b9036a05c459889f1155a2c3c59995b115965aec0fe839d0ae20eec369839f07a20f4c0ed83830e2a0cdc157471581c257ec2cf90b28da72ccc556839d0f0e1dfc338878d15ce05fc392871515b20d6c9ac86d303b6077448583312742247c2a28aaa8e2b1c943ce86f505ba23444238eca855f0eec2b8839d0f3a1e1c3bf867107a20f4c1ad81db03ba2b6437a82af16421c549a5838315ce05fc39282dd1f7d1c56338878d0a06141c28483fb0e2a21c4a1b42af95b21e1c33882af07064e6c57342af95b21e1c33882db2696053437c88410302213c5939619089d05c60da8d3f06a22e3c04a871f2bf60abc07081b9036a05c433e8d3f0f3a080c33881210dae3cbca47839f1a5a3f141ad90ab0b3e4cc238fc1b50e3e2e3a036c3510a2a1bcc0a2806c8e3f06d469f8351012a06e40da82af02e219f4b5d8d3f0f3a080c3bf86710f1a1c7c09086d7073a3cbc390835b07a24d641cf81dd06620b6c48f8311106e20c4427884508a23b2c1fd8ecd19891c8604a81b9036a0abc0b88d3f0e420e7cb4d4721812a06e40da82af02e219f4b5d8d3f0f3a080c38f81210dae3cbc1ce877f0f0e1e341e981db03ba1c841c187430ffe325c3f384830a92566414e47e781121b9c8914743840604841ce967b0f3a1b5c797969d2c5a27942848cbd198a4d9466547218ce21e3416d934b062220dc418884f10721144aee83fb0a0e325a38fc79d04061dfc3c381210dae0e74797967b1aae357c38f8c9306b60f449ac9331073e076c48f85448e3f080c090839d2cf6357c3ce86d71e5e355c3bf878d2d3a58b44f285091a9a32ec9b2839f2cb105c633e8da5176e35a41a885710e3e04841a882030f0e1dfc3c68ca1028659ac66a839f07a6076c0ee838305b64d2c74788410fee05c428485150a06364a38fcd690ae22edc3bf81210f1a0d6c6ea83d126b20e7c0ee8cd50662)))) (q (q (ReplayFast.packedGroup 6 0x6b42b04b7b8ada15bc07c847c8fcf15c42b6856b0bbe4bd47218437094240247d881ad012215842109307115d024e0498fb10fce22242b8856b08d603847214b758d2611a25acc5710ad62c4634d84688fcf15c42b6930708420244721413b821200a2049cb7516f615c42b58093085204ec68b46a38ae215ac68b413ba03240245b78f69008a04ecab690150d2604ec284948b022e1ddc2b881cf03ae1db4351945119de2c446b583572c111a8e9ed8135020a151409b877b0f0e1a8c5ce8d4f0aba35b209dc58d1cca163c3bd93db2bc1024e5ba900916de3da4022856d0ade2e9c09d8ffb0b1a39942c7877d27b607747f28503012504ee5d38b6f1ed22dd45bd9019008a15c42b6956d202a1a4c5ac8d6128a204ec3f34b5996f640645b78f692ada40543498ba70ada15bc5ac8b811b152d665bd901916de3da4ab690150d26390c0228b971bf22d6420596a701012d662b68b58974f2dd45bd901920122dbc7b4856d0ad635e45d3956d202a1a4c3538d98974f01147fd84a31fca568c9db4b7596f6406434b8b6f1ed2134c5ba951d09b215b42b58d351a6e2e7e3db858c972f15b42b580db1a6a34dca188a6896b32d6469b4b7596de3da42698fe509422dec80c85710ad6390c5ba8697170b03842364b75911222545ba4b818f6e4c7a5bec04f08052dee5b784371ed12dd62b6856f08fa11ec72a80f30d5e0bcc77c4b738ae215bc023805d08063e3a5b8c86108d52dbe2ea85710ad6370459c885f111611ac167955696db22344094b398ae215ac59c4b6b8f6a0f42212c62b08492da62ea8eb896cb00b40394b63811e56441548597050d16263d5858896c308349fc46578cae50d25afc20300de56e25aac06716a92d6ea90858e96b31edc33e859103be117a5abc30f05fe43c25aac60108292d4e37f8504969b16bc2d3862296971b141774b3d977a1b6c36b8d2696771b1c361879885ab22141308813105a0b5259ccdc110c211a208cc11900e12cde9d485f52d82019c9894861911a218259ac6bd0d761e62599c27127992cc63999656964f3c5478981f69643175c30e4b0f842e1eec9ac4aff828a1454aeb4079841e070203bc079000201da57cc3491b552bde5728bc9143a0b145f54a29987a28a231cc63908692bbe2fe879895d73a6430e4ae98bee09da3f3cae7086a169c31c87e695b7301c56d4acdaa6e2b32573c43f0c6210ea572cae505a20b1c5074ae597860b2450a4ae3a9520aec34496fe95bf54b401493d700b60aea56dcc050db6307256ccbed143e0b4460c4ad3849a09748b9440789d2101c2704ad1aabe5592566cce9071632e2563c2770bee1872560c5b10c392ac6a4386e6955b17d430e4aa18b6a5a1a54fc5b12d812a5e041805700ba117a0e6c41700c24c220e5c05d010506d60e681cb0369047642a88510cba211408e831a952b1e1c3bd86a4951b1e1c3bd86a89517186430d935a951300f401a4a878bea1882542c2710c4929f612f891094f32cec5a382c7167929de5ed8b3f071a2f924a9c7ab0f423432489cd991b4615545da49059226241231fc63f12a520de322883694c3080cb404a598df659a252bc7a52e3529461a295dc949b19dca1b4a4b8df6384a522c7032b69290e300945c9483054476749cf80763a52323c9cf0c8d28fe4e793e2947b0174a5145fb8bf63ce248ec69f123928ee69e8d370a9e2e42516c5070a592896008801901090dee2f885db0c41067604d837b021e0672504c013003602124fec461138127ee02e8e0293f3243c89384bf094a453a466c8cd13f2314c15f8ce493f30b0c1668c3a93ef17e42298f44937f016c49a49b38abe22cc43049a19116238432649858f4a3cba4c1d23504da412a489c913057e0b34638482f8c664e14417498197ca2ff41ab8ab8920b24145f4497f957a2adc1638ab492a717ec7a7494fa6e24e3c44d494b818203a24a3cb39160924f612f961492731724966424f92724134132824f207d24e613194ac926b17ec12249319a4a34442308d22923b17c499d49139a0a0b0c620490598260b1c5e34903ace240340778d712d8123460268d86919b2f145f282c717f523265fe8bf90a222fd2438c8712919220e5fe8bf90a3a2ae2438c26704a2461a42cc6cb2b8d21362ea9590906f17349b6452789f2149a41ac52f2c2214b2414c3452cf10d0e1a1835715b5143e57f97131a4e143c698481d8f1a17e40aa96fe8fa308140ff8aa48e2f338c38b8ce48ef31724ac84743a7be207458147218a0a53e238fc6f506311c5e2308cda8e2b147467146798852116a313c52f090e14b2272c11309c9178e145818f074a0e12228c28b074e0a7a197c1090d990c9676292cf28a90c4628496aa855f17742cf42a387224d3c489862681471e9c051421990a2211408e95fc82b71e9c2888faf02b5025604a96c7073a537a0dac2191d1d06963ca87930c7e0a64b99809903ed05de1db86f5067e0b743bc8843109a0506747811d83a20db204ad67d05a2311a011c6d50a2e155ca5c4015812a0054a2880950cce005408e80150efe3a440bb92d3002a1dfc748802319c6008c0bb80950efe0054748867d02b2069428e802302ee080c04a96e70efe0054748867d0ce2580c46088bd11fe22041a893c319d21b5c0ad87170c0a336c05a845107f6268464085e319bd) (ReplayFast.packedGroup 6 0x1fc086c04509a64bd204bcb751116217c6e04061812e10ec2138097005e17142b8856b00c204345e183e8821b00bc04b842700c215c42b6856f0ad6385c7ac86331e7a04346e788b31112223c44a88b516de15847a881ad09f2395c2678b3908523522086cdb1021a3d445b7889d10322212086c05d0ada15a42b7856b09f255f4a6a85b1085211546c4849f021a0044452406190ee3d642568f51098e395c0848e17094215c42b7856b01c211ac444886917723cf427c8ec9093216c4214957d14e6355c10b80e900c2106243bc5c50ae215ac26184c91c6a39cc01c83ed10ba217c434888b177222642358f7d008201749a14427812e00bc21388771127224c7aa48778b8a229c430c4b91eb1109e04b802f0b8a109c7aa8e3101c22182213c097005e171445389a11c2e109c454409780fe00bc2b6856b16222e5c21b80971c623fac7cf88ef10f621dc3e488b5111622cc6f283f9094215845b781ad1fa6134c737409780fe00bc04b84a1174e22249838bbd11de38d42638b72977b12847d184c72a9239725d3c07f012e12841fc802f1132131c5b988b317012dceaa48dfe913338d44598de8812f01fc017809707f22e9c5b788971132222c43c8b73116623bc6ec4b738ae215ac5b98dba974f0fe42b8856f0ad62ef47158dbb183a38745d38bb8977b0fe42b78bbd11de3e646ec88b3111221a4aaa8c1d1edd2ef61fc887b10ee22d444588b31bd20fe42b6856b0ac206b45c0d5491b7d22ce2b8856b1779025e2b6856b09b2132c04b889916de38ac7eb8f991cd223bc0d6887b116a158204bc56d0ad621e44598b811c6a388c6ff8561012e06bc703829b1c212e0645988790ada15ac4778fa3170239725cbcb11005e15b42b58ff5180e38fc8028c1f09b2132c73d8fdf035a2e5c5b74c1f9c7e301c5888ff500fe00bc2b8856f0ad60fe46f980db08d6222443488952aaa2dbc7c48fdf183b13e468f4c0780fe128401792f5200a01142638e7a962300bc5888c0709724012588c02f0ae215ac21b8c1d09422c4260ec07f005e15c42b58c07097238d47d188ef10ee222c23580db07f237a2603c02f0ae215ac588cb11134130162b8856f1ab5223644688a88fcf3fac7eb89a10fce2dba5f6c4b9098e39ba5dec0db08d521b644584688c672ee44368427911a15c42b5869b1709025e2b8856d012e18cc2134b9d8f6647da470c7b30b19192613386930ae215ac234888b1122238446d86170c221b5c2cd8648839715c42b58b5908d2222c43b407f80fe072c2ef85db0d4e1a6c2b8856d0ad6346469e86991a6d00ae0158872934315bc2b58f86839701fc01785db1c7600dc2ef900f0ae215b42b7856b07e60fdc4d0819f20021d142b188af117221a43f28819015a3c740018911000e37bc068824b0806072c7c149a19c76403c2b8856d200210fc44f8fdb13422e1c2148b8c934306b49ed8e7680ff01fc0178b9d1ebe175c7b28f590e8a15c42b58697134211a25cec07f005e3d642b8856f0ad62e747aa87090972147c588c8a9111a2c425cecf590ae215b42b7856b173a3d4435884ad08f62ef444b4b9d9eb22fb46038c0517722e7479e4c059c2e15b42b5886f116a15840d68c051cad301e7a1841f8ae215b42b5869b08d22224448930711b6107c2cd8df097db16a47ac84c717da395a602c5a917db3b2479e85eb177221a446b8df0979315c42b58693113e11a47a88889111e21a445a8bb90abe3cf426384b91cae3b247aa407f979201fa5bac5710ad62dd25e4c5710ad637045e1c85f177b222c5884bbb8ada15bc6954b9d8ada15bc27c8b71085234aa5b8c5710ade344a453c56f0ad612f438483e9114e147a477c5710ada2e7203fc02f00fe2ef42eb8b710b8223bc6f9803f26e52dc643188b516e237cc6f484c30abd2dc642e88690b5217042b8856f00662eec5b884bd098613247f58fd71ce63b245be8f7c96e317045b84bbd8b8237bc80084c316e3038c430407f80fe00ba59cc56d1a41224e2618fea8abf15b42b5889280ff01fc34b8b3880ff2dc46e0885d10ce2064434855f0bae2ef403f830f1cf501fe0208e3f265a092c03f4bbd8ae215bc023805d08063e222afc30f1cee170401f8bbb1fb601046e08863116a15b42b590010abe130c2b08fef033e4bca2afcdc110c622d4455856d0ade15ac25e851f0dae157a5ddc4b117752dc606885c10ae215ac01f8b7107d92eee1f793b116df15b42b786b108f521862b8856b08d621841f4489f8ada15bc35884ad16de227c23d4b6f8ada15ac3a284ad0abd229610b808091271d142af44a98ade15ac0b284a90a422dec3f3c8951149024e455886e805f00bc78f8093060a3a0a017c0931d061f9c6fc802f11261f9472180db121240225acc5710ada18ac20f402f805e2d6480a402f81263a0c3f38df9005e15c42b58b6f049609c475280e3009a1f6e23580730fb6224a5b7c7e71bf215c42b58b6f174f21b44468b7381c611aa5b7cb6f1ed2176c2b78b330c463a942fa93471f1d1f9e5b78f6900862e9c444886916e61f9c80a827501091f9e5d3888910d22dcc44888db16de3da402180931d062ee47c787e720321a4c2e18bbb0c22092c0424bbb8bda3a94137936305fa3be25dcc5710ade55fa5d3c5710ad611ac0688b591c0a40525cec09108412e5e44f85609703)) (q (ReplayFast.packedGroup 6 0x72e030856d13761df4a4f80970efe2d6c2c7842b03be072c2df4527842e163a04bc0610c1a1ecc01786130d9e1b0429387bb0a12025c29186e6812f1ddc2b681cf0eda15bc6c78cf91b1a19e404b8e8a8c27149c3098bba8cf315b42b7838907360e3c5d592dd1985184e030860d005e1afc3be87e68c1b149c444454989ae14ba293c02f0d7e01843bf877b0852116443b930880c3149c44485490a4e01842b5842910da120c69145f1885233d22a4c88f0a4f149c2c6852300c215b434c8d208a4f1a645dd40978ada15bc67c8357163d01860308097094214ac2c644578d9e0e24929858d10aa14243f64097894200bc3738061005e15b42b5856f1b121cbc2508429275a1afc436407f8bea55ea030c56d012e34e404b856d0ad634d403081df2622142404b807e82fb1b9c017409782fa10a403081e728121a640f98569005e2cd425087430dc614bc2f085dd0bb23d5404b8ff482fb1e3403081ed08ae141c28286992b9501860be92e902fa018433c84f908a621b220fc55d0ffa20ca1f2c5e125ea004c2df407f8ada01fa0bec0610a1215b40be8d3900ff2c041a8856d1a7200bc3678777039e075c3b6807e83971a14204845e82fb1284297806080ff5824091941717190186030858d111101869748061085205f2030c02f00fe1afc3c6949f0d021a1403085be82fb00bc2f085d902fa025c7a181cb1ebd025e1f28b59012e3ea21f2d30710ba37020bec02f0bb217747d6841f201d01fe3c685f10a06114c2a440618ad61a644de402f82fa0f942c6806102fa149c1f288a50efa184c44c802f0ae21834688406182fa149c1f288a50efa184c44c806100fe00bc2b892f5001a01142c781dd0a0a4ea44498d108c27184c9b248a58ae215bc689889987ca1a6429348939fde130473b4861832a00a2306c893097a21821f2c5710ad60f9468b442f8e6e10cc21785be8867123c37d8154885f10bc2a043e58a4e05f403f856b0c1a0f94447848f137a1acc44c84090e6e16fc2198cf491331acc22c845f086607b45a985be911f15bc2b58d2c8c1b149c214886d0a4d15260f281ed0c1a152243bc1e708aa15222f8c50109fe07b43c6845e8a4f15ac43b856f0ada34ac2f8817d0a4e1f9e281861383ba163a2f8c17d0efa1632293c88902fa01fc2f886130b1a163c3be877f03ba0f942b8856d0ade34ac68a89bb090a141498484090a4d184e444817d005e15b42c687b30fcd17c60be81df0b1d149e21585be82fb17c42b6856b02fa34d224cc45908b61e340f6850682fb126444c817d0be2223c30984a10a4d223e24c889910d905f622c845b0f0e05f2436c5410a861e1c65447198bea141a24cc5710ad617c40178613093217c444c872f2b961502309c5f1113215c42b7856b0c261c644368d571a9a50fc6b4486d913217c438c95cb10da4c240f3854290db1c642f895cb11323e9a309c5f1005e15b42b586130dae366a309c5f1005e15c42b586130dae359a309c8990c2621b4984845903ce13e42a1486d9132184c3c394110be215ac69146138ade15ac69685f18be22eec44c861316e217c6017886d00fe018444c8523114a17c444788b10ae2229a458d30908b2077c20485910f6e18722f8c02f00fe0184291886d111e590c2f8867f002a188a452c5692a32223c0ef88a51162192498448b18ae215b468a48a7914e346a39bc7330e6e16fa436c0610a12148ca45886c915319f4984486d9a4e15c46888afd19ba0d5c436806b01c650a453248998ade15c438c84291a261c64214807f005e15c42b488a9113222c429188a51aa21b6c6b748b18ae215ac38c84291a2d226645487190852018403f802f200222642b8888f1aa122a638c842900c201fc01785711152400444c888f1a21226603084a1090622647ed48a980fe0f8c38c842f0ad615c421488a9138e109c01785690dae35a445886d91a9922c63978483026e07940f485070bea1874b3a87b10f3122a638c84290ae2148c688856900fe22940178571114f1b5468e48a5aa321ecc39781e12cca2baa38cc509005e15b45dd88890a46229438c86d916551c66a458061005e15b43f38d3919c2521c1ab8b8d02461ddc0e781d70eda1c62452c52316712266030802f113e2dbc80787c9086e218c7af8e3b0ba23c1244bc0c308bd223e80084c3098e3d7caa48e76911b590c30e85f508bd22262b6856b1a6921de2b68d3490db1ddc0e781d70eda4c7242fc78d08a6141a3f3cd211a761b5469c46498cfa590a319c5710ada15ac6af85231a95126636d8d68884f17cc37d85be88331ec435441cb8d26072a030c419084e0184349802f0ae215ac31984990942132c7eb8b6f10da225a24cc4270c66018401785c500fe1262319c061005e1714324807f005e18cc25084c707f22e02319c02f00c21a4c3a2855f116a2394326446980865182213c061012e3d640178061012e227c7a88bc90d960bfc76a4419805e018434985710ade15ac20c8427113e3f4c38484b908d2223428f44279fd63f5c25387e6883300bc03080970d26171403f85710ad61064234888f1156268425084b9084e12661fc86491bd1109e43089a0883338c420c802f00c2025c7aa869300fe15c42b584271bca0fe42508feb0abe22c44458b84884f00bc03088b3111e22d47f58bed0abd106603080971eaa) (q (ReplayFast.packedGroup 6 0x89c756862d03aa173c0188223101e4c1440d828505ba08aa1f7cddd1da6089c0ea82891ec60efc3ca878307820f0c7ae86a50d2a30d416e8c2a863b360411381d5077e0f0c1f78275063a2f021f7cddd1da60bdc77f431d844e377476981d507820f0c16e8bbe844f385418e80d91b9a360411383c3077e56647a082891ec618ac00e891106d6203c34a881b260e3d747f18ef71e7611147ee431d9b020c72113c289003a1e543c183c1077a0fbc15f82c3044e1aa464143ef87860efcacc8f4105123d8c70a862b063a0b241b5c5cf1b96244218ece1507860efcacc8f4105123d8c48880af806e02bc40b4315803e003c09942899c820074791829b1d5a07541448dcd009a095c70a8db902ed0a26791831d053600743ca81f31c2a0a24ad68037062a014c79d93091fb90c767918f5d1c2a00dc44288170fc619bc70a95ad077e0ef455383b28513566c01b95ad003a07cc0f083c303aa093418a80531e760a2477f8f4901da09d40708a0e862b3ab400e81d5049a051a144d59b03aa0f041e18f4905120c5470a80e114460d044f14315803a0f041e183bd18420c546ee8ed285133f740f0940283af1e540f9930883ab00741548eac839f081410489f0838703b4a99414989da4d1a080c5770af21dca07fc5d51bd902b671b80ad1eb6070c2ea80371eb638dc2ba85791f8603fc1f7844310ce18e407087e51f5502b60568fc301ff07d40f1843f01da15cc2bc80f78cce54ca056c0ff1bd638dc01b81d5039e010c2bc8fdd1efe0f6412585730aea106c58a84371d86401c7e1808f0b9e18b40eb868d267a237c47393050fc60a2405480ad01a205fcad280831d0e011c39487bf0a7a03dc16f814908ee040445641d7962a3b0c21b90070c5a173c71b808f01fe37ac01b81d5039e3f0c2ed85791fba3dfc1ec824b0ae615dc2ba86212a6616bc2d885e50bee034421a8e9f0152007c02987dd093e563c3df880908f23f620eace3703aa3d6c0eb8fa5086e401c4888813266e2c54761862d0b9e192c34b8fc283af03fc6f581d51eb651347bf85770af2075c2e9900b2b3a55347e18fd91fda0af622384ed1a25075e71b809101fe37ac0ea8f5b006e088c40b87e3057a075c187900a857b0244a268f7f1cea02e4ab68e251fda3f6427680a901a256947e141d7902e51347bf83d903ae03dc3e5805315123a7c143c2731c79075e73a949d0171075671b80370baa088c40b886507de070e2b984a10386402caa18fd9094a14bc7f641c3897a13242588fed1cea57147ec40ff9c6e03fc80585d303863e9412f8b152b4e3b0a0e1c0ff2016174c71b825f012200dc7c040ff9c6e00dc12f80d901fe3dfc1ec95c9006a17640ea8fa50122530c7ad80a903861f743df80f72a9639d20eacb151d8656442ea85cf1eb610dc80340ff84be070c01b85770af24f6474f80ff1f4a2c5476181d1855205da07fc25f01fe530c7ad40ff81220f6c2bc857727b23a7c1f080d904be070c01b959d1fb202a43ee87e3260a1efc40b8b6301ee03fc53e8ec31cea02e477790070c7613742fa86c107c9070e2bb8579009a013c15e40f781f203dc0e141cf84c200d20e1ceef2b823f620dac7930f021aaa0c2c7a3069623c442a961b10a5060e358848082ef023c0a3c1470b2e16544128286828f088c0a0880f0b364c1414341419bee088a08ecabd02422d1a02ac33f05ba1bd4392879d0dae04740a081b5106223f448588f10fd24dbc389874d0e96045c01d84bb0b86051c4248ecb269e0db41b581d303a207540bc8183030a18b47478177107e210c34785e7039e099c1298055025a1f043f540558a12147428a81c300aa21bc43587c903ae202a0e1c31d12da26ac10883ab03850c762c9899e80ab015444e880503af11f435c4055904e002c14380550cee10020e7c03b2b2a088a0a3c6d70e4a1e7416e833f0282242c3a586450e9a1bd447e87130b86181441887e926de142401d811d036a23c4189865d0632294474782530bda075c0a381770ce21a3c27a8457063a2bcc0e78b2e863b089430285930639115e22b8593156d13d625d855b025a5b14308445798262fa40e7c7b90d4906d619f82dd0369050641c8845028105f652180cd16a9025e1e186870f3101869e586aa805f15bc3b681d7039e15b42b88777005e1b3c030809709ea05f46aa8633161a358c22b8b990cf20d5ca458cec88af15c40be80610ada13d404b856f1aaa148c558802e82fb15c403080972916336c22b87e702f9115e04b87ed0fce018401787770ae2073c3b687b30e5e54640ed8e190dd217743b18d1b0696115a3f6c7e70a5613d23f3c4f5012e01842b8856f0a46344a3b9c5f508211a0647085e10b1e076c34086a38d7e134437144f580c215c42b68d15012e164c030857111c21a8c3b981db0d0213d42418d111a3a336c68d953115f51dce2c780968d4701842b880971cca2e1a27ac09711c2164c030802f0d9e1dcc2b881cf0eda15bc6758d5d16160e6c2c68c050f6e0d5c27a8d588d0315143bd858c8333066443046798246146cb044613875651ba04bc6a300c3025c680806089eb1a5c27a92528c1b08541e740978ada15ac04b8d348397176430e40978ada15bc69580610f6e15b469b80610f66025c01781cb0a461b8c2ee85d90d2e1a6c80741cb805e072c2ee85e10885) (ReplayFast.packedGroup 6 0x5da4fcc0310b9e372c11140759f6601d24f3c5ef13cd12ce8ab84b325751dde28489f885f71ddc17d4aaf864e091a53fc78d056d22661d582a487c70e5444c43df87be0f8c21d4a5182561b6cb1044b1a57249d425892c2949b19f422c4975a22e447c299911a92532bc448f810f026d1d9eae88aec82fb05f43b34179949a25d44948179149a29440be89752856021ca47817d273e1ec43dc83b2871f0e3c0114a73a4520c0c92a4a5da952472ca6a43258d2e0c92526c17900ba293404394a925d605e452e936314e529760bc94a90bf64bac507815726622974281942d123d29762fd817d16aa52a4975815702f20f0c7578d7126120854998805d289a4fb450796a7010a010c0208a250c0213e452e8a7f0f7a35ca53fc3c306fa1ef43cc4a5da66214bc52e82e714fe4ee2553d1cb1c060aea4adc39512b529fe37084e694e74f9c3084a5d95e2139a528c17900ba29368e58e03057603040434a2f87660a920bcc179010d278e1618a26893b2cec24e49ab97ca0b145e249298d521aac2fa93d091d324a4609488197f61c6e1648bc482f329441af817887c3063cad4417994a21ad40bc805d010a010c5048a2529da26ac521944d07f60f84a6a84151c0616bc5178a5d0c8a2204b06871b05861184624471b8af62aa43d38805066e0854a2c8b051a8a1c6c103852f2cde592c559488193c61ad444095a907120eac47448818af6220c10a839f07a61e6c55c82070b1622f44408bc5149a2fc252ec2a5073e508a528ca510cce2332528c9ab0d4e2332511c4f909cd283e2fe87032af505e602e8a09144a53b44d58a4300d60fec1f08a2314a2283c52e94d5082a0d942d285b1148a05e446687b700c105e65e783bb182a2fa455d888318022f543d482050ae202ec33b86f5028605d4a1c87f107121f3c46595a902f21c74ad04a5dad4e241460a8be91576220c1ab82052cb6584c3f68b45182e302c1cd836529ee29140a18bd494a3290c5288a5d17f128be3dc8a2f200529765218a511446017451289ab289a2014161835f29aa380c69e8a2f877a1ee4a3e839f145d288e5218a2318a229461de8a2500ba51343dd938107aa5a9c1cf94d51c0628be1b18d730fc9288e5e28a0f9356290c4fdc365100927ce59f950917b5278e5fd89d588c22fc24ddc2010a9e4f3a4d5d3e90bea4f4422148e997f62f145ff8bdb11d22cfa4d0c05d29e525de2d0847a92eb19f44fd496d92f625d416389769253286c1648bc6921714740a1834529f523c64bb8929058a25d2474c7250ab6080444c89d505521a6ca61917a91b32ad416489e090ef21dc16782cd13d122ce8ab82ff21e922c6336865b0b7d22b61668a54914f2e940958aae914b44fc07090849113222455e489b8ef61b3244cc7a10ab6256a449c5a71bf9223e3f28113264922264f982cb15e921de4f08ab705a22af2436c3ab273921ae408859b2b3d2186430869b26ed2186934869724f9210e56c8843059e0b3452f484395360b2c68544c194fe210c60144bfa48e12fc88984bd224512fe25f84c12491210e1658cf2907f0b3c1688be690734974928483397960b2450f48318f0e0ada3afc7b50ebd209e6f8946911091f2e2db87ca904b23ec41282c1057e2972412ca2f0596310a405c7b10d5520161308ad28ffb19fc00a46658cca0a7a3f6c515028a236457f47eb81820aea3f4c0c311511f9e10596008fcb1c0cafc47cb851e245a3e0c5b10b5218723bbc2ff061a0c3c87742fb85f60bf418591cc85f7448c17d90fa8edb4be421247638286404c52842ab85564cc2327c5a71c350b7e9538275244108a613395c883d341c437241d183a238ba0eac5cf049a0aa434b930083a307447f9803705be00741df83c3049a24444078817260a1f8c3bb8ebf2b3255dc7ce41d1845207543b68f31003a0efc0f081e9077a1d8c3ad83b3049a38bc01b81d1009a378c75081c085bf1db479883bf077a067c1d982df0cde3fca16fce2f0b9e0ef41df876d1e62067c1d982df1fd21cfc0f781f303c207a41e081ad0c9e39b4474948310323ba448882f71d022c9a3cac4dd01111dde154889a85bf0efc1e1862d0c563afcacc8f9c83a3007414d81d11d7d08a671782291fe60b7c14d8ebf0ec61d6c01f801d077e0ef41d9819f15a22da216fc2df0eee3ba23b6c2df05f63ba23b1c7631ff10b862618f0485bf0efc1e08e091ff20c3ca418e6c84530efc1e087631ff208a4ab38ee884531db475f862d0b9a0f5c00e8e2f0072023c16f819f2aca08a43ee42df8eda3afc71782fb1e62023c01c862d0b9a0f5c00e879504534c14ab0889b05c20b7c40482290f7d1e561df83bd11be388439f83b28eef0bec798476d87860efcacc864507ce11023b1c3bf07820c3c17f8e6d29063ba2394c3ad07a51c4e2bb94728dd716c42d486228d731edc33cc6670d5119c606095928c6705fc1b446138422184a308c1570e064cc419a85e784660d922f2c1950916150a29ed30b027113d613984c9987e0aea09dc0410275127e1b2833286db1dbc1b644798f720f4223bc3ad16d5115e3dc9002880316942d886ea80ab0e4c02a43ef8f0a0e0a18ec43b0c72110a144c5b50b5a1872142cb5723a20bf4895417b82f6000a12bc5d50b92480a113c5af0b4e18720eac01d07de0c746e68257009a377476982891ec6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xebc1c0419b8036004c0cd45ad8b5a087411087e50ffe0e2400d8013010209ec302899d12aa270c4dc86f30a2a2c6a2d6c01b00260d6c0cd4419861e43b21ddc1451b790e064a480551259086610c893286db1454b0f421984321ffc4be89ad05920b044c6897b13b20d6c1d683ab12b20f544ed896f1006274210cc7ff12fa26b416489d9075a0e7c4ed8055132d066e040968282b702cc00d85ad043a16d4009815b0c3a2ce20adc67d0ffe16f42d6906b08321b92059c0b31266056c0cd948b1339066e4db84631379056e5b58932816725f40ad82c90165056e0ad80b3124e1a345b989ac82b702cc0ad819b126e24b42b8821912921e7c4be867506da23f41c0892b00aa25121c0c221043a1f9449d8925128a1454379835126dd0db6110821d108a54ec76582dd12561f9449d86f3128908663468c7a8337272c059415b81661a343ff839f135902ce4a189c102b602cc10c89bd0ffe082c3f38b6b03360db41cf899b0ab61ffc1c4899912a20d44595419b8ffe0e244c8819b0702269c4da81810f420eea3f3c7ff12fa258c1cf82c512c90eeea5b830f13750866059815b1286249c4a0892d033624fc2a781810ffe0e241cf8381125e25243d78b61296e0c244dd40b382b627044a1897d0776088410e8933058a086405989c7124626a433b836d13a6255c4eb805500da262c3f289c8843325f41dd8221043a25a449089650cee0db44b98971129a015403689610fca25aa059c97d126602cc4e083bb044208740bf821906da54244ee895d0f4e27943fd898e843324cc4be82c51339056e4a187ff12fa2dcc0ad82c5134626a42b88677074a0ec44c889b50e4a1e8410c898700aa26ba10cc97d0776088410e87e5134a26bc28886f326f21f9a0adc7ff044208744a0892f074a0ec449689490e4a086449587e51276251436b815a84331ffc1c4897d06720b7410c885a96e70eac3ff494392fa2dcc4a18c7f13b626b416083d5190625ec1ad899713b201544c64c83873e1ffa63fcb7318f71ffc1d689ac96e72dcc35c897d054e1ffc1d688f198fe23c415f892e96e731ec5b946b98ffa1ae263fc97d054e0b044784b738b5a16f4372822116e636ca63dd451138131d62ee968880cb01946fa4c71844a4ecc2fb8a8898db032c0144c6b8416008a528c72514a131a602e808298cb13fc74d86fb05e11fe63fc840480d316d42fb85f500d200a2631c2ab16aa2912410c7230a9a232c45e80748c2f011408484d30271185641089e68b2b185c2ca861495df17e4577448d891a1b0408a48b1885210ea24bc34b092e54f21efc3df116130461ef8c108f970f7c3e5413b87be04ea1f2c3df07c910be1ef842e8e6f0f7c39b442787be109a0ccc3df033101861ef806095bf0f7c56f4c6187be51e2545c3df1515195e1ef865698bf0f7ca3f4c5d87be53f262cc3df28f51ace1ef86b298a30f7cb374c4987be382a623c3df2a491bde1ef86f6988b0f7ca8d423787be08da341c3df0d05310e1ef949a8ca70f7c3294c4187be4f2a48bc3df122d30f61ef935a98730f7c9774c3787be4bc25ecc3df17b100a61ef80288b7f0f7c2df431b90aa214432e8845063530d6757809e98671d143264c2f85660a82616c221043a435a615c3a5026527f64db89fd13792eee2a2831c9757146c5dd46658736199225ec4b909792b961d3945e886716c421948fb91f62b923a8c7a90ea12e062de8baa95ef12145c045d183262bda170c5d105c1073e10681ce92a71ebc4a94c29805e398a613c02f1e9530960178dde984300bc7e34c1f805e3f0260ec02f1d2d302e0178ee0981300bc7864c07805e3aea602c02f1c4d300e0178fcc980300bc7ca4bed805e3eda5f4c02f1f9d2f9e0178f74979f00bc7dd4bcb87be0a9c4be93d697931e74af6420184024f3a4f2c39113c92f1e2aa962297870d44af34bbd867e4e5a0b7c20102dd2eee1a8962e8ea30d5c3a84b1b86ae2c6a5d5c6fd2de116e611085b8974f0cfcb4e4b97873a59ca5c2c26723852e062d896608df30ee437c4341868235fa51ac351278526b64be8a35058a0b244d64a35946a25f25bac0c326112dce012801302652dae162897c96d300bc796496d92da267415f897c92db25f4153896c96c716b42da862293970b244be498f93961f944c74a5182fe29425adc21128ed2d663bf81df26b1145e28b95e292fb25f45abd6312a5a087410f92db003616b410e80132c862ce6040893d04f625e20a3c053028d2cbe0c8831c8f47048403781728703088410f83a7070119962aa87a286db0eb410f866486370db418d483fa2ee094482b419b833620fa595c51d1a512bde172838695eb137426992be921f144c57a47779a822e3c2aa8d34889717b42e4844a8967449c48787770965020e0218082897b12f42539270943312e425b84a324e522b62a9855d0ab23672444d0af249e06b488c483f8442087c39d8386904b209457b44c1898220fc4568a1890ef21dc4444b1f81823bb203ac7a10b0d00ce0198074871f1c94106838e96231e342834b0d840e4522585c01508b1056e106834b02b5252e107894a95ff438417f90ea95f70e641a5885a95eb05146044ad9ac6a22fa569d61710911ca63da872895a30a94150839f05312aee12f824d20711e8e39187a30e992ade9838a74956b4c9c2a04177806e) (ReplayFast.packedGroup 6 0x56f4478816507fd04b606f80bb2b3a03f426b85730aee057409695bd29f223c20aec575160104b606f850b017604b407e82db2b3a135c01d803d04a605747bc81a7084a3ee20d3c43708e63db47dc41a19ef623c421b8ff71eda3ef20aec3dd01be142c05d812d0d8203f41f982210f2618143c786030b7e18a401d85c9007a094c024958708ea20247b9412dab3a03f426b803b007a12842b985770aea11fc09682fd1dd63b9c0ae89231db634ac69693470a9e56bc439415d8aea56f4ae18edc825b567407e84d7025a513429c887e825b00f443f95010896235c17e88691dce052476d40bb8a16045c06f803d066e03f42bb85750af253ac1fe84e1080e570407980190826057401d85c904a603f425083e910ba219c17e887f10d2206c3f78edb2a0204b402989e71fc622ec9a381a1034e02ec37c450b81be03f43028e0109ba136c01e82530ae615dc28543fd8896236c4328dc101fa045c27082fd0d55057617e8ed681bf057406f40b78ae615d43bb80b70a9e15345ca4329a9863daa0e1d4c31dad037e06f81c3065206d407e84a10ae615e4a9994eb1c0a3f4426f95c107f9142ea7c855281bf199c06f43fd8ba60bfc76b8e891dc6372455d80532605070e19480df01fa15dc2ba843707fa15fca8381c287fb03f471284d9084a3ef47dc8f9709da0ff2212c5730aee10942238fa11f3615f42768d2c884b15cc2ba85791a2e34542be88f087ff37842998dda865306d406f8329020210dc7c88e931ee23ddca758f7b0afa09340808f7703ea15cc0f185750af20c3c72d8e251ef214cc6078e8704ea03a2194c5730aee0ca42968f9101fa137cae08806865304040da40df836a15dc2bc80df06521dcc7c8432981be0ffc3c087890eba06d407e84a10ba60ca428581011cb63e2c71284d90e8a3de47bd86b111c61b7447988f7260e225499b87471ee214cc0c1c4250012060a3a3cb151b8e3aca285c5770af21dcc79f432981fa0f9c06f81b505fe56fc2bb85792b821dcc76d40df87fe0ca406f94eb07b203f426f856508e25704357850b0bde1d1a285c5d301fa128428583e905fe3b5a285c5d310ba202417f84730c5618b42858b151d51037e1ff832907b203f42508ea720363dac2f7883707d22174a7585650d5e2024315862d01bd0ca63c087890eba03f42b98577065239f471284d91fc23fdc2768925121d0ca607e83d90f021e243ae85750b9e248426c84cb1d0a391c73587450bde1ac469d8e6b0a66397c58a83291c9524863c087890eba15cc2bb89211d0a3ff4712890f1fce13b4492c9251257153469649258aee15d4695492187b215d43a2890f1d3a39c42f78e251faa1ac469d88f1162a3b04194c62d0651243e2b98577121e364c6cb8b24921f15cc6a085131611238e2bb88e30a2234ca471c5731a810ffe08b83ff2b8215fa1ffc11707fd142e2bb85751dba541c7cd44738aee15d477a95071fc10ffe07e81c38ae615dc29684e2836b0ffc0da847303ea15cc0f18579038638a2239c30f01710ffe01a85c904c2391405c81ad2b1603847e84259941a28142a68a0681fb4ed41ff80fd151200d412c850b08e6154ea618f5681fb4ed41ff85d929a603f42b9857701125adc43f8e708a174ed428583ff0bc211cc73894d310fd142e47183ff8f021e2428583ff0eb9142e07e85530a162c5a2a9c5730aea22b42a9854b0aa22eda2a9c5750ae622b45d9855717590ffe07e85730aea243c1ff8553124222b42ac86631b3124862ba8b8c8aa7152c2a88553176e198c5da43ff921e15cc2ba83ff0aa6156469a43ff921e0ffc07e8573124211845c749218ae615d42bc8b9b0a962e621ffc9211f7255047e884c707fd24862568fd0921f03f4285866f162d142e07e85730aea142ca0e8ba28a1715cc2ba855b0aaa35e21ffc50b1d0a12b42618e6b07fe3962285c4b91ce111ce2bb85732d6d03f607e81e303d6070207ec95f0762550448789210aa2142c2b9857708e603f42bb85731b2614346d249218a16243c4af83b10aea15cc6ce86db12410eee10283ba924315cc2bb857525a21b9c2948ffc8a17243c4af85750aae152c490850b07620eac68149218aee15d41d88d8e8a17257c1d8890f0a16152c2ab895f071215d4490934106922cb2490c1f5273e2482487c90f1249249e10685110de6125a492c5751a41243e4af83890ae6078c0f58925124e24ac1d581c119ee243c1a48b1c921f33dc2bb8d77022e216c42a87f5121e2c72495c3b112bd249e1d88d82924b15346d649239dce13b476d44738ae615dc2ba8d931b3a11cc6c149218af224842a5854d1aa6118c54149218aea15e449084631ac9248653d8557152523f67f382ff1dcd22c64588ffc91e33e842998fd491630bfc77547e7828a2c322bfc7e70afe3a123f3c30f05fa3bea2b2c4e90aca137a355d5c11dad05c61a8817080c357ec62080610d52186432b45ad8f6252621d7c191147e0fd44584381861e43e216fc2df20bd086613c8086833731940a8850082b717642cf40b3900206da009c0b3043219f4009815b16c61aaa0adc01304321ee44be82a711e1004e2d6898903360d844e1895500260e040ad896687031ffc1d083af132601544e2415b8ffe27941cf89928027056c4be8221004a087c00983810266249c0908aff055230b21c0c7ff0742)) (q (ReplayFast.packedGroup 6 0x238a478c471028e006c0218fdd225e22ce1398275116622ee1ea858f0b1a077c3bf87b705765392459cfdd1175207e183913088e33b44238830722ad16aea7194d91a7e1ff43db86a888e355147688471028e006c2d5881f01c24224843870d0afa538c35c8d3e903f3b4413a8a6f0e1a45742be8a6b0d720f5445994e4828f006c139824b2a8a3f740688147225a436c8408037103e11c476888072282174cac8958b04460bfc87381b1101e43cc88c881b06e2279c189956e903f55143a3965d0a0244fc29394f88e8f135c329c307228d16ae1838806838730dc2804147aa8a207c0218e0d0a4e134400d82731fba176cb2e8501028e087ca7c81d12cba09d40e18ad5042a400c3a387b50b3d070e139827506660cb43be87850f1a17cc37e859f084a194c0e1414789a2140412582a1086e53e48979137210a16ac87490dd01220aa40a3481f860e207a471c0371e2d207e068801b04963f74898881f086e422489d8037088e024405487dd0fc64c1c40b84230b2e088a40fc01b04e6437c7ee91310bde014c068824b2a8a458c34b81d521d6207c10f82a7087e0274589959917b2122ca8e40938126147a46dc42709fd22ee04094f900b21402459c04301024cbc00c970515bd006e00d808691631894a18852c906f09348b7401ba9e6006caa280ad1fba016436e80570572564c41b803d0a5a53e41b2825d221120dea798fdd00b220dc36ed5450bb61b7431184cb0be6141a41bd4f300ae564c15c801b2a8a02b455c8bf9167e2fd45f28837072e1ebc1dd487fa452488c3a2922690f34aac439c2ff23b50dee989837b057520de2898ab8901b149c0434807a546134c8a347ef944e294c15f8a168f335664a8e8b128f2f42f486882bd21711e4e18791188f1f0fa417845cb942e118c5f8415982b2294a2d1c7370a8d060e2e5862b07b614cc358880d0b4621e43e48182832f065c014478991660c3c17e91e68f0344fc17e91da8e8f03b4757811518891c462ad854d1719198e2ed86f90086198a37cc67d2c911b765a985748b2b23d497e85948d8b00b478546ad8b1e16340ee95228d57053c08a40e9988a03a2331c897152d15fe5fd8a1717f2225c4ea45798efa1e342f98f66886710442198b128aef146409383490f5e0e5cb474297852e065ca2b45758bb6188a2b9c5d7150d15a61b8891e8acf018c02f81e282fb17ec0be8a428acb322c1a28b028aa7026c0f141bf8422063c1d081be8a7b0accb88453983c631840fa45358cce110a285c78d0bfa2dd420a406595821b8a01ac03500c913ce01a8aee893b00d45a5447f806a127223ac0350a79025e01a809688e700d46b94425806a2baa203c03516750ffe01a8b3487fb00d46e143eb806a3a621f4c0350d890f7601a94da86bb00d46214347806a51c2194c03526c10ab601a93b283ef00d499441f5806a1ab20f8c035261507ae01a879883c700d40fb41c3806a17643548aea815b083c6284009806a2cec7f84005801200140544035806a02b20dac59b0845069e02d8273283504b62d8812c8343204497e8dd6830306044dd412d8b52187a07ec911017703ec0a440b990d20522025d4d50c0501264f889ef0a2227d201ec00d295d00d601e80fd03ea07c42b9857703c607ac0d08049006a135c0964035807a012407e84a1009600d40d08a8904a602e42e4803b287a3c0205cc049007a012c05c8e0e809300f43c781f1009606845448225066600d4129804901fa0c1470084dd09b64b8405d870f05ee3b5c01f8f328343012c0da415da60e22541f5404ba9d600f40f881e30f024d643c7804b066605720afc2a505420a4c1d9415d83ea07c42b9857703c607aca7c8ad5164d04b6a7c8b2681770bdc775404b817609cc02540bb81764f32080c25f13f1037e4c0834d068e2bb205dc5d90201012e0f1879303ea1e042b985770af203bc02586a92a6653e47de404b8bae07d40f180ef0bee15cc2bb85750af21874a7c86631bce3ef40718e8714d61534538403d807a02ec112804b02ba00d205bc041026500f62b98577007a02dca7c8117017253ac71940b782be02ec18f803d0bee09c4a4180df29d60404310812d0f0202dc973835c82bf00f40af8e250176037c2fb827129d60404310812d0ae615dc2ba88b111fa243c276892b1a55057e05d80df29d600f46bd80fd09be57040af81a104be0ca20d0c2ff04be070a0afcdfb05fe3722080c0fd0b5204020aec0bb04e2037ca7580fd279a1bac080c5db0ac900f6a7580bb01fa00f401a8101017603f41f98b32825b1e243c09664807b53ac05d822501fa15cc2bb803d09c653e4ae088b0820313a42ec8b3281bf08943cb87890f0231c4544827127ed02eea7581a1025a057405d80350202037c19b80fd0ae615dc2ba8e9d1eae3dec6f384dd2b3a39c40d3842511e22c0469c815f1a56159c69a41a7962a10dc7608ff71c663ef4154894e834304b40ae80bb006a040406f86cf0f2607d42b985770ad215d413a94eb1d3a3d5c6da8f7b2b3a3f5415d824d17ea2ff45fb8bc509e614d415687110f4e2fe20aec5730aee53e41f394eb01fa128474e8f570baa0fa401f886710323ae2096c5730aee53e205dc0df0176142c08b81e303d615d4096815d024207045c6415dab3a03f426b803b007a094c2b9857702ba53e40d0415da89a) (q (ReplayFast.packedGroup 6 0x42ba2bac5ed0d3615d23c9c77b07051cde07080d920a517fe2ff8aae8dbb006456f468180ba2d54553461580160a1c8e545e78bae1a849e245c7801605e433145ab8bce0d822ccd1fb061e43f21a0ca5314de28e41a089ea897f128429784be8b2f0bac2df45798f2649522bac5c71e6d14eeb3f8c488a63540c6734521855a092228fc107005113b602b95ea8903178435144498892049c09589de889327b40908a0281772bc4177814f01750dee61e875c857b06642a241e183c207cc07642a988ae18920eac43f02c30274150415d8e6e15020a4c0592cba020207ec77d0f1a1aa200dc0bb00b20202005c00b060a006a05dc3330be61872005c00b04ea021c005827529e6015c076821506c902e6476836480173f74005824b29e6016436e80b91162021a05cc00b049653cc4068fdd00b21b7414394f9106d00be2bc85068017002c187801a80170a1c00d95450bb6002c21b802f09a202e405d82a116264ee4a8e93552b3218740f39312817710dc05d8b13054102ee0218e0d2a8a13447ee85f309fe18642da85b10bb61a0405d8199026e1b9205dc07b2a66246a05cd54509a210dc14394f3002e015c1bd85750b5e10d4a8e9599054100be914923f2156490c070802b835a173cac5400b803655142508fdd008600ac9148e0d09a245b490492152446488490f805307b200ec29984ed01f211f444e800b0122427a015c02f003655142508fdd008600ac90e920722d63c1c90d8e0d09a2486490b857d09da165c07c81490c2a112443787c9115611f429d851f0a4214dc0b087628057006caa284a11fba010c0158e0d09a202e4905920f213600ec07c809101c202a40ae87dc8173111c45290a321420af4852402ba42622cc855401b9fba5514021801b049609d413980fd005602ec05c81d52206442c8888e0d0b55075626c84dd09a648e49099231243a0af491f40b9817610dc05c84d909ba48e492190ab11e248fa05cd0d9220241e4887911112223834268880f221202e488340bba20a1374914402b81fa006c1398275049655142508fdd0c0a01ac01580bb242a441490484d909a6174c16f9223243e13b4358853308f6227440c81479e12427a05dc24b094210dc84f910522da482491380371222136426980530bde174c0a0880f05be487c154889509da1ac48cd847b0a622c4a015c0fd003609cc13a824b1fba55140a3802b243610dc0ea910b241e45c4852923d09b2244405d9232805700ac881843720f221d4887402b89b2134c2cc857d0f2e00ac90b8437214212049174797a40e10dc84d88752421166690c8437214621d491b402b8ba6166421b916b005642722ccc5d30b3242a48ba802b806e00ac0a445998afa1a5c2408c33211602e446f414781fa006c13a824b0ba6243c0a390a483ab442c269922c828f03f400d827304ea3f74aa2814703aa16ac269920b0b3248aa2cbc57d0b2d16ae88491010b3315f422385979a2e149c45d41d5aada132c88341478036092c2e9890f01fa09d40a3956d20f1051e00d824b0ba6243c07e82751fba426c15e90a281fb03f4aa2814709a6137426c801b04963f740ea83070942201c95892ab21924a1429984ed006e16620eac41b060e075448780e1114a165c47184470fba4a1c55b928a83ab434486990cd274e23d43cb40fd860e55140a384d309ba136400d8273049612847ee81d511b64a649619191257a10dc86980fd25950756943917d250210dc85c9285251a038448881d50d2e203c40b85ab234d236eaa2814709a6137426c801b0496236c94a92bb086e43344038af511e315f424048dbaa8a051c26e84d9003609cc12584a111b64a5c8c7843721a24aac96380e11222075434b880f102e46e42d5c5ab06d5236eaa2814709a6137400d82730496236c47892b70b9e4a4c864918b006e014c2f78141054e0aa43cc91b491e310dc94948db89da55140a384d309ba006c139824b094215f446d88f1086e23ca478c4ed11e2464a46dc4ed0902236c479d17f11e3052430a886f11560cf429048dba11a08bc0ea82a70f324252240c69701c224445b6846e857b111c47b41479fba5514250801b049609cc0a384d709960af424088db060e44ea46dc30722624224459c447114b243c2cb88f2903f174c4874481886e120440f45ab912a1f8c04e800508e112061ec84810bde0c1c86f4481901216ac8a59087006e12022d5c5ab229e453484188758d2e24443a3c875186516ae40485ab006e1d1a404c5cf0ba6458a3a3c4810b570c1c84444818446205c3f1880f112a03840548005011611c440486b122c61a5c1b544718b4218a4240853108690af60a387472a89051e00d827304965514250847111e2051c86d913f227a014c2f784ed22820af421b9081226600dc29985998b32088c4079307112a25dc53a45998a66165c2cc8a7525f611ea15ed1450b9e10fc840803702820a9c154879921cd056653382c519bd051e00d827504e6051c4788471057a010c45985ab117654cc3fe86a9114a1ee41a58158914b229453542bd8036092c7ee85db086e0af4843913901c21ab62238a62857b004c35688fd0b2e18a44879083210a236c15e490f81c200dca8b88e28d5b41fc89b913501c215f42768a6b0d5a299a47ec44711e6420c84288f7857a23d62be86ad1a2d23ce07080911ba6) (ReplayFast.packedGroup 6 0x289451f808694eb47f432c92248897112c52fc5c91e5529464cd8624947f4eac1fe80b694675354abd868516e902be0438527015d28c6a108a2f85160eca516c7eb119928164d497012b5126de08480b6815f021c75781e101a205e4b8e843b0cc6010c4db80af140a289e10a8a2386520212502c99b02f2198c1b28aa90e2e0d2c41340afa54e430494780af110926de50289b708751d563aa937a941b530c93248059106246c4024a0786ca037c4da4a059c7a10ea272c10709c9091e390891b0efa1e1412341a588b61164a5981df03da0692501c6a905e526de4d08663136e220c402c3631009277e0908bc6937300fc4ef4925878224920d5d24f218606ac8a042bf857e26e41668a7893df021c4cd8a2512da05e4b2e8443008602146229593106a1e344f749f18552021a4f7c6dd1199277e01b803b20f927760c7809a828300dc0a042bf857e2e0a4e2c78d1389276e37a81432e4d276662282b893af12ac95d4489891205724ead1a32b2242d24e9c5df07f127462e4958a93972acc5c749c58f0e1b32419c9c51065272612e9636938f0b245df42c3938e0b0c1678a32938f2a741608c78938b271416182cf1461271663b82c1153520ce4198c1893871acc22f49bd8d060aea29fc53f087526ee11e86f6857f29e415f8b5c937329e41618b4e86db1ea41b64827934238f44028883246a48342f58826936f268448d49b5a3fe26beb1b94c2929315ec4a444338b6210ca3f3c5130fcd0db61ab836c935b0e4c528469f817a30d228dc3510a3514ee34f853a930f54b460847cb8b4e1f2a11bcb57046d245e5ab891692af1b244c349558f4a255a331c6630015179e13885e6852f031414b414f829e5092156c2250559107e0fd841e86232554188469d8f4a1a723b1c3b90ec520be1ed882e9353088462f44cd899a55ca4d1c35914bd263e998823f28c525a6185830d22210a4e014819383260a4a41bc8370d41194e32995268fdf1fbc16082cb187524fe0fd893e805f50c4017445782fe531a196d6ef06590cc6198965118710cb6a9b8ce8805f03ac33384572cba00bc07e8331065a0cd44b480b8931b2bb40908b7e92ef0a8414c86a985420dc415244578d52115c333832d005e597407580fd0d4e0ccc4b481a70b5a4fc4a108a2e8d53199c196802f063e0d949ea87b9042a4dd41cf86a90541250e1078eaf01d63d34a768976904f488491a882721450cb6333832d0d4d19562968af70a5d0cb64c68667005e1a9c32a832c89c30e9c48f84e08fd30d24583429580324ea2017c0eb134650cc30d86190cce5b9c150898f0a5a1fa47a282952cba00ba14ac52d0a5e189c2428bd9052a16fa3f4c52d0a5e0a8415296e704e64f5430d86190fd23af49dc9599013a13f427d84f9151a3abc1b88bd90d9a136c4a1498f93460a84b73861913523d1400589a30496263c22b80fd2cba1c8456a86a0935301f403d861b0c321fa475e93b9013a105c07e8bd9092626424aac9c32e5225524d3cf1923fd1c86284872085271ffc1498384934b043c0f149a3933603aa354d65d034a1aa24cdd4330b8e14d24cccbd5182e305402a8bde9317262c5c9499785da292c177498f931e0d8a479cc5d0135165e4798d4085270a4c2cb8382891b1b9c24694d085d71ffc148838305d62f624c9d58304f5264661b8502931f50cc4c6c27501d5262e5bc8b9500aa2d9a389cd471726542465b409b81360a6232ac23327a90cb6075965d034e0ccc196877d0f1a17cc07e822125da1952350d4c323fd195e38981ea830b0e640c2465587821a8432a865711660fa419a4989849a097c12e903a930f0dd4177498186ea11ca4bdc25f209525de512835c92e71cbc0f549718a5a1c0c41a42ad803a0ab23bbc7e514863b32388c7770e222e542a78d3a92df2ffc5fc855b167d06660cc854292d7079404f8c3892bb2cfc55c8bff172e2fe2371c3ff0dc505460a8895c892b125409b49698cfe26fa4b3c3bf03c5152e2a58bb292cb135c37341d98baa09440ec496396ce2e4c51a8aa492c32d4c124471595e61c546834653860a194a328c1ed0ca20aea46dc8db14d5257e4598334867f365419f8ace92bb121c280495995960ddc63949578f4e1e746d149518bb21d4c2124739870e1cd439c494f95564a924a6c2b304ed25265d0855b0a9a2eba4a2c5f516a5250e31381148e1747f4385926c83df1e440f7872103a10cfe19f8abe8e771ceca3249418c0616fa49fc1212d4124ee2169308926f081c595493399d224be36b8ce691e732cc4798c8a925b351465a8c8d00aa350a495c78506ea0cd2492c8b303d51b7600b86dc806b00d4209492397ca4d045fc4921808a4bda485c0e31215246e2849708848f0ab41234903864e07aa0cdd34b033518de31b87350b7d1b7600686dc91fb350447e8d468e271c4c37f85be91fb2c2451a8c9091ef1bd419f80a291eb082c635876f121923ce02a8d3e91e32c2446fcae100aa2b5a46dca0114e227ac4018a6e9177081c4f447398e7216fa03bc0d900ed22ce38086fd0b7d01267ff804891631e943d38d3c8a37146c0938172914f0bfc84b413d827a57623accba5114e2bf23aac7550eb207aa0f9c0ef03e6240a455c099019d2276768811490eb288c297486f81865b02406c6271459201e0ef94668f2f40347a647378e6e)))) (q (q (ReplayFast.packedGroup 6 0x2bae34d8a6c95bb337469282d114c92b669908364947f04c451f4acb85a23232560d4a9264a560a1d4c3a90b0124d603c83b28197116c22c80cb12692a7e16782cb19c929fe9f68b55122e2a7c15a4197832e09ea157c2af12bd27ee6338ac30fce28aa4afc89312be0d8239cca7f13f514669a08cdc847328a45618c670a321e220cbc361063e08e411d83b30cda0f7c39c942f032d0dce0f2837306690cbe15b8917056a1e343c38bcb020e0cba55fca8f027230e4083833493f7245c15a81ed13f62f2a41fc83f09792af66a28d4108c2347255dca1717f6119c5fc4ab78ffe071c96c81310a7214b4267840b0a0d2ace4aa87a10f56369a557c0c718d92aae02f845e953b0e2c5bc4a9b8f22140a54bd5330af12a3e0079562951345e412890589433027c61b466b8ffe19ac61e876093af3c64922490598720cd232bca711a8a119468e454395da2dfc67396a9190112f6a619248880f101c9d744a5894a286425e84c3120912f650c89d724f112c63be8656894b12c425e927b094a4af20c8c1910a8515465db855117592a1e305869c8caf1e143c68656942b530c8e849ff85de59fc24e47918f0a1e343c88656896715e417d934b0966349453284671a452416256926e8af324142bc43ed87da192a4fad05101b242b239bc7370aa703840719020813302642a947e9820e11ca1a9c35314291906545932a819f006406783fc80eb1e8456c807486fb0df432045318a620d2c3f449aba0b6036485b46d3946e1b4c4ff49a3a3962c4a1f6d33907d925ae0f6896a8fdf2a9447e950915c10d563f789aa86a70d541a989a286ab27a41aa89f494f7176c9e64a75a37a0bfc90249ab9356285a51fc12f0ded28c600f86f6945f176caa447478b9e1d1c11141cd839a1dca513d04902ca441239eca1717ca0b445fd46418c821cf24c1cb55130527c64f891c08b97172c5fc497b84ba25ea2ddd01f0b75287e4598332930729142088e2d0bfa0cca131c98304ca098a50ac9e1143e0d5c50a4a258bb64f120a9c1530485288e582860b160d282618691f484c7098c8374a07a4860c3c17f910f25c647124f8c2ff245126fe2b3941a869f1554547411d823a26fa19dc34f067527be1a88bfc86770cec5fe49df8bb62a1a4dfcab9067a2f421a7c34d069e2c1a4dcc5db088526d61fe82f28e2b1d9c38a411d869a0d3c08e49a58f1a53322abc6b308b1152e45685570a9525fe4bf8ce9073a2dfa4d0caff05fa0c3c8cb499b965e07124bfc3992d951d663ac841692db33a4671854d19c1259e4a3812113952416186968a910f49b441ec2ff239d209e190837303c51d669c584f28eab0f041fe94be8cab169441e45ff85e659fc23943fd8216269219dc35115710afe1d581c684af1724443417b854228bc152416fae421b04087810b12ce0bba08ec33b15b902be53089de810b021c75781e104ae010c51380872cba3abc0f085ff04ae010c4d0866302f602bc4cd806b12da0214284954d147e2894ac28079188a5834ac982a1054a04743f585e91461047615f8577120a05bc4bf408584ae021cb2e8eaf03c217fc02189a10cc605ec4cd8655010a0ff401e8755258a047489f475584ae05ec04385271106195602189a10cc65614b0645ff84ae10dc057425784ae110a154c449059e1d6212bc82702f602bc12b8337010e03449f382a904ba530c2ff425782f6266c04382570c4a29d212bca51104e02bc9f380d102f6095c2ffd269216a499c2e482612b1656440d891a314f6491212bceaf077a085419493e7077a530cb06953f283e26fc2ff86550b4a16c43aa86e482df05bc12b482781be209a4b9c25d2985209e528817b06ca29d232ad4c32c1a0984afa831f0c730bfc8ef417b82f6010c32a808703c23abc31c465582f6010c04381e11d5e25cc0438eaf03c205ec0218a27015e05ec21b89ef02f626843318655104d25ce10b8a228c73289c06f417b933618940bd424791b22af20bdc17b12e6110c123817b010e0ae405e865520061dec0578eaf07aa18e4ae58bba8aef19bc15082a5074e566212bc95315f22fba0bdc0df010e597475781e10caa266c51f88cd0182564c06880791372095c0bd869b04c226d45a38abd182615dc5f5417ba406429c91d910d02f60fb24dac69b04c2047478c90fe82f706b40bd42478caa091c4f88179048e164c32a899b010e0344b2e900306be1df43bf89470e4215fc1a689b492e70d7c04348058692251a123c0872cba07844cd852702f21894503880500b6091a48ec7b512e519561b28655123a522c297491d810e0d941de965d1d5e08546b8899b0b26251c32a8a09144a276402194ed06ba05e45448121024e24745c44655810e0d945048a2513b2010c75783bd042a0ca4b2e8d7129da02bc54b88f906c614b432a8a9b2c1e0c7254dc41516aa16bca8684352aa60bca54bc08706ca282451289d900860ef4b2e8eaf042a35c4a76835d1336164c4a39443139604840bc8a898c4a0d8c48d91530cb244a253dc39f2b3129e6b3f83fe945b0eac5ad49fb85d20cd24a1c12102e524761d58942815f02bc0438a09144a2764021843a8c43116c5ac8458815f266c0bc80af010e198c21e85d7123a18842fb8a2c815f037c21f899b12da02bc284843b0086177c1fc80852b0a021c05680572b2627ec337895c947f) (ReplayFast.packedGroup 6 0x1f433781491d5e07842728593042e564cb538361006a02f4550888f17b113960f08eaf010a01f40a484e909ca085415c835f006a02f47a28aa117b217f49c344e580ba02141b087bd141e5cdc0f584e508e626044d4829c89d30784757808500fa0524274821505720d7c01a80bd1e8a2a845ec85fd0a06124418e44e980fa0d843de8a0f2e6e07ac27493250a7e2162274c22100ba28cca6a842909660b943ac44b380522abc49d41898012017433781890bba020402081e883130024042805d01020044020818906b613a42c987430f120bb41cf84b28313002402e808100820d842fc84e9031228a22fcca5d00ea0a2c726861083a3074402482c916450626561818916ed16ae14e8a0505f514ee2aa895a8a7334943058d268a1b0d844679736899317e4abd443192fa2704163899c881f064cad440359ae200d2203c27b06c90c861e687bc858700c4038423d80ea560a0dfc2c3179a306c1648a2080eb4fb403a412995c60324066841280eb29fc5aa85a52a0900260758075001204a40df939901e906fe32d829b15e24b6454284c8825301d419085090cde00242eb8645066e08f41c4829b150a189430e8c3f04960adc32a94e5077a1eec1cf835b084a12744c5871d27161a64203852316e2103c09481fd037e350c6478d31196e31543cf8674880f02241bbd4c305090dce9c58924847b00249c08075064219bc2eb8337150a189430e873d0496195441f8b3d0a4608f2190c0091cca03ac004807506420a6c2c980f4864300249c094e500ea175c30e80090cde18941258c3f16664e0419b82b70ca20a2c4a2832d047b27d420741a5876606941b040f5953e09c461f82b729c90026004935701e908e64a28b2081eb01d431280090cde01d43228271044e03d411c809b8756026c14e423992c62c6a07ac35b14d6236c4f58a6f164e147407a41d192b20744a448ace83a325641bb87c481373a44108877f25b20aec04d400981d600220d2c63706e60b9c1c340a3ab320692004c0750cde175c00484a10c4a2a1430e8c3f29ca092c2d882bb2396245c146828b03be54cc14d899b065a275a004c52f0012189403a40098cde01d420380eb00ea19bc138823d0536196c28687bd0026175c1b083c11166028c1d281d109d2137c0de8131123e1f9419a81ed12d630e421684310a7600220e8c3610f7a004c0e8891f06422a6c6338b77158628a45158953040e58ea0e8c7e503a208e2051c0130bae0ecc051837505ce312449240a384961f94a7c80a311b514362eb9643056d08f6075823d00ea129633784078bae195430e423da9ca01d413891cb080e19bc1b08c3f2a662a5c11e8a3f15fd101ea72866f053a092c145832d13ea236a0d7c1af03624202149c7ff2b32027414941d1802a28a428684a503a2101a207c9eb140204844f58a6d14e229bc5008a6703f61e7cb1e40758b56522c03a41bf8fe6237c09096f2825307f45848c91197234740908c89077204a203ac5ab26ae01d20b9cbff13e62fe203ac5ab00ea0eac1cf83ad053605cca9993ed12c62aec49e8a43066e0d8c46d8b1d1236288a0b9c645037e0cdc46d8b01163a05cc389851d164906fe1ad815791fa262c2cb87ef10061c4a094c0b50251028ea6189aa80eb16ac9ab866f0b560ef432281571d2208443be877b081e028ca99944901ea2c7403a8dd10a5e4b7c55b40f59d221deca99944904220d6c07a94b50b2d03d603a84671a8a350c6468055296a32d203aca7113d629bc53482070e46153436b807481470ef41088e910efa103c07a8b1d066e191407a81bf04163a443cd866f01462ff41678d428147162c45f88d5118223fc29c86d701462f243b783930e9215345ad946d196114e66a28a8717fd06fe53689eb14de285c30593670a3a1a7207ace910efa1e6c108866f077a191419b835b11fa103c07a8a6b160634fc2cb8c8b04061b5c0df8117105103d607a8b26881f1ffc284874329f2071c96c92df026214e43908a59081e0f7a07ac20b1d221e6c07a8b2b191e050c5868b2d822e071a595c20b1d221e6c2c588bf11aa230447f8bbd179232341c982c918fa529c61140f595ae03d45834b2793d6581c53741578cde16ac0ab8963163a236c593846728b12c7658e8a6a964f0cdc51188da92c70cdc1ad88db164e1d0ca7c945908ce165c5c78b031a7e258c6a04b279446322c5c78b031a7e2e9c6a04a2388ce35146a196631721055e33787ff0b56191419b88db16362c741b181730a121d0ca7c891b1106055c52c83df0c0224f20b9c20b156625742c588c114461fd40378173059e5b3a592c2cf16092c765fc82cf1a79288e5828ab914461a745834b1b8c8a0cdc1ad88c316392c5e58d8b17118723f43a194f91186165c5c78b031a7e258eaa981fd02425a8469a48c38416258c461839d0e263c6caa98d38963b23f43228b171637322c5c78b03174e34fa58bc8fd12c6230c5cb8b06962b2f2c15a49f5a98627d2580cbff17fa2fe44618b3e95ff2cf43a192aa93270d6c4c949c7938e2f5a57bd0c301b2418233ac675190914365bb8a2b0a1a28a257acce91a8a0b1c62b46d39142494a2d5c0eb0b5609ec369473d92fe2b3410994b48da724f439e4095812a1b4a2d5c0eb0b565392578c213013707149d1809a95df3c648944a9f8e7a2a7c53682cd14a5)) (q (ReplayFast.packedGroup 6 0x1e742aa82911a6e0b44670435d94022e442328b8685d342c492d881f24950a462fc8a01148e14ec53441ef86c208cca7241af8a2a1bcc0a284f109ed069601d80372101065e0d788888283027c94f84b52281027e8a392a3095e4ac2034c3650cb619bc0048437013e0114ab680130bbe185c0348141032239941d280c586c2187461f87bd06e501a600485df013e5524138804504ea0a740a0812f25be4b6430e80c50b6201a41488918828309c409988cf020603161b0950d0c39027e0a0829b0cde002421b8045022e0cdc30b82e909b2065c09781bb037a3994062809f04f50316009932f29820d7402e81ee813f004c1128293003a0abc2b395330052027c0f680c50a0213ea0cbc29b0cde004ca5881968283002402285df021a0694a4a84d90cde10dc46792df1cca233c083824b022e0cdc1f0827b265e530402384ed00ba54cc28084fb054e2b7c3c683112506460c95590c10ba617bc0a043e1866e0a4c18f8ed9055e140417686c92a66178c27d438786c24c94a7c42e98d6e00220d2c66f001210dc2ef8617008a045c19b82e904f60fe426c94b1265e53042dc814925b23994276805d0a020694a9984fa85d30a740228117066e552426c8293055e18fc174812f25be3994280953309f608d611a86f685d30a7419b8133003e0544174858d06c21dec119823b081d0ba6112801d022e086ca9981f1056213ea157d4b316150a4e5aa845d1581069656f89c5046d026e08481c2806b1634403858e8013002401a809584ea021201ac009010a19bc004826f006a02541de94d101360d7c0d2829b079a3e4c53c41a5812a19bc01a809b042a002403e94d10b7a09bc2ee859f26ea1dfc3f584bf09ce007c4ec409b80120254137866f006a224c04d864529160d6c19b88db12c6230c2744095806a19bc14980950cde069401a42938b7a53420d2c5dd001209bcb2e82ae812b0024997866f006a09bc00985dd055e53440f286bd0d7e53948e58bba80a30cb41458094806b0a4c1ad83bd00120f840d2826f006a19bc1748387079a0e7c1d5835f13fe262c1af93f50b2e36cc5548947100601421c3c21500fa1ffc9ba877d0ef61dfc30182fb07fa19b44ec80bd09fa56a2174c29300120f8403e81a5006a0ba41e683ab2cba04cc04489b7004a4fd426f852d101a290437f83de85d3085403e87ff097e276400f810709cd0a4e1f082e92d5a19bc149829b00120f8403e81a504de10c41d9965d1d5e07841b0892b0ba20e1c62283232b260c8418ec01503d50ba600483e100f60ba49cf80bd00fa0a4c1d289072cb65974137824b006a0d843f297372a1a1df437e93f5123614b450689fd07bd0ba61f082930536002403e826f0cde233c18e836085271ffc00483e100fa0694137803505264e7c62c80bd188a54e4ad4810707061e143c3873509790a4e3ff800907c201ec03e81a504de00d41b0801505d20bec19186030b5616a4364829285d301f40998089119e007c08282e907de56a21f0c0090cde13941ad85b907c20e7c1d582ed29620d6c6d98da90d3624b21f0c4e5077a0694004866f0a1a08440e3932f0b72004c1f0835c8a1b4e04a5889630af113960d294e4897f1ffc14e863b11e50ff614e87ff097e007cacb83fc897f2f6414882ec865306f40dd8328897b180c1ef41a5801209bc33791cb097a0a6c7c982b500ae53040d2835b294e16e41768da91b661a6ca718657191a015465a41a5801209bc25e829b056e0ad40ef8f9303ce015ca6081c10cda1a1c5ab83df0f1a19bc0d244bd801209bc01a866f053a0a3414584bf284213943bf8e910979139636e94c109c912f61258acd097912fe1378b570c2201f43f5965d0182564c9f38bd90f1a0cb4125850d0e42203425f8aef061e4962308c26f2396092c30894b106b64e042dc953305da36ca308c32d097b12f449985f90dae29bc1688d428bf329c467482d11a8916e600895aa89fb0e7c0c944fb98ce254c4fd42e9820604bc286429388760a74149809d130e30e4174973689cf0f4c3c995a889cb54e415d448d955e117a18ec0b707660414081892b070d00d600484e5001200d402e866f0bf20c74308848d0a461004b538414891b002430884fd0bba0214137807d0a5e136c75794d10b3e12342de89d912bd0c760048035010a09bc2fc87eb00fa19bc30884fb09fa0c7429196a7154223e4ac98c45017a3abc1b08335157e0b9449a95a8863b00d4004866f0bf2184427e84f909f60214137807d049614240358645066e14bc250865b1d5e18dc10a835b05720d7c04d80bd09ce2eec18e85b90ef6554c1e983890ca2251c55489cb12861fcc028c59700a23472328cf19110d18de004808500fa09bc1b08335044202b446784e68c2314b4b5394d48bf3002401a805d0cde17e4308865527d61b9a308c5f90cb619b400480350026021413785090cde191429684fd055e026c1ad833712c613a22fcc009006a01740408011008217e427d84fd0c2218dca4594e48c6f0214137807523960a6c1458f45270216c4add4611806a002402e80810022010443a85f98a5a14aca6a957b0d3216c4637453f914a44ea274c8db162e23f21dfc3bf05d900d601a800909cb27dc21d4189851a2c5201ac00903120174337808500fa00d40a494d10caa1b9c52c8416806b0624004808504de) (q (ReplayFast.packedGroup 6 0x11843f342278eee0d8a077c161005e2fec3d58ab90ffe047c08b833701de02f405f80c3188a0e145f8810908c21f9c1b18bf501821dda077c21501dd058647c8bf881df0214077415182a21eacaf7415198261e9460a414f873e05ca09dc08526ad04d6267954e823f0104075407fa632136cad94065805e1c5c01788048053021403d807d005e1f04144807f0052007c03284b3085a312421e4065805202f4076820f010a01f40178289003e2764045807f00ca09cc13a824b01a23f7409d87430a5e04d40a792652182460c941913f07ae175478c958b00a6047c4e7413b810a01f401782890052007c4ec807f00ca09cc13a824b094204ec0a8816108790546b2e802f0512089c2eb8239143e53e456a89a68277128401480bd01da083cb2e808500fa00bc144801f13b201fc032827304ea092c2968a450886103cae5866f15aa1c441bb407f805e002c2ed80c3111900a60178289010a01f403d80290f82089c032827304ea0524757807f0a1253e43a18945148a12440a886470c3a3f7421385d906be25dc56a8a0713e21a5ca2c407f83c2021403e802f051201ec014822700ca01fc09d828b07de0a9415c83a706f21ef44dc842487df01fc0178289010a01f403d8029027607840a4806504ea092c5908c3f053619bc24885f30bea225c306852d00161ef49a6837d25aa053e017894715521c5c1ab86a08277021413a8273029e3abc03e814900ca092c302806b005e0a8414e9513164230fc248839f0bea225c2968ad500161d2416f407f83c2021403e8149005e0a2403d80290f82089c032827504961814035807f084e0a6415085d7164230fc33785f52716225c24883ef0be607ac005852d0f7a1d2409d82ef10f112460178b21081e189c4a24427805e089c042827323960304005843509ea10f203fc08500fa0524017828900f600a4113827300fe124420782a1053203043f58aa71621103e14482270bae2c84213871880ff00bc1138065010a09d4125860500d60344296807f081e0a641508c3f0cde225c005874924ca430442691ae8e9300bc4a38aa912aa2eac1a889a6881f00bc3e0808504e609d4060840f26fe4f9c01088c715a90dde78c920082771ad49f0411389863c62032d593017a5a9c7ee800b010a01ec03e824b005e0a24014813b005e089cb2e944108862c842f987490472141c291811300ca0dda3a4d593017a5a9c75782170e9210ec10b84350b1e122c295413bab2602f4042807b005e0a24b53800b1d5e085c09d87498b221dec5dd40658bb201923a0c00b08851cf603e8c452b251b5636a964f2bc512760f5832309391ce601887d48e6f560c55582488e6b1024282415982b23132386cac523d227aa08ac1e702291bf61dc83b519011b268e5868912051af63be889a8d3b3f24689468f805e259a343c5df0011050601794dd0a3a251a04fc09f02810fa634a82d686fb0fa41be81ea846317b4118467580125b9a32bc24d20790ae615c80bd15a119462e79407122118fe27984168b6716cc1cb8a9c8c172cfc5c9860b1721146628c8d228b33166434a91588a7314e45f94381870247c417e91628c6f17549b646118616141a087c6c1021d16ce2d98b7e8bf3419c17f90428b7b16f45fc45ef9a862e449ee8d3c8b3b16745fc45d1abca41d22decd3f0c1634f22d5d075061e40d22cecbf70a9e2cfa2ccd15b05fa47aa289c68f0e81073e0e785128acf073c2b3820314b504560f68115155d162e5f08bc10592284a2b3c1cf0a262bca2a8c7a10b15152e00f84871321066e74d819a8a7708cc8e5451fa1920c3c8404513841622ea1dfc3bf0f1d06ee0dd8132812f1c0404b450d91422a8a27ec667001113ee15682488327007c0c9829889ef0c2c28144f1a0aa09b492b433f867e2bda081c1392a9e040a158c2b1115507be0f7924c89d30d4449b440f96ae26f21d7c77b081d009e01383ae892b065424a43a1874251b2273c57b156513961de891c89bf0e8c3af44bf96ae1f2a1c2c2210a3d02ee36080ba85d70bac1c244bd8ada20821ecc3d90ff112d63ab8950830712b40c141f98a2a07e2244c98f1489103e3c3898087fb16742a5855087df196c50f8b8104760f7a1f0c21325c64b5a0f2c1e503da28621b9d08721a612d4865435d98c207120d5c131025e00a20cbc19703550cfe07180e12049040e081850685e30cfca7782c929e1059e0b3816b2059043e17882ef021e4e9219ac2331489084e10989690b310c2e3be879085d30ba41838a7285234fec148965485d3282453942918e1a1c3c95a4213860a0c0c183912283df0c2c89f409f813e131c256913c83832e3c5c585131549020e02d808281eb4ac438492ac81972d145a48511168501460288364818b117452180ca80d32abc359930880a300242ef865b00260d8445981ef0cde10dc0348051053603d41d28e1f066a247c0c8829104f6187406285b104264fcc0e0429180861ce4a7240f586c2177c1d980f5002622cc13d804301024da439c805d05ce00544a0405183de092c3378009086e01a42ef8645038e0d74021808107f20a7402b84ed00a215e4a7182e90506004ca72828b057626f4148868709110d760348009038e19bc21b80130bbe0dcc30e829d0b6217d42ab80510e6e15e4a7185f906ba54444f5437383de09ea148c5f906ba) (ReplayFast.packedGroup 6 0x17d4898804f0c4a092c21b908901e244ea046d089011a40dc02191610346092c129958521bd068e8a381a3227645842e4890e834710dc8b1916104c245848a381018d261724488886b06d503c6048802d01b606d49ca408da112458406c806b000a451c038c0eb15d50016323903721120364016866722c61a347418e7f04be202453e880f102e204c07887d90fc620b499b82d905ae0a9c8ae81012b22562c00280a90c9a168431490eb034606a4003808b011a0a6403883670d5200cc17181b929cd046e027811a8c93530c89546478c8e1924844912b0a6e45842e491470d4e243c21b913a8c93530c323c53704c24582052c0d1014918ae81b853722c1189e986836a8bf706c4305453f8496021229bc0850a6e44ac13a8973222114de8a380290016189c222824b04e609d48e591110a7e458c40485371e12422229fc4370a7e422229bc813266e19142e78697267e192c89d8629085a25dc26dc2f7006512c6185852c880b136c2978ab1011106d69838869009e111c0da840488eb30dc308442f8f0e39e431e43db9292244a1a7c55b069d0b0eac1896084cf271c508424d89b20222081c24d09b20fe42d2852f041e01049fa877d0f0614ac23a886f020509362dc95b6837704a4a594105820a06ea114c0372ad624420ecc1071856520a0bec121168105a6a408900823352a4a59873680a712c427f403b8076014c820403b823200ec294916480a700ec8b28053234a019c300841502d24fb400a8b7482d300ec8b2816900a7046402991a10076459401780d1009e05f41388a2482fb2e148d54119823243941829198823304648cc416982fa469208cc0532342011408c82f7292a4652029c0eb211e17547928867103200a40294163ab12021208dc25f2665014e44291aa807703ac01d8229234100ee8d48029235617b4129811b235a551c26e90e50076014a08dc11b061a467a08dc11b061e439208dc11b02c63ad4194908f0ba60214125958b01a253020b1c19f0237010c18782ff21ca233c8ca411989ba0c1c8d640d78a6a189203bc04509b25252019c033006e4262019c07722d200cc8f785ed04a6478c029ca5f1be100ce01980d1005e014c8e885db01ae2ab48ea403381ae00cc8ea405380ee45a402981d9208d035e03b916900a6411c02682510062478c06b91d1023201cc3e987cd10d2204441191d7086e47c448890988233014c323904681af014c133403380ee45a40299047009a09448f1803323a217540718fca806717d4009807700a6411c01991e31df2176cab6954923ce134c8f291ed0afa04643b987e5085e18745cf8b0314d63a1c69f8c8b02d2035c29b87628233479c8f191ed0afa014c823807722d201341288031088a038c3ed4053806600a4020805323a2176c053c00b0c92518400980410b721232029c077045245a2019d0fb0066411c0148e050bf500ce02990fb00ee45a4128804d014e00cc8e840a7a3da43ec08c91d707b601dc8b4804d04a2014c01d91e32132036c04881ad014e1f743ef87bf0f9a046c161411980ee058c8b440338baa049c019405380ee45a412680531e324742029c05321f604640148468823301dc8b4824d23c6411c071804d0c56475c84c83db0076024447187dd0fbe1efc3e681188c5701dc8b4904702c7478c071824d213210dc8f885cf11a20484ac54053a1f600ec8f1807722d24754029824d1e32474431585cf23e2196482380e300e61f4c434882302c5196603b9169049a478c0058437088a426445291d68c57478c8ea807722d2093478c91d100a643ec2f390470cc609d42fdc305238d179e07193328b9b24442e7862b01220a244078651260e53a2114c24d298501de03b91e301c2426203bc229208e021403b91ef0b9a47c413091e30bce475479390988bcf08a4823826f00ee47bc2e691f10d2a016c1308601082e4cc4ac182a705ae20ac40888852131173603b91ef04c217242e691d123c6426421b890f23ad173603b865923dd08a603585e700ee03ac8f7822923aa160440892fd10264cdc41682610b9a47c4790859b2ad1173614085cd054e264c33394e48b9b0b5c169868d0b99179e03b91ef045247542c08813105a01ac1308a430bf60a9c03a82d307d20f148f88a1700ee47bc130894b285a0a6c53b91cc80ef42642f38077208d191e07191e28bcf09cc042426781fe411a0d0c5c904ce06842c041238fc61f0a03bc25f142a048c32391f101b2097c03b87d70fc2238c0b1c43723ad048e32391f101b2097c2fb812323a2179c87d8163238e09c49e845e780d655b48f391ed02d6478c07591c70afa179c138858d1435048e2ea8f192b161284091819f011243ea323c0d904be00c42e78a7d102e1f8c0548007266517361e2805087db17341f6462798d2198a294c26f0109133e488836b1022166c7c64491923e3b344cb4461948a290c155437986ca0de2213d3670a3a593a1f7c04d04a21ce21ebc7432e5d0de606f96b70a5200821bbc27901090a2601b95751e1108e612580850ee9089eab294751c4105862ec81eb15161b8a0a8c2732395047e0178717128e2aa44e58a5715f103be04280ea81cf047c10a80ef010a039c9a480bd017e0e140b08109044e05420b0c3ab02650546042821501ce030c0b0857b022e0cdc0178151005e2ae45fd8bf117ea))))) (q (q (q (ReplayFast.packedGroup 6 0x33a4030873f12664e44529811319c6082c38685310e2a200c5bf802719021bd447b814301c65c9a089c3550d725392030c35529ca044c1aa94e5041a1ff49c8834b0232050453883990dae2bec493958110ae056453488c50a2e299403084e90e19018624193910af6156ca8e8a01148e3a3402a877b00c228e20a0c5ad29c90466a7282c5023216b462b4119858a0d2ca7283990dae249c47a958102b2312c627866729ca046428e870c8233598c5a88a8d1d19009e39f94e5125e009c1c4806102322b32013d4e5004e1c9465383a500c204663338118804f4e44671876714a6082c61d879d0e7e5394a5c802312da33740138cdb00c219dc788877b0836504a08cd2dd05ca0b9c50140618e7e53941aa87fd00260504298811907122b340c7834700c104665298ce304161cfc9c888f519ba04644b687671a5104661aa94e5002604620a0c3c1272253941aa87fd002618d40a0834b0dae249cac0815914d21c0c0f5873300c105061aa94e500260b141a586d70732560447a8c4f18960466b33806082271ae431a4111933214445e98c0d00aa2f7205bc1fb03fa07fc4f4408d86e6023400284af2199023625684c7210501ee256902e8097007405b8526803b03ac042807b00fa00a4336829b016e007431d821f1d5e597402588b32e6e26a448f9325011a00240a095f105d252a4acc971d00c902361fc951f119e138a025d65d010a00a4336829b016e007431d808d06ee05041fc836100fa00a410f89d926ea0d7c9f3877d0ef61dfc2a5804b0325023629480852876016c174806501860234b5e9583112d023610f808d046e0acc37b8119092613da05bc0b70182564c0889353016d044601480b70222007408982b30d120a6c0a08065049a15e2089c0b70182044400e82bb0a520a6c089824d0425044e05b80850cde030415d852904660a6c145860d0496044400e832d15aa044a05bc0b701dd044e8fc91f3022647ea0b6c5d702e902de0758029032e0ddca1d965d1d5e0a6c088863b033202dc18a88cf05320e0c3c2877b06624fd40b64199832e0a6c00e8212832f19bc343800901de50ec21b821f01d601ec5d4819902220a6c12681e1003a065c3c2877b0f0e0df417d41978d0e0024337863b01d603bc03d811105360934a1d8eaf086e007410f819707060bac4d483df06c2031ca4580650af1065e07781e101d6087c14c801f0e7a276425887bd063905d6563828082db560c4064111853605b406083c3041e087cb81828d010a2f640f8811082db18ec4ee829b2a3d007600e85dd0c7603ac042807b00520a6c10f814106ee10dcaa3954d2aba3b4419b81e12cba02b4293816d1466142c281416dae3a014c0b6819703dd007600e866f29a1007614d80eb010a09bc3068225003a19bc0ba867105661ef41ff41758d761b042d880eb010a01ec03e824902925cda0a0c00906ed047e3598b7480cb050408f81d7010a01ecb2e81e102ea00a41bb8b5504320fe42d2824927ce01941eb421987e608643be87850df614840608236843320d42824141810a09bc08f81d700fa59740ba81410a5e0fe431885a50b4e3d14282878d0fd60ae41b0414182ea021403e81d7023e050403d8361005e0fcc0568aa92cba1ad44ec8a4b090e1b9410c868f09b2001436b8abc828300bc4fe411f810a00bc014811f0cea502a08fc25302ea5974042807b02820864014806b023e141c5aa8278823f14243be852f200602b408f42198a0614042fe84148283021412981d700fa01ecb2e8175005201ac0a080c128424f9c340827f0a0a2d4c36183df0885050610c80ad090e27640a0827f8a12047a0a0c065005e092cb2e82c3028209fa10cc24b2cba14bc3a182c3043209fe85191ff22de48d401c857484a713f422141d7810a01ec017965d02ea01ac38197370442094c20a89831c062d542d285b106b61fac13f83f903ad09fe0178221015a047c0a0c1412d85094e017965d02ea1c0c042973704423a6c76686cb12e2075e221800907be08ec5224175843205b6017894703ae1c5c1028eaf02da1fd442a817507120a943378abd2a3e0e6c4e541758dbe094a0b6c1d7005e27f44a38717040a1a740a2806b02ea05b4b5b80ad0d1d094e42d8d3c843300bc4a383511551075ea7c802f1552251c035869d13fa22c40eb937d015a24c459e851b263653d20ebc02f15521a744a388b129f2085403589cb03f6245434d87290bdd070618a838483732c0ca0089ea832f065c0e041af835e1e9c3d48ce2835f34fc3d78ce68353338c2338ce4834717242ea9268818f1a1498481ed03be116420485f516ea075c22e80c7286616942d785b50c0217d40bc893d03460fec41283370b62169441981a907a63a441d6839f037e162c372879d00aa1b5c133950d048e1fa40d7800502422d0a0d4c833104a16c42d287b50f7606fc4648abb0dca1b5c29692aa8347287ca19882504ce0f3c23b839f037e20cc02a858a818f1a1422c85f528661a1498480c708b210345ba845d034618042fa85af04f653940408ad1008600220d1c68516ea116430085f5043209fa078ca6d18a60b045fd408da3961804a594005800a097c130862a800b19248a3808d0a6e40dc2ed80050c4a187412585f52262013c07891632112036c5b287cd10222442078c08d0a6e40dc00285db0c3a) (ReplayFast.packedGroup 6 0xb34295843f001a141c42f8e0280f73b1c11b84a107064bd400883f9290e510412080b70f6616440ed807b0cde46742f4831c80f71284044808d00f604dc04f80db0892001436c82ff1416293c1518a90846f19bc11d823704822b543d9875d0eca255c1b083318662001417e803286630bfc20c423ba90e022426c88e0846f08ec3d983832882004c1bd85f704821d7439593bf0b2207740ef849f046e008a11dc7b30eba2a5412094870e620e0ca20801306f61cb42f493bf15ba0fd411d82b1123e0c54271801f0032148c19886030826472c4bb4331847e008a11dc013070e007c198890504760d921c3c9bb004501ee834800500f640ca1c1c3f3290e022433485e10482176c32f85e907ee0fcca20802307061b740404383aba60e0c2608877024e00121c1d5d310861b6426043298eda1932107c20f0651014e107805282c3083c0b0437f841e12721bec20f0c7d0dce107882686d7083c364435d841e26fa1aac20f13690d3610784b4868f083c279431d841e11fa18ac20f08e50c2e107842485f7083c1ff42eb841e0faa173c20f07b907d610781f483d7083c0f541e3841e078a105c3fd1de622b46be855b1af1039e5fd82e701ce285c10582eb17b5082e17d85bd01ce285c1058abb05ce2ffc18588830aa10c2e5fe85bd117e23543928bfb07561b5c185839327190c2e2a68b5b17ed0bee0738abb142e0b9c5fe8bfb17fe16f4273856b0c1625bc76288bd117e23541758bdb076e1c941ca874f0e9a1c1428942eba94e1c6a073cbfd17fe16f455c80e71006182a073c2e70756039a173cbfd17fe16f45f28a9f1106037caef860b05ce2c7c01142e797ca2ffc4bc8bdb071e02b45f940e78c1a0214073879685330cec14c42e3803e5244374849508690b3626b9452858b0c1c00240cf841e17fc00f80ce85332cfc5fe8a1717f62fd455c94a103fa261204cc20f01320a620b3c16719350626795860e801f003c0c442c3874a0a2c14f42bd874a05a2159c35724a508d6141876f1f26089418c42178f7219e20fbc94301b20e4487b41b581822d5c07282330eaa0a343f58bd91299062600f818881ef08d44c340f1849603c416789e280e7092c042893c805b00b41524047805203aa016d119041e0acc83d8047224201cc815802d0bbe1ffc07580f7088a10dc88b80c701221b143ee93070846108431489750b7e1b0c36381f72676092c4524073a0f610dc2e3800b2232445c12582b8808f00b488f91190d36011c88e857d0cce34f2023c2b3008e01cc0bc824b086e445c88c907b2a9a00142e2890e80e741ec81580d90cce01c488c4047a22a41ec21b9119222e038434d84470cce3464b8e8a6c805b4e04016821726fe008a016c2b3086e445c83d911901c200b48158e5300ba13b43569114805b0acc83d8437222e024488c80e1270215ec01686c50fba1f7c3e6888b08d611bc52981b5088a1a6c1669115224201cc02393a88573111445242b38cce002487e897322250ac602288ce804f19f40138a4c84ff1554391885311aa4e82128c045088505a6145837f03ce05a2126c03104a2112a124d5490b523b2205bc0b714c2143210cc2750b8d083e1e183bd0045054e2fb8152841b268cacc41f1861626420f0c4d11cc105f657e806f02f9075e0629532839f00442a54061878a01820e6c7b7262d066637f8734832f159c2bd81ce80bf017c158418f8f160eba0c2c6610d0d012e017804a82b3167c4af40af873a02ba098c509070d02ee2ec80ba803700a400d411993260a0205fc7a1097902f63ff835c80fb0d343d140798cd61d92013c5f50399008e013802302810076013801d0047009c030802f086223341c4815902320ec41d28ce9194e01f4b61807919d2329cb2d802f023201f438b811715da081c6748ca70e4a00bc672879f041e339c2988715004614647948be3026201ac622970280fb564c07593f503da02fc05e807d00f21df41c28ce72e6e01546404159871201845768b7f030a33a41d38ca702fe0564a63935d117e009c0308aed03f600bc672866f28825b0c2c486970d3603ac01492c882b301845bf8027005e0614674898d15da339446681592d861eac2a7855919c23374397801519ce14c40c78bc3190252ac66f87e70be21c5a0c7c027005e01845bf818519d20564b61854f19c21cbcae585770a8106160308b7f004e00bc21888cd030a156c2aa855d2d86338466e959301d64fd405f80bd00fa1dec5ec848b057906160c78027005e0184672879f0e7e2bb45bf81fb0862233467381852d86564c07581ed017a01ac5ec81970a46337c6738aed0a6224cc0fc41978e7e337429585430e061a2cb9b418f804e00bc0308aed19ce061429396c2830b0e242744141805e063c1524061804e00bc0a08af500c25b64102843129ce215c46281852d86200c28b96e1015a5b7a0c2c027005e01840a08af529ce21543fa96d9030a5b7cb29851a830b009c017806102822bd4a73885511fe5b6436b83572dc608140cb85090a4606140b894f50d2a34ba0cbc527004d063e025829c8283009c01788cd08620504b7080612dc6063c0c9d65315f1063e013802f00c214245ce96c3288e1474b6b4159a882009a0a0c20f02320ec40e2411998b2403200ec02f054a007414e4061958a0b1c582402780c253941aa87fd0b5a)) (q (ReplayFast.packedGroup 6 0x334b58401d809e02dc3dc86b90e8603340b08dc504e6472c00e4161816e1ee43d886b90e861814017816113da2a04541817114a9058605b87b90f621ae401786050e86065c5298a6b13d629bc53883570da9013e35c802f016e1ee40cb87b10e8603340b0804f001637145298a6714ca29ac4f58a6f14e21bcc1ab890c809f18640b084110d721d0c06686670496013c33380b70f7203f435c8743019a02541398837003a512c56a4161816e1ee433380fd0d721ff430d8619019a05540b080fd02aa1d0c11d86cb0f1108ee01780130b7e0a84147801c83e72e7ca7c80fd07ea07cc242843f27720a820f9c02f002605544c8842d02aa140c0f688a8832b00442cf40cd8a6a065433380cc832b199c30d8619151a1ff435c80b70f7210fc15093b91626008c0ca84cb03e50656297854507ea065407b41618c3600bc00981610f6255ca0f9c48f0a49078e833874520c907360ce8258819b10fc21680cc833b0d3c549854f1531033633381cd019a132c29740cd8cce067406682a0833b199c98b87b112c9033633393170f72073454680fd2ada07cc30d8619005e08ec8e5853b019a52cca02845d044a2ccca0c93b90d9a194c56a901f033a071c1c48340833b067410d81e28477199c30d8619151a03f421f93b90c8625dc36641f38cce00bc07e861b03e614b429a8ba9147a394a0f9c667039a1d0209bc0412982083c0994109860a0b12067cad50466008a027d4c320b649dc93085cf009e179c50640978f7202da008c2ad0d8208ec00886e10bb2025c084832b064607cc3ab875307120e9c1d682f300320df4067850f0b72008413e80de819f47dc28781368023025c084832b064608ec0f986c10eae1d6c3a98389019e004401791f7069a53e41d383ad05e600641be8137805e03441bb827d04c6037c2bf8922819f1b04067409784761d6c3608097002204dc067c0cf0dd104de3ad80110d824fcc370849b026e0e9c36082f3003e0a8c22040cf83e60e9c5d884e0812f08ec3ab86c10ea6025c06783a70f1a0bcc00c810b048a0eb424f40cf83e61d5c8fb86c1044203041248c4706f208541d18354812f1d5c360875b0ea60884127831f002a0e9c25f809706d6311c06783e50879093e017834d2be2005211dc1f3264a0e9c48f41f38eae0ab412793f504761d5c12793f5005e0ab43a986c104425c1c16686b30a5a14bc56483471e8a07cc4c18b550796101a166c6e10a5d093e3ad824e855b0e9cab3424f8022110a067c6c105e624a417040118d820e9c1798011059a1d5c2c680cf0d820e9c17782ad02120cac2f087570ea60884492837f06160b8c186824f141e10ac2ab424f84fa093c55d430d8d820e9c17782ad02120cac3ab875306fe0c2c18682ef123e4c9413e824f11920eb406f9220861b1b041d382ef055a042419587570ea60dfc1858376819f1b041d382ef055a042419585e10eae1d4c110892505c6535c25f80cf075a0c32156c6c1074e0bcc00f892905590c36006821a86170b8c2f087570ea60c2a171c6c1074e17843ab87530442310408482ef0e020cac1108c4106fe0bcc35286230b7209da156c5e104421acc31e843e848b0ab412242e1803e10d42d382e285471b0411084430c7a17843594255805e004c6204249854e25f4341423b8a5a1c0c0844039807254ea06ac03901a906c601c87ce82cb00e446541098eae1d4c0f540ed8b720bca061c6670c81024e234827a80b30164a60408f81d603b40618064807300e46148165012615b42b7823b1806023c0d88b6902122fb4758885d112a11ec357906a8363023c60f8165180a15b42b581b104921582084c4d50d7e31d2047cc1f02ca12ac5f684b7179e00e461480930d7e3b245f384a1021217540478ea3184908ee0b283e7281900e66028165007215b42b58c1f098a06b42b088b51f0905961868c05184e30a40b28c1f035a15c42b6856b170e2e3c34c8b8c82cb067c6028c2902ca2f3c60f80932a9a309412a88af117221a4983881904760b845f38c030b022444610824b27d10956049856d0ad6158c2b0873f095e09520b2cc1f033e30a425d8165184a0c7445782a2863b024c44a8b7b1da22fb20b2c5091cca30a425d80930ad605942548bed09a22c62186c0932aba309a151c0930ada15ac2b0856309461cfc12ac48117d9092645a88631d61024e602825517d2300c60f8093061e30a2049c30d179e1d141518c27063a2fb4269809304922f9a186c31d17da12e42af88b511ca0c346e382ff16d2301c2b48c0a81270c745f687450546309c269837b179e12e40498a2f18410dee26985712ada556461083a918490c7644f8c1e812715bc2b5870901262ee2170c43711de3002151c56d0ad60b8426189b284ab2fa412a8c05086e30041518c25012223bc99186c48547177c2b6856b07f212844778c1f10f61f2445a8b6f0ac22fb40d684d31851095615184fd184e302418e8c210bae3c64333824b04aa4f1460e431d8546309c27e8c0904d63c62151cbe90546309a17dc25d1e110a8e2618c1e847715c42b78b7c846f0a9c03040fb84962942047c03f0ae215bc12f804f044603ec201403b811e024401d41e1809e179a0e4c5db050102de3fe8678813f1b9c046cb3d000901ee1c88456801b01ec1c181e10cde1ecc2c6859109ae07240ee86e905f6) (q (ReplayFast.packedGroup 6 0xeb404682a90276027c22480c302f9027e044809e811b022437385390c1604ac04642a981121b9c09d862520ea40d41548ada85af174c2e792b6855b09bc09d8f93004509468bc89e724bd053e022814f09fa09420a7c041055a0b64436847707aa0b5c3ba80eb05c60b840a782a485c72aeca2785ca85c3191402082d70eea0b641ea847710da0ab458042d9808203ac15682d70eea06260c48a1685af011415680d6859b351453882c918ad0b1656880228573220c4ae42ad80820a0413b801d0bee2c8412842a3a2a20c3c961428f839a27c213ec03f006e42d2136c08929ae193a131c39f075a262a12cd4f90a5a000a12bc67f0cfa57fa0a9d5d30045050632a81528277050435a813b06b623e4131859682831ad412b825906ce05041d5898b06b604ea12cc141073e0eac5bc42578d6a095c12c8263873e050212ccae11972200c65b42578af61ad410a813b06b6023c2bd950911f9093e0bf94ba84931f049f041f38b9e133a08fc4ed029202045ba971d023e2964264406580ca54ca0ebc04308d24cbc18841a78bd6095a08ac55708b61afc3608114832700b41828d9e82cf179455a40db8bb6036a053c5db008a00a4053415b8496576c53d8656825f054c200800d0a5d0406008815a81b717d408040c79936059c51340ad80e6075caed40718bae0402010ca6f1a860b44673400b8dce04ba003c4ed1ca5000e00386670016000c8ff4007800e47fc005c00b135d001e00586a70007428c005923524421a6c070800301de272450e4003a442428c003904b00e23abc293806506be4884003904b0042010c00592f50a4e0194a0580ad018e000c91b40c7a442002c91a869b004210dc33780c70b46036a001d221000e412c010804300164bd42938065281602b491a869b0006239c781864d24321cfc21480db87b648ca001c44501c21f8c43e889100063bdc2369219085248cc2c1854f19fe064c5944071a442002c91a869b033a428a005d221000e412c03891ff0b8e002c125801d037610dc91b90a32466173c34b80e1006e1d1cac59239035a557407f4071800e412c0108071034e09cc00b93c480e30f9c41b400780e248d4003866700d607cc5904007a14601c491a806b246e09241258007244101c6851922101b61814035943300e1092631290a3244200bc82580db12f6285a122c7c105dd08ee2fb82378bb604020dac5af0b4e04020c5c18b0369086e175810083e72ba431241eb86e60d520f0c1eb06ea0c520e6c30709b5072e2eb8280814752cc05141bb8bb65c14a0a861c832f1be422c4103abea432401b92b5089a204497e92b70d2a173c31340498206022200bc017003a021497f87b90cce00bc6e283532096428c91b922112f6001a00bc01d25fe1ee43db877d0cfe00bc29a93e9002e0fd43a140178092005c5184049810a004c8c680490313037c2dd416184c217240c440ffa20a03fc83c41018c3a007431140ff81fe43fc08081612052065c88780ff21fe171c005824b003a11142e780e10c2a1a5c488958b114a205c0cf9103112210a42bb846d1292442a0b0c161221a03fc87f825f0376174c2e78005221e10dc88188a5088e06c488041bb84be03fc87f890f220610dc003910e82c303fc87f860502c103fe07f8163205103fe1f380fe836317d40a94197810a092c0cb94c321fd065e21b910520f2440c08082b9001504060b090290a7e4434882869b0202065c3539079033b03845364197a21a441434d907901c2199c5364101a21a0344080910f009641e43bc90e282034414080907882c34434882869b00d6038c0b086a701d629b20b0d10d220a038c136869b086e41e488180910d8a1f7c415815f85ae08dc16c40ff81fe43fa0a9c1cb003a4fda097c6db0009048e0d884ee819b054c00c82f28187049c0958aa4800f036c2e78f092666205c00381228153199c05440b7951e5ba2054c01d0d4d013e02593fc80772fd40378a66802b30bc00a402781a200ec054401d8cce110c04b801d0cce00bc0098a2f09ba011406187fd054a0a8401380f7051604bc1d940278cce0a840178013003a28bc26e80c30c3603345cf804509a6025c30c80270436057c01e88cf03ea16fc45586bd262d009e33382a505420e94acc843e803b007402786670c36186406681f3003a013c1fa80b70f621ae43fe861b0c320334333802f0026092c0ce80271b8a16e4234848c804f06ec2e78667019a092c30c861b0d72007405b87b10f72013c0ce82a507121114017868d004e4a948a89571102e204c448882d08da058416c40278c36186401780130496199c06687fd0d72007405b87b1009e067407e83f5004e10ac2df842d151a17c40cb41bb8c36186401780130496199c06687fd0d72007405b87b1009e067407e83f5004e10ac2df842d151a17c495490cf258203840cbc19703990676017800b1b8a40740ce90cf22aa0a8421f93b9162606ec960419d8016371401780130d1a173c111881710261f8c99b864b0c5216fc11d843f0d1a173c1118813105a0b5c1539337267a205c3f1802f03c21d1c12289092b1643a40ce8a492b310916868909309a21e620f0d2a5236e07842199288847740c4811890920d9009e01780132612009c0e78aae837706b4b338a00832f387c52c81bb2dd10586a359016809f02dc3d8801d0c36) (ReplayFast.packedGroup 6 0x1fc430386090da202c405a884500720f64317945480d305fc1a481ff072e050c16e831b07921da43b58ad301cd01462dc95d2800f199c0034009a94a055a003c05118b6014400484d109ae01a400380c50122020c0988361264a135caae85dd010207bc0ca8780810355740e785dd002654cc21b83f5022a52a413d40698012014406280130bba020c337804304de001c0a4815880b7229c8644051818a0144003c091000e14bc02d84d90011016e03480c50122044ca9980130bae016c21b800880d301a40628091022654cc04180070a5e14b404080090536132c21b93ed02321262034c0c50122044c003852f0102071c337806882270244003852f030a002426b892102260a6c2bc4113800e03140c280090106024429783f5086e132c32d835b0a5a020400981e5081e184411e827a81030204062932f00260244296852f030a00241fa84691752196c23a410da102450c3bc90e681230244062c08300960ab407540918122020c2ee80090cde522caae848112ca163c2c686e70b3e0d840ed877f07ea1aac07b81128123522c028408386ca522c3338009021a152408f80ef0cce002404880c5010604340c289210cde576c028811d0e4d047e042810d0cce0244062887117f603bc50b82d117ca0614004866f067e248408ec2bf12dd043633380ef01022a7a063c08111f5031633386248123061407784fd0cce10dca998abb018a024403940bd8dae2ff2005c73f001502b61d389008127078c83040918ae6065a040c667000d016e3e081350aad001e33780070422016c1d08e91057e0eac3bf814f038a02f40c689cd2b51001e02d84fd086e04ec2c98007010a18940568abb0076220c92692a7218217ec952400780b613f421b866d0cb604ec00983370b26092c0038605039e04d40dd9533010253e494790c105be4aac04880370d8a174ca8b408180a6066c063400780b613f421b866d0cb604ec2c980072a6602045aa80928103092c09d8013021a53e4953928f21824a9404085c9051206b4a58913e821b014c0cd86a3018f04346d940819b8a236a003c05b09fa10dc09d845d055e001c08c406980d2236c388833e80b719bc02d811d0102164c333835f023e031c1e7411f823a02041af86670b26031c1e8877f03be077408e808106be004c32d866d0cce4cec2c9845f023e01cc15d8a1f17f62ff4441826711b20d14001411f94864baca5484892649047602d811f0cce0d7c2da85b10b4a164c06383cf07a207740ef877d033209644e1860106660472063c0850c4a031c14d823927da220c0e08246823f02042c9866701de54cc0428625018e195414840818102016c2c9866701de54cc99d801307be021406382910d7e1aec0aa823929f22832040c05b0b2610dc2ef80ef0026199c43683df2a664cec04280810522031e3ba8bfc81031afcaae86bb02ba055406394f9129d016e0ba805b0396075c13c839f10da19b433786670b2610ec040842906be0424b5881e90e86082c151408184962d540328a0d1236055a02dc1750396075c13c805b28160a6c436866d0cde199c2c9843707f2010c08f8b5500ca02048018eaf0d3e1df43bd8547062207820ebc1cb0cce1f040ba8029039e0e7c2dc810905e600ca0e5c66d0cb6199c0ba87ff079e07740e581cf04e61f0450f83e083970f443bd877d079e076c306886d0cde199c0ba8593039610dc23481d70a8e1884a9981e18e224a920e5c60d02ea19b4337837700b653040f4821282eb072c3338174839f007425241cd94e235040e68d4508ce0b3c5ff88fd13620b320e6cb091a822e540e68bff039e23f41ad933106a2048401e80fe839f118c10b867d1a3907361608c570f724bfa0e0c3510005067633987ab1e2104de0a7949482231d4c10d41098b7204da07dc11117f9006e07d810900364ada07dc0fb0211006e86a80e1005201ac50b82a5054209d400d924305f6243c40b929b10ca190c04e8f2524fe18541624109a1aa4b341308885102620b408480d1256e5a7c0af4109a1aa4adc353969f033900c613280310b020fbc225880f068a096a00dc5c10b9e18dc0e090770b8e185413a8043050e0074011924300360e7c0e69483021107062e7893882fb0ad44d282b6826b17d4038409b805e516203dc2070b0e4d7c03d403386620c1c019401f803e026a097c34d0491039e1c8824e81870d144ed40af89ae04ba04fc2050565009601281ce80b300bc12b4057833e02ba020c085013e530402d827929625304107805700ba016402081350026175c14e863b0c2214b431d808509ea2bc204fc4fd09b2274a046c3bf06560782019c00500660be41984069802654cc214806907e619b421c406988521794598806907ea10ea03fd38107aa00ee5fe807f0276027c01d83ad011a2ffc07386d70a460a6204fc3cd1d2101fe19b83ad0756164c15c403b810a189401d83ad0756023406184a100fe027c2d5803d807a053c0e0409f92ca3c6482e403b813e2ae45fe817d0552080c01d42a98276285a0bec13b15760cdc5fc84270dae0eb45ff403b82762fec5fe87a5066e0eb41d5808d17fe528429186d71e5e00ea061c3630c4a01cc18f808500ff41142e882fd00fe40d204fc50902760cdc1d583ad013e2a9458493bb2cc6522c581409f82760eac1d6806f2916236a046c0850756)))) (q (q (ReplayFast.packedGroup 6 0x51c2e2850910224bf476f9209086e0a4a000c0410062007401a85092aba014c00e8001230e55748c587090c2e4604253861723021ac40039189003a461c8c28d750d2a1652000c05d01721c2405b85c9003a011412680bf00021a5403b8221026e233c0cf820f0356431c0458037110a205c3f180a5021100062f6860f02c2235c0008037103608c418982ff03b2425a05fc6a704f6418c5fd40b9816e557400e8102816f5574284801d000e014a02ed55d003a0174003804c80bb0074aae92b5054218e495a92b3218a244440a88d30c2e4a8425386b100ba204c99b880f1036041c35482ed01ea0c4c2e687c72522166c116959880bb35d49564053852209e45fe404da56a0c1c91240358062010401a804d09b20074aae86b702050136aae92aa806b00c40208035008a013402984d9011204e402e82e6814711541d280a280bb001c02e807785fe478202ec61700ba0bfc8ec405d808a136409c80f3151e10fc02e82ff22cd017602e82ff23b90176367805b0e8a12b44888651101e0bfc434889508e2111422a8db723a5014e439804d8c2e001c00e8045020e01dc0c792a723064a7495485c50bda04140998545254a067c8608745030600dc9478227235e0dc41064035806200d403b8003860e000a01ac6cf051d007600e956d009a171c01a8003008e37144f789e0806b00740268617008e004c029829b006a017426e879504da02da02ed56d008a01745cf888280bb2094147886d119d00d6ab68045002e00d400789df03862322029c0472ada176c02282a10cce2fecaae832f018d0136023810904ee0076ab68045000e033410c801d05ae21e4467819f1b8a562c860401d809a185c06d821901d60074009956d0bb606d402994f9006a164ca72404d8dd601142ed956d009a185c06d84ff043203ac02e800704aa02e202ec013009a03340968365073e0eb41d58593123201740df88e90b1621e4a8480ca80bb003c48280fb10f1013600385f301fa187a020c0310a7e056a018c05d008201d41468129006206c4026840b24da221c04a830f224902560a78384809b010402e804d00622cdc312404d80ba0a9c02080310bea092c00e80bf20b202548fe8007019a09c4936936b22f2472c9f2804d101e206c44a822b06260374275841500ea006414580f909f21f0493182f5019e473a07cc031012a47f4138805d008217d48e596c1057601d41459179017e416402682a70496001c066936b27ca203c40d822b062649b440e956f1079037602e8031012a47f4138804123961dca067d551095a499a05fc1511fb9017602e809580620c1c18182f724da491408091ce80bb00c48fe80cd00ba00743e0802306b649b4443830f25c6449202ec04102f241645218a89019e285c06c90b4806350cc020803100ba218400391fd00ea0a6c06e405d84a600c40209269216a01d4094809504960a9c8fe833505aa0f1c922829b24d60d0c0f940318886001c8fe80310082033c140805d298204ba018d269008205e4521905922f201cc5fd8861000e47f40d18030808303e408d804124d250cc430809584c22fea020c0cf008203e404a80f10229025605f80f906c6048c05f948f073e0c4c066811b012a41649b580f904be4f94407881b0dd6094471c8886824702fc07c8364817f03e404291fd01f2416413480bf24ca05ac55c40bf817e47f208dc535023603e4312411b800e47f407c8041019e49a4a19826b022b220450b40f98152045407c824b24be046c8fe800704ea218493481a31bae237440c88852169046e02080cf01ba0e7c178833700820aac19b83d5019e07442969264822b010401140f981f249ac92f90590b9e42d406c811a81f303e400e800702d903e608a926920b2497c43081a081bb0c0c92240bf815e0c1c9364041a16a09f402080bf0496097c0429058817f001c93582a724be2444407881710361f647f19179017e09c4137926910c2068482c40bfa4be02147249058808301048fe825d216a033c05f905901b2285a05fc085008347f412e827d216a0a9c92f80cf024649a40d181352be20a04226870b0e1e203c409881124ca225441692fd1bae218434880410bba44940a080dd15aa47f438792650e0e1c2c0678f4710da11dc1ea84cd24c603e429685650a5e13ac0e680bf094211f2091c25d054e033c0918223101e204c40d882d1fc645e4139823320b203640a0d39305a5048e2e785d3024504d692f81a724d1033e09a80ef01d600a40a091fd019e09e20a0c0eb04fa03bc125802924d21134409882d01a2001c430815e826b03bc10a80d1049604ec3068b0f073e03ac01481a3026a218414d89d4826b47f4017809b29de4994296940318c504be1829124824749b40e7926a823f2bb4b428aa4823b1c4c69f4119972228041688b7e80e317dc0384115800e0a02089c28b0e75044606d84690231033606680d7800e0a92066c12f0bb200741b283cd02220502058c14f03e902be05881cf015e110a062cce508ca294a058c0af01ad0246003829e8107020c04883ad04e20d92041c0830bb616a405880c50496033411982ef298629d2066c091075a008a062c6250106175c2d4948501fa0334a0d40b181220eb429840918bae1d92041c5d7074e1d92040c17f076e0d64037879d03fa1bcc0a28515268a2d7c3f681f90246) (ReplayFast.packedGroup 6 0x1eb4163838b153e08cc29d8a630042006c339809f10ae2144429884f108a2354019803103a605fc50094d714e21b5c392961d00721d2c37886ef0b9e1a5c417940e8067081416d87e514ce145437983bb06023aaa018c3692a2a0a0c00e8a708057535c00480070152008c2288337004b009408c4029a3964fb4112828311d61c7a012c01b0023004400f803702862b2c640401f994e0b4465a40119472294c0348a46801b535c00480a90046008400f8337000e114413a85b3003a0a0c152800d0022009200fd4d7001202a4011801f04f21f0433784510b6600a41a680bb032500a6337845101da00ca00fc0090152535c08c802304662b5400f80fe8023008c337845129ae046439f801114da339465a802903fa0284929817f08362144422836f06d2509c38e82db1a6e0ca42a083811da21102008c66f054a535c08c915f035a0c3c08180110b3100a65368ce51a3232d40fe80d324a605fc42b8851109e21143b8844e804b420428f801105fa425a006d533001a110a00fc1210035007633782a08013025c004930f003a007c018839f2701007e012801f001200ac9c083ab006a07ec01d8cb7196a31f45238995195609043d286f5005219cc1dc81431dfa01b4656952f195d00ee9c083ab006a07ec1ea83370482009c01b8c890286323c6468c910f4a26b4a978c86806b098c9c0402b804a007c00e8a6b191634fc65980350055009600e89b106b60f540124031a94e009200fc01d1d6e26c4a53801e803b00242bd9533003a26c4a538031160a2c1c56b8ae111be0b7458494d708ee0eb45528007072220e412291c880630074a5389b1001215eca9980310076323c6468a390a3a0d449b388c1117e1fd49ae80411922535c0fb8b6680834d9c45f88d5118223fc1a8851d07261b5c5e48695084d00ee004857b2a6600744d894a70062050c19e8a3505ba29bc01b8b9329ae0eac4368e9111fa1dfc3768393139a472404a82be806f04841c880d4806332dc51a8c7c8013002400e94a50a7600d4018801e806b535c9cc85968063522c5358c8b196634fc015c9e5171d00a664889e51971007e5818b07048223c2004c01d27da0a0c8e58225294a14ec2bd800915ae06e457082dd00522c1ca94802b10762a9442383910c65002600e91cb044a529429d801f001228e409e8a6e8013007429d94a52396089400f857b08ce00a4003802b027e0022015c007113100a623b886d02ad007e5368c8d196a050c19e82dd062e21043fb8d431216576200eceb700520b34a6b84770482007c003835b004a00ac6a18a6d191a00c44f286cf09be0072015c02b14722f0c537402b8592119c62a8a35184500a675b873f005200949cc938107aa007c1c4839f066e0d6c090801d004e03540a18c2305923232014ceb700560d6c01483ab2daa1b5c018803518460b2451c40358a3a1b5c3d08207165a20a2018ca6d191a28d407180c2805315ec39f80291d6d00ae75b857b0e7e21b4014c01f10064f4c46d4027947229bc523805514e1009669e88a314d5007e5008b9105922d4200eccb5148e0b24618401b95da2c1416889ea800303ac00d804100020344014801d000e012c086801f060a489200fc01b000201040d2844d00360104014800101a200c400e804b021a10dc00381a5101e205c98387e3004e430c85d909f212255e429990bf1da20c24864401d8052006c020800101a2007486392b3228a27440d692ae803b00a400d80410002034421f801d003e430c8a08779122208a48d888130116190c41683e9054e25dc17e91dc803f006c0008041006200a400e843f034a03442268813105a007c086821f0c8602740428eaf2cba1a541f48bd90e8e0a9c08189771139007e00d8001008200c4014801d034a11344099337102e1f8c2e1804301a2242434a864b0e8e18a486496e703aa553476885e10a4e43040f894f8803b034486292ad0056450a00dc16301d500561d9832d0059000e344942c800300c400080d72aba0ba2000c0310082000400a955d003a4aac00d8002803b006cab684d92aba0114318810300921a9c1408bfb060e52f200dc0451af6006c26c80892b6e0b9c57380eb003a028c02f401d800e0a8200dc23b002a001c6bd905f25524a9c2e192c527ca27e4408859b25fa3c8200ac0150a12006caae823b0521006e30b8d7b0476001c353801b00760d9200dc5090036164c0a9401b8a1253e4098932507960e7c39483ab02ad00560128617003a006c02280150a122ff407582710d4e007c2c98034802b006c00e80250a1200545fe80eb01b61a9c01a83cb0b260444a538729023900d656c8b76802b011400d801d004a00d426e821d037a2f8c07485091cca2ff406d86a729ae0c8400a808d0bf2016c06c8a6e806b14240448e650e85009600d802517fa0724aa44025806a180403384d309ba007400d8509043a01141498417082a2c1c22980371a8e4efc01284b2806f024c0b5887e806b134c284804517fa007c2c98527173e008200fc509043a246ca7c801f09fe14043be87850f1a018c07b84fa803b006c003807105022ff200dc01d003635ec04282732aba4ad414785c90562067c864843705124a4a00dc01d010a09ccaae92b50d4e006c34a8d42803b35ec36780a7009a029c00e86450d2a1a9c6a1401d8b8a35ec18392270c2e)) (q (ReplayFast.packedGroup 6 0x20a004c00d001e00240058c8100421bd400987a50dfa294c54f80230036080c0a180151dfa2b740088ce9003201542328ca7294a336a008c0090016006c56a802329ae009c008811880331e944cf8a5319d224cc02a8ca70516529403a8cdb0ce601b466f95530a4633840cd8057057a2dfa00acce3035202aa006c00700120084007800b19022a7c011802b19d20154653828b0541002e004800f00462a7c119800d003e329c1db80190036535c6748021002614ec66d8673018a267c529806d19be1f9448f93250a462b7409b8127001500360048023153e08cc29d800f14a6046400e8ca7003600942d9898d0a6203540a28cdf0fca00f400a800d2ba500963e0860500120464007801d14a607f400980210f4a2a7c01182330036009419a8cdf04ee01ac2988914804b00240078ca7153e008c29d823314a60cdc01b814519be1f94248829505e500760048023153e08cc14582b702fa0394b1982e5000e280a00cc0090042003c54f80230a76336c062823319c6009408c8019051601d400e82b5056e0394674897f03da1e3419b855b0e421612012c009001e338c54f80230a76336c06282330026535c674801f194e010400d401f851620c42f14019801204640078ce3002600843d28a53153e008c29d8cdb016a03141198ca70b660edc0bf93c715ba006c38a898d0ff606740c08cdf083633843f2848302cd002600980090032285c5fe807f15762fe43d282c9178a529c5ed801f29ae2ffc0208ab8803f2fe45ed8b3f02fe0e440b9938329421cbc2ce82008033002400c83630032004c167802c8033004c16780f1294e291c1ea847710da29ac5388a0100320a0c19283e2803321b4500847714e20f5453594a7148e4fb4a9995088027003c672800917f603c4a538cb500264fb400c8d45003e0f544368d3d2a6654245c8401f9a861e745fd8a6d01220eac5c8805503fa32344d68d25160a0204401893f1a5e34f40928d36803311dc1d680908027003c672800917f603c4a538cb50c4a01cc6a18a6d05060a3429e801300323514a6b8241172222c469e8b05288e0d8c03d832709ca28ea00cc00f19ca00245fd80f1294e32d41c9800f19ca00245fd80f1294e32d41418d4314da007c424884b0fea231400c80e1004a2e44a848d3d0b262c14284807c803f5154a138b91145a34da00cc00f19ca00245fd80f1294e32d46a188c51002007c0128019172100969cc8d3d26ce2c1200fc00f19ca00245fd80f1294e32d4536801917220eac0428552803305fc0db948b1a79004e1ea847710da34f46a28b91072a05fca2a950910960384059400f803200c403083c5153e004c119801905a200840128d45001e1f9469796950a2a006a007c3c500420d2c00c820905a200946a2801f0716494c428884500c22a7c0098233001e14ec16d891f00664d3cb0e8b911a6e0a0c0c8842f056d00961e28019003e018454f801304660b44010834b2dc6535c08c801b02fe04843a881b31a5e03643f28af9123e1424992401380320b4410483c500420d2c54f824b00c20a9c6468025003e0e2c16e805524a6351442a885129ae00ac32e8845023254a4b5f8633002608bc1418075237d00960188019878a00841a596e300c200a4012802714e20e6400c82bd02260464534827f2d0900660128019000e1aa200cc3c5004200a49a58061153e0d2c012802714e228e437a801901fe00d47a983a5023207fc095849715ba1424271403584920144b904027883a0e9c39881db03ce05a4a2d816f0ec100961e2802100520d2c01394d7004900a61e28a9f00c208cc01680e5066a09dc1458a6700d6291c1c5836d003500660a78117078a2a7c0308ad5005200d4168871d0f0e28e407b810700720f1401086f505a25b8c03083b52d0a21440b280190ce6291ca528a62806b5b8c1e28021029e045c0308ad500520b4451c803505b6041ca418bcb0516178c15a8119044a5a14a9a871e806b28e4030803500732804a6b82bd004d00d61e2802100c207fc00c8a47022602b453496a114e100660ff801880530f14010811714da32341048031003e01546a294d70232006616e817f072e0ce41e28a9f0496018415380212dc61bd492981b310aa214418d865d108a052c18c81770c65004e16d82d129fe3234b7183c500420184009934b072e5a140188855003e0bbc176865d02fe5afc2d885b70b52006408580291a5e1054308403385b60e340bf9515108a21441e294e7003500c61e2803300620462019c061074a3bb415e829701920254a9c4031adc60f140108061051601d454f82d104120d2cb42885510a6197446a803101ca32340198d4515ca1cc41d3877f015a043c3b040338dea0d2c36b84970cca142469b811305b6066c0a68d2e80630f140cf8061000e11440bd402d800e0cdc536802d00462a7c52982330f5a00c4010801b148e11441618a71146e046436986d700660484b1f402d8012285c312807301e208fca538a47005a0e4c1c88a7129ae2802016c009142e03c4a538a4714da29bc3d2862513d60cdc01a802d04824e645388a010dae1c940fd8121083e3cbc532952f14cd00b653789eb0012285c042800714d6147401c8a0111b604841d687b5005a01e420284f08073535c1d58a7124ba010201ac17f030e28045168a68806329b419b83c500c2) (q (ReplayFast.packedGroup 4 0x2c344804f008e03ac0358005000200bc2989241035e026c57c8ce480170004017800a80070004060802f0006564c005c06501d5002600080c1284200bc5bf8b91167e2a943e887ad03160d241e48b6710aa19740048b790006564c4e54009954a050c16e8e8f1725001e002813b07aa08540478000800b003400480a90016021c3dc8613000a11e41ea8477073e50cc0038989067609642308242800f05cc98a85ca800b0024a198009291e001c006800b001202a41cf83cb000a07b45a68098800b0024054800b07960eb406680870c2602c400283630dd607ac12f88b6800f001c00480a90016184c346829f0796004405886a711da033433d83630dd608dc0f5800e800b0024054800b0c262ffca5080bd00090046004943303da079c00580090152001c14f83cb073e00341ae88ed01fa016437596b906c5003e4d08285070218b401f83ec801b002400587b9001a001c1f8400d8012002c3dc84791dca077c9f7829b07e1002e00480a906ca0024054800b010a26240c4400b8012008c33f80a9001e0034405800b002d003e00480a901be021c011800f0c0a005c05785090022004c5f28ce715da01bc36b904e80270b2c5fe8171157100465298a6f02e227aa007d4330011003600480a917fe33a41658a70801719fc40593cd015e) (ReplayFast.packedGroup 2 0x28001049603ba000c0050002000c02582a480070a74000c005000e008c00180010a5203aa001c0c12396564c0054001800a0e240038023001200bc001942100022b845828aed15721eb40c58ad515ae047c16e885510a219744228633046a039a000c005000e008c0609593000a001c01183890012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34748 : (runProg 6 (evenMask 217) (s34748,get4 s34748 0) p34748).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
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
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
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
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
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
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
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
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6461 := (m.poolC false [27, 36] [30] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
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
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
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
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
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
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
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
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h24 h26 h36 h70 h76 h82 h86 h88 h90 h100 h102 h104 h110 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s34748 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3456,(R Z6691 u110 110),(R u1 Z3 1)⟩,⟨(R u15 Z762 15),(R (R Z4758 u36 36) u100 100),(R Z7648 u110 110),(R u15 Z762 15)⟩,⟨(R Z1786 u36 36),Z5288,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2636 113),(R Z6032 u70 70),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3680,(R (R Z6894 u70 70) u104 104),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4887 u124 124),Z7775,(R (R Z1022 u82 82) u88 88)⟩,⟨Z2108,(R (R Z5598 u36 36) u100 100),Z2108,Z2108⟩,⟨(R u127 Z2846 127),Z6166,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z429,Z3861,Z7109,Z429⟩,⟨(R u26 Z1298 26),(R (R (R Z5016 u36 36) u76 76) u100 100),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2237,(R Z5745 u124 124),Z2237,Z2237⟩,⟨(R u127 Z3062 127),Z6456,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4364 u124 124),(R Z7377 u104 104),(R u15 Z622 15)⟩,⟨Z1495,Z5144,Z1495,Z1495⟩,⟨Z2467,(R Z5848 u124 124),Z2467,Z2467⟩,⟨(R u127 Z3251 127),Z6590,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3505,(R Z6720 u70 70),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4783,(R Z7668 u104 104),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1893 u38 38),Z5432,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2696 u100 100),(R Z6070 u70 70),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨Z249,Z3719,(R Z6976 u70 70),Z249⟩,⟨(R (R u86 (R (R Z1125 u70 70) u82 82) 86) u88 88),(R Z4906 u76 76),(R Z7820 u104 104),(R (R u86 (R (R Z1125 u70 70) u82 82) 86) u88 88)⟩,⟨Z2136,Z5649,Z2136,Z2136⟩,⟨Z2896,Z6284,Z2896,Z2896⟩⟩,⟨⟨(R u26 Z471 26),Z3903,Z7125,(R u26 Z471 26)⟩,⟨Z1370,(R Z5043 u76 76),Z1370,Z1370⟩,⟨(R Z2264 u36 36),(R (R Z5769 u36 36) u100 100),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u63 Z3126 63),Z6492,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z678,(R (R Z4516 u36 36) u100 100),Z7445,Z678⟩,⟨Z1529,Z5173,Z1529,Z1529⟩,⟨(R u49 Z2518 49),(R Z5869 u124 124),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3267 63),Z6612,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3578,Z6785,(R u65 Z63 65)⟩,⟨Z964,Z4835,Z7685,Z964⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u110 110),Z5460,(R (R u102 (R Z1975 u70 70) 102) u110 110),(R (R u102 (R Z1975 u70 70) 102) u110 110)⟩,⟨(R u113 Z2744 113),(R Z6098 u70 70),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3760,(R (R Z7017 u70 70) u104 104),(R u79 Z334 79)⟩,⟨(R u24 Z1188 24),(R Z4954 u76 76),(R Z7844 u110 110),(R u24 Z1188 24)⟩,⟨Z2152,(R Z5691 u124 124),Z2152,Z2152⟩,⟨(R u113 Z2947 113),Z6332,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z517 15),Z4034,(R (R Z7154 u104 104) u110 110),(R u15 Z517 15)⟩,⟨Z1400,Z5066,Z1400,Z1400⟩,⟨(R Z2342 u110 110),(R (R Z5785 u36 36) u100 100),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3182,Z6538,Z3182,Z3182⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R (R Z4578 u36 36) u100 100),(R Z7571 u104 104),(R (R Z719 u70 70) u110 110)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5210,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2541,Z5960,Z2541,Z2541⟩,⟨Z3318,(R (R Z6639 u104 104) u110 110),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3635,(R (R Z6865 u104 104) u110 110),(R u65 Z127 65)⟩,⟨(R u24 (R u18 Z983 18) 24),Z4858,Z7736,(R u24 (R u18 Z983 18) 24)⟩,⟨Z2038,Z5491,Z2038,Z2038⟩,⟨(R u86 Z2792 86),(R Z6142 u104 104),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R u24 Z369 24),Z3811,Z7069,(R u24 Z369 24)⟩,⟨(R u26 Z1242 26),(R (R (R Z4992 u36 36) u76 76) u100 100),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R Z2184 u110 110),(R (R Z5712 u36 36) u100 100),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨Z3008,(R Z6423 u104 104),Z3008,Z3008⟩⟩,⟨⟨Z578,Z4138,Z7171,Z578⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),Z5101,(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R Z2370 u38 38),Z5829,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R Z3226 u110 110),Z6560,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4734 u76 76),(R Z7616 u104 104),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5255,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2575 113),Z6008,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3375,Z6668,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3463,(R Z6699 u110 110),(R u1 Z12 1)⟩,⟨(R u15 Z766 15),Z4765,(R Z7653 u104 104),(R u15 Z766 15)⟩,⟨Z1808,Z5298,Z1808,Z1808⟩,⟨Z2662,(R Z6050 u70 70),Z2662,Z2662⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3689,(R Z6900 u70 70),(R (R Z193 u76 76) u100 100)⟩,⟨(R (R Z1048 u17 17) u22 22),Z4891,(R Z7787 u110 110),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2115,(R (R Z5611 u36 36) u100 100),Z2115,Z2115⟩,⟨(R u127 Z2852 127),Z6244,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3868,Z7113,(R u65 Z441 65)⟩,⟨(R u26 Z1304 26),(R (R (R Z5020 u36 36) u76 76) u100 100),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2242,Z5749,Z2242,Z2242⟩,⟨Z3085,Z6464,Z3085,Z3085⟩⟩,⟨⟨Z643,(R (R Z4430 u36 36) u100 100),(R Z7381 u104 104),Z643⟩,⟨Z1500,(R (R Z5150 u36 36) u100 100),Z1500,Z1500⟩,⟨Z2478,Z5853,Z2478,Z2478⟩,⟨(R u127 Z3255 127),Z6595,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3536,Z6736,(R u65 Z34 65)⟩,⟨Z936,Z4806,(R Z7672 u104 104),Z936⟩,⟨(R u102 Z1899 102),Z5439,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2700,(R (R Z6076 u70 70) u104 104),Z2700,Z2700⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3727,(R Z6980 u70 70),(R (R Z270 u22 22) u38 38)⟩,⟨(R u24 Z1130 24),(R Z4914 u76 76),(R Z7825 u104 104),(R u24 Z1130 24)⟩,⟨Z2140,(R Z5661 u124 124),Z2140,Z2140⟩,⟨(R (R Z2909 u88 88) u104 104),Z6300,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u26 Z476 26),Z3982,Z7132,(R u26 Z476 26)⟩,⟨Z1381,(R Z5048 u76 76),Z1381,Z1381⟩,⟨(R (R Z2291 u76 76) u124 124),(R (R Z5773 u36 36) u100 100),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u63 Z3140 63),Z6504,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z686,Z4538,(R Z7461 u104 104),Z686⟩,⟨Z1536,Z5177,Z1536,Z1536⟩,⟨(R u113 Z2527 113),Z5890,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3271 63),Z6619,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3593,(R Z6822 u104 104),(R u1 Z89 1)⟩,⟨Z969,Z4842,Z7696,Z969⟩,⟨Z1984,(R (R Z5465 u36 36) u100 100),Z1984,Z1984⟩,⟨(R Z2774 u38 38),Z6110,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u79 Z343 79),Z3764,(R (R Z7021 u70 70) u104 104),(R u79 Z343 79)⟩,⟨(R u24 Z1192 24),(R Z4961 u76 76),(R Z7849 u110 110),(R u24 Z1192 24)⟩,⟨Z2156,(R Z5696 u124 124),Z2156,Z2156⟩,⟨(R u113 Z2956 113),Z6344,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z525 15),Z4046,Z7158,(R u15 Z525 15)⟩,⟨(R u26 Z1406 26),(R Z5071 u124 124),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2347,Z5817,Z2347,Z2347⟩,⟨Z3198,(R Z6542 u104 104),Z3198,Z3198⟩⟩,⟨⟨(R (R Z723 u70 70) u110 110),Z4678,(R Z7581 u104 104),(R (R Z723 u70 70) u110 110)⟩,⟨Z1629,Z5219,Z1629,Z1629⟩,⟨(R u49 (R u18 Z2545 18) 49),Z5980,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3324,(R Z6644 u104 104),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z139,Z3642,(R Z6870 u110 110),Z139⟩,⟨(R u24 Z987 24),(R (R Z4863 u36 36) u100 100),(R Z7751 u104 104),(R u24 Z987 24)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z5497 u124 124),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u102 Z2796 102),Z6147,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z3817,Z7077,(R (R Z401 u70 70) u104 104)⟩,⟨Z1277,(R Z4999 u76 76),Z1277,Z1277⟩,⟨(R Z2188 u110 110),(R (R Z5716 u36 36) u100 100),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R (R Z3015 u90 90) u124 124),Z6430,(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩⟩,⟨⟨Z583,Z4158,Z7331,Z583⟩,⟨Z1468,Z5119,Z1468,Z1468⟩,⟨Z2401,Z5834,Z2401,Z2401⟩,⟨(R u63 Z3232 63),Z6567,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4740 u76 76),(R Z7627 u110 110),(R u79 Z749 79)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5264,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2596 49),(R Z6015 u110 110),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3405,(R Z6674 u110 110),Z3405,Z3405⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3489,Z6704,(R u65 Z21 65)⟩,⟨(R u79 Z787 79),Z4771,Z7658,(R u79 Z787 79)⟩,⟨(R Z1812 u100 100),(R Z5305 u124 124),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2670 u36 36),(R Z6059 u70 70),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u1 Z201 1),Z3694,(R (R Z6939 u70 70) u104 104),(R u1 Z201 1)⟩,⟨(R u86 Z1057 86),(R Z4896 u124 124),(R Z7800 u104 104),(R u86 Z1057 86)⟩,⟨Z2122,(R (R Z5616 u36 36) u100 100),Z2122,Z2122⟩,⟨(R u24 Z2866 24),Z6256,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u65 Z450 65),Z3878,Z7117,(R u65 Z450 65)⟩,⟨(R u26 Z1311 26),(R Z5033 u76 76),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2248,(R (R Z5761 u36 36) u100 100),Z2248,Z2248⟩,⟨Z3092,Z6472,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z648 79),Z4470,(R Z7394 u110 110),(R u79 Z648 79)⟩,⟨(R u26 Z1506 26),(R (R Z5154 u36 36) u100 100),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R (R Z2504 u104 104) u110 110),Z5857,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨(R u127 Z3259 127),Z6600,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3563,Z6743,(R u18 (R u1 Z38 1) 18)⟩,⟨(R Z941 u17 17),(R Z4811 u124 124),Z7677,(R Z941 u17 17)⟩,⟨(R u102 Z1906 102),(R (R Z5444 u36 36) u100 100),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2717 49),(R Z6083 u70 70),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3743,(R (R Z6988 u70 70) u110 110),(R u15 Z305 15)⟩,⟨Z1167,(R (R Z4919 u76 76) u124 124),(R (R Z7829 u104 104) u110 110),Z1167⟩,⟨Z2144,(R (R Z5667 u36 36) u100 100),Z2144,Z2144⟩,⟨(R u49 Z2920 49),Z6314,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z503,Z4008,Z7144,Z503⟩,⟨Z1390,(R (R Z5052 u76 76) u124 124),Z1390,Z1390⟩,⟨Z2295,(R (R (R Z5777 u36 36) u100 100) u124 124),Z2295,Z2295⟩,⟨(R u127 Z3154 127),Z6514,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z691,(R Z4547 u124 124),(R (R Z7470 u104 104) u110 110),Z691⟩,⟨(R u86 Z1546 86),(R Z5185 u124 124),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2531 113),Z5915,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3292 127),Z6627,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3614,Z6829,(R u1 Z101 1)⟩,⟨(R u18 Z973 18),Z4848,(R Z7715 u104 104),(R u18 Z973 18)⟩,⟨Z2002,(R (R Z5469 u36 36) u100 100),Z2002,Z2002⟩,⟨(R (R Z2779 u22 22) u38 38),Z6122,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨Z353,Z3771,(R Z7030 u70 70),Z353⟩,⟨(R u24 Z1202 24),(R Z4965 u76 76),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2170,Z5702,Z2170,Z2170⟩,⟨Z2966,Z6408,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z551 79),(R Z4074 u76 76),(R Z7163 u110 110),(R u79 Z551 79)⟩,⟨(R u26 Z1410 26),(R (R Z5092 u36 36) u100 100),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2354,(R Z5821 u124 124),Z2354,Z2354⟩,⟨Z3203,Z6547,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z731 15),Z4710,Z7596,(R u15 Z731 15)⟩,⟨(R Z1654 u88 88),(R (R Z5237 u36 36) u100 100),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2549 49),Z5992,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3345,(R Z6652 u104 104),Z3345,Z3345⟩⟩⟩,⟨⟨⟨Z162,Z3649,(R Z6880 u110 110),Z162⟩,⟨Z1005,(R (R Z4867 u36 36) u100 100),(R Z7755 u110 110),Z1005⟩,⟨Z2083,Z5503,Z2083,Z2083⟩,⟨Z2806,Z6152,Z2806,Z2806⟩⟩,⟨⟨(R (R (R Z405 u70 70) u88 88) u104 104),Z3841,Z7097,(R (R (R Z405 u70 70) u88 88) u104 104)⟩,⟨(R Z1285 u90 90),(R Z5007 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2198,(R Z5730 u124 124),Z2198,Z2198⟩,⟨(R u63 Z3023 63),Z6438,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z588,(R Z4182 u124 124),(R Z7339 u110 110),Z588⟩,⟨Z1478,Z5123,Z1478,Z1478⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5838,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3238 63),Z6572,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4747 u76 76),Z7632,(R u79 Z753 79)⟩,⟨(R Z1737 u38 38),(R (R Z5269 u36 36) u100 100),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2621 113),Z6020,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3432,Z6680,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3496,Z6711,(R u65 Z25 65)⟩,⟨(R u79 Z794 79),Z4777,Z7662,(R u79 Z794 79)⟩,⟨Z1817,(R Z5310 u124 124),Z1817,Z1817⟩,⟨Z2680,(R Z6064 u70 70),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z232 65),Z3701,(R Z6970 u70 70),(R u65 Z232 65)⟩,⟨Z1075,Z4900,(R Z7814 u110 110),Z1075⟩,⟨Z2131,Z5640,Z2131,Z2131⟩,⟨(R u24 Z2877 24),(R Z6268 u104 104),(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u26 Z462 26),Z3882,(R Z7121 u104 104),(R u26 Z462 26)⟩,⟨Z1363,(R Z5038 u76 76),Z1363,Z1363⟩,⟨Z2255,(R (R Z5765 u36 36) u100 100),Z2255,Z2255⟩,⟨Z3096,Z6484,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z659 79),(R Z4506 u124 124),Z7426,(R u79 Z659 79)⟩,⟨(R u26 Z1513 26),Z5167,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2511 49),Z5863,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3263 127),Z6607,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3572,Z6766,(R u1 Z42 1)⟩,⟨Z951,(R (R Z4828 u36 36) u100 100),Z7681,Z951⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),Z5453,(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨(R u113 Z2732 113),(R Z6090 u70 70),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3749,(R Z7008 u70 70),(R u15 Z318 15)⟩,⟨(R Z1179 u88 88),(R (R (R Z4927 u36 36) u76 76) u100 100),(R Z7833 u110 110),(R Z1179 u88 88)⟩,⟨Z2148,(R (R Z5671 u36 36) u100 100),Z2148,Z2148⟩,⟨Z2935,(R Z6322 u104 104),Z2935,Z2935⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4024,(R Z7148 u110 110),(R (R Z509 u76 76) u90 90)⟩,⟨(R u26 Z1395 26),(R (R Z5056 u76 76) u124 124),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2303,(R (R (R Z5781 u36 36) u100 100) u124 124),Z2303,Z2303⟩,⟨(R u127 Z3165 127),Z6532,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z697,(R (R Z4566 u36 36) u100 100),Z7482,Z697⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5190 u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2535 113),(R Z5954 u70 70),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3299 127),(R Z6632 u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3619,(R Z6841 u104 104),(R u65 Z116 65)⟩,⟨(R u24 Z977 24),Z4854,Z7726,(R u24 Z977 24)⟩,⟨(R Z2024 u104 104),Z5484,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u102 Z2787 102),Z6132,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u24 Z365 24),Z3794,Z7056,(R u24 Z365 24)⟩,⟨(R u24 (R Z1208 u22 22) 24),(R Z4987 u76 76),(R u24 (R Z1208 u22 22) 24),(R u24 (R Z1208 u22 22) 24)⟩,⟨Z2177,Z5706,Z2177,Z2177⟩,⟨(R u26 Z2981 26),Z6414,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4110 u76 76),(R Z7167 u110 110),(R Z562 u76 76)⟩,⟨Z1414,Z5097,Z1414,Z1414⟩,⟨Z2361,Z5825,Z2361,Z2361⟩,⟨Z3218,(R Z6555 u110 110),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z741 15),(R Z4722 u124 124),(R Z7612 u104 104),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5245 u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2569 113),Z5999,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3357,(R Z6660 u110 110),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3665,(R Z6889 u70 70),(R Z167 u36 36)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4883,Z7762,(R (R Z1018 u82 82) u88 88)⟩,⟨Z2099,Z5507,Z2099,Z2099⟩,⟨(R u127 Z2834 127),Z6160,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3847,Z7105,(R u1 Z415 1)⟩,⟨(R u26 Z1291 26),(R Z5011 u76 76),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2217,Z5738,Z2217,Z2217⟩,⟨(R u63 Z3037 63),Z6447,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z618,(R (R Z4214 u36 36) u100 100),(R Z7355 u104 104),Z618⟩,⟨Z1482,(R (R Z5128 u36 36) u100 100),Z1482,Z1482⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5843,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3247 63),Z6580,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z758,Z4753,(R Z7639 u110 110),Z758⟩,⟨(R Z1762 u100 100),(R (R Z5273 u36 36) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2632 113),Z6027,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3445,Z6686,Z3445,Z3445⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3458,(R Z6692 u110 110),(R u1 Z4 1)⟩,⟨(R u15 Z763 15),Z4761,Z7649,(R u15 Z763 15)⟩,⟨(R Z1787 u36 36),Z5295,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2645,(R Z6040 u70 70),Z2645,Z2645⟩⟩,⟨⟨(R Z190 u100 100),Z3684,(R Z6895 u70 70),(R Z190 u100 100)⟩,⟨Z1023,Z4888,(R Z7777 u104 104),Z1023⟩,⟨Z2110,Z5605,Z2110,Z2110⟩,⟨(R u127 Z2847 127),Z6167,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3863,Z7110,(R u65 Z434 65)⟩,⟨(R u26 (R u18 Z1299 18) 26),(R (R (R Z5017 u36 36) u76 76) u100 100),(R u26 (R u18 Z1299 18) 26),(R u26 (R u18 Z1299 18) 26)⟩,⟨Z2238,Z5746,Z2238,Z2238⟩,⟨(R u127 Z3063 127),Z6458,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4366,(R Z7378 u104 104),(R u15 Z630 15)⟩,⟨Z1496,Z5145,Z1496,Z1496⟩,⟨Z2468,Z5849,Z2468,Z2468⟩,⟨(R u127 Z3252 127),Z6591,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3517,(R Z6726 u70 70),(R u65 Z30 65)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u22 22),Z4800,(R (R Z7669 u104 104) u110 110),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨(R Z1894 u38 38),(R (R Z5433 u36 36) u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2697 u100 100) u124 124),(R Z6071 u70 70),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩⟩,⟨⟨Z258,Z3724,(R Z6977 u70 70),Z258⟩,⟨(R (R u86 (R Z1126 u70 70) 86) u88 88),(R Z4910 u76 76),(R Z7822 u104 104),(R (R u86 (R Z1126 u70 70) 86) u88 88)⟩,⟨Z2137,(R Z5650 u124 124),Z2137,Z2137⟩,⟨(R Z2906 u104 104),Z6288,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z472,Z3959,Z7127,Z472⟩,⟨Z1371,(R Z5044 u76 76),Z1371,Z1371⟩,⟨Z2269,(R (R Z5770 u36 36) u100 100),Z2269,Z2269⟩,⟨(R u63 Z3127 63),Z6494,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z680,Z4522,(R Z7446 u104 104),Z680⟩,⟨Z1530,Z5174,Z1530,Z1530⟩,⟨(R u49 (R Z2524 u17 17) 49),Z5870,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u63 Z3268 63),(R Z6615 u110 110),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3579,(R Z6811 u104 104),(R u65 Z65 65)⟩,⟨Z965,(R Z4836 u124 124),Z7687,Z965⟩,⟨(R (R (R u102 (R Z1976 u70 70) 102) u104 104) u110 110),Z5461,(R (R (R u102 (R Z1976 u70 70) 102) u104 104) u110 110),(R (R (R u102 (R Z1976 u70 70) 102) u104 104) u110 110)⟩,⟨(R u113 Z2745 113),(R Z6099 u70 70),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3761,(R (R (R Z7018 u70 70) u104 104) u110 110),(R u79 Z335 79)⟩,⟨(R u24 Z1189 24),(R Z4955 u76 76),(R Z7845 u110 110),(R u24 Z1189 24)⟩,⟨Z2153,Z5693,Z2153,Z2153⟩,⟨(R u113 Z2952 113),(R Z6336 u110 110),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z518 15),Z4038,(R Z7155 u104 104),(R u15 Z518 15)⟩,⟨Z1401,Z5067,Z1401,Z1401⟩,⟨(R Z2343 u110 110),(R (R (R Z5786 u36 36) u100 100) u124 124),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3183,Z6539,Z3183,Z3183⟩⟩,⟨⟨(R Z720 u110 110),(R (R (R Z4582 u36 36) u100 100) u124 124),Z7573,(R Z720 u110 110)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5211,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2542 49),Z5968,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3320,(R (R Z6640 u104 104) u110 110),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3637,(R Z6866 u104 104),(R u65 Z128 65)⟩,⟨(R u18 Z984 18),(R (R Z4860 u36 36) u100 100),(R Z7748 u104 104),(R u18 Z984 18)⟩,⟨Z2039,Z5493,Z2039,Z2039⟩,⟨(R u102 Z2793 102),(R Z6143 u104 104),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u24 Z372 24),Z3813,Z7070,(R u24 Z372 24)⟩,⟨(R Z1261 u17 17),(R Z4994 u76 76),(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨(R Z2185 u110 110),(R (R Z5713 u36 36) u100 100),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R Z3012 u124 124),(R Z6424 u104 104),(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨Z579,Z4142,Z7172,Z579⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),Z5115,(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R Z2372 u38 38),(R Z5830 u124 124),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R Z3227 u110 110),Z6562,(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4736 u76 76),(R Z7617 u104 104),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5256 u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2593 u82 82),Z6010,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3378,Z6670,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3465,(R Z6700 u110 110),(R (R u1 Z18 1) u17 17)⟩,⟨(R u15 Z767 15),(R Z4766 u124 124),Z7654,(R u15 Z767 15)⟩,⟨Z1809,Z5299,Z1809,Z1809⟩,⟨Z2665,(R Z6052 u70 70),Z2665,Z2665⟩⟩,⟨⟨Z194,Z3690,(R Z6920 u70 70),Z194⟩,⟨(R u86 Z1051 86),(R Z4892 u124 124),(R Z7793 u110 110),(R u86 Z1051 86)⟩,⟨Z2116,(R (R Z5613 u36 36) u100 100),Z2116,Z2116⟩,⟨Z2855,Z6246,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z446 65),Z3873,(R Z7114 u110 110),(R u65 Z446 65)⟩,⟨(R u26 (R u18 Z1305 18) 26),(R Z5030 u76 76),(R u26 (R u18 Z1305 18) 26),(R u26 (R u18 Z1305 18) 26)⟩,⟨Z2243,(R Z5750 u124 124),Z2243,Z2243⟩,⟨Z3086,(R Z6466 u104 104),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z645 79),Z4454,(R Z7382 u104 104),(R u79 Z645 79)⟩,⟨(R u26 Z1501 26),(R (R Z5151 u36 36) u100 100),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2479,Z5854,Z2479,Z2479⟩,⟨(R u127 Z3256 127),Z6596,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨Z35,Z3546,Z6737,Z35⟩,⟨(R Z938 u17 17),Z4807,Z7673,(R Z938 u17 17)⟩,⟨(R u102 Z1900 102),Z5440,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2706 49),(R Z6079 u70 70),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3729,(R Z6981 u70 70),(R (R Z271 u22 22) u38 38)⟩,⟨(R u24 Z1135 24),(R Z4916 u76 76),(R Z7826 u104 104),(R u24 Z1135 24)⟩,⟨Z2141,(R (R Z5664 u36 36) u100 100),Z2141,Z2141⟩,⟨(R (R Z2910 u88 88) u104 104),Z6302,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u26 Z478 26),Z3998,Z7136,(R u26 Z478 26)⟩,⟨Z1382,(R (R Z5049 u76 76) u124 124),Z1382,Z1382⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R Z5774 u36 36) u100 100),(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨(R u127 Z3151 127),(R Z6506 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z688,Z4539,Z7465,Z688⟩,⟨(R u86 Z1540 86),Z5178,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2528 113),Z5902,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3272 63),Z6620,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3595,Z6824,(R u1 Z90 1)⟩,⟨Z970,Z4843,(R Z7708 u110 110),Z970⟩,⟨Z1989,(R (R Z5466 u36 36) u100 100),Z1989,Z1989⟩,⟨(R (R Z2776 u22 22) u38 38),Z6112,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u79 Z344 79),Z3765,(R (R Z7023 u70 70) u110 110),(R u79 Z344 79)⟩,⟨(R u24 Z1199 24),(R Z4962 u76 76),(R Z7851 u110 110),(R u24 Z1199 24)⟩,⟨Z2164,Z5698,Z2164,Z2164⟩,⟨(R u113 Z2958 113),Z6348,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z529 15),Z4048,(R Z7159 u110 110),(R u15 Z529 15)⟩,⟨(R u26 Z1407 26),Z5089,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2349,Z5818,Z2349,Z2349⟩,⟨Z3199,(R Z6543 u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z726 15),Z4690,(R Z7584 u110 110),(R u15 Z726 15)⟩,⟨Z1644,(R Z5220 u124 124),Z1644,Z1644⟩,⟨(R u49 Z2546 49),Z5982,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3325,(R Z6646 u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z141,Z3644,Z6873,Z141⟩,⟨(R u24 Z988 24),(R (R Z4864 u36 36) u100 100),(R Z7752 u104 104),(R u24 Z988 24)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5498,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u86 Z2797 86),Z6148,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R (R (R Z402 u70 70) u88 88) u104 104),Z3823,Z7081,(R (R (R Z402 u70 70) u88 88) u104 104)⟩,⟨Z1280,(R (R Z5000 u76 76) u124 124),Z1280,Z1280⟩,⟨Z2189,Z5726,Z2189,Z2189⟩,⟨(R Z3016 u90 90),Z6432,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z585,Z4166,Z7335,Z585⟩,⟨Z1469,Z5120,Z1469,Z1469⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5835 u124 124),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3233 63),Z6568,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z4741 u36 36) u76 76) u100 100),(R Z7628 u110 110),(R u79 Z750 79)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5265,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2597 49),(R Z6016 u110 110),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3415,(R Z6675 u110 110),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3491,Z6706,(R u65 Z22 65)⟩,⟨(R u79 Z788 79),Z4772,Z7659,(R u79 Z788 79)⟩,⟨(R Z1813 u100 100),Z5307,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2671 u36 36),(R Z6060 u70 70),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u1 Z206 1),Z3696,(R Z6941 u70 70),(R u1 Z206 1)⟩,⟨(R u86 Z1058 86),Z4897,(R Z7802 u104 104),(R u86 Z1058 86)⟩,⟨Z2125,Z5628,Z2125,Z2125⟩,⟨Z2871,Z6260,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z452 65),Z3879,Z7118,(R u65 Z452 65)⟩,⟨Z1341,(R (R Z5034 u76 76) u124 124),Z1341,Z1341⟩,⟨Z2249,(R (R Z5762 u36 36) u100 100),Z2249,Z2249⟩,⟨Z3093,Z6474,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4474 u36 36) u100 100),Z7397,(R u79 Z656 79)⟩,⟨(R u26 Z1507 26),(R (R (R Z5155 u36 36) u100 100) u124 124),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R Z2505 u104 104),Z5859,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3260 127),(R Z6602 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3564,(R Z6744 u110 110),(R u1 Z39 1)⟩,⟨Z948,Z4812,(R Z7678 u110 110),Z948⟩,⟨Z1911,Z5450,Z1911,Z1911⟩,⟨(R u49 Z2719 49),(R Z6084 u70 70),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3745,(R Z6991 u70 70),(R u15 Z308 15)⟩,⟨Z1168,(R Z4920 u76 76),(R Z7830 u104 104),Z1168⟩,⟨Z2145,(R (R Z5668 u36 36) u100 100),Z2145,Z2145⟩,⟨(R u49 Z2921 49),Z6316,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4010 u36 36) u100 100),(R Z7145 u104 104),(R (R Z506 u76 76) u90 90)⟩,⟨Z1392,(R Z5053 u76 76),Z1392,Z1392⟩,⟨Z2300,(R (R Z5778 u36 36) u100 100),Z2300,Z2300⟩,⟨(R u127 Z3162 127),Z6516,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z692,(R Z4548 u124 124),(R Z7471 u104 104),Z692⟩,⟨(R Z1549 u90 90),Z5186,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2532 113),Z5918,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3293 127),Z6628,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3615,(R Z6832 u104 104),(R u1 Z104 1)⟩,⟨(R u18 Z974 18),(R (R Z4849 u36 36) u100 100),(R Z7716 u104 104),(R u18 Z974 18)⟩,⟨Z2015,(R (R Z5470 u36 36) u100 100),Z2015,Z2015⟩,⟨Z2781,Z6128,Z2781,Z2781⟩⟩,⟨⟨(R u24 Z356 24),Z3773,(R (R Z7033 u70 70) u110 110),(R u24 Z356 24)⟩,⟨(R u24 (R Z1203 u22 22) 24),(R Z4979 u76 76),(R u24 (R Z1203 u22 22) 24),(R u24 (R Z1203 u22 22) 24)⟩,⟨Z2171,(R Z5703 u124 124),Z2171,Z2171⟩,⟨(R u26 Z2972 26),Z6410,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4080 u76 76),Z7164,(R u79 Z555 79)⟩,⟨Z1411,Z5094,Z1411,Z1411⟩,⟨Z2355,Z5822,Z2355,Z2355⟩,⟨Z3210,Z6548,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z732 15),(R Z4714 u124 124),(R Z7598 u104 104),(R u15 Z732 15)⟩,⟨(R Z1656 u88 88),Z5241,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z5994,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3351,Z6655,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3651,Z6881,(R Z164 u36 36)⟩,⟨Z1006,Z4877,Z7758,Z1006⟩,⟨Z2084,(R Z5504 u124 124),Z2084,Z2084⟩,⟨(R u63 Z2814 63),(R Z6155 u110 110),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z406,Z3842,(R Z7100 u104 104),Z406⟩,⟨(R Z1286 u90 90),(R Z5008 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2203,Z5735,Z2203,Z2203⟩,⟨(R u63 Z3024 63),Z6440,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z589,Z4186,Z7340,Z589⟩,⟨Z1479,Z5124,Z1479,Z1479⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5839,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3239 63),(R Z6574 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4748 u76 76),Z7633,(R u79 Z754 79)⟩,⟨(R u102 Z1755 102),(R (R Z5270 u36 36) u100 100),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2622 113),Z6023,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3433,Z6682,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3498,Z6712,(R u65 Z26 65)⟩,⟨(R Z810 u76 76),Z4780,(R Z7663 u110 110),(R Z810 u76 76)⟩,⟨Z1871,Z5311,Z1871,Z1871⟩,⟨Z2686,(R Z6066 u70 70),Z2686,Z2686⟩⟩,⟨⟨(R u65 Z237 65),Z3703,(R Z6973 u70 70),(R u65 Z237 65)⟩,⟨(R u86 Z1111 86),(R Z4901 u124 124),Z7817,(R u86 Z1111 86)⟩,⟨Z2133,Z5643,Z2133,Z2133⟩,⟨(R u24 Z2878 24),Z6272,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z463,Z3883,Z7122,Z463⟩,⟨Z1364,(R Z5039 u76 76),Z1364,Z1364⟩,⟨Z2258,(R (R (R Z5766 u36 36) u100 100) u124 124),Z2258,Z2258⟩,⟨Z3097,Z6488,Z3097,Z3097⟩⟩,⟨⟨(R u79 Z660 79),Z4510,(R Z7427 u104 104),(R u79 Z660 79)⟩,⟨Z1516,Z5168,Z1516,Z1516⟩,⟨(R u49 Z2514 49),(R Z5864 u124 124),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3264,Z6608,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3574,Z6767,(R u18 (R u1 Z43 1) 18)⟩,⟨Z952,Z4831,(R Z7682 u110 110),Z952⟩,⟨(R (R (R u102 (R Z1972 u70 70) 102) u104 104) u110 110),(R (R Z5454 u36 36) u100 100),(R (R (R u102 (R Z1972 u70 70) 102) u104 104) u110 110),(R (R (R u102 (R Z1972 u70 70) 102) u104 104) u110 110)⟩,⟨(R u113 Z2733 113),(R Z6091 u70 70),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3756,(R (R Z7009 u70 70) u104 104),(R u15 Z320 15)⟩,⟨(R Z1180 u88 88),(R Z4933 u76 76),Z7836,(R Z1180 u88 88)⟩,⟨Z2149,Z5683,Z2149,Z2149⟩,⟨(R u113 Z2940 113),(R Z6323 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z510 u90 90),Z4026,Z7151,(R Z510 u90 90)⟩,⟨(R u26 Z1396 26),Z5058,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2304,(R (R Z5782 u36 36) u100 100),Z2304,Z2304⟩,⟨(R u127 Z3166 127),Z6534,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z703,(R (R Z4570 u36 36) u100 100),Z7567,Z703⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5191,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2537 113),(R Z5955 u70 70),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3300 127),(R Z6635 u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3620,Z6843,(R u65 Z117 65)⟩,⟨Z980,Z4855,(R Z7729 u110 110),Z980⟩,⟨(R Z2025 u104 104),Z5485,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u102 (R u86 Z2789 86) 102),Z6136,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩⟩,⟨⟨Z366,Z3799,(R Z7061 u104 104),Z366⟩,⟨Z1235,(R Z4988 u76 76),Z1235,Z1235⟩,⟨Z2178,(R (R Z5709 u36 36) u100 100),Z2178,Z2178⟩,⟨(R u26 Z2984 26),Z6416,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z567,(R Z4112 u76 76),(R Z7168 u110 110),Z567⟩,⟨Z1425,Z5098,Z1425,Z1425⟩,⟨Z2364,(R Z5826 u124 124),Z2364,Z2364⟩,⟨Z3221,(R Z6556 u110 110),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z742 79),Z4726,(R Z7613 u104 104),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5248 u36 36) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2570 113),Z6000,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3359,Z6663,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z173,Z3666,(R Z6890 u70 70),Z173⟩,⟨(R (R Z1019 u82 82) u88 88),Z4884,(R Z7765 u110 110),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2104,(R Z5508 u124 124),Z2104,Z2104⟩,⟨(R u127 Z2837 127),Z6163,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z421 1),Z3854,Z7106,(R u1 Z421 1)⟩,⟨(R u26 (R u18 Z1293 18) 26),(R (R (R Z5013 u36 36) u76 76) u100 100),(R u26 (R u18 Z1293 18) 26),(R u26 (R u18 Z1293 18) 26)⟩,⟨Z2223,Z5740,Z2223,Z2223⟩,⟨(R u127 Z3056 127),Z6448,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4242,Z7359,(R u15 Z619 15)⟩,⟨Z1490,Z5135,Z1490,Z1490⟩,⟨Z2454,(R Z5845 u124 124),Z2454,Z2454⟩,⟨(R u127 Z3248 127),Z6584,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4755,Z7642,(R u15 Z759 15)⟩,⟨Z1765,(R (R Z5274 u36 36) u100 100),Z1765,Z1765⟩,⟨(R u113 Z2633 113),Z6028,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3451,Z6687,Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3460,(R Z6695 u110 110),(R u1 Z5 1)⟩,⟨(R u15 Z764 15),Z4763,Z7651,(R u15 Z764 15)⟩,⟨(R Z1788 u36 36),(R Z5296 u124 124),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2647,(R Z6042 u70 70),Z2647,Z2647⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3686,(R Z6896 u70 70),(R (R Z191 u76 76) u100 100)⟩,⟨(R (R Z1045 u17 17) u22 22),Z4889,(R Z7781 u104 104),(R (R Z1045 u17 17) u22 22)⟩,⟨Z2112,(R Z5606 u124 124),Z2112,Z2112⟩,⟨(R u127 Z2849 127),Z6168,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z437 65),Z3864,(R Z7111 u104 104),(R u65 Z437 65)⟩,⟨(R u26 (R u18 Z1302 18) 26),(R (R (R Z5018 u36 36) u76 76) u100 100),(R u26 (R u18 Z1302 18) 26),(R u26 (R u18 Z1302 18) 26)⟩,⟨Z2240,Z5747,Z2240,Z2240⟩,⟨Z3073,Z6460,Z3073,Z3073⟩⟩,⟨⟨(R u15 Z632 15),Z4368,(R (R Z7379 u104 104) u110 110),(R u15 Z632 15)⟩,⟨Z1497,(R Z5146 u124 124),Z1497,Z1497⟩,⟨Z2475,(R Z5850 u124 124),Z2475,Z2475⟩,⟨(R u127 Z3253 127),Z6592,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3519,(R (R Z6727 u70 70) u110 110),(R u65 Z31 65)⟩,⟨Z917,Z4802,(R Z7670 u104 104),Z917⟩,⟨(R Z1896 u38 38),Z5436,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2698 u100 100) u124 124),(R (R Z6074 u70 70) u104 104),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩⟩,⟨⟨(R Z268 u22 22),Z3725,(R (R Z6978 u70 70) u110 110),(R Z268 u22 22)⟩,⟨(R (R u86 (R (R Z1128 u70 70) u82 82) 86) u88 88),(R (R (R Z4911 u36 36) u76 76) u100 100),(R (R Z7823 u104 104) u110 110),(R (R u86 (R (R Z1128 u70 70) u82 82) 86) u88 88)⟩,⟨Z2138,Z5651,Z2138,Z2138⟩,⟨(R Z2907 u88 88),Z6291,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u26 Z473 26),(R Z3974 u76 76),(R Z7130 u104 104),(R u26 Z473 26)⟩,⟨Z1375,(R Z5046 u76 76),Z1375,Z1375⟩,⟨(R (R Z2289 u100 100) u124 124),(R (R Z5771 u36 36) u100 100),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨(R u63 Z3128 63),Z6496,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z681,Z4530,Z7453,Z681⟩,⟨(R u86 Z1534 86),Z5175,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2525 113),(R Z5871 u124 124),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3269 63),(R Z6616 u110 110),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3589,Z6815,(R u65 Z70 65)⟩,⟨Z966,Z4837,(R Z7690 u104 104),Z966⟩,⟨Z1977,(R Z5462 u124 124),Z1977,Z1977⟩,⟨Z2753,(R Z6100 u70 70),Z2753,Z2753⟩⟩,⟨⟨(R u79 Z340 79),Z3762,(R (R Z7019 u70 70) u104 104),(R u79 Z340 79)⟩,⟨(R u24 Z1190 24),(R (R (R Z4956 u36 36) u76 76) u100 100),Z7846,(R u24 Z1190 24)⟩,⟨Z2154,Z5694,Z2154,Z2154⟩,⟨(R u113 Z2953 113),Z6338,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4042 u124 124),(R Z7156 u104 104),(R u15 Z519 15)⟩,⟨Z1404,Z5069,Z1404,Z1404⟩,⟨(R Z2344 u110 110),(R (R Z5787 u36 36) u100 100),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3194,Z6540,Z3194,Z3194⟩⟩,⟨⟨(R (R Z721 u70 70) u110 110),(R (R Z4586 u36 36) u100 100),Z7576,(R (R Z721 u70 70) u110 110)⟩,⟨Z1606,(R (R Z5212 u36 36) u100 100),Z1606,Z1606⟩,⟨(R u49 Z2543 49),Z5970,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3321,(R Z6642 u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3639,(R Z6867 u104 104),(R u65 Z129 65)⟩,⟨(R u18 Z985 18),(R (R Z4861 u36 36) u100 100),(R Z7749 u104 104),(R u18 Z985 18)⟩,⟨Z2040,Z5495,Z2040,Z2040⟩,⟨(R u86 Z2794 86),(R Z6144 u104 104),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨Z375,Z3814,Z7074,Z375⟩,⟨Z1273,(R Z4997 u76 76),Z1273,Z1273⟩,⟨Z2186,(R (R Z5714 u36 36) u100 100),Z2186,Z2186⟩,⟨(R (R Z3013 u90 90) u124 124),Z6426,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨Z580,Z4146,Z7299,Z580⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),Z5116,(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨(R Z2373 u38 38),Z5831,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R Z3228 u110 110),Z6563,(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4738 u76 76),Z7622,(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5258 u36 36) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2594,Z6011,Z2594,Z2594⟩,⟨Z3380,Z6671,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3467,Z6702,(R u65 Z19 65)⟩,⟨(R u15 Z768 15),Z4767,Z7655,(R u15 Z768 15)⟩,⟨Z1810,Z5302,Z1810,Z1810⟩,⟨(R Z2668 u36 36),(R Z6054 u70 70),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u1 Z195 1),Z3691,(R Z6931 u70 70),(R u1 Z195 1)⟩,⟨(R u86 Z1052 86),Z4893,Z7796,(R u86 Z1052 86)⟩,⟨Z2119,(R (R Z5614 u36 36) u100 100),Z2119,Z2119⟩,⟨Z2859,Z6248,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z447 65),Z3874,Z7115,(R u65 Z447 65)⟩,⟨(R u26 (R u18 Z1306 18) 26),(R Z5031 u76 76),(R u26 (R u18 Z1306 18) 26),(R u26 (R u18 Z1306 18) 26)⟩,⟨Z2245,Z5751,Z2245,Z2245⟩,⟨Z3087,(R Z6467 u104 104),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z646 79),Z4458,Z7389,(R u79 Z646 79)⟩,⟨Z1503,(R (R Z5152 u36 36) u100 100),Z1503,Z1503⟩,⟨(R (R Z2501 u104 104) u110 110),(R Z5855 u124 124),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨(R u127 Z3257 127),Z6598,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3547,(R Z6741 u104 104),(R u1 Z36 1)⟩,⟨(R Z939 u17 17),Z4809,(R Z7674 u110 110),(R Z939 u17 17)⟩,⟨(R u102 Z1901 102),(R Z5441 u124 124),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2707 49),(R Z6080 u70 70),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3737,(R Z6982 u70 70),(R (R Z272 u22 22) u38 38)⟩,⟨(R u24 Z1136 24),(R Z4917 u76 76),(R (R Z7827 u104 104) u110 110),(R u24 Z1136 24)⟩,⟨Z2142,(R (R Z5665 u36 36) u100 100),Z2142,Z2142⟩,⟨(R (R Z2911 u88 88) u104 104),Z6310,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨Z481,Z4002,(R Z7138 u104 104),Z481⟩,⟨Z1388,(R Z5050 u76 76),Z1388,Z1388⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R Z5775 u36 36) u100 100),(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨(R u127 Z3152 127),(R Z6507 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z689,Z4542,Z7467,Z689⟩,⟨(R u86 Z1541 86),Z5183,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2529 113),Z5910,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3273 63),Z6623,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3596,Z6826,(R u1 Z91 1)⟩,⟨(R u24 (R u18 Z971 18) 24),Z4845,(R Z7713 u104 104),(R u24 (R u18 Z971 18) 24)⟩,⟨Z1990,(R (R Z5467 u36 36) u100 100),Z1990,Z1990⟩,⟨(R (R Z2777 u22 22) u38 38),Z6118,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u79 Z346 79),Z3767,(R Z7026 u70 70),(R u79 Z346 79)⟩,⟨(R u24 Z1200 24),(R Z4963 u76 76),Z7852,(R u24 Z1200 24)⟩,⟨Z2165,(R Z5700 u124 124),Z2165,Z2165⟩,⟨Z2961,Z6402,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z531 15),(R Z4050 u76 76),Z7161,(R u15 Z531 15)⟩,⟨(R u26 Z1408 26),Z5090,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2351,Z5819,Z2351,Z2351⟩,⟨Z3200,(R Z6544 u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z727 15),(R Z4702 u124 124),Z7587,(R u15 Z727 15)⟩,⟨Z1645,Z5221,Z1645,Z1645⟩,⟨(R u49 Z2547 49),Z5990,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3326,(R Z6647 u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z146,Z3645,(R Z6874 u110 110),Z146⟩,⟨(R u24 Z989 24),(R (R Z4865 u36 36) u100 100),(R Z7753 u104 104),(R u24 Z989 24)⟩,⟨(R Z2054 u38 38),Z5499,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u102 (R u86 Z2798 86) 102),Z6150,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u88 88) u104 104),Z3829,Z7095,(R (R (R Z403 u70 70) u88 88) u104 104)⟩,⟨(R Z1282 u90 90),(R (R (R Z5002 u36 36) u76 76) u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2191,Z5727,Z2191,Z2191⟩,⟨(R (R Z3017 u90 90) u124 124),(R Z6434 u110 110),(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩⟩,⟨⟨Z586,Z4175,(R Z7336 u104 104),Z586⟩,⟨Z1470,Z5121,Z1470,Z1470⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5836,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3235 63),Z6570,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4744 u76 76),(R Z7629 u110 110),(R u79 Z751 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5266 u124 124),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2598 49),Z6018,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3418,(R Z6676 u110 110),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3493,Z6707,(R u65 Z23 65)⟩,⟨(R u79 Z792 79),Z4773,(R Z7660 u104 104),(R u79 Z792 79)⟩,⟨(R Z1814 u100 100),(R Z5308 u124 124),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2672 u36 36),(R Z6062 u70 70),(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u1 Z212 1),Z3697,(R Z6945 u70 70),(R u1 Z212 1)⟩,⟨(R u86 Z1059 86),Z4898,Z7807,(R u86 Z1059 86)⟩,⟨Z2128,Z5635,Z2128,Z2128⟩,⟨(R u24 Z2872 24),Z6264,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z455,Z3880,Z7119,Z455⟩,⟨Z1343,(R Z5035 u76 76),Z1343,Z1343⟩,⟨Z2252,(R (R Z5763 u36 36) u100 100),Z2252,Z2252⟩,⟨Z3094,Z6476,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4475 u36 36) u100 100),Z7415,(R u79 Z657 79)⟩,⟨Z1510,(R (R Z5156 u36 36) u100 100),Z1510,Z1510⟩,⟨(R u49 Z2509 49),(R Z5860 u124 124),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3261 127),(R Z6603 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3566,Z6745,(R u1 Z40 1)⟩,⟨Z949,Z4826,Z7679,Z949⟩,⟨Z1923,Z5451,Z1923,Z1923⟩,⟨(R u113 Z2727 113),(R (R Z6087 u70 70) u110 110),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3746,(R (R Z6994 u70 70) u104 104),(R u15 Z309 15)⟩,⟨(R Z1176 u88 88),(R Z4922 u76 76),(R Z7831 u104 104),(R Z1176 u88 88)⟩,⟨Z2146,(R (R Z5669 u36 36) u100 100),Z2146,Z2146⟩,⟨(R u49 Z2926 49),Z6318,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4012 u36 36) u100 100),Z7146,(R Z507 u76 76)⟩,⟨Z1393,(R (R Z5054 u76 76) u124 124),Z1393,Z1393⟩,⟨Z2301,(R (R Z5779 u36 36) u100 100),Z2301,Z2301⟩,⟨(R u127 Z3163 127),(R Z6520 u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z694,Z4550,(R Z7473 u104 104),Z694⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5187,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2533 113),Z5934,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3294 127),(R Z6630 u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨Z113,Z3616,Z6834,Z113⟩,⟨(R u24 Z975 24),Z4852,(R Z7717 u104 104),(R u24 Z975 24)⟩,⟨Z2016,(R (R (R Z5471 u36 36) u100 100) u124 124),Z2016,Z2016⟩,⟨(R u102 Z2782 102),Z6130,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u24 Z359 24),Z3774,(R Z7036 u70 70),(R u24 Z359 24)⟩,⟨(R u24 (R Z1204 u22 22) 24),(R Z4980 u76 76),(R u24 (R Z1204 u22 22) 24),(R u24 (R Z1204 u22 22) 24)⟩,⟨Z2172,Z5704,Z2172,Z2172⟩,⟨Z2977,Z6411,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4082 u36 36) u76 76) u100 100),Z7165,(R u79 Z556 79)⟩,⟨Z1412,Z5095,Z1412,Z1412⟩,⟨Z2358,Z5823,Z2358,Z2358⟩,⟨Z3212,Z6551,Z3212,Z3212⟩⟩,⟨⟨(R u15 Z734 15),(R Z4716 u124 124),Z7604,(R u15 Z734 15)⟩,⟨(R Z1657 u88 88),Z5243,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z5996,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3352,Z6656,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3661,Z6882,(R Z165 u36 36)⟩,⟨Z1016,Z4880,(R Z7759 u110 110),Z1016⟩,⟨Z2095,Z5505,Z2095,Z2095⟩,⟨(R u63 Z2815 63),(R Z6156 u110 110),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z411 1),Z3843,Z7102,(R u1 Z411 1)⟩,⟨Z1287,(R Z5009 u76 76),Z1287,Z1287⟩,⟨Z2204,(R Z5736 u124 124),Z2204,Z2204⟩,⟨(R u63 Z3025 63),Z6444,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z590,Z4194,Z7341,Z590⟩,⟨Z1480,Z5126,Z1480,Z1480⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5841 u124 124),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3241 63),(R Z6575 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4749 u76 76) u124 124),(R Z7636 u104 104),(R u79 Z755 79)⟩,⟨(R u102 Z1756 102),(R (R Z5271 u36 36) u100 100),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2623 113),Z6024,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3434,Z6683,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3500,(R Z6713 u70 70),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4781,Z7666,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1885,(R Z5312 u124 124),Z1885,Z1885⟩,⟨(R (R Z2694 u100 100) u124 124),(R Z6067 u70 70),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z239 65),Z3706,(R Z6974 u70 70),(R u65 Z239 65)⟩,⟨(R (R u86 (R (R Z1123 u70 70) u82 82) 86) u88 88),Z4902,(R Z7818 u104 104),(R (R u86 (R (R Z1123 u70 70) u82 82) 86) u88 88)⟩,⟨Z2134,Z5647,Z2134,Z2134⟩,⟨Z2880,Z6276,Z2880,Z2880⟩⟩,⟨⟨(R u26 Z465 26),Z3885,Z7123,(R u26 Z465 26)⟩,⟨Z1366,(R Z5041 u76 76),Z1366,Z1366⟩,⟨Z2261,(R (R Z5767 u36 36) u100 100),Z2261,Z2261⟩,⟨Z3124,Z6490,Z3124,Z3124⟩⟩,⟨⟨Z669,(R (R Z4514 u36 36) u100 100),Z7429,Z669⟩,⟨(R u26 Z1519 26),Z5169,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2515 49),Z5865,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3265 63),Z6610,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3575,(R Z6772 u104 104),(R u1 Z44 1)⟩,⟨Z960,Z4832,(R Z7683 u110 110),Z960⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u104 104),Z5457,(R (R u102 (R Z1973 u70 70) 102) u104 104),(R (R u102 (R Z1973 u70 70) 102) u104 104)⟩,⟨(R u113 Z2738 113),(R Z6092 u70 70),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3758,(R Z7015 u70 70),(R u79 Z328 79)⟩,⟨Z1181,(R Z4934 u76 76),(R Z7839 u110 110),Z1181⟩,⟨Z2150,Z5689,Z2150,Z2150⟩,⟨(R u113 Z2943 113),Z6328,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4028,(R Z7152 u104 104),(R (R Z511 u76 76) u90 90)⟩,⟨(R u26 Z1397 26),Z5062,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2319,(R (R Z5783 u36 36) u100 100),Z2319,Z2319⟩,⟨Z3175,Z6535,Z3175,Z3175⟩⟩,⟨⟨Z709,(R (R Z4574 u36 36) u100 100),Z7568,Z709⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5192 u124 124),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2538 113),Z5958,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R Z3316 u124 124),(R Z6636 u104 104),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3632,Z6845,(R u65 Z118 65)⟩,⟨(R u24 (R u18 Z981 18) 24),Z4856,Z7730,(R u24 (R u18 Z981 18) 24)⟩,⟨(R Z2027 u104 104),(R Z5486 u124 124),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2790,Z6139,Z2790,Z2790⟩⟩,⟨⟨(R u24 Z367 24),Z3800,Z7063,(R u24 Z367 24)⟩,⟨(R u26 Z1236 26),(R (R Z4989 u76 76) u124 124),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2182,(R (R Z5710 u36 36) u100 100),Z2182,Z2182⟩,⟨Z2986,Z6420,Z2986,Z2986⟩⟩,⟨⟨Z569,(R Z4118 u76 76),(R Z7169 u110 110),Z569⟩,⟨(R (R Z1441 u76 76) u90 90),Z5099,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2367,Z5827,Z2367,Z2367⟩,⟨(R Z3224 u110 110),Z6558,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4730 u124 124),(R (R Z7614 u104 104) u110 110),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5252,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2572 113),(R Z6002 u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3372,Z6664,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z179,Z3668,(R Z6891 u70 70),Z179⟩,⟨(R Z1020 u82 82),Z4885,Z7766,(R Z1020 u82 82)⟩,⟨Z2105,(R (R Z5588 u36 36) u100 100),Z2105,Z2105⟩,⟨(R u127 Z2840 127),Z6164,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z424 1),Z3858,Z7107,(R u1 Z424 1)⟩,⟨(R u26 (R u18 Z1296 18) 26),(R (R (R Z5014 u36 36) u76 76) u100 100),(R u26 (R u18 Z1296 18) 26),(R u26 (R u18 Z1296 18) 26)⟩,⟨Z2224,(R Z5741 u124 124),Z2224,Z2224⟩,⟨(R u127 Z3057 127),Z6450,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4330 u36 36) u100 100),Z7369,(R u15 Z620 15)⟩,⟨Z1491,Z5137,Z1491,Z1491⟩,⟨Z2465,Z5846,Z2465,Z2465⟩,⟨(R u127 Z3249 127),(R Z6587 u110 110),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4756,(R Z7645 u104 104),(R u15 Z760 15)⟩,⟨Z1782,(R (R (R Z5275 u36 36) u100 100) u124 124),Z1782,Z1782⟩,⟨(R u113 Z2634 113),(R Z6030 u70 70),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3452,Z6688,Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3462,(R Z6696 u110 110),(R u1 Z8 1)⟩,⟨(R u15 Z765 15),Z4764,Z7652,(R u15 Z765 15)⟩,⟨(R Z1789 u36 36),Z5297,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2656,(R Z6043 u70 70),Z2656,Z2656⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3688,(R (R Z6897 u70 70) u110 110),(R (R Z192 u76 76) u100 100)⟩,⟨(R (R Z1046 u17 17) u22 22),Z4890,Z7786,(R (R Z1046 u17 17) u22 22)⟩,⟨Z2113,(R (R Z5610 u36 36) u100 100),Z2113,Z2113⟩,⟨(R u127 Z2850 127),Z6236,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3866,Z7112,(R u65 Z440 65)⟩,⟨(R u26 (R u18 Z1303 18) 26),(R (R (R (R Z5019 u36 36) u76 76) u100 100) u124 124),(R u26 (R u18 Z1303 18) 26),(R u26 (R u18 Z1303 18) 26)⟩,⟨Z2241,(R Z5748 u124 124),Z2241,Z2241⟩,⟨Z3080,Z6461,Z3080,Z3080⟩⟩,⟨⟨(R u15 Z634 15),Z4426,(R Z7380 u104 104),(R u15 Z634 15)⟩,⟨Z1499,(R (R Z5149 u36 36) u100 100),Z1499,Z1499⟩,⟨Z2477,(R Z5852 u124 124),Z2477,Z2477⟩,⟨(R u127 Z3254 127),Z6594,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3525,Z6735,(R u65 Z32 65)⟩,⟨Z922,(R (R Z4803 u36 36) u100 100),(R Z7671 u104 104),Z922⟩,⟨Z1897,Z5437,Z1897,Z1897⟩,⟨(R (R Z2699 u100 100) u124 124),(R (R Z6075 u70 70) u104 104),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩⟩,⟨⟨(R Z269 u38 38),Z3726,(R Z6979 u70 70),(R Z269 u38 38)⟩,⟨Z1129,(R Z4913 u76 76),(R Z7824 u104 104),Z1129⟩,⟨Z2139,(R (R Z5653 u36 36) u100 100),Z2139,Z2139⟩,⟨(R (R Z2908 u88 88) u104 104),Z6292,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u26 Z475 26),Z3978,Z7131,(R u26 Z475 26)⟩,⟨Z1376,(R Z5047 u76 76),Z1376,Z1376⟩,⟨(R (R Z2290 u76 76) u100 100),(R (R (R Z5772 u36 36) u100 100) u124 124),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u63 Z3136 63),Z6500,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z684,Z4534,Z7460,Z684⟩,⟨(R u86 Z1535 86),(R Z5176 u124 124),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2526 113),(R Z5872 u124 124),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3270 63),Z6618,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z88,Z3591,Z6817,Z88⟩,⟨Z967,(R (R Z4839 u36 36) u100 100),Z7692,Z967⟩,⟨Z1978,Z5463,Z1978,Z1978⟩,⟨Z2755,Z6108,Z2755,Z2755⟩⟩,⟨⟨(R u79 Z341 79),Z3763,(R (R Z7020 u70 70) u104 104),(R u79 Z341 79)⟩,⟨(R u24 Z1191 24),(R Z4958 u76 76),Z7848,(R u24 Z1191 24)⟩,⟨Z2155,Z5695,Z2155,Z2155⟩,⟨(R u113 Z2955 113),Z6340,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4044 u124 124),(R Z7157 u104 104),(R u15 Z524 15)⟩,⟨(R u26 Z1405 26),Z5070,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R Z2345 u110 110),(R (R (R Z5788 u36 36) u100 100) u124 124),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3196,(R Z6541 u104 104),Z3196,Z3196⟩⟩,⟨⟨(R (R Z722 u70 70) u110 110),Z4634,Z7577,(R (R Z722 u70 70) u110 110)⟩,⟨(R u24 Z1617 24),Z5218,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2544 49),Z5978,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3322,(R Z6643 u104 104),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3641,(R Z6868 u104 104),(R u65 Z130 65)⟩,⟨(R u18 Z986 18),(R (R Z4862 u36 36) u100 100),(R (R Z7750 u104 104) u110 110),(R u18 Z986 18)⟩,⟨Z2050,Z5496,Z2050,Z2050⟩,⟨(R u102 (R u86 Z2795 86) 102),Z6146,(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z3816,(R Z7075 u104 104),(R (R Z400 u70 70) u88 88)⟩,⟨Z1274,(R Z4998 u76 76),Z1274,Z1274⟩,⟨(R Z2187 u110 110),(R (R (R Z5715 u36 36) u100 100) u124 124),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R (R Z3014 u90 90) u124 124),Z6428,(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩⟩,⟨⟨Z581,(R (R Z4150 u36 36) u100 100),(R Z7325 u104 104),Z581⟩,⟨Z1447,(R (R Z5117 u36 36) u100 100),Z1447,Z1447⟩,⟨(R Z2374 u38 38),(R Z5833 u124 124),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R Z3229 u110 110),Z6566,(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4739 u76 76),Z7626,(R u79 Z748 79)⟩,⟨Z1712,Z5261,Z1712,Z1712⟩,⟨(R u49 Z2595 49),Z6012,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3395,Z6672,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3488,Z6703,(R u65 Z20 65)⟩,⟨(R u79 Z786 79),Z4769,(R Z7656 u110 110),(R u79 Z786 79)⟩,⟨Z1811,Z5303,Z1811,Z1811⟩,⟨Z2669,(R Z6056 u70 70),Z2669,Z2669⟩⟩,⟨⟨(R u1 Z200 1),Z3692,(R Z6938 u70 70),(R u1 Z200 1)⟩,⟨(R u86 Z1053 86),Z4894,(R Z7798 u104 104),(R u86 Z1053 86)⟩,⟨Z2121,(R (R (R Z5615 u36 36) u100 100) u124 124),Z2121,Z2121⟩,⟨Z2860,Z6252,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z449 65),Z3875,Z7116,(R u65 Z449 65)⟩,⟨(R u26 (R u18 Z1308 18) 26),(R Z5032 u76 76),(R u26 (R u18 Z1308 18) 26),(R u26 (R u18 Z1308 18) 26)⟩,⟨Z2246,(R Z5752 u124 124),Z2246,Z2246⟩,⟨Z3091,(R Z6468 u104 104),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z647 79),Z4466,Z7391,(R u79 Z647 79)⟩,⟨Z1504,(R (R Z5153 u36 36) u100 100),Z1504,Z1504⟩,⟨(R (R Z2502 u104 104) u110 110),Z5856,(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨(R u127 Z3258 127),Z6599,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3553,Z6742,(R u1 Z37 1)⟩,⟨(R Z940 u17 17),Z4810,Z7676,(R Z940 u17 17)⟩,⟨(R u102 Z1905 102),Z5442,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2713 49),(R Z6082 u70 70),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3742,(R (R Z6985 u70 70) u104 104),(R (R Z273 u22 22) u38 38)⟩,⟨Z1155,(R Z4918 u76 76),(R (R Z7828 u104 104) u110 110),Z1155⟩,⟨Z2143,(R (R Z5666 u36 36) u100 100),Z2143,Z2143⟩,⟨Z2912,Z6312,Z2912,Z2912⟩⟩,⟨⟨Z492,Z4006,Z7140,Z492⟩,⟨Z1389,(R Z5051 u76 76),Z1389,Z1389⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R Z5776 u36 36) u100 100),(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨(R u127 Z3153 127),Z6512,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z690,(R Z4546 u124 124),(R Z7469 u104 104),Z690⟩,⟨Z1542,Z5184,Z1542,Z1542⟩,⟨(R u113 Z2530 113),Z5914,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3274 63),Z6624,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3613,Z6828,(R u1 Z92 1)⟩,⟨(R u18 Z972 18),(R Z4847 u124 124),(R (R Z7714 u104 104) u110 110),(R u18 Z972 18)⟩,⟨Z2001,(R (R Z5468 u36 36) u100 100),Z2001,Z2001⟩,⟨(R (R Z2778 u22 22) u38 38),Z6120,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z349,Z3769,(R Z7029 u70 70),Z349⟩,⟨(R u24 Z1201 24),(R (R Z4964 u76 76) u124 124),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2166,Z5701,Z2166,Z2166⟩,⟨Z2965,Z6404,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z550 79),(R Z4064 u76 76),Z7162,(R u79 Z550 79)⟩,⟨(R u26 Z1409 26),Z5091,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2352,Z5820,Z2352,Z2352⟩,⟨Z3201,Z6546,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z730 15),(R Z4704 u124 124),(R Z7590 u104 104),(R u15 Z730 15)⟩,⟨(R Z1653 u88 88),Z5236,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z5991,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3327,(R Z6651 u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z158,Z3647,Z6875,Z158⟩,⟨Z1004,(R (R (R Z4866 u36 36) u100 100) u124 124),Z7754,Z1004⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z5501 u124 124),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u102 (R u86 Z2799 86) 102),Z6151,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3830,Z7096,(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1283 u90 90),(R Z5005 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2197,Z5729,Z2197,Z2197⟩,⟨(R u63 Z3019 63),(R Z6436 u110 110),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z587,Z4178,Z7338,Z587⟩,⟨Z1471,Z5122,Z1471,Z1471⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5837 u124 124),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3237 63),Z6571,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4745 u76 76),Z7631,(R u79 Z752 79)⟩,⟨(R Z1736 u36 36),Z5267,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2610 49),Z6019,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3420,Z6679,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3495,Z6708,(R u65 Z24 65)⟩,⟨(R u79 Z793 79),(R (R Z4774 u36 36) u100 100),Z7661,(R u79 Z793 79)⟩,⟨(R Z1815 u100 100),Z5309,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2673 u36 36),(R Z6063 u70 70),(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u1 Z213 1),Z3699,(R (R Z6964 u70 70) u104 104),(R u1 Z213 1)⟩,⟨Z1063,(R Z4899 u124 124),Z7811,Z1063⟩,⟨Z2130,Z5639,Z2130,Z2130⟩,⟨(R u24 Z2875 24),(R Z6267 u104 104),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z459,Z3881,Z7120,Z459⟩,⟨Z1362,(R Z5037 u76 76),Z1362,Z1362⟩,⟨Z2254,(R (R Z5764 u36 36) u100 100),Z2254,Z2254⟩,⟨Z3095,Z6482,Z3095,Z3095⟩⟩,⟨⟨(R u79 Z658 79),Z4502,Z7422,(R u79 Z658 79)⟩,⟨(R u26 Z1512 26),Z5166,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2510 49),(R Z5862 u124 124),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3262 127),(R Z6604 u104 104),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3569,Z6747,(R u18 (R u1 Z41 1) 18)⟩,⟨Z950,Z4827,Z7680,Z950⟩,⟨(R u102 Z1956 102),(R Z5452 u124 124),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2731 113),(R (R Z6088 u70 70) u110 110),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3747,(R Z6996 u70 70),(R u15 Z315 15)⟩,⟨(R Z1177 u88 88),(R Z4926 u76 76),(R Z7832 u104 104),(R Z1177 u88 88)⟩,⟨Z2147,(R (R (R Z5670 u36 36) u100 100) u124 124),Z2147,Z2147⟩,⟨(R u49 Z2932 49),Z6320,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4018,Z7147,(R (R Z508 u76 76) u90 90)⟩,⟨Z1394,(R Z5055 u76 76),Z1394,Z1394⟩,⟨Z2302,(R (R Z5780 u36 36) u100 100),Z2302,Z2302⟩,⟨(R u127 Z3164 127),Z6524,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z695,(R (R Z4558 u36 36) u100 100),(R Z7479 u110 110),Z695⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5189,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2534 113),Z5942,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3298 127),(R Z6631 u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3618,Z6838,(R u65 Z115 65)⟩,⟨(R u24 Z976 24),Z4853,Z7724,(R u24 Z976 24)⟩,⟨Z2022,(R (R Z5472 u36 36) u100 100),Z2022,Z2022⟩,⟨(R u86 Z2783 86),Z6131,(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨Z360,Z3793,Z7055,Z360⟩,⟨(R u24 (R Z1205 u22 22) 24),(R (R (R Z4981 u36 36) u76 76) u100 100),(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨Z2176,(R Z5705 u124 124),Z2176,Z2176⟩,⟨(R u26 Z2978 26),Z6412,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4106 u76 76),Z7166,(R u79 Z557 79)⟩,⟨Z1413,Z5096,Z1413,Z1413⟩,⟨Z2360,Z5824,Z2360,Z2360⟩,⟨Z3216,Z6552,Z3216,Z3216⟩⟩,⟨⟨(R u15 Z737 15),Z4718,Z7611,(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5244,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2568 113),Z5998,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3353,(R Z6659 u110 110),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3663,Z6883,(R Z166 u36 36)⟩,⟨(R (R Z1017 u82 82) u88 88),Z4882,Z7761,(R (R Z1017 u82 82) u88 88)⟩,⟨Z2096,(R Z5506 u124 124),Z2096,Z2096⟩,⟨(R u63 Z2826 63),Z6159,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z414 1),Z3845,Z7104,(R u1 Z414 1)⟩,⟨(R u26 (R u18 Z1290 18) 26),(R (R Z5010 u76 76) u124 124),(R u26 (R u18 Z1290 18) 26),(R u26 (R u18 Z1290 18) 26)⟩,⟨Z2214,Z5737,Z2214,Z2214⟩,⟨(R u63 Z3036 63),Z6446,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z591,Z4210,Z7352,Z591⟩,⟨Z1481,Z5127,Z1481,Z1481⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5842,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3242 63),(R Z6576 u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4750 u76 76),Z7638,(R u79 Z757 79)⟩,⟨(R u102 Z1757 102),(R (R Z5272 u36 36) u100 100),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2624 113),Z6026,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3437,Z6684,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3501,(R Z6719 u70 70),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4782 u124 124),(R Z7667 u104 104),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1892 u38 38),Z5431,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2695 u124 124),(R Z6068 u70 70),(R Z2695 u124 124),(R Z2695 u124 124)⟩⟩,⟨⟨(R Z244 u70 70),Z3716,(R (R Z6975 u70 70) u104 104),(R Z244 u70 70)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),(R Z4903 u124 124),(R (R Z7819 u104 104) u110 110),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2135,(R Z5648 u124 124),Z2135,Z2135⟩,⟨Z2886,(R Z6280 u110 110),Z2886,Z2886⟩⟩,⟨⟨Z466,Z3886,(R Z7124 u110 110),Z466⟩,⟨Z1369,(R Z5042 u76 76),Z1369,Z1369⟩,⟨(R Z2263 u36 36),(R (R Z5768 u36 36) u100 100),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u63 Z3125 63),Z6491,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z671,(R (R Z4515 u36 36) u100 100),Z7436,Z671⟩,⟨(R u86 Z1528 86),Z5171,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2516 49),Z5867,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3266 63),Z6611,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3577,Z6776,(R u18 (R u1 Z45 1) 18)⟩,⟨Z961,Z4834,(R Z7684 u110 110),Z961⟩,⟨(R (R (R u102 (R Z1974 u70 70) 102) u104 104) u110 110),Z5458,(R (R (R u102 (R Z1974 u70 70) 102) u104 104) u110 110),(R (R (R u102 (R Z1974 u70 70) 102) u104 104) u110 110)⟩,⟨(R u113 Z2739 113),(R Z6095 u70 70),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3759,(R (R Z7016 u70 70) u104 104),(R u79 Z331 79)⟩,⟨(R u24 Z1187 24),(R Z4953 u76 76),Z7842,(R u24 Z1187 24)⟩,⟨Z2151,Z5690,Z2151,Z2151⟩,⟨(R u113 Z2946 113),Z6330,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z512,Z4030,(R Z7153 u104 104),Z512⟩,⟨(R u26 Z1398 26),(R (R Z5063 u36 36) u100 100),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2338,(R (R (R Z5784 u36 36) u100 100) u124 124),Z2338,Z2338⟩,⟨Z3177,Z6536,Z3177,Z3177⟩⟩,⟨⟨(R Z718 u70 70),(R (R Z4576 u36 36) u100 100),Z7569,(R Z718 u70 70)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5209,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2540 113),Z5959,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3317,(R (R Z6638 u104 104) u110 110),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3633,(R Z6864 u104 104),(R u65 Z126 65)⟩,⟨(R u24 (R u18 Z982 18) 24),(R Z4857 u124 124),(R Z7734 u104 104),(R u24 (R u18 Z982 18) 24)⟩,⟨(R Z2028 u104 104),Z5490,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u102 Z2791 102),Z6140,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z368,Z3810,Z7067,Z368⟩,⟨(R u26 Z1241 26),(R Z4991 u76 76),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R Z2183 u110 110),(R (R Z5711 u36 36) u100 100),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z2997,(R Z6422 u104 104),Z2997,Z2997⟩⟩,⟨⟨Z576,(R Z4119 u76 76),Z7170,Z576⟩,⟨(R (R Z1442 u90 90) u124 124),(R Z5100 u124 124),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R Z2369 u38 38),Z5828,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3225,Z6559,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z744 79),(R Z4733 u76 76),(R Z7615 u104 104),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5254,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2573 113),(R Z6003 u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3373,Z6667,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3670,(R Z6893 u70 70),(R Z188 u76 76)⟩,⟨(R Z1021 u88 88),Z4886,Z7768,(R Z1021 u88 88)⟩,⟨Z2107,Z5595,Z2107,Z2107⟩,⟨(R u127 Z2841 127),Z6165,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3860,Z7108,(R u1 Z426 1)⟩,⟨(R u26 (R u18 Z1297 18) 26),(R (R (R Z5015 u36 36) u76 76) u100 100),(R u26 (R u18 Z1297 18) 26),(R u26 (R u18 Z1297 18) 26)⟩,⟨Z2236,Z5744,Z2236,Z2236⟩,⟨(R u127 Z3061 127),Z6454,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4332 u36 36) u100 100),Z7376,(R u15 Z621 15)⟩,⟨Z1494,(R (R Z5138 u36 36) u100 100),Z1494,Z1494⟩,⟨Z2466,Z5847,Z2466,Z2466⟩,⟨(R u127 Z3250 127),(R Z6588 u110 110),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4757,Z7647,(R u15 Z761 15)⟩,⟨Z1783,(R (R Z5276 u36 36) u100 100),Z1783,Z1783⟩,⟨(R u113 Z2635 113),(R Z6031 u70 70),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3454,(R Z6690 u110 110),Z3454,Z3454⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34748 ok34748)
