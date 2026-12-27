import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s24426 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10939760684) (lf 57349) (lf 57349)) (node (lf 1315106070263595048) (lf 136347495432236) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 51132727140421) (lf 122609103093828) (lf 51132727140421) (lf 51132727140421)) (node (lf 16846315707) (lf 909830484728037436) (lf 16846315707) (lf 16846315707))) (node (node (lf 5033517067) (lf 123158994116684) (lf 5033517067) (lf 5033517067)) (node (lf 11289920815357227335731) (lf 8043699250522946633782) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 138003407855819) (lf 828737104132898824) (lf 138003407855819) (lf 138003407855819)) (lf 3490073)) (node (node (lf 5570256915) (lf 109961363849240) (lf 5570256915) (lf 5570256915)) (node (lf 66524279021593) (lf 1004403881100640264) (lf 66524279021593) (lf 66524279021593)) (node (lf 860261) (lf 7453376395475658784780) (lf 860261) (lf 860261)) (lf 3359055)) (node (node (lf 14698111115) (lf 113254932512808) (lf 14698111115) (lf 14698111115)) (node (lf 1564855) (lf 1004400584847409194) (lf 1564855) (lf 1564855)) (node (lf 7852679219) (lf 828760194950823986) (lf 7852679219) (lf 7852679219)) (lf 963877532305375248))) (node (node (node (lf 1335435) (lf 981891933230809140) (lf 1335435) (lf 1335435)) (node (lf 1035923583015338118) (lf 15033401388) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1071978770998018190) (lf 108864469794886) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2105595) (lf 111056580591684) (lf 2105595) (lf 2105595))) (node (node (lf 81000833945388945089052676) (lf 15033983100) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4094107701) (lf 123159127375936) (lf 4094107701) (lf 4094107701)) (node (lf 123709890977949) (lf 6272640659568023879692) (lf 123709890977949) (lf 123709890977949)) (lf 3162407)) (node (node (lf 1482899) (lf 85766202261532) (lf 1482899) (lf 1482899)) (node (lf 103916399648939) (lf 860278797688422412) (lf 103916399648939) (lf 103916399648939)) (node (lf 1108016365720617126) (lf 6936741474914936373286) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3277149)) (node (node (lf 12684894365) (lf 102262903357480) (lf 12684894365) (lf 12684894365)) (node (lf 11953940561512599404548) (lf 1099000916034355242) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13724936101522781798452) (lf 1098976173398753330) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 123158389784600))) (node (node (node (lf 2617319431) (lf 107214866481210) (lf 2617319431) (lf 2617319431)) (node (lf 10994736874783114616842) (lf 109963242897460) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 16309248211) (lf 122609640210514) (lf 16309248211) (lf 16309248211)) (lf 8658067569)) (node (node (lf 1171471) (lf 123154966511632) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407757334) (lf 117661166960726) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 140752589668572) (lf 8117333081340843999244) (lf 140752589668572) (lf 140752589668572)) (lf 3277107)) (node (node (lf 10268893319) (lf 1080949679992438812) (lf 10268893319) (lf 10268893319)) (node (lf 35738222026805) (lf 105012756414476) (lf 35738222026805) (lf 35738222026805)) (node (lf 16846250187) (lf 846767996390572070) (lf 16846250187) (lf 16846250187)) (lf 3539313)) (node (node (lf 1564833) (lf 123159664312360) (lf 1564833) (lf 1564833)) (node (lf 8486430125394151096454) (lf 1099000916571226162) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16712130743) (lf 101162049634360) (lf 16712130743) (lf 16712130743)) (lf 981874339434151964))) (node (node (node (lf 9740061028098951421956) (lf 131952334995520) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 11142328850567594819598) (lf 1008926175378751540) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 135804116066455) (lf 630578720528236552) (lf 135804116066455) (lf 135804116066455)) (lf 3326211)) (node (node (lf 44531361882121) (lf 83571205537816) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339772813337) (lf 1117015867252473942) (lf 31339772813337) (lf 31339772813337)) (node (lf 1876163) (lf 7305757406889440149516) (lf 1876163) (lf 1876163)) (lf 3506497)) (node (node (lf 101715094462601) (lf 85770228989980) (lf 101715094462601) (lf 101715094462601)) (node (lf 68723570810925) (lf 105014501081126) (lf 68723570810925) (lf 68723570810925)) (node (lf 16175194343) (lf 846770192997908522) (lf 16175194343) (lf 16175194343)) (lf 3506557)) (node (node (lf 4362346521) (lf 98960341893164) (lf 4362346521) (lf 4362346521)) (node (lf 113813212455051) (lf 105015977476156) (lf 113813212455051) (lf 113813212455051)) (node (lf 113643749955258445145505848) (lf 1098979471933505592) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 136347495456808)))) (node (node (node (node (lf 155659) (lf 95668450885678) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 117661166649388) (lf 1368103) (lf 1368103)) (node (lf 12249052440094493458444) (lf 122609640030276) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1130536563082215610) (lf 103359999246396) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 13624254603) (lf 963883583041880142) (lf 13624254603) (lf 13624254603)) (node (lf 133602945179827) (lf 1116994970222854202) (lf 133602945179827) (lf 133602945179827)) (node (lf 8191345281055680184474) (lf 7305757404690416893960) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3490077)) (node (node (lf 1466515) (lf 981894680130830360) (lf 1466515) (lf 1466515)) (node (lf 136901614280857) (lf 122604673859592) (lf 136901614280857) (lf 136901614280857)) (node (lf 2007269) (lf 909804096448970764) (lf 2007269) (lf 2007269)) (lf 3244369)) (node (node (lf 51131384569869) (lf 819754091852234792) (lf 51131384569869) (lf 51131384569869)) (node (lf 96718788228421268288241696) (lf 1004406082405629994) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443662515) (lf 7748479285549995622450) (lf 16443662515) (lf 16443662515)) (lf 107212048400400))) (node (node (node (lf 7158066364012550996100) (lf 107214464319540) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2751782921) (lf 1008906383766503470) (lf 2751782921) (lf 2751782921)) (node (lf 62127843434513) (lf 1004418179181199434) (lf 62127843434513) (lf 62127843434513)) (node (lf 2105535) (lf 120952453726276) (lf 2105535) (lf 2105535))) (node (node (lf 81000834017453136398098436) (lf 702640709391581200) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 103916265447603) (lf 131949717749824) (lf 103916265447603) (lf 103916265447603)) (node (lf 15101304989) (lf 747674508521160716) (lf 15101304989) (lf 15101304989)) (lf 3244331)) (node (node (lf 12147957893) (lf 1116978477548240924) (lf 12147957893) (lf 12147957893)) (node (lf 138001394393259) (lf 860285394758287372) (lf 138001394393259) (lf 138001394393259)) (node (lf 13282196226605860044900) (lf 6936777503711955402790) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3195235)) (node (node (lf 14832345229) (lf 8322023464) (lf 14832345229) (lf 14832345229)) (node (lf 47834057990151) (lf 1004406082942500914) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443662517) (lf 846777890384609336) (lf 16443662517) (lf 16443662517)) (lf 89620667007004))) (node (node (node (lf 10134560903) (lf 123157785894970) (lf 10134560903) (lf 10134560903)) (node (lf 837765199679471754) (lf 98964368523316) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 2007251) (lf 14966128728) (lf 2007251) (lf 2007251)) (lf 8657969217)) (node (node (lf 9731956875) (lf 1117002668415320080) (lf 9731956875) (lf 9731956875)) (node (lf 101717107859607) (lf 131956429357168) (lf 101717107859607) (lf 101717107859607)) (node (lf 140752589668512) (lf 7748434228663000907788) (lf 140752589668512) (lf 140752589668512)) (lf 3424567)) (node (node (lf 14429642899) (lf 9150395794262824747036) (lf 14429642899) (lf 14429642899)) (node (lf 33539064504365) (lf 105012756545548) (lf 33539064504365) (lf 33539064504365)) (node (lf 16175112397) (lf 91266445082662) (lf 16175112397) (lf 16175112397)) (lf 3309941)) (node (node (lf 1564827) (lf 15033401384) (lf 1564827) (lf 1564827)) (node (lf 13490503816) (lf 122607895085112) (lf 13490503816) (lf 13490503816)) (node (lf 16577781943) (lf 909828285167910968) (lf 16577781943) (lf 16577781943)) (lf 1116999920441557020))) (node (node (node (lf 110510650499205) (lf 13087244352) (lf 110510650499205) (lf 110510650499205)) (node (lf 11745419407) (lf 1117015864970772532) (lf 11745419407) (lf 11745419407)) (node (lf 1108007568553853078) (lf 6789149491433807593480) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3293449)) (node (node (lf 10035389081661512712200) (lf 109961363685400) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 31339772715033) (lf 122606687084582) (lf 31339772715033) (lf 31339772715033)) (node (lf 1892547) (lf 846753701665669132) (lf 1892547) (lf 1892547)) (lf 3195205)) (node (node (lf 828750302635278472) (lf 1117002669220626460) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 103916332548252) (lf 1004413778718703654) (lf 103916332548252) (lf 103916332548252)) (node (lf 16040943791) (lf 846770194340085802) (lf 16040943791) (lf 16040943791)) (lf 3408255)) (node (node (lf 15100813469) (lf 98964368425004) (lf 15100813469) (lf 15100813469)) (node (lf 8634058124478226456770) (lf 1004413780195098684) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1153058410315284664) (lf 909830483788464188) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 98960543219756)))) (node (node (node (node (lf 1204357) (lf 981880387217866798) (lf 1204357) (lf 1204357)) (node (lf 56628540203047) (lf 13422788652) (lf 56628540203047) (lf 56628540203047)) (node (lf 120960038027404) (lf 14966128708) (lf 120960038027404) (lf 120960038027404)) (node (lf 14020102025499227422780) (lf 945859282820808764) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 13624369291) (lf 1080981571400237142) (lf 13624369291) (lf 13624369291)) (node (lf 8929061901273753084066) (lf 1116994970491748410) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1810525) (lf 846751503716155400) (lf 1810525) (lf 1810525)) (lf 3490079)) (node (node (lf 12013756563) (lf 1008918476918194200) (lf 12013756563) (lf 12013756563)) (node (lf 1116994424628740248) (lf 1004413776705437704) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 7047274567) (lf 76971720179724) (lf 7047274567) (lf 7047274567)) (lf 3293523)) (node (node (lf 10478164998020239958028) (lf 1116991671687872552) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 581699) (lf 1004413778987139114) (lf 581699) (lf 581699)) (node (lf 16846315699) (lf 891810587452407858) (lf 16846315699) (lf 16846315699)) (lf 878301993096364056))) (node (node (node (lf 4630585349) (lf 981884785264377910) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241161) (lf 6863008549512073887796) (lf 57727112241161) (lf 57727112241161)) (node (lf 1728595) (lf 122609103339594) (lf 1728595) (lf 1728595)) (node (lf 2023663) (lf 111056580640842) (lf 2023663) (lf 2023663))) (node (node (lf 112709673787525) (lf 109960826781712) (lf 112709673787525) (lf 112709673787525)) (node (lf 12685090997) (lf 981896882375311436) (lf 12685090997) (lf 12685090997)) (node (lf 1826911) (lf 747674509863337996) (lf 1826911) (lf 1826911)) (lf 3391789)) (node (node (lf 1286277) (lf 819740897712635932) (lf 1286277) (lf 1286277)) (node (lf 138001260109979) (lf 860290892316508172) (lf 138001260109979) (lf 138001260109979)) (node (lf 13282196226605860028456) (lf 828753595465138214) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3178857)) (node (node (lf 270363) (lf 119860189937704) (lf 270363) (lf 270363)) (node (lf 127007486189767) (lf 1004413779524010034) (lf 127007486189767) (lf 127007486189767)) (node (lf 1117027414004498612) (lf 846777891995222072) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 878301993364799516))) (node (node (node (lf 13355835527) (lf 112163272884288) (lf 13355835527) (lf 13355835527)) (node (lf 8633913991695749628042) (lf 1008918478797242420) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 48934106587159) (lf 1099000919389798492) (lf 48934106587159) (lf 48934106587159)) (lf 141303889133792)) (node (node (lf 11745222795) (lf 1008892088638734360) (lf 11745222795) (lf 11745222795)) (node (lf 7010591510958326464662) (lf 1008923977966075980) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 942183) (lf 828739301813977100) (lf 942183) (lf 942183)) (lf 3440955)) (node (node (lf 7896026202252887867526) (lf 1008908581581832220) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 68723570860061) (lf 860280998456541222) (lf 68723570860061) (lf 68723570860061)) (node (lf 16108044492) (lf 6789203553321033809962) (lf 16108044492) (lf 16108044492)) (lf 3424633)) (node (node (lf 1564815) (lf 819750793317302316) (lf 1564815) (lf 1564815)) (node (lf 1646728) (lf 105015709204536) (lf 1646728) (lf 1646728)) (node (lf 70926621122665) (lf 101160975990840) (lf 70926621122665) (lf 70926621122665)) (lf 100066497314856))) (node (node (node (lf 7379382255801213173892) (lf 117661167542358) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1425552) (lf 109963377115190) (lf 1425552) (lf 1425552)) (node (lf 51133398278219) (lf 8117315064743311228936) (lf 51133398278219) (lf 51133398278219)) (lf 3293453)) (node (node (lf 88520417976457) (lf 6715425574329711493144) (lf 88520417976457) (lf 88520417976457)) (node (lf 35737953542169) (lf 1004379691844468744) (lf 35737953542169) (lf 35737953542169)) (node (lf 1925283) (lf 891789696731480076) (lf 1925283) (lf 1925283)) (lf 3342661)) (node (node (lf 6107389979) (lf 123155772309532) (lf 6107389979) (lf 6107389979)) (node (lf 103916332548252) (lf 122606687289382) (lf 103916332548252) (lf 103916332548252)) (node (lf 1974385) (lf 93465468338218) (lf 1974385) (lf 1974385)) (lf 878287698908119056)) (node (node (lf 1008894837687255184) (lf 123157516566572) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 8634058124478159274122) (lf 122608163684412) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140754200461496) (lf 103361072889916) (lf 140754200461496) (lf 140754200461496)) (lf 13086752812)))) (node (node (node (node (lf 1204359) (lf 107214463828020) (lf 1204359) (lf 1204359)) (node (lf 100617059360903) (lf 123159127375916) (lf 100617059360903) (lf 100617059360903)) (node (lf 113813078204559) (lf 122608834707526) (lf 113813078204559) (lf 113813078204559)) (node (lf 1007735) (lf 9003002003250161090620) (lf 1007735) (lf 1007735))) (node (node (lf 24740957921293) (lf 123159933640794) (lf 24740957921293) (lf 24740957921293)) (node (lf 1482805) (lf 15034024000) (lf 1482805) (lf 1482805)) (node (lf 68725718491165) (lf 945830694444744712) (lf 68725718491165) (lf 68725718491165)) (lf 3227941)) (node (node (lf 12147957907) (lf 1117015863091724312) (lf 12147957907) (lf 12147957907)) (node (lf 33539064487979) (lf 1004423672310235144) (lf 33539064487979) (lf 33539064487979)) (node (lf 16040911015) (lf 945832894541742092) (lf 16040911015) (lf 16040911015)) (lf 3359067)) (node (node (lf 103914386186381) (lf 109963377033256) (lf 103914386186381) (lf 103914386186381)) (node (lf 1663171) (lf 122606955724842) (lf 1663171) (lf 1663171)) (node (lf 68727597867061) (lf 9002920932959310135346) (lf 68727597867061) (lf 68727597867061)) (lf 918841536568459288))) (node (node (node (lf 9463472261) (lf 1116999922186387510) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 837768491032854580) (lf 1400875) (lf 1400875)) (node (lf 12470404365078690807826) (lf 12818645072) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 1958079) (lf 134148203937872) (lf 1958079) (lf 1958079))) (node (node (lf 918813498284261508) (lf 109960826814480) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1098981675520925874) (lf 963883583377424462) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1843423) (lf 7305676342096147333132) (lf 1843423) (lf 1843423)) (lf 3457327)) (node (node (lf 3691192343) (lf 927827290380140572) (lf 3691192343) (lf 3691192343)) (node (lf 9224227824150620029082) (lf 909832137485139980) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2056427) (lf 9002839861568947552294) (lf 2056427) (lf 2056427)) (lf 3342697)) (node (node (lf 86441664369572614215221262) (lf 13422788648) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127008023109831) (lf 1004423675128807474) (lf 127008023109831) (lf 127008023109831)) (node (lf 7986667575) (lf 101160439021624) (lf 7986667575) (lf 7986667575)) (lf 109964250284060))) (node (node (node (lf 1122313) (lf 119857706909760) (lf 1122313) (lf 1122313)) (node (lf 4094009357) (lf 1008919578308886580) (lf 4094009357) (lf 4094009357)) (node (lf 103367511432038939215151126) (lf 6272523563778688778248) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3252619)) (node (node (lf 13892968591) (lf 83567179005976) (lf 13892968591) (lf 13892968591)) (node (lf 9076653868811560468630) (lf 1117015866715603022) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 13060808272824844976194) (lf 8117396131735627300876) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3375425)) (node (node (lf 10330573028833030774806) (lf 109961632284700) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 35738221912093) (lf 860288695038050342) (lf 35738221912093) (lf 35738221912093)) (node (lf 7584211023) (lf 828755794488393770) (lf 7584211023) (lf 7584211023)) (lf 3219847)) (node (node (lf 2214830105) (lf 918829986595848236) (lf 2214830105) (lf 2214830105)) (node (lf 99739700883462732043010058) (lf 105015709335608) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66528305946681) (lf 945857082723811384) (lf 66528305946681) (lf 66528305946681)) (lf 117658683621416))) (node (node (node (lf 900803498022609028) (lf 136352865214584) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1966224) (lf 981894682144096310) (lf 1966224) (lf 1966224)) (node (lf 138003542139091) (lf 765686710423339016) (lf 138003542139091) (lf 138003542139091)) (lf 3490065)) (node (node (lf 720655664502898824) (lf 1008905282778464280) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 66524279119897) (lf 1004396184519131144) (lf 66524279119897) (lf 66524279119897)) (node (lf 8929278100447367282850) (lf 76971720081420) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3260747)) (node (node (lf 14698127515) (lf 102258474057768) (lf 14698127515) (lf 14698127515)) (node (lf 516155) (lf 122606687420454) (lf 516155) (lf 516155)) (node (lf 2105585) (lf 7305739413381651562546) (lf 2105585) (lf 2105585)) (lf 89619861864464)) (node (node (lf 3557138473) (lf 102262903357484) (lf 3557138473) (lf 3557138473)) (node (lf 44535388921869) (lf 1099000917242314812) (lf 44535388921869) (lf 44535388921869)) (node (lf 8389615707) (lf 891816087292264508) (lf 8389615707) (lf 8389615707)) (lf 119857706909740))))) (node (node (node (node (node (lf 90117) (lf 13087244332) (lf 90117) (lf 90117)) (node (lf 1315106069726691332) (lf 8322023468) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 44535388872717) (lf 12818448452) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846250203) (lf 8117477222917199183932) (lf 16846250203) (lf 16846250203))) (node (node (lf 9597722763) (lf 1080976073842098252) (lf 9597722763) (lf 9597722763)) (node (lf 11289920813158069854226) (lf 109963645550650) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 120410684874907) (lf 8117396129536604045320) (lf 120410684874907) (lf 120410684874907)) (lf 3375389)) (node (node (lf 5570453523) (lf 123155503382552) (lf 5570453523) (lf 5570453523)) (node (lf 101717107974297) (lf 860290892048072712) (lf 101717107974297) (lf 101717107974297)) (node (lf 7852564549) (lf 7748524300655548481548) (lf 7852564549) (lf 7852564549)) (lf 3457359)) (node (node (lf 14698373275) (lf 15032746024) (lf 14698373275) (lf 14698373275)) (node (lf 1564847) (lf 860288695306485802) (lf 1564847) (lf 1564847)) (node (lf 7718199347) (lf 9002839868166017318962) (lf 7718199347) (lf 7718199347)) (lf 123156242235408))) (node (node (node (lf 1597579) (lf 123157383241780) (lf 1597579) (lf 1597579)) (node (lf 1035927981061849222) (lf 6715425586424339398702) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8781650092016033906830) (lf 122608834904134) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2105591) (lf 990902974870536260) (lf 2105591) (lf 2105591))) (node (node (lf 81000834017446539126980612) (lf 136352529088632) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7852204085) (lf 131956428636224) (lf 7852204085) (lf 7852204085)) (node (lf 14832853197) (lf 6567788564747913576460) (lf 14832853197) (lf 14832853197)) (lf 3211559)) (node (node (lf 10537345157) (lf 109961632088092) (lf 10537345157) (lf 10537345157)) (node (lf 103916399648923) (lf 1004393985764278284) (lf 103916399648923) (lf 103916399648923)) (node (lf 62129454243881) (lf 765703201487142950) (lf 62129454243881) (lf 62129454243881)) (lf 3318163)) (node (node (lf 14832378013) (lf 13422297128) (lf 14832378013) (lf 14832378013)) (node (lf 1459221259480481796) (lf 860288695843356722) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13724936103172250566708) (lf 846777889579302968) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 1116999920173121560))) (node (node (node (lf 4764803079) (lf 927843788759089210) (lf 4764803079) (lf 4764803079)) (node (lf 10994736881380184383498) (lf 918833285130879028) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 8929206034056095482002) (lf 1099000918718709842) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 8658067521)) (node (node (lf 3154255887) (lf 918844284810657808) (lf 3154255887) (lf 3154255887)) (node (lf 101717107957927) (lf 123159933681754) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709958095008) (lf 765688909446594572) (lf 123709958095008) (lf 123709958095008)) (lf 3391797)) (node (node (lf 12282175639) (lf 1116978477548273692) (lf 12282175639) (lf 12282175639)) (node (lf 35738222026797) (lf 122604942458892) (lf 35738222026797) (lf 35738222026797)) (node (lf 16846250155) (lf 9002857875967457067046) (lf 16846250155) (lf 16846250155)) (lf 3178869)) (node (node (lf 1826977) (lf 1117010363385823272) (lf 1826977) (lf 1826977)) (node (lf 8486466154191170060422) (lf 860290895269298232) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577880279) (lf 1098979471933341752) (lf 16577880279) (lf 16577880279)) (lf 123156242333724))) (node (node (node (lf 84122371432583) (lf 131954482479168) (lf 84122371432583) (lf 84122371432583)) (node (lf 11745452199) (lf 9150566944242804670516) (lf 11745452199) (lf 11745452199)) (node (lf 1108007568553951430) (lf 8117197971152999383048) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3383707)) (node (node (lf 10035172900632860393480) (lf 810731499300421656) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 35737953558569) (lf 123159664623702) (lf 35737953558569) (lf 35737953558569)) (node (lf 1876131) (lf 7453331359479384997900) (lf 1876131) (lf 1876131)) (lf 3522881)) (node (node (lf 10805780617) (lf 918844285615964188) (lf 10805780617) (lf 10805780617)) (node (lf 68723570810909) (lf 122606687125542) (lf 68723570810909) (lf 68723570810909)) (node (lf 16175194319) (lf 7305757423382114566186) (lf 16175194319) (lf 16175194319)) (lf 3539325)) (node (node (lf 4362346513) (lf 109963242799148) (lf 4362346513) (lf 4362346513)) (node (lf 120410282221707) (lf 122608163520572) (lf 120410282221707) (lf 120410282221707)) (node (lf 136905775554745) (lf 990893080071340088) (lf 136905775554745) (lf 136905775554745)) (lf 10939760680)))) (node (node (node (node (lf 9518817189505810874372) (lf 107214061174830) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 30239724216359) (lf 119860189937708) (lf 30239724216359) (lf 30239724216359)) (node (lf 14832738507) (lf 14965997636) (lf 14832738507) (lf 14832738507)) (node (lf 68727329235005) (lf 990895278289190972) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 11476787339) (lf 123159128334414) (lf 11476787339) (lf 11476787339)) (node (lf 102816619585683) (lf 102262903406650) (lf 102816619585683) (lf 102816619585683)) (node (lf 9224371956933029675162) (lf 7453331357280361742344) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3522845)) (node (node (lf 1728659) (lf 123158725328920) (lf 1728659) (lf 1728659)) (node (lf 101717040857240) (lf 891817738707189768) (lf 101717040857240) (lf 101717040857240)) (node (lf 1892455) (lf 8117477196528920117260) (lf 1892455) (lf 1892455)) (lf 3342673)) (node (node (lf 10478164998020239958042) (lf 98960341893160) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 11806492703664705601568) (lf 105014769516586) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16577880275) (lf 8117414167024857743410) (lf 16577880275) (lf 16577880275)) (lf 878287699444989976))) (node (node (node (lf 1089541) (lf 107214598045750) (lf 1089541) (lf 1089541)) (node (lf 7046766631) (lf 1116988373153087534) (lf 7046766631) (lf 7046766631)) (node (lf 62127843418129) (lf 122609103208522) (lf 62127843418129) (lf 62127843418129)) (node (lf 2056439) (lf 6979977284) (lf 2056439) (lf 2056439))) (node (node (lf 86321394720907) (lf 702640709660016656) (lf 86321394720907) (lf 86321394720907)) (node (lf 12416622771) (lf 136347764326464) (lf 12416622771) (lf 12416622771)) (node (lf 123709890863261) (lf 7453232280287582666764) (lf 123709890863261) (lf 123709890863261)) (lf 3309867)) (node (node (lf 1253509) (lf 85770228793372) (lf 1253509) (lf 1253509)) (node (lf 138001394393243) (lf 1004400582834143244) (lf 138001394393243) (lf 138001394393243)) (node (lf 13282160193960349040680) (lf 7748434242956652068902) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3260771)) (node (node (lf 14832607389) (lf 112163608428584) (lf 14832607389) (lf 14832607389)) (node (lf 12027736546106338197510) (lf 105015306387506) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16712114405) (lf 7748479288848530505784) (lf 16712114405) (lf 16712114405)) (lf 783715955829489692))) (node (node (node (lf 11208302727) (lf 123158390063162) (lf 11208302727) (lf 11208302727)) (node (lf 1053944579064422562) (lf 123158725558324) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 2007261) (lf 134153237332056) (lf 2007261) (lf 2007261)) (lf 17249018097)) (node (node (lf 9731956871) (lf 1117015862554853392) (lf 9731956871) (lf 9731956871)) (node (lf 135802102669479) (lf 136354475868280) (lf 135802102669479) (lf 135802102669479)) (node (lf 843877) (lf 801717706465624076) (lf 843877) (lf 843877)) (lf 3506487)) (node (node (lf 12282159239) (lf 810733703155580956) (lf 12282159239) (lf 12282159239)) (node (lf 68723570860085) (lf 122604942589964) (lf 68723570860085) (lf 68723570860085)) (node (lf 131957100675276) (lf 91266445148198) (lf 131957100675276) (lf 131957100675276)) (lf 3342709)) (node (node (lf 1826971) (lf 1117024657037197352) (lf 1826971) (lf 1826971)) (node (lf 13490503816) (lf 1004411580903374904) (lf 13490503816) (lf 13490503816)) (node (lf 16577650871) (lf 909828285704781880) (lf 16577650871) (lf 16577650871)) (lf 89620667662364))) (node (node (node (lf 110511187370117) (lf 112163609403468) (lf 110511187370117) (lf 110511187370117)) (node (lf 16040452263) (lf 123157382922292) (lf 16040452263) (lf 16040452263)) (node (lf 9076798001593970114710) (lf 6936723444023752441864) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326217)) (node (node (lf 79724190736521) (lf 918817891967926296) (lf 79724190736521) (lf 79724190736521)) (node (lf 66524279136297) (lf 122608163479612) (lf 66524279136297) (lf 66524279136297)) (node (lf 1892515) (lf 8117414146134136815628) (lf 1892515) (lf 1892515)) (lf 3227973)) (node (node (lf 1269787) (lf 109961632776220) (lf 1269787) (lf 1269787)) (node (lf 12685099188) (lf 105014501179430) (lf 12685099188) (lf 12685099188)) (node (lf 16040911055) (lf 8117414162626811232298) (lf 16040911055) (lf 16040911055)) (lf 3506559)) (node (node (lf 10805780625) (lf 837769590141796396) (lf 10805780625) (lf 10805780625)) (node (lf 8043708269824413548682) (lf 122608163618876) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1153058410315284664) (lf 103359462277180) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 107214463729708)))) (node (node (node (node (lf 1335429) (lf 123156980588590) (lf 1335429) (lf 1335429)) (node (lf 10847144912193109426215) (lf 963882476215304236) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 1695823) (lf 134153237332036) (lf 1695823) (lf 1695823)) (node (lf 14020088513050675216444) (lf 9002956967253887303740) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 13624500363) (lf 1117010368419266646) (lf 13624500363) (lf 13624500363)) (node (lf 8929043885775664726162) (lf 112163608428608) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 68725718605901) (lf 891787498916200456) (lf 68725718605901) (lf 68725718605901)) (lf 3522847)) (node (node (lf 14161240211) (lf 1008919576429838360) (lf 14161240211) (lf 14161240211)) (node (lf 136351858475160) (lf 105012487913480) (lf 136351858475160) (lf 136351858475160)) (node (lf 7047274535) (lf 990868890010124300) (lf 7047274535) (lf 7047274535)) (lf 3359063)) (node (node (lf 10537361549) (lf 98964368425000) (lf 10537361549) (lf 10537361549)) (node (lf 614467) (lf 122606955659306) (lf 614467) (lf 614467)) (node (lf 16309182643) (lf 945853783786160178) (lf 16309182643) (lf 16309182643)) (lf 107212584779800))) (node (node (node (lf 106501) (lf 123157517459510) (lf 106501) (lf 106501)) (node (lf 3825541129) (lf 819754092523339828) (lf 3825541129) (lf 3825541129)) (node (lf 63228026216531) (lf 1099000918181838922) (lf 63228026216531) (lf 63228026216531)) (node (lf 2023647) (lf 990902974870585418) (lf 2023647) (lf 2023647))) (node (node (lf 112710479126669) (lf 918813493921382416) (lf 112710479126669) (lf 112710479126669)) (node (lf 134702859493557) (lf 123158994157644) (lf 134702859493557) (lf 134702859493557)) (node (lf 778331) (lf 747674510937079820) (lf 778331) (lf 778331)) (lf 3457325)) (node (node (lf 1482909) (lf 85766202294300) (lf 1482909) (lf 1482909)) (node (lf 138001260044443) (lf 105012756250636) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925227) (lf 828753596270444582) (lf 1925227) (lf 1925227)) (lf 3211625)) (node (node (lf 270351) (lf 15034023976) (lf 270351) (lf 270351)) (node (lf 113812943986823) (lf 105015306485810) (lf 113812943986823) (lf 113812943986823)) (node (lf 2023543) (lf 9002857885863061717048) (lf 2023543) (lf 2023543)) (lf 837759151358033948))) (node (node (node (lf 11208417415) (lf 113260637044800) (lf 11208417415) (lf 11208417415)) (node (lf 4094009387) (lf 9150503893848021368884) (lf 4094009387) (lf 4094009387)) (node (lf 48934106488855) (lf 134153237332072) (lf 48934106488855) (lf 48934106488855)) (lf 3162371)) (node (node (lf 13892706443) (lf 83565836828696) (lf 13892706443) (lf 13892706443)) (node (lf 9076653869361651925158) (lf 1008926176989364300) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 843843) (lf 7453313345080875483148) (lf 843843) (lf 843843)) (lf 3473723)) (node (node (lf 1253401) (lf 8855274910680699322396) (lf 1253401) (lf 1253401)) (node (lf 35738221977645) (lf 1004396186532397094) (lf 35738221977645) (lf 35738221977645)) (node (lf 15705342156) (lf 7748434245155675324458) (lf 15705342156) (lf 15705342156)) (lf 3449251)) (node (node (lf 1826959) (lf 837765192095219756) (lf 1826959) (lf 1826959)) (node (lf 1663051) (lf 101161445818424) (lf 1663051) (lf 1663051)) (node (lf 70926621122649) (lf 990893079265935416) (lf 70926621122649) (lf 70926621122649)) (lf 10939269160))) (node (node (node (lf 900799099506311300) (lf 119860190797914) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1966254) (lf 1116992771199598646) (lf 1966254) (lf 1966254)) (node (lf 104576584825608357357961242) (lf 747672311913824264) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3326221)) (node (node (lf 9731940489) (lf 810731500105793560) (lf 9731940489) (lf 9731940489)) (node (lf 66524816023605) (lf 860278797419986952) (lf 66524816023605) (lf 66524816023605)) (node (lf 1990851) (lf 909804095509397516) (lf 1990851) (lf 1990851)) (lf 3162439)) (node (node (lf 10537361555) (lf 1116978477817331740) (lf 10537361555) (lf 10537361555)) (node (lf 12685050012) (lf 990896932522786854) (lf 12685050012) (lf 12685050012)) (node (lf 1657395039200723048) (lf 945849387216158762) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 878300893047848976)) (node (node (lf 1368227) (lf 102258876825644) (lf 1368227) (lf 1368227)) (node (lf 1679437) (lf 1004423675799896124) (lf 1679437) (lf 1679437)) (node (lf 2056315) (lf 1098981670956597308) (lf 2056315) (lf 2056315)) (lf 13423370284)))) (node (node (node (node (lf 1335431) (lf 109964250480692) (lf 1335431) (lf 1335431)) (node (lf 127005875364007) (lf 123159664312364) (lf 127005875364007) (lf 127005875364007)) (node (lf 1071978770998051014) (lf 1004418178912763974) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1007727) (lf 1098981670956892220) (lf 1007727) (lf 1007727))) (node (node (lf 42333143965709) (lf 131956429316208) (lf 42333143965709) (lf 42333143965709)) (node (lf 3825639475) (lf 136352864600128) (lf 3825639475) (lf 3825639475)) (node (lf 1567303803656044572) (lf 74773770731528) (lf 1567303803656044572) (lf 1567303803656044572)) (lf 3260709)) (node (node (lf 1253523) (lf 123155503874072) (lf 1253523) (lf 1253523)) (node (lf 67624059232299) (lf 105012488110088) (lf 67624059232299) (lf 67624059232299)) (node (lf 16577781959) (lf 76972793987084) (lf 16577781959) (lf 16577781959)) (lf 3473755)) (node (node (lf 121506572230797) (lf 1116992771199516712) (lf 121506572230797) (lf 121506572230797)) (node (lf 1728707) (lf 1004423674591936554) (lf 1728707) (lf 1728707)) (node (lf 13724936103172250681444) (lf 1098976173398556722) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 963859940656201752))) (node (node (node (lf 1122437) (lf 100066497888310) (lf 1122437) (lf 1122437)) (node (lf 32438747504683) (lf 1008908583192444980) (lf 32438747504683) (lf 32438747504683)) (node (lf 12470512451469747699730) (lf 14966128720) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 9445859000902036996286) (lf 134148204068944) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 918820095555379338) (lf 123154966347792) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1499191) (lf 123159128375374) (lf 1499191) (lf 1499191)) (node (lf 1827035) (lf 765688907835981836) (lf 1827035) (lf 1827035)) (lf 3162419)) (node (node (lf 5838675991) (lf 963856087935975452) (lf 5838675991) (lf 5838675991)) (node (lf 9224227824150619963546) (lf 1004413776973873164) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925323) (lf 846767993974652966) (lf 1925323) (lf 1925323)) (lf 3285391)) (node (node (lf 1319067) (lf 123158993141800) (lf 1319067) (lf 1319067)) (node (lf 127007486173319) (lf 105015306682418) (lf 127007486173319) (lf 127007486173319)) (node (lf 16712130803) (lf 945857082321043512) (lf 16712130803) (lf 16712130803)) (lf 918841536836894748))) (node (node (node (lf 22541666230281) (lf 119859854393408) (lf 22541666230281) (lf 22541666230281)) (node (lf 1351112876580225036) (lf 9150512901047276126260) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 103367511432038939215052822) (lf 6789032397843495747592) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3285391)) (node (node (lf 1187857) (lf 109961363652632) (lf 1187857) (lf 1187857)) (node (lf 1515577) (lf 123159127752782) (lf 1515577) (lf 1515577)) (node (lf 1892581) (lf 828739304229896204) (lf 1892581) (lf 1892581)) (lf 3408193)) (node (node (lf 84628054252200188107210760) (lf 123155771818012) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 68723839311917) (lf 1004403883113906214) (lf 68723839311917) (lf 68723839311917)) (node (lf 7584210991) (lf 828755795830571050) (lf 7584210991) (lf 7584210991)) (lf 3375485)) (node (node (lf 2214830097) (lf 123156979630124) (lf 2214830097) (lf 2214830097)) (node (lf 99740291179273090748661770) (lf 122607895380024) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 70926621024345) (lf 945857083797553208) (lf 70926621024345) (lf 70926621024345)) (lf 15033720872))) (node (node (node (lf 1138699) (lf 927853686511222860) (lf 1138699) (lf 1138699)) (node (lf 1466419) (lf 123158725574710) (lf 1466419) (lf 1466419)) (node (lf 138003542139083) (lf 9002812823478508863496) (lf 138003542139083) (lf 138003542139083)) (lf 3522833)) (node (node (lf 1204243) (lf 819738699360550936) (lf 1204243) (lf 1204243)) (node (lf 35737953443865) (lf 860285394489851912) (lf 35737953443865) (lf 35737953443865)) (node (lf 1876069) (lf 990868890010025996) (lf 1876069) (lf 1876069)) (lf 3293515)) (node (node (lf 12550627475) (lf 4295327784) (lf 12550627475) (lf 12550627475)) (node (lf 516151) (lf 1098983323579875366) (lf 516151) (lf 516151)) (node (lf 1990771) (lf 828760193340211250) (lf 1990771) (lf 1990771)) (lf 107212047908880)) (node (node (lf 3020234757) (lf 13422297132) (lf 3020234757) (lf 3020234757)) (node (lf 51132458688581) (lf 108864469516356) (lf 51132458688581) (lf 51132458688581)) (node (lf 8389615675) (lf 9002902924058358759484) (lf 8389615675) (lf 8389615675)) (lf 119859854393388))))) (node (node (node (node (node (lf 155653) (lf 878300895061114926) (lf 155653) (lf 155653)) (node (lf 1315106070263562244) (lf 112163608428588) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 51132727140365) (lf 14965932100) (lf 51132727140365) (lf 51132727140365)) (node (lf 16846250171) (lf 909830485801779260) (lf 16846250171) (lf 16846250171))) (node (node (lf 10403029131) (lf 1117004870861127756) (lf 10403029131) (lf 10403029131)) (node (lf 11289920815357093109778) (lf 123157785083962) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 138003407790235) (lf 828737105206640648) (lf 138003407790235) (lf 138003407790235)) (lf 3391773)) (node (node (lf 1237139) (lf 1116976278525181976) (lf 1237139) (lf 1237139)) (node (lf 136901614297269) (lf 1004406080123928584) (lf 136901614297269) (lf 136901614297269)) (node (lf 958565) (lf 909804095912099852) (lf 958565) (lf 958565)) (lf 3490127)) (node (node (lf 8043618171440365453450) (lf 136347495268392) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11806208975238779568160) (lf 1004403883382341674) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16577896691) (lf 7453331380370105925682) (lf 16577896691) (lf 16577896691)) (lf 123158389719056))) (node (node (node (lf 1335443) (lf 123158390014004) (lf 1335443) (lf 1335443)) (node (lf 8486322024707295297670) (lf 1008905284254859310) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62127843434573) (lf 1099000917913403462) (lf 62127843434573) (lf 62127843434573)) (node (lf 2105583) (lf 111057654333508) (lf 2105583) (lf 2105583))) (node (node (lf 81000834017453136398098442) (lf 900803498021683216) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 7852236853) (lf 136354475212864) (lf 7852236853) (lf 7852236853)) (node (lf 14832853149) (lf 6789149493632830849036) (lf 14832853149) (lf 14832853149)) (lf 3309863)) (node (node (lf 12147990681) (lf 918820090991149084) (lf 12147990681) (lf 12147990681)) (node (lf 138001394393267) (lf 860280996711710732) (lf 138001394393267) (lf 138001394393267)) (node (lf 66527500754985) (lf 765703203097755686) (lf 66527500754985) (lf 66527500754985)) (lf 3514795)) (node (node (lf 103914654638221) (lf 15032909864) (lf 103914654638221) (lf 103914654638221)) (node (lf 11953940561512599404548) (lf 1004403883919212594) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16712114419) (lf 7305757431078695960632) (lf 16712114419) (lf 16712114419)) (lf 107212585271320))) (node (node (node (lf 4765048839) (lf 963877535123947578) (lf 4765048839) (lf 4765048839)) (node (lf 10994736881380318601226) (lf 123157382430772) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 16443482323) (lf 122610311200856) (lf 16443482323) (lf 16443482323)) (lf 8658034801)) (node (node (lf 5301739535) (lf 963880281084444688) (lf 5301739535) (lf 5301739535)) (node (lf 101717107957911) (lf 1117012567778066522) (lf 101717107957911) (lf 101717107957911)) (node (lf 1153045214564941984) (lf 6789203536828359393292) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3424565)) (node (node (lf 14429659287) (lf 85770228826140) (lf 14429659287) (lf 14429659287)) (node (lf 35738222026781) (lf 990896930777956364) (lf 35738222026781) (lf 35738222026781)) (node (lf 15772246187) (lf 91265371242534) (lf 15772246187) (lf 15772246187)) (lf 3195253)) (node (node (lf 1269911) (lf 1117012562409111592) (lf 1269911) (lf 1269911)) (node (lf 8486466157489704943750) (lf 1004406083345154104) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577880247) (lf 891813887195267128) (lf 16577880247) (lf 16577880247)) (lf 123158389817372))) (node (node (node (lf 110510650499207) (lf 136352529055808) (lf 110510650499207) (lf 110510650499207)) (node (lf 11745452175) (lf 981883683135504436) (lf 11745452175) (lf 11745452175)) (node (lf 999917328870719638) (lf 630578721601978376) (lf 999917328870719638) (lf 999917328870719638)) (lf 3178761)) (node (node (lf 10035389081661512728588) (lf 819738698689380376) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 35737953558553) (lf 1117015867520909402) (lf 35737953558553) (lf 35737953558553)) (node (lf 1925351) (lf 846753701128798220) (lf 1925351) (lf 1925351)) (lf 3547567)) (node (node (lf 12416393353) (lf 981894680399265820) (lf 12416393353) (lf 12416393353)) (node (lf 68723570745373) (lf 1004411579695415334) (lf 68723570745373) (lf 68723570745373)) (node (lf 16175194287) (lf 7453331375972059414570) (lf 16175194287) (lf 16175194287)) (lf 3359103)) (node (node (lf 10805813401) (lf 123157382332460) (lf 10805813401) (lf 10805813401)) (node (lf 120410416439435) (lf 891817742196850748) (lf 120410416439435) (lf 120410416439435)) (node (lf 141303956283577) (lf 1098979471933636664) (lf 141303956283577) (lf 141303956283577)) (lf 13087244328)))) (node (node (node (node (lf 1106053) (lf 918841538044854318) (lf 1106053) (lf 1106053)) (node (lf 25841275035655) (lf 15034023980) (lf 25841275035655) (lf 25841275035655)) (node (lf 13758980237) (lf 122610311200836) (lf 13758980237) (lf 13758980237)) (node (lf 14020102025499227619388) (lf 103361072988220) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 13624270987) (lf 981902379597906006) (lf 13624270987) (lf 13624270987)) (node (lf 133603213631667) (lf 109963646042170) (lf 133603213631667) (lf 133603213631667)) (node (lf 9224371956933029609626) (lf 846751502105542664) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3359007)) (node (node (lf 12013723795) (lf 1117002668952191000) (lf 12013723795) (lf 12013723795)) (node (lf 136351858475188) (lf 1004411577682149384) (lf 136351858475188) (lf 136351858475188)) (node (lf 7449944167) (lf 909804097522712588) (lf 7449944167) (lf 7449944167)) (lf 3162451)) (node (node (lf 85837127663781805736280076) (lf 109963242799144) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11806492703664705568800) (lf 122606955561002) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577880243) (lf 846774593460338738) (lf 16577880243) (lf 16577880243)) (lf 89620398538776))) (node (node (node (lf 872488965) (lf 918841538581725238) (lf 872488965) (lf 872488965)) (node (lf 31338833174537) (lf 918844286823923758) (lf 31338833174537) (lf 31338833174537)) (node (lf 12396716465226540220432) (lf 1004423676739420234) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2056431) (lf 6980042820) (lf 2056431) (lf 2056431))) (node (node (lf 112709673787531) (lf 900805697044971536) (lf 112709673787531) (lf 112709673787531)) (node (lf 12685058227) (lf 927853686846767180) (lf 12685058227) (lf 12685058227)) (node (lf 14832738461) (lf 747674509326467084) (lf 14832738461) (lf 14832738461)) (lf 3326251)) (node (node (lf 1482905) (lf 783712100156801052) (lf 1482905) (lf 1482905)) (node (lf 102816351084699) (lf 860288693293219852) (lf 102816351084699) (lf 102816351084699)) (node (lf 13282196222757368004648) (lf 9002812839971183280166) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3309923)) (node (node (lf 121508719730829) (lf 113263120072744) (lf 121508719730829) (lf 121508719730829)) (node (lf 12027736550504384708614) (lf 122607492431922) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136905641205941) (lf 846777890921480248) (lf 136905641205941) (lf 136905641205941)) (lf 878300893853155356))) (node (node (node (lf 13355786375) (lf 102265521143866) (lf 13355786375) (lf 13355786375)) (node (lf 1053937981793255562) (lf 109963243388980) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16376365266) (lf 134155384815704) (lf 16376365266) (lf 16376365266)) (lf 17249018081)) (node (node (lf 11745239183) (lf 702645107706527768) (lf 11745239183) (lf 11745239183)) (node (lf 100617327796375) (lf 15034024060) (lf 100617327796375) (lf 100617327796375)) (node (lf 876645) (lf 9002812825677532119052) (lf 876645) (lf 876645)) (lf 3359035)) (node (node (lf 14429642887) (lf 837755296893321244) (lf 14429642887) (lf 14429642887)) (node (lf 33539064438813) (lf 1098983321835044876) (lf 33539064438813) (lf 33539064438813)) (node (lf 16108044516) (lf 990883184466690086) (lf 16108044516) (lf 16108044516)) (lf 3252619)) (node (node (lf 1237135) (lf 136347764326440) (lf 1237135) (lf 1237135)) (node (lf 13490503816) (lf 1004413779926663224) (lf 13490503816) (lf 13490503816)) (node (lf 9150697582724241866934) (lf 909828286778523704) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 10939105320))) (node (node (node (lf 110511187435657) (lf 113263121031246) (lf 110511187435657) (lf 110511187435657)) (node (lf 8781505959233624260750) (lf 9150666023434607001652) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 66526426882073) (lf 747672310303211528) (lf 66526426882073) (lf 66526426882073)) (lf 3178765)) (node (node (lf 9731956877) (lf 123155503218712) (lf 9731956877) (lf 9731956877)) (node (lf 66524279136281) (lf 12818571332) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990891) (lf 846753702739410956) (lf 1990891) (lf 1990891)) (lf 3260741)) (node (node (lf 3959660571) (lf 1008918477186629660) (lf 3959660571) (lf 3959660571)) (node (lf 103916332548252) (lf 945860936248999974) (lf 103916332548252) (lf 103916332548252)) (node (lf 16040911023) (lf 846770195413827626) (lf 16040911023) (lf 16040911023)) (lf 3539327)) (node (node (lf 15100813465) (lf 100059853537324) (lf 15100813465) (lf 15100813465)) (node (lf 8634004080183119200394) (lf 1004418178241675324) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136905708437688) (lf 945859281344299068) (lf 136905708437688) (lf 136905708437688)) (lf 102265520603180)))) (node (node (node (node (lf 1597573) (lf 123158389964846) (lf 1597573) (lf 1597573)) (node (lf 10847144907794660253702) (lf 123158993141804) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 44535523139655) (lf 134155384815684) (lf 44535523139655) (lf 44535523139655)) (node (lf 14020102025498824769596) (lf 103361073053756) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 7453250302387237781643) (lf 117660831416406) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8929061900174174208146) (lf 117661166649408) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 51133398229021) (lf 74772696924168) (lf 51133398229021) (lf 51133398229021)) (lf 3178789)) (node (node (lf 14161436819) (lf 1008923974476415000) (lf 14161436819) (lf 14161436819)) (node (lf 136351858458776) (lf 1004418174752014344) (lf 136351858458776) (lf 136351858458776)) (node (lf 6912794663) (lf 76972793921548) (lf 6912794663) (lf 6912794663)) (lf 3424599)) (node (node (lf 12684861595) (lf 837769590141796392) (lf 12684861595) (lf 12684861595)) (node (lf 680003) (lf 1004418177033715754) (lf 680003) (lf 680003)) (node (lf 2007157) (lf 1098976173398458418) (lf 2007157) (lf 2007157)) (lf 109964250251288))) (node (node (node (lf 4630618117) (lf 123158390030390) (lf 4630618117) (lf 4630618117)) (node (lf 7046897705) (lf 900819993112264756) (lf 7046897705) (lf 7046897705)) (node (lf 50033618214931) (lf 14965997648) (lf 50033618214931) (lf 50033618214931)) (node (lf 2023615) (lf 111057654382666) (lf 2023615) (lf 2023615))) (node (node (lf 702640716170477700) (lf 123154966315024) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16443187381) (lf 1117004871196672076) (lf 16443187381) (lf 16443187381)) (node (lf 778327) (lf 6936741460621285212172) (lf 778327) (lf 778327)) (lf 3359023)) (node (node (lf 810733705035399300) (lf 109961632120860) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 7010609527555859234970) (lf 122604942295052) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7181262891) (lf 828753596807315494) (lf 7181262891) (lf 7181262891)) (lf 3260777)) (node (node (lf 221199) (lf 131954818023464) (lf 221199) (lf 221199)) (node (lf 127008023060679) (lf 1004418177570586674) (lf 127008023060679) (lf 127008023060679)) (node (lf 8121147479) (lf 891813885987291192) (lf 8121147479) (lf 8121147479)) (lf 89620667170844))) (node (node (node (lf 13355901063) (lf 113262784528448) (lf 13355901063) (lf 13355901063)) (node (lf 3020251149) (lf 918833288352202804) (lf 3020251149) (lf 3020251149)) (node (lf 47834326425623) (lf 134155384815720) (lf 47834326425623) (lf 47834326425623)) (lf 3187075)) (node (node (lf 11745222791) (lf 810731499300388888) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361651925142) (lf 1117015866581385292) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 942187) (lf 828739302619283468) (lf 942187) (lf 942187)) (lf 3506491)) (node (node (lf 48932092846089) (lf 9150422815860589019164) (lf 48932092846089) (lf 48932092846089)) (node (lf 35738221977629) (lf 860285396503117862) (lf 35738221977629) (lf 35738221977629)) (node (lf 16107995340) (lf 9002812842170206535722) (lf 16107995340) (lf 16107995340)) (lf 3539321)) (node (node (lf 8191210140627507527822) (lf 95661806960684) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 50033081294923) (lf 122607895248952) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528306077785) (lf 101162049732664) (lf 66528306077785) (lf 66528306077785)) (lf 13423108136))) (node (node (node (lf 900803497552822404) (lf 15034024099) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16107552912) (lf 918844287360794678) (lf 16107552912) (lf 16107552912)) (node (lf 104576584825608357357895706) (lf 6936741458422261956616) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3375377)) (node (node (lf 10805715085) (lf 900818891721572376) (lf 10805715085) (lf 10805715085)) (node (lf 31339638497305) (lf 1004393985495842824) (lf 31339638497305) (lf 31339638497305)) (node (lf 1990819) (lf 76971183210508) (lf 1990819) (lf 1990819)) (lf 3162443)) (node (node (lf 10537361547) (lf 98959536521256) (lf 10537361547) (lf 10537361547)) (node (lf 1564735) (lf 1004423674323501094) (lf 1564735) (lf 1564735)) (node (lf 1657395039200723024) (lf 6936804531906789441586) (lf 1657395039200723024) (lf 1657395039200723024)) (lf 878301992559493136)) (node (node (lf 1400995) (lf 109963645501484) (lf 1400995) (lf 1400995)) (node (lf 44535388921925) (lf 105015977771068) (lf 44535388921925) (lf 44535388921925)) (node (lf 8389615731) (lf 7453376421863937851452) (lf 8389615731) (lf 8389615731)) (lf 113262784528428)))) (node (node (node (node (lf 1597575) (lf 927848737702264884) (lf 1597575) (lf 1597575)) (node (lf 819750800901554310) (lf 131956428636204) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 999912930287337614) (lf 122608834773062) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1007679) (lf 945864778902454340) (lf 1007679) (lf 1007679))) (node (node (lf 42334217707533) (lf 136354475827320) (lf 42334217707533) (lf 42334217707533)) (node (lf 4094074931) (lf 13422788672) (lf 4094074931) (lf 4094074931)) (node (lf 15101305051) (lf 990866691792273416) (lf 15101305051) (lf 15101305051)) (lf 3309861)) (node (node (lf 12147990675) (lf 85764860084252) (lf 12147990675) (lf 12147990675)) (node (lf 94905178124558541550665754) (lf 122604674154504) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16577781927) (lf 990868890815528972) (lf 16577781927) (lf 16577781927)) (lf 3490139)) (node (node (lf 121508719730843) (lf 102258876825640) (lf 121508719730843) (lf 121508719730843)) (node (lf 1459221259950268482) (lf 105014769811498) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 112434676557187077582389300) (lf 1098976173398622258) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 963877532842246168))) (node (node (node (lf 1155205) (lf 107214598537270) (lf 1155205) (lf 1155205)) (node (lf 58827026571307) (lf 9150422829054728552500) (lf 58827026571307) (lf 58827026571307)) (node (lf 12470512453668770955282) (lf 122609640079442) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 2105473)) (node (node (lf 918820095354028164) (lf 1008905282241593360) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 31339772796967) (lf 981902379933450326) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827031) (lf 7748398199865981878284) (lf 1827031) (lf 1827031)) (lf 3195187)) (node (node (lf 5838921751) (lf 981870486713892892) (lf 5838921751) (lf 5838921751)) (node (lf 9224227823600260169882) (lf 945860934504169484) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925291) (lf 7748479278952925855782) (lf 1925291) (lf 1925291)) (lf 3457393)) (node (node (lf 1319063) (lf 1117004865827602472) (lf 1319063) (lf 1319063)) (node (lf 8486466157489772093634) (lf 122607492726834) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16712130791) (lf 101160975892536) (lf 16712130791) (lf 16712130791)) (lf 927831143905607708))) (node (node (node (lf 9740061023700435124228) (lf 15033720896) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1433647) (lf 927840487606960180) (lf 1433647) (lf 1433647)) (node (lf 135804116164807) (lf 6936606350433440595976) (lf 135804116164807) (lf 135804116164807)) (lf 3293443)) (node (node (lf 9346855575561) (lf 123155503185944) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737953558581) (lf 1008926177660452950) (lf 35737953558581) (lf 35737953558581)) (node (lf 1925349) (lf 9002839847275296391180) (lf 1925349) (lf 1925349)) (lf 3440961)) (node (node (lf 10268893321) (lf 1080949679992602652) (lf 10268893321) (lf 10268893321)) (node (lf 68723839311901) (lf 860290894061338662) (lf 68723839311901) (lf 68723839311901)) (node (lf 7449731119) (lf 828755796904312874) (lf 7449731119) (lf 7449731119)) (lf 3391869)) (node (node (lf 4362346525) (lf 819754091852234796) (lf 4362346525) (lf 4362346525)) (node (lf 99740291233316286277107722) (lf 1098983324787834936) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 66527500640313) (lf 990893079266000952) (lf 66527500640313) (lf 66527500640313)) (lf 15033983016))) (node (node (node (lf 2885787659) (lf 963882483530252364) (lf 2885787659) (lf 2885787659)) (node (lf 32439284441139) (lf 1117002670965456950) (lf 32439284441139) (lf 32439284441139)) (node (lf 121510733373595) (lf 6936804508817045258248) (lf 121510733373595) (lf 121510733373595)) (lf 3375385)) (node (node (lf 5570224147) (lf 900819991233216536) (lf 5570224147) (lf 5570224147)) (node (lf 66524816023593) (lf 1004400582565707784) (lf 66524816023593) (lf 66524816023593)) (node (lf 7852597349) (lf 76972793823244) (lf 7852597349) (lf 7852597349)) (lf 3342667)) (node (node (lf 14698111123) (lf 13422133288) (lf 14698111123) (lf 14698111123)) (node (lf 516143) (lf 1099000915765919782) (lf 516143) (lf 516143)) (node (lf 8255348851) (lf 7748461271151486107698) (lf 8255348851) (lf 8255348851)) (lf 109964250185744)) (node (node (lf 6778363945) (lf 112155286831148) (lf 6778363945) (lf 6778363945)) (node (lf 42336231399437) (lf 122608834625604) (lf 42336231399437) (lf 42336231399437)) (node (lf 8255135803) (lf 909830484191166524) (lf 8255135803) (lf 8255135803)) (lf 15033720876))))) (node (node (node (node (node (lf 155655) (lf 878301994572759086) (lf 155655) (lf 155655)) (node (lf 1315106070263595012) (lf 113263120072748) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 51132458639373) (lf 115461539381316) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846119099) (lf 945859281344397372) (lf 16846119099) (lf 16846119099))) (node (node (lf 11476770955) (lf 112163273277516) (lf 11476770955) (lf 11476770955)) (node (lf 102816619602099) (lf 1080966172667019322) (lf 102816619602099) (lf 102816619602099)) (node (lf 9224371956933029675210) (lf 846751501300236296) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3473693)) (node (node (lf 1269907) (lf 918844285347528728) (lf 1269907) (lf 1269907)) (node (lf 136901614297241) (lf 105012487815176) (lf 136901614297241) (lf 136901614297241)) (node (lf 827461) (lf 7748542315054057996300) (lf 827461) (lf 827461)) (lf 3211601)) (node (node (lf 1286173) (lf 109962840096808) (lf 1286173) (lf 1286173)) (node (lf 11806492703664705601592) (lf 860290894329774122) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16846332147) (lf 846774591849726002) (lf 16846332147) (lf 16846332147)) (lf 89619862355984))) (node (node (node (lf 1597587) (lf 1116991671687995444) (lf 1597587) (lf 1597587)) (node (lf 3825541159) (lf 9150395804158429397038) (lf 3825541159) (lf 3825541159)) (node (lf 44535523155985) (lf 122609103142986) (lf 44535523155985) (lf 44535523155985)) (node (lf 2105567) (lf 5906235460) (lf 2105567) (lf 2105567))) (node (node (lf 81000834017453136196747268) (lf 1008889889078575120) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11363716799950966136882) (lf 15033401408) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 15101305037) (lf 6936723446222775697420) (lf 15101305037) (lf 15101305037)) (lf 3162411)) (node (node (lf 1286297) (lf 123155771621404) (lf 1286297) (lf 1286297)) (node (lf 103916399583387) (lf 1004396184787566604) (lf 103916399583387) (lf 103916399583387)) (node (lf 66528037642281) (lf 6789203551122010554406) (lf 66528037642281) (lf 66528037642281)) (lf 3162467)) (node (node (lf 12684861581) (lf 136347495432232) (lf 12684861581) (lf 12684861581)) (node (lf 1630279) (lf 860290894866645042) (lf 1630279) (lf 1630279)) (node (lf 136905641320629) (lf 7453331383668640809016) (lf 136905641320629) (lf 136905641320629)) (lf 89620666974236))) (node (node (node (lf 9597689991) (lf 981886984287633466) (lf 9597689991) (lf 9597689991)) (node (lf 102816082649227) (lf 1116991671687970868) (lf 102816082649227) (lf 102816082649227)) (node (lf 1810643) (lf 12818645080) (lf 1810643) (lf 1810643)) (lf 8658034753)) (node (node (lf 5301985295) (lf 123158725263376) (lf 5301985295) (lf 5301985295)) (node (lf 135802102669491) (lf 119860190216282) (lf 135802102669491) (lf 135802102669491)) (node (lf 1153045214564941984) (lf 6936777489418304241676) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3359031)) (node (node (lf 12282159251) (lf 810733699129049116) (lf 12282159251) (lf 12282159251)) (node (lf 68723839311931) (lf 1004423672578670604) (lf 68723839311931) (lf 68723839311931)) (node (lf 16175161549) (lf 91266444984358) (lf 16175161549) (lf 16175161549)) (lf 3277173)) (node (node (lf 1269903) (lf 136354475212840) (lf 1269903) (lf 1269903)) (node (lf 1646790) (lf 105015709040696) (lf 1646790) (lf 1646790)) (node (lf 16577781975) (lf 891813888269008952) (lf 16577781975) (lf 16577781975)) (lf 1080953531236483100))) (node (node (node (lf 84122371432581) (lf 10939760704) (lf 84122371432581) (lf 84122371432581)) (node (lf 16040452267) (lf 1080987067951743028) (lf 16040452267) (lf 16040452267)) (node (lf 1108007568553951382) (lf 6272640657369000624136) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3211529)) (node (node (lf 10035389081661512728584) (lf 83567179038744) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 66524816023607) (lf 123159933059162) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990887) (lf 7748479264659274694668) (lf 1990887) (lf 1990887)) (lf 3178821)) (node (node (lf 101715631349897) (lf 123158725361692) (lf 101715631349897) (lf 101715631349897)) (node (lf 103916399665309) (lf 909832139229970470) (lf 103916399665309) (lf 103916399665309)) (node (lf 16040943823) (lf 846770193803214890) (lf 16040943823) (lf 16040943823)) (lf 3383707)) (node (node (lf 10805813393) (lf 1116991671687872556) (lf 10805813393) (lf 10805813393)) (node (lf 129206509461643) (lf 1004411581171810364) (lf 129206509461643) (lf 129206509461643)) (node (lf 140754200477940) (lf 891816085010546748) (lf 140754200477940) (lf 140754200477940)) (lf 95668450738220)))) (node (node (node (node (lf 1138821) (lf 963877534318641198) (lf 1138821) (lf 1138821)) (node (lf 30239724199943) (lf 136352864600108) (lf 30239724199943) (lf 30239724199943)) (node (lf 14832738445) (lf 12818645060) (lf 14832738445) (lf 14832738445)) (node (lf 114852675792889672658288700) (lf 1098981670956695612) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 11476885643) (lf 123159665205334) (lf 11476885643) (lf 11476885643)) (node (lf 6863008549520194945170) (lf 123157785575482) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9224371956382669815962) (lf 846751502642413576) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3408159)) (node (node (lf 14161207443) (lf 109961364340760) (lf 14161207443) (lf 14161207443)) (node (lf 1116994424628740248) (lf 909832137216704520) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 7986815079) (lf 9002920912068589207564) (lf 7986815079) (lf 7986815079)) (lf 3277139)) (node (node (lf 10478164998020038606860) (lf 123157382332456) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 565315) (lf 1004411579963850794) (lf 565315) (lf 565315)) (node (lf 16846315731) (lf 9002857882564526833714) (lf 16846315731) (lf 16846315731)) (lf 878300893584719896))) (node (node (node (lf 73733) (lf 963877534855512118) (lf 73733) (lf 73733)) (node (lf 57728185999399) (lf 109962840735790) (lf 57728185999399) (lf 57728185999399)) (node (lf 1513271052884082704) (lf 111063493050442) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 2056415) (lf 134148204068932) (lf 2056415) (lf 2056415))) (node (node (lf 86321394720901) (lf 79167790317584) (lf 86321394720901) (lf 86321394720901)) (node (lf 16443154611) (lf 963882483865796684) (lf 16443154611) (lf 16443154611)) (node (lf 1008927827197264028) (lf 7748380185467472363532) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 3375405)) (node (node (lf 12147990661) (lf 810733698323677212) (lf 12147990661) (lf 12147990661)) (node (lf 138001260109995) (lf 1004403881369075724) (lf 138001260109995) (lf 138001260109995)) (node (lf 13282196226605860044840) (lf 6936804525309719674918) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3342691)) (node (node (lf 8117414157133615939724) (lf 117661166649384) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 118211393167559) (lf 1004411580500721714) (lf 118211393167559) (lf 118211393167559)) (node (lf 16712114357) (lf 8117414170323392626744) (lf 16712114357) (lf 16712114357)) (lf 819744752848519196))) (node (node (node (lf 11208351879) (lf 13423370304) (lf 11208351879) (lf 11208351879)) (node (lf 1053944578863022218) (lf 8043699249423435006004) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 48934106587207) (lf 122610311299164) (lf 48934106587207) (lf 48934106587207)) (lf 17248952545)) (node (node (lf 13892722831) (lf 900805697581842456) (lf 13892722831) (lf 13892722831)) (node (lf 135801968418983) (lf 136352864632952) (lf 135801968418983) (lf 135801968418983)) (node (lf 876647) (lf 6936804511016068513804) (lf 876647) (lf 876647)) (lf 3391803)) (node (node (lf 14429905047) (lf 900822190524940316) (lf 14429905047) (lf 14429905047)) (node (lf 68723570860077) (lf 1099000914021089292) (lf 68723570860077) (lf 68723570860077)) (node (lf 131957100675276) (lf 1098969576328986662) (lf 131957100675276) (lf 131957100675276)) (lf 3408249)) (node (node (lf 1826967) (lf 810743593928343596) (lf 1826967) (lf 1826967)) (node (lf 13490503816) (lf 1004418177973239864) (lf 13490503816) (lf 13490503816)) (node (lf 2039929) (lf 9002920936257845018680) (lf 2039929) (lf 2039929)) (lf 95668450738216))) (node (node (node (lf 684626317392527492) (lf 117661167280214) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 16174669969) (lf 1116991671956865076) (lf 16174669969) (lf 16174669969)) (node (lf 1794139) (lf 747672310840082440) (lf 1794139) (lf 1794139)) (lf 3244301)) (node (node (lf 9731956873) (lf 1116976278525018136) (lf 9731956873) (lf 9731956873)) (node (lf 35737953542185) (lf 860264503768612872) (lf 35737953542185) (lf 35737953542185)) (node (lf 1925315) (lf 9002857861673805905932) (lf 1925315) (lf 1925315)) (lf 3293509)) (node (node (lf 6107144219) (lf 1008923974744850460) (lf 6107144219) (lf 6107144219)) (node (lf 12685099164) (lf 1004418176765280294) (lf 12685099164) (lf 12685099164)) (node (lf 16040714415) (lf 909820590197129258) (lf 16040714415) (lf 16040714415)) (lf 734172510832263184)) (node (node (lf 15100813457) (lf 918834384642424876) (lf 15100813457) (lf 15100813457)) (node (lf 8634058123378647646346) (lf 105015977639996) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 140754200477880) (lf 990895278289092668) (lf 140754200477880) (lf 140754200477880)) (lf 10939269164)))) (node (node (node (node (lf 1138823) (lf 95668451377198) (lf 1138823) (lf 1138823)) (node (lf 10847144912192706764806) (lf 1117004865827602476) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 100949364644900102929465358) (lf 1004413780866187334) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1056879) (lf 1098981670956761148) (lf 1056879) (lf 1056879))) (node (node (lf 1155085) (lf 123159933378650) (lf 1155085) (lf 1155085)) (node (lf 8929061901273685835922) (lf 119860189937728) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725718605853) (lf 74773770665992) (lf 68725718605853) (lf 68725718605853)) (lf 3195173)) (node (node (lf 10537345171) (lf 1008926173499703320) (lf 10537345171) (lf 10537345171)) (node (lf 1531963) (lf 122604674023432) (lf 1531963) (lf 1531963)) (node (lf 16040911047) (lf 1098955282677628940) (lf 16040911047) (lf 16040911047)) (lf 3539287)) (node (node (lf 14832345243) (lf 100059853537320) (lf 14832345243) (lf 14832345243)) (node (lf 1630403) (lf 105014769680426) (lf 1630403) (lf 1630403)) (node (lf 68727597867109) (lf 9002902918560800620594) (lf 68727597867109) (lf 68727597867109)) (lf 918823944382414872))) (node (node (node (lf 565253) (lf 1080971125167358006) (lf 565253) (lf 565253)) (node (lf 7046766601) (lf 7527091336166825705524) (lf 7046766601) (lf 7046766601)) (node (lf 12470512453668972421186) (lf 122610311200848) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 1958111) (lf 6980042832) (lf 1958111) (lf 1958111))) (node (node (lf 7526974222789667537028) (lf 1116971880478474256) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16443220149) (lf 112163608821836) (lf 16443220149) (lf 16443220149)) (node (lf 778319) (lf 765688907030675468) (lf 778319) (lf 778319)) (lf 3408175)) (node (node (lf 1237015) (lf 918820090991181852) (lf 1237015) (lf 1237015)) (node (lf 9224227824150620029098) (lf 1004411577950584844) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1958123) (lf 828753597881057318) (lf 1958123) (lf 1958123)) (lf 3309929)) (node (node (lf 516111) (lf 136352864600104) (lf 516111) (lf 516111)) (node (lf 118210990497927) (lf 122607492595762) (lf 118210990497927) (lf 118210990497927)) (node (lf 8121147447) (lf 909828284765208632) (lf 8121147447) (lf 8121147447)) (lf 107212853215260))) (node (node (node (lf 13356032135) (lf 117660831105088) (lf 13356032135) (lf 13356032135)) (node (lf 33538124898317) (lf 8043708256622689763380) (lf 33538124898317) (lf 33538124898317)) (node (lf 103366625961301253300994070) (lf 6124949611188743929864) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3219847)) (node (node (lf 13892706439) (lf 819738698689347608) (lf 13892706439) (lf 13892706439)) (node (lf 9076653869361651826838) (lf 123158993535052) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 942147) (lf 828739303156154380) (lf 942147) (lf 942147)) (lf 3350935)) (node (node (lf 10330428900450345598984) (lf 837755300919853084) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 68723839311925) (lf 1004400584578973734) (lf 68723839311925) (lf 68723839311925)) (node (lf 1957999) (lf 6936804527508742930474) (lf 1957999) (lf 1957999)) (lf 3187075)) (node (node (lf 1318945) (lf 109962840096812) (lf 1318945) (lf 1318945)) (node (lf 58829979639883) (lf 1004423675531460664) (lf 58829979639883) (lf 58829979639883)) (node (lf 66528306077753) (lf 1098979471933440056) (lf 66528306077753) (lf 66528306077753)) (lf 13423370280))) (node (node (node (lf 900803498022609030) (lf 15034024131) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 16107552912) (lf 963880283634581558) (lf 16107552912) (lf 16107552912)) (node (lf 121510733439179) (lf 765686708812726280) (lf 121510733439179) (lf 121510733439179)) (lf 3457297)) (node (node (lf 10805715081) (lf 7527082313574408159256) (lf 10805715081) (lf 10805715081)) (node (lf 66524279119913) (lf 860280996443275272) (lf 66524279119913) (lf 66524279119913)) (node (lf 1597603) (lf 945832893065232396) (lf 1597603) (lf 1597603)) (lf 3195211)) (node (node (lf 12550643867) (lf 100059182366760) (lf 12550643867) (lf 12550643867)) (node (lf 532543) (lf 105014501376038) (lf 532543) (lf 532543)) (node (lf 1974511) (lf 828760192534904882) (lf 1974511) (lf 1974511)) (lf 837759150552727568)) (node (node (lf 1466531) (lf 1080966172666970156) (lf 1466531) (lf 1466531)) (node (lf 51132727140427) (lf 122608163815484) (lf 51132727140427) (lf 51132727140427)) (node (lf 8389615723) (lf 891816086218522684) (lf 8389615723) (lf 8389615723)) (lf 117660831105068)))) (node (node (node (node (lf 1204363) (lf 963877534721294388) (lf 1204363) (lf 1204363)) (node (lf 1035927981531652258) (lf 136354475212844) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1071978770998050958) (lf 1004423676470984774) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 115457138689183988937637950) (lf 111056043720772) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 42334217805837) (lf 15033720956) (lf 42334217805837) (lf 42334217805837)) (node (lf 7852171315) (lf 123158993141824) (lf 7852171315) (lf 7852171315)) (node (lf 123709890977997) (lf 1098953083654569992) (lf 123709890977997) (lf 123709890977997)) (lf 3326245)) (node (node (lf 1286291) (lf 837755296490520604) (lf 1286291) (lf 1286291)) (node (lf 94905178124558541550600218) (lf 1099000913752653832) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15503777959) (lf 6789167522324991524902) (lf 15503777959) (lf 15503777959)) (lf 3539291)) (node (node (lf 10805813389) (lf 109963645501480) (lf 10805813389) (lf 10805813389)) (node (lf 1459208065340948484) (lf 122606955855914) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 13724918087124272316468) (lf 9003001997752602951730) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 123156242300952))) (node (node (node (lf 1105927) (lf 102265520652346) (lf 1105927) (lf 1105927)) (node (lf 58827831894059) (lf 837768495059386420) (lf 58827831894059) (lf 58827831894059)) (node (lf 14698602707) (lf 1004423677276291154) (lf 14698602707) (lf 14698602707)) (lf 8658067577)) (node (node (lf 918820095555379332) (lf 9150395787665754980368) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 93696104730989123407855638) (lf 123159665246294) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827023) (lf 765688908372852748) (lf 1827023) (lf 1827023)) (lf 3227955)) (node (node (lf 10268893331) (lf 123155771654172) (lf 10268893331) (lf 10268893331)) (node (lf 1548349) (lf 1004418175020449804) (lf 1548349) (lf 1548349)) (node (lf 16040943819) (lf 846767995316830246) (lf 16040943819) (lf 16040943819)) (lf 3482023)) (node (node (lf 1319055) (lf 1117005965339246632) (lf 1319055) (lf 1319055)) (node (lf 7896134315035445444742) (lf 1098983324385181746) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16712130775) (lf 990893079265837112) (lf 16712130775) (lf 16712130775)) (lf 963877533110681628))) (node (node (node (lf 9740061028098481635332) (lf 15033983040) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11142328850567594852366) (lf 1008923976355463220) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 118211661586583) (lf 630578719991365640) (lf 118211661586583) (lf 118211661586583)) (lf 3318163)) (node (node (lf 44531361898509) (lf 1116976278524985368) (lf 44531361898509) (lf 44531361898509)) (node (lf 31339772813353) (lf 9150566962934502342742) (lf 31339772813353) (lf 31339772813353)) (node (lf 1990885) (lf 846753700323491852) (lf 1990885) (lf 1990885)) (lf 3473729)) (node (node (lf 12416393367) (lf 1116978477548437532) (lf 12416393367) (lf 12416393367)) (node (lf 33538661785629) (lf 1004406082137194534) (lf 33538661785629) (lf 33538661785629)) (node (lf 16175194347) (lf 9002839863767970807850) (lf 16175194347) (lf 16175194347)) (lf 3416479)) (node (node (lf 2214797329) (lf 837768490630152236) (lf 2214797329) (lf 2214797329)) (node (lf 120410416455883) (lf 1099000916973879352) (lf 120410416455883) (lf 120410416455883)) (node (lf 113643749955258445950812216) (lf 101162049798200) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 136350381572136))) (node (node (node (lf 5033271307) (lf 981896882039767116) (lf 5033271307) (lf 5033271307)) (node (lf 32439284424723) (lf 109963377606710) (lf 32439284424723) (lf 32439284424723)) (node (lf 138003542139035) (lf 828737103596027912) (lf 138003542139035) (lf 138003542139035)) (lf 3424537)) (node (node (lf 3422773267) (lf 9150404799263056248856) (lf 3422773267) (lf 3422773267)) (node (lf 66524816023577) (lf 860288693024784392) (lf 66524816023577) (lf 66524816023577)) (node (lf 7047258181) (lf 1098955282677530636) (lf 7047258181) (lf 7047258181)) (lf 3490125)) (node (node (lf 12550627467) (lf 112155286667304) (lf 12550627467) (lf 12550627467)) (node (lf 1564859) (lf 860285396771553322) (lf 1564859) (lf 1564859)) (node (lf 7852679251) (lf 828760193877082162) (lf 7852679251) (lf 7852679251)) (lf 918841536031588368)) (node (node (lf 1315079681447624708) (lf 15032909868) (lf 1315079681447624708) (lf 1315079681447624708)) (node (lf 51132458688525) (lf 111063492804676) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846315739) (lf 7748542341442337062972) (lf 16846315739) (lf 16846315739)) (lf 15033983020))))))
set_option maxRecDepth 524288 in
private def p24426 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x90a377c7230ddd3a4628485b09d0f139427386089d0b137426f86088de7147c379441f8972033c20f4e838ab60df4061825e9cfb190c1c44e79872e12fc25e83c49cef020412046bb8eae1aea734c1eb1ca7033c07c4ddd822a110a15fc37b057d03ae07586e8874300c41d0422183e6015c135822087d702241f54dd982f205d41f54bd3897a0534014817303a91cce36c86b58ece1ad2342c1c103a203e205fc75f0d0902ee05d800f017d1c4e0f982208deb02241f646f383e6394a353c1b501c919f60b784748ccf12fc06c8e688cc702241f7465f8a76153a302c37f0c0a157c31d4659897212a4262465789760dfc303863a8cab140410245f18a2a01141d645ed80ba03c634b80eb8eb2199a016cddf01d6320411b80f10a12378427d84e309be36f4016820505320a9414f8dad1afe042414a83211ab639d466b84d7834e0dca016c0eb190236f4078802d1b960e4c27d869d0cbe1bbc1d144838dce0e8a23bc4151ba110c6218844c88af17c431185ec81e300c46de402d805a0e3c6de402d9b7a00b427084dd1d061bbc32f869d01e20fbc0758c810a12378427d84e309be08dc102840d05320a9414f8cd71b5a35fc73a8109052a0c846ad40f181e20f7c74186e90cae199c23b80eb1902103466b8dd107a2038422b805c88ef03ac237c2371901115e27084db007e010c73b40f188de3774284802d01d6320427084dd09b60fb46e883d1080211342188483087e2abc22b803f008603c222bc0eb19023a0c37386550de60f4420986e90cae199c27084db0e66371422b83c30276015c02f82311a69115e0758c8109c2136c5e88bd517a6371422b83c308321c4c02a80570cc6075469a867d03ae08c40ac805e88df14246f0802d01d6320474186e90cae199c37386550e1a135c23784771bb215fc21e8007094637441e886590806335c01e81a9016e036c11b805c8cb3127455944d7805a138426e840b07dd00b60758c8109f6022466b802d1b7a0e3c1d180eb1902022466b802d0126356c12a84fb0dde197c34e839d846e080a075cdbd0a12378435385811afe15fc6ec84d709aa03ac03d801f001e13ec27084df17a22f5473e8ddd1cf20e7437386ef0caa197c37a869d0cb2335c04480850106021c6e58d5b07ba11bc74384431d1a36b40d382ad020e051474846599ba2100c32c4e8187ea374273ec5091bc21a9c2bf84471bb139e620383fb1d011a9e35383f31b7a03ac0078e7919ae02240798dcb017e0fec0d48ddc9cf31a9c6de84031ba11a9e6de838f1d0e03ac03d8017001e14246f084fb09c2136c5e88bd51d1e1b9c37786550cbe1a9c37a87270d3a196466b8089010a020c0438dcb1ab63a3429a8dad09b20f6c28984131a6a14446e283c509c6136c079806f0442051412e81d5048a069418b836e8cb313ec2848de101d636f474786ef0cbe1a7437586590cde3a1c00f801709c6137c7498dcb1d0a356c73c8203040a096414c829f1b5a39f46bf4e858dde197c34e86e70caa1a9c6de807b002e138c26d8e7504aa14d411582411d0a34d2749c07b003e003c5e88bd5012602440468d5b04aa029c1038187053239cc09a4e9182c60752747c38f07393a1612e822081d714246f08e851d1e03ac6de4e8f89c6138414f8d7f0076042401440eb81d61a7432f86ef006e0e3c74140eb81d60fcc01b8e8509f608141038e791ab6095466b8e8b807203cc05c40eb807600dc74285091bc213ec27184e100520e94377865f0d3a03ac6ad8e791d160812075c0371d1e2f445ea8e8d1b5a09540758cd69d1f081c745c29f1d153a361528253040d3a2e0848d7e874b0e3c1d240f187863712075c0f1034e041407580b49d0b3a14743c0371b793a167428e871b793a2606d857104e903c60d280f101693a1e0258d350092011c00c800d0a12378427d84e309be2f445ea822b040a0a64152829f1b5a35fc14a83210646356c0ea8e7502c606840838cd69d0b01346e28dbd0d3a197c37783911d0713ec1d14e7989c6136c1158e789d03372c0448cd68cb7196c3a385a09cff172c0a782d49cfb0c8414a4e7b8dea1d5c3734e799a6a098c1104e778782371273ac03504aa141c1014e7382c605740ea4e718b96053c2334079810e02d203bc079001a01da737c4b9099139b630283369cd7021c131824c820f04d400f810501ea02d2082c107020a075272fc4610b99396e2898e5f0a5a1a8672d86a09cd315bc20f4e6780aa00a2724c1f7055e3922732c4bf083d398e3ab86f49cc319543794e5f8002397628982149cb71d5c3984e598eae1a9a72bc14503a91c3e32d870e8e6714441d546fb8cae1cca360c65b0d811aae1ed86fb0d551a8e3ac86a28df7197c37d46bf8eae1a82354c6bf0e9a1aa233bc5130a59155639f8676829b05240a680288aa3155426e85509cab052c0a38028827f050409f8028881302742044e5380ae088a728c4bb07be107a0dbc1b7036a17ec18f86111c9f1b343b3875a87170ddc1c54e4d855604241494e4b8132038a724c1090b120a4a0d1c17502f20fba0cbc19703460752723c1bf038e06ba721c2c3061d39067218e471c81331e663829f19dd391e151829b1b1d390e1508e429c8b18a43108177067139067208e43854a0a746c14e419aea0a7c6d94e3f85e20bcc3d14e3d884a2aea1cfc38f073d) (q (ReplayFast.packedGroup 6 0x56a782c607091d3c0e0a182d49e03030c77fc38b1dba0392771cee31dae15d22b9c641093205bc2fc83d50c2215cc23a4efd8d161d8a2fec1710bfa0c7a343c68701c9136626c8a689df70f4c1ef867d14c53be60a182d69def012c38946a78d4e063277acedd07153bbe321838a89b313643278ec706e519460bc848c89b313643288eee9de7147c1e144d989b23bc61b98827895618f60f484c28c2b071c07c44d99dde136432845f78922130a26cc99114da3bbc31e8a5309b217d60f484a9098515ce36b876089b3291c537833f104e252424c8ee30db61b7c3a3873d0c2a184430d85f70bea13642b94eef8aa20dcc7758a689ddb0f7c33341b78bf618440db875b0d6a097a775c1e90956131a774c1ef1dcf129c2634ee58306181c2464ee383ba3b86324838a9dbf07bc7374edd8cf21b8276dc0cf1ca13b6604480bc9daf1b8c3a04ed583de131a75fc1e9098d1a0634086e08e0317ec30846758e0219d275cc55d04c11a1e2aa86869d671c3c3764eaf8ae209e274bc40f01753a360e681689cfb07b47374e778bf21842735c6ad0d25392e04580931cc923fe023804903a91db60dc872c8cf703942ba867b0e811dae2b184208ed3005c03745238a063b4226cc4fd0b3e148c39d84d88ecf0ebc234467d8bf219f23b2c0c501cd1d7e3a386148ebb07dc75744838a06120a083c03d020d1d660ed8e4a8eaf12ec75f475380623a5a355c0810d551d360f98eb28e7f3ae447f472586ee39f21d0c38f07411c8e29a8e768cfb12cc33e471d8a0a3a32372c1f51cd50e361bb838c84bf0df412f43ad87220eb2160c37b058109861be826087b70e4c1ed438986ee0e221c3c377070d0e161bb838488770e5421d43ab87220eaa21bc395086d10e61ca843888eb12cc23a4417896e105a346c6e50d191b8e37286e28cf71b9433d41b98e4a06e2344c7250d111bfe39286fe8e0b1c9438246d78e4a1c7233cc7250cf11a06392868080171b5c005469f8dae1a7a339c6d70ce519ae36b866a8cbb1c8c32e46718e4619c2388c7230e211cf639f873c8e071cfc38146b98e7e1ae2359c73f0d651b163a986c48e2b1d4c38a47478ebe1d72367c75f0d9d1b0e3af86c28d631d7c358472b8ece1caa330c7670cc11c663b387188e031d9c38046cd8ece1b32363c7670d8d1cee39d87468e431cec39047098e9a1c22337c74d0cdd1c1e3ac87068e4f1d5c39346538eae194a386c7570e19187e3b6861e8e5f1da430f472d8ed6187a395c7650c3d136639584d88e531ca426c47278e4e1362349c72f09b11a4639684d883731a440dc468d8d2606e2330c68d0371002e330800a8cbb197400546538ca6002a18ec37906390c7e1bc831e88e712cc2394459896a116222dc4b508b50f661c983d887bb0e4c1ee443d872a10f2765c1f51d95132625c84c8898b12e42624ead83e63ab2749c5351d2537661cc8dd887d70e641f54ddd8b263772331c3990cc53b1e0f486588deb0e6437a45f1872217c2736c37f1cd909b61c1826c884712fc211424983ea0922126c1f50499092e0fa824a890f12ec24343f187320fc21f4c39907d139360fb8e4c883b12fc20e441b897e106a210c4bf08410b4e1c082d285af0e0416b42d987020b6219ec37f06790cde1bf8336866b0dfc19a422383e6088a10fc1f3043d08960f98224849f07d4127428f83ee0a3a149c1f70525110e1cd8442843b07cc10e43c3872e0f0a235c4bd08d511a625e846888cf12f423342d187020b4216ac38105a90a5e0fb8296852307dc148429583ee0a52128c1f504a10f161cb83c487830e5c1e043bd872e0ef21dfc397077d0fb61cc83ec87df0e641f74463897a118a232c4bd08c939462b18e50891f12ec247448b8976122a244c4bb0911123625d848c83470e640d144c38972130a260c4b90981131e25c84c69d870e5c7634e9f860e3b0a539c1f51d3d13de27b8a729ce312f47384e7f870239fa33fc7530cfd088628f82208d1f1a3c0dc46c98ea61b22769c60714c53b3e767859e9da3167c1d18ecf8dde1d22766c4a714d13b2e132808b04993b26025805707993b1e02b851f0789035606a80d100510e8e1c783a29d8b13a400e87129d870e042e0814305a93aa67618ea911b60b944cc4ea985f63aa2761c90114e20ba44d14ec183ba0d140b6818a9d7f060406481d48d171b943454ebd8ac2157c27c4ebb8702050c16847518ea61d4275cceb91d76236417388d69d770bfc17689969d730c0417582fd11f53ade0258eb5807601ba759c2630495266e35d86e691ff266c47f495f92be25541a18942919326dc486805b119101e601e807894e713a400e822286730dfc19c44c583da1312356c6d70d59266e53982fb05ca266a539c9a705d229ca47fc8ff11be0b8c4824eb1802a00740374eaf852e00a4123817f06753ab602582229d57147428c863a9d5323f417189009d4f14440218ea58a5a017c751c7370cd31c8c33441978c6a18cc0cb4ea183d605a219dc37f06753a7e2a28093049d3a7627f852c9d3701f412144c98c9e1322452c8a5094e282674c890a918b230c4b18099140922964528e9b155e231404e8a089d3711b44b48a0f013e2ad2452c907114a02744744e99957e11b45654e9789fe0e8a711c40508060fe47114e958c5618842f746ab872614d43558e938102) (ReplayFast.packedGroup 6 0x17646294b5197a22f642ea8bdc9643139400b82248cc714ec331406180c22d82515c5e715a901865908b7300c210045b54061806e141c515806105320e9437886ed0d3e1cec10282071f022d7415882b716b22dec17e8b6c9643018414c8b5116c2141c01b82070d3a1bbc1d28b611f222dac20183f516422d9c01e81a91db13e465b083f316a2018414c8f8f8a0e00dc7c6c2071f171a747c4c6ef07493e1e353818a9f0701341e14b5186fe3e047bf8b5d16a2095459081ad06dd2dde0d6837f06dd2d561a889f29457018451582ab16aa0ac47c18b5c945728ac5bb8b59046a25ea515cb7700c20dfc314863507063e047bf8b5d16a20ac415b8b5916f617a42eb8a89047628aa5b6c59f0b022db45aa4115822a164c14b4b6d86fe0e042bd857f052e04545b646a98006001412186a905093e0e7c0837f1f0627ca7c0c2531f013e160798270946b0dfc1c18a349f070c647c0cb511eff0dfc1c18f1c9ef7069c1b446998b120a42337c66f0d313dde1bf836a9ee317540724a35810e0922511c5111d3923d651a88f505ca2902030c0611ee22d52030c37f07020e0c030829b053a2d645ae830b02ca0da40d3868504e101861c0838300c2288c1bf8a3113ba08ec78e8b5080c30e047bf830b02ca0182579c5810b3d01865798b77005e0e047bf830b02a63dec2e78f770706140411b86550d3a1a5c33486fb00c23a242984f7f9ef618a431a85eb16b23ddc31481c11efe0b8c7378a449eff3ddc31481c1131e112c2634f7d9efa0b8c17488f29efb2354172898a9ef73ddc1c080e5061a2d6417382eb13153de631486350bcd3dde7b88b5506fe0e0414d829d16b22d747bac30b024e0db27b9c5e706193dc61bf83811d993dbe1c083831edb012c10e445988da1162395c3570e490de61bc85fb0e553dae36386d89dff078c77f4f69806e3c2e7478f0b040516362c8858c9ecf026c0ed818c9ecb193c76a4f6380be03c41024f61808200c402f80eb073d399e0ea810f1ccd3d7e0c1860709153d7606480cb00513d6e2548f598c9a3afa0b9c17502e63d5e033806300513d563ac8f539dba0e3218ec16d0bf60c727a8c5c905b116e63268e6e827b16e409e82c09e470d9411d8f2288b304ec2da845889071c9c2414f4f8a0e0e8a7a6c2ed027216dc1604113829e11aa087c113021e07527a5c1e106ae190c17883889197232c2138ad89e93190c2fc84931e313d1e1bf817703a93d16098811f00513cce2b780d9084117f61a1823b0bf93ca60d081049e4f0a647668e409e3f0c7c1c586cf0db5289e04386ae8d67289c1d246af8a7a093230bc23b0686096c35786b30d6a1b7c12f861707153c460ed864101363ca208dc11b025600a2783c03901693c0621f84669df7010410b4ed38a86093a766c109051d3a0e0a784689c8f0514234467b83be19ea0dbc23b036d12261cd83990911325e2c48e9094df05f40ea4a6d9dfa0632534c03d0169298e37d872894a70e94523c0a3147b19cc3784a278a5a264637d86e88c7b391c0d7863d01f122fe0f48f1e8c7b00ec0328f3881cb22fc072863d14d12526783838c917f29a425480e48ceb0dfc79944d9807623fc01440e581ca136433a46ab8a360f0a32cc1ef099113664a48a4703ba29bc321835d092229a478c85f90cb1039645f8a4712921364537835d13220394529809b093202ec67540e5917e264453480e514da123632784c081cb26445348949148e077477786e10d121b5c072842914b61aac04b8a27092e298c1efc3df098613040dd86210919289e1ae81dd1df60634793816f1e223b4c51e46ab81ca10a452d899112921aac24b8a6307be1042355c0e50852296c1f989911292291c0ee8eef0db21ad437086d70c860d7426c8efb19d6199c7018099144e3a0c78c85fb0d5526465348949148e077477786e10d120d7424884a714a6026c0c6816f0cb3127453140e581ca26440f38a69192e19645364c9794d226442b888270aa1279e05985509323252464b8a5314de039426c89e7013e0d9467280f3191a383411b8990992f3b34072867594d2105e0f784c2881315640628675082d039607289e7117e29bc52381e30c860d6c64b80971e023bfc51380c514b6199c53481e90812131c32786ff881a1542204ca6f148e22fc0f189e706b6190c64b80971dfe031452d8f01144e199c53483d307161b8437f80e5092212ac2048a52992f279c5378a4706b622fc07284d919ca29a404e882714a531b664b822b18d90396537894913ce22fc04c80e5148d3d0e0f486598c9e19627a0c6d708e93cfe0f484ab1e3d3cf61c58f25831a1a9e34486e081cb22fc0ed8eef0dc21a2433c835d1e4a03943538a27018a126424b8a5b14a63bb45314f3b9e160e8a33dc559018a19ea5e9c0af17a53c860b68f209e7305cc0ba80289e430d447904f1182d605bc78842cd83aa0b341364f378b8618ea79ac3d50aba105a799c601067216362c6863a9e63157412f4f2f8a5a3cb637d86969e5718ac2334f298186156c33d4f2782da0d140c64eef86ba3bba33ac67501c93c9606180e49e4705b4790c5fb063d3c7e32784c69e3b14f41254e57897a395a78dc6431e330e2c78bc6111e2b1d1c36d4f138246045c0144f11891a298a771c6491dc53c3e0da8efe9e1b0814785c69f0de13c261c48f078d02))) (q (ReplayFast.packedGroup 6 0x18cc25f803b02ca0c4464b82d900963b0c61c467b8cf62dfa33bcb3f1d122d2c27f86770e6e1bbc74783f317fe2cec2258b469d132d2c25e84bf046a2cbc115823716462bc4721c04b1d8600ec0b28c39878e01d259fcb43169613fc3138633169e179c2ea8c3905322cfc01b8ed0967f12f425d857b0afe2cfc629c10b088530e627f80e5187219dc39b86ef006e0e8a61cc235165e08ac11b829f16462bc459581651c8530be29485710a9930862368a5e981f0e6c6ee467b8dd21bec378866b0dce398428883751652010c295867b00b9300e59b8ec316452ffe25d84bf17f714ec1f44bef809a0efa33bc4ff097a12fc5118b371d8619dc5914b3b87f6101c59d4bdd893210ac04d81db0c820d747878f3c9777181c0c1833a9767190c2fc8f18974f015c7794ba38c9617ba5cbc9910a5508be2ee822f0a5918560dd861496bb193476a4b4d83de16e206ec07f07fe03725a4c3dd09aa10f2003c43b000e0eb25a2c53d0aa52d0613186ae967b14ec1f64b398a8a0fba594c51100860eaa592c2c304452c862898efa8227172c0894b1b877a0f14589c04d07a12c3e01b8206961701841c0822b04520c2c0b28b1a95db2ca4576829d16620a647bb4aff9d660e92576c507006e01842248b3d0b06040c5768b2d057a089c57f4aed95da2c0c5984aed8a0e00dc57682070d2a1a7435d86ef0892112c1d28b3d168a160c08183fb050a0c6459c4b078a0e00dc79d4b0386fe0acc1b54aff840a0a0c35d869495f73bbc33086d895ef077479e4aef8206160c21e4aed84a63dfc5924755868e278238bc6e30ea91a66323838c8c730d744fc42918d7e08520e8c27b03a2141c2828699055e304a128c011003e02e211fc017017107460e88251181d0846108823f0e4d09461c0837f1d9a0aac14c8061070600dc128874b0d3e081411382911f0a2cb2128c38106fe3b34155829917ca15ec7248251169a2cb42cf85d9168109461c0837f1d9a0ab41558be509da392431c825118a61c5c5c185d9172d1c5e38b8bc30bb22fba38bc0370e3a1a7437783a507e6198e26f84ed0aa509461bf838304a118e61c0803706fe3b3414c80610c72089c7cc463987020dfc76682ab05322f942bd827b0b3e2e8a148c061044e08a457f41d180c20dfc1c0822b03a200dc7668299052111662eb859e85233cec32a41d186fe0e040e882991d9907461bf838103a23b32112c40d0cc507465998061045607441008a35055a3dd20e8cb3303a22c1c1c18f8483a31a5c37d869d0cd20184289822b070601040178e8880c3018411240dd88e20f72030c0dd03a2018411b8f6f05222bea112c06115de08940e885011f020fcc0308b030caa1a5434e86971cc219a437786fb08b20e947ca445983a214040308b5d06ea3ea45fd422580c203740e885011f020fcc5d982250532195434e8f8918050dd628880430a56017421483aa81bb018457b80dd06ea18e40308b2104aa3e4a1bacaf701ba018459080ff03a214045dd8fa881ff2ccc12a8b8a81bb2bdc5a481d10a0201845ae83751616016411b82030d2a1a7434b8e610cd21bbc37d8fa915da2fec5998bdd072214445bf8fa3075a017429681df0276194c06e80ff02061a3438b845896172d245858b4903a214047c083f30d3a1bbc1d28f9500c12c2e0e8850100c22c0c1034af780c23dbc5a48ba700c22c840e885011f020fcc5ae83a50dce398c5dd8b0b15ee10345878b13010214d420a83da97771bc434f8061169207442808237160619525d3c061164207442808f8107e62d745fd8b8b1ede2c1c2068b03046e2ffc6018655010214d420a8fa50d292d260308aef806e00bc7ca46399ede2bba0e8c0611ede01845ae8c211f0218e40e8862903822d24207840d098e108c6178c390796105455d4b499f3a2d245d3806104aa2c845ce4ba7963600bc0308fab0406081c119829905222eec14e8ba69f571a743778c0f1f5300bc7c083f307492ce65928f2f16713e9e288852a9f4b398c1ed4bdd960e010c5fd4ba387022f747248ba29f173e2c1024fa380fa01fc5c58f2f17fd39ae29a8e6b1d253e86335805e9f3f0bb417f89ec96430dfc1c0838304962c841244f9d8a02141c6074f9189b613942a74f8180c20e041c1821f1efb136c27285529eeb2e2c1298be097cb0dfc1c08109052d1bd629d86f493133df44c44b7f8086017a581c37f053208945818bab053a0dac5f04b0385322dfc14e829b1eea3ddc01b8b5d17ea2f941d18f811ede2c0a7bacf6f174f0dfc1c08ba717ea3dd45ec4ba786fe08dc1b58b0296ff08945dd8b7f046e3dbc57d4b7f96fe00dc7c84b7f86fe3dfc5bf825306d62e9a7cdc0371f310a461bf838107060a4410e4f999e760812148c019052e139c10f422586fe0e041c18291051e139c00c82248d330dfc1c08c130d322eaa128c08704a13e5e03e80a29f2b3dbc5834f939ede2bda7c8cf3b04053e06017851100860e0c37886e90cd61bec744c05d1d1214aa797c37f0706151404982509db300bc14f865494c7298c2964ea79e5a14aa623cc4715a1312e29a83da988f2b54236891096f71404797865481e303c41014b7389fa17547534b6d896e031c0dc4b6b861616bc2f34b678cba1a725b0cabb084e231a5aec38107062d6628f805704492d465a88b591896175c6234b598bba) (q (ReplayFast.packedGroup 6 0x1b9c3748e630e1a1bec06e8aef099e13545c084370b120abc2278b8f1d223b0c2e78b5304563a721d5c0330a021b9c3788e630e1a19cc34f8b0f040608d4115823707ba0ff403f80a70146036c33d8bf317da11c41d543dd97d20a741ec43ab8b2a2bbc1d583d996d22f345d882c31c910eae57783fd00fe0f6405383dd0146135406d81db018a10f407e8101075619ee0c48b1917ae2dd424dc1651d6d0eae2588aeb054e1b0c34740bf812e126a004c0bf00122d2c1d5844b04aa2e7c48a849b8a1210445a243ab92de30440048b4b006a02fc33d81530a0e126c0c384490896310462783ab03123acc7b48bf70dce1bc415b870d0d3e2bbc5878bbd05ea39240848bdb0586244c09a449b92de30440048b4b006a02fc2258c4f07560e7c37687210935297e2838b0e92df02fc4b7844b189d25be4b780bf08e23cc2515c53b07e125be618896f0b36313a4b7c0091696304401a83ab073e1bc433983ab00122d2c48a8b9f00fa304401a80bf0cf6054c25d84bf0a7609541f880a7001e007c0c38189026a0adc5fb400998920024627844b017d10ce2198726923712e425d8439881e12ba004c0bf0cf6054c25d84bf0756246c373870d001210e4224803d1882113c4b78c231de604d221cc3ab12361bb43908187093602fc25d8449188211c41128c3080130eac48d86e70e1a398c05f84bb089231041128c3108e210e421b800909aa0f724b7c0bf0cf6054c0e78633055e0ad42d78bdb05aa1cfa48dcc110a2b00dc1cf43ab98220fcc1fd8b3a808b011428a83aa92272de401d8229163902fe60880bf07e62ffc5978c30817f304401b80be8b37102c5ff40bf98aa246c2bf89130a060e94376873b0de21a7c339867b097212f405f859b0b422b746278c490bb211b45ed8ad114be12b459f896e8b3702fc62a85990cf612e425e8c4908da2b8a05fcc55123615fc4898503074a1bb439d86f10ce6166c2cf8add189e28ac33d8627097218cc79e81d902de0d8c0c585e7017e1b6c7a58aa49457189c25c863314553cf614c840f08162d2c618807f014e0d845fb8e9983560dca56ec4bb097e11c424b8c31122a2ffc206853b07e22e7c5a5807b04aa029a48dc91318aa140c1d286ed0e7612f425d8c41073637745de8581088e312448d8a5b853e167a48dcc4f18aa160433d846d053e12e425e85a114be125c099896e922719ec31384b90c6612ec62485e715ca12e425e84bb08da2b72488c04d1cf11a4e7d086928cf73044624891b122630c4488867b039e12f431984bf089611246278c4107f611c4227803718460e7c76186e716f21c345778bbd1c920b5c0b28e989237246c5a584b90976296c627840f035212ba32dc65b0dd9296e6088a5b0922244c618891109720fec0968a511e7a315252dc49118aa0fcc6088503006e0e94376873b14b63cf614f8bbd1e773bec2264a5b922204b40938913186212e425d8a5b177a3bec6208e8988e2298252dc5810b42182c744491b9236296c798c4491881296e488844b182200d44898c31189e0ffc33d81cf097a18cc25f8471025a31242278c231d860e7c373870d15de2ef4724858905ae0c1c748491b9236296c6274f0f87fa0e9252dcc55122630c403f89110cf6189c25c8633097604b42238c11188231242f383fd006a140c1d286e714b610d47878ae5097212ec2cc8ae69e1f12e425d8a6094b712fc25e867b089e308c7618b790e1a15fc4898c310726244421e8653007e010473c8b1d0a1605943938bdb07ae17641518a5a92373c3c4898c3107fe124462a891b08993c3e488812d024e0964744c37317ed30ee06d8270923712f425d839b1bba2ef460880350a060a7c7c649138976244c1128b4a9227244c4884915897612fc049854507e1244e31384b90c6612ec25f8bff0a760fcc61d83f1182201ec0498035173e0e7c37886730d3e095405180e1163a05945ed85ef0a0e2c3c10182f7143d24466248c111226315428186330c4e179c4888915095a0fcc48d84b91d12234448c85d91d1e2f6c378869f167f0a641588bf706ca2c3a489c44b1229244625c891117fe30c425c84bf167e0f544894b3f897212ec48b491592363cc478789151e762fdc1b082b5167d3cee25c84bb122a3c3c19f859505b6245c48185f91e33190c1c38f150c193c3e62784b9097630e462a8f0f167e3c640d38b4b053e2ef47988255173e0c841b54f31897223b248dc4b912353c667878b3f18aa0a945fb4f0f989e12e425d813318713bee25e84bb181d3a6674c8b1c9de7007c00c81091cf22ef42728aef07e211c46184eb3880e0e9274cc2291ec13a2648d88f90b32246248ac4b90c4e18cc48a85e918aa2f6c48c85d91891245662784b90976245461cc8d1122e125c48d4915922a04cc59fc4b911f1245633d8bdb039e12f431984bf05362ef47248c4908920b5c7618c41089e308a33dc4b9097a19ec48a4b3b97fe30c2570c0c71e6119ee33d812d17b612e425e8a5f0c4e12e425e86330bde2b8417b89c08cf72cec1e881650cf52cee25c84bd157d2cbe1fa8c3a8cf712e425e89148cef173c25c84bd1d31176e25e84bf169613fc5a18b3f1d1219dc2e785dd0bb62cbc15a803707461b9c37886bf0cd62cec578867b166e3b0c5918b2100820aec02f8153062119ee378866b0cf52cee15a81cf097a) (ReplayFast.packedGroup 6 0x2e01980090a02002c48a84bb097e2ffc29d83f307e2003c03d8017014e095412c8b8d17260e9437886730d3e19540c380a101b6038457c86f90a02073c3198b85046a0814151829b17422e0472482d7024e3ada32ac00917fe0fcc2808915171a0e94378869f1712189c319874b170a195411a820505460a6c5d08b810e5316240c4c5ef1d21029e0058bff07e600cc0048501014e1bc41d287291809029e25d800b097e14ec1f8801f002e01ec0078bff07e6166c01980090a0219cc34f80a70146080c103839d030e036c11a822b0532245c1b98187026a059458c81891609245e25e84bf16b62c0476187fb878e01ca394c4bb001612fc29d83f100f62ffc2cd80330012140425e8c0d0e5219c434e8203073a08d41158b091792390c5b1472988620fcc0198501014e028c0c3818917c61ca43a58bc9046a3a9c1014729897212fc2148a188e1f042409a43d982060a1205fc0bf0dd10ea62898041046208521cec5010739002e00583a900660f6237cc16500dd0f66225825904aa0f6400485010e521ba437d86f917f206ac3a58bdf09aa08d45118e9d0a261bf237cc6ed0e761bc434f80090a021be4387874d83561d2e15883728e1f1ba437d84bd097e1d2c0fc870f14462f9c7618b5f0a263a723a5c44717da15fc376873b0b3e1c3e2ea8bf08df3002428084470c4e18cc2f486550e1e2fb437c8bc48e1f06ac1b884d501ca0a8c14f8b8506422e9232ac1cf0c660a6432a8235045608dc5c28bc516b62c04156804b04c60b5410e43d98012140422386270c66302412c8be30356112c60a85e7181615fc2ea870f01ca167c158874b17921a7c1ec470f85320dca1d4c3a90015126e29e824e8753111c2258033001214041d48c33182a01fc1fe87290de219cc34f80a30406036c11a822b046e2f7c5be849b163d0ea601980090a020ea438787290de21a7c1038299054a0a7c74c8ba88e1f002428083a9180230242188bad0726040c2c1829f040e1a5435d8727050a14cc29a8317171a1d345b1822b0e1d1fd629a87268e533c3c1d28403184d1be62bf82a308b10ea601980090a0204241d486f905561c3c115823716c62da457a83fd00fe00ec0b28f0f026a1bc40c38673014d1be601980090a02073c313863305ae39242f486f917922f345ad83fd04563c2a37cc23512ee2614173897a875300cc28081091df607dc04b81d3097a072c25d84bf1d861be404a870f046a08dc3948bc9179e2f345e58b01071e0ff403f803b00960e9401486e70ff61fd41d487f68e530aac31781cb05863b3474c833a8e1f12e44c146f9897e12f4761853d04c61d34357832100f6005c10e82c3050e09c406d870f046a1be44c08be917d610545f3470f806614045e48bcd07fa294a37cc235054225d233dc5d514c5135626a85d70baa2f5226acc4d0bba2f7a21ac4bd097e144c2888b691d86305a003c4d5099e001a1d4c4350752194a218c4bd097e144c288804596c63b0c5fe400b8862002c00486270c66179c0228c01182a302c2ea870f16c619ec28985d509fa0e4c2388c090d861be42bd87290df61c86115852c8e1f305460585d509fa0e4c25e84bb097e3b0c5fe85110cf611c4604839b1bba1b0c5d686f90af61c9c3a18a5a8cf712e425d8ae48cef12e45654045801610c400484ff006a3acc37386f11cc21a7c02286770bae17545ea867b0456195414f8f3b176d19ee00484bd097e2dc476183c701ba2dc46158913162e2ca420a8c348cef00d427f8eb30dd21bec387867a81bb12f425f8b711d863072022c009008a144c28886fc808b0024626803509fe3acc3738e631866037437486fb0de219ac730838f0cf617745ef844d0d86139c39083a70e4e01145be83c70cee244c58f823716fd244e01d81650be3012c03a4045874e12e425d85f1008a11b41eb8917158605941e64721897a12fc58d8c248e1f13fc26885130a221bf42268035097a12ec25f839b1bba3acc376873b0b3e1c3c761829f175d1c3e14f8b568dfb12f425f8b7d1d86309237cc4b9097e0f5c56c46c3897a12ec62940dd897a12ec26a857b01ba314c621467b889a12f425d810b088613b426f84ff185d10c60058009097a12ec62884fd0cf630342188c3f073637745dc8c450b021754356c29f1da110c600584308cf700d4606443b897a12fc289851116ea3b0c60f44378a7a1532103c5010066081a1ecc2350ca90eae2388aee817f1bec294400b8012112405f843700fa0eac6228c3f185a30341ca853509fe00d41fe83a50dce1bc472c870d0cf61a3c5dc81030b0610ec0058727089e00fc2858e79183d0eae0048449017e10dc03e80970396074c04a86270c660eac6148c2b180213fc01a8407074a1b9c378870d0d3e1ab426a86c3176216241578e910bde39d416d822b07b11b0e2248c29072a30ac25c84bd097e040c577843b0016113c01f8c171cf20e5c76184eb16d20104588803b0052104408f896d092e2b5a356c70d1cb20e5403e867b0d1e2ec408185830876002c393844f007e142c73c8c16875714d41d58c0908e2037437e86f90d5a1c3c5778bad0cf61a3a1d5c53507fe01f427f8035074a1b9c3788e590ce619ec12a83ab014e0adc0c3836c8d1f162408482af052919ee18b82551d3510de25e84bf171a2e445ca8b99173613fc01a84711e1e)))) (q (q (ReplayFast.packedGroup 6 0x1342198af5005e3b6434e86ef074610c207ec009097a12fc76182170a222ebc14f84bb044a10d426884cf0c5e072c19e8b8f010203f45f3831904a6090c3548e590d2a1c7207ec2b11ef5029e25e84bf180500160058009097a12fc00285130a22300c00480050a26000428886fd0a1e143426884d30a16133c15581090c4e12f431984bb097e00f4112843503a603f40d3813502ca179c0538b6507a20ef207ec50105563bec31781cb09620cec76682c315d22dbc5b28b5316be39e40408253054a00fc026843315ea080401786950d3a1a6c32e8e590cd21cec07e81011d26090402f805d0636030c0ef868d0c3e17442cf41d38012144c28886fd09a6142c280853d047a021c5b2824f1cf20c840268b5f08662bd4152802f040a1a7437787530861001600485010556042477d8001001612ec0e98b4f188600f41128c33061e2df41158215026a069c0d48c5108e2001429e8087144e093c12e828d1c9a0aec10986a50d7e1bbc398852b0ae215441f98e8f18290a36146830a800b2fe477d8c43072a18bc0e58ba1067614d412982950af61c9c34886950e22080c002843c842b08ac25d822518663bec62183950a02054c0b28b1f005e010402f86650d7e0854590825d05763934513857b0fea2e82187c4bb044a30cc77d8c43072a00f400485010556042431781cb04120b0c11e86fd1c9a3b345d0833b09ce15ec29a81a71d5a1c9c09a8b1f0cca054c11b802f16fd074e00086270c66074c1618e4d09ce3ab42f380a785860aac76684bf097a3b0c77d862f0972072c25d80a706760c3c0d3843908990c3e005800915e22cdc11b802f061e054c188430f85560c3a053c00b047a029a188cb73168508f61618e4d09da1b920e9c2ab0002002c00486270c66074c0a981650bce120c219823d0a7a289c043825d049e0c841eb8311005e010402f82150d7e1992188cb1706222c12219c22b046e2bd211ec4bb044a00242808efb047a2dbc5b48b5316e20e542bf85350cf508f625d822502ca054c00485011df608f42ea8b99185630f458b83930a6a15fc01780410d2508f60b28efb001212f425d852d0e621afc26b82bb1642084c4c289c3138a1f8457c8b15047a10ca26bc2ab0c5e072c2c48ecc890714045918b4315e208ac2ea84d687af2d7c5b88311854a3dc20e9c2ab03a63bec08483dd00121404005831107ae042477d862f039612ec01e8225026a069c19d82950af616845f683950905168625c82a504a62792241c50117d22f8c29a803709050f5e25d8b27172a00f42bf81350352069c5cd8b89054a182c11283d717210c460058a27014d074e15581091df6002c31b81d3097609b448a831116462dbc5b4803d026a06a40d38b7516be11c4152860b14c90c4612e80090a020aac00086270c6608ac2d085d50bce14b439886bf04260aec18845a1801600245a182ab02123bec01e81350352069c2d0857f1879168628085a117e2182c62245a1985612e425d83d7054a2fcc5f6847115cd0f5e1c984bb097e16845328a5d0e860f5c39345898d7a0cea21dc087049906262c48188842f14f437241898c4e18cc0c440018012189c31980010532085c1ee844b08762f5c14d8729177110ee2258c0d006e14041d186e70d7e1af4225843b0c5e072c5f9829d17721a3c724833b05760b0c29e8087049a1fec5ba43dd8016029a10bc0010012140400584bb014e08944b78217086a300401b83a30dce1bc437486bf0d3e1bec5118bcd0d7a0f745f4822b053a080c5d882531c922e4415d853d010e1b041264a23886a0a642808235053614b45d885cf192d25be25d822509220a6400485010892189c3198c09144600dc1d286e70d7e25bc2f78bcf0536325c5da496f80121af4224862f03962fb414e8bb50d1e392419d82bb058614f40438b6f049a144c3fdc22b0d83097410946bd834e1d2a26bc02f00823a9210bc4710016029c00084b909762b0c01e8299097a12fc1e383d1072e3b0c58d804d09d61a8c26b821702ca03cc03746a3807a18bc0e781cb0c6604243478e4900520b5c04381650676069c09a4217842e0a6c1508ba8842f2f1414e8ba48003002c004800114a62cd42e78449097608942258c011812303423882170d4630142248c0908e2073c25e8633097612fc1fb8415149e2ff415782b51d862eb416c8bc916c60af454046a38976089460084710862140425e84bf07e6301420a8bfd1d862d8c115852d0e621ce4731870d0d3e081400180051691085e25d84bf0b5e295a000ca5312de1fec00485010892073c319843118122d8c52d82d7179239245d6858302060af414186bd0d821a8c34d82170002081252dc2b501ca302c52d815302ca2c2401780411ec5296e25c84bd11f3308447c496f8892294c60484bf097a3b0c529896f00162cd45e48bfd097608946008009089630342388c0b097a12ec2ee844f15bd294e3fd80090a023e6a511cc3f07f630a24b7c7fb0012140400580a71f3612ec11282b5089212e46008c0908963a2460647fb8016002411a822b046e029c01e87fb15ea2d6c0b280f300ee01bc02683c68ff700f425e84bf1d8625bc58080f300961fea4b7c2b512dd26060b2897581e63ada4b7c4bf097a3b0c25c83c71495245e76183c68cab12ec25f808907e1176e17881590d020e22053c5db1669) (q (ReplayFast.packedGroup 6 0xef24aecaa912ba0d445434a77827604e453b481995b22a023c7c8191c7e039417f878e9033206443282f90f252c3648181d912b52ba60ee83551e4a2ba2042c08501060752585c05107812c2604781d4960b04640144b018736113257cc00d002e02f22c9c14f0b260b6257ac4a91ec92bc62498e7695df3c8c576ce4f0e010bb63c982ed10552bae58d83c68e0b143c38286e095d307741aa838895cf0bc40724ae5837a119a571c2d505a6052c3894adf807a04d256ec5370a990c3e2b5830e95b30e6c1cb84628b2707dc1cd859309f11ffe3fe87ff09f12b4614482d4950305342344a6f83da1322536c08b049929962fc816f0c1e298e77e818a8ebf18fc1ad81e10ebe298a38ec13b0e39298e1ad82ff0e49177e3a887470b32177a52ec63f1e960d5c2cc875e94b70d7449f4a578c4a18c43a94a53813624d2527c2871cfd288e0a782d893f305941e846198c4a18c42f345df8c1a18642ef49f38376122a4c8c4a7098125be0e282d888b716d422d474f8e8e1d3a48acf151ced03ae02180eb1f4d24460828150848b3964122486f822207523fdc68102ad1d7e3af86da8feb00bc1ce80430bd91f860a782d685230a4434a479d837a11a23cdc1bd1cdd1a8e3518a1e8d830444360476b83ba0d7439247538b56179a337c0331f2e19bc101419182de29b473b418f831e06c40c8474393223a3a394c6470e391c9e02982228e3b07847844693810a1a4a388c18306791c3602b87128d23014c34846fd835a3afc05d4031808200c2350c51307521a84295465d8c8e078432e46e5830605e41b846c186460a52359c63f0b32177a356c00f002e01d2354c5b702721db2351c46d14351a4e0cc80b4815300f405446918592088a33dc085033202f233bc6dd027b1b2409e465d9e9a3dac1c4434b864e093a084c109052506b60d680ba821f041409a40eb9d460172054c1a7026a007c05a40a5821e110a001c0a900060292018c03100ba03ac1d0434186960d5c1a089f8869727cc1a58a028cab021c05c463d809a0f0231bcb97074918764d483651241174600b824c842b190c10a45a189fe1aca27ec1e31ea90e4e1c98e6a88b313f422c43d783a20f5a188c0370621166e2158f10875b04441d6431b8a020c6a2c4c0f31e0d14ce284854c8a4b0ad4585451186fa2db2287c0c71e690e76017839c863b0d4418e450d894e130a26bc1dd1ddd134e067876a89a3001c5bc44b183ee07d4250c36b09070dcc0bb833c88e7079c31e44718b963a0a21ec4a1117d10e602a83be886b01440ea443383ce032c0ea4431860a087a1efc0610456089c5ec43d795da2cca1d6c1cb0392163414a415983c205621c8c79b0f3a13e2153c27d054d0c3e2b384f8851b127c1ef423d810e093a10bc1eb0eae3d5c25d8a6e842b124c2fc8e771e921d840d88f408427079c0598e5283a716bc22b410188e6187433040a78a1210da022c5091d2200fe276854c800f2dc45b18101008a03f4313863309fe00dc0058b23000e2dbc22485e7014e19da003c391097a113c437887107461b9c730870d000e0eb4393803f008615fc2c18af516fa2d5c15786a2838711142f34101808a03761d383c6814f2df42ea8b70808b037410a82370a0212f425d80a7042e0e6c6ee8449047a1bf4022829f1f35029e00580a701ba0854017850101fa0e5400086fd0afe0a345b281d30e4e1a5418d8101038608f4273821283a714cc32a81d3182d0a3600086fd0afe0e5400580a70a02037410a80fd097a12ec25f8ec3044a2da41eb87270a6614d45a98087049e0a3434e86ef061d0a3606e8215005e140418d8101054a08f4190828c87af037410a86e7061f1d4c022c4bd097e0112146c4bd097e0a320c4c4db09ca153206ec00101b905560d38a6881bb055427584e909ca03f425e84bf0dfa13f418781891d86013406e8b630baa0f5c11e80370d590f5e1c7800b014e00ec0848655006e00a45b483a3010e1b9c3fa8b52861f12f425d857f0b02085c6ee823c83132d9437e84fd02aa139c27280fd0312002c05386c30caa085c60b83950e4e074e29a86e5171d0626398818909fa03f406e85d50a59070e14f82a3047a074c1618e4c8313002c0538b65046a26040e9415582aa08f40e181d3061e0a641518188861f24445fe8155047a070c0e982350a02244401b82050d3a1bbc18780a71e1e3acc60b859b183d0c3e01b8501122212ec25f83a507e60fac60b83f5183105564888b650096073c319827b02aa0b54111415592220552121c03901e601ca0aacb650016260405340fd8a16144c28880fd042a24445b28243047a05540e983c71225090e28585130a2203f410a82430532070c0e983d70313062437e41c392220c3a0aac29b048503f621880590a22144c0e786270972070c31980fd03a605a42f781550bba2462218c5110a26037211ec4bd097e08f21ebc2a304850c6e11b82048623132c2688ed107461494786430f96ca012c592428d97ce3b0c5af424381fa144c28881d3046a132c7cd8430847b2ebc7618b56842f12f425f8b6f1d86306a10ac4bd097e2c347618af484271654313863305320a8c0e9821316ca0b0c7b94213897a12fc1de8b131cf1074e25e84bf17963b0c5ad4101846e3b6207ec0050002002c004850b0996144c28886fd014e03f45b28b571cf2) (ReplayFast.packedGroup 6 0x80c34e86ef074a0fcc1f58c3707ea30b2361c6c30899260620a844f15710f6e0058b46810f00046288087173609545a383db053e0a8c5dc800517ad0f6e5cd84bb044a30b429a8081186e12f425f898116ea3b0c60f8415181a0fd41ed8514930312ec1128c2d186e26046068b1987ea2ed24c0c22b0011021e62889810012002c5a38087007a069c05e83f3010e126c1908c0d17720a7c5da82370b122c624c0cc510a0a18bc0e58bf304b20a945a38087144e14f45a0824f04ba2dd419c800901fa08ac0028bd70bae396c5bd4725801208d411b822b17ae2c64003800b13022d1a2efc64305e61c9436e85df0db50a4614882029c0716fc2314de98b56169427c417d830205f26a1cd430c19130e25384c29bbb129c20b4a858c1e3c545424dc989c6154a6b4c5090a95353628485529a93060c30383389a871d8c371838a8ad72acc463842b15910ee62b583b90841325e1cc8509192d1d9e31286230ecd05f60be802895cb079c72945b98b7216fc57243899e2e0e22617cc2f09f134fe29d83ee9a0b060c78245ff8bfe180c27c4cb78ac63992654c0cf0841328601a83a4993b098c3864c978a7613e264ac5770c751c1e07983d08def1c1c37b4c858c9630ca350c22b0d4102e61d784d28113022401e80b898f31034639c089017131c60d480ba98df097413a4c6d810602247324c6b821600a2141c583050531a60318ea0898b19342624c678ac6392c3574b6196c22aca632c3810b8218ea59cc0931671315602b8c54898707b42614c598b7e17a262bc09d14a5315628f83c098a7171c2344c4f86523b4a2c5c58f0b1618ea625c5c30c76163c235431f9c9e0c7a461c9071186016c4d54709885e1bae38486ea8b0f161c2c2863a9893076c1b28099031931160f18c4386b60e2a620c11f026203525eac0c71d712f465ea8bd103a930fe2de85bb09f108f629e823c987b15642148574986b16d423685e0860f0c1c77c4c338b7e179a3b3c3af0ece073421040e783c6016c7a980e688b704ec236845a98632d440724c2f80420fba615c38106260f7a614c5bf08d1309632684c0984727ec17e8a0e9843146c31d4c1d8246045c1c180d503aa05d47894c1b83e609b2028c051077d30660f1838a982f13bc270854c8e2f1c5c1c34b7f949a278c4fd8357142129365bf8a4106b629325bfc35306c22a724efc55916fd03a677a80e8808f01cc023804d08411d564ef875513d1304602680728d6f076c1b280990321097e2a083e883670d0c11d86490ab61adc12f81b3036a3c7a35bc6b70d6a1b3c36c831f03623b825b3c1ed0b7126a65b381fe923f0d1c48f499d924226a41a8899c981304fc10b4aa38c8a2a8a568c5c515a10c6e017831a8fc3172c3f0470d8a3e1c325c7c3971ccd0b361c182cc94fb15bc2b1827285d72e3c53e82eb05fa29c2601cddf045634d253eca7d05c62a6a5ffc235044e352a351c6a311d92ff66ea822b1a652fde22f844c97e308ac69c4bed880e100466a4beb88be110a5f4c011003201d22c9c5931ce12f9e009801b00e927064e389c108da23725edcd111c620ff47134bcf99da09546b64bcd9c2a08ac69f468182b61a041c24bcb809614625e2c1c509152ef61fd8d04976f09546b34bb58a0e2ec601b8f8a975f094c12c8cb69743140c7474b9f9c3608ac6a14b999a7608ac6f84b95995208ac67e4b9385fa24625c8c1ef1ca52dbe5b78237045235325c7c9a3136e0b9c4cc4b89934626dc17f88da966f2cdc58842058a02010c1024b8592f6234c17f898492b7326c1158c6e92a325444ad4b81934625f41ac892296ff3b8459bced7166d2df60408c4a96f309641298ca096e733a412a8d6896e3094c62c4b6f98e208ac64e4b6d845232ca5b4cb0716af09545ab4b0798ae08ac6324a5f960e297a5b1cb6916c608d41138c7296c72d8c6424b69846608dc1148d368a3314643894b658a3209ac3894b63845631a25afc51304562dea5adc57f0a4517b611485ec96af31e41158c6696a72d4c648822b18d52d4e11482371a810f6e73d83da8f471e8c5594b4f846e32525a5ca9305f6241a4fac9f518d92d2669a8ddf04623202586c237045234924fac237045235222f6c041040b00bc2f6820482d304fc0b4466f8a0e19ba4a7c94f12b227ec1a68a8291a32344586494f929e0d641a289f4929f24d41a1894e93ef078417f8b1092a727dc4a0834312a52d0e009802101792cfe0f0890a8f4738f456442ed85da1e8a59dc5010cdd2c46324838c85db2c4417f82ec966f19242ba4a91881e03e24fbc359068a27da547c0ad01623952337c2550cdd298e0de81cd01f125ce4b9840107ee37a24b9ce0307ea37ba4b8c397079123460f081dd11a125464b8834706ba25424b8ca8f068a25c241cca630c211e8e41c87a292ab25cc1a3835d12a925ce4b9834515212cd60f686251cdd2cbe1fe8dc8964f07140e68095027d2c9638b86b29647026c2138ce48edb12d42da876c95db2bb47904aa78c8e2a9a590c81914112c760f68ee6962f37542ea8dd6962b374471c85d71c6d1e763ce8e6e81e303c402f4b13821611321ecc58107b10806796820096230bb41738790954f18fc553483990ca0b9441c4a858c8e0e224adc95b150a0d445534b0f8a2e0f12554c0cf08392a8e3238aa2950f11c45044a818a2e))) (q (ReplayFast.packedGroup 6 0x9641298cbe905712443dd887f110e20760ee816f1f0e135a406c1cb0c75202e27984e10b610eae01b850707551fce1cb83c710f10eae1fd8aff07551fc615b83728faf1704169465b8cb63a3a3dbc177066913de06284f7103a2e6c402479394562f6c71083f919f11dee1f9872f89c213bc2a9471b873612a422647039afe0a7c6f0468d895a113227bc0c3018e1dcc261881c88ab213c126415992e2056427b84550d1a1f5c367c2291a951a3611b87d688ab25c44ad87d682b325c43eb815908aa11de11a8c9a88ab0e5c64989710736044c4388c9908aa1a346408303060a0a843ca887903c2191c4a4415992e20e5c1cd811310e21a34367847706060c14150879510f2078409d8647071a1b7433f815888ef25c436787d7072e0e646e58dc516923b145cd847710d91b3e11987d68d1b25c440d87d703f21fca30fc55b0ab220345cd887a8a1f18ac31085ea89870e5c1cc8aa8854321a442f84c30f6e0a8426187b70952130c3db88bf0421130e428884f10160df4287870310ca20ac31f877b10be130c30f872f0d9e3c8c3f8461f896612dc42d828d10a9130e26181d70a1e143442f44c390a20e6c1cc88411a0a216c0b7870310ca18fc415884f10160df4287877b0966187c42f871b0d1a218c42b813b09861e4a431c137183d21461cc839b0bf62eaa3bdc84f10160e5c1cc85570aba106c42a47038e06217a38dc84f10160e5c1cc80c3018e30cc3bd47038a1e061c343c64d094e2c74603450f8422217c5c588550a1e1a1c3bd849d1ec91a1e1cd839910be08445c588550a1e3414420884f1016031c428849903b6026c21386868a1f216c4288499109e202c1ea867d0e361c0c2878427084a1dec32c886297170e5c1cc8b8a98672aa442a484f982e09bc4274995932a2282616c2cb0445307e1cb839b08c92db611b8b6c983b0e5c1cd81390276306e41a8c138226223a606c4110a9d2f8627984e107362f842264c099d6225c2603c027002a0e6c22685af02692dc65b88c5c97e72264425835114c926563e2849711311a1e343809b132920ae1cb839b0b6e16d4415811310ad2f9679f8023002a0e6405a841097c304cc2d84bd7872e0e6c0a28464978f16fc56c484f872e2f1c1e5884e978f007400a807317730e5c1e34b9b8ade2e6a5d5c8410bf2341442d4b9b872e0e6406c84229717158c20d42a19e7e305a0cec1e51e8d06166eb82a11c1d0046008800f033a0612576c40b1cc91c061a88aec8dd71bac21646e58dca0cac7434347868e1c025bdc0671811265e28d85bf1f050bc617882e1132d14de29b85390c75262e17c898a8b270ed42e5859296ef25cc7058deb080e33924aec66703fd254e4a9895c96eb05e43044b478c6218942f74a2981a628a2599c1e5183903461c180d101220752597c51b0b7e0f12584c40319412b7e0d38ade948f00d45234ab98b820b6237ac40d0de92a862138aa0947b140c27f8de4946b37542018cda946300d427f85130c6d28ae51583f507fa3442515ce3108063422514c3e71cc9197e205865e8cdb141c7cd44cd806a01f4051866d0ce639643788241099a0e921edc3db0145288e5a68b6700dd27ae0678cb693bb37a461949d592fa22e402d88e893a7172c51149d1875e32a24e7c513045d07fe0ff8ec29353315c45c454581261514126425f88f6097a183c5c1060d03a60f18359013203a24cac16d06a206320c8c49703211fd611b87f48e7b1b7c39e8c3c8b0f00042c34979897a3cda498c2690e25244623083c4914f0c8c14b45e1807631aa144c64302de125c57b42318b8a0b5c16c8289062908b611682310bc121be32087008ba3087c10e84e50ba102262068088849309240458b088f3317042f747978f321e5c014428382060a0a3f4ccad07ea32aa34dc91103a918a62788dc88b3b16746688cd507ea334a2cec59d1b720fe46db459d88062cba2a5c403006a0e9451e80a08a4b28ac208439595b2119c0ea810b1eb90da628385011b810b9e1ea8214857b37dc70484151c0109fe27884e30a95084627784e10a95083e0fa8c1a83ff39c437941d188e21c343f041158702051c43785c105a903fe0e880331f4603fc08a897900c20dfc1c08ecd175607fc10789dd053e0a6c6098bc70a4a25da107c27f04fa082c10787e9135107fe1c08383139e09f44e841d181fe04544bc837f1666074451a8bab17160c647bd8be081ff25e431481c107020e0c5a380ff17c22ccc51a8369171608ec5bb84c714510456453838103fe04545d5897900c20c645f082b1178e089c4bb41ff822a2eac03082bd178e07fc1588be083ff2ae44bc4115853225e4030837f07020e0c08a81d1180e00cc1ca82ab055a2f941578bc717c215ec2768c13044e092c28281ff17161a5434d873b12620b9c10889d485cf0d1c173859c92630a641c089ed068a0d1c498859d024a3e7c4724979932a01841bf838306d2274c105897886d301841bf8b4701fe2f8459981d1034e2eac1b482bd05622f1a4cac37f070227ac07f81d1132a2eaa07fc0971efe03fa4cac38106fe27ac5a38be100c228c41588bc7044e2652518c38106fe27ac5a38be114620a6c14f8bc71606304a5a3c253114d2ae618c88a79efe2e2a392c5130a550fae0f081e3114d0f6e51e839e810f3034283803707b6021c25d84bf0e4a) (q (ReplayFast.packedGroup 6 0x22841b1827d132a22642fc818b0d121d84309418b83160a8213ec0b704f60ad426288a1055e1f14096882506c60e6c226859509e6009c1cc8d0510960a5474f883504fa0c7436886c5054e0b7c3ee42b584f60e6c05b812d10161132157c12704f702dc13d888f055e3d645f042af816e09ec15084ef09d213842798391004e00541cc839b0f7e1134603813511260ad415b82af05fe22541ae8da31b4e35d46d783ab1b5509ee05b827b180e0dec23687f286f72ee43ca427b816e2f8405b8f590d3102de05b86988423031477f410194de09ea05bc101042219640118015094e02da108c21106f502de25480b686f70dec25484a70202008c00a8b4d016d0dee254837b094e22121bdc37b07aa040423684a707910a261ae82888793009c00e8023002a02dc3cb877510d50dee21184a910ee0e5c1e4837b0202008c745437b8846061c255837a88470e5c1cd8465037a2b643118101004639bc43b858907910f5615081010352225444787bf06ba190c27784e909c213cc1ea839103c204043df8097093a064444643d5911e04b440f8b671126040404b8491112a114c1ab859905e6191c1cc839b03ba2ba4542816b02de17cc247888c8203040434c437d86ee0df4427881485db15642ad82bf91162e6c40a410197720404253886a820304041088a6f057d08461f98210857f0bb413d84a710d6127432c8b8b10e61154436877d07aa026c15f42ed894e084215fc39707320e6c680844f1a0d09ee1cb86590d8d040615f810104f61dcc176437b895a1f1213dc69917ae009c00e8023002a09ec253879684f71a0c25381d9072e2b643188399073611940e68423038a18ac247837b037a188c5e3888510fe21ec44384b302de18fc2fc84c91dbe220c3bf861f018a1aa2080c397057e2b641cc839b08ca0714315848f02020fcc25a851104f512d638c82be84f70e5c1cd8465038a2b64315868304f61f14099882504fa06ac19c884a88ab12a43dc42bf857e1154449888f112a18fc19f84a9094e12743df887d111a1fdc3c081db0136064222ac2bf112a0cfc248888f09521934343849d0f7e21f444687bb02de22241ea85730cfa224438f86590d163d9c3c042bf8542166c3df82bf112622542488455111a1274447445586ba077432384550ed61764532445586ba245215fc59b0f7e040424882a1112a09ec27984e109de13a41ae82bf103e11544178e9f07223d2c353852288ab0d741cc839b04fa0b74422876b1a0a1b84446868903150afe1ae85af05720b6c29186a70ed5040615f8455020212d22cdc4a9111d040622a859b02020bb63e284ad1101040608084550b360bb43e284f309c213bc27488a1026620941b087fe8b37129c25486610f1611b43e487b9169a302222ac4550f62166a22ac6cb08aa166c23687ad100a1e243d2480587e619823d6c4a70f12221a365c4550b36040440242ed85da1b2c1fe87ac900b11b43d0839707362284402844b025a20942cc8e13089e37ea402c4f309c213bc27483650ffd166e15f8101111e2254253887d0b361e043fbc6590421166e3fb88910b362f74427880e8fef1fdc40284a710f91fde1b287f6900b2e2c591888888ab0afc08083990d321154449864d094e127443e8895111a1e243dd888907aa15cc6718891013619643c047bb97363b7c5c5880f0f02166c448478986ba0a8222ac7b10d32129c150835d06aa221c451864d08aa3b7c04d87888f631a6408082ed0d961eb41fe849d094e0a840c3882a88ab008c277839b08aa113c67b8a5f06b2094c427824d1979115601184ef072e33c452f825306b2115465c47ad872e0e6c6f6844f1bcd1dd603689708d970e5c1cd8ce1089e339a363ceb107911a661cb83c710ed14460c384ae85db0e5c1cc839b1bea113c6ff42bf857e2f1c1cb839b08ca2b640de86231cde227215fc1010e322b642d983970736044c5e38bd708ca0bb409b8683057e1b1c36c86cb039a0e643188423038a18ac24787a11132222c3ba87c503b205bc34c851110291dd62798027073212b4099888108960a4c41283d51b320a946c24773894e12a43dd471995b2188c1cb839b0f36119234cc699109d1a0e1cb839b08ca06f456c8623022620d42648edf1d8e129c41b87750f6220b441e8bdd0b36213c403466183da1324108460f9abe095466e452387320e6c760818b108a341444644f78c860e1a0c5c1dd02de062a25ac88f08a712a43df44518bf2190c307410182020a641b984ad0e5d040622581ab0922040422882b108a60cfc27784e9025a138427983910f7e12d422b8892896b0764248888f093a223444a816f0bf218fc41c4453889606ac248810108a204b415882ad178e0e5c1cd811308a621441768d83198a15fc01a85230baa3602229cbc7072e0e6c08982ed1aed11460138015026a2f5c40f4101867e13cc013801507320e6c42b82ad0e1e1eb414a8d0510421c640b784b5072e0e6c40d897100da1dcc0ed84f703161a0c080866108a2114c70e471986ee0df4427880488a70e5c1cd885b1a05040638c84b5089e114c0804857804e005442b82b1026a206c0b2897090af215c1cb8851089e35e46cb80370bb22d6a428c023073633246be88510cd9216e04c8a5e90af0e5c1cd8d93089e364242ac09915ed214652f822704aa34ac5a08d529083) (ReplayFast.packedGroup 6 0x144c5cb851480e30ad418f82a706fa02d40b687b50f6608ec2fd8643068e01c478d416d82e20ad418f82a706fa02d40d9883f047605b479186d50da61b3434486b90eb63124437877910c20bb41ea41b386fa02d415384d70db21ad436d86b10d9a3c8c0d986e10d120c7c1be8255031d0bb60678e510c5106ce0b882b5063e0df405a84e309e22b84421825b0a9a18a476d82ec82e30df4153831f056a0de405a87b50f821ecc2fc823b0bfa05c40d986d50da61b343e386d70d721b6423a8ae107360f4c4f587bc86f30ad418f82a706fa02d41bc8859108e190c5774379856a0c7c153837d016a17e40b78379107e08ec79186d50da61b3434486d70d721d6c624847510de1de41e9886113d60f56570885286f30c7c40e82a6856b0c7c15381f703ea008c19a837902ee0ad41ea883106f61eba1e4c3c90f850f5615a82a70c8607dc0fa833503760cdc31085f302ee008c18f83d51e3618440ee87630f4e1b8c17184f687ab190c24884c704f61b6c3a387c30c220f2624b8896856b0ad40fb81f5066a05dc5a181bb066e188420784c710b90ad618f837d056a1f4a18fc2a706fa07dc0fa835b06ca0c7c3db87b4854f0df40fb81f510ce0a9c1a18359109a1edc3e542a786fa02d40fa87e30792082c41d8379109a08ec15343c98fc60f243c3837d03e607d46908255194e03cc5a943c9816a097461d439b8c86306426b876e873302d412e8270871732a4292437d8ffa0df405a825d0f5209c405a825d15ea09ca109c2130c5109ee0fb81f307160e1c0f082db0fb609ec3cf437d8ffa20041be80b504ba1fbc3f684d70dc21a2413f82711eca124476043978c9e26421bec80103ee07d419a817706fa1ea21c8c4c9095d0df61be835d0fdd0df60fb81f5066a05dc01187ef0ff21ea41bdc49710390de60fb81f303ea0cdc19a862b12dd0dde05a81f303ea08ec1a78d2085db1ecc04c877684f70b8c75d8832841f2ffc60140b5816a083c3ed40b584f609fc137820f0f06083c3fe885d06ee09ec13f81f30aca07d413680c1041e0de442e81e30ffa1b8433c80b50f3e016c5ab80e2816b09ec13f826f041e0de43fe80210026049c05a87c301320bb21bcc27f04f609bc00d801300b201bc093827b03e607d4107885d0ffa159413680c10f861d642aa86df06ef227c145c643188909fe27184f10a99083e13d827f0516033410786251dd10c7e3f78867069e20fa145c27b04fe09e40f981f50aca193c13681bf1dcd09fe13d81f303ea0a2c13f431d84aa35ba176c1f316da2c1a145c56504da06fc26440e785f6039a13dc629102609ec27184f11e7e153213dc7ab102e09ec1b78023102220241458497176620240ee8813104e1eaa13dc02100260bb418e80b504f62d0a18ec28b0fce0ad43e7427b9026202417687ab03ba0a2c27184f104f6205c2a68bb31eca127c40842ed89c613c42a686291e7e204a15fc1790a490ad60f982af194e08ac67642af83e607d412a8d21054f08ac6b642a1976e3392145c7e710120d6c40b427d9c320a7c6c540238306008a13dc1ef0bed07662b4826c824700540f581231e263d7405580f8803b007422b85c1061506c6145833c82d70ce419a854308750566131827282032b344b38497158502de28985010e41008e0fb81f50c0e0cf200ec64b0bcd005601180b7003a00545dc807302b1008e0118b4d10ee1dd43d0810102a6007400a8bb900e904d61bb816f15f5044e2e082d680e306c418f402783c22c42011c0271006009c011882903f21f92013c4f309c2008c2d88027002a01c408988250e3604d2089c02300e20a843c7816b09c213cc2d8811304f6076444e427b804e00540c3813483b31c6c3e441138c8602dc0ec81130e2e1aca089c4f309c213bc2748397073616d42db839102261e420ecc0b703c2177a0dcc2f506020392038c02300e205ae150835706b61faa038c0710541040605b815880e3008c27984e10b6201c40808b0109461dec4404101804604040938994820302dc44e8825113205ac179859908a21d3c359407189c213bc1cd80710899008e096802280e3129c2a940238e5e01c401181010f8905ae1cb839b0b6a16dc60d4101895a2f82038c023182e193c03886591d8e1dc2038c10101b602dc00e801500e20562011c023114205ac3bd888682d7129c13e8be5182d008e3bd80230f42227444081d90f0a06e440a84c31116031c2ae816a837307643c2863f072e0e641cd8b9b109e222c1ae81b9096e1b6436d874704de226c176827b113234142518487109612243158379038a11ac2da888e84f7125c73b41d9983a02dc1cb827b02d60bb444d8b8b1116157440a884f06ba0bfc3948059079621da0dcc2ff0ed505ae31f81d9183a0df41cb8399073606e444c84a30912121c0b581c50c5617cc235876d111d06e631f81d9183a0df41cb839b096617e40b781b90d521cb441a85b5182509ee06280c3057d008e0c38023002a09ec05e80b5094e09f67b28c1684f7138427783990aa6129c208418b8a4e30d205bc3970736062c23281bd016e2b6431184c7114202dc1cd818b17ae0e5c23281bd15b2188c26387a1178e227422681131c9216541cc862b090e071427984e10c7e2f844ca85b10f8a0adc0ec833917e5062e05b839b04f60abc15a84c50f8a11340968595104a))))) (q (q (q (ReplayFast.packedGroup 6 0x2860b2803b020a0ac42bd8029030e01ec050458d81aa09b22b3c2630a89071e029804f0395068e0e38dd90346159c210458b884a28622bdc03b021d10d60e584b1021d0006000843489df000427745378002176a087c001021d034600080d089d3000429b419d8002067226ac00109d11346000869a84930004124439580020e5208ac001022912fe0008c4a810b000404244bd8002319225dc0011ce510ce0008432897300042c6445980022e3a22ac0011e510f760008f468727000422a42cd80020b3219cc0010ce90c6600088fe845f000475541d580021812082c0010209041e0008106839f000431d41cb80020752052c0010b160292043c03b0df1001625585ea80030f74000808703520012085c8cb15a903f634b86fb1f4d017e2ca85e6801708dc336400987a22822003c02f008208a402f40058002246c043400180021244226800706320a6c14c800b0672054c0028efb0216390456f8b2a800f001400484d50bee0fcc248800717be2f24361857b0bf1001e0e580050012135407285010672054c07e8491039e12e425e86c30726139c2bd8ad11412116411780071d92088a22cc0090a0217dc1f987370e6a1bbc39d8e8f08b2305219cc0010632124425e84bb097e0a8c14d8339178112fe0048319046a18cc00286270bd214042fb83f309722ec460a85d701ca04b448c43198012140400285f707e62f245ef8e8f0dda1cec18c8ba5053e160426a859e8633124479d41cb800a189c31985ee800b072c25e84bf1d860f1c002403f89be00fa002c319039612e44898001001217f400284d10bff08dc4d945fd8972292a268cb1f053e2bf218cc4d102660c62268c4bd097e245c0e5c00103950e4e24886c30af617dc1f98c4d0bf2302a19ccc0f08990c6625c84bb0201072e00484d104560f7428085f707e6072c18c8bf9034e17f460a815302ca3d8458f43198012140426883dd0456072c18c829f000a1af45d443198bee0024268822b07e62ec435e8be28397002407e85f707e612e420685ff0c160a945d88c0103960aac53541cb867e18bc0e58bad0672160411e8b8d04a60c641c945ff8bee0fcc60a8bb1053a00145e045fd856200f40e786330e1e0b6418545f98a063b3c747458983c216222fbc4b90bee17f452881330bf117f62fb84b9137612e42fb81f9142917ee00b80728bf317dc25c84bb15ae2b4c24b896c8bef17ec25f84bb0bf20fa42fb45f98bf217ee1fb83fb180917e629d85f7984e1004600423f801a08fa2f0c06104562fd22efcb791a42095465345db8af232522d6c5470a920dea2d3c5ad0b4e0dea2dbc70d08e116c606980d70235166e66e829f1989162609d85da8ae707dc0fa8d51053e357a2adc46d0e3915560df8e6e8a63274c1e2452f8ae231ba291c0230f99145e1e283c6886b015421a4511892e1ada27cc0991dfd13de06b802889eb1c343338c5489e7008c3e944f18c8239da091c49d098e06f47804117822e048a056c0ad01f1132e29884cb0a5d13be28b8c2089d70bcc592872a802b00545bd44e9802a2cca271c01513b9138600a85e089b300546f444c5802a30ba261c0150bfd05f600a817c896f005462044b5802a2f4a258c0151e7112ae00a8c3e82d300540b4449f802a2a3a247c015164d122600a8b04861f00541874217802a085a239c01508e511e600a8f5682e700540b94475802a3d7208dc015023511ae00a8f4488ab005426c4453802a3af2228c0150eb9113e00a8e54827f005409f414d802a0532014c01500510dee00a84f886cf163c23c8442836711b401240238732084c0d98023016a09742278272804701c419f836700461ea440087f906f61fba227c07100260dba1eac1f703e60c0c75d421380e2084c15881b284270e640f983d501e62d8a0d9c0b504ba01c4139827100260dca00dc0b504ba07dc0f984eb03ea006a012c1e10d01006e1688ae3038a18ac19e40138036004c0f38213024e01d40d98629095a03bc1e3813309d6006c73c807109ea0094271836b0b62008c7a38beb089906ce0d982130036004c511844f00e20ac40fc8822873f00d41cf444f81e60f5221dc5bf17450f560f981f507aa108e11a82271966095469243d583e607d41e4c39b04aa347c1158d5c873732941158cda861b0724406427b83ee07cc186827b068d084e0938071003607cc275839b16c60f5410986290166298c211830b056632141e4442383ee07cc55c43d58736084c0f981f716c60c4c4e984eb00360f261e283ca873718a479f887486fb078c1c6437986b613da1bbc0cf15d90d1e2588070836305ec0d8431f8a362442176c111114d05060a08c68835b103c0d642b58ace28a206ac01504ba02d406a42af85fe1ca2102c23704090a9e172865c84f718ac16c41b39e861ff20b8c0cf1cc905b60fb81f3027204ec3e889d30fb101c605a825d04e201c4248816d1eca09fa0b6c2b506fa02d442e8849047609fc153816d00e20f2431482b5063e0df405a864304f61b6435a86cd15c23b6c4218f230f7905b618f837d016a138c27881f502da08ec314854d1e7e0e640598cb5055e1f6a0b6c629056a138c27881710a9901c615a816d00e2138c278854d0c5205c679f884882db0c7c153837d016a138c27881f504760ddc6b5854d0c52103c2b883f3196a358415785071ada) (q (ReplayFast.packedGroup 6 0x15242a385170ada1d740a5844f029e01a41df85210e421c7228bc04904de15dc2bc80f701e603bc010873f06261044357865b07e612b41b9834b85320f245da41b3879226ca0a6c14d001a06cc2d685c309c2118a0d9c5c70a4105360a6881918a6170c2d640218a92151c0078017003e00843bb8f7f0696150c3c081cf0ada1c6437c85c70b59052610987da80930124034806501de03dc02c833f02920e040b686410a2e02440e5814f0a76154c28484df003e3df40328659078e0f141f28443089a06ae0d584ae82db07dc27982130a52274c3c6816d0fbe06cc3ec4641870200a422787eb039514a627982130f1a0bfc3ef451793d60524024806900ca03bc07980f70af215dc13780211efa1ddc199cf1d0666145a265cd310456370223dc2271a9d0abe18082fd11e5052602485790aee3df40a4853b0aa6137c1578b3d07de27442e686570c810abe07980f700920194157873f0626052429d85530a12183c27d865b01de15c43f7802d08f628d42ea80371e9e1ba437d84cb0a5207e4188447b8cb2024400f873f0d8226ec1d78c2b17f61d5c21f831f089a11ec29b47ef878e01223f6cbed1ba6100c66c414981ee012403282af1efa18a439f831300d203bc07989eb0b3a1ddc01487eb078e0f1432c8149039630ac4dd47eb896205ec1b74777812a12c40bf836e855f09bc2a182ae8d8305446238bd08cb7356412a8cd08be3141c32d42af8af215dc1378c671efe1e04118c777039d012601d86ad17ce03cc07b8059067e01d4026804909a62cf43f583810be208c418c85cb0d82196415747b391b61ecc09d89ae855f1e9c1578a2b1c5a351411589b2855f2abc55a8907152604ec15746c1855a1b023f5c0f304de0c4c39f859d145a29d455a890713560a9c54947e78aca2f2a009c0130fb51f96159830a854f082c15347dd850e0cf23eac24d011e395c35647d184920c523e7c0370a2608ac31b47cd838a0b2430947cb8d6605dc3cf40eb805e03aa3e0c44f027e0c4a309c31303d61db2124c1f500c605840e58249011e184a2f8c5f10f811f2603181730f8f187c1b7474386d60dcc18a816103391bde3a1852884530bac036873e81d708dc0754169807a05a2018c507045200c2216c415085a1bdc5be47c586020bec54d47c386e60dbc15487108f831ab4227875c8f7f082c53a47bd85ca1f423ddc2130fa90d960828028869b0d341b2894d069e25823dcc38106f615b425c8ae28f6f2e4c48147b5967e3c6c56647b39346009446d47b1811e00a23d7cb5313651eb612a8b9c8f57346412a8d7286670e040a785cb03960ccc0e747a794122a1c62a89d28f4b235446c82f311bd0be64c988e105f22732193c3270496092427681450b991e865b183df045e087a1b2c34306b6255a1a6c35906ca0d34545479f8f3e2a741a78a828f3f0d6c1a18a8c8f2f2a641ad8acc8c0b0d94302435f86a60d7c1b089608f2b14e42a9479191a230e44808bb3121d1e3e4878901119e0a24484478b8ada0b523c4c56d1e051e1e0938785825a0dca1a5c08f06951df61b9877d06dd1dce16c862b0ee51ca63c2837289131ca419e412982521222193c3271cae17323c2c28706dd1e0e064846a8e430dfc0e781d583aa1c823c0c6af0dd63dfc06481ca8eff12ac2f34011865611fc008477d85520cf23bdc3f51a151536284854c8eeb02ac25a45438a861dd23bcc10d0cb91c4630387108eef0c7c1e340bd810a02f238dc5871d21157e2af871a8df3005c37c47758652092a3b9c33d06dd1dc6230841903951dbe00083c28edb071c10e476b8ada073a3b1c62b064a0b523b0c3050b4e17a23aec2d705b21d6e15483148eb318645a385a706151d3e2d385e68e6f159412e80b50706192c25581ce8e6b08bc111472f8596073a396c1f106260b240e5472b8c561d4c394c5390e4318041bd471f92f2171c1bd471d895a0dba2e4c3b50a41171666b85d519b50f0627783c08adb17242e2837a8ad3097405a856d0ad21c6e26c86188a8315040e74719839625e40a847178bc617940e7470f8a7a0dea37cc01f02a11b7e12e80b50706093c0a686de8dd70c9c047849a8dbf0c9c0e546d788221542330c66103951b2e21986b288c30154230454d89d215322ebc6cb0bae386c2ec8e148baf175c2ee8e168dab053421c46d3813e027445646d1823a11d2366cda31b4e0fd46d446cb9b6636c42ea8dac8d8f147461646c59ace0fe46b242cf8412018425c82cf09d20dea1fdc97307f637aa361c2230962113c0e546b98dd60e82359c6b90d66256235cc35b06b225aa30ec61d06b20d6c49546b782a2072a1fdc9731c160fec6fe46b386ca2a7231bc4ff0c6d1aae0b3816101091aa6348871307ba2be234dcf7d0e251a666718ce1082a3392345cba308ae142425546878962072a341c0f501da072a340c0b30cfb16bc1b94675898618ea245c17d091519860868150811b024404684ba8cbb12e4149464186d604cc1b7457f8afe362231dc54107e118ce24283f08663139c025804900320c2c1c08f51097a0c6419882948c5f05f41f180948c4f26cc0fc8a0c8c3f05fc309c17b0051118623086aa8c2302441f7460b88662be2302c359149117f61c081430395120e24183368bef079c1ee40d5823204a406a40479952011a2f5c3b5078d176e21f84a31ebd) (ReplayFast.packedGroup 6 0x3dc07780a117ce1ab43bf82b306e60dac18583dd029611aa050c0ef01ee15dc32c80110c9604a413785490a8e0fcc2e780db00ca01a41e3870d0a4a16542f182b306d60c2c32b859302922c0c38b858706520c9405285f3061615c41bd86410a1601ec16d833f0142269478c89c88143127c0508b95071e0d2c6598ccb0f5607e40fd8f4f02062894373820d0ca50286217870b0ce607ec05045258c9605243bf41478a122c0c2e341298022192c13781470cb20f442bb81291d2a12f42cb41298d7a04a20a3c0f30253051c0f58629025200440a386631efa18a403387c900ce07ac32580ef0a4a115c34585ef192e14f431a848f0395149618481611eee072a22ac2930941053627485a6828f051c0f3874b0b99051e0a6860708aa3df4008826f0d0a298c07c8e530a4a044c0648b63167a3aa40a345cd8c0e11542bb80110c96196474a84bd04de165e3d089b2829b196430384551efa18a4008864b04de1a14531861501f2394c292878101922c2c59e8c2915322cfc4d9890b029a0b0627484d90bcd05364fa833f05b60e1436c86b50dba1b242d9862b0b821df453b814d0b9a0fdc252859715860b047a4820b145d181e22a83d08b9b27d45b7840508022e5224fc49f0456348c12a8cac893f35c412a8d14863b0fe418e44558aee3df431480110c96127c22a45c78f2a1c5a1fbc40507ee100467945438fd600a224fc2b106d60c2c39584bc88ab127c034806501de03dc22a801085db0bb433044558cc63df431484570a12325c15b87f1168a1ddc7bb819508aa0e4a24fc0110c96127c31587530f290cae195836f02f23a1224fc49f0a6e3ddc15885428b53100c08c45438022192c15b85e8893f00443258577097a09bc35686af17d203bc07b86630c6a16fc11782ed09420ac4008864b04de1ab435786630aee12f407b80ef17d218d42df822f05da12842d78457002108be18c86b680231e1c008412981f20324065811702520dca0a6c119145a2f5455641478b3a26aa00dc3cf150d00460088147045e05342a485470702006c2b6849f0f1614dc19282ad06d5006e0f981f700360b441b780b314c5127e24f8a62845f196411745258e26003401081c687ab1c341e7422f828e004411783cb029a3df4314826f0e1a1f841df83d5078a033c4f5852503ce2b9405580af0c8114961b9836f050e1c44168822514c50f561c0800d0296008416884330e510efe63386af002e0f12117c1470702004419f80db136609bc7be822f150e0c9c18a8299077e0b2c16487130a6e00342f98543004210cc3e18a9902021ed21dfc1fd12b608dc2f68d4a864f3df41c08b630e26003400b805300421abc21982eb86e60dbc3b187dc845f09bc0a380110e1a08bc3ad8b62845f3df413783810e1a274c1e183bd001a052c633802108661dca0a3c0110e7e08bc1f98547028e3d940f7826f1e7e103c07c86850c2a3b2c3b6831306e62d8c32d82991769051e00883d106261cfc008822f0af209bc2b880db0f7626cc6158b630f421c3410e862b0a86134c006801700a62c840a382eb016604fc34142eb802e185429284330c0e0dba0a3c3f30816051a117c659045d09ee46d89ab134626e40f08f49093a26c2117c01106263df4137821f04272d8c0d9c3d1136504fe195836e804319ec30a401181ee03bc00880670042050c2fe87c903e607dc1ea827b1d75008601082130cb21f6a010c011045e0c9c010801100ce1f241378063043a01b407780f301ee15e42bb80db0396058409f8659097e0efc17585a9082215140d945a985d626cc5fe839b1806102c1f98571094602942d48db51b7626046db45a98e120e7a2cbca7114fe2ecc53c44bf87c227aa010c629002201b42bc8577004214ec7be855309be0c9c7c185cd09a62fec32b836f024a0daa193c01100ce1f2407780f71cae08be1bf8f77024a0dba08cc9ab0f7e28b2010c26f0022018c03380ef01e603dc2bc85770042123c3e48777039600a408c8f76809312fc629837a80433dfc29e8543039e3df42a984df064d004607b857904de01240f98f6f0e1a3bdc26984e5045e00441e3802089e7331412a8d50876b357412a8cda869713fc37b42af837204840b6c2ef05ee2412090c2af01c900863568be90c660e4a008c26f00923dbc07b80ef0af23bdc117804b043a07cc2bb80f309b61e540108641082200440e587cd0e1a01a41f98543067e15c406d8659150e04840a3cd5b1b9637142168dd0824312b425189b30f8a1e44484404981de03dc2bc857704de016419f80490a8e15242798121070205b42b6875d0a6e052c1a5814700d219041f18e87064a053416941478eba051c0e283810d5a0e4a1a5c7b9029b0ac418a4121809213cc2058f65029203cc02484f3062609bc2a2873f0cb6102c7b280ef01ee15e42bb814d009a165c034834b076a00a408f812106e50ed604886f917a2072c61589c0869715241f983b50b5a170c390834b06d5165e0a68529809a145e01d8074879315242d687210b520daa0a6c4f301e60124205826f0a8a3d9439f83c7062615dc3568059067e053450483c90f6513ce13785770af203dc07980ef0092008435783f300b20cfc20884910a2e13cc109852902da1e343f187df06261d7c2cb8a5d1762196a28bc04901e6104413785770af203dc077802113d6))) (q (ReplayFast.packedGroup 6 0x2cf435981eb02c22d2c119831d16e109ee0878217002209bc00282db04f6025c513829302d62d4c4dc89a3130e26ac32183870db61ac43a3825b0476267c5dd8af1136105ae3e58a4d0f3e0a1c0b5429381da03d43318f7d070215e413782cb0d221c4c354853709d21a0c5ba8af884f7043c7be8217002209bc002861504f607ac2fe83031cd203240658b0b0d5e2cf43898257149a09244d5427b80221854087821704de0014149827b0c3a079c07c80c90d5e1e7c5268307850e0cd213dc293021e26cc13d8f64852700445318615021e3df410b838104de0c1c14986cb0e250a4e087801104de001412b853d0a8a29b414980f903de2aca183c0110c2a043c7be82170af209bc0028b5305961c3438982c3002e1abc19a83090702068a12bcb5316d22c3412b8b6c842f09bc7be821f021e085a124cb53063a1a644d642178022001432c89b30f2e2d4a0dcc9b906b6268a0a6c5e30299058666782551aad04a66b5825519d5043e00883d080c708a42ce83328027019c7bf82488023004407780f70af215dc137800500e23df477b80130bfa059475d811108f205fc09683ac802700440368063000a004c08781290cb21acc55982290d9904a67be801100da018c1378ef7000a03cc009817d00ce03bc07b807102c1018e00280f3002605f4008806700c603bc038853b026212ea087c01100da019c031801301de03cc07b826f000a01c47be866302fa3bdc183810f03720cdc2478129042e0c9219bc53d0d1504a603885df091e04a40e541b99efa0044036800500e203dc077806300ce198c079801302fa043c1378ef7060e05860b082490396085c2ef83250251043e29d8131192e072c0b084568023004407b801301de043c1c0857a830306040bf860882330e0422780290396044416c410f84de043c35686af1eda0014008830b002603cc32c81190e7e06e208cc6ad0d5e3db4038868b0a760462199c5df076a1f3c32d410f81ee01a400880ef00260014079833305f2043a199c065000a004418580711746115c2dd85bd192e27ac59783c6865321045b9431d84aa1b1217ccf7f0e7e0c4c5968bc304ae2e0a0dcc65b0e7e0014189826f0cb226cc2ef8bfd0b520e6a052c6f90395004600980f30af209bc00280711efa05f401d81b90022029435680750d5e013435982c1800a19645438b72814b001403885791efa03cc009817d0372004407780f7020a00ec1378ef70aee01942648029014a27ac19982f885270a4c16042f9812a05fc1a68b73063a074415589d2814b004c00280ef01ee03cc0be8105007613240388065005215e47be81b90cc615dc29d8c970262072c0a780a4846308ac5e740a5878e2c6c1f280a5095e11320dcc013000a03cc01d826f1efa3bdc0dc86ad00ea1abc02684d3167a196408cc5df0d66046417c89b28373004c07780f7000a03cc0be8105007609bc7be8ef70cc615e42bb807100ca132401481b90e7e0c4c11882b90a12325c2a9859d0a7a177c1da822b137508c60328663052e05fc0e5822f13a20ca404a832f04610ca62a28bbb17f506e601d80ef01ee0014079801302fa0414038806500523df42bc85af190a134404881b8864b1964257431d8bbe311c4e082f9893e08ac18e8cec837327ac0b6417d86fe3dfc1a68173966209545c3416d878e2cbc274874e826305f43084013802603bc07b85790aee0014038866302663a4409881730bfa059425d8325186104c60b6813304de3df477b801301e603dc00280710d5a2fa435785df026206bc1c98c2b095226ca098c6ad062a09bc7be8ef70af215dc0e28177075a05e41688d3f026105b6099826f1efa3bdc331801301de03cc07b800500e201b4032806908e60c54258833707021f840828393099212941e38b1b077e27ac1f384c506520d1c0b689c105f20d845b9416d837205b21a3c32900da0c5401681f913810ca67be83c7163627ac13783bf000a01b418a86631d223bdc07980e5065223e42eb8bff0cda2eba19bc00501e603dc099801300da0c543318e9101de01642bc85770e7e0c9407283290b3a290c51b88f714aa0de409c81e10ff50ca6079826f0a7615142a983b50c1e175401643259e4e39041bf877907b904c6137831302610c260028659150e1e7c5b942c184b21fa45ca42938456096468a822b04b233f40cbc3f51a19004e07780f301ee15e4002801300e205cc0d7816502ba065c2f740138af2004c1c085c1034713a43a98552802704cc002826f1efa3bdc07980130d5a1abc2ef8be90cc603bc07b857900e20c2c14981a30a12325c2a98e6d0261068e5f485e90a1e316431a8997066e08bc0d181318f3e046475486cc82531f2c5bb811880273df407780f70af20014038806d00ca01a4258813300260e042e082c080270c2c21d84d10c6a2e8a008c5c109d21d82002c00500221964096801306e5004600281290a8e004434583090143049c1b940058cb204c4050800503e62d8c3ed40058262028409485490a8e00443258005029219f2106cc83046e378a0a5c3b109a504c60508011026204a20a4c0b303ce1a14531861501f210cc3c141318a92151c32c852505660dcc34081e701f204c408f814908e9040e1b9836b03ce05dc1bf831908d5028600881290142151c3458e9503a60d1a050c0f3025215242a380110c96) (q (ReplayFast.packedGroup 6 0x3ae0dc8015000a15e43318f7d03f604cc0bc836f01de03dc32c80050a460f1c036806500d208a407581cb1cbe1c8432b802d07222fdc35141fb87be2d444c241c992f6234c1728976837300540e941b78bce151c2a484aa830328444fd89350512282a0bec659141905e632c8172802b196400a8173800a28320b5c5b713a5044e00286590d4503ae0bf8542805723ac509813b005501860488028805723ac01289fc803b15842af401587a20ac42bc8577000a03bc036874306162d3425e85f3003a16544f28a2111da27fc321860d1e2a3d2a009c7c512020bf448640119c52388c67d4005800a15c406d826f00220fcc0308013081a02cc2078a2701e63d9435987af0e1a00542ff8df91ada38342168e04802b32246468c8b085a31d2009c061000a004c00a8a6300e21acc3cf8a4d03ce0f7409786d0802b018400980f70f961acc3cf8a4d06fe0494097831900e9004e2b8800504de00441f9806102e6004c30a8015082215140898bcf1eca26cc12b802b03d603ac38685490a8e15e42bb8071058214942e78587192e142c1a540eb843e3aa428581610696173c309402b84de00140098011002a10442a280611eca18544d9825702e601c407c81c70192046c002801304de004400a84110a8a01847b286151366095c0b9876d0e1a071c389850b179e044c1f985710696173c1604015800a004c30a817300c200442a383f30af215dc137857101b612442058377002a00ac07586af14da005c07c821d0e2607bc0f5850b136605ac0bc8df91c1a381464884150a0e1ae20bcc4ff06963a3c2e786e7003639846478df7057a2ca20b5cc87046e37c2075c113179e13fc0b580eb02f100ae5a9802b14da26cc087c1ef01f10056038870d16a6268c4c389ad1372190c2ae81b7133e0ce42d684ef0be63c6c0ee89b31e7e248a009c0ef01ee018413780131eda0054357808f0bfa1ab200ac01304de3bdc2858f6d0af200447748005002a01841f9857102262f3c1a589b30b9e08d40b081650581004e2bc80111dd2001407780f700c20fcc13780710ae200ac357808f13661ab42fe8013066e08a407acd2f045636c2015c113179e1f3c2ef401581ee001403080110a8e15e42bb826f0ae20134774802b082206e400a8545020204a2015c70d009a03bc07b817307e6102c1bb8bef07821f54089863d0a16013407780f700e2060407a802b021e2f3a00ac00504de1c3400884110a8a177c5e7851302260134077817300c20fcc038857107c600540be8074837301c40d7803b096106065e7863d0a1601c40e580950daa05f6015810f821e18da030c70700c105e667082551ac505ae62e814b84aa31d2090c25904a63302030c06107a1044e66f82551ac1018613780610e1a0f1a07ac4e7030211fc014817b1d0d018e0e28095089d0186034806500da03bc07b80110a92151c137800500e203d403082bb070215b408c8537003e05e40e5814f00c6151478e8411065e0d9c1698113024212b430e4121862a0a641f9825903f607f45ca83a50dce1aec090822b19960a0c68c4121995e0a0c6514113860a12b41af80a58c0a0d7c4a3835b1295018e030838101de03dc00885470a920014038856d0a6e0194034811902f2072c07a806d07e615c404a840b08e60d341af861d066a0b1414383330d160482030c06900ca01b4077801107e60014038857100c607240308f7f05f203fc0be847308160254014811d06163de41ef83d714621eb2031c0f500da03bc07b80110a92151c1f985790aee09bc00280710ae2029429b811300c601b42a4854700e21044239834d0c022eec390814b0b9218ec00f8181045d029607780f700e218ac38f84ab04520c4c19986af011e029207ac06900ca01b407780f7002215242a383f30af215dc137800500e215c407a81730a6e05ac2f98119003e05e40e5814f0372151478e8411065e1c841b3850b0cb2085c24884ad11a2269478d89c8842f0b4c78e8317057605cc5cc82170fa20a6428a86e70d7608c41158e1105063632118cd291a7a160c14042178576173c1a58e1119da36341cf81f90b06266c14041b9800a05cc0b580ef01ee00442a3857107e6152403680f50a6e01c40328069023205e40e584bf0af2025420583e31eca0f1c0a783c506523a1c08789c1066a0b142f74179838a06042c882d882e73dfc0b9416b800a01b4038826f0aee15e4008854901ee03bc2b883f30a8e03d4089816b04520c4c0b040638816018c0b5c00500e215e4008806d0a8e2dac34540638626018a089c6af1e3a007c0bf87210b9208ba087c2310bbd03d603884ab0ada08a41898d2f1b621f3c6d14011842e0e04008826f000a3df4087827b0226289c07a816b03722d8c3f089b91346261c4d5864302f2134c37a89ad07f615741738491136206dc5dd899e82f31dbc1e183bd15f227ac0bc8224837309bc386871309a6014c3058af90dea066c7b283fb1565044e087829303720a4c0088a630c2a09ec0878f7d042e0e0413780051372268c4d581130e1a1c4c2698017086626b459e8923013e1a62089c9ab14c618541c087e102260b5c4d789b70b660c0c46d81eb0bfa39a43b780c90d5e2cf4124430383c20bfc2368da309d619b2149c01114c6185413d810f1efa085c1c0826f000a2d8c386871309a6005c21981c70d5e) (ReplayFast.packedGroup 6 0x9ee18a830b0c9a09be2e085e684c3235c16e88d884930bd4178423185ea0bbc16f88fa845b14fc2a0421f99ea0ffc70f41c99c56072471a421d948e2c2210bc2af0f4a085c17f8ae6842f262c4d3420b897a1cd2102c63102e22cba0ffc3810b8213a20cec5e5033907f630d8f1a80a7014c4fd41fb87021daa0e4c3fd1a2900160e4800513da0ba447341b98c5618842f341a3882211140ff401380262e220c3c647030d02fe27f80bf074506762f184e909b1066e1ac84f8831f10944ef418785fe156a09ac1dd026900561af801482fb000c56e417b892613c2056c0c9015905de0bb85ac82f3015418f417780060e6209ac4b3026905ce1ac885482db36f47408dca82d728d46e0414d801e1da20a4c1fb1709022e045808f097504de00785fa825f04dc0974143802238cc68983fd1c5100461fb8010826f1edc17d8301154904be4d289c705fe2372092c7ed025e101466841118222072a024c1451c8e18d4024411d824a0472097c7ed1b7d04964ce835d068a268208ec92b123e248208bc6430711044e353818e8207385464782051bed00460088e230ef503ae38f81ce814727a405189e0806b0d043aa4015806a0052010c3730bee0daa002c2fb05c62392001c1b90cb2001400189fe802b24cc1b18a028007000c00281030006001400a8020818f0bbc17e80e4802b049400a40b9868a18e2051c35d125d005632c81730cb200144ff80a3002a00140fd826f143e276c47680eb0c8e078405c838d14321b642ae80c70d6a0984104820b0fc227c2051c00513fe005400280a305f60bbc0e988e2814700543258799002a10ec137800513b623b450d8a2113e20784321820b0cee0e3200ac005014600540bc410394b6288200ac659002a040c0898313062a000c137816b050e2542089c313029e0e0418a8003067e001429181e7022e044c23980ed015612d41db83ce822f079c077806500d21a1a081c6590205044e0898a630c2a03e421980c9023a04bc0144113815602bc0cd87c10d05040e00a82db01d7044c1378005143e276c4768a1b01d6191c0f085b5071a1b7436c87150ea21ad422d822d074e2f542698a1881eb256c11b86ce81d7287c4768a1b0c8e078409d8948814719644ff40a183ce02cc07c405394220d7449a403586ae0d544a2402194420d5c4f24015800a2d344ff800314420d5c1ae89e5026624fa001c1b900a602840368021000a308c07980150006001401a40a181e6000c00a8005004207ec01acccf1b5209bc06d8db11b46100c01a84ff16121bc433980a31f2e01fc6ab85451b4d0086010805380060054015c02b046a08cc648402b9b6208dc63e4021802a192c001826f00423bdc2de85ee804303d411a82271a810056029801505b609bc002802104121c34269802a804300840018b5280f7191c1c3405380420f42015ca0f13f6275c503864717aa1ccc1c34021800a196450683c7002a001432c8021062a01b45064021853209bc3868003000a297c5cc40158cb2085c0108014804b05ec23c401580060014291826f002a0f44012830516a609bc00282090e1a134c11840258c960c2c5a9843109b613940124015802a014c1c085c1060a00ac32585e701ee001429185770b0e16b4198851680a70e042e0802b01de03cc07b8003000a148c13780db00ca01a41f9864b0b82179c1c085cf0ae215dc2c385ad0a160f1c3868119173201ec1a58ced00660f6a015c64b0345005632580050a460c2c00a85490a8e00962d7877e802b001432c8a0d00ca0c2c3258003000a148c2f08f7d029a32140b6806900ca03bc07b80050a4627ac29d813109a1000e0dc80eb002a0014291800300560f7c5b1802502860dcc1b5811701960672015c00300430014036817c800703ac001810300410096137821d00a60dcc1b5817708650086137801501d6000c193802103ce0dca001c005014207ec015800301de03dc02c80eb000a0dcc1b58f3f07ba04dc0a78113004a2a9c4f289ff11da162450d400381d60054050802b01b600141f980f303f609bc7b6839b06e6061c00186730de20f7c2bb85790e36132c51e8ca08057005407583df01de03cc07b8059000a02840fd826f06e60dac0bb83dd063207f40a7811300561a6c0a441fd83f63db40fe814987362ff420184ca82070014291814906e5028607580a1002a03ac32581030f32087a118c9fb13ae278c4748a0705de07845ea87330709087e5b183df0c9609bc3d0821d043e143c02986e5086619f2081c23101d61ab40028523020508c600a826f04620f545b14231802a10ec32580eb000a148c07b80ef00ca0f7c2f7862b0b76170434582ed0a7a12820dcc005037107462378dde81d719640758172837319644c140eb81d60f42012ca01004a23ba075c659000a260c07581b9053200540e841fb83f6280417d88ee83f70bf418088e683a301b4079826f000a15c40e883c702261c345ff81fa80432d8c1ef821d0eda0034010420789621f1a0fdcddf19ae34d428082070a2608ac75340eb8cb206e400a800501d607ec114c3d1141907ee0bc857704de3db432c800500da08a41f985230ae215e42a3854904621a8c2f5837b0b860f240fd813306de18044bc42319bbe34d43e78dbc81d715dc32c80eb042f0f440b940eb856e03aa0fec9d913fa285c4f782a711d5)))) (q (q (ReplayFast.packedGroup 6 0x5266eb8cdd0806370a029c6b300a5050e36989a8823f190c6a1409f813e249404c88b280c707340314001823e064c0008028821f1f5c00440c782862a7a056c4710605004e06389a3131a0bcc4db4009846209244c44005800a09e41198550800b0f440098009021e000c1cc868b0a8e14ec14180ad14de00142ce8a04821f0024327800307a2004c53784c11d8e05244ea8e9718b6129c45c8a53021d05a66e685d51b9d004e004801308ae19342f783d10b7a16142848283169a3d6c73e80ad0732325c2558ea90b3a043c2a38278821f23140d940ad969a3d6c74b8c248057193c00186fc802700240568013005629bc0878278802702b40098009010e07b413882790c9e3b1c73781bb037a0bac39f80090026021c056827104f212340f6864f1cde06ec76381bd05d615dc0df826d0de63ccc1e884a7093a2fec2ce89ab118a05a20f6c0090026021c056826304ca043c13c864f1d8e39bc1b781bd06420b4439f80090026021c1318239067e0f445b189a3136e01ec36d86b104b607b417642af9bba15420f6c0031e8603b64588099124502b60098009015a09e40f780ed082e06b65488550815b000c0d6848c8027004c00481ed005602b418c800914de004a056c0710012004c1578003015a1542157ca6f04f10ab60438271819a043a0e8cc5503a1004e00980030aa200246ee80128467377400440138012004c7a18278802709e404385770af208cc1e8801307a21acc2eb88c918f908ce0048e6f037e06ec2608509088a129c1e885530a7214ec29e833b1cca09b41a682af058a004c6d28dad1b4e36a44c08daa8453123413c41b39186316a056c1eb0159002600481b2805706fc746400987a22834004812707a2002435987850055031e0638a9b05ee29020b4c22918b502b60568168845308dc66d42139f1e3702004c0090451083604c892683a31f841de84390a360b5a04fc09f013a22a2092c56f0249002600481b305820742092c0d904d9006e463809912cd002617c800900360b8410982c5024a39fc52782ad0649049617c82e1063e1bcc1e689b30892111c09282331595049614c8271076a183c09282ad0baa0c0200dc2f90612000c1708213058a15dc1e889b3087e089427a841b00361cfc1718b61081e04cc080820c864b0f444d9879f005507660ec8086846717642ee8232863f098c2e8431d810e09e4066826c863303e413c4271876a08dc138430f821a0a5a180c60f0602196c28186ed0e762bcc279430985f204bc18442338466327a184c1b316c60be4170813307a228245658ac9058a10fc29384470202378a181c72708d10c0632d8ba10c1d0be60e982e085eb285445d842714310ba62e28cdc85c7375411b8c7e84c30a946d4410781da041a124c24904c108c611882e911e60b8c47842e985f60ba451942f181420dca170c3d1057d0b7e379872718510af647a82bd05be0bd447e42c59ce21bcc23184650a3a1c9a160c23308ed0afe3138a4a857b236c1708998852b03345364273821a0a52092c1250fda36e2138cc7d04b2316a10fc30f0835047608e8953043e149c4af8a8906a22aaa010c021045f0e0c043c08704e100860108be70d5a08bc18982730b96053c2388467009a1382139c22f062a0ac40108077000615446ee8021045e0c540998a0912260af2117c22f004201dc0018273060a14a403b80030aa203dc07780f317d21ab45f38f330af60e4c25682be845f0c2c158830b00420b6c03b800304e616bc14c8b4d0b9e03bc3568be70312154475683f3026623441628437093613ec11785db0202283435982f913662a645cf859f0b4615f408b42bd856e0af2117c07700061ab424d81891d5a03dc0778be9045e0cb450686b3058226ca162cead040a1d6413642c18aa20fcc01f8437093613ec0c182f9173e110c18042bd979a26ca143c56500060e642a381770ada086c290421f823a254c293895483630fd4687414395422302008c01102860b0410f4061867a06c4030420589ca041675681d8804300841e34087800609ca010c2bd010e000c082830b0b8200842f2854c80430af4082830b010e01a407b80ef00060084038804d0c3209cc0c48287023209b404982c50cce14c2082c2bd0b5e0af41828087169a01a401086190de603bc001827304da10dc02680ef01ee1bcc30c800304e609b414983f3037201c42e784fb09be0bc408280290126091c047820509a20e5422f8303053204cc4a882f91f1e0c046f94303853204cc1a682f9060237cc5cf8bb48603167c579857e85f31d243a286ef0df63a3c6f880b71a750bc60868450832f100c0cb4021857a013404380ef01ee01a401082b106150086001827304ba02d418282ef0232000c139836b0042091c0a782e504d90bbe1648020810f013404342ed84f20b766ee8292857b0af4026827901de03dc03482dd05da09cc12e80b5062a0c4c0c48105055600a44e98aeb07c2199a176c2dd057a09cc13c806901ee03bc0798313009a0b2412e80b5020a00a40688411088e0aba173cb390ccd0b9653e8b0e85bb0af42a842c5858a04343d881ca8583101c5de41918c7e064215ec04d0006021a15bc6b3141904662e08118834b06940cc81ca855f25743864111805204360868110854f117c1e3429380061542143c1f3059210d2141c64d0f31) (q (ReplayFast.packedGroup 6 0x10c1298d8f01e2365c28f8691034a0dcc3e1836f0532089418b831b1b32009434a40f19b3631ec11b83a71e661bd46cc8415079626b2021c07501fa31ec11b802f0a02021c1318d5504ba0e7434a869d0d2e396473086690df61c8c0838d9701e21fd40218b2906ea077c204410781fa31ec11b808704c6355412e839d0d2a39643918d9912fa01d4666851f0d222efc112840d1b2a0bcc4bf8d9b0d06100423e8d9e80eb03f463d82370a02021c1318d5504ba01d412a81510d2a1a7434b8e590ce21bec12084cf0a5615c40d340fd8a02021c1318d5504d209745df81651b0608d401d80fd1c82041c666807504aa054434a86971cb21bec12084cf04ee14b207ec08704c635540b28d83046a00ec280826904ba2efc07e82b9020e333403a825502a21a5472c8241099e09dc100410792ea03cc34984ba81fb360c6ce8457020d03c6280823701fa0e72021c501046e010c07841a7806615441f982651f2d041e2ee80e480172efc083829900163652083c1a7020e02a203ac07f00fa0a446cc407380e6004c03a42918ace355213fc40f052509de2ee8d9c84cb03846cd42458d5605320b2c165004108ce179801300410636001815e81bf06d406f818c846309546ae41c3807601bc0ae84d4831708c4132415b80060bca073c56515b9007600e88cd002609e449f801d14de233200ec93f126a039c455891d00b624cc17d81e1003a24ec09d818b02b619fc36e838d0c8625120c5c0e71266078400e893b08da250c3268991126e3abc4a0848d093a251449e8f4900ce0bcc0e940e79266007449d80031282192448e82fb004e1b743a88b4d0316250a00ec01d128616fc32684c1038616e200ec0e71282193c00e40e7846624ca00ecedf115624d449982331282191c00e8265127203141cb8937084e039c48e4233803a24d41328939048a08cc49b4265875e1d9c2aa842084670bfc0f08232848b24cc17f80270c8a24d44c88ddd0ece22ac39e8938846715642128b36803b08cc466893f048a24e43128edf1156264449b8427003a09944a086450aae15d43a086e313ee24ca132c01d119a24fc12289390c4a000c2b288ab125a26442468937128a127449984270c7e24f417f870506f900763d48943003a250c13b89411286233449f8b4d1156091449c842903be18c413282db0aae2cdc4994277802615a413a42458c4a091476f88aa848b158c2b780db04ed08c61d7823084672cd449f42318c4a18c43ce420580b20012101c2a7089907ae0d48106821f043c10b418f8fc20a5a07fc0ff165a19bc5c1415f80ee0012091c49d087e048c263862b13e50546019820281e300bc078414b85620a420a0c96b01a2258a09ecb7104b2052a083c013020d04ae36e8abf027a29ea068c49909262592065c233176a34ec2f68c86819325ac57b8a9c817b25a454d8ac505122b3a02ac05502a102965aa8a02811f0244047830c8147248c4d689b513462e040c789aa811f12141f7408184d61cba009c127002501b61188e0c808b26cc0298b528027004c07980450009019e00a80a2808b0f440af81eb002604ac05e8ddd025a0afa012c0810a6a0912009c27f00e2004c06480cb0235004e16e8319065a09fc03881eb000602942fe8025025a004c3478e9f0089004e0f580710bfa00940a0806707020d94047806d08ae004c4a78161141902960968319065a050413f8071014a1424225811b02ba07ac001822f010e022c06882051819029613f8071065a0c6403682dd045e12ec0128f271495028e05280a284ff0c6413f80ef066308bc25d427f825a09fa197c2271a8d09fe30a800304fe00941b8432d82ca0c62193c00300890c965d3826d024a2a02191cf5f06d90c8611781ca863f08bc0d240bd845e02f2127cf5f14e6093c3018486863307ac07cc0f9019a021a184ca150b162872181c207039500960bf8024831f07740c7430187d60c040ef88c0858f195c1638d4886030fac48142f98cce021a147cef10aa1045e1ad811683930a3c32e40eb93f200841e840d3845e03aa00ccd1d046e318a006c00d0032034a0cbc19703910bb6176819285ef109c52c42a18b820a82179c9f905ad02fe01b80be85a3346c11b8c60830b0b440c280e485db0b3c3c4408b8116046a132c64d0bdd065e0cb826484031404100852c85d7000c2a742d585aa0d02173c64318850b8e0fa870e85c307cc361424d8dbe0932167c1f7059d0b6631a877081a70ecc06941af896206ba16ac35306920d8454542a180c60b5204dc09b12fd09861738124825309841504121824204a2130c25904a632ea0dec6230379061613082a303090b5e1e383d1009a3ad2168cb1505a22c5a130c26103090b462ec85dd1c750b1652f8da282d305a46e542c18bae03920bac1750129035e333870d01ad0aae23184650c461e6a152c5b11cc90a0e62a86670505034e0698420851f0dfc147419f889a2c4c2214001833e0002148c2ab1a910a0e5d38e7116b1035e20e841b01ae14620e2c1c506460b62069c0d309ed09f60de846684e317545af42218de608840fd42659c4a0fe467e42498a260a42119c5070a0a14047174231846e32320f6cf8f1bdd073613e82a5053a367a0dec62b0c6218d40754011967a00420d9c6f3078d03b6076897c832715b477c4085810a29a20a1c1431189) (ReplayFast.packedGroup 6 0x62401f837b05c60412013c02700f200240a781d1185101e6013800900f207442384079801201640018acb0026242c54c873f154607841c686dd0cfe29ec09c8156804f009c004801312162a6417d89b2804f0024009800312162a640f08abf027601643fd8027159101d6131808680d3317c12a8c7680bb27d44d94041807231ca017c041046e140401786a50d7e19a4377873100ba0e842158724800f0a6c0034065959a12644b340639cfe0b3c3f04051974e0494028832480c33b0c169405583523a5a023c279010e15941364037801201cc0268a7d008d00d65338003117900ce16a8033149227a41a18a3e806700d41a7835b147100a611a84ca802b0f44004c01300420184014800901e6000c00a8cd51baa35ec6dc803300ca374404180791bad005606e80130052002407980f701de01a400180db002a2f640b58cdb1b02371c6e0851506d21b9c3788ddf0d7619cc01b8d5d00c636c405386eb1bca072c2c0829f0bf217c42e9803f0aa201d40b4841100fe12442a58701050a0a041ec80fb0576376c22f805480eb1bac29e81f50816024c539824d08b23d7c0cf406384b20a747c74037806609547cb401580c200a400a800901e6000c03a8cc50736334401b8cd700f2337404180631769020e28487ed0cbe167203ac06100520024079800300ca0fcc201859d006635dc6de853b1ad201e40a4406580c2144c01480090006036c019822b167601946bb8d511afe16842ea80a7000d0196030822b001201946de8515176a1ba414f86fb016e173c03a8de080cb0184004800300ca356403c80a71b8501e614f827080cb01841158513002600a400480f701de01940348003176a168414c85cf045e01d47208573051e15ec21a89bb13820a9c346407585320c9a030c029002a0024079800301b6329469b8d331a4e34d46988061080601d40538d3880eb160414f85d50bf1018668f825500fa34dc2808061080634c2031c003053e3374299844b0a761b5a030c21d099601d2014c061078e07dc00a80f301ee03bc0328069045e043401480630c3e0254123808680c703bc07b810d0006020c29e824b0cce0222030c063078e07dc00a800901e603dc077806500d2000c06d853b00f2018408680290122072c149840b0a660c7410182e48113062401f818f0789020e001831d05ca1f8418784df02f901e60fb8f2f0126044203acdc116763562031c3f3052501861ef80fe802b000c0ac807900c60184004806500d2000c07b8075043603cc12e8f6f03e603bc06d855107e6020c00a81af05c2102c0ba4015802a019c044861f060d02261a6811d0425020e0b08ccf1aae13346d1406380c601e603280030312088a031c00302b203cc03280f71ede07cc077806900f2081c01f85510396113c031814f0c5e102c0cf406181e6019407b80ef00d2000c22b85a503e6062411184d9022a00a415a8551192e068c1e3402383f20392004c013001204bc005c29301ee1432004c0130046021c11782db01ee03bc032806900c2020c13381d308ae1694004810f0232002c139408380c20b6c0018b470639018600982db0106000c0ac808705b6086c03081d300d2004c01180f701de0b6c11780f3000600fc13982a1192e115a030c0690026008c03280f701de0b6c08a8029010e086c001815901e62d940bf82cd012a018424485ab0a1d008e16d81f303ee008c3c687d30fae1ef2041c1d3001101e67b781f301e603dc07780030a66062429d8ead00c60c0a03ac1891ded00c674a8b4704150096012864f14de3b1c73781c10062115c137866300063a5c2e785710286014c726874b19da33bc66f8cc7062202fa018c66300063a5c1cc85091a9a1e5422981ff0e2e074c0a180530cfa0af466740258006193c7638143093a02f43278ec7093a3df433180031d2e00c473781bf0376075c5378491073200942848d4d088a325c17182ab05060762012c0030286014c041878f004a01d459c807881072a7454b819112b101e60c080530c8e0bfc174807912d62b1c0b780c880f33c6c3af85f30baa1df45e74075832e175468b81b119fd00c63278e6f03ae3b1c5378003093a229402980bd0f1e11b45578abd15823d2454a4025956e2ac45d98a928017007c00782470b19001e0128d2d1b36020c63d8007199a02a46ca4007800e054c6d080251a5a08ac289808318f614040058d8f006215c429586a10e72097434f839d04a601d2018cda1010631ec0128d2d0a0200c4350825d01c100c66d0808318f6001c0a98d9b004a34b4115802f0016363c01e80410062140404480e104ba199c72e82490d4a1afc12986690d2a355402e831b047a01e432a842906c239147758ada81c300c413a40079b420094696822b0a26020c63d80310a02001c332866b0d7e1ce41d4852f0a55020e0708ccd0072366c6d080251a5a08ac018816518f236646ca8083163103866d08d9b02ca360c0128d2d0a02365458486e90df6273c6ce40319b2a036c0128d2d1b4214046cd8bbf01c231ec2f680a900620a64666840103d6367a070cd9b1b420094696822b0a2614040798ccd16121ba437d81651d3a09dc6c140a988060384018408380720a645df8e410d2602a40aa8083097501d65138d548087012c12140259b4203f400280fd18f6021c1318d5504d209745df8075199a))) (q (ReplayFast.packedGroup 6 0x2c41c54053813e02740018037002a01fc18e820900260b6c182818905be2d7402988d1153204ac1c2409f800600dc03f808700de01c40098315018203c4009827b002a0afa04ec087019a004c01080a1052501fe04380cd00260084001807f0142154203fc07f00de0054043826b0026008404e82b716a5027653e8625010e03340098021013901fe3128087019a004c010800300fe154204ec003002a028c4d9807f83de2a4476a406f80de00dc001807f0e9602cc05581e7015e06647c88087013a0c7203fc013004203e40df806f000600dc18e82b1021d01be0098021006e18b4037807f0c2a1df203fc06f0026008407f406f8006279c318836f00fe021c13581c500de295c0be407f8c5a00dc3be401d9e6600dc092805704ba02d4028807f0cce15441f98eed081a185400e8101024207340f6406580ca027a052c12d14de0afa046c2b3028e046202dca1100b61acc7a18acc80b7023402d89b8811b2a743238a1118321b8434480cb121e0bfc0c38acd1582193c76380a5072e25ac06884fd011a03a202dc05b121e032e5378acc81871374276853b043d00461f98010803b00741838066801300ec00440a9855a09fc20b409d84d2037406540998c4202a2047c0fb011d024622b8184811b076c06f408b8732070a03ec1f5011501ce088823508f501be009831280c702f464b4007800e166a020c063008217d44e34063938e018c49489cd1e7e26f44d38003116e078c4c2835b1e9210f44e24063930a269c4e68003116e271c03183971379018e04c8359022501064db82790026271c4e589cd134e24a41ae81dd00c6377402089bc80c7269c26b86e10d12237c1ae81dd00c622dc5ee8429137a26fc0c5828d1386271409d849701be04d2031c9a706ba135c36d8747082e37744de817b093a2712020c49903fa3b8a01ac23f01221b1c4fa400d8ae200d4528809d148a078c53582e706b61b6c7a486b114c2096c11c8041144a08ec0068a3b1dca111c68240418ae200d4528809d148a29ac1ad86430082198c7be80031046199c64b8a4b05e602fc08a82c08083296417b8210801b0f4c2b8803514a2027406181e30c2e085451d8a61149602fc5dd400980120e64006804100720a92021cbcf04a60964661404180de01ca01cc08d023500c60a18d10805b00b403e8278805b00b41028c810062335c01c81050ae236f40208ddf0a2a1f3c3738d351cc604bc02183c70a3e3b0c3f381b30af2018a021c20500863202018c5711b7a01046ef820519021f3c69a804b006204c403940319b7a01041028c81005a377c2b887cf1a6a01d46ad82551f1e0a642bc804b006215dc0d983c70a3e0b3c0778702808301f46e8820519020fcc0b684030082335a03ecddf1ba2081464080db01e6335c28080371ab6095403e8dbd08060872098c20500763202097cdcb0826199c5be8a271ab5048e0ca81a10641029624e80a481a303440a08497092a2ada068cab101a22b1a003c2a3000d047600a811d0aa229bc16b411d894e005411441138932044c26b41198cc63a42030ce7f078a146c030411582b6021c333853b0d1504465f88de4821f004c177830a821b0c7c0f8813f0641041e001839906d602a425040f7824e2822060c30b04360c7205fc53b00060f441e380bf08320b5c1e3804d00060e640358131066102fe1e880030a760f1c02680bf1efa0e641f483ed078a003c0a681450182120422e80c881833cac24540bf817e12a425281aa817f0dcc05dc12d00060b5a032c053000601940808acd118e259c54c8a0d156602643218eff018203147288aba813f2b34463896715322834321819b036a05ca000c10d017e2e8c00183990d16151c12880f70a7602ec29e85c1168e192c2d781c90b5e16fc2dd8e95020e110c7ad85c10b7a2d1c22a84830066000457580a7013d000663680010835043605f800307321a2c2a38c70820f129432840bf81ee192c2f180bf000614242d78553081e130417982be81ef192c0018399036e15dc3258003047e041c0dc80f6820f06e422b809100060bcc11f80bb019216f42df8f5b0786021c7998b6100b9041629d8c79081a0baa052c1230c46188405240cf80060894206843d017501fe067807f15c903fe0f380f881fb03f41cd4029899600a419740fd844e08d4659408d845e0232018c22f006102061178080811708bc0454001845e000203fc22f00fd03ee117822c81ef08bc10540f1845e0672077c22f0e350396117872c81c308bc39a40dd845e071a065c22f05c103261178536817f08bc27440bd845e161a05cc22f097102de11781ce814b3c0421f8bc4803b0d3400e80b90149027e04f8e0a815318ac0ea40a78f46000c5b0409f9b0e381c6f583ab1bf9024611780908137079418540959e66021a048ce8b01e60912037c00900dd022601081671cdd013e184800305e900f60278930806f000c01b4001807a0002042c1f30441020e2a4828680ff079c3ba4079845e021201fc09f003a026c457402f99ca33b46538cdf18ba00bc1d44037855e00fc013c027007600da01fc53d052a15441f980a701b600fc14c807907a20284029815916a6032a03cc03f0562001201fc53d052a154417885510a7a0f4476580a100a6021c13187ae804f004c01080ef004e01e4043801300122f9c00184570a12) (q (ReplayFast.packedGroup 6 0x15245068049001e231c07b89670a222b0c2518411026e3c1a00bca0d02be26cc093801b01f900260048011014e001c2bb842100060e642d8801580020632009c009000e000c1cc85470186029a008c0010af239f40c640098012001c04a4009800e0f1c0088009159900462bc8003091a129c76380251d2e00c2004c00f00b2000c4638a0d1532002455d400d800e0f1a004c1e305163b743b24007801a004c00380011efa00241e2804d000900260008005002615dc004400d80260ebc000843b023a001c0088003002a04cc08c80910216013c06385d706a6003200ac013000e0ebc08e801100060b5c000843b000604b408c80670bae042c04840138006000400a80048023000c00080050026004400a4013800200140018013002b00ec6084013800e0004002804d00060e6404382f9002603240bc82d709aa0dcc0438005073201ac06a82070661004e0438001000a1e54195801305ae03541984013810e0004002808b06e5004605f80078af215dc2a3854900060e6400083c7017600440778007193a147c02b80850de600f4167809905da018465b81070066085c2068e4102c20b12003c5470a92000c1cc80bb0af215dc000800701720b5c0c98108800f000c1cc8547000202ec1e38005002215e42bb80ef023a01341f982d702c6049c0ae807900fa004c0038983144200a403985991f1d001e00a898f000e083445a401580e6083c07e84230baa08c2009c0410046287a006c00d009d0046000868a801f0014000c01304f2003c000864f01d6004c00a8577010e022400e86671e6603640678f7d002e01d437986910596023c19081e90f86004406881430032009416840178002193c0448015001e03ac00984c1004a005a00ec0eb0002193c04480a5002a003c2bb808d002600ac7638e6f0982009413d81bb05520dbc00b8075067a097c0a187931186318200bc64f1cde06fc763802b010e09742b880f5008e00fc5a28cb118c2346c27d86a0802b005400780010c9e03ac0098089098229bc76380251d2e01d419489d50286318200ac00f0002193c07580130112130476380251d2e03d401f8b8119d1003e00084a7001d004649189b1134626e40768288801f1234000c01304f2003c009801d005e000400f89f4800303ac0078075002e00040948087002215242a380370aee00742bc80130732104403280150efe004c1cc806304361f9200ac13306290006007802f002a01640218011003a00042068a0909ea11c41894015802e003c03a80110a92151c0178577003a15e4009839901d601dc0218c7700d2094c000806d14120054069401781d6283200ac08704d200740098001021a0b241894011810e003c0178021002a15e44fa83d1006e15dc0098f33008a02dc04080e1006a005c0088ab2808b003c0178021008600544fa83d100ea15dc00e862b008a3df40564045941a282400081b9011a04a2021cb4f1c6d00560078021005e27d41e8801d002a315201bc0eb141a003c3a68013003a03ac03b8055025201d402e402f81d626ca010c01d0041007e1198076803b03ac052400f81d6021c01780131532017c1808a0d003a010c01b85490a8e0b6c0738045001e005c00f83e3012616343638c550af203242f98acd00a6045c0418101017a163c3464045802600bc4d9805f00ee2834021801d006e15242a383f100a20114220848102ee1cdc1898a09043603d2022c01d006e010c506805f005e004c4d9854707e215240738077081610341cc824f0af201141cc805303f6086c33a40518a8e0fc42a480e7002601dc205840d073206f421f824f019219d40228c550436380c189404584da095c25b82b1064500be021801d07c200dc2b1801300be01dc20685490a8e0e642bc8087008a097439b80d91e661dfc2d7806306162dfc1dc821b07760144627802f16a611ac07640458af2004c03b83e10ac615242a38399010e0c5418981fb00b6049462781330089017e052803680b73ccc2a485470ac607ec5d3821b059205dc2c7827c80870be401b80a50af200742a4854700260e645068acd00860afc0438a9906020d6c029821b0102130c2f98f1b02660402029cacd15320d6c1808399062612ac39b85f300a5010e15f805b006e2b345068043014a26cc54c831306b62d4c15487a701e9016e009801d006e2b3450680a50af215242a38399095603242f98a9906020d6c029c05f023d010e5068a99159a0d6c009803705f20b6c54c8a0d003a2b341bc86db0e8e016c029804280b7190c2488e7709462b0a029c0010821010e54c8acb00f61b8433c8059118e078c02d80431576031407180970821010e24884a317662b0a01bc01304f1007605380130ad6029400a85790ac6004c04382f901b204941308f3314e6195c0c1846105b207c4091814b058e026a00ac5791efa158c009839901ae00f429d842100ae2e9c36384e3062a023c09980e48027004c0108003010e033400e801503de06b200ac01d000600dc00a806f002600842a8840f141a010c2ff813c803b0054009802100fe000c01b831d00a60c4c043807118aa0274161806f02e214ec299801c813b000c20f86ff172101c60018037002a01fc18e80870026014c1898219013e0a6404e806f0042036c03880a9150e25440814071858601c401b800317760cd40bf861f0aa2) (ReplayFast.packedGroup 2 0x304f20004002800b004d000e00680030732000400880130d16001c0168acb13660bf454c400780060e6400880010012001c2068015001e005c0258038800f0004001815f0012000c0088acd00020e64009868b159618fc00385770af2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24426 : (runProg 6 (evenMask 217) (s24426,get4 s24426 0) p24426).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h18 h36 h48 h74 h84 h86 h88 h96 h98 h104 h106 h108 h116 h118 h126
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u15 := Z724
  have u79 := Z725
  have u82 := (R u18 Z864 18)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s24426 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4310 u86 86) u126 126),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u18 (R Z886 u17 17) 18),(R (R Z5371 u86 86) u96 96),(R u18 (R Z886 u17 17) 18),(R u18 (R Z886 u17 17) 18)⟩,⟨Z1935,(R Z6540 u98 98),Z1935,Z1935⟩,⟨(R u127 Z3163 127),(R Z7707 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4608 u48 48),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1257 u17 17),Z5620,(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z2338,(R Z6824 u108 108),Z2338,Z2338⟩,Z3437⟩,⟨⟨(R u1 Z424 1),(R (R Z5002 u36 36) u96 96),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1414,Z5984,Z1414,Z1414⟩,⟨(R u49 (R u18 Z2545 18) 49),Z7001,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3680⟩,⟨⟨(R u79 Z659 79),(R (R Z5200 u84 84) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6300,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2921 49),(R Z7575 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z4028⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4404,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5414 u48 48) u86 86) u126 126),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2028 u104 104),(R Z6590 u116 116),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3248 127),(R (R Z7743 u98 98) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z269,(R (R Z4720 u48 48) u126 126),Z269,Z269⟩,⟨(R u18 Z1299 18),(R (R Z5728 u48 48) u96 96),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2378,Z6917,Z2378,Z2378⟩,Z3498⟩,⟨⟨(R u106 (R u74 Z495 74) 106),(R (R Z5062 u84 84) u96 96),(R u106 (R u74 Z495 74) 106),(R u106 (R u74 Z495 74) 106)⟩,⟨Z1478,Z6038,Z1478,Z1478⟩,⟨(R Z2645 u116 116),Z7296,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3746⟩,⟨⟨(R u74 Z709 74),(R (R Z5257 u84 84) u126 126),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R Z1735 u36 36),Z6348,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2990 u42 42),(R Z7631 u116 116),(R Z2990 u42 42),(R Z2990 u42 42)⟩,(R Z4108 u48 48)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4472 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1046 u17 17),(R (R Z5532 u36 36) u96 96),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R u106 Z2115 106),(R Z6664 u116 116),(R u106 Z2115 106),(R u106 Z2115 106)⟩,(R u63 Z3266 63)⟩,⟨⟨Z300,(R (R Z4855 u48 48) u96 96),Z300,Z300⟩,⟨Z1366,(R (R Z5778 u36 36) u126 126),Z1366,Z1366⟩,⟨(R (R Z2501 u104 104) u108 108),Z6942,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,Z3559⟩,⟨⟨(R u79 Z543 79),(R Z5085 u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1501,(R Z6082 u108 108),Z1501,Z1501⟩,⟨(R u113 Z2743 113),(R Z7350 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3832⟩,⟨⟨(R u79 Z745 79),(R (R Z5299 u48 48) u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1814,Z6448,Z1814,Z1814⟩,⟨(R u127 Z3051 127),(R (R Z7649 u98 98) u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4170⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z4542 u96 96),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R Z1154 u24 24),(R Z5577 u48 48),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2235,(R Z6726 u108 108),Z2235,Z2235⟩,Z3327⟩,⟨⟨Z366,(R (R Z4936 u84 84) u126 126),Z366,Z366⟩,⟨Z1397,(R Z5858 u48 48),Z1397,Z1397⟩,⟨(R u113 Z2528 113),Z6983,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3618⟩,⟨⟨Z599,(R (R Z5147 u96 96) u126 126),Z599,Z599⟩,⟨Z1518,(R Z6254 u98 98),Z1518,Z1518⟩,⟨(R u127 Z2837 127),(R Z7434 u98 98),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3878⟩,⟨⟨(R u15 Z764 15),(R (R Z5329 u86 86) u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1901,(R Z6494 u98 98),Z1901,Z1901⟩,⟨Z3096,(R Z7681 u108 108),Z3096,Z3096⟩,(R Z4247 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4326 u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z917,(R (R Z5376 u36 36) u86 86),Z917,Z917⟩,⟨(R Z1948 u54 54),(R Z6548 u98 98),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R Z3175 u126 126),(R (R Z7713 u104 104) u108 108),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u65 Z227 65),Z4628,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1265,(R Z5661 u96 96),Z1265,Z1265⟩,⟨Z2343,Z6830,Z2343,Z2343⟩,Z3456⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R Z5016 u36 36),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1436,(R Z5992 u98 98),Z1436,Z1436⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z7011 u108 108),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,Z3691⟩,⟨⟨Z691,(R Z5222 u84 84),Z691,Z691⟩,⟨Z1629,Z6308,Z1629,Z1629⟩,⟨(R u113 Z2947 113),Z7582,(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4048 u126 126)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4420 u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u18 Z973 18),(R Z5439 u48 48),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z2040,Z6608,Z2040,Z2040⟩,⟨(R u127 Z3252 127),(R (R Z7750 u98 98) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z273,(R Z4751 u84 84),Z273,Z273⟩,⟨Z1315,(R (R Z5751 u96 96) u126 126),Z1315,Z1315⟩,⟨(R u106 Z2387 106),(R Z6922 u98 98),(R u106 Z2387 106),(R u106 Z2387 106)⟩,Z3521⟩,⟨⟨(R u74 Z499 74),(R Z5071 u84 84),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1482,Z6050,Z1482,Z1482⟩,⟨(R Z2668 u36 36),Z7321,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3767⟩,⟨⟨(R u74 Z715 74),(R (R (R Z5267 u84 84) u96 96) u126 126),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1783,Z6408,Z1783,Z1783⟩,⟨(R u106 Z3001 106),(R Z7636 u104 104),(R u106 Z3001 106),(R u106 Z3001 106)⟩,(R Z4126 u86 86)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4498 u48 48),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1070 u86 86),(R (R Z5541 u96 96) u126 126),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u106 (R u74 Z2172 74) 106),(R (R Z6680 u108 108) u116 116),(R u106 (R u74 Z2172 74) 106),(R u106 (R u74 Z2172 74) 106)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z328 79),(R Z4866 u36 36),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1375,(R (R Z5783 u36 36) u48 48),Z1375,Z1375⟩,⟨(R (R Z2505 u104 104) u108 108),Z6965,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3575⟩,⟨⟨(R u79 Z551 79),Z5113,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1505,(R Z6090 u116 116),Z1505,Z1505⟩,⟨(R u118 Z2791 118),(R (R Z7380 u104 104) u116 116),(R u118 Z2791 118),(R u118 Z2791 118)⟩,Z3848⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5309 u48 48) u84 84) u126 126),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R Z6456 u98 98),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨(R u127 Z3062 127),(R Z7660 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4184⟩⟩,⟨⟨⟨Z180,(R (R Z4552 u96 96) u126 126),Z180,Z180⟩,⟨(R u88 Z1161 88),(R Z5582 u48 48),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2240 u108 108),Z6767,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3357⟩,⟨⟨(R Z379 u24 24),(R (R Z4942 u36 36) u86 86),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1402,Z5890,Z1402,Z1402⟩,⟨(R u113 Z2532 113),(R Z6987 u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3633⟩,⟨⟨(R Z616 u108 108),(R Z5155 u36 36),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R (R Z1547 u86 86) u96 96),Z6264,(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u127 Z2847 127),(R Z7439 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3882⟩,⟨⟨(R u79 Z788 79),(R (R Z5339 u86 86) u126 126),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1918,Z6504,Z1918,Z1918⟩,⟨(R Z3119 u116 116),(R Z7689 u98 98),(R Z3119 u116 116),(R Z3119 u116 116)⟩,(R Z4259 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4350,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z935,(R (R (R Z5381 u36 36) u86 86) u126 126),Z935,Z935⟩,⟨(R (R Z1972 u98 98) u104 104),(R (R Z6560 u98 98) u116 116),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R Z3201 u54 54),(R Z7720 u116 116),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u65 Z238 65),Z4684,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1283,(R Z5707 u126 126),Z1283,Z1283⟩,⟨Z2348,(R Z6836 u116 116),Z2348,Z2348⟩,Z3465⟩,⟨⟨(R u65 Z449 65),(R Z5025 u48 48),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1444 u84 84),Z6000,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u49 Z2597 49),(R (R Z7017 u104 104) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3704⟩,⟨⟨(R Z697 u10 10),(R Z5233 u84 84),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6320,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2956 113),(R Z7588 u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4072⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4450,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z980,Z5509,Z980,Z980⟩,⟨Z2083,(R Z6620 u116 116),Z2083,Z2083⟩,⟨(R u127 Z3257 127),(R (R Z7798 u104 104) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z286,(R (R Z4774 u36 36) u84 84),Z286,Z286⟩,⟨(R u74 Z1326 74),(R Z5756 u36 36),(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨Z2401,(R Z6927 u108 108),Z2401,Z2401⟩,Z3528⟩,⟨⟨(R u106 (R u74 Z503 74) 106),(R Z5075 u86 86),(R u106 (R u74 Z503 74) 106),(R u106 (R u74 Z503 74) 106)⟩,⟨Z1492,Z6058,Z1492,Z1492⟩,⟨(R Z2673 u36 36),(R Z7333 u98 98),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3793⟩,⟨⟨(R u15 Z726 15),(R (R Z5272 u36 36) u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1797,Z6420,Z1797,Z1797⟩,⟨(R Z3013 u126 126),(R Z7640 u116 116),(R Z3013 u126 126),(R Z3013 u126 126)⟩,Z4140⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4520 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1075,(R Z5555 u48 48),Z1075,Z1075⟩,⟨Z2193,Z6700,Z2193,Z2193⟩,(R (R Z3316 u96 96) u126 126)⟩,⟨⟨(R u79 Z340 79),(R Z4917 u48 48),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1388,(R Z5803 u48 48),Z1388,Z1388⟩,⟨(R u49 Z2515 49),(R Z6972 u98 98),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3593⟩,⟨⟨Z562,(R Z5134 u48 48),Z562,Z562⟩,⟨Z1510,Z6234,Z1510,Z1510⟩,⟨(R (R u118 (R Z2803 u86 86) 118) u126 126),Z7411,(R (R u118 (R Z2803 u86 86) 118) u126 126),(R (R u118 (R Z2803 u86 86) 118) u126 126)⟩,Z3860⟩,⟨⟨(R u79 Z754 79),(R Z5314 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R (R (R Z1870 u98 98) u104 104) u108 108) u116 116),(R Z6474 u108 108),(R (R (R (R Z1870 u98 98) u104 104) u108 108) u116 116),(R (R (R (R Z1870 u98 98) u104 104) u108 108) u116 116)⟩,⟨Z3082,(R (R Z7668 u104 104) u108 108),Z3082,Z3082⟩,(R Z4202 u84 84)⟩⟩,⟨⟨⟨Z189,(R Z4568 u36 36),Z189,Z189⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R Z5598 u36 36) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2300,Z6775,Z2300,Z2300⟩,Z3378⟩,⟨⟨Z390,Z4966,Z390,Z390⟩,⟨Z1406,Z5956,Z1406,Z1406⟩,⟨(R u113 Z2536 113),(R Z6992 u98 98),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3641⟩,⟨⟨(R u15 Z634 15),(R (R Z5189 u48 48) u126 126),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1551 u86 86) u126 126),(R Z6276 u108 108),(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,⟨Z2859,(R (R Z7471 u104 104) u116 116),Z2859,Z2859⟩,Z3980⟩,⟨⟨(R Z810 u96 96),(R (R Z5348 u48 48) u86 86),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1923,(R Z6516 u108 108),Z1923,Z1923⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R Z7694 u98 98) u116 116),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩,(R (R Z4272 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4380 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z960,(R (R Z5393 u48 48) u86 86),Z960,Z960⟩,⟨Z2016,(R Z6576 u104 104),Z2016,Z2016⟩,⟨(R u63 Z3237 63),Z7729,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z261,(R Z4696 u48 48),Z261,Z261⟩,⟨Z1288,(R (R (R Z5713 u36 36) u48 48) u96 96),Z1288,Z1288⟩,⟨Z2368,(R Z6869 u108 108),Z2368,Z2368⟩,Z3491⟩,⟨⟨(R u74 Z488 74),(R Z5052 u48 48),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1452,Z6016,Z1452,Z1452⟩,⟨(R u113 Z2633 113),(R Z7024 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3733⟩,⟨⟨Z705,(R (R Z5237 u36 36) u84 84),Z705,Z705⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6332 u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2978,Z7611,Z2978,Z2978⟩,Z4088⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4464,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,(R Z5521 u96 96),Z1023,Z1023⟩,⟨(R Z2105 u42 42),(R (R Z6642 u104 104) u116 116),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3261 127),(R (R Z7826 u104 104) u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z296 u86 86),(R (R Z4789 u36 36) u86 86),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R Z1336 u82 82),(R Z5762 u36 36),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6937,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3540⟩,⟨⟨(R u15 Z518 15),(R Z5080 u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1496,Z6070,Z1496,Z1496⟩,⟨(R u118 (R u113 Z2731 113) 118),Z7342,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3800⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5276 u36 36) u84 84) u126 126),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1808,Z6436,Z1808,Z1808⟩,⟨(R u63 Z3037 63),(R (R Z7645 u98 98) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4152 u36 36)⟩⟩,⟨⟨⟨Z141,(R Z4534 u96 96),Z141,Z141⟩,⟨(R u18 Z1093 18),(R Z5562 u48 48),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨Z2212,Z6716,Z2212,Z2212⟩,Z3322⟩,⟨⟨(R u79 Z346 79),(R (R Z4926 u84 84) u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1393,(R Z5833 u48 48),Z1393,Z1393⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6978,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3614⟩,⟨⟨(R Z588 u10 10),(R (R Z5138 u36 36) u96 96),(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1514,Z6246,Z1514,Z1514⟩,⟨(R u63 Z2814 63),(R Z7424 u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3868⟩,⟨⟨(R u15 Z759 15),(R Z5318 u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1893,(R Z6482 u116 116),Z1893,Z1893⟩,⟨Z3087,(R Z7673 u108 108),Z3087,Z3087⟩,(R Z4230 u84 84)⟩⟩,⟨⟨⟨(R Z193 u84 84),(R Z4584 u36 36),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z5612 u36 36),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2327,(R Z6790 u116 116),Z2327,Z2327⟩,Z3397⟩,⟨⟨(R Z401 u104 104),(R Z4975 u48 48),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1410,Z5972,Z1410,Z1410⟩,⟨(R u113 Z2540 113),(R (R Z6996 u98 98) u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3666⟩,⟨⟨(R u79 Z648 79),(R (R Z5196 u84 84) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6284 u116 116),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u118 (R u88 Z2900 88) 118),Z7569,(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩,(R Z4006 u96 96)⟩,⟨⟨(R u18 Z875 18),(R (R Z5362 u86 86) u126 126),(R u18 Z875 18),(R u18 Z875 18)⟩,⟨Z1928,Z6532,Z1928,Z1928⟩,⟨(R u63 Z3127 63),(R Z7702 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4294 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4312 u86 86) u126 126),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u18 (R Z887 u17 17) 18),(R (R (R Z5372 u86 86) u96 96) u126 126),(R u18 (R Z887 u17 17) 18),(R u18 (R Z887 u17 17) 18)⟩,⟨Z1937,(R (R Z6542 u98 98) u104 104),Z1937,Z1937⟩,⟨(R u127 Z3164 127),Z7708,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z221 65),Z4612,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1259 u17 17),(R (R Z5653 u36 36) u96 96),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2339,Z6825,Z2339,Z2339⟩,Z3451⟩,⟨⟨(R u1 Z426 1),(R (R Z5008 u48 48) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1423,Z5986,Z1423,Z1423⟩,⟨(R u49 Z2549 49),Z7003,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3684⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5204 u48 48) u84 84) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6302,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2932 49),Z7577,(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4034 u48 48)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4406 u48 48),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z967 u84 84),Z5418,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2029,(R Z6592 u116 116),Z2029,Z2029⟩,⟨(R u127 Z3249 127),(R Z7744 u98 98),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z270,(R Z4732 u126 126),Z270,Z270⟩,⟨(R u18 Z1303 18),(R (R Z5747 u48 48) u96 96),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u106 Z2379 106),Z6919,(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3500⟩,⟨⟨(R u74 Z496 74),(R (R Z5063 u36 36) u84 84),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1479,Z6040,Z1479,Z1479⟩,⟨Z2654,(R Z7300 u104 104),Z2654,Z2654⟩,Z3756⟩,⟨⟨(R u74 Z710 74),(R (R (R Z5258 u36 36) u84 84) u96 96),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R (R Z1736 u36 36) u42 42),Z6402,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R Z2991 u42 42),(R Z7633 u98 98),(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z4116⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4482,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1048 u17 17),(R Z5533 u96 96),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z2135,Z6672,Z2135,Z2135⟩,(R u63 Z3268 63)⟩,⟨⟨(R u15 Z308 15),(R Z4859 u36 36),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1369,(R (R Z5779 u36 36) u48 48),Z1369,Z1369⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6943 u116 116),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,Z3564⟩,⟨⟨(R u79 Z544 79),(R Z5086 u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1502,(R Z6084 u108 108),Z1502,Z1502⟩,⟨(R u113 Z2744 113),Z7352,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3842⟩,⟨⟨(R u79 Z746 79),(R Z5301 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1815,Z6450,Z1815,Z1815⟩,⟨(R u127 Z3056 127),(R Z7651 u98 98),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4174 u48 48)⟩⟩,⟨⟨⟨Z172,(R Z4544 u96 96),Z172,Z172⟩,⟨(R u88 Z1156 88),Z5579,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2236 u108 108),Z6727,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3341⟩,⟨⟨(R Z374 u24 24),(R Z4938 u86 86),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1399,(R (R Z5859 u48 48) u126 126),Z1399,Z1399⟩,⟨(R u113 Z2529 113),Z6984,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3619⟩,⟨⟨(R u74 Z602 74),(R Z5148 u36 36),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1519,(R Z6256 u98 98),Z1519,Z1519⟩,⟨(R u127 Z2840 127),Z7435,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3879⟩,⟨⟨(R u15 Z766 15),(R (R Z5330 u36 36) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1906,(R Z6496 u98 98),Z1906,Z1906⟩,⟨Z3101,(R Z7682 u116 116),Z3101,Z3101⟩,(R (R Z4250 u84 84) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R Z4328 u96 96),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨Z922,(R (R Z5377 u36 36) u86 86),Z922,Z922⟩,⟨(R u118 Z1958 118),(R (R Z6552 u98 98) u108 108),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z3196,(R Z7714 u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z232 65),(R Z4636 u48 48),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1273,(R (R Z5662 u96 96) u126 126),Z1273,Z1273⟩,⟨Z2344,Z6831,Z2344,Z2344⟩,Z3458⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z5017 u36 36) u48 48),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R (R Z1441 u84 84) u96 96),Z5994,(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨Z2594,Z7012,Z2594,Z2594⟩,Z3696⟩,⟨⟨(R Z694 u10 10),(R (R Z5224 u84 84) u96 96),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R Z1630 u24 24),(R Z6310 u98 98),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2952 113),Z7584,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4052⟩⟩,⟨⟨⟨Z35,(R Z4428 u96 96),Z35,Z35⟩,⟨(R u18 Z974 18),(R Z5462 u96 96),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z2046,(R Z6612 u108 108),Z2046,Z2046⟩,⟨(R u127 Z3253 127),(R (R (R Z7751 u98 98) u104 104) u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z275,(R Z4752 u86 86),Z275,Z275⟩,⟨(R u74 Z1317 74),(R (R Z5752 u96 96) u126 126),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2389,Z6924,Z2389,Z2389⟩,Z3524⟩,⟨⟨(R u106 (R u74 Z500 74) 106),(R (R Z5072 u84 84) u126 126),(R u106 (R u74 Z500 74) 106),(R u106 (R u74 Z500 74) 106)⟩,⟨Z1483,Z6052,Z1483,Z1483⟩,⟨(R Z2670 u36 36),Z7326,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3771⟩,⟨⟨(R u74 Z716 74),(R (R Z5268 u36 36) u84 84),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R Z1788 u36 36),(R Z6410 u98 98),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u106 Z3005 106),Z7637,(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z4130⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4500 u48 48),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1071 u86 86),(R (R Z5547 u36 36) u48 48),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u106 (R u74 Z2181 74) 106),(R Z6686 u108 108),(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z331 79),(R Z4899 u48 48),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1376,(R (R Z5784 u36 36) u48 48),Z1376,Z1376⟩,⟨(R u49 Z2509 49),(R Z6968 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3578⟩,⟨⟨(R u79 Z555 79),(R Z5114 u126 126),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1507,(R Z6092 u116 116),Z1507,Z1507⟩,⟨(R (R u118 Z2800 118) u126 126),(R (R Z7389 u108 108) u116 116),(R (R u118 Z2800 118) u126 126),(R (R u118 Z2800 118) u126 126)⟩,Z3849⟩,⟨⟨(R u79 Z750 79),(R Z5310 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),Z6460,(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨(R u127 Z3063 127),(R Z7662 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4186 u126 126)⟩⟩,⟨⟨⟨Z182,(R Z4556 u36 36),Z182,Z182⟩,⟨(R u88 Z1162 88),(R (R Z5583 u48 48) u126 126),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2241,Z6768,Z2241,Z2241⟩,Z3359⟩,⟨⟨Z380,(R Z4943 u86 86),Z380,Z380⟩,⟨Z1403,Z5910,Z1403,Z1403⟩,⟨(R u113 Z2533 113),Z6988,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3635⟩,⟨⟨Z618,(R (R Z5156 u36 36) u126 126),Z618,Z618⟩,⟨(R (R (R Z1548 u86 86) u96 96) u126 126),(R Z6266 u104 104),(R (R (R Z1548 u86 86) u96 96) u126 126),(R (R (R Z1548 u86 86) u96 96) u126 126)⟩,⟨(R u127 Z2849 127),Z7440,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3885⟩,⟨⟨(R u79 Z789 79),(R Z5340 u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1919,(R Z6508 u104 104),Z1919,Z1919⟩,⟨(R Z3120 u108 108),(R (R Z7690 u98 98) u104 104),(R Z3120 u108 108),(R Z3120 u108 108)⟩,(R Z4260 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4354 u48 48),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z939 u17 17),(R Z5384 u86 86),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨Z1977,(R Z6566 u98 98),Z1977,Z1977⟩,⟨(R Z3202 u54 54),Z7722,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u65 Z239 65),Z4688,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1285,(R (R Z5708 u36 36) u96 96),Z1285,Z1285⟩,⟨Z2356,(R Z6851 u108 108),Z2356,Z2356⟩,Z3467⟩,⟨⟨(R u65 Z450 65),(R Z5032 u48 48),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z6002 u104 104),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u49 Z2598 49),(R Z7018 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3716⟩,⟨⟨(R u74 Z702 74),(R (R Z5234 u84 84) u126 126),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6324 u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2958 113),(R Z7591 u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4080 u96 96)⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z4454 u48 48),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u18 Z984 18),(R Z5510 u96 96),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z2095,Z6628,Z2095,Z2095⟩,⟨(R u127 Z3258 127),(R Z7799 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z288,(R Z4775 u84 84),Z288,Z288⟩,⟨Z1327,(R (R Z5757 u36 36) u48 48),Z1327,Z1327⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6929 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3531⟩,⟨⟨(R u106 (R u74 Z504 74) 106),(R (R Z5077 u86 86) u96 96),(R u106 (R u74 Z504 74) 106),(R u106 (R u74 Z504 74) 106)⟩,⟨Z1493,(R Z6062 u98 98),Z1493,Z1493⟩,⟨Z2700,(R Z7336 u104 104),Z2700,Z2700⟩,Z3794⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5273 u36 36) u48 48) u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1798,(R Z6422 u104 104),Z1798,Z1798⟩,⟨Z3018,Z7642,Z3018,Z3018⟩,Z4142⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4522 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u18 Z1081 18),Z5557,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z2198,(R Z6706 u116 116),Z2198,Z2198⟩,Z3317⟩,⟨⟨(R u79 Z341 79),(R (R Z4921 u84 84) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1389,(R Z5807 u48 48),Z1389,Z1389⟩,⟨(R u49 Z2516 49),Z6974,(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3594⟩,⟨⟨Z565,Z5135,Z565,Z565⟩,⟨Z1511,Z6236,Z1511,Z1511⟩,⟨(R (R u118 (R Z2804 u86 86) 118) u126 126),Z7417,(R (R u118 (R Z2804 u86 86) 118) u126 126),(R (R u118 (R Z2804 u86 86) 118) u126 126)⟩,Z3861⟩,⟨⟨(R u79 Z755 79),(R Z5315 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1871,(R Z6475 u108 108),Z1871,Z1871⟩,⟨Z3083,(R Z7669 u104 104),Z3083,Z3083⟩,(R (R Z4210 u84 84) u96 96)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4572 u36 36),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z5606 u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2318,(R Z6776 u116 116),Z2318,Z2318⟩,Z3380⟩,⟨⟨(R u88 Z391 88),(R Z4968 u96 96),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1407,Z5966,Z1407,Z1407⟩,⟨(R u113 Z2537 113),(R Z6993 u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3642⟩,⟨⟨(R u79 Z645 79),(R Z5192 u126 126),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R (R Z1552 u86 86) u96 96) u126 126),Z6278,(R (R (R Z1552 u86 86) u96 96) u126 126),(R (R (R Z1552 u86 86) u96 96) u126 126)⟩,⟨(R (R Z2881 u24 24) u54 54),(R Z7476 u116 116),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩,Z3996⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5352 u86 86) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1924,Z6520,Z1924,Z1924⟩,⟨Z3124,(R Z7696 u98 98),Z3124,Z3124⟩,(R (R Z4276 u36 36) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4384 u36 36),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z961,(R (R Z5404 u48 48) u86 86),Z961,Z961⟩,⟨(R Z2024 u104 104),Z6580,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3238 63),(R Z7731 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z262,(R Z4712 u48 48),Z262,Z262⟩,⟨(R u18 Z1290 18),(R (R Z5715 u36 36) u96 96),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R (R Z2370 u42 42) u48 48),(R (R Z6875 u108 108) u116 116),(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,Z3493⟩,⟨⟨(R u106 (R u74 Z489 74) 106),(R (R Z5053 u48 48) u126 126),(R u106 (R u74 Z489 74) 106),(R u106 (R u74 Z489 74) 106)⟩,⟨Z1456,(R Z6018 u116 116),Z1456,Z1456⟩,⟨(R u113 Z2634 113),(R (R Z7028 u108 108) u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3738⟩,⟨⟨Z706,(R Z5245 u84 84),Z706,Z706⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6336,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2986 u42 42),(R Z7617 u104 104),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z4098⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4466 u126 126),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1025,(R Z5528 u48 48),Z1025,Z1025⟩,⟨(R Z2107 u42 42),(R (R Z6644 u104 104) u116 116),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3263 127),(R (R Z7831 u104 104) u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z297 u86 86),(R (R Z4795 u48 48) u86 86),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1341,(R (R Z5764 u36 36) u48 48),Z1341,Z1341⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6939 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3553⟩,⟨⟨(R u15 Z519 15),(R Z5082 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1497,Z6072,Z1497,Z1497⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z7343 u98 98),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3823⟩,⟨⟨(R u79 Z742 79),(R (R Z5281 u48 48) u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1810,(R Z6438 u116 116),Z1810,Z1810⟩,⟨(R u127 Z3045 127),(R Z7646 u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4156⟩⟩,⟨⟨⟨Z158,(R Z4536 u96 96),Z158,Z158⟩,⟨(R (R Z1100 u24 24) u54 54),Z5564,(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨Z2214,Z6719,Z2214,Z2214⟩,Z3324⟩,⟨⟨Z353,(R (R Z4927 u36 36) u84 84),Z353,Z353⟩,⟨Z1394,(R (R Z5834 u48 48) u126 126),Z1394,Z1394⟩,⟨(R u113 Z2525 113),(R Z6979 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3615⟩,⟨⟨Z590,(R (R Z5144 u48 48) u96 96),Z590,Z590⟩,⟨Z1515,Z6248,Z1515,Z1515⟩,⟨(R u63 Z2815 63),(R Z7429 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3873⟩,⟨⟨(R u15 Z760 15),(R (R Z5323 u48 48) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1894,(R Z6484 u116 116),Z1894,Z1894⟩,⟨Z3088,(R Z7675 u116 116),Z3088,Z3088⟩,(R (R Z4238 u48 48) u84 84)⟩⟩,⟨⟨⟨Z194,Z4592,Z194,Z194⟩,⟨Z1235,(R (R Z5613 u36 36) u48 48),Z1235,Z1235⟩,⟨Z2329,Z6817,Z2329,Z2329⟩,Z3399⟩,⟨⟨Z406,(R Z4980 u96 96),Z406,Z406⟩,⟨Z1411,Z5978,Z1411,Z1411⟩,⟨Z2541,(R Z6997 u98 98),Z2541,Z2541⟩,Z3668⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5197 u84 84) u86 86) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6290,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2912,(R Z7571 u104 104),Z2912,Z2912⟩,(R Z4008 u96 96)⟩,⟨⟨(R u18 Z876 18),(R (R (R Z5363 u36 36) u86 86) u96 96),(R u18 Z876 18),(R u18 Z876 18)⟩,⟨Z1929,(R Z6534 u98 98),Z1929,Z1929⟩,⟨(R u63 Z3128 63),Z7704,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4296 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4316,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u18 (R Z888 u17 17) 18),(R (R Z5373 u36 36) u86 86),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z1939,(R (R Z6544 u98 98) u104 104),Z1939,Z1939⟩,⟨(R u127 Z3165 127),(R Z7709 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z225 65),Z4616,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1260 u17 17),(R (R Z5659 u48 48) u96 96),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2341,(R Z6826 u116 116),Z2341,Z2341⟩,Z3452⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z5010 u96 96),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1424,Z5988,Z1424,Z1424⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z7009 u104 104),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3686⟩,⟨⟨Z669,(R (R Z5206 u84 84) u86 86),Z669,Z669⟩,⟨(R Z1627 u24 24),Z6304,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2940 113),Z7580,(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z4036 u48 48)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4408 u48 48),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z969,(R Z5427 u48 48),Z969,Z969⟩,⟨Z2033,Z6600,Z2033,Z2033⟩,⟨(R u127 Z3250 127),(R (R Z7745 u98 98) u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z271,(R Z4741 u36 36),Z271,Z271⟩,⟨(R u18 Z1306 18),(R (R Z5748 u48 48) u96 96),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R u106 Z2381 106),Z6920,(R u106 Z2381 106),(R u106 Z2381 106)⟩,Z3505⟩,⟨⟨(R u74 Z497 74),(R Z5064 u84 84),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1480,Z6042,Z1480,Z1480⟩,⟨Z2656,(R Z7304 u116 116),Z2656,Z2656⟩,Z3763⟩,⟨⟨Z711,(R (R (R Z5264 u48 48) u84 84) u96 96),Z711,Z711⟩,⟨(R Z1737 u42 42),Z6404,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u106 Z2994 106),Z7634,(R u106 Z2994 106),(R u106 Z2994 106)⟩,(R Z4120 u126 126)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4492,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1049 u17 17),(R (R Z5538 u48 48) u96 96),(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨(R u106 Z2168 106),(R Z6676 u108 108),(R u106 Z2168 106),(R u106 Z2168 106)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z309 15),(R Z4862 u36 36),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1370,(R Z5781 u36 36),Z1370,Z1370⟩,⟨(R Z2503 u108 108),Z6959,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3566⟩,⟨⟨(R u79 Z545 79),(R (R Z5087 u86 86) u126 126),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1503,Z6086,Z1503,Z1503⟩,⟨(R u113 Z2745 113),(R (R Z7357 u98 98) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3843⟩,⟨⟨(R u79 Z747 79),(R Z5305 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1817,Z6452,Z1817,Z1817⟩,⟨(R u127 Z3057 127),(R Z7655 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4176 u48 48)⟩⟩,⟨⟨⟨Z174,(R Z4548 u96 96),Z174,Z174⟩,⟨(R u88 Z1158 88),(R Z5580 u126 126),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2237 u108 108),(R Z6728 u116 116),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3351⟩,⟨⟨(R Z377 u24 24),(R Z4939 u86 86),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1400,(R Z5864 u48 48),Z1400,Z1400⟩,⟨(R u113 Z2530 113),(R Z6985 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3620⟩,⟨⟨(R u74 Z605 74),(R Z5152 u36 36),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1520,Z6260,Z1520,Z1520⟩,⟨(R u127 Z2841 127),Z7436,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3880⟩,⟨⟨(R u79 Z785 79),(R (R Z5336 u48 48) u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1912,Z6498,Z1912,Z1912⟩,⟨Z3110,(R Z7686 u116 116),Z3110,Z3110⟩,(R (R Z4252 u84 84) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4336,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z923,(R (R (R Z5378 u36 36) u48 48) u86 86),Z923,Z923⟩,⟨(R u118 Z1960 118),(R Z6556 u98 98),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R Z3199 u54 54),(R (R Z7715 u104 104) u116 116),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u65 Z233 65),Z4676,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1274,(R (R Z5671 u36 36) u126 126),Z1274,Z1274⟩,⟨Z2345,(R Z6832 u104 104),Z2345,Z2345⟩,Z3460⟩,⟨⟨(R u65 Z446 65),(R Z5019 u36 36),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1442 u84 84) u96 96),Z5996,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u49 Z2595 49),(R Z7013 u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3697⟩,⟨⟨Z695,(R (R Z5225 u36 36) u84 84),Z695,Z695⟩,⟨(R Z1631 u24 24),(R Z6312 u98 98),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2953 113),(R Z7585 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4054 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4436,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z978,(R Z5464 u36 36),Z978,Z978⟩,⟨(R Z2053 u36 36),Z6616,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u127 Z3254 127),(R (R (R Z7760 u98 98) u108 108) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z277,(R Z4758 u36 36),Z277,Z277⟩,⟨(R u74 Z1320 74),(R Z5753 u36 36),(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨(R u106 Z2392 106),(R Z6925 u104 104),(R u106 Z2392 106),(R u106 Z2392 106)⟩,Z3525⟩,⟨⟨(R u106 (R u74 Z501 74) 106),(R Z5073 u86 86),(R u106 (R u74 Z501 74) 106),(R u106 (R u74 Z501 74) 106)⟩,⟨Z1490,Z6054,Z1490,Z1490⟩,⟨(R Z2671 u36 36),Z7331,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3773⟩,⟨⟨Z717,(R (R Z5269 u36 36) u84 84),Z717,Z717⟩,⟨(R Z1789 u36 36),(R Z6412 u98 98),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z3006,(R Z7638 u108 108),Z3006,Z3006⟩,Z4136⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4510 u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1072 u86 86),(R (R Z5550 u36 36) u126 126),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),(R Z6688 u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u79 Z334 79),(R Z4905 u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1381,(R (R (R Z5785 u36 36) u48 48) u126 126),Z1381,Z1381⟩,⟨(R u49 Z2510 49),Z6970,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3589⟩,⟨⟨(R u79 Z556 79),(R Z5127 u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1508,Z6098,Z1508,Z1508⟩,⟨(R (R u118 (R Z2801 u86 86) 118) u126 126),(R Z7392 u116 116),(R (R u118 (R Z2801 u86 86) 118) u126 126),(R (R u118 (R Z2801 u86 86) 118) u126 126)⟩,Z3854⟩,⟨⟨(R u79 Z751 79),(R (R Z5312 u84 84) u126 126),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R (R Z1868 u98 98) u108 108) u116 116),Z6464,(R (R (R Z1868 u98 98) u108 108) u116 116),(R (R (R Z1868 u98 98) u108 108) u116 116)⟩,⟨Z3068,(R Z7664 u116 116),Z3068,Z3068⟩,(R (R Z4190 u84 84) u86 86)⟩⟩,⟨⟨⟨Z185,(R Z4560 u36 36),Z185,Z185⟩,⟨Z1181,Z5584,Z1181,Z1181⟩,⟨Z2252,(R Z6772 u104 104),Z2252,Z2252⟩,Z3372⟩,⟨⟨(R u88 Z382 88),(R (R Z4948 u48 48) u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1404,(R Z5915 u98 98),Z1404,Z1404⟩,⟨(R u113 Z2534 113),(R Z6989 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3637⟩,⟨⟨(R u15 Z621 15),(R Z5161 u48 48),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1549 u96 96) u126 126),Z6270,(R (R Z1549 u96 96) u126 126),(R (R Z1549 u96 96) u126 126)⟩,⟨(R u127 Z2850 127),(R Z7441 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3886⟩,⟨⟨(R u79 Z791 79),(R (R Z5341 u86 86) u96 96),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1920,Z6512,Z1920,Z1920⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z7691 u98 98),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩,(R Z4266 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4356 u48 48),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z940 u17 17),(R (R Z5386 u48 48) u86 86),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1978,(R Z6568 u98 98),Z1978,Z1978⟩,⟨(R Z3203 u54 54),(R (R Z7724 u108 108) u116 116),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z244,(R Z4692 u126 126),Z244,Z244⟩,⟨Z1286,(R (R Z5711 u36 36) u96 96),Z1286,Z1286⟩,⟨Z2357,(R (R Z6864 u104 104) u108 108),Z2357,Z2357⟩,Z3488⟩,⟨⟨(R u65 Z452 65),(R Z5043 u48 48),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1446 u84 84) u96 96),Z6008,(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨(R u49 Z2610 49),(R (R Z7019 u104 104) u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3719⟩,⟨⟨(R u74 Z703 74),(R Z5235 u84 84),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6328,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2965,(R Z7596 u98 98),Z2965,Z2965⟩,(R Z4084 u36 36)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4456 u48 48),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u18 Z985 18),(R Z5511 u36 36),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z2096,(R (R Z6636 u104 104) u108 108),Z2096,Z2096⟩,⟨(R u127 Z3259 127),(R (R Z7800 u104 104) u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4780 u48 48) u84 84),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u74 Z1330 74),(R Z5759 u36 36),(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6935,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3536⟩,⟨⟨(R u74 Z506 74),(R (R Z5078 u36 36) u86 86),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1494,(R Z6064 u98 98),Z1494,Z1494⟩,⟨(R u49 Z2719 49),(R Z7338 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3797⟩,⟨⟨(R u15 Z732 15),(R (R Z5274 u36 36) u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1799,Z6428,Z1799,Z1799⟩,⟨(R u63 Z3024 63),(R Z7643 u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4146 u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4524 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u18 Z1082 18),(R Z5558 u126 126),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2204,(R Z6708 u116 116),Z2204,Z2204⟩,Z3318⟩,⟨⟨(R u79 Z343 79),(R Z4923 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1390,(R Z5812 u48 48),Z1390,Z1390⟩,⟨(R u49 Z2518 49),(R Z6975 u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3595⟩,⟨⟨Z585,Z5136,Z585,Z585⟩,⟨Z1512,Z6242,Z1512,Z1512⟩,⟨(R (R u118 (R Z2805 u86 86) 118) u126 126),Z7422,(R (R u118 (R Z2805 u86 86) 118) u126 126),(R (R u118 (R Z2805 u86 86) 118) u126 126)⟩,Z3864⟩,⟨⟨(R u79 Z757 79),(R (R Z5316 u86 86) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1873,(R Z6476 u108 108),Z1873,Z1873⟩,⟨Z3085,(R (R Z7670 u104 104) u116 116),Z3085,Z3085⟩,(R (R Z4214 u36 36) u84 84)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z4574 u36 36) u48 48),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5608 u36 36),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2319,Z6782,Z2319,Z2319⟩,Z3392⟩,⟨⟨(R u88 Z393 88),(R Z4969 u36 36),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1408,Z5968,Z1408,Z1408⟩,⟨(R u113 Z2538 113),(R (R Z6994 u98 98) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3661⟩,⟨⟨(R u79 Z646 79),(R (R Z5194 u84 84) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1553,Z6280,Z1553,Z1553⟩,⟨(R (R Z2883 u24 24) u54 54),Z7567,(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩,Z4000⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5353 u36 36) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1925,(R Z6522 u116 116),Z1925,Z1925⟩,⟨(R u63 Z3125 63),Z7697,(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R Z4284 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4392,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z964 u84 84),(R (R Z5412 u48 48) u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2025 u104 104),(R Z6584 u108 108),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3240 63),(R Z7735 u98 98),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z263,(R Z4716 u48 48),Z263,Z263⟩,⟨(R u18 Z1293 18),(R (R (R Z5716 u36 36) u96 96) u126 126),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u106 Z2375 106),(R Z6878 u116 116),(R u106 Z2375 106),(R u106 Z2375 106)⟩,Z3495⟩,⟨⟨(R u74 Z491 74),(R (R Z5057 u84 84) u86 86),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1470,(R Z6020 u116 116),Z1470,Z1470⟩,⟨(R u113 Z2635 113),(R Z7031 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3739⟩,⟨⟨Z707,(R (R Z5247 u84 84) u96 96),Z707,Z707⟩,⟨(R (R Z1733 u36 36) u42 42),(R Z6338 u116 116),(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨Z2987,(R Z7626 u108 108),Z2987,Z2987⟩,Z4100⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4468 u126 126),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1027,Z5530,Z1027,Z1027⟩,⟨(R Z2108 u42 42),(R Z6656 u108 108),(R Z2108 u42 42),(R Z2108 u42 42)⟩,Z3264⟩,⟨⟨(R Z298 u86 86),(R Z4822 u48 48),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1343,(R Z5774 u36 36),Z1343,Z1343⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6940,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3555⟩,⟨⟨(R u15 Z531 15),(R Z5083 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1499,Z6078,Z1499,Z1499⟩,⟨(R u118 (R u113 Z2733 113) 118),Z7347,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,Z3829⟩,⟨⟨(R u79 Z743 79),(R Z5283 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1812,(R Z6440 u116 116),Z1812,Z1812⟩,⟨(R u127 Z3049 127),(R (R Z7647 u98 98) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4158⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4538 u48 48) u96 96),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1129,(R Z5565 u126 126),Z1129,Z1129⟩,⟨Z2229,Z6720,Z2229,Z2229⟩,Z3325⟩,⟨⟨Z354,(R (R Z4933 u48 48) u84 84),Z354,Z354⟩,⟨Z1395,(R Z5853 u48 48),Z1395,Z1395⟩,⟨(R u113 Z2526 113),Z6981,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3616⟩,⟨⟨(R u74 Z593 74),(R Z5145 u96 96),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1516,Z6250,Z1516,Z1516⟩,⟨(R u63 Z2826 63),(R Z7431 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3874⟩,⟨⟨(R u15 Z761 15),(R Z5327 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1896,Z6490,Z1896,Z1896⟩,⟨Z3091,(R Z7678 u108 108),Z3091,Z3091⟩,(R (R Z4240 u48 48) u84 84)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4600,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1236,(R Z5615 u36 36),Z1236,Z1236⟩,⟨Z2330,Z6818,Z2330,Z2330⟩,Z3432⟩,⟨⟨(R u1 Z421 1),(R Z4981 u36 36),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1412,Z5980,Z1412,Z1412⟩,⟨(R u49 Z2543 49),(R (R Z6998 u98 98) u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3670⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5198 u36 36) u84 84) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6292,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2917 49),Z7572,(R u49 Z2917 49),(R u49 Z2917 49)⟩,(R Z4012 u36 36)⟩,⟨⟨(R u18 Z877 18),(R (R Z5364 u86 86) u96 96),(R u18 Z877 18),(R u18 Z877 18)⟩,⟨Z1931,(R Z6536 u98 98),Z1931,Z1931⟩,⟨(R u63 Z3140 63),(R Z7705 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R (R Z4298 u48 48) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4320,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u18 (R Z889 u17 17) 18),(R (R Z5374 u36 36) u86 86),(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨Z1942,(R Z6546 u98 98),Z1942,Z1942⟩,⟨(R u127 Z3166 127),(R Z7712 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4620 u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1262,(R Z5660 u96 96),Z1262,Z1262⟩,⟨Z2342,(R Z6829 u98 98),Z2342,Z2342⟩,Z3455⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z5012 u36 36),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1430,(R Z5990 u98 98),Z1430,Z1430⟩,⟨(R u49 (R u18 Z2551 18) 49),Z7010,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3690⟩,⟨⟨Z671,(R (R Z5212 u36 36) u84 84),Z671,Z671⟩,⟨(R Z1628 u24 24),Z6306,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2943 113),(R Z7581 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z4046 u126 126)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4415,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u18 Z972 18),Z5429,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z2034,(R Z6604 u104 104),Z2034,Z2034⟩,⟨(R u127 Z3251 127),(R (R (R Z7749 u98 98) u104 104) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z272,(R Z4747 u48 48),Z272,Z272⟩,⟨(R Z1311 u10 10),(R (R (R Z5749 u48 48) u96 96) u126 126),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R u106 Z2385 106),Z6921,(R u106 Z2385 106),(R u106 Z2385 106)⟩,Z3517⟩,⟨⟨(R u106 (R u74 Z498 74) 106),(R (R Z5069 u48 48) u84 84),(R u106 (R u74 Z498 74) 106),(R u106 (R u74 Z498 74) 106)⟩,⟨Z1481,Z6044,Z1481,Z1481⟩,⟨Z2665,Z7320,Z2665,Z2665⟩,Z3765⟩,⟨⟨(R u74 Z714 74),(R (R Z5266 u84 84) u96 96),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1765,Z6406,Z1765,Z1765⟩,⟨Z2995,Z7635,Z2995,Z2995⟩,(R Z4122 u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4494,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1063,(R Z5540 u96 96),Z1063,Z1063⟩,⟨(R u106 (R u74 Z2169 74) 106),(R (R Z6678 u108 108) u116 116),(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u15 Z320 15),(R (R Z4864 u36 36) u48 48),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1371,(R (R Z5782 u36 36) u126 126),Z1371,Z1371⟩,⟨(R Z2504 u104 104),Z6960,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3572⟩,⟨⟨(R u79 Z550 79),(R Z5104 u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1504,Z6088,Z1504,Z1504⟩,⟨(R u118 Z2782 118),(R (R Z7359 u98 98) u116 116),(R u118 Z2782 118),(R u118 Z2782 118)⟩,Z3847⟩,⟨⟨(R u79 Z748 79),(R (R Z5308 u48 48) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R (R (R Z1865 u98 98) u104 104) u108 108) u116 116),(R Z6454 u98 98),(R (R (R (R Z1865 u98 98) u104 104) u108 108) u116 116),(R (R (R (R Z1865 u98 98) u104 104) u108 108) u116 116)⟩,⟨(R u127 Z3061 127),(R Z7657 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4178⟩⟩,⟨⟨⟨Z178,(R (R Z4550 u96 96) u126 126),Z178,Z178⟩,⟨(R u88 Z1159 88),(R Z5581 u48 48),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2238 u108 108),Z6764,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3352⟩,⟨⟨(R Z378 u24 24),(R (R Z4941 u86 86) u96 96),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1401,(R (R Z5865 u48 48) u126 126),Z1401,Z1401⟩,⟨(R u113 Z2531 113),Z6986,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3632⟩,⟨⟨Z608,(R (R Z5153 u36 36) u48 48),Z608,Z608⟩,⟨Z1532,Z6262,Z1532,Z1532⟩,⟨(R u127 Z2846 127),(R Z7437 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3881⟩,⟨⟨(R u79 Z786 79),(R Z5338 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1913,Z6500,Z1913,Z1913⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7688 u98 98),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩,(R Z4254 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4348,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z934,(R (R Z5380 u36 36) u86 86),Z934,Z934⟩,⟨(R u118 Z1970 118),(R (R Z6558 u98 98) u116 116),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z3200,(R Z7717 u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z237 65),(R Z4680 u48 48),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1282,(R (R Z5704 u48 48) u126 126),Z1282,Z1282⟩,⟨Z2347,(R Z6834 u108 108),Z2347,Z2347⟩,Z3462⟩,⟨⟨(R u65 Z447 65),(R (R Z5020 u36 36) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1443 u96 96),Z5998,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u49 Z2596 49),Z7015,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3703⟩,⟨⟨(R Z696 u10 10),(R (R Z5231 u48 48) u84 84),(R Z696 u10 10),(R Z696 u10 10)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6316,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2955 113),Z7587,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4068⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z4448,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z979,(R (R Z5472 u36 36) u126 126),Z979,Z979⟩,⟨(R (R Z2056 u36 36) u48 48),(R Z6618 u116 116),(R (R Z2056 u36 36) u48 48),(R (R Z2056 u36 36) u48 48)⟩,⟨(R u127 Z3255 127),(R (R Z7767 u98 98) u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z284,(R (R Z4768 u84 84) u86 86),Z284,Z284⟩,⟨(R u74 Z1324 74),(R Z5755 u36 36),(R u74 Z1324 74),(R u74 Z1324 74)⟩,⟨(R Z2398 u126 126),Z6926,(R Z2398 u126 126),(R Z2398 u126 126)⟩,Z3527⟩,⟨⟨(R u74 Z502 74),(R Z5074 u86 86),(R u74 Z502 74),(R u74 Z502 74)⟩,⟨Z1491,Z6056,Z1491,Z1491⟩,⟨(R Z2672 u36 36),Z7332,(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3774⟩,⟨⟨Z721,(R (R Z5271 u36 36) u84 84),Z721,Z721⟩,⟨Z1796,Z6416,Z1796,Z1796⟩,⟨(R u106 Z3007 106),Z7639,(R u106 Z3007 106),(R u106 Z3007 106)⟩,Z4138⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4516 u36 36) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1074 u86 86),Z5554,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2191,(R Z6692 u116 116),Z2191,Z2191⟩,(R u127 Z3298 127)⟩,⟨⟨(R u79 Z335 79),(R Z4911 u36 36),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1382,(R (R Z5788 u36 36) u126 126),Z1382,Z1382⟩,⟨(R u49 Z2514 49),Z6971,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3591⟩,⟨⟨(R u79 Z557 79),(R Z5128 u36 36),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1509,Z6100,Z1509,Z1509⟩,⟨(R u118 (R Z2802 u86 86) 118),(R Z7396 u116 116),(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩,Z3859⟩,⟨⟨(R u79 Z753 79),(R Z5313 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z6472,(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨Z3071,Z7666,Z3071,Z3071⟩,(R Z4194 u84 84)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4566 u36 36),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u88 Z1218 88),(R Z5586 u126 126),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2295,(R Z6774 u108 108),Z2295,Z2295⟩,Z3375⟩,⟨⟨(R u88 Z385 88),(R Z4950 u86 86),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1405,Z5954,Z1405,Z1405⟩,⟨(R u113 Z2535 113),Z6991,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3639⟩,⟨⟨(R u15 Z622 15),(R Z5179 u48 48),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R (R Z1550 u86 86) u96 96) u126 126),Z6272,(R (R (R Z1550 u86 86) u96 96) u126 126),(R (R (R Z1550 u86 86) u96 96) u126 126)⟩,⟨(R u127 Z2852 127),(R Z7465 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3978⟩,⟨⟨(R u79 Z793 79),(R Z5343 u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1922,(R Z6514 u108 108),Z1922,Z1922⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z7693 u98 98),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩,(R (R Z4270 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4366 u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z941 u17 17),(R Z5388 u86 86),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z2001,Z6572,Z2001,Z2001⟩,⟨(R u63 Z3234 63),(R Z7726 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z247,(R Z4694 u48 48),Z247,Z247⟩,⟨Z1287,(R (R Z5712 u36 36) u96 96),Z1287,Z1287⟩,⟨Z2358,(R (R Z6866 u104 104) u116 116),Z2358,Z2358⟩,Z3489⟩,⟨⟨(R u74 Z486 74),(R Z5047 u48 48),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1447,(R Z6012 u108 108),Z1447,Z1447⟩,⟨(R u113 Z2632 113),(R Z7021 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3724⟩,⟨⟨(R u74 Z704 74),(R (R Z5236 u84 84) u96 96),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6330 u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2976,Z7604,Z2976,Z2976⟩,Z4086⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z4460,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u18 Z986 18),Z5512,(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R Z2104 u42 42),(R Z6640 u104 104),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3260 127),(R (R (R Z7824 u104 104) u108 108) u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z295,(R Z4782 u84 84),Z295,Z295⟩,⟨(R u74 Z1333 74),(R (R Z5760 u36 36) u126 126),(R u74 Z1333 74),(R u74 Z1333 74)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6936 u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3538⟩,⟨⟨Z512,(R Z5079 u86 86),Z512,Z512⟩,⟨Z1495,Z6068,Z1495,Z1495⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z7340 u116 116),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3799⟩,⟨⟨(R u15 Z738 15),(R (R Z5275 u36 36) u84 84),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1800,(R Z6432 u108 108),Z1800,Z1800⟩,⟨(R u63 Z3025 63),(R Z7644 u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4148 u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4532 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1084,Z5561,Z1084,Z1084⟩,⟨Z2211,Z6715,Z2211,Z2211⟩,Z3320⟩,⟨⟨(R u79 Z344 79),(R Z4924 u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1392,(R (R Z5813 u48 48) u126 126),Z1392,Z1392⟩,⟨(R u49 Z2521 49),(R Z6977 u108 108),(R u49 Z2521 49),(R u49 Z2521 49)⟩,Z3613⟩,⟨⟨(R Z586 u10 10),(R Z5137 u126 126),(R Z586 u10 10),(R Z586 u10 10)⟩,⟨Z1513,Z6244,Z1513,Z1513⟩,⟨Z2806,Z7423,Z2806,Z2806⟩,Z3866⟩,⟨⟨Z758,(R (R Z5317 u36 36) u86 86),Z758,Z758⟩,⟨Z1885,Z6480,Z1885,Z1885⟩,⟨Z3086,(R Z7672 u104 104),Z3086,Z3086⟩,(R (R Z4216 u36 36) u84 84)⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (R Z4576 u36 36) u48 48),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z5611 u36 36),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2326,(R Z6786 u104 104),Z2326,Z2326⟩,Z3395⟩,⟨⟨(R u88 Z396 88),Z4970,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1409,Z5970,Z1409,Z1409⟩,⟨(R u113 Z2539 113),(R Z6995 u98 98),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3663⟩,⟨⟨(R u79 Z647 79),(R (R Z5195 u84 84) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6282 u116 116),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u118 (R u88 Z2889 88) 118),(R Z7568 u98 98),(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩,Z4002⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5360 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1926,(R Z6524 u116 116),Z1926,Z1926⟩,⟨(R u63 Z3126 63),(R Z7700 u108 108),(R u63 Z3126 63),(R u63 Z3126 63)⟩,(R Z4292 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4400,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z965 u84 84),(R (R Z5413 u48 48) u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2027 u104 104),Z6588,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3247 63),(R (R Z7741 u98 98) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z267,(R (R Z4718 u48 48) u126 126),Z267,Z267⟩,⟨(R u18 Z1297 18),(R (R Z5721 u48 48) u96 96),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2376,(R Z6882 u116 116),Z2376,Z2376⟩,Z3496⟩,⟨⟨(R u106 (R u74 Z492 74) 106),(R Z5061 u84 84),(R u106 (R u74 Z492 74) 106),(R u106 (R u74 Z492 74) 106)⟩,⟨Z1471,Z6028,Z1471,Z1471⟩,⟨(R u113 Z2636 113),Z7295,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3741⟩,⟨⟨(R u74 Z708 74),(R (R Z5248 u36 36) u84 84),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R (R Z1734 u36 36) u42 42),(R Z6340 u116 116),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R Z2989 u42 42),Z7629,(R Z2989 u42 42),(R Z2989 u42 42)⟩,(R Z4106 u48 48)⟩⟩,⟨⟨⟨Z88,(R Z4470 u96 96),Z88,Z88⟩,⟨Z1038,(R Z5531 u126 126),Z1038,Z1038⟩,⟨(R u106 Z2110 106),Z6660,(R u106 Z2110 106),(R u106 Z2110 106)⟩,(R u63 Z3265 63)⟩,⟨⟨(R Z299 u86 86),Z4824,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1364,(R (R Z5775 u36 36) u48 48),Z1364,Z1364⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6941 u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3557⟩,⟨⟨(R u79 Z539 79),(R (R Z5084 u48 48) u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1500,Z6080,Z1500,Z1500⟩,⟨(R u113 Z2738 113),(R Z7348 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3830⟩,⟨⟨(R u79 Z744 79),(R Z5290 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1813,Z6446,Z1813,Z1813⟩,⟨(R u127 Z3050 127),(R Z7648 u98 98),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4168⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4540 u48 48) u96 96),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1153 u24 24),(R Z5573 u48 48),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2230,(R Z6724 u104 104),Z2230,Z2230⟩,Z3326⟩,⟨⟨Z357,(R Z4935 u84 84),Z357,Z357⟩,⟨Z1396,Z5855,Z1396,Z1396⟩,⟨(R u113 Z2527 113),(R Z6982 u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3617⟩,⟨⟨(R u74 Z594 74),(R Z5146 u96 96),(R u74 Z594 74),(R u74 Z594 74)⟩,⟨Z1517,Z6252,Z1517,Z1517⟩,⟨(R u127 Z2834 127),Z7433,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3875⟩,⟨⟨(R u15 Z763 15),(R Z5328 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1899,Z6492,Z1899,Z1899⟩,⟨Z3094,(R (R Z7679 u108 108) u116 116),Z3094,Z3094⟩,(R Z4246 u84 84)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4604,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1247,(R (R Z5616 u36 36) u126 126),Z1247,Z1247⟩,⟨Z2331,(R Z6822 u104 104),Z2331,Z2331⟩,Z3434⟩,⟨⟨(R u1 Z423 1),Z4989,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1413,Z5982,Z1413,Z1413⟩,⟨(R u49 Z2544 49),(R Z7000 u98 98),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3677⟩,⟨⟨(R u79 Z658 79),(R (R Z5199 u84 84) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6298,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2920 49),(R Z7573 u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z4016⟩,⟨⟨(R u18 (R Z885 u17 17) 18),(R (R (R Z5369 u48 48) u86 86) u96 96),(R u18 (R Z885 u17 17) 18),(R u18 (R Z885 u17 17) 18)⟩,⟨Z1933,(R Z6538 u98 98),Z1933,Z1933⟩,⟨(R u127 Z3162 127),Z7706,(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R (R Z4300 u48 48) u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24426 ok24426)
