import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s36161 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8657969249) (lf 57349) (lf 57349)) (node (lf 1400995) (lf 131952334995532) (lf 1400995) (lf 1400995)) (node (lf 1630279) (lf 7600896323561772761134) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 76974940848136) (lf 1876069) (lf 1876069))) (node (node (lf 13624254603) (lf 3309867) (lf 13624254603) (lf 13624254603)) (node (lf 10994736881380318601250) (lf 1135002771930857488) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 8781650092566125297806) (lf 8265123229802647207990) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13429788193594314408012) (lf 127552744914956) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 10537312403) (lf 3539291) (lf 10537312403) (lf 10537312403)) (node (lf 16443220147) (lf 7895963154052764991516) (lf 16443220147) (lf 16443220147)) (node (lf 134155184283858) (lf 1117005965339246668) (lf 134155184283858) (lf 134155184283858)) (node (lf 13724936103172250566740) (lf 97867675353126) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 86322065875085) (lf 136350381572112) (lf 86322065875085) (lf 86322065875085)) (node (lf 94905178124558541550665754) (lf 8043564134837543878696) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057741) (lf 1004423672310235144) (lf 68725987057741) (lf 68725987057741)) (node (lf 16980599003) (lf 115461069619256) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (node (lf 96218610196615) (lf 1117009268907638868) (lf 96218610196615) (lf 96218610196615)) (node (lf 663561) (lf 927837185985052718) (lf 663561) (lf 663561)) (node (lf 6912794663) (lf 8117315064743311228936) (lf 6912794663) (lf 6912794663))) (node (node (lf 85771370446980) (lf 3391803) (lf 85771370446980) (lf 85771370446980)) (node (lf 1540236) (lf 105558217064464) (lf 1540236) (lf 1540236)) (node (lf 5436448785) (lf 1135009369000869946) (lf 5436448785) (lf 5436448785)) (node (lf 16040911055) (lf 101165002326036) (lf 16040911055) (lf 16040911055))) (node (node (lf 10256777044238822162438) (lf 3309923) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 65424633159703) (lf 819740899189112860) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108007568553951382) (lf 1135026961187029068) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16443547861) (lf 11945787440) (lf 16443547861) (lf 16443547861))) (node (node (lf 6936696433977169445004) (lf 1080956277062393896) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 68723570860061) (lf 8855274917277769089064) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218709) (lf 11140849702) (lf 139103322218709) (lf 139103322218709)) (node (lf 114852565098911132447113276) (lf 9003056046445689634876) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 10000375941) (lf 3457297) (lf 10000375941) (lf 10000375941)) (node (lf 22542605918217) (lf 837755296490422288) (lf 22542605918217) (lf 22542605918217)) (node (lf 1053955576127045770) (lf 9298113871936450363438) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 108807751488355205487820840) (lf 108860778528776) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 44533509398541) (lf 3211591) (lf 44533509398541) (lf 44533509398541)) (node (lf 1071961176664260750) (lf 138546787221520) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 50033618231379) (lf 1008911876090331200) (lf 50033618231379) (lf 50033618231379)) (node (lf 141303419314385) (lf 1044926379994693668) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12416458889) (lf 3342709) (lf 12416458889) (lf 12416458889)) (node (lf 9076653868811560468630) (lf 954848888547278876) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104575551798932480008470554) (lf 8855401042256591503444) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16577781943) (lf 16375513136) (lf 16577781943) (lf 16577781943))) (node (node (lf 1319063) (lf 1116999921649516590) (lf 1319063) (lf 1319063)) (node (lf 139101174472861) (lf 1080956277062467624) (lf 139101174472861) (lf 139101174472861)) (node (lf 1827035) (lf 12819333180) (lf 1827035) (lf 1827035)) (node (lf 1056863) (lf 13959528528) (lf 1056863) (lf 1056863)))) (node (node (node (lf 7305658333200028598407) (lf 3522847) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727649128457) (lf 981877083783626768) (lf 57727649128457) (lf 57727649128457)) (node (lf 61028197556295) (lf 7600923349557583544374) (lf 61028197556295) (lf 61028197556295)) (node (lf 7315742763) (lf 9395634188) (lf 7315742763) (lf 7315742763))) (node (node (lf 12013707411) (lf 3408207) (lf 12013707411) (lf 12013707411)) (node (lf 32439284424723) (lf 1135024762163740688) (lf 32439284424723) (lf 32439284424723)) (node (lf 8929206032956583854226) (lf 9298122889031309770816) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846332147) (lf 13288128548) (lf 16846332147) (lf 16846332147))) (node (node (lf 14698111123) (lf 3383707) (lf 14698111123) (lf 14698111123)) (node (lf 16711622839) (lf 8855401011470265925660) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029609626) (lf 9298167937122211463254) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905641238713) (lf 108863597101106) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 6509830173) (lf 1080969471201927232) (lf 6509830173) (lf 6509830173)) (node (lf 96716463925156082222497824) (lf 8855419032465845207080) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 876647) (lf 15570108479) (lf 876647) (lf 876647)) (node (lf 2056415) (lf 9003056057440805912656) (lf 2056415) (lf 2056415))))) (node (node (node (node (lf 90119) (lf 17249050865) (lf 90119) (lf 90119)) (node (lf 10773348921001831055364) (lf 136347495530563) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 118211393151111) (lf 8855274920576303972398) (lf 118211393151111) (lf 118211393151111)) (node (lf 7852630117) (lf 74770012209160) (lf 7852630117) (lf 7852630117))) (node (node (lf 13624369291) (lf 3457327) (lf 13624369291) (lf 13624369291)) (node (lf 11745452171) (lf 954863182198259728) (lf 11745452171) (lf 11745452171)) (node (lf 5436465229) (lf 7600923351756606799930) (lf 5436465229) (lf 5436465229)) (node (lf 7584211051) (lf 8117477196528920117260) (lf 7584211051) (lf 7584211051))) (node (node (lf 10537312389) (lf 3342685) (lf 10537312389) (lf 10537312389)) (node (lf 16443187349) (lf 9150341751067296202780) (lf 16443187349) (lf 16443187349)) (node (lf 1761367) (lf 1008922871206674508) (lf 1761367) (lf 1761367)) (node (lf 139104664576213) (lf 8560118003799113007142) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 121506572230797) (lf 878307490923020316) (lf 121506572230797) (lf 121506572230797)) (node (lf 103916399583387) (lf 9297942731852075089960) (lf 103916399583387) (lf 103916399583387)) (node (lf 51132995575837) (lf 12819005460) (lf 51132995575837) (lf 51132995575837)) (node (lf 16846250203) (lf 134152767569976) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1335443) (lf 3326211) (lf 1335443) (lf 1335443)) (node (lf 100617059360903) (lf 1008923977362178134) (lf 100617059360903) (lf 100617059360903)) (node (lf 50033081294923) (lf 1008901980485681198) (lf 50033081294923) (lf 50033081294923)) (node (lf 15638257831) (lf 891787497708060680) (lf 15638257831) (lf 15638257831))) (node (node (lf 3154255887) (lf 3522875) (lf 3154255887) (lf 3154255887)) (node (lf 61026184060971) (lf 981890277923356688) (lf 61026184060971) (lf 61026184060971)) (node (lf 7584096337) (lf 8265105217603160948794) (lf 7584096337) (lf 7584096337)) (node (lf 1974385) (lf 114359142055956) (lf 1974385) (lf 1974385))) (node (node (lf 1761431) (lf 3244397) (lf 1761431) (lf 1761431)) (node (lf 93696104730988573316399126) (lf 837755297698627612) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 712789) (lf 1117024657037197388) (lf 712789) (lf 712789)) (node (lf 8121147447) (lf 936849882931986480) (lf 8121147447) (lf 8121147447))) (node (node (lf 8117414155484147122316) (lf 878307492130979886) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559227) (lf 7600923341861002149928) (lf 12953559227) (lf 12953559227)) (node (lf 1135030266232520916) (lf 1564720) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 139105067049149) (lf 127556637229126) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 4764803079) (lf 3277077) (lf 4764803079) (lf 4764803079)) (node (lf 57727649128487) (lf 1008892084880637968) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535388921869) (lf 9298122879135705120814) (lf 44535388921869) (lf 44535388921869)) (node (lf 136905372803301) (lf 127552476479496) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 82209907429028706310520840) (lf 3342663) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 26941189333009) (lf 1080977167783411728) (lf 26941189333009) (lf 26941189333009)) (node (lf 102158438020455122562727954) (lf 7822347334334842257472) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 140753663541456) (lf 114354578391076) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 101165137297544) (lf 3408249) (lf 101165137297544) (lf 101165137297544)) (node (lf 66524279136297) (lf 1080949679992700956) (lf 66524279136297) (lf 66524279136297)) (node (lf 138003542139091) (lf 9150566961834990714964) (lf 138003542139091) (lf 138003542139091)) (node (lf 8121147509) (lf 1044946171204288560) (lf 8121147509) (lf 8121147509))) (node (node (lf 1269911) (lf 878307492936286266) (lf 1269911) (lf 1269911)) (node (lf 16980091037) (lf 8855364989270316662824) (lf 16980091037) (lf 16980091037)) (node (lf 106390194929471084095471648) (lf 13288333382) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 974959) (lf 14093746258) (lf 974959) (lf 974959)))) (node (node (node (lf 9740061023700435124228) (lf 3260709) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 89464347826477860678565896) (lf 1134999473395925008) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 114912858300615) (lf 8855301946572114755638) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846250187) (lf 990868890009862156) (lf 16846250187) (lf 16846250187))) (node (node (lf 12013756563) (lf 3162451) (lf 12013756563) (lf 12013756563)) (node (lf 11289920815357025861650) (lf 1080987063388209168) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 7852433491) (lf 9298140903429819285568) (lf 7852433491) (lf 7852433491)) (node (lf 16577880243) (lf 14764703780) (lf 16577880243) (lf 16577880243))) (node (node (lf 8043618171440365453450) (lf 3539327) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1515689) (lf 9150593952646429409308) (lf 1515689) (lf 1515689)) (node (lf 53332555817037) (lf 8855446081551400173658) (lf 53332555817037) (lf 53332555817037)) (node (lf 1153058410315284664) (lf 120958225186866) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1319069) (lf 1116999922857476160) (lf 1319069) (lf 1319069)) (node (lf 96718788228421268019740704) (lf 9150593959243499175976) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1892581) (lf 1564780) (lf 1892581) (lf 1892581)) (lf 2023615)))) (node (node (node (node (lf 1106053) (lf 17249018081) (lf 1106053) (lf 1106053)) (node (lf 30239724216359) (lf 963883583041880142) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035941177349128326) (lf 7600923345159537033262) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16376463589) (lf 990866690986508296) (lf 16376463589) (lf 16376463589))) (node (node (lf 15944059559947) (lf 3227955) (lf 15944059559947) (lf 15944059559947)) (node (lf 15771984011) (lf 864793387331960848) (lf 15771984011) (lf 15771984011)) (node (lf 6510223439) (lf 8265006138411358617658) (lf 6510223439) (lf 6510223439)) (node (lf 7449927727) (lf 9932406804) (lf 7449927727) (lf 7449927727))) (node (node (lf 14295408773) (lf 3440993) (lf 14295408773) (lf 14295408773)) (node (lf 134152768077972) (lf 783712102170083356) (lf 134152768077972) (lf 134152768077972)) (node (lf 7986667543) (lf 981902372551442508) (lf 7986667543) (lf 7986667543)) (node (lf 139104933028053) (lf 11140956198) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 121506840682645) (lf 107212853313564) (lf 121506840682645) (lf 121506840682645)) (node (lf 138001260044443) (lf 7896026211044618059816) (lf 138001260044443) (lf 138001260044443)) (node (lf 105180088500219139439820828) (lf 1004423673115541524) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 2072701) (lf 1098979471933669432) (lf 2072701) (lf 2072701)))) (node (node (node (lf 872488965) (lf 3293449) (lf 872488965) (lf 872488965)) (node (lf 6715398561535624495238) (lf 1008926174237950042) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 99740291233316286277107722) (lf 7822347324439237607470) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16577781927) (lf 1044909887320358920) (lf 16577781927) (lf 16577781927))) (node (node (lf 13892706443) (lf 3375425) (lf 13892706443) (lf 13892706443)) (node (lf 91277957943850287122169870) (lf 1135012667535654928) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 132506252353743) (lf 9298167921729048674362) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129722499121) (lf 9932996628) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14429642887) (lf 3408241) (lf 14429642887) (lf 14429642887)) (node (lf 135802102669479) (lf 864776895462899740) (lf 135802102669479) (lf 135802102669479)) (node (lf 991319) (lf 8043735292514105196622) (lf 991319) (lf 991319)) (node (lf 113038991888536552793096246) (lf 990895278289027120) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 270351) (lf 954870335063883822) (lf 270351) (lf 270351)) (node (lf 16980091067) (lf 8265006128515753967656) (lf 16980091067) (lf 16980091067)) (node (lf 1135028616763703452) (lf 14966161456) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1153060609606975708) (lf 115462277578826) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 10134560903) (lf 3391773) (lf 10134560903) (lf 10134560903)) (node (lf 31339370061861) (lf 783718697226534928) (lf 31339370061861) (lf 31339370061861)) (node (lf 59929625501773) (lf 9298167915131978907694) (lf 59929625501773) (lf 59929625501773)) (node (lf 1117024664621465828) (lf 891787500258377736) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1204243) (lf 3244363) (lf 1204243) (lf 1204243)) (node (lf 62125695688721) (lf 1008922871206674448) (lf 62125695688721) (lf 62125695688721)) (node (lf 118211795902611) (lf 7896161332227578953792) (lf 118211795902611) (lf 118211795902611)) (node (lf 7986913395) (lf 134148203610148) (lf 7986913395) (lf 7986913395))) (node (node (lf 3959660571) (lf 3187075) (lf 3959660571) (lf 3959660571)) (node (lf 12416639145) (lf 7896161312436369653788) (lf 12416639145) (lf 12416639145)) (node (lf 138003542139035) (lf 9298167936022699835476) (lf 138003542139035) (lf 138003542139035)) (node (lf 8121131065) (lf 1044949469739221040) (lf 8121131065) (lf 8121131065))) (node (node (lf 1237135) (lf 107215269232704) (lf 1237135) (lf 1237135)) (node (lf 516151) (lf 8855392010868080934952) (lf 516151) (lf 516151)) (node (lf 1153045214564942032) (lf 14966931530) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 115457138689183988937637950) (lf 134155183489116) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1138699) (lf 3211559) (lf 1138699) (lf 1138699)) (node (lf 128105521160329) (lf 95662612267024) (lf 128105521160329) (lf 128105521160329)) (node (lf 114912858267791) (lf 1116992771199696950) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727060930667) (lf 101164465455116) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1220629) (lf 3293523) (lf 1220629) (lf 1220629)) (node (lf 12550824083) (lf 1135039055815114768) (lf 12550824083) (lf 12550824083)) (node (lf 7852499029) (lf 9150666030031676768320) (lf 7852499029) (lf 7852499029)) (node (lf 9224480056519836713138) (lf 990906273405468708) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 51129237020685) (lf 10939367440) (lf 51129237020685) (lf 51129237020685)) (node (lf 136902151184553) (lf 9298275991627431346204) (lf 136902151184553) (lf 136902151184553)) (node (lf 68725718605909) (lf 9298276029010826690656) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056315) (lf 7748542335944778924082) (lf 2056315) (lf 2056315))) (node (node (lf 1843361) (lf 116559171977292) (lf 1843361) (lf 1843361)) (node (lf 1153027620231151776) (lf 9298275998224501112872) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1876131) (lf 16375513183) (lf 1876131) (lf 1876131)) (lf 2105473)))) (node (node (node (node (lf 1597573) (lf 17248821441) (lf 1597573) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 1008922877850550356) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 860231) (lf 8265006131814288850990) (lf 860231) (lf 860231)) (node (lf 7047274567) (lf 6789149491433807593480) (lf 7047274567) (lf 7047274567))) (node (node (lf 9887797105876965343236) (lf 3359031) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1540266) (lf 1008908577555300368) (lf 1540266) (lf 1540266)) (node (lf 53331750412305) (lf 954865381221695546) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175194319) (lf 9932505108) (lf 16175194319) (lf 16175194319))) (node (node (lf 14295408773) (lf 3539297) (lf 14295408773) (lf 14295408773)) (node (lf 31339772796967) (lf 8855220867485170778140) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116164759) (lf 1135024762163740748) (lf 135804116164759) (lf 135804116164759)) (node (lf 16712114389) (lf 101166478721066) (lf 16712114389) (lf 16712114389))) (node (node (lf 103914386137229) (lf 981891931620196380) (lf 103914386137229) (lf 103914386137229)) (node (lf 9224227824150619963546) (lf 7084387486198430908456) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709890977949) (lf 1826852) (lf 123709890977949) (lf 123709890977949)) (node (lf 114852675792889672658419804) (lf 120958896275516) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 2483134469) (lf 3326221) (lf 2483134469) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 1117015865977405536) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129206509461643) (lf 8043735274921919152174) (lf 129206509461643) (lf 129206509461643)) (node (lf 8121098345) (lf 101164197019656) (lf 8121098345) (lf 8121098345))) (node (node (lf 927837190347636870) (lf 3506497) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 131403384971431) (lf 119852807847952) (lf 131403384971431) (lf 131403384971431)) (node (lf 131956429430990) (lf 927847081589702720) (lf 131956429430990) (lf 131956429430990)) (node (lf 111225898279995991998988336) (lf 91262686642212) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 12416376969) (lf 3539313) (lf 12416376969) (lf 12416376969)) (node (lf 7010591510958326464662) (lf 8855301932278463594524) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 991329) (lf 9150548944137946316878) (lf 991329) (lf 991329)) (node (lf 16712130743) (lf 14093533232) (lf 16712130743) (lf 16712130743))) (node (node (lf 778263) (lf 1080959575597277230) (lf 778263) (lf 778263)) (node (lf 1581245) (lf 954855485617045544) (lf 1581245) (lf 1581245)) (node (lf 778331) (lf 12819300408) (lf 778331) (lf 778331)) (node (lf 1139548161054572732) (lf 134153975529546) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 13355835527) (lf 3359007) (lf 13355835527) (lf 13355835527)) (node (lf 57728185999397) (lf 92364077334544) (lf 57728185999397) (lf 57728185999397)) (node (lf 12249052440094493458444) (lf 7084387493895012302902) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1117024664621465768) (lf 9395535884) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 5570207763) (lf 3375437) (lf 5570207763) (lf 5570207763)) (node (lf 62126769446929) (lf 981902372551442448) (lf 62126769446929) (lf 62126769446929)) (node (lf 133605361344659) (lf 9298113881832055013440) (lf 133605361344659) (lf 133605361344659)) (node (lf 7986896947) (lf 12348489764) (lf 7986896947) (lf 7986896947))) (node (node (lf 10537361547) (lf 3416479) (lf 10537361547) (lf 10537361547)) (node (lf 12953526455) (lf 9150539909450900865052) (lf 12953526455) (lf 12953526455)) (node (lf 138003407790235) (lf 8265123247394833252438) (lf 138003407790235) (lf 138003407790235)) (node (lf 136905775554745) (lf 127550597431344) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 8191210140627507527822) (lf 981891934036115520) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1564855) (lf 8855401018067335692328) (lf 1564855) (lf 1564855)) (node (lf 1153045214564843680) (lf 14966997074) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 2105567) (lf 8117504252211544850506) (lf 2105567) (lf 2105567)))) (node (node (node (lf 5033517067) (lf 3424553) (lf 5033517067) (lf 5033517067)) (node (lf 1044936279962468488) (lf 981880382318559248) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 131405532717199) (lf 9150539923744552026166) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727060930637) (lf 111060070252556) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1243039678521843730) (lf 3391835) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 12685090995) (lf 6862945485923151052828) (lf 12685090995) (lf 12685090995)) (node (lf 134705007206611) (lf 963883575726948428) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727597867093) (lf 828753594659766310) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 85837127663781805736280084) (lf 119857706909712) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 33539064487979) (lf 783718699239850024) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718605853) (lf 12818907144) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389615675) (lf 9002857885863061717048) (lf 8389615675) (lf 8389615675))) (node (node (lf 319523) (lf 119857706909772) (lf 319523) (lf 319523)) (node (lf 680003) (lf 8264961095818015064110) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 1098993770618060882) (lf 1892515) (lf 1892515)) (lf 8658067521))))) (node (node (node (node (node (lf 90117) (lf 8657969217) (lf 90117) (lf 90117)) (node (lf 1466531) (lf 131948912148547) (lf 1466531) (lf 1466531)) (node (lf 5839118407) (lf 7822257252446690033710) (lf 5839118407) (lf 5839118407)) (node (lf 7315726437) (lf 7305541231908302716936) (lf 7315726437) (lf 7315726437))) (node (node (lf 11476787339) (lf 3326251) (lf 11476787339) (lf 11476787339)) (node (lf 10994736874783047434250) (lf 837769590141796368) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8781650092566125265038) (lf 9150566945342316298294) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13429788191944845590604) (lf 9396125708) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1220755) (lf 3178845) (lf 1220755) (lf 1220755)) (node (lf 16443138197) (lf 8043537106642709839900) (lf 16443138197) (lf 16443138197)) (node (lf 120960574963860) (lf 1135020364117164108) (lf 120960574963860) (lf 120960574963860)) (node (lf 139104933028083) (lf 6936804525309719674918) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 103914386186389) (lf 136352529055760) (lf 103914386186389) (lf 103914386186389)) (node (lf 94905178124558541550600218) (lf 8264925063722461151272) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555702301) (lf 12818939916) (lf 53332555702301) (lf 53332555702301)) (node (lf 16980598971) (lf 120958627840056) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1204363) (lf 3285391) (lf 1204363) (lf 1204363)) (node (lf 127005338443943) (lf 1135023667417153620) (lf 127005338443943) (lf 127005338443943)) (node (lf 860169) (lf 954858784151928878) (lf 860169) (lf 860169)) (node (lf 16040927463) (lf 93467615510536) (lf 16040927463) (lf 16040927463))) (node (node (lf 1171471) (lf 3440955) (lf 1171471) (lf 1171471)) (node (lf 1433647) (lf 927847081589604368) (lf 1433647) (lf 1433647)) (node (lf 62128917192781) (lf 8855392020763685584954) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040911023) (lf 103364025614356) (lf 16040911023) (lf 16040911023))) (node (node (lf 1237139) (lf 3342691) (lf 1237139) (lf 1237139)) (node (lf 93696104730989123407855654) (lf 7822239228152575868956) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108007568553853078) (lf 1080987063388209228) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9298276040563618513108) (lf 846777889042399280) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 8117288054694580748428) (lf 1116985074618007587) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 68723839311901) (lf 9150422822457658785832) (lf 68723839311901) (lf 68723839311901)) (node (lf 123709890928797) (lf 14966636582) (lf 123709890928797) (lf 123709890928797)) (node (lf 114852675792886373586534460) (lf 111063962566726) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 81373256810629) (lf 3490065) (lf 81373256810629) (lf 81373256810629)) (node (lf 57727112241189) (lf 864776894657298448) (lf 57727112241189) (lf 57727112241189)) (node (lf 1053962173196812426) (lf 8265105211006091182126) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 136905372803303) (lf 111059801817096) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 44533509398537) (lf 3227975) (lf 44533509398537) (lf 44533509398537)) (node (lf 1071961176664227982) (lf 954876376337989648) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102158438020456222141603906) (lf 1080969471202000960) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1153054011731804368) (lf 97859890708516) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 828750302433935496) (lf 3252619) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1515577) (lf 963856087936237596) (lf 1515577) (lf 1515577)) (node (lf 104576584825608357357961242) (lf 9150548947436481200212) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577650871) (lf 936857579513495600) (lf 16577650871) (lf 16577650871))) (node (node (lf 1319055) (lf 878307492667850806) (lf 1319055) (lf 1319055)) (node (lf 1548445) (lf 1116985074618302504) (lf 1548445) (lf 1548445)) (node (lf 1827031) (lf 12617244732) (lf 1827031) (lf 1827031)) (node (lf 1007735) (lf 134154378182736) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1122313) (lf 3178789) (lf 1122313) (lf 1122313)) (node (lf 57728185999369) (lf 1008898681950502928) (lf 57728185999369) (lf 57728185999369)) (node (lf 100948774286038799349235726) (lf 7822284278442500816950) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7181262891) (lf 909804095509233676) (lf 7181262891) (lf 7181262891))) (node (node (lf 14161191059) (lf 3457359) (lf 14161191059) (lf 14161191059)) (node (lf 63225878470707) (lf 1008926169741606928) (lf 63225878470707) (lf 63225878470707)) (node (lf 8929206034056095482002) (lf 8265123235300205346880) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443662547) (lf 13556596772) (lf 16443662547) (lf 16443662547))) (node (node (lf 12550627467) (lf 3408255) (lf 12550627467) (lf 12550627467)) (node (lf 12953526441) (lf 8265123215508996046876) (lf 12953526441) (lf 12953526441)) (node (lf 9224371956382669815962) (lf 9150666042126304673878) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141303956185273) (lf 111062620389426) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 4362346513) (lf 1080971125838446656) (lf 4362346513) (lf 4362346513)) (node (lf 96718788228421268288241712) (lf 9150566937645734903848) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 942183) (lf 15570821224) (lf 942183) (lf 942183)) (node (lf 2056383) (lf 9003002015344788996178) (lf 2056383) (lf 2056383))))) (node (node (node (node (lf 155655) (lf 17249050849) (lf 155655) (lf 155655)) (node (lf 10773348921001831055364) (lf 136352529055820) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 127007486173319) (lf 9150422825756193669166) (lf 127007486173319) (lf 127007486173319)) (node (lf 7315693605) (lf 828737101985251336) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624500363) (lf 3244337) (lf 13624500363) (lf 13624500363)) (node (lf 15772016811) (lf 1080963973643681808) (lf 15772016811) (lf 15772016811)) (node (lf 53331750412365) (lf 7822284280641524072506) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584211047) (lf 8117504218126684389388) (lf 7584211047) (lf 7584211047))) (node (node (lf 1286293) (lf 3318163) (lf 1286293) (lf 1286293)) (node (lf 16443220117) (lf 9297915703657241051164) (lf 16443220117) (lf 16443220117)) (node (lf 5839151175) (lf 1080980466318344268) (lf 5839151175) (lf 5839151175)) (node (lf 16980549875) (lf 111061815083046) (lf 16980549875) (lf 16980549875))) (node (node (lf 121508719730843) (lf 85767007526940) (lf 121508719730843) (lf 121508719730843)) (node (lf 138001394393259) (lf 7084369471799921393704) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725718556701) (lf 9932890132) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846250171) (lf 8560226100085774745656) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1597587) (lf 3482023) (lf 1597587) (lf 1597587)) (node (lf 127005875364007) (lf 1080981571400237142) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829979639883) (lf 1080959575597350958) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911047) (lf 909801896485978120) (lf 16040911047) (lf 16040911047))) (node (node (lf 5301739535) (lf 3178813) (lf 5301739535) (lf 5301739535)) (node (lf 25841409253391) (lf 1008911876090232848) (lf 25841409253391) (lf 25841409253391)) (node (lf 6510223377) (lf 9150548933142830039098) (lf 6510223377) (lf 6510223377)) (node (lf 62129856946225) (lf 115458653700116) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12282159251) (lf 3342701) (lf 12282159251) (lf 12282159251)) (node (lf 101717107957927) (lf 7822257242551085383708) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120885333) (lf 1135039055815114828) (lf 8120885333) (lf 8120885333)) (node (lf 7986896951) (lf 1044936275599491120) (lf 7986896951) (lf 7986896951))) (node (node (lf 8117414157133615890572) (lf 95662612267043) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12953559227) (lf 7822284270745919422504) (lf 12953559227) (lf 12953559227)) (node (lf 1008927827197329564) (lf 778288) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 141304224719069) (lf 13288439878) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 2617434119) (lf 3293461) (lf 2617434119) (lf 2617434119)) (node (lf 31338833174537) (lf 1080949679992307728) (lf 31338833174537) (lf 31338833174537)) (node (lf 59929625469003) (lf 8265123225404600696878) (lf 59929625469003) (lf 59929625469003)) (node (lf 132506789388457) (lf 9127690248) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 82209907429036952849072140) (lf 3424585) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 62125695688745) (lf 1117005965339246608) (lf 62125695688745) (lf 62125695688745)) (node (lf 102158438020456222074355730) (lf 8265069192104676802624) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1153054011731804368) (lf 120952453464100) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 101165808402568) (lf 3424633) (lf 101165808402568) (lf 101165808402568)) (node (lf 66524816023593) (lf 1116978477548535836) (lf 66524816023593) (lf 66524816023593)) (node (lf 121510733439131) (lf 9298140914424935563348) (lf 121510733439131) (lf 121510733439131)) (node (lf 66528440393785) (lf 111057922768944) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1269903) (lf 954870335869190202) (lf 1269903) (lf 1269903)) (node (lf 1564735) (lf 9150512894450206359592) (lf 1564735) (lf 1564735)) (node (lf 141302345474257) (lf 14966898758) (lf 141302345474257) (lf 141302345474257)) (node (lf 974943) (lf 134154512400466) (lf 974943) (lf 974943)))) (node (node (node (lf 11342520455) (lf 3309861) (lf 11342520455) (lf 11342520455)) (node (lf 101716168335497) (lf 819750793317302288) (lf 101716168335497) (lf 101716168335497)) (node (lf 131405666967755) (lf 954863182198439990) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846250155) (lf 1044912086343614476) (lf 16846250155) (lf 16846250155))) (node (node (lf 14161240211) (lf 3195219) (lf 14161240211) (lf 14161240211)) (node (lf 12550856883) (lf 1117015860944044048) (lf 12550856883) (lf 12550856883)) (node (lf 5704933397) (lf 8855446067257749012544) (lf 5704933397) (lf 5704933397)) (node (lf 16846315731) (lf 15570108452) (lf 16846315731) (lf 16846315731))) (node (node (lf 1286173) (lf 95662008287248) (lf 1286173) (lf 1286173)) (node (lf 16711622825) (lf 9298167905236374257692) (lf 16711622825) (lf 16711622825)) (node (lf 68725987057755) (lf 9150593986731289870426) (lf 68725987057755) (lf 68725987057755)) (node (lf 1121531563521933496) (lf 127555295051826) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12953329821) (lf 1135014321366990912) (lf 12953329821) (lf 12953329821)) (node (lf 869299194305118368) (lf 9298167911833444024360) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1925349) (lf 884831) (lf 1925349) (lf 1925349)) (lf 1958111)))) (node (node (node (node (lf 1138821) (lf 17249018049) (lf 1138821) (lf 1138821)) (node (lf 30239321546759) (lf 963886881576763476) (lf 30239321546759) (lf 30239321546759)) (node (lf 1035945575395639430) (lf 7822284274044454305838) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892455) (lf 1044909887320260616) (lf 1892455) (lf 1892455))) (node (node (lf 42333143932939) (lf 3277107) (lf 42333143932939) (lf 42333143932939)) (node (lf 8633913991695749628042) (lf 102259682131984) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7583965263) (lf 8855301948771138011194) (lf 7583965263) (lf 7583965263)) (node (lf 7449731119) (lf 1044916484390027284) (lf 7449731119) (lf 7449731119))) (node (node (lf 1745045) (lf 3473761) (lf 1745045) (lf 1745045)) (node (lf 134153036513428) (lf 7822203199355556839452) (lf 134153036513428) (lf 134153036513428)) (node (lf 103367511432038389123694614) (lf 1008923970718318668) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16980582645) (lf 134151559610406) (lf 16980582645) (lf 16980582645))) (node (node (lf 103914654638221) (lf 927848736091652124) (lf 103914654638221) (lf 103914654638221)) (node (lf 7010609527555859234970) (lf 8264961092519480180776) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 105181121531399715726983196) (lf 1099000914557960212) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 68727329366109) (lf 108864268189756) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1409359877) (lf 3178765) (lf 1409359877) (lf 1409359877)) (node (lf 8486322024707362447522) (lf 1008926176385433690) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 99740291233317385788735498) (lf 8265069182209072152622) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15503777959) (lf 74774038839304) (lf 15503777959) (lf 15503777959))) (node (node (lf 11745222791) (lf 3408193) (lf 11745222791) (lf 11745222791)) (node (lf 91277957943850287122137102) (lf 113254932774928) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131956429430990) (lf 9150666026733141884986) (lf 131956429430990) (lf 131956429430990)) (node (lf 62129454063665) (lf 134150351650836) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14429905047) (lf 3457393) (lf 14429905047) (lf 14429905047)) (node (lf 100617327796375) (lf 7822284264148849655836) (lf 100617327796375) (lf 100617327796375)) (node (lf 794709) (lf 8265096221399022469198) (lf 794709) (lf 794709)) (node (lf 16712130803) (lf 13288128560) (lf 16712130803) (lf 16712130803))) (node (node (lf 778273) (lf 1008901984982138926) (lf 778273) (lf 778273)) (node (lf 12685107357) (lf 8855301938875533361192) (lf 12685107357) (lf 12685107357)) (node (lf 1135030266232471708) (lf 12819251250) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1153060609606975676) (lf 120959835799626) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 11208302727) (lf 3473693) (lf 11208302727) (lf 11208302727)) (node (lf 26940786647049) (lf 819747494782369808) (lf 26940786647049) (lf 26940786647049)) (node (lf 51132727140365) (lf 9150666020136072118318) (lf 51132727140365) (lf 51132727140365)) (node (lf 9150666052579048063144) (lf 8560280116893024223240) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1543675923) (lf 3260747) (lf 1543675923) (lf 1543675923)) (node (lf 35737416572945) (lf 1080980466318344208) (lf 35737416572945) (lf 35737416572945)) (node (lf 120410819158163) (lf 8265096213702441074752) (lf 120410819158163) (lf 120410819158163)) (node (lf 8255348851) (lf 11945787428) (lf 8255348851) (lf 8255348851))) (node (node (lf 6107144219) (lf 3219847) (lf 6107144219) (lf 6107144219)) (node (lf 1515703) (lf 8043735265026314502172) (lf 1515703) (lf 1515703)) (node (lf 138003407855819) (lf 9150666041026793046100) (lf 138003407855819) (lf 138003407855819)) (node (lf 8121032761) (lf 114356457701424) (lf 8121032761) (lf 8121032761))) (node (node (lf 1564823) (lf 927848738507571264) (lf 1564823) (lf 1564823)) (node (lf 516143) (lf 9150539916047970631720) (lf 516143) (lf 516143)) (node (lf 1013431976714698912) (lf 13959422032) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 2105595) (lf 15570141288) (lf 2105595) (lf 2105595)))) (node (node (node (lf 2885787659) (lf 3227943) (lf 2885787659) (lf 2885787659)) (node (lf 101166412513416) (lf 927837185984806928) (lf 101166412513416) (lf 101166412513416)) (node (lf 131405666967695) (lf 1135007169977614390) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129722712141) (lf 7674674273965792755724) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 46731190509587) (lf 3342675) (lf 46731190509587) (lf 46731190509587)) (node (lf 16308986035) (lf 1135043453861691408) (lf 16308986035) (lf 16308986035)) (node (lf 6241820693) (lf 9298239982621621616704) (lf 6241820693) (lf 6241820693)) (node (lf 2007157) (lf 1044956066809085988) (lf 2007157) (lf 2007157))) (node (node (lf 51131384569877) (lf 13086851088) (lf 51131384569877) (lf 51131384569877)) (node (lf 16711688377) (lf 6715398561528040243240) (lf 16711688377) (lf 16711688377)) (node (lf 51133398294557) (lf 9298276037806919712880) (lf 51133398294557) (lf 51133398294557)) (node (lf 8389615731) (lf 103366441533496) (lf 8389615731) (lf 8389615731))) (node (node (lf 15101075617) (lf 116553870311491) (lf 15101075617) (lf 15101075617)) (node (lf 1153027620231119008) (lf 6863008546213539004462) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1925351) (lf 16376389748) (lf 1925351) (lf 1925351)) (lf 8658067577)))) (node (node (node (node (lf 1138823) (lf 9482761497348356702400) (lf 1138823) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 1080980466318344227) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 581641) (lf 8855301942174068244526) (lf 581641) (lf 581641)) (node (lf 7047274535) (lf 91268592222216) (lf 7047274535) (lf 7047274535))) (node (node (lf 9887797112474035109892) (lf 3424567) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1392780) (lf 1080966172666970128) (lf 1392780) (lf 1392780)) (node (lf 62127843434513) (lf 1008908577555447866) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194287) (lf 936830091722620948) (lf 16175194287) (lf 16175194287))) (node (node (lf 1237015) (lf 3162467) (lf 1237015) (lf 1237015)) (node (lf 31339772796951) (lf 9150368772665060474908) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804116066455) (lf 1008926169741606988) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664461525) (lf 114360618450986) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 121506572181645) (lf 878307491728326696) (lf 121506572181645) (lf 121506572181645)) (node (lf 1548349) (lf 837761894768394280) (lf 1548349) (lf 1548349)) (node (lf 139103053766869) (lf 14966161444) (lf 139103053766869) (lf 139103053766869)) (node (lf 114852675792889672658419772) (lf 127555966140476) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 2483200005) (lf 3375377) (lf 2483200005) (lf 2483200005)) (node (lf 1384489) (lf 1117024657037197347) (lf 1384489) (lf 1384489)) (node (lf 129207314768011) (lf 8265096203806836424750) (lf 129207314768011) (lf 129207314768011)) (node (lf 66528037642281) (lf 7674674271766769500168) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 26939175854089) (lf 3522881) (lf 26939175854089) (lf 26939175854089)) (node (lf 131403384938639) (lf 123151745384464) (lf 131403384938639) (lf 131403384938639)) (node (lf 131956429430990) (lf 954868679756578880) (lf 131956429430990) (lf 131956429430990)) (node (lf 111225898279995991730552880) (lf 828753594659684388) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10805747849) (lf 3178869) (lf 10805747849) (lf 10805747849)) (node (lf 9076653869361651925158) (lf 9150449837458353291292) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1794139) (lf 9298122896727891165262) (lf 1794139) (lf 1794139)) (node (lf 16577880279) (lf 14764703792) (lf 16577880279) (lf 16577880279))) (node (node (lf 778255) (lf 1080971124630487086) (lf 778255) (lf 778255)) (node (lf 12953559197) (lf 963862685006004264) (lf 12953559197) (lf 12953559197)) (node (lf 778327) (lf 12348809272) (lf 778327) (lf 778327)) (node (lf 1153060609204125884) (lf 115462680232016) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 11208417415) (lf 3408159) (lf 11208417415) (lf 11208417415)) (node (lf 57727112224777) (lf 927833887449874448) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827939109294114947084) (lf 837769591349788726) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1117024664621449384) (lf 91268860657676) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 5570453523) (lf 3391821) (lf 5570453523) (lf 5570453523)) (node (lf 11216124835161333678120) (lf 1008923970718318608) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 8929206034056162730178) (lf 8265105220901695832128) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8255332403) (lf 1044936275599491108) (lf 8255332403) (lf 8255332403))) (node (node (lf 12550643867) (lf 3506557) (lf 12550643867) (lf 12550643867)) (node (lf 136902151184567) (lf 9298113862040845713436) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956933029675210) (lf 9150566962934502342742) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905775456441) (lf 1099005860212703280) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1318945) (lf 1008911880586788928) (lf 1318945) (lf 1318945)) (node (lf 1564847) (lf 9150548923247225389096) (lf 1564847) (lf 1564847)) (node (lf 843877) (lf 14765514844) (lf 843877) (lf 843877)) (node (lf 2105535) (lf 8117513262709334491216) (lf 2105535) (lf 2105535)))) (node (node (node (lf 9597722763) (lf 3162411) (lf 9597722763) (lf 9597722763)) (node (lf 1044936279962468488) (lf 1008901980485435408) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 131405532684431) (lf 9298113876334496874550) (lf 131405532684431) (lf 131405532684431)) (node (lf 68726792429645) (lf 114358605185036) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1243039678052057092) (lf 3440987) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12416606357) (lf 7084306414808068325404) (lf 12416606357) (lf 12416606357)) (node (lf 121510330785941) (lf 981897974504865868) (lf 121510330785941) (lf 121510330785941)) (node (lf 13724936103172250681428) (lf 11140464678) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 85837127663781805736280076) (lf 123156241842192) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 32439015923739) (lf 7600842277067709333544) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332555767885) (lf 9127583752) (lf 53332555767885) (lf 53332555767885)) (node (lf 8255135803) (lf 108863999754296) (lf 8255135803) (lf 8255135803))) (node (node (lf 352291) (lf 119859854393420) (lf 352291) (lf 352291)) (node (lf 1630403) (lf 8855256906177794457646) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 120953527591004) (lf 1990891) (lf 1990891)) (lf 8658034801))))) (node (node (node (node (node (lf 155653) (lf 8657838145) (lf 155653) (lf 155653)) (node (lf 1315073083908046852) (lf 131954482479180) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 98531217821735768159698950) (lf 7896044228741662457902) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852597349) (lf 81372987424776) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624270987) (lf 3359023) (lf 13624270987) (lf 13624270987)) (node (lf 10994736881380117200906) (lf 864791188308672528) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8781650092016033906830) (lf 9150593966940080570422) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13429788193594314358860) (lf 134149814779916) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 14295408787) (lf 3277149) (lf 14295408787) (lf 14295408787)) (node (lf 12685090965) (lf 8264898035527627112476) (lf 12685090965) (lf 12685090965)) (node (lf 134154714497172) (lf 963886874261880908) (lf 134154714497172) (lf 134154714497172)) (node (lf 136905641320661) (lf 101166210285606) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 121506572230805) (lf 138546786885648) (lf 121506572230805) (lf 121506572230805)) (node (lf 94905178124557991190806554) (lf 8855220874082240544808) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 68725987057693) (lf 9396019212) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846315739) (lf 127555697705016) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 1335435) (lf 3293443) (lf 1335435) (lf 1335435)) (node (lf 100616656707719) (lf 981902379597906006) (lf 100616656707719) (lf 100616656707719)) (node (lf 1477237857751449608) (lf 963865983540887598) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 16577798375) (lf 828737101985349640) (lf 16577798375) (lf 16577798375))) (node (node (lf 1140973579) (lf 3473723) (lf 1140973579) (lf 1140973579)) (node (lf 26941189349415) (lf 954868679756480528) (lf 26941189349415) (lf 26941189349415)) (node (lf 53331750395921) (lf 9150539925943575281722) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040714415) (lf 108861583835156) (lf 16040714415) (lf 16040714415))) (node (node (lf 1237127) (lf 3211625) (lf 1237127) (lf 1237127)) (node (lf 93696104730989123407855638) (lf 9150404801462079504412) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798001593970114710) (lf 1117015860944044108) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 12348489776) (lf 2023543) (lf 2023543))) (node (node (lf 8117414157133615939732) (lf 1116985077504344104) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1423205656265465914) (lf 9297996775047603634216) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 139103322218653) (lf 12819185706) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067245789) (lf 114362497499206) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 1105927) (lf 3522833) (lf 1105927) (lf 1105927)) (node (lf 31339370061863) (lf 85767007469584) (lf 31339370061863) (lf 31339370061863)) (node (lf 8634058124478159274122) (lf 8855401021365870575662) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132506789404841) (lf 114358336749576) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 82208726765350394861289480) (lf 3260743) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 8781505959233624260750) (lf 981897974504865808) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102157552558725185994768402) (lf 1116998268757835840) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 140753663541480) (lf 101158828245028) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 87970997764232) (lf 3309943) (lf 87970997764232) (lf 87970997764232)) (node (lf 35737953558569) (lf 981870486714155036) (lf 35737953558569) (lf 35737953558569)) (node (lf 104576584825608357357895706) (lf 8265123246295321624660) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9150697582724241866934) (lf 1044943972181000240) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1564833) (lf 107214598144054) (lf 1564833) (lf 1564833)) (node (lf 2072765) (lf 1134999473396219944) (lf 2072765) (lf 2072765)) (node (lf 1827023) (lf 990895278490615868) (lf 1827023) (lf 1827023)) (node (lf 1007727) (lf 120960372670546) (lf 1007727) (lf 1007727)))) (node (node (node (lf 22541129293831) (lf 3195173) (lf 22541129293831) (lf 22541129293831)) (node (lf 89464347826474012186542088) (lf 1080956277062172688) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 100949364644900102929465358) (lf 7896071254737473241142) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943819) (lf 936825693676109836) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013723795) (lf 3490127) (lf 12013723795) (lf 12013723795)) (node (lf 11289668611578869858322) (lf 1080983764853276688) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1744981) (lf 8855419045659984740416) (lf 1744981) (lf 1744981)) (node (lf 16443662515) (lf 13959299108) (lf 16443662515) (lf 16443662515))) (node (node (lf 14698111115) (lf 3473791) (lf 14698111115) (lf 14698111115)) (node (lf 1581241) (lf 9150566931048665137180) (lf 1581241) (lf 1581241)) (node (lf 1810525) (lf 9298239994716249522262) (lf 1810525) (lf 1810525)) (node (lf 1153058410315284712) (lf 114361155321906) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 6509830161) (lf 1116998268757737507) (lf 6509830161) (lf 6509830161)) (node (lf 96718788228421268288241696) (lf 9298140890235679752232) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 942187) (lf 15570108511) (lf 942187) (lf 942187)) (node (lf 2023663) (lf 1099005860212736104) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 155659) (lf 17249050817) (lf 155659) (lf 155659)) (node (lf 1315106069256880132) (lf 138551552344140) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1035945575865442498) (lf 9297996778346138517550) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7852564517) (lf 9127100424) (lf 7852564517) (lf 7852564517))) (node (node (lf 7453250302387237781643) (lf 3162419) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550758539) (lf 1116992771199516688) (lf 12550758539) (lf 12550758539)) (node (lf 62127843434573) (lf 7896071256936496496698) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584211023) (lf 1044912086612508684) (lf 7584211023) (lf 7584211023))) (node (node (lf 14295474325) (lf 3375457) (lf 14295474325) (lf 14295474325)) (node (lf 103366442500244) (lf 6862972507520915324956) (lf 103366442500244) (lf 103366442500244)) (node (lf 7986667603) (lf 1117009263874179148) (lf 7986667603) (lf 7986667603)) (node (lf 16443662549) (lf 114360350015526) (lf 16443662549) (lf 16443662549))) (node (node (lf 88521223348365) (lf 89620667269148) (lf 88521223348365) (lf 88521223348365)) (node (lf 102816351084699) (lf 819747496258879528) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718491165) (lf 14966489108) (lf 68725718491165) (lf 68725718491165)) (node (lf 16846119099) (lf 9002947957855609290808) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005338427527) (lf 1117010368419266646) (lf 127005338427527) (lf 127005338427527)) (node (lf 99740291233317385855918146) (lf 1116988373153185838) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040911015) (lf 936823494652854280) (lf 16040911015) (lf 16040911015))) (node (node (lf 5301985295) (lf 3277117) (lf 5301985295) (lf 5301985295)) (node (lf 61026049810471) (lf 1080969471201902608) (lf 61026049810471) (lf 61026049810471)) (node (lf 7583965201) (lf 8265123232001670463546) (lf 7583965201) (lf 7583965201)) (node (lf 62129722695761) (lf 120956211920916) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14429642899) (lf 3285391) (lf 14429642899) (lf 14429642899)) (node (lf 101717107957911) (lf 8264979100320919928860) (lf 101717107957911) (lf 101717107957911)) (node (lf 794711) (lf 1135043453861691468) (lf 794711) (lf 794711)) (node (lf 7986798647) (lf 1098979471933243440) (lf 7986798647) (lf 7986798647))) (node (node (lf 270363) (lf 95662612439086) (lf 270363) (lf 270363)) (node (lf 1548475) (lf 7896071247040891846696) (lf 1548475) (lf 1548475)) (node (lf 9298167940976811344028) (lf 1826864) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304224522429) (lf 134153707094086) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 4765048839) (lf 3293463) (lf 4765048839) (lf 4765048839)) (node (lf 57728185999399) (lf 1116978477548142608) (lf 57728185999399) (lf 57728185999399)) (node (lf 51132458688525) (lf 8855446057362144362542) (lf 51132458688525) (lf 51132458688525)) (node (lf 136904835899561) (lf 134149546344456) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 82209907429036952849072136) (lf 3162443) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 35737416622097) (lf 1135020364117164048) (lf 35737416622097) (lf 35737416622097)) (node (lf 120410953392339) (lf 8855365002464456196160) (lf 120410953392339) (lf 120410953392339)) (node (lf 140753663492304) (lf 127550328537124) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 101165808386184) (lf 3449251) (lf 101165808386184) (lf 101165808386184)) (node (lf 1405189058262908968) (lf 1134992876326453276) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 138003542139083) (lf 8855446078252865290324) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658034805) (lf 945870276460675120) (lf 8658034805) (lf 8658034805))) (node (node (lf 1564827) (lf 105558217064483) (lf 1564827) (lf 1564827)) (node (lf 532543) (lf 7896161319033439420456) (lf 532543) (lf 532543)) (node (lf 123709890896033) (lf 13557555274) (lf 123709890896033) (lf 123709890896033)) (node (lf 909407) (lf 127558113624156) (lf 909407) (lf 909407)))) (node (node (node (lf 11342520453) (lf 3326245) (lf 11342520453) (lf 11342520453)) (node (lf 128105521160359) (lf 837765192095219728) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912858300559) (lf 1008906378532192310) (lf 114912858300559) (lf 114912858300559)) (node (lf 15772246187) (lf 76973062094860) (lf 15772246187) (lf 15772246187))) (node (node (lf 14161436819) (lf 3227987) (lf 14161436819) (lf 14161436819)) (node (lf 12282388627) (lf 1135030259721961488) (lf 12282388627) (lf 12282388627)) (node (lf 64327672045651) (lf 9150593972437638709312) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315699) (lf 884772) (lf 16846315699) (lf 16846315699))) (node (node (lf 33537051025429) (lf 107214061027344) (lf 33537051025429) (lf 33537051025429)) (node (lf 2039993) (lf 9150666010240467468316) (lf 2039993) (lf 2039993)) (node (lf 53332555816989) (lf 9298167939321234718810) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153058410315186360) (lf 11946262578) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 15100813469) (lf 113262784528460) (lf 15100813469) (lf 15100813469)) (node (lf 1153027620231151800) (lf 9150666016837537234984) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990885) (lf 1826924) (lf 1990885) (lf 1990885)) (lf 1958079)))) (node (node (node (node (lf 1204357) (lf 17248952545) (lf 1204357) (lf 1204357)) (node (lf 56628540153895) (lf 981901280086278228) (lf 56628540153895) (lf 56628540153895)) (node (lf 8486466157489704943750) (lf 7896071250339426730030) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449944167) (lf 74774038741000) (lf 7449944167) (lf 7449944167))) (node (node (lf 15944059559941) (lf 3309875) (lf 15944059559941) (lf 15944059559941)) (node (lf 12684976269) (lf 927843783054671888) (lf 12684976269) (lf 12684976269)) (node (lf 5436465169) (lf 9150449853951027707962) (lf 5436465169) (lf 5436465169)) (node (lf 16175194347) (lf 91269397528596) (lf 16175194347) (lf 16175194347))) (node (node (lf 10537312389) (lf 3490145) (lf 10537312389) (lf 10537312389)) (node (lf 134153036562580) (lf 7895990175650529263644) (lf 134153036562580) (lf 134153036562580)) (node (lf 135804116164807) (lf 1080981565829988428) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905641205973) (lf 936839989206581286) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 121506840682637) (lf 954870333855924252) (lf 121506840682637) (lf 121506840682637)) (node (lf 9224227824150620029098) (lf 8855256902879259574312) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709890978005) (lf 1564708) (lf 123709890978005) (lf 123709890978005)) (node (lf 68727329366077) (lf 111063291478076) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 2483101701) (lf 3260685) (lf 2483101701) (lf 2483101701)) (node (lf 8486285992611741450374) (lf 1117012567442522202) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 129207314800843) (lf 9150512897748741242926) (lf 129207314800843) (lf 129207314800843)) (node (lf 9076870068535266164902) (lf 97865662087176) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13892706439) (lf 3440961) (lf 13892706439) (lf 13892706439)) (node (lf 91277957943849737030778894) (lf 116553870311440) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 15034097870) (lf 9298239979323086733370) (lf 15034097870) (lf 15034097870)) (node (lf 111225898279995991999184944) (lf 8560226080294565445652) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 10134659209) (lf 3482023) (lf 10134659209) (lf 10134659209)) (node (lf 135801968418983) (lf 8043645193033766928412) (lf 135801968418983) (lf 135801968418983)) (node (lf 8120967253) (lf 8855392031758801862734) (lf 8120967253) (lf 8120967253)) (node (lf 16712130791) (lf 13556596784) (lf 16712130791) (lf 16712130791))) (node (node (lf 221199) (lf 1008913530592428078) (lf 221199) (lf 221199)) (node (lf 16980091067) (lf 9150449844055423057960) (lf 16980091067) (lf 16980091067)) (node (lf 1826911) (lf 11946156082) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345000124) (lf 127556905664586) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13355786375) (lf 3490077) (lf 13355786375) (lf 13355786375)) (node (lf 57727649128485) (lf 837761893560287248) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928820162573) (lf 9298239972726016966702) (lf 59928820162573) (lf 59928820162573)) (node (lf 1080992019110461608) (lf 1044909887589253128) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1812111379) (lf 3293515) (lf 1812111379) (lf 1812111379)) (node (lf 62126769446953) (lf 1117009263874179088) (lf 62126769446953) (lf 62126769446953)) (node (lf 133605361377491) (lf 8855392024062220468288) (lf 133605361377491) (lf 133605361377491)) (node (lf 7852679251) (lf 1044932977064558628) (lf 7852679251) (lf 7852679251))) (node (node (lf 6107389979) (lf 3375485) (lf 6107389979) (lf 6107389979)) (node (lf 16711622839) (lf 8265096193911231774748) (lf 16711622839) (lf 16711622839)) (node (lf 120410684874907) (lf 9298239993616737894484) (lf 120410684874907) (lf 120410684874907)) (node (lf 113643749955258445950943288) (lf 1098992666072973360) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1826967) (lf 954870336271843392) (lf 1826967) (lf 1826967)) (node (lf 1581247) (lf 9298113868637915480104) (lf 1581247) (lf 1581247)) (node (lf 1153045214564941984) (lf 14094426194) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105591) (lf 134155988795496) (lf 2105591) (lf 2105591)))) (node (node (node (lf 5033271307) (lf 3260711) (lf 5033271307) (lf 5033271307)) (node (lf 127555698237606) (lf 954858784151683088) (lf 127555698237606) (lf 127555698237606)) (node (lf 131405532717255) (lf 8265096208204882935862) (lf 131405532717255) (lf 131405532717255)) (node (lf 68726792478797) (lf 103363488743436) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 46731190509573) (lf 3539287) (lf 46731190509573) (lf 46731190509573)) (node (lf 16308920467) (lf 6420223628153316507676) (lf 16308920467) (lf 16308920467)) (node (lf 7852433429) (lf 9298276011418640646208) (lf 7852433429) (lf 7852433429)) (node (lf 68727597867123) (lf 127550597431332) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 85835946946058649289785356) (lf 116561319460880) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 16711622825) (lf 6862972514117985091624) (lf 16711622825) (lf 16711622825)) (node (lf 68725718605901) (lf 1564767) (lf 68725718605901) (lf 68725718605901)) (node (lf 8389615723) (lf 7674692312553558081592) (lf 8389615723) (lf 8389615723))) (node (node (lf 1335331) (lf 116561319460940) (lf 1335331) (lf 1335331)) (node (lf 581699) (lf 7084369475098456277038) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 1004417079401119814) (lf 1990887) (lf 1990887)) (lf 8658067569)))) (node (node (node (node (lf 1204359) (lf 3162371) (lf 1204359) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 1080980466318344259) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047012361) (lf 9150449847353957941294) (lf 7047012361) (lf 7047012361)) (node (lf 7449927719) (lf 7674593206973476683784) (lf 7449927719) (lf 7449927719))) (node (node (lf 10537246859) (lf 3277113) (lf 10537246859) (lf 10537246859)) (node (lf 12617859212) (lf 1116994970222805008) (lf 12617859212) (lf 12617859212)) (node (lf 6510223437) (lf 1080966172667117626) (lf 6510223437) (lf 6510223437)) (node (lf 16040943823) (lf 1044916484390125588) (lf 16040943823) (lf 16040943823))) (node (node (lf 3691175955) (lf 3228003) (lf 3691175955) (lf 3691175955)) (node (lf 65424767508531) (lf 9297942725255005323292) (lf 65424767508531) (lf 65424767508531)) (node (lf 1108007568553951430) (lf 1080983764853276748) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980549861) (lf 127554758180906) (lf 16980549861) (lf 16980549861))) (node (node (lf 121508719730837) (lf 954870334661230632) (lf 121508719730837) (lf 121508719730837)) (node (lf 35738222026781) (lf 7822257249148155150376) (lf 35738222026781) (lf 35738222026781)) (node (lf 121510733455517) (lf 134155384815652) (lf 121510733455517) (lf 121510733455517)) (node (lf 114852675792889672658288700) (lf 12617351228) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 9463472261) (lf 3408145) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663461) (lf 756690501989793808) (lf 26940786663461) (lf 26940786663461)) (node (lf 1053962173398212802) (lf 8855392014166615818286) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584161833) (lf 8560117987306438590472) (lf 7584161833) (lf 7584161833))) (node (node (lf 26939175837705) (lf 3547567) (lf 26939175837705) (lf 26939175837705)) (node (lf 855780147877691534) (lf 131948912148496) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16107962577) (lf 963875879145537600) (lf 16107962577) (lf 16107962577)) (node (lf 111225898279994892218925104) (lf 11140382756) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 12416458901) (lf 3277173) (lf 12416458901) (lf 12416458901)) (node (lf 9076653869361651925142) (lf 9298023790048298139676) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398278219) (lf 9150593980134220103758) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577880247) (lf 15570108464) (lf 16577880247) (lf 16577880247))) (node (node (lf 86441664369572614215221262) (lf 1116988373152940067) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 16980123837) (lf 981877083783921704) (lf 16980123837) (lf 16980123837)) (node (lf 778319) (lf 14966784056) (lf 778319) (lf 778319)) (node (lf 1056891) (lf 120960238452816) (lf 1056891) (lf 1056891)))) (node (node (node (lf 13355901063) (lf 3473695) (lf 13355901063) (lf 13355901063)) (node (lf 31339370061833) (lf 954855485616750608) (lf 31339370061833) (lf 31339370061833)) (node (lf 12249124504285802504204) (lf 7822257256844736544822) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1925227) (lf 7674593209172499939340) (lf 1925227) (lf 1925227))) (node (node (lf 10134659219) (lf 3457357) (lf 10134659219) (lf 10134659219)) (node (lf 11216124826914795094032) (lf 1080981565829988368) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8043744303020015894674) (lf 8855401031261475225664) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7718199347) (lf 1098979471933243428) (lf 7718199347) (lf 7718199347))) (node (node (lf 14698127515) (lf 3539325) (lf 14698127515) (lf 14698127515)) (node (lf 12416639145) (lf 8043744272225569259548) (lf 12416639145) (lf 12416639145)) (node (lf 8191345281055680184474) (lf 8855446079352376918102) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141303956283625) (lf 134148204101680) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 2214830097) (lf 1008913531800387648) (lf 2214830097) (lf 2214830097)) (node (lf 1581121) (lf 9298122875837170237480) (lf 1581121) (lf 1581121)) (node (lf 876645) (lf 14764728412) (lf 876645) (lf 876645)) (node (lf 2056439) (lf 9003002014245277368400) (lf 2056439) (lf 2056439)))) (node (node (node (lf 10403029131) (lf 3195179) (lf 10403029131) (lf 10403029131)) (node (lf 127555698237576) (lf 1080959575597105168) (lf 127555698237576) (lf 127555698237576)) (node (lf 8781650092566125297862) (lf 8265105215404137693238) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13429788193594314408036) (lf 115458116829196) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10182981046450943836164) (lf 3473755) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16443187379) (lf 756690504405811228) (lf 16443187379) (lf 16443187379)) (node (lf 134704470319253) (lf 1008919572671742028) (lf 134704470319253) (lf 134704470319253)) (node (lf 13724918087124272316500) (lf 936839987327270950) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 85837127663780156267462668) (lf 123158389325840) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 94902964506261946789871642) (lf 7822203205952626606120) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 68725987057749) (lf 14966390792) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599027) (lf 111063023042616) (lf 16980599027) (lf 16980599027))) (node (node (lf 417827) (lf 123156241842252) (lf 417827) (lf 417827)) (node (lf 1663171) (lf 7084387489496965791790) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 630578717843881992) (lf 1990851) (lf 1990851)) (lf 8658034785))))) (node (node (node (node (node (lf 548869) (lf 17249050873) (lf 548869) (lf 548869)) (node (lf 1315106069458231330) (lf 136347495530531) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 127008023109831) (lf 8264979110216524578862) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047258149) (lf 747672307484622856) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476885643) (lf 3408175) (lf 11476885643) (lf 11476885643)) (node (lf 12550791339) (lf 100060658843664) (lf 12550791339) (lf 12550791339)) (node (lf 1712209) (lf 864793388137316410) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 7674755338759085572108) (lf 1957999) (lf 1957999))) (node (node (lf 10537312403) (lf 3293533) (lf 10537312403) (lf 10537312403)) (node (lf 16443220153) (lf 8855193845887406506012) (lf 16443220153) (lf 16443220153)) (node (lf 134155184283796) (lf 981901273039798348) (lf 134155184283796) (lf 134155184283796)) (node (lf 16712114419) (lf 8117396146029278461990) (lf 16712114419) (lf 16712114419))) (node (node (lf 103914386186381) (lf 138546787147792) (lf 103914386186381) (lf 103914386186381)) (node (lf 103916399648939) (lf 9150368779262130241576) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725718556749) (lf 14966423564) (lf 68725718556749) (lf 68725718556749)) (node (lf 16846315707) (lf 12348915768) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1597579) (lf 3318163) (lf 1597579) (lf 1597579)) (node (lf 127005875314855) (lf 1008923975214694486) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663051) (lf 981880382318805038) (lf 1663051) (lf 1663051)) (node (lf 15638257863) (lf 9127198728) (lf 15638257863) (lf 15638257863))) (node (node (lf 1140973575) (lf 3506491) (lf 1140973575) (lf 1140973575)) (node (lf 26941189349391) (lf 963875879145439248) (lf 26941189349391) (lf 26941189349391)) (node (lf 62127843418129) (lf 9298113878533520130106) (lf 62127843418129) (lf 62127843418129)) (node (lf 8855513644349823500462) (lf 111060607123476) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1499287) (lf 3178861) (lf 1499287) (lf 1499287)) (node (lf 93696104730989123407757334) (lf 7084387479601361141788) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510272597) (lf 1135030259721961548) (lf 6510272597) (lf 6510272597)) (node (lf 8121147479) (lf 891813885987192880) (lf 8121147479) (lf 8121147479))) (node (node (lf 8117414157133615939724) (lf 1116985074618228776) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1423205656064114716) (lf 864783492532666408) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 139103053717661) (lf 11409285162) (lf 139103053717661) (lf 139103053717661)) (node (lf 139105067245757) (lf 120959567364166) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 2617319431) (lf 3178773) (lf 2617319431) (lf 2617319431)) (node (lf 26940786663433) (lf 963856087935844368) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928820162635) (lf 9150548926545760272430) (lf 59928820162635) (lf 59928820162635)) (node (lf 136904835915945) (lf 120955406614536) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 82209907356971112272592904) (lf 3293511) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 35737416622121) (lf 1008919572671741968) (lf 35737416622121) (lf 35737416622121)) (node (lf 102158438002440724053245970) (lf 1135012667535753280) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 132507124957392) (lf 393252) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 101165808402580) (lf 3375481) (lf 101165808402580) (lf 101165808402580)) (node (lf 66524816023607) (lf 1008892084881031196) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510733439179) (lf 8855419056655101018196) (lf 121510733439179) (lf 121510733439179)) (node (lf 2039929) (lf 936859778536783920) (lf 2039929) (lf 2039929))) (node (node (lf 1826977) (lf 954870335600754742) (lf 1826977) (lf 1826977)) (node (lf 16980091037) (lf 7822347321140702724136) (lf 16980091037) (lf 16980091037)) (node (lf 1843297) (lf 13289119814) (lf 1843297) (lf 1843297)) (node (lf 1007711) (lf 127557442535506) (lf 1007711) (lf 1007711)))) (node (node (node (lf 2751602697) (lf 3227941) (lf 2751602697) (lf 2751602697)) (node (lf 89464347826477860678582280) (lf 1116985074618007568) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 100949364644900102929432590) (lf 8265006136212335362102) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943787) (lf 945832893065068556) (lf 16040943787) (lf 16040943787))) (node (node (lf 14161207443) (lf 3539279) (lf 14161207443) (lf 14161207443)) (node (lf 11289920813158002606098) (lf 1135026961187029008) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 6241820755) (lf 9150566950839874437184) (lf 6241820755) (lf 6241820755)) (node (lf 16577880275) (lf 14093533220) (lf 16577880275) (lf 16577880275))) (node (node (lf 14698373275) (lf 3506559) (lf 14698373275) (lf 14698373275)) (node (lf 16711688377) (lf 9298140883638609985564) (lf 16711688377) (lf 16711688377)) (node (lf 53332555817045) (lf 9298276023513268551766) (lf 53332555817045) (lf 53332555817045)) (node (lf 9445854497302812360888) (lf 115460666966066) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6510092321) (lf 1116998268757762112) (lf 6510092321) (lf 6510092321)) (node (lf 96718788228421268288176160) (lf 8855446054063609479208) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 106994141370981130044981282) (lf 15571083368) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 2023647)))) (node (node (node (node (lf 77978150488493595035746308) (lf 17249018097) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 954876383787122766) (lf 1368103) (lf 1368103)) (node (lf 963883583311200390) (lf 864786791067549742) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16443580645) (lf 936823494652755976) (lf 16443580645) (lf 16443580645))) (node (node (lf 1155085) (lf 3195187) (lf 1155085) (lf 1155085)) (node (lf 15772115115) (lf 1135007169977434128) (lf 15772115115) (lf 15772115115)) (node (lf 44535523155985) (lf 8043645209526441345082) (lf 44535523155985) (lf 44535523155985)) (node (lf 7584210991) (lf 81367081975828) (lf 7584210991) (lf 7584210991))) (node (node (lf 1220741) (lf 3408225) (lf 1220741) (lf 1220741)) (node (lf 134153036562610) (lf 7084333436405832597532) (lf 134153036562610) (lf 134153036562610)) (node (lf 5839151127) (lf 1135023662652096588) (lf 5839151127) (lf 5839151127)) (node (lf 139104933028069) (lf 127554489745446) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 103914654638229) (lf 85767007789084) (lf 103914654638229) (lf 103914654638229)) (node (lf 138001260109995) (lf 7822239234749645635624) (lf 138001260109995) (lf 138001260109995)) (node (lf 105181121531399715726983244) (lf 1004413777510744084) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 9298289549712696230074) (lf 1044936275868319800) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1089541) (lf 3211529) (lf 1089541) (lf 1089541)) (node (lf 127005875298439) (lf 1135024766928781398) (lf 127005875298439) (lf 127005875298439)) (node (lf 99740291179273090748661770) (lf 1135002771931103278) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577781959) (lf 990866690986606600) (lf 16577781959) (lf 16577781959))) (node (node (lf 11745222795) (lf 3350935) (lf 11745222795) (lf 11745222795)) (node (lf 91276186993368266130636814) (lf 1116998268757737488) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 62128917192721) (lf 9150593969139103825978) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129722695729) (lf 127553281785876) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12282159239) (lf 3375473) (lf 12282159239) (lf 12282159239)) (node (lf 101717107859607) (lf 9150422815860589019164) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120967255) (lf 7896161339924160348238) (lf 8120967255) (lf 8120967255)) (node (lf 7986667575) (lf 12616958000) (lf 7986667575) (lf 7986667575))) (node (node (lf 270359) (lf 107214061273134) (lf 270359) (lf 270359)) (node (lf 12685107357) (lf 8043645199630836695080) (lf 12685107357) (lf 12685107357)) (node (lf 1135030266232520860) (lf 122609103093808) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139104664395965) (lf 114362765934666) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 9597689991) (lf 3375389) (lf 9597689991) (lf 9597689991)) (node (lf 57727112241161) (lf 1134992876326060048) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551710733) (lf 9150593962542034059310) (lf 59928551710733) (lf 59928551710733)) (node (lf 136905372803241) (lf 7674737322161552801800) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 82209907429036952849055752) (lf 3195211) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 62126769446959) (lf 963886874261880848) (lf 62126769446959) (lf 62126769446959)) (node (lf 133605092925651) (lf 9150512907644345892928) (lf 133605092925651) (lf 133605092925651)) (node (lf 1990771) (lf 7248150564) (lf 1990771) (lf 1990771))) (node (node (lf 1269787) (lf 3539321) (lf 1269787) (lf 1269787)) (node (lf 12953526455) (lf 9150512887853136592924) (lf 12953526455) (lf 12953526455)) (node (lf 121510733373595) (lf 9150593983432754987092) (lf 121510733373595) (lf 121510733373595)) (node (lf 8121131113) (lf 990906273405468720) (lf 8121131113) (lf 8121131113))) (node (node (lf 1826971) (lf 105558217089088) (lf 1826971) (lf 1826971)) (node (lf 516155) (lf 8265096200508301541416) (lf 516155) (lf 516155)) (node (lf 141302345474209) (lf 13556768842) (lf 141302345474209) (lf 141302345474209)) (node (lf 909375) (lf 14764834908) (lf 909375) (lf 909375)))) (node (node (node (lf 92368171745412) (lf 3162407) (lf 92368171745412) (lf 92368171745412)) (node (lf 128104447402121) (lf 864786790262095888) (lf 128104447402121) (lf 128104447402121)) (node (lf 131405666967751) (lf 1080963973643862070) (lf 131405666967751) (lf 131405666967751)) (node (lf 1126030764498567338) (lf 97865930522636) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 7748434236364146507923) (lf 3277139) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16308953267) (lf 1117024657037197328) (lf 16308953267) (lf 16308953267)) (node (lf 64327135158293) (lf 9298167925027583557696) (lf 64327135158293) (lf 64327135158293)) (node (lf 16309182643) (lf 16375513124) (lf 16309182643) (lf 16309182643))) (node (node (lf 33537319477269) (lf 107215269134352) (lf 33537319477269) (lf 33537319477269)) (node (lf 12953526441) (lf 9298239962830412316700) (lf 12953526441) (lf 12953526441)) (node (lf 51133398294605) (lf 9150666044325327929434) (lf 51133398294605) (lf 51133398294605)) (node (lf 1153058410180968632) (lf 134152364916786) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1581217) (lf 116553870311459) (lf 1581217) (lf 1581217)) (node (lf 9445602264933595545760) (lf 9298239969427482083368) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1876163) (lf 16376127604) (lf 1876163) (lf 1876163)) (lf 9445859000902036996286)))) (node (node (node (node (lf 1335429) (lf 17248952513) (lf 1335429) (lf 1335429)) (node (lf 56628540203047) (lf 1008922875703066708) (lf 56628540203047) (lf 56628540203047)) (node (lf 663623) (lf 8043645202929371578414) (lf 663623) (lf 663623)) (node (lf 7986815079) (lf 747672308155727880) (lf 7986815079) (lf 7986815079))) (node (node (lf 42333143965709) (lf 3326259) (lf 42333143965709) (lf 42333143965709)) (node (lf 12617859212) (lf 954865381221548048) (lf 12617859212) (lf 12617859212)) (node (lf 62128917192783) (lf 9298023806540972556346) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194343) (lf 93468420816916) (lf 16175194343) (lf 16175194343))) (node (node (lf 14295474325) (lf 3514795) (lf 14295474325) (lf 14295474325)) (node (lf 1499191) (lf 8264925057125391384604) (lf 1499191) (lf 1499191)) (node (lf 118211661586583) (lf 1117010363385823308) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114405) (lf 97867943788586) (lf 16712114405) (lf 16712114405))) (node (node (lf 121508719763613) (lf 963877533110681628) (lf 121508719763613) (lf 121508719763613)) (node (lf 9224227824150620029082) (lf 9297978760649094119464) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103322218715) (lf 778276) (lf 139103322218715) (lf 139103322218715)) (node (lf 68726792364093) (lf 114361826410556) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1409392645) (lf 3293453) (lf 1409392645) (lf 1409392645)) (node (lf 8486322021408760414342) (lf 1080987066810892384) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 120410416439435) (lf 7896161322331974303790) (lf 120410416439435) (lf 120410416439435)) (node (lf 1908841) (lf 6936804508817045258248) (lf 1908841) (lf 1908841))) (node (node (lf 13892968591) (lf 3473729) (lf 13892968591) (lf 13892968591)) (node (lf 96218744414351) (lf 117653516156944) (lf 96218744414351) (lf 96218744414351)) (node (lf 16107839694) (lf 9298276008120105762874) (lf 16107839694) (lf 16107839694)) (node (lf 111225344864161882050265136) (lf 1044916484659019796) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 12416376981) (lf 3506545) (lf 12416376981) (lf 12416376981)) (node (lf 135801968320663) (lf 8265006121918684200988) (lf 135801968320663) (lf 135801968320663)) (node (lf 991317) (lf 9298113889528636407886) (lf 991317) (lf 991317)) (node (lf 16712130775) (lf 13959299120) (lf 16712130775) (lf 16712130775))) (node (node (lf 778267) (lf 1080959575597105187) (lf 778267) (lf 778267)) (node (lf 139100906021021) (lf 9298023796645367906344) (lf 139100906021021) (lf 139100906021021)) (node (lf 794719) (lf 14966734898) (lf 794719) (lf 794719)) (node (lf 1153060609606779068) (lf 13556875338) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 11208351879) (lf 3522845) (lf 11208351879) (lf 11208351879)) (node (lf 31338833158153) (lf 864783491727163408) (lf 31338833158153) (lf 31338833158153)) (node (lf 59929625468941) (lf 9298276001523035996206) (lf 59929625468941) (lf 59929625468941)) (node (lf 1117020816129425576) (lf 81373255860236) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 3422724115) (lf 3342667) (lf 3422724115) (lf 3422724115)) (node (lf 62125695639569) (lf 1135023662652096528) (lf 62125695639569) (lf 62125695639569)) (node (lf 120410953375891) (lf 9150539929242110165056) (lf 120410953375891) (lf 120410953375891)) (node (lf 7852679219) (lf 846777889042399268) (lf 7852679219) (lf 7852679219))) (node (node (lf 10537361555) (lf 3391869) (lf 10537361555) (lf 10537361555)) (node (lf 106115288719529) (lf 8855392004271011168284) (lf 106115288719529) (lf 106115288719529)) (node (lf 138003407855771) (lf 9298276022413756923988) (lf 138003407855771) (lf 138003407855771)) (node (lf 136905775554793) (lf 1044956066809086000) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1564815) (lf 963877535526600768) (lf 1564815) (lf 1564815)) (node (lf 1564859) (lf 8265105207707556298792) (lf 1564859) (lf 1564859)) (node (lf 9445746397716005126304) (lf 14093639762) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 2105583) (lf 16375513196) (lf 2105583) (lf 2105583)))) (node (node (node (lf 2885902347) (lf 3375401) (lf 2885902347) (lf 2885902347)) (node (lf 127554691580040) (lf 963865983540641808) (lf 127554691580040) (lf 127554691580040)) (node (lf 113813078204559) (lf 8855392018564662329398) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727060930661) (lf 108861046964236) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1243008891726479364) (lf 3359067) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 8929061901273685835922) (lf 6715371533333206204444) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327672045589) (lf 954876376337989708) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727329415253) (lf 1099005860212703268) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 85837127537679366701088780) (lf 117660831105040) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1531963) (lf 7084333443002902364200) (lf 1531963) (lf 1531963)) (node (lf 51133398229021) (lf 1004393985495842824) (lf 51133398229021) (lf 51133398229021)) (node (lf 8389615707) (lf 8560136028093227171896) (lf 8389615707) (lf 8389615707))) (node (node (lf 303139) (lf 117660831105100) (lf 303139) (lf 303139)) (node (lf 614467) (lf 7822239238048180518958) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 1004423676470984774) (lf 1892547) (lf 1892547)) (lf 8658067553)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (node (lf 100617059377319) (lf 1080980471888609364) (lf 100617059377319) (lf 100617059377319)) (node (lf 860241) (lf 9298023799943902789678) (lf 860241) (lf 860241)) (node (lf 7986798631) (lf 7748380183268449107976) (lf 7986798631) (lf 7986798631))) (node (node (lf 10537246853) (lf 3359035) (lf 10537246853) (lf 10537246853)) (node (lf 12617859212) (lf 1135009369000722448) (lf 12617859212) (lf 12617859212)) (node (lf 7583965261) (lf 1116994970222952506) (lf 7583965261) (lf 7583965261)) (node (lf 16040943791) (lf 97866467393556) (lf 16040943791) (lf 16040943791))) (node (node (lf 5838921751) (lf 3260771) (lf 5838921751) (lf 5838921751)) (node (lf 30239992635415) (lf 7084369465202851627036) (lf 30239992635415) (lf 30239992635415)) (node (lf 999917328870719638) (lf 1117012562409111628) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980549845) (lf 134151828045866) (lf 16980549845) (lf 16980549845))) (node (node (lf 121508719730829) (lf 1080956277062172707) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723839311931) (lf 8264979106917989695528) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103053766813) (lf 12819152934) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792889672121417788) (lf 134153036005436) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 10000343173) (lf 3440913) (lf 10000343173) (lf 10000343173)) (node (lf 31338833174565) (lf 783712100156669968) (lf 31338833174565) (lf 31338833174565)) (node (lf 981897982089117834) (lf 9150539919346505515054) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8121032745) (lf 103363220307976) (lf 8121032745) (lf 8121032745))) (node (node (lf 44531361882121) (lf 3162439) (lf 44531361882121) (lf 44531361882121)) (node (lf 1071961176664260774) (lf 136347495530512) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1728595) (lf 981890277923455040) (lf 1728595) (lf 1728595)) (node (lf 132507192074449) (lf 990883183660941348) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12416360585) (lf 3309941) (lf 12416360585) (lf 12416360585)) (node (lf 9076653869361651826838) (lf 927827290380402716) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608357357961290) (lf 8265105231896812109908) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16577781975) (lf 884784) (lf 16577781975) (lf 16577781975))) (node (node (lf 1319067) (lf 1116988373153112110) (lf 1319067) (lf 1319067)) (node (lf 16980123837) (lf 1008898681950797864) (lf 16980123837) (lf 16980123837)) (node (lf 1843423) (lf 1044936275599810616) (lf 1843423) (lf 1843423)) (node (lf 1056879) (lf 127557308317776) (lf 1056879) (lf 1056879)))) (node (node (node (lf 13356032135) (lf 3490079) (lf 13356032135) (lf 13356032135)) (node (lf 57728186064937) (lf 963862685005709328) (lf 57728186064937) (lf 57728186064937)) (node (lf 1695823) (lf 864791189114060854) (lf 1695823) (lf 1695823)) (node (lf 7315742795) (lf 828739301008605196) (lf 7315742795) (lf 7315742795))) (node (node (lf 10403094675) (lf 3359055) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 1117010363385823248) (lf 1466419) (lf 1466419)) (node (lf 8929188018558074372242) (lf 9150548936441364922432) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577896691) (lf 12616957988) (lf 16577896691) (lf 16577896691))) (node (node (lf 12550627475) (lf 3359103) (lf 12550627475) (lf 12550627475)) (node (lf 136901614297257) (lf 8265105201110486532124) (lf 136901614297257) (lf 136901614297257)) (node (lf 9224371956933029675162) (lf 9150593984532266614870) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141303956283577) (lf 101167015591986) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 4362346525) (lf 1080969471201902627) (lf 4362346525) (lf 4362346525)) (node (lf 35738222010417) (lf 8265123222106065813544) (lf 35738222010417) (lf 35738222010417)) (node (lf 942181) (lf 14967079004) (lf 942181) (lf 942181)) (node (lf 2056431) (lf 1044949470007853136) (lf 2056431) (lf 2056431)))) (node (node (node (lf 11476770955) (lf 3244331) (lf 11476770955) (lf 11476770955)) (node (lf 1400875) (lf 1116988373152940048) (lf 1400875) (lf 1400875)) (node (lf 8191291231262545068174) (lf 9150548930943806783542) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13429734148749317144652) (lf 120955675049996) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1243039678521843716) (lf 3490139) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 12685041813) (lf 7822176177757792567324) (lf 12685041813) (lf 12685041813)) (node (lf 134705007206549) (lf 1080977167783411788) (lf 134705007206549) (lf 134705007206549)) (node (lf 13724936101522781798484) (lf 1044926379994775590) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 85837127663781805736230924) (lf 131954482479120) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 94905178124558541550665770) (lf 7895990182247599030312) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332555767837) (lf 1004411577682149384) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980599019) (lf 114361557975096) (lf 16980599019) (lf 16980599019))) (node (node (lf 1368227) (lf 131948912148515) (lf 1368227) (lf 1368227)) (node (lf 1728707) (lf 837765193303277614) (lf 1728707) (lf 1728707)) (node (lf 8929278100447367282850) (lf 6789032397843495747592) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 8658034753))))))
set_option maxRecDepth 524288 in
private def p36161 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x762898c69b0d8944be0ad81a0927f212c49f42bb8fde0aec0ec441580be18cc20a512d816602bc016512b87b21ce4093833ca25316842ea512789d213d475544df87fe137a892c4f51d29448e0ef839d224305440bc511f83c224640bc8857917a215a88ec1550ef613042a1511b8f060e5288cc6290cad445e34b86950bfd44561ec81270671252e4a6894aa2273acc2758fcaa2231f543ee87b089bf1bbc26f510f87fe1412886c159013a0682885c8090f6544262e1887f21e61cfc291510783e2051a26fc0ed09bd44161fe866d0bfd440e2df81f1101617521cbc3d7072d44060df81c9028543fe0f885d4a1fb198403985e70506248c441c8af110543ee87590f983d207240d250f781c6138287ad0ef21e7014c11b50f18b82170c26d50ef8c6218b43f750ed850e0e52173c1fd05cd43ae0f48142a1d30b4460e50e796b232941ce8cd6a1cb0ffc07184dea1c71e0c1cb50e1998a2d2c1ce8c9ea0c3202483050df87fe137a418c90b1061405e0ff862904650fbe1ea81ef077a0fba442d0171109437605482b287330f5c1cc50db87ae1e0c1cc50d982b6069a161c3db0585435e1ea81eb07d5435633086631f6d434e15f8e5f8d461a7c2ff43f390320fca6ffce7f1d06112c73c483390f620ca05fcdff1c4a02fc72f4dff8182030c6ff50d18fba1f4c3b650cf8fea1e72866c1290a41432e2268fcea19306fc0e48144a18f06fc0e4814aa18b036401d84ef206a3ffe81780fa9097242c425491d8be617d43c7487f8c663ffa439c3d5103207cc1f74841901a1eda395c4af03ca20042db868f07a602a41bb890d1226258449a8859110a257c420893321820acc06580cd0d721aec13f861b008e01cc01886610c060a14440887f1216250c412891d10e6003c2f3821d023a1cac0de87d1029e1dc41cc50c3903207cc1f850c18d1e0f4c16880a905610f061e090bf901a0fc285ec7f907c942ee2db8801095e17223ddc09d0f76015c01650b98c1200d4823505780e6415a85bc60b0cc207ec039904b050642d643d8862a1671b5c27a80d701f60b9c858c88d108d42be84288070fdd176640c85d8a15b1d6c3b187eea15713d407d50a980f20a0a853c2890516110a446c9511119429616582d514dd17662df81f30bb1428e851860d0c163f5a851ceed0c123bba850c253048e3af284fcec704823bea0a6cfc10c123f0a0a4c1490382053284ec1130a0d426e07684e2864b0f44192509986563ffa84bc081087d4256458909392c22212848c5b70b9205dc847c90f10a32564428508d8252052a845c8010b6e1a3423390898d76421e80b88dea10b1dfc3be85fe846b07fc11a5083810211027ffc1ff1ffd41de7e090771f5d42063348441087a00943c285fea0ff0f541f9507d836a032a83dc7810b3e1eda83cc1530a8941de2278e7aa0eb1a3c16586ba8903171405b8480a0e70204221507187921ee2837c8070fde1df4836c6690bfd41ae7e084571cf5419e2db81e720ce1724834c8b9122b245c48a506783ce0fa2832c77b02aa0e02831c3d70f16418634a87eea0bf16fc2d185d4a0bb17041eb878d0fdd06ae38887b4835306a40df81aaa0a3179c82886828417181c105495390ca20be4a9882e8edf1a6c364476b8ede1f543b5505b90121ec282cc92910cd415e0188455017e026282ac2550411414e2f39051924e254448d504f8f2613dc37f504d89ca03ea825c1f700720832824c65f0cfd411e0fb820ca08b198433f504383d2051a494c943125141063ca86fea07f1d0c099833ca07b1aa425b48cd919a2544431503b80f640e609d813503b140de27780d901f940d6306820ca0671d0c0998520a06303f4817c869109324b4424502d8eae1d743f7502b8d321b22814c1c303820b0c3f2833ea04f1a6c1615025838e070429087ef099e19ac2ff50238b7e1762366c3fd20451a16314826d065e016c11b46818d0a177434046c78d8e1f5c36650238cda022c22050218f160e5206ec0df01ba076280fc88d12a224ea240c6a5090140561ed82c09fd7171435284848f7706040c6809d03b203747f547b98f721f4c3dd4feb83fe02840168181031a3faa003c0070006405280ec12706a6050a80dc5c50901231e48588c6a0331f4435d895f202f258449748bf92a2233240fc81f117d237649a88dc90f7254443d492588963cea477c12903b1208e41188ee9043208449248939046224a460c8211181405632f842ea02723444a188ec91ab209c440487192a621c215ec3db0579209e41388d4a02321c44a9887ca01f3a4476c83051dbd21be4a8886e912322444a1887ea01b244c805c9351081402609681310059401e097812b00594016092812300590fc61ea83f0a0071e040ae855ea00302a416680cc9fff017c11b482d913e25844aa43e7879a0f9a415c68f094620042dc80a903ca17244868913105a20ac47b884112661514065844f0d713ff63ed87d705120b027fdcad515a214bc5674ff983d2049c0a54ff782b205742214ff59efa113c7c349bb883e3e6a104c1f7041125fe3ed87d302b60e5a4b6c96d13c625bc16889a892db25b44dd82cd12fd3fce16782d914d93fc67f8849f0952124c67e4ff19fde348c2558abc9fdf12742508489158d25b616782d912d93fb602b8feb80b607627f4c2cf05b229fa7f3c1e707c9) (ReplayFast.packedGroup 6 0x41fa396c5630ac213342d946918ef205441e785850fee07842db890d121e227c428893d07060e040bc817b0f3e1e7485380730cc21b5c06b80970cfe249c43d888d10c20a0c173872d0d22246a8d9c4af05b245b28d8c127067945a63469168a35f02ac233841d0d7546b616680a9234d46ae14d91a9808202828d3c3e722e6032a8d2c2872029468e428885aa3431e7c8cfc85712b946760aa8544a3370a4c14d5199838607440a25197824e0cfa8cac053046944ee89d85c8a0fb41f40bd51938c5208d28c8d17307cd463e0f685a50bad46360f69022a31705742b051898d1a11928c3c067019946163198412a307054c2bc91818eee15128bfc60b22fb412c82c8682a2df07848b7517b8fca148a35ec38304fe405235bc6bd0f7e1ada8bcc1e10b9145de0ef917590060f9a8b9c843117145c62d2915c9d3b20141f3417182e23a728b7d0bb211e05ea8b6c80507ce41a683485c8a2d7049c0a35169815611928b3c9330d7545960bd908f0b91458e3c08560a2c3100c233515f917624e28aec1ed0ba9456e889806ea2b31a3435d51578b92455648a8936a2a7434c06651518d3640528a7c6a52029453634982b2a29718a4879514984fe451e047829aa24f449c7a05145819a434c35d514382f6033c8a0d00b10a544fe3bb8542a27b07440a5513b8f3e24f44875139a176403406643f387aa0fca894c105028d44760f5907ea227013c02881d8a213209442e50fd83de41fa87ac0f1028543b60de891ea1bb032c35c90d3908a24e2865c7771299431605580cca17b1a6436550b3815e0af2855c69b057d42a64548918a14f1e74304879e8e570f5c3955025840240923ddc0410f7541be1fe906e85770f6c15d50a583f643f2415c56910550b060ff82c0a14307fc884509f87b6434a848c1ff21e9422e0fe90b2a1030784848503b80fa40ea83cd127222541ae850909ea0cf00cc855504f8c12413a830c60d208141561e69066a06b41ac7de4497892e422a814c5bf225140062dc911c9fcf113c86549698efe41824b3c3d321b925961ed90ec92c70b5c8524961879a42f24afc1f72189256633190a892af205c364495187fa429a4a6c5b920f125160e29028928700ec81a420b83ee082a49ac3fd2101245e01e806e8357201c0d5490b8c0e4152172c1fd05c908160fb820487d30f341f442b187a60ac2140c1fb05010a160fd8284850707ec141443387ee10ca47fc1e3200117262db85c8864f0f44193421d83f2087210dc1f9043508660fc821885670f4c15942af87a60aba217c3f7085d0ca61e8832886470f44191437f879e0dfa15ac3d30569081e0fb820685d307f417448bd879a3f9a1f2c3cd07c90f8e1e683e287c30f341f044c787f2131a202c3f50809130e1fc84c289970fe426544c587f213122a0c5b90a8115162dc854488cb16f4232453f8b7214fa426c8bd109922ee45e88ba915322f44544845917a21120dec9170379215648b885491cb245c47248af922e23fa421c9171085003e457800e90db22bc4364839915e20e244bc8af112d04864858120904b242c41249079216241a41bc90b106d23c648588f0926724d449948e3926a238a444c9351111232e4a688ca927b25644ab48f992b223e246dc95911b522864ac88a09237258448d482992c220a247bc96111ed237e4b088de913f258444f489992c22262496c92d127924164968904915b24b4456489d925a2272468c94311a1222e4a1888a90c32544430481d92a22072474c95111d11f464b287d0924725a43e8492192c61f4248fc9670fa1246e4af87d08e63251439845e7923e179a430c91b0bcd217e49185e690bb24842f341bd90be06f242cc85d0379213643081bc905321640de4121909a0482007c829001d2096412800e903b2074007420d83ee18241064385879e0e121bec3cf06f90e061e7838087070f3c1c145438b72150a289c5bb0a25118e2de846288cf16f4233443187ee10c2216c3f7085913261fc84c8a2370f5c88d43f383e60fca87fc5bf21fd43ce0ff90f2a19b170c866510584024412871c3d721c543de1ff90f6a26f0d941f750998c66426285dc1e52175425e1fe9096a1371bbc84d507387fa41ca825c60b2095417e0f6905ea0cb0f3c832508387fa420a813c3db204d40861eb9020a007167c80142bf87b60afa162c3db058912162e284848ab717042ad444587fa111221fc3fd087d10f61fe843c88ff171423f447d8b8a11f2241c5c509050cee1ec833a867f0f6419f434187b20d0226dc3ff09b50e561eb839487270f5c1c9423783fe08da119c1ff046508e60ff823889c70ffc27144dd87fe1372118c1ff0461104e1fd84128a4b170c29245238b86148a290c5c30a410ce61ec8338867b0f6419e4ffd815e3ff217bc20305ed0a4e100829288230fec208440d87f61032207c3fb081d11061fe844088870ff422144e187fe138228ec5c30a39147e2e1851e87db0f541f643eb87aa0faa2eac5bf0ba9158e2e085628abf17042af455d8b8215722b0c5c10ac13fde1fe8ff68ba716fc2e945d18b7e17422ebc5bf0bad10561fd8414a2570d8489550f187fe43c21e0c1eb078140ce2e19032a07f0f6481f468583fe1a1289ac93b0df90b0611882370c5a0b0242dc85b037921e64a68878a21304a488481449137253444d513380ae)) (q (ReplayFast.packedGroup 6 0x13ac07e533589de410636a904092bf4b9c6ea827f12be37bc999c30105314c9e99385fb05fe360c14c933187ae0f6c98e532f854a36a2218c53d08614cb61039059a0b219fa001c37900054ca63578640a6071b8c86f4d9f9b3e4ca4981532b8bf60a4a417c82f10ca08126fcc0d907ae0f6497382f70dca37e2994c3d907b6405c136826f103b074c0e2814a8127024c40e5303a606367a993c3d707b24c9607082f6a6470b641688c1298f30d1463c53218dc6038c27e90dea63f0a4c14c5303a606378a98ec07f05254c6e0cf8298a6074c0c20c8dc6a63317cc11c53178cda022c14953158cc610ba989c2d905a2303a988caa114e20b3c55e530f8be61102977c0d725de24fc83352ef8c0a4bba986c823118920ae0aa877b10554c2e2de80ad03794b5e30380d725ad40f622f903ca5df1b5c977530991e221aa983c82510d54c1617b8310a6070f641ed93018c66017c11c52ff8036028297ec86d208d4bee431886b10ce22fc41b8929085e026424d867ea5f348840bc52f788d21b3297ac54720e54bce02a8412a5e33ffc82352ef8e9e13d437e52ed83a607140a152eb8dc61c8a974c03b01f54b9e1eb83d925cb03b437782f6a5c724a433e489183360282001c003000a0a1444882e8a5c30da413952df868e03ec49f86fca5bb180c96dc6af0cfd4b6601d92d781f640bc10452d58c4e104a969c6dd01b6131a968c7db0fd21da2967d047259b1bf4965c92d10d14b2637190f6a58f0db4962c113028d4b0e1ec83db2583014c118525f8d1e497a90ec4b124394afe1e7877912354af640181e305b2469a95dc20103fe0afa95cc81723691bb6407864f0d891ba637686e8a56f1de43cf523f805a44b491f52b580760812415c2d110554ace04b81dd02f54ac680a82c30516088c2ff52af83e204a42ea87d50a454ab634784ad05a21aea955c1c90ac547ee05691faa55304a40a252a78faa1f9436243eb83de0faa4a9c95304114a960b3878d0abd4a8e40387110ed14a864088768a53f168c94ec81122b94a6e8b983e8a53305441c0c77907014a5e1da90daa52b1fdc2b585c89fb315a4214848b1fb14a4e40884b720454a46397811f064d4a261b89288a51f16140bd51a18b1a4682946c86d10bd3d667ac8e5504a63bd2945c2571d994a26409907ea3430e848d04e3d9c7a4a2476d82531e554a26130825b1d8938f67128e3d04aa382a943d007005a0bb419e5285a012148a7f2c5eb0ca13e467c88f8f0ea23f927c8c74f0ea63e42941c63917e1456631d9158a50304cc2924fb39bfe3f9c7d9527f81d6039c0ec51db97422fbc8ed8b06a4fb16042c1856916cd49ee2668504a4f32f145cd91db15f949de2c085830af62d6a93ac15b075e0682939c3d702b60762938c10d028949be1b4908ca4db1a9405b8482a49b047c9265209914222ca8cec3b724113a760f38e9ca1bb1dec8ce50d98b4a07b486c465b83ba1fd404b90dc8cb319642f4865aa0fb0774421885520f949ae04b81dd094a478c934d00d019548560ad921492a31a948a780b705862544110822308261212933c0b304520b0a082c105022200b242cc859019549962668520a4a31a94928526390321752930c7770f3d497e16886b8a4bb49040bc525ba4b62da42c68d24a4b716142c08b4aa4b3238c48952578266148a89dc7f72275495689682c2a4a70ffc1fe855ca4a302dc161524f82b60692926c72f064944a6894814b02920444802512980d601b480291290059492e0b081d8a493018c06652478396406a922c0cd228205e291bc7d50fae48da921d19f02f5490642a88a6910f228444351a182a21de48d0817aa47f0a2480a523b870648ec2a2523d879e227c414838102360b7c19e523b915e229a91cc1cb0ac1209e23384650c32209c2185237843e0b0c0e8833ea3bb0eac8ee5235850e453e05b914ea467083c31b827aa4631f8c3db51d783da475a8fcc3d723f148be01f9113005948b63178412a45722bc0a98777037a143c2a1522990a205ea8b6c1e722d9489e47c890ea44b0f9c911c17b2443215445c521f8156032a86ec67921b9463e405918ea43b2054811521b90121dba8eed075050e0fc40df81c323b948663ef91a4a42f04040d05171901645c290ac28721b5484e13f91d982a24762908c15702b200b2907c1290a4547661d091d890b3402c42c520d91f22382905c63d00ce4512904c15b21b5481e2008466a40b1f543ee87b6a4070a4c14f520190161e0c3db51ff8e761fba8fec42923f71a4c23251f98f0e0e5c374c6e90fdd07ae0f5881707e147de7fb8484a3bf056c8ef4827904e21728fac66b052547ce3c58398a3e307a40a551ef899a157c3ee8520a3db1e042cb87b6a1bb02a434790dca3d705441ce817aa3d30e8c3fc83e6a3cf07748f1869187421a428f2c0a9059a032a8f1c58523c31fdc2e45075850e1f4c3eb839903964692127c9131266402c486909305ae02a4347907512ce093c066472b85a21caa8efc28723bb46943ef8398a3b705448ecc7790705475e40a85d691df170c47751d58ff2474e1f391d18f3e473e49e88b2a39b0424080802ca397239448f51c9903246d28e3c4cd219947160da91a6a387424c41d51c183a2050a8dfc5970ba946f63bd84290a8946ee803833ea37302b423351b78f1a158a8dac1ef06de) (q (ReplayFast.packedGroup 6 0xcfa945c25d04c64a2a9bdc61b04354dd6120895392a601a29b0c5b70b76357a8d7c68d015622e445b884311ca24cc8d780cca5b71a742ff52978fbe406a934c2d1015212bc93490baa0ab201482a52638156126c346846683e707cc931524b8dca1c8a922c0890a9e110a8f5c5c1249544d64099374a1e31c643b546bd829e072c35e50b586da051a6c7c4eb09ea363c6f9509b83c205e281bc1e102f537de0ef91ea927f00ec49f4db18dae0b9a6d7c50b25a536761ac81469b371b8c271428188320a026c9c1f7128642d44ac4d91850e4a5a6c7d0f11bb11056463886a85030a0421184149b0340bc9744281a72e107c6fa8637050135fe01e8d7780fe02826a4c84b1907036499d4a3b833616aa20ac5c30b8a35fc20a8d76868313e487841a790ae248a04dc09b2722451a04dc1a71b1a0d0451d8ded1bce07dc30380391216026c6e84a3b834e36341a080391bce181c0fb8daf1b62412c04dc44f0cbe01d4215809b09fe320a485c03912150d061a08d9a946b324c1688bfc868336340d38341011e367451a82a086830d0432f8dd0868337443f386f30fb2069c6c687650fd61b146f3842b07ee113c3018dd9068236b436a874f25b61abc4938a3b10c134f60ee924499070fdc4318dd91be60d0436a88608b5b22fc217409b8b7e17044358867106e24a404d868302d61e442d64a35833a16fc2e084ff271d234e18c8da2885713ec9bd42818fd61f642df85c52731069e04781c7039e069c1408d911b1e068c2268d931bce1f642df87e70eca1d3c2158619969615b4692442b8b82347a1a0c5c30b8a186c30c8da3082a372a140c281034e379c3ec87e70eca37446f984f10e9e34f46fb8da30856368c0ea85c30fce17046a48a350a02426c6db8341027e320c18c8dbc8857186c0fc874f09e218141fb853d1bb24dec469842b0d9e36026fbc5c30b8a105420c8dca9b03218489a4d3d9bce108c6be4b4f8486082a215c5bf0b8a10ac69e856d021a2d3a469c5c30b824df2140cde7084636049cb84191bed069e1408ddf034e3742218c5bf0b8215cc21841a7889a43c404787e10b7e071c0e785c11bb214f49b08d1b0afa15fc6908b450792069a218c57f1a350a066c684fd09ca37b46ec8dd11bbe14f432f843111a6208c14083031b6d24fe36a893f206d4e6636284b2a72f170c2e29224a72b0da40a353938bf6138a9c8c5c10b8a022c3368444a71f1ebc2d6538d878e1eca9c5c7bf0b914e1616c9384a71303ec49fc93f0dfd4e1e08b81a4a2ab45542e4538590061a340f1849b2707459c1f45155a2aa1aea9c0c80307c5459e8b388b6a6ff473c3ce537d81c6138a9bdc5c30b824dea878c6e321e14dee07184dca6f30ffc84d522580aa103a8e2c58d094e025c0ee87f507460b648e29224a6ef1e340b38398a3a71fe43bb91d2a6eb07bc1b9907ea6e707fc13a518580be46129b8c3b121c54dbe407876ca6db0d7419f50b181ae1b5c07d90b105d14dae026821aa6d3195432b869921594d9e314934c886301d42268430a5f701d432f92faa6cb189c2084835909220d2818d03120954c3698684c2a6c312fc2b29360a6c71e042ad53618ab614f42268d06a6bf19b4221535d90da412a9adc3c905414d662f28432a07b197c227842f207a19fa9abc29b05420eb4149535580ea113c04c53538b5205742d953518b5216cc9a7c15d0ac510be03a865f085d4c260fb9308a69b0cac11b442f889e10ba7ffcfff20954c269848942a69704a428f53498fba1f54998c71d0f654cbe044808b07314a063a19280a1b317ac2f484690822006c22043b7876e4362994c28d02c60e4a993c0db05d21b648234d898a8e43da36dc055122d0aae0a28271028d01de03b8d9512be362401d82ab208e182c6f442ab9b66362406b803b09ca3ffa03bcd95055601da36cc88d10c50aae6c182951b4a257c6d98d8901ae0e6c6cf81f907b60f5436d86d9264e4ca460983071bde0f0c1e289431bd22c4c620886303be1e4c44682aaa6530a546d2932f1b3d1b666c481d3038a13d436c46db83a6071436b86d99bde0f2e183814686f707e4109821522110b968f4882911610ab60ef922485570b9c174831906f605ec91089608503036c36e84c880ef37046c18d9512be362401d8db31aea367c1868313055637a4305904710c621ac434886710ca21ec446884b1252208403b8da5266217ac2fd8da90e4608f43a387611bc6186c9944077915a035c6cf83790cc201dc172828104224d22155cd890f221c743898de9007635d4305904710c621a4433887b111a22b449480771b4a4cc432e85f31b5219f435786a90ca2378a03bc0d71b3e0f2c1bc866105020a1417483a5074e0b9433e82ad055601dc36c86db100605bc18f90eca6930f5c1ea80f707460da45cc534781ae3ffa9a2c8bb129d22ae44688aaa6871ffc1f453418bd617ec391533f87ae0f641ea933d9642317c1ce8c5aa5cf067c0504df987ae0f6c1ea8c0f073e2ffa6eac86f0435257e6ca92e71b3e257c3068dd51bde0bf41818db91b1208fc01d8df9256a21ac425933b89d603ea99cc3c306294cde00a802301414b2e83092cb04194c9e0e981c5028d37e60688df892bf4c9c6c18d8900764b9c6ea80d91b3e0f5c1ec8da9047a0824435884b12be369403f93310bf60bdc00a80a102d6) (ReplayFast.packedGroup 6 0x1fcc6775329875a0bac99442ef8e160bbc187540b8fda1fac072940aa9cf0f0c15054e590060f92a71c087298d53863ff83e4a9bf2cdc64883a119dd53761cf8b28a9b71c7c3da54d3a9a6158a89dc679227553663fe87ff19d5535e2b68ce6a9ab2cc433c8b3ca9a7158426985b2a9a31f7c14a8397298d533e02d94a4a99b19e466254cba6fa4a1aa64cf9b084638faa63c66705255316307946aa98718ac20654c1803e006c0088225200e0182a5fc3c50e16442a942d4512509524e3729492a97b080414d54bba97252ec51c54b98a7252e2a53c36904f933466688531294d52ee2968a2ca97314c451453f783c24fda353c7ed0fbe1fac3eb93a528d617ac35354b78b1a15e468d54b38fda1f7c3f587d7296552963f687df0fd61f5ca5254b58cca1102a59c27d04ee0d74a5254b18fda1faca57c07d00f60762a56c059082152ae2c18bb8a9532fa42968bdaa94f14a466b4cd199be14dc66854a5a1de08e2a42d005290a00b2a51c5311829528634b86990fca0da4a2f549f89aa1492a4ecc47291230faa4dc1e902160da487d81a500da01ac0ab8159005a080c186549985d64dc4a4bc1c9067952563329082a927513c28254918752430a416c82d256d221e10782df056a221c1be548f8af232fa9dfc3af05e64efaa46c36707e5522e3118654a9131a5c34c87e5288604a4a288523222e007c208548786ca0fcaa42c103028522ae1a99446874f22ac1d35483867a0cec0978234899f133c290542f8b1650baa40c369029151fe1b49456a8fb042c0a4547b86d61c6495054798e261da2a3bc7090f6151d62ca85d4a8e7056c1d7947185d60e5aa37c1ff04060cea9c6c7df0fae4e32a36c58b25320e840a8925ca8d7188c32854698e321da296dc6a125b5519e1798396a8cb51442ff546386d61c1c9505461875e0e5aa2fd20f276a4b22a2ec15b26e1516e1b492c8a8b30884030545782260522a2ac7d70fca0dac3838766a8a7148428e8131082151461ff83fb0a39513e10183ff0dde17fa1f7c36307dd51361a991b0a8970bbc19e544986da1da2a23c2ef236151163bd81550a85510e26790cca7574eac12e8e3ca88314dc669543f86ea4dbaa1ec15d034550ee37c879ca87302e40ec543783c2290a938c12924e150d68de920da41a47f2a19c56303921492a18c77702a650be3ce919fa33e05e29e9c71b27a54f661b593d8a317167c8c5542da85a30a42478c32a85b12642528c20a85712d436354298046509e00e80b8a84b0bac81f5423877607aaa10c583012e3a2aa0fc36521f9447e88f85c8a83b1ff45f6541b85d60c4aa0cc1bf0abd505e2c48e7ea82b0d4413a54139dd6094c7244e0f84c2095470754118a722ec2834c80520d222f2a07c5970ac1503620e8ee08e431c84308540b81d207627facff51ce150263a88fc2a80f1884202540582ce057c2704e519ca2106472a433f82660cfaa01c87b275137566ea8862a8031c7430852e3a5c6219a806d00d018d4dae310936aa7ff077c1d18960a7fb23e4459526182a6490c93053fb9c9606b620d8faa82ff23dc8de417d82fa06b40bf53f9890e408a998c7df0fae4cc29fbc58523c6423c0bf53f5882202cc15e53f3a7ce017c3529390a7e30e1c18853ef9aa633541a38c76a7db0d246344b9597660d1c5ca4ec184be091476053eb80b608da703c25d048a381a9dcd3b91dd94fa677284211c194f0e9e18eeca7cf017c11a432f80b60cba9eac0af27a94f4e3ef87d727a54f963578fc0a7c70c0430850118fae1f943b6421ba022086a852c2a521490cbe1978236a7c3383420d8ee0a7bf22d444d9290a7bb07c481153db8ea23bda9ecc7d70fca1c5c3268766a7af00cc70641af928e253c44c88bb064e06bc1f253d580fe0af2859c46b0d9a42ca9e9c5a10f614f4635284b8a79f49fc27153cd8fae1f943b253cb82260c529e4c21f26d94f1e23586cca78b20dc9aa53c39dd2112c77153c180aa4d929dfc15b072d4ef615c86a6a7773b8c2278e58a773115472c50b38d4e42cc22053b788d6420a9dac05508210ba636b80d705d14ece06b8db0a69b17b42f4832b269a007417b537582ae03ba3ddc1ff0f754cb601a9374a35f12b48d753278c164cb297dc6dd264d40c601c90309fff00e47ff52d7888e4bea91fd2bb247d4ac672f92b0a34f078c8d352c380764b5a947c1e1251d196e253865aa35b078c8d65091a5864242934c1e524d14ec601c8208a75f00ec104530b87a64c2a8fec0ad23f9477e1d991dea37b05548de51e583c647928d9c1e523654df6097937c9b1f13946c744318b1210c29b6c12726d94a661d09298a42b0ed490a51e983be47a28f1c1e123c54b260f8908c92b307ec4ac494383ee250a45ec805117913f627e92c8a26f203489b50038b82400a9d6c48f0156078c4b09173018d24fe277893ea75738f4128825f1c254ea6039866105054e9e2a38442a4af1d0c92b53a58c4618943f743258e520c929d1c28726ed4e8603f807b20291d263a4879ca4b3172492c8466a73f008c00a819501414e760ae855ea73707b42e9527183d249c29ccc1c90382068a9c8c62b08213fbe3f687e50b8604c42918cfd80b20762248cfef09222aec24a8cfc892312ac2488ab2a71f4e3c25584a9093a2af29c7d38f15d2127c55d538f895a1284691537d844a)))) (q (q (ReplayFast.packedGroup 6 0x2c9c6488bfd0b7a02ac24c81dd0b0a0f4c2e49259121a100484982b5041e4db413a8c590c961ca44ed85ff191e04a4a4f4511a9e2543c2c28a3523b20544453891510aa478c060903686431f5c8da87df0d0e0f3416681e305b21fe428886990c3e0c8458b8c07186647643bc85bd113e22844588955124253843a5879d0aca15e462543218d321a1c39881e3285a0c842c2950686431de42db87f906411cc634c87f903c61a1c3f28b0d1802161405584990b92541448c8401117622f41a38bf3024e148c2018c048c3f53444de95288a230b6416694f1137226dc58c8c090d2247640a8858523c60df645380c110aa40da18fc7d7236a32344f387fd063e542459e8c970d3205445358121198d0c7e3fe82cd05b2315458e8c0d0d3205445358c2f02430794743404b8d4e0a6c13f82a1075a0e6ca75836929ce1f5c8da86871f661a6418f804b14862aac5378aaf152247642c285b70fee0f4c3bc889f114225543a4892080971a9ca73836929d60a841cd83ad053609fc7d98699063e1f5c8da868700961a643eb91b50d0e1244090837d0a2254d452445118b0a1604522437d8ff20df45248a7b158e4764453889f10aa23944aa8df723f64adc2278aba86fb1de43fc85b729e60c862e4890d121e246495f893d11761e743a588bc82431a1c3f28a4115322a5453691e3015a243448c909311760ad445e820f068e4db4541404b8ff20f34a688a4d159629fca778a9d0b6e53cc8ec8151015a1de445388a5113e228442a930b11122554490909b01a60ad43ce861f0642144402586d102421cc218fc7d7236a1a1c3f28a4f191a2bb45588a81159a2a7c0f081510b6e0f34056831f116222f41a38a8f26da221c8d8431f8d0e1f94849889f10520ad41be820f063e4db45474fb38fae46d48744dff9bfe3ecc7f384571f6d44ce2cc915c9d0f025c2c191649a0739cc05e8e3a986b10a47434acb959630d41668cce991b549c5794a6b894a1264681421d809a08724f3ccef059a31424dfd317053526f64de952f23c526f64f382cd137e26f43488c0a93cf27944f386911929270644f9212930754f452183a1152120b641691d892fb53b453546a78fd61f94a9d86950d3225f404e81e90d4e0d74093937d017251dc9398187263a0a62353c97d2a761a9c4e0898329fd2706a9d86a712fa02744e049db8a6232324e0c1e929fe0a64899815b298d260e0f4809d030e44ca4bec6a7138207c4a9d89830fae46d44be49c18d4e52cc013937292fb25f44e049b58aea50d24d9c97b13b60b344d9497d92fa26d416689dca9d31ffca74553f815602a46194bf998ce0b345fc54d1a9a22baaa58c03d0141312e2b08c4aa91f523c6634d4b8b1a15dc2c48d4aa8ef1fb43f594b128714f4e2d093d328ee445aa9ec39f07462902a59d2ff29660282a9dc6a70fae46d44b6898329e207c49b954b380da52ca9b9c7e506d2529c9b994ff007a049ca5894caaa6f4c8ca9b8cd4aa7354241668c54aa6f0b3461e55358b1a2aea7c6d53515493e2e7c5874f1f1954d656982cf14e954ce1d68398991f246c95f8777191d54c6252849918420b3465c513386ba1a6434b87ed0fd644cc13b806b027250e2a83c5811621260e29c8982a8c3056ca3054fba9f62ac2a7fc27d04ea014ca5254edaa0e0b64a7f540ba81600b2a23c27d04ea01ac11c49838d4e171c3eb91b51fd2260c4e0c7e506d2529c13a937300d65294a2394ec930727044c154ed8d32445c25a94eca2671fb43f594cf226608e2a97c4a509323402a96ccc52a570b34616552996760b3458d500da01a1722a93cc57059a33d2a92c7df297e501c88b5141a282031aa91d005029554861678a3eaa3f125465c551d95421224551551b84de052aa8cc0ed09c1545e2cb87b0aa0f541c63446a78fae46d435355159aee0a62a89c495094232e24c0c0f106211a9e35386bf0fae4f744c046a786d21f94353869d2a264db48d8950b04de4c7414c82ff0291544e1b494c50c46194435395110bda1fb43f592ff266e08e4139803d014202c403f807d053240e4982c3ad260954461e1810b0629543e59c950d85a22c3aa85c7df0fca0eb4a4bc2eb292e0e5aa84ccf305a2307aa03c3c526612a2e026940694d72a145358a8aaa0f0b445fa55058fee4962420c3bf108127064f482cd1381540e00c8027014154060df85d6a9ff0b345fd4a6b859e29aaa7ecc2b059a330aa7dca81059e2bc2a7cc2a51b2553de907846f204553d66078679183d5276a7b949d14ed53c6a7a94f0a9ef53e416882cd19b953d6a7b82d929e953e660a82d9188953c6a788ae8a93b2a9c1678adc930343a43258981293a14e429b853129f20b34669948919b553e662194891875527629c85370a622b44a448ada930343a44c0949d29a3313c1668ceca93b14cc296949d059a335ca448cde93031f944c08aeb130614b488b853315be510c56a50e99fd243a4a68853929ef33ac1668c4ca9a30b641688539183143a6874853915d143a629c94f09fd353447f48cf1059a314a7f4cfe921d15346a688aeea9eb0b4460c54f383ce50daa78ca7b059e2aaaa68cfe9155d0fc614c83f100fe06fca684025802e009405052ff80224bfaa3bc7df0fae51daa77caeb15e6161452652178786485aa19c7df0fca50caa76c64b0d8d53ae1e282a0a9d3) (ReplayFast.packedGroup 6 0x203c3b74ca99ac20e7c654514d815a4532956c7350e6617fa88ec4ad100623fc86992ac86cf204c1b3911c8d731a3424d86b8a537078c94d55ad824e07c439c912b06c2051c18192a0a28b078c05588030d1a126c8a255ab8e86483c9f38353067d56a61b683690cb1569e1b09196ab4b16842e855a38e6e1d9294dd29b019956861ba8274ab3f1ce49e4559d85b22b2aacdc4b12b331a6440a86caab2f10dc24247b1900e1ec2acac5172b1b017420955438e6e148a7c6c68f0152482a5c2d58d170a29941668bb29dff54dc7c6424daa863bfc12c824d1d71564e20694c32b2318bc3f7558fa74a1942ac6d58d05b20b3c528558d96ee0b4452b558ba30a0b0c35294c2ab1320442ea5587821204041ed912d03b205648e65585a57600b489680530585560e5da8a6705b22fb2784c23d04a23c22ac0c017003e01baa2cc06b28b1366e2838d9b0a0555fe0f183e6aafb042c0d4557b8e4a4db2abcc1e3100646bc1f348858d1e0acc4428b2d8ff62cb2abbc127028555d601d82092ae740bc07b519183c6464406255718dc6136aab7c5f50ca155b62948a20aad7078c063917307c955a62fa94aca9ef53dc79d55678dca0bdaab2c06f009e0154241556389364af2aa1cf2b2a863b12ab0c05500dd557e5e9863917a15576334843caab71f7c3e986c4aab31f4c3ee8764aaaf1c4caaac3c50f71554e00d931eaaa31f7c3e986c8aa9f19243219084aa9b1914325908485030a046f3482f83e203fe408902281f302f44178068800b03fc00280f8a60f07dc1208047260e0812aa5c2532761455640081e122a939ae06c80d71ecd2be61cf8af882e305c4735554187f65502a6fcafb176e0e845cc4a6b94d6537aaa4cbd329ff14a45ed54e98e3e4f2a49fc60d127d4cd630493348cb70b4432d54d9851a53fa9dec667277952fe3fe94e8899f1cec267544b8ff65362a07c781281d1df63be94be87df20341f753f38e7a512a814c1f1205146e634991b8a763182c9d848ab8e7a22aa9dfc787277d462e3c0918a867f1d0c19f53e78c664f9a9dbc665276d40960e29024a45716e491553698b8a4da2905c4ad241531c63ef87d70c464cb43d94b8d971a31c49f98cc498e30d141a58c70aa8f0d1463553f38692317a996c71d26593bfe77f823f1d9918b631693f2aa8b11bc9c8554384863be2aa0c62b0bfd41de83b8fb79f6e11542238e78aa7f3e1c7bf84551ce154f62238f7c8c33186468f4f5b8ea21d4c7ad553b84ce54e643c88b4aa6354c457e5535998632741ce8b48aa632e6c1ce8ba69f6f3a0c2248fb6aa5f3e9420c8fbeaa5b021c1c680e902d154a602a9390aa4f04e40ec551980a6510aa87c1c90abd54262bb85831a89541e6018c13073a2c4aa7fc1632a6553de74c84f71e8153ce1e2910a971f0d1c5c754ef8a6e14c46a054ed8a6e14c45a854a9a95232161a2834b1909538e1ce8c9aa9a718b411954cf850e54ca8abc80122ae1ae2a59c2eb223547ee8fd8bb2a77b18b49de4b8d97862e9c1a38b8c9d9f38cc12d8ecea0af035c7ff4833a0ae20cc9d44a99953245d2a54cced0692319a5c9cbb117260d1c5f4549f8c7e18f46a94a99a2be2a6298ac07926293f8e27584f31fc5385e12b8e16a8ef0c5419583129ebb18347ae54658c0e182c7e954438c5a08d2a16c6d70dfd502e7a084f51d314dce71882591c114cc636a86fea65b1c4c32b53059e6e10847135273a42628842948a2ca42714c429b8a12a3f72e841ce8b06a33f03b41895167808e4cb2854c71d215145963ef87d70f664cc4854c70b222d2fce1ce8bf2a0f72ec4582839d173d28de51b849d0952280251bc9fd093e28da7f7d4a90a6214e45eb4cb7881a4e445938cb70a963fba81bc63f0c7a34a27f3c7d70fca51e27d9cfd709d23f22743c203281532de9c88b27003a1382658c6ef2a31323e01d8e04991b0c343d7831099133cf420c8f3298973cf42118e269867111c79a4c058fbe1f5c3d993310e164b6a600c80322ce45da5fcc56d1a0d2fce0a882ac965f49fc26e4b2d8c721aea593c7e50c56514ca614acb90060fa2563c71306292a6640186b8952b1cbc44d83288f87457c8ba43838f860e0a541c2ff008529ae535839f07462cb2535ccb1073a2daa520c28702b60e661d9839893b71de40a889da946b0a1c1da829893cf1ddc0a985790a85276e8cf879e937b0a1c1d6829892430f143ef87d70f66501c3858e5e914b478c85491d8914349942d7488982c2534a443c887073e0e8c597488796e20e7465b47eba60a0c523a5c1f10fae1f94a7b474980da09f2398d52d157d1a9e1e4907a8c3f510ca3245118b0217221bfc98315610c86332846b08790c7ea9c82d92a110ad62cd87b080971a9c3f687eb0fae0da4150829b075a199c14994e30046020c02581f103b2049ca6794ff04e640e481186bf298a51ac18885ed05ed012e353829b0cce0a841d68293004e538c98b827f073653ac1b494e7297a1f5c8da86870fca012c18f83210a221aa434c861f0fe61cc41e7877906fe2cdca9f8c19199647642de88a51142222449082b50e52083c9b68bf886ff1fcc34c87d7236a1f7c2db837f121a1d242b285850ad6158459a474983ca54c42e4437f8ef21fcc34387e5113e4afc8ec837f0e520b7c8d88b1e8e631fcc34c86970fae46d434387e51912)) (q (ReplayFast.packedGroup 6 0x121c51b81f509a9179e2438483080e406c21a83fd09aa16d42db85e70cfe17fc2f889718dbe074c290467f8b6e25c44fe861b83e248722f3c3fd0dc6151c2ff85d113f907d680d8483080e0ff42da8d752b6617c488281ff03ea080c6d38da11b2e36d4330860b0bce375c28a85530fdd179e2da8d752b6613942dc85bb07f2139c36e80db1bba132c2a688f310461fbc43685e70e6e186c3918de50cfe4cb24bcca3709aa121c4fc86e30fca514434e86a112f217fa51bc4d51403183c41b49f98fca57cc2908475252d25e63f2848712f227e48c69023004a0704291847520ed27e634c8a3692f31a644b8ca01095a25c22f8cd390fde406c39d84350bfd135626a848727ba17c4483c41f1bca45f49e089068be3121c2f8897913f21f54a288d3b09aa20544088d2e9a7717d42fc840709ad34be328883693f313542dd89f91a5e204440a8d631a2e129c56f4d2f89aa291e24393dc93f313544bc8df10b7a16ec2438d2f13f21be452385d12046165c0e18d3b2892406a523cdf113f21be426a85bb102a202ca358d1893f313544bc85bb090e54042ca89f90ba24e6c40a8a47156e12b468a4a47894216ec5708add148e19e42c68dfaaa03135424385bb1a0a4f7440a95ee9a5f1d1c26a89791be216ec24387d70ba2165c2ca95011a5e1a64af7946b8e8e1be4af584a71ac905860b0802ca89313c42748ddd0a8e375a955c36d029126ce403944889ab45f426a8627106d135626a93b5120d135e96d847d090610d40e895c50bfd13568be92ab12f257b426a84cd07fe17c46f885b7080e135c21a85470bfe198c50b44d7890e1204af68409080e4aac28a897909ae0ffc2f885b7106e241ca35901b038602c44d986510caa57dc6d549b39aea16d42db95f90cae4ae40368dab136600b2afcc80f0c9e1fbcac08d38abef4a24a78546b8fae1a64a45946b04e21da2afac62725e6241a955d2ab2bd94a5e0e481d1252e158a955c979090e57ccafa87e50fbe11d49558520abeb04a424395f312f214843ee9221203620dc24395f30be214844bc843507f616dc4bd95e2a443072c23b856292f357d491089792b4957d62db92210b72121c4bc85bb1ab257d429087d51a36127c3648d68abeb16e42db85bb02523562af9c51f0a3a07443f28482ab4b16e42db85bb1ab21f948665221a4422b162dc85bb158948864bc9221219947468e883e4a443121c3ea93dca0db48841f24d1d90164f72562cad9094234424fcc80b2b4925e657185b912f22054572497995c657cc24383ff0be216e42da85bb20462b940e28ac50d32570480d848312f2128468889f91a3925e62da95c107fe16e42dd897915b2347628a840720da1fba67dd54f0fdd2b162de85b919f612845624ae59a3a2b9424f8ab89a3b12842568d1cabe7121c0e19023102a57cc2dc849f095a2ae2af9c5b91a3a12845724ae38b6e16e457184a11a3557c60e58562a47311f423f87df2471491e2ad855d0fbe491a8dbc167236d25ee4bd84a113f934be2de85bb1a5d503e405940eabdf2b3c2538d40aa03345c68c86f91a09503e2cb9501281d50cea19847c9a731e143c485fe9a5f34bc69c86f91a7557b62dd85b71a26128456d55eb95c21be456f55e99a36127c6b455e78fca11d429255e38c4a1cec2ff466389e237722c7c5bd0b7201e43318432885b10b4af1858eab472044ad145f18be237c2af2c4fb21ed4cd627d8d888b1f16e42db858ea61316e42dd86d5098517c62f88837883e37922f8c5eb1bd617c422a8451088e36146ee8dcf01024bd46eb883711d224ec9848421296235ea984c19b033e362c99a8dc2906f1b542dc85bb106d17c62f8917d882e372233fc23b040d17c66cb867f1bae17c46c584ef261213122f8c67f1bae17c4483c4211af517c636a8deb1b2e35d42f885ef0b7216d42dd93c100aa00fc8be8d85120e00b406880df099623b4468842d1b9e11dc81c4907a78235d42da80b1120d4b5e040802ca2fb1b542dc85bb2096218c474883789d2130a33fcdeb1b2e35d42f885ef0c0216d42108d7b2782015433f8d8b007e038c01680710162241c6c2803920964b5c43588671b9e20dc494808b0132369c2569044920f01f481c467f9b2e250c6f584f50b7216dc435867f120e163c6ee46ff80fe00b233fcd97007637ac27a85eb0c02218c4348867117e24b4494842d1b9e4bd46c286ff0f2a370c33f92cf0ea23ffc6dd80d705f236d233fcdeb0c02179433f86b11b551bfe37f85e522f9163e3c9858e885b16f42dc865f0859096612c93ae898b16e42dd80d90989578e45f8902abc3038c01655df8e6e4332173c6dd05cd577640683ecabb7152c27084dd0e76483a8d9c585074646caaecc81121fd575e40085c8abab1e54304867ca0d3079c83455d387b21ce43f755d18e4a1f9419395cf841e0b0aae6c2d310063e329afc08b26bd571e02f95c6ab9707c42e955c98c92190c2ff4fed9fda08e2a06ce0d281a3baaae3c6330821571639f8522ab8717cc2f58656a48305448ec924125654b3e30692cea4bb054492e91d8ab7b1b34ade8440ab831bac37387eeab7f1cec3f786eb0a4956f60579014ab7708f49b555b999ee100c68255b7a6ca189ca56805f204d56d63148236ab671b8436f87eeab6309b488c518785a6078c24a9186822b041c08a912cab5f) (q (ReplayFast.packedGroup 6 0x20de1a99196906b1c4c4d947cb9682343c2c28d088f8f20d407d45e18b86171426b45dd8946575a264c0d909de1b5426445db8bc217742ed821b84360a0a2f0c2090f36218c2f0887b05051e6e6ea82088e2b205c3624705a7ce02dcae346ad8152216233fc7150e0a17fa2f8c3db0d461fba1e5c30b0795179e1b188728b6b0c0481f44d78c4e10320b0c16502c1135601e92d68183030448341d7810a11020dcc1e9028906de921879c818328dc0eb938f01821f5457181b9036e13548e3880f10121c8a0ebc1b90182202c40881b709aa135c2ca81d689af121cae541d7946e1c8a0dcc1b701821f5424381b90686075c2da8ac4887309bc32c41d783720d0c2dc85bb0b6e35640eb84d7190240fc658903283af16dc2dc84870182075c0dc8a37146228cc2dd8d5906861d1c3eb87d509aa04a490790cd080e102427e84d10c3e051c0a488372b86070c036901b087200b226bc5b70b72075c0dc83470f36338a0dcc5e703ae03042dc85b70cfe06e46b6880d1012338c26b8d688373075c356894f1176251c44c85e701821f4c2dc81b3037216dc3cd8ce30be253823cdc0c10b7216dc40b95e88cff075c35685e70182135437987c70b7206e43e085b72bd2202440b8d6d0cfe338a356c4d50de61f2c3e0841f0ea919fe3e989471292226449e879b0be30e6c1d1839f16c632b44bf947305be0c9464045e7958a030440a81d70e8e28dc8be8837080e194226bc4d50de61f2c0d987c10d5a1ac499641d7836e030424385e709ae075a2f3c0c10b7216dc6b5880f2bd1135e1a184d70faa16d609481f12b96051caf290cc89af16e42dd85b71ab220446ad41d783ae03043ed87d70fa613542dc85b50b6e35ac816875f083e36fa0ebc0c10b72204440a89791add06de0db81d7158911d63ce91cf29c106de26a86e301821f4c3ea85bb0b6e06dc2af939d039211d426b85e70a4234fc5af85891bb9179e26b80c10fa6135437181b70abe07243ea85bb0b6e148468944d78182121c3e984d50dc606dc2af81bf0ba511d638684d4836f135438680c109aa1eac3e381b30f8216ec2db81d7036e16cc23a8d611a7e1bcc40788171abe336c9df8ca92736257445d94e1068e22ac63e4479a39e0f9a23ac5bb0b6e35745728d60836f075c06084d50f5615940db87c10b76121c40a88190b3211d4936949d08f2135c66e8d1516c22b741d185cf812e0ab226bc4d50de61f1c0d987c10b76289c5a18cbd07460f9c8e790ce88f32b846b284a71a3111d606084d50b9e075c37185f50fb61f5c3e985b5090e488480d854f2b1a07620ebc0c109aa1b8c3ea90cc818313542438a47180a030437186df03ae11d494b852088eb135437185b52b4a17c20ebc4d501821b8c60285b5090e17c423a95f2818328dc2438c05018211e452385b50b6e25ec0eb447987fe0ff41fd943283af4b6c69d84d71a7217fc21a901b03ae37ec3f740c188f2301452380c109aa16e42da85b7090e28cc6a28a3109f257cc2038837146e4b6c2ff85e70fba1fa439b902b2b1d179e29081d103a6406c33487ee88f3291c2dc85b7090e19fc6028a47018213542db848708f2491c91c86e3099a145450b85e71ac6406a2f3c4d50d3a2804aa04479980a291c06085b70bce072c23c8d630fba157c2668d2e8bcf10d46028a4709aa16dc24389f90bce1b844bd83fd09aa28042ff45e7948e03042db85e71a5f34bc68445e7980a1354266855f0392579c5008c051a5e179a602ca472bd91b0e1e181a483eb4ad401d93468183121c9ee81f50b7616dc9a281f50b7616dc3618d6109aa121c060860f217a3574572ca271a2503060fa85bb0b6e344c26a84e50d8603043a387230aca16cc2dc85b70b7607d46ac84d50dc61b849a786df0d8635846ba8ae50d323574513c6791bd51b0e2dc85b70b7607d46ac84e509aa16d4243878126c24fe42cf8d130d86289c80d847d03ae4884ad990df266e41da513c5bb0b6e4d845138a2918091b0e26a86c30c1e5002361c5b90b6e16ec0fa8d59086a13549b08d130f02289c514870b180a17fc2db85bb0b6a121c6ba93a50d8635742538adaa7f316e42db85bb1ab21e043db53618b6e16ec26a87af268b34bc6894dc582ce1e341cb437386e60fb2060ca470b7607d42db934516be4d8426a871306da35842c580c11b8a0e8c1f68cda9b8b07d452393610b6e16ec9a28b5f09aa1c4c6b0858b018213942d98dc4818316ec2db84d50e26358437987c7036e06cc3e0839b0f3a256c4ae8855117605ec06083b919b503062dd85b723d2030456d5345948e16dc0fa85bb26c2289c51484d50e261c5c383836725b6336c9a283c31b854e6e3ce85871a254d162dd85b7144e28a42dc8d59073632a49bb828f255a4172571d17d2bea20da23dc62725e507d623d8ae303ea070c9fc447b83ea070c243902303ea075c2da84d508f656cc2db84871ac637ec23e83fd12f628dc26b532d87d246369a287549bf71f7428a92209ac7075c0e885b5090e1fbc6b183fb080e13542db848712f634e430786c3271d358e292855308f911ee0fa81d10fca11ec2914d2f9bba11446f54ae58b6a1fbc2a68ddc93fb183c39149f98d42101c2414979893e347a4b8c6e3219907d60fa85b9090e40ac572467f9a36127c8158d6883eb07d46f545f1ab661b8c4b841f592f2) (ReplayFast.packedGroup 6 0x3dac22a8f65089e3d8c0188f01110601a47b0846926ca006c21f4321810a11b421f406989663c0422b8f6908aa3d941ea8db7089e3d8c26185cb11060c840348f670a164d7c78b88c9087a17cc2f585db083638d2464c04d0c42117c2028ef9119124d66d48f20910711547b284571ed2113c7b185471ece220c22f84691ec21884026850b080a2324436904b1da5220e2278f63011e208e366829a89673c0422a8f6507aa36dc22b8f69089e3d8c411853b0a8e15347b384b3110640b47b786d509d212d422f84691ec21884026850b261a1012441c4571ed2113c7b18f011046151c7b3854d098624d422a8f651b12117c234846d1ec21884026850b080a2324441886d20de196411d93b11da541be78084571ed2113c7b190271e4236a478b9317072e0ecc1da85b29b13115425a8f6489671afc23584b2906317d42f686509047113c7b1935f1e2e3c8476982a5216d01a6ae08d8880633dac26184551eca0f546db84571ed2113c7b181ff0c5200c47b385471b120c842f695c10dce1b042e5865120de16a2018cf6b1046130c0348831006214248c290318a163d827f2c54d2ab924d62a781850b5520c62278f6308ae3da46db83d508aa3d9431484c3106240c47f28934a0633f9432b483190623f962748de89063023c2278f6308aa3d94741826d0c5207fc26183fd08ae3da441886511fca1f7433490851a7217fc2d486e125413f961ea8db7205a37ba741d3c7053520c62278f631b6e0f5422a8f650c5207fc1fe86c10d7e20c42ff95b31bdf13a47b74831889e3d8c047866d053501a67b5862903fe130c2278f6307fa0f546db85e50bbe1b3c36a8def1ede17fc33286691da640b432b86510e4608ec354879125c64ec2018ce3500623a0c11d8ed31e42552c05e886310d623a441884c7001601a2741c62908aa3d941ea8db708ae3da42278f631d06446449ac6550d821afc49a86690cda574c67dc237202e015c80a49358d7e1b0431481ff07fa4ab42ff8cfb0fde1e1449a84b10b513a0e7418e34898711547b284571ed2113c7b184e509fe13ec7b78f670c121b547f28e350d063d842858f2109863c04411c26f00a600fc03744c38c420fe42278f630986117c36690a51e2d130e2278f630c42013420288c9118a220c4118da909863c5c29d935e8bb7113c7b184551eca1a0c7b083d51b6e1b3449a8f171e42176c32b86550d821afc3f795d3215a1cdc8a58f5f1e020afc12282a516fd176e039823b04de3c04769804d054a00e42ed4fe588ae3da427d8f6709fe3dbc36a84e508aa3d942278f6308363d8497b84690c4e3c5c9b295c7081a006c7808509087e14ec26188f31df33c844418da89d0711547b2844f1ec64364712c41b1ec1385e36a92ce9bf711a4208409381b20fe401b81f7128640c404988629bf3151c2704def9ed637a63078f6e9bc71ce4ad34ddb8afe41526ead173019137361b783ea938316346e3884f13820a626e3c151074205ea6e0c57924c136fe0f0856d2bae489c2a14cfb900e1afc67d4db9802600f48cd4db39b6629a416c8bb69b670b5416b8ab09b530a949d44da58bf613826cac5c323fd360e2fa85ed0cad0df62c291e302a20df494c4d798dd20bda6bac4290ef605548de8d4511fa06c447184649adf0eb414b4d698a0e4e9c2824d65875a4e8a067c03f2bc1032606481b1019d358e0e483969abb1fe40a985790559356e05595629ab315a42148d458b92489c2a24d3b90260dc487e437390260dca697c81707d932b63c39466824312940904ca9877e5772640c2d7042202a4347896723860332602c23f048238925b0ce171df12b96389876a95c71ce43b64ac58c76099a229c45308a23a0a173c0db05cd1b6606d86d905cd291e3038206946f3f4c22a8fbe9463191c32685fe944f1f741cb4a1781c61482500d35f053927e668285311a1926ce2f98fe492ff495c9f3833e92f70f6c40a869b0fdd257e39c833c92bb0bb419c4907a4220682448d1170d890f566d48d9f120e25746bc824711220f5403b8299060a25fa483c89112be36cc6d483d5120e36946f48d9f07ae1fb43ed83d907b6378c36286af18122fec1bc83191b8236e4182807692bb25ec4bf827112b925fe6f48d950c160f5414c889100ee257c6d98da50cc236a44838d9f1b720c641038863061621ec4468def050600346d8495d87aa0a64448807712be36cc6d489071b3e0f641ed8b7306320c146dc489187aa451a341c46927810f566ca8da90d06360c44880bd1af225ec1ea83db07ae4c5c6e68de9089e197c6cf93b112ba218c357886f117e378c9b5842f1b8e117c9e04891912225ee6d48d9f047a36521eac3db07ae4c5c6e68de90d06360c2278da91b3e0f641ea897b058e084462f497b87b60f5c98b8dcd1bd21a0c6c1844f0cbe36a444882d11b2a25763059059276122463418d8307b60f5c98b8dcd1bd236549d88039278a21aa341cde907b60f5c98b8dcd0cbe023c14a807f1b82365403b804112ba22446d48d9f047a37a4305820710ce24a41eb83d5264e1a0c16787910f2e376c0cd94d512f30e84643495d9b52367c6ca823d052a37046f4860b040e219c49483db07ae4c5c6e6865f12ba37e4341495d811e37a403b804100fe0f6c1eb93171b9a224622588911bb5241e6cf82a51b4921ce75884eb1f91))))) (q (q (q (ReplayFast.packedGroup 6 0x12cca0081f10a662aaa259c2d705aa3d8c8c2887f0266552c6dc95c7229e500429084bf03e207a45558a43154a12a4143926515222aa40a884b2a8033d8c8c2887f0266552c2908db92b8e453c38281ff07b64e5c02a83fb20df076404380cf06a6051a6dcd5811b723c244b14db9a7ce56046dc8f62a04b41bc60782c9154136e602a806f007a36e4ae194009b730f546dc862725e604a4a19805500de00fc01e8015272e0fec6df86492bbe203cafc95c109c2051c812829a9b730f5402a806f0c4e4f0401e801305420a6c1c593690bd636e2ac0c05500de00fc01e8013272e56046df9135170a203ca1982a105360e2c3f781c503a642d2ac0d581170e299c1668f091769563640b941eab07570427053e5a7ca2962ac0cf092b0214e4ac18a62ab033c245c2958107f607c440a955d0bd217d43138890ab0f20548ae558397060b345d8555da43a4ed2aa5c62f0e864bcaa80ccc129fb14e466254d58a722f0aa60c39f256d51ae043829aa8cf04a496254658a7230ea6dcc3ad1b713b0639685ae9b7f18bc39b92f2871719ac1c582929b5336a47608dbea87316042bd8bd4a8671a64a9454019b724fe61d682a0a7e70bdc18653e5974e0b345bc53c7a95e50e29e2c6a9214a0b6452c53a9976a2e8c1cf8bf0a73b2bc41698cf29adf0a1c6b7539b85aa2a929bdcae926c30b4c6754de99bd22afa9a7c8070ed920b63fb858510594d1e38b8610a61b4944a5a930ca68b0b54996c2d31579429655090a5174d4c9e52582cd16314c561e18312a61b1b3415f52d785160a62096c12d11014a5e37184e08e1f519477686031dd51c0e381870f0bfd49861dc82a08d67498435993e4a4c33efc3588fd2a4bf040c0a35247a48e560a925c1e92b0e051a923d24705ae0b54557524795de0b4c67852398386051a7cfcad324722f42751cea309ea3e7a921d2510d9948e61698cd4a44f0b5c16c8baaa4432e1c1688a66a3ff04b429051cf9f0213a47c451c39d6613c4756519ba9fa2af237fc20100aa0fec01e86fe80130a94330937b00120a0a51bca371d0145f675784f51fa943f62a385ae9e130d9478450d9a1b20b241638aa4a1b3304c1698a74a17b16cc2d7904b8a8e141204cc07501313d8e7b18ebd04923baa7b1c255047a3c3a034c5fb00d1258e4b1904b1ec5429616b8cc2a0df0b4c1638a70a0970b241638aac9ec729f41698c1a9e130ee41f54ef985da40fa76ed24b06193a0e1dd90d69bd32aec29a8ab491930fec0ff8633119221fa6dfcda91d76092476d4da984aa3c226c4cedb0e9e3b725a8c69b009524d652b834714a52356150807f053105b60b680d501f91b2e3ea87e50d95034e06992e891934fcc2ff48c7a62a23544ac488390221cdc3b648818e6e148243ec77702a636fa2edc1e10ada1722277c629012512ce3bd8dbe87f3129c92f4093824e4faa034c28b213d00c679080931e0200c4034890b1da501a601884551eca113c7b1886310f636a478b92f700d1024e018844f1ec611540498f6481f307640a0833c81270cdc034c4191ec100c62278f6308aa3d940348f01066e3d8422b8f691ed600c41fc86291d3e023c79080f90126006c04582351d064052049c0930965130e334854d088512ce7b580311d3e01a4780844f1ec611547b283371ec23c8407c8629046a08dc261876281f300dc11d826f1c6a3b4c02480f8866f11a4ae340939e4201a478080311d3e00dc02280531c6a024c11d80f91da5024e2ed80691e02017c7b08045089e3d8c22b8f6908aa3d947b5803107f218a40ff8e9f07fa0f546db82330ec6151c2a6854f09663d9c2358435066e12f436087ef104a195c6f48ed309de024a412c64925591d8e9af914f087d176e0348f0100be016c029844f1ec6115c7b484551eca3dac01883f90c520ff41ea94c1098610fc22185eb0cd2570c9b4895e8987113c7b184571ed211547b28f6b006201a478083f90c523a7c1ea8db70a8e15342a78e6b1ece12cc23584691ec20cdc25e86c12ba6195c6f48ed309de3ffa19bc62907aa36dc2e585cd0fde076419b841b27d609bc71a44b38a9e153431486cd296a12dc25a90150d8217347f687ef066e07621fcce9f03a2015c236832126ca151c7b08f67096a16542cc851f0a1613ac5a88097159d01a60188e9f006e11547b284571ed2113c7b181f900d20214236832108821b342a385f31e2e39ac7b394ad00e60fe47b0804d104a220449a406980d23d8402684b309863c5c2278f6308ae3da4336808b274e3d9c22f86211e423b4c11e93b110c6207c2858404898711547b2844f1ec612cc235845f00d23d84026862107ea07e40188e9f006e3dac1ea8db708ae3da403985db0d823c846d48881118e209420280d11cd614242a384c28bb701cc22a8f65089e3d8c259846b08be01a47b0804d0c420fd40fc80311d3e00dc7b583d51b6e115c7b48f211b520a94440887d118e2094438840501a239ac9b585090a8e08ec12284e30cb23d7c3b195c08987570427144b388aa3d940348f61096e113c7b186cd1e2e01cc02683f503f200c474f80371ed611547b283d51b6e115c7b486bf1e4236a4152888110fa20944388e6b26d6151c11d8245087a55747af90ad2b8501a67b584551eca0f546db84571ed2113c7b1846926ca006c02e843f0a9e07642e68d888063) (ReplayFast.packedGroup 6 0x27648db89c9015616f4a8292bf231e475e20189d6a34f203c898518f8e4a51428a5c3ff07fa05fc4ec91b7139217047ec856512de079451089d313a2123c61a80ab07b6202480187810b3626243f7856313aa025c0a881bf0392452c4f487fd201a420403180f10289452e39b852713ad41fe7ec856512de079451089d313a2123c055914b08b228844e885c707fa023c83f514b91b2237446f8913271611920bfca2113a2171c1fe817f20ff12d483b417f92de07942e38a2113a627442478c35004e0064050817f096a1dba7ecc5c71442274c25a8fd882ff15a451089d30fe21f4c2e48a41121a05fc4e44fd992de2744247802700320ff47ec89d912ea262405094209b730bac1874d75850e0a5a61ac9e312de28844e9868d0936274461a89dd0972200483f8db91442274c1ff9003242a27644e485691ae941fe4b789d10936009c00c89890142025c73d4c3593a225bc4e989e3093612dc61a8db993d619e47e04c3593a225bc013801907fa463ca0789890142276404b8c349b3b16644ba4d5993ba271e4e3853913d1271e29689c713ad28e61d092b694431a941fd83fd016e12120f5c44d133a07aa4e3c73728a126c61fd83ff269526761ff85330a6e14a451c95df1451175e34c847c889b0fecac3844d255e265a226c815004e00641fd83fd03e2175c25889910142264c2018e771f4e11347d1497582ba494a20ecfcd1c8e10747d341eb932a55f4774815d142a056c4e581cb029e267450c81eb13aa25d440281e70ef626c450784991ab227d24d8c3fb07fa121435286991362287c41589f483d707ac77481cb133a28640ae8a1507f60ff44e3847f141e3f644fa49c7943e3ba40e58975133a28640ad89cb02ba28541fd83fd13ea12e44158d9c933b3ba4047815b1396072c0df83fb12ea430c4ea914b090e41fc95795891426288408f87ff138e26741cf9171144526766dc91ad234e4af44d882d3143e409c10f899ca29736e41fd83fd231e475c23f8a23143e283c1cf9562a0ff053c0f1815b13960f3c0e58db902ba28542dc808f10b20b64ac38a1e9b730fec1fe80a9015636e27f5c0b71fd53ba60f4810b034936e65078d9d9fd626c24efc5e90bea190c448495782ae041c0d24721894619e48ab470590fe4942358c53914c51a469f8831488a34eec77644458e0a40521beccd305a62b4207cc44501f21c846dc89df10fe1ac41be95c70d2201540378359007a255c6ff8469206a0d4ca9f932d04a21144776495792ae11a490d8cc705a62b024abc4810962255a222c0f90e420df46dc89df10fe571c358869100aa111419b84b100de00f46ff835912af20b44ab8539157d255e16994fc86b307bc40b835920fd111607c87211b720df44ef870522a20a2c43f86b128661114ae3869100aa1b2480d89570d8e205488c860f00de00f401f84431b3a0d4c6b4914b1dd209447c1532daa7e0944774514ba4b6452ca9f85810b0e0d2c669514b8f2220b42be87ca9b3b07a4a1e482d95760b4c66044b38b162d1a07ccdb906fa277c382887f2a96571ca1991a50d620f6c02a806f007a0a8407c86c92036486c40a84b311de153c99644b3826607a445040f980aa01bc01e82a10e0a454414586b110fe04ccaa59433234a571c34883db272e12c44169131101236740ec80f9028212ca6cec18b114120b66c186c1105a1fba390cdb906fa277c3829151051621fcaa586b1286604cc8d295c70d220f6c9cb80550e421b243f78337096201bc01e91310542360c6ce8dff105b1ea4416878e9b3b53545df472180aa36e41be94332576277c38286b110fe552c8a8806f0c663674145861f088a571c390803f0d82183c6b4901a9b3b36e41be86b1102a1a445e3c9e117d214dc5e749e18a7214cc5e949df86fa36e492893c122622054a1549a18a7214cc66b499fa88233b2464d1d924124ffa416c5490a411ac68c2925124491a4602a806f007e50cc1ed9397101e577cae0869103864f12348d2bb07f6409c8a8863310fe0a2c1b095c9280217fa222c0132ac10df66dc84452782453c928914b0c4e4bcc32c8355207e0bb437f82df284a09fc15094e729d60e6c1dc95ad0d220df46d986b114aa28f453184a911491ac616c8b9915f62ec425588a486fb26844cf8a6517422f9c583837d17dd1a468a7827f0d624e749bd914f04fe1a441698a4b15364e3c4524691955a277c4f08c9316720df6348837c8d630b5416b8db31522290c555882d0d622292222cdb900aa1114928914f0c6621fc049954b06a646c4037803d09670a2c46493e3054111166dc84b3272e015491284112b8e4e443178d9d057e072c0e180af1e120f6c8ad803f007a0a1c9e285f30252051c1a18bc724ca11142f894eb1239111622294eb10360a841e5909d0b9656025e3d2472b1e18e429b8bc717564e1452e558f8a6e3e7aac0d07720dd4f1609490b4a65b0054009818b02d141be9e28bc09b3b49449c882c2914322842d944b39ec6461443f813300aa01bc259803f03de3672259d06f09663d8c8c2887f0266552c2908db92b8e453c31981ff00aa01bc7cf8013007a0a2c932861f0c2213e42218dff265a4292837cf63230a21fc099954b0a4236e4ae3914f0c661c140ff83db272e01541fd906f028246c4145944f280214dc92354018e2e1daa259c2d505ae)) (q (ReplayFast.packedGroup 6 0x142c7d54993941e168c4c949f787fe39f24ccc9990b4628524bbc9b107fa0ffc70b8a131cd228a44bb89971b3a28944fb8a2b1fb228442148fb109d6042c7534a2ba2e228bc4fb83ff1b5228aa4bbce171426223c16f8537145a399c4bb89f7012e0ffc6b18e751cfa0c2c2758e569cd3385c2998a129ccf0e6c1b980ad074628bc389836d061d385e1508e17131228b4a5d8a2f0fe60e6c2b283fd07fe168c2ca899713ee28943bb815312ee077404b81b70de61d4428283051fe9385e1cd856507fa0ffc3d785a70b42166c2828997145228944fb80f103c2054c7db911f100a0ef405649d987ba1d1c4ec4defa42628b250ac529142936a633c8fac93130ffc38c89889ac70ffc6acce7d09d23a12447c88f054130d64ce8a1293d73ec42858fa293d3201c3c187b293c74be4abf49dd879a48ac45c91e893b302b41b98a2c93af025c93444638b7206f442d891f11f2118a4ead0c30159274e21490ca93a31ce43b449a983be054c0bc49958eee1fe43ce488f911e265408989a8939700e470b49c38ea23fd24d4c2ff1362284c1fd83ff20623d9a4cac9a9111e0e6c88789c306220d0c1e183c5075a0ee44ca8a23139602b40ef89611393482494c49c3a21e223c1e282f90bfa00ac1fe83ff13860fec1ff9281024e284c0a381f1138f14b450c49c385ee46dc1d785b09353223c185830706020ffc4d489c30a163b4c7378e9f1ebe00e47358c83108e23a426385df25b2094479049c387f63d824d4c3ff1ecd223e1ff888f20f20bfc1ff8def1ecd223e1ff830b06023a7c2758f6690e3073c3f7421d86320b9c447887104392626089850492df16ec2dc84ca92db05f40ee9140801f003c46b843283ef07dc305865f251a411a42cc3ff0e57044c281424f8e5612bc127482b806a18843cd46bd90260fb219dc2eb06760ce43ee8d628b4b1f743e9876888c3201ca3c424d877234ba10ec621043907ae3ee87b282ff36a412640ad815a27ac4e389dd02fe009c00c9171014105fe4b780ad13d620ac4ee817f1d121694230417f815a27ac41589dd02fe276401081eb12da0ff41ff86bd1cc614f473346bd9056277435e802103d625b473446bd815a27ac0bf89d90b7200840f5896d13c626a44b780a907a615942d285a113a226244ea84a703ba054c0658859107620f435e909311ee21444eb90c102f6400408f827f07362724a5989c2905707ac4f1896f004226a4744856524d225bc05689eb07fe20ac4ec900308c120ae4b789d30a7600844d481eb13c625bc2b290bb121a424c860827f0b8e02b44f589d10b5620ac8ce89c893a702b44f585a708c3274404b898883d735640f580ad13d63f6423089d283d73a2405689eb12de009c00c80a1079207ac4ea85a713371c7c3dc41eb815a27ac1e4816b133613940f5499b933627a405689eb0b4a14d44ee499b815a27ac01089a907fe555c389819b271a1bb44cd82c9224d14360ce850488c714342a140ad9ab202b44c48d9d13b2274461a8fd913a610a42314c35815a262461a85a313a2278c33c89d5015a26241ff8fad821621ca61ac9d1015a2624ac389e30cf202b44c48d9d13b215d47e746bd823630d2056c0ad13ba07843fb89d10b1a05ac3c8802700320ff41ff896f014212946ff85c90b5e243c8db88511c9e2722056c9d102d6009c00c83fd1f5a278c05680a120ed02b601089a91fb2274c05689d10b1a05ac013801907f60ff41ff848712de02840ee80970d7a10a44ec91b71392393c4298e772016106c0634fd987f60ff434c84b108f93eb601089a90cb625ba231c9d307f60ff41ff846282ff165c0bf4e8987fa37fc4e843bb87760d9486b4e79866208da010cf09004135d60478dc6986b0fec1ff851e94830ffc08b8502889b210c066417f87fa0ffc9b1402180421a6c61a40219442274c4b783fd07fe27440bf89c9236e276421480210d7a025c4c483b31ae9008651089d3186a00844ee817f139211344e883ff07fa46dc4ec8429004e00641fd80a1234a168c52081d113aa1f7429289d709823ec235ec3fd1cf111364e88fad004e0064ac380a082ff00844ee8c3502fe1af44f58e8908993eb61fe8dfe9d1320544e8896f004e00640b580970142505c81489d48d7b05fc01089dd12de28844e989d1186a009c00c83fd0ef2561c4c480a103ba025c2c683a11c9e3a244278429113e1af492989d882ff00844ee896f1442274c4e883fb07fa0ffc23089eb02fe07744c48d9d13b210a4231cfa308064d2c4eb446192de2744013801907fa16942cb89890142276404b84291cf105fe2b283cf1442274c24780ab0b7a0fec1fe83ff0ef205fc4c4809702a20e849208e4f04fe213c429889f11ee20a480591bd0236031c4ec86bd057e158c3ee852513ae047c4e1821f00ce266a0bfc565079e28844e9848f015616f41fd83ff1b3a276421491bd02aa23f4480884d11c6046c231851f23ad00864b78a2113a6274424785fd0bde0fec1fe83ff03ca3f642b2817f13b246dc4e4907f229627ac3fb85c9121e21448c78461004227a472789890b3a275439186f91f59393e04b8dc6804341fc51089d3231e11842e3896f13a2123c61a802100320fec90a864f096a266c03780671c9d48568d38c34a31f3f642b2896f1442274c4e8848f03ca452c4f587f70b9224341ff83fd02fe) (q (ReplayFast.packedGroup 6 0x45ae1a9916aa49f0f144cd524b83d2042c0a2523f868e5382917c3b1051e4d242ff46bd8b3a1af2915c09f013a4022871d40521c5489e0a9913f27fa4ffa89cd3e70902571a6a2c15303c23512005c4af03ca44e2000c001001603ea90bc5f90c52189c030802ca42b19245028d3902d1484e3c087b2a42313ec872520b8bfe25a432852098b2a17540e092648e4316043905153a2a62cb28f6c3c90351475e31481ff0c1e1d7481695b30cd617fa8e6c62b2b21006600c924a8e07006438149df8032277a8ddc01924a9248600c8920904b00644124069803201a2067c019019d28c600c8a308cff006433f44d58032135269cc0191a7146be00c95e291230064448416180320582483c019120d467600c9584a31f00649085187803255328b2c0192a9d453600c92ac822b006408a514b803246ea8a2c0192b9144b600c95229d0f006474350a9803242a2894c01922c9448600c93d2a23f0064a92511b8032532a88bc0192909443e00c949aa1e7006496d50d7803248fa865c0192561430600c9286a15f00648e641058032041272fc0191cbd429600c922ea13f006489450958032445a842c019213d1eee00c87baa0ff0064857506f80324212803c019200d401600c9004a0130064804402d803200b22ffc0190bfd40c6375854909c540a601d92f0a01b00ec801c6d7259d3c2e2278f0a9fc70744085814690e307344384eb98bda3ae273ec1e31cf9266616c899893ef13c44fb49d38aea274a7ecc7f929810fee34783fa9f9300f49734d5d87463572602c23d18090ad63c082b49f8b0b648a24fb783c657327d8c0ab230d3eb6059945884b3181c12c4fab83c656724bdc5bf12f52576095895c9ba70ec4a5940c18182374a7cfc019004a44b265bc62b196d276e1d089da9f03078488f4f5f83ca403275cc5f529253aae2c495089d13055c90b4e858e66518a737c64f287d092e4cb8eb91d8a092c70440319eda00c47374e8383c620ec8059093116e259c3df8e7d859a0fa2734c80b23d9399e74e90950565385e01a93069bdf20549ee4da9821646a26cec81520bd1af60ae81e9270d000e36e800325f50dc61b886bc9ac704a4aa14c3585b255e25c2c3c71dd12d86055929a948316148b6499983c6200c4cc4a33869618ec4ce402594660094a5e4a33878628b2517c58322d928b610082989457044c1884a29840608041d8911a944b3e042758ea094471ffc94d47a39022576427c87648f431e8c3de87a0944318a413790f286c70d8c7414a1f8336286604091a8942b4614509d54b232d284612192c2941f1cd431a4a0d8ff24dfc1f14a0b814246a401e92a8940b00643c3878b2b9127ee4fd8e41082e39124fdc41b08423e924fbc4e91f89139e27884e71f9527d6258882e93db07840ef81dd155527ae0f08583094a025c80649d98b0a1e7a4eac963170915762b1855d0f0216ca4e3c01903a202c405a814b019e051a4e2cf9f1363489c9cd8a5c935f42949a2906e933b200c9c14999a35e56724c4c68f1311265e6028b6093270b348a64989841e0aca172c3cd02a60b924bbc783076a442a4bac7dd0f69223e7eb8fb9089e3a1242cc3c506291cae34c86c48bfb202c81445ef96a21b122adc8e912764cc2260c3ad05d60c321ffc2d724150ff610f9414875f0da4a8840ad875e493a015c3a12241009e1d0815101e205e200cc9b1015a26240158019015a576450c8529004d02b6013899d00322162015c52d004f00641ff80270e56284a013c027132e00642fe85ef07fa0ffc2728533145207cc0f885d5015a56243f887d31016077c516855b145e1c8c51283a30b161be47f19430804f00641ff8975004e00ac94e84c1144a284c5148567021617de75684eb1f8913060858019253a25d41ff85f70a4e28cc2608eab09e63f122fbc02700324a744e3402ba4e6009e00c8a408043139c7554019936200ac29680191362223a00cc021003217dc4c94019804e00644bb4993936227dc01545f7936200ac29485f71fb200840138019014205ac6ce8999132610a44f5499d8a6255b22fbc021004e00642fb89778b4602822fbc021004e006405089b1005614a42fb9171136200ac50f8a230cf2283a2fbc5f7136200ac294898913e917de50589b10a6200ae0159503004100ae2fb8021033e00ac05689d9297517de010819f13aa00ae010808f0aca25dc0158113131216842ca910f0b4628b45178a250de6265c3ff81530eee077c1d181b6805737bc509897703e216fc010808f0bfa00ac2fb801906da56b4a81819f03360624515807725560c340a382f703a2456c3279011234a511a4c8c3c50f6525dea5c8a2d131230d24b9c1e9034223d60e48146909b1fe494d4021909a25dc0108509111f52ec4ce89891431213629689768a27107c7d44463880646e21fdc803059e1aea010c977111e0fec29480210b4227d2010c2df0a6215944fb85a30b2a264450589fb141a44ac41789c5090e25cc08f83d10eee054c0ee802113da28847ec89af140a1a3c05487f508c500860ee872f023e0f443bb81530a5216ec05584032456213441488b912b623d4473884f0a2646e423380db0dba26bc3df802107464ffc4ca89a9214e05ec01b92de93ef14a44fa43fb92ee0fec50789eb089e27dc2858e7693d70fec1fe83ff13d5283e1fd83ff1f92) (ReplayFast.packedGroup 6 0x17428d4fa1810602e27bccf790ea61d447d04e5183d206823f6c7db0fda1b120d6c1ad1ca1536e80886ec9ef33de43a78f76a9ab1b3483b54cba97a1f749a74115945a072c0e18115034139e63188e78a98328b440491290d8952f638994bb900e1eca8c7c237231e401c0ec54b9803a4672a59c1cb03860692a57c19503120762a4dcddf0dd20c4aa49c1e911dd31f61ed82b90c5219448a68c7ca90b09ac8ca5479828204e40ec547186a24c02a31cd87047151668c781d8a8a3038401654418a5a2eb20dbc1530eee06daa1ec1cb03a203baa1dc3d705e237b40165043a00a410aa18c06b03d2463c0d24d819b024ad2a16c7d50fca1b22a10c12301dd505e7f485312939505653d82c71555503e804851ea7e319b49ab4099807202629f6c67f0acd021604480851b5d4f8e32c93cfa26a27525bfc2cd16fd48568cb8de30c4a195a00fc01d003e006c32192148aaf155c43853c7aa760fa29d2ce831f614d5669c8560a45b0b241698c149ce7197c1fb86090daa414c8244a0587ae28143f747c7806e1f1c9aa4e5d9cba08fc739416385f20a820afc16302be00b228dc51b2459475e0208135027637b48eb80a1030236329c3cf3718663cfa095c12b01dd4dce34782d116593a0e1a282111d0547060e191c0a6c70f6409381d8a58b203c3279130a5170dd440881f10e72049c6f1951b0ed949fe081810f1f3d49f68d79284a41710d43c495f1090947e61a991f0a3af00946f68041215e02828e6c59524ca1f542ea51bf901646fa8adc5150a92152c88dc7ef013655123ecc58b0fb12e565ca834b27d9444e0f890ef8252051a856cf9f0589429602d805703b1424627c95708c5b445419f84de888b18b422293e6a0ff021c0ec506d86d61daa831c0ab0d1a0ffa81dc375029133f61a8911a8dc30ae4a6346df8e4633f436f86e10d7e1b043f74cfdaade1c8a04dc09b19f940e604d91d6a05b026c8e64fff81364d8a7f6c09b24153aae04d93c69beb026cac14019813600626bcc09b1af117c604d85f0965f026c5974df3813656fa6f6c09b295d379e04d95c09bbf026cad94dd98136564a6e5c09b1fd936f604d915a9b6f026cae94daf813640e26d6c09b27491ba604d86e89b47026c93f4d99813642926c7c09b23f1363604d91128577026c15d4969813625a26c3c09b21dd35f604d90908f77026c3dd4d43813642b263ec09b20fd2d3e04d902c9477026c83148d3813640ea06ec09b01b91fbe04d87ee83b3026c0ec47e786864a2c9d593728fb31fcca1d45e182a21de40db45c583be0e7483691228b8707a49cc81468b830b1c1648aa68b7f026cae093ce8acf45343b4450b813633f4208442ba4fa3aaa1a0c05304de464a0eac34b19b5071e1d190688137026c0e3836d270e379c2f0809b038e0d4c5108da30b8a170c9128dcb1b5a36620e3c1d5038e4b12140c5f50bda195204dc09b08560d041b685bf0b86159c1404341813610ac6f987d90b7e170c3f38dbd0ed21d44140cd4f039f14b46a1409b839e377c0ea85bf038e170404d8d870502051c27f8a3a8503073c6ef83411bb2178409f8d991b1a03646c7803b25d2212443482810bc204fc6c68d8f1b32073c6ef83411bb20364974884711d217149e08dcb1b5e0bf46db42819bce2d3c140409b839e377c1a08dd90bc207542df85c30fce17146be8d8d01364f046e5850b060604fc469833d1b6e36f444a8a2111e2368c6d783190a6631f26becded1b1e073c6ef83411bb203647ff8d988bc317846be442b9be6363c0e78ddf09d236342158dd88bc316fc2e28423083610846f385e1096a37d29b3c26d26cd234e6de81d50fce0cf46db8a2111a60b9a9e9c31905cd4e6e314865480070de40014dad8b7e170c20d8d7d04e236b47f753878832170c2e28dcb084648946be4dad847a36b26e8c039259d34fe306942c98f3008c2714b858c7218f458447e1869631e22b3c5bf0b8614e4218c5311a7d073e0e783c507864e6a0e7c4310aca071c0e78567270e4e6a2b3c7e10fb2536a218c565039e10c45c285669a372f142b58bbc8ae3006c03745679ba216fc2e085671a36349c2b88d088acf4f4c2be85671a414f4e687856b1a0d4e6e6e885bf0b823aac6938d1b0af22d1a755cbf9169a15ac5a24bf98ada161469044319ba217042188eab0afe2fe2755cb450ace2d026e8ceab1bda112c6e84eab8b82171484b8ded08ae361a218c5bf0b8210c45aa8b470ade2d8a218c5bf0b8210c47558d08a72f1f9437648d987ae16fc4058783239915160a9842908b2236446f88f708ca1f142a253918b0241529c6c0ab0d260b34158538b90121b229c1c7e50fae1a8434e937fa65a1da22dac3070b694dee72f91baa6c7021c0a09526a68b044c95553318b0241a2996c7170e0e17fa983c809223e1b22978c2cd05a62e0a973c0b1016a041296fc64f15c94b6e22b8f3ea5b312942c0916c87f31fd433c83f8a5871cdc3b452bd83ca032a913c579244d393e0ee858d1c9d275e2c189d6a563133428f52ad91fe108c1fd520da41a274a952d005028933f602e8cfca2f320048bc529d812e41f2946c1670f1a0eb4a38480d82ce1e3495284df072d1ed62c085dc877b203438f83bd0f694a1e22186690f6d49ce0f491010341494e9298b7ea4d31ce42305255816a00b2929c2cd14bd)))) (q (q (ReplayFast.packedGroup 6 0xe3499582f6ad3f22945cc560985165822b4ec73921815a6e045829cad3317cc2f58654a4434cb4af94b8585ae2e127adc0390076395a796c15b2cad2e1616a8aaa96572cac5ad839f1665090e1218f3c96db2e145b6863f160d0b2e165922095df3d6c795874f1e590b2e57782cb05ae29fa577cc5305922bba910d22117d95a5e72f82c2ad2b499c86b56658c7a18e45da44f79faa13dc7e642439df6090c76356379a1a2ee431d8d0aac1308ac2ff55db8a0e14142ca84e2a8df1394b1b53cd804a4f329f2c30705414e960e081a0940b203c502537385a64e926a2c56d1a89271e0e189c685cb077c1724907945a241a95dc26f2c113a0e1668e82a4bb12b49b94bf98b062fe28ddd2bb23752486012892080d317ac03451298b1a44a275cc5fb1d71432e01290caa10b009484247878f0e5992905c69d241547e609391f8a2d3126c8b44fad824a3eb26c3c20f1b0d003e1fb800e93c707744f149dd8af22772172c5b905c945663fd915893b31fdc4ec40eb81d6576a7c6c2d71f1949061d0925ca2530e8492050c1a8de43026a8ca2d22512d562be8d5116a9409681293e4ad27045c8d456919a1233dc24c8ab4a38754ec8e1568f83d24434821568da5ca0a3ca27568ba24a3c4ab01c0252c051f863f08c630692335a7ffc0831ffd5a265109687a04e5a1693f9238ad074364b41459d8a0a141c2ce84e2a60f00949835683ad062eaa806cf411e423b1c8068e98ad0729741668b7cad0300f40508571802615c2602c6e5180959de5d78b77173259dc5d4567f998e1614598567da97e1fdc67a5007867a51bc803567b945a42bc7285679901e1afc00f87eeacef1224a1a56759cc23cdc22a8f3eace7006c11a56718456409a23ac7f308e948462b1921126a9452ea37914aacdf106c7bd566d9bce1482b35cd5116d6161c5aa4b8f97a62e3c5d55669878a52f2b33c0e903b12e96321880f17494dfe4078768974b20949bf4b1f96760d2458f4af9974a2be2a6fd2a70ed92e96a6f83a3073a2e9257ccb0b15f22bea6a8c5890b1a3542b32c2f307292d7e2c68b5ea3a31fe48e856638f72484c2d544318862353aa4dc07729355986a63801b2949597e0478076acbb17ec335961b0fdd5866b0c9316acb74c0413b5633a0121482b01d0952c053b06b198ec10a0d596651691650ec2442ab2bc087052549de1e18e508afb171c93b857cacab140c6d18d9a839f14cc29c81ceaca7489420b561dac3a141ab28cda31be94f3640793cc8afb1f2c2be857f16993bce1298ef2ac9f16042c18b3ca79b4f34362564d8e6e4d3ab25d1870fdd588616f9298ab0334e484a87ee9d8b588419f4ebbab021fba705d1651a85277e40789de848f265c7628e0b048e3aea70cc8090f6d301637180ee932f265c602825304a23862b15d62b1e6d10fe044843eac9357b417b4ebfa14a08d2710cebf1c4208f47084f739ee61e547c456478fbe1eda1f1c7ff07c5579e3ee95e6ac8b043c081802ca79b1a5434b93ccac871b9484a5641912e24aab1fd2e3208d58f610782331b0f367c6c341f787ee07dab1dc5690b062c0a289c5810a2558e6189963789be41e2b1ac31324ea0bda714c4231c5158ce28385050316152c2d7563185d65132a55d4ab15fa15ec57f54ab8afe52aa71ecbdf0aee2c123f3c7e71c7954be6ef87228a2716345824417aa5e105c289562f9be657142ff473b8e7657b22d4c73f0c6914362d7850d0b51546634d9518ac5b41ac713412b85da04aab15c4171e651c0e51687030f65254e01a895295ef2c2457b834715f558a606e8da30a09589e2f485f50e4557feaff912cac4b4024803961aac47401401680dd028d3e5620b8ee09ceb3e5473a4767901e277c95386c50ece1a549964f95889e3e52b10d5c724ad2e5e5cb8bb7068e2fc2b0fc5190a0958768188504ac3718943a25127a74e449ab0cccad2209585e953936eac2b571411c5613883e3cf27aec60b1eb95846686960f8a72342291cc1d1247158363748ddf2c170da4188468583a21a14161560981f2495c5105607807a0522afdd0390ed155de88095772bf5581628a87eeac0719bc2ff5601abf609ca75fc253048e3afaaffc041029157f60408484abf718a46e55117821e445aafccddf1bce1412afbc73708c157d615c8272abe71f943eb876899fb1d0c67e55f18f0e1e2c51855ef8c4e5712af6c3d70fde560e51d9582abd71fa40e98522abd30c1c28355e78cde46ba80fd01f209d578e3ee866f0e79578640486c4abbb1cd411c55d7a602574e81f9184ab9b379c86f55c9841e0d446cf8dcaab83026c20947ad8f521eb2adfc1c324fe4072ad9c73d0fdd569e1ed82bf202a015cac755a580ae08daa5cc01b297156760828144ab2717d486f53cda65a4f32ac8c69b004a0f6c407914d0fdd563e6c382368a8b15dc2a2558586d25412ac1c7870bfd52e600894b8ab03365439f85feaafb06d44f555799cee1064740556f9dca107c775556d9dc210647754a89954a2b541a38a88aac71e2c2ff554f9bce55366d190de8f5b1eb43f7553b89ea13cc7e85527a05a104239ec7410e7a17faa92cd390ac305842b055238cd21fbaa8dd32d06211d7e2fd87448eb31d643af87ee9c073a0421184191c0554268c387b6aa071f943eb9502aa0b070c0e8927f0285540e34f937e8a37) (q (ReplayFast.packedGroup 6 0x54141624e039b1e47ca0d6c1ad1c06115c20e408d89ba023263fc0252a112f6e2988bba979b11b40ec4b978e6a3ca25b9c4dd20e51cee03d95fc8e37066c8d445bf94ae28f41d18a6889df128424e8a62849b13bc7c341d5804a4c5c39d9104823309cc08c955b254e1c6c1078d9f218e2f341268e070292431c2df8119254e4dbcaad86c70e360754898915110120a245cb8b72979b20540f8897b2a992e5e1078d9f004a599c907949300be21fc19b810523621cb46584b738fce3fba38dc119254e4dbc0a48e07049a465c81385bf0226312c38d9682903b0b341a38b728e37265c29b852925922f6c40e8cde8b7f04642df47098e121c6c2ff4b7f8a0a145cb57495f85ee4b948ff481d8fc20d141a5852918fd16fe7c284231c7113be7c1844b1ef910ee6f680a0838b3e1c7c184571ce10706012906f29e5046627786430c92071440a8119041e367cb2186bf2d6e1d5c81c8ddf19f60a64180895f290607445e6411989de0714aec8119038a13bc3218025218e0524703881d03e220bc0a586bf024a5b1c95085a5104a0094085911729e616c414896b90876023208cc1c509de190c3248815004a4fb42fd861b28d2135c2df85d5037e07040e180610e32064c28080e3023200b4271843b26a916fe0e2881509de1924321802527da01a4a3486950d92186c2fd85cd0b2a2dfc96881130b7d2dfe38c84ee8f532dfc5d644ef838a1ea41ed90c71c0e07c40ec84ef204d1ea67ba81c507e6205401295c31b064b2486381491c0e20740f88def0baa052c9b19669090e1afc092961b171a1fbc0899117048e23541cd83ad06161ea43c78b970a9a33443fc8ffb2d0614dca7f4ffb9e82412c3a8808f170e46b45334f75838a3dd42588ffb0bd24b24206966e9ff7195c313966e9eeb37bc0e24e37968232ec1ce8c98965757bc2ff91af2cd91ae63059059208d13f66ef89fc838b0524703881d038a18a435c84fd2c8608cc35f915117ae5ada061cb2b0a5638dc79180c31ee914ae7fd958115b614ac57546b98292044c081810f038a18a4049814b03d20934b6085eb0c1e1ae44cb96cf046a006c0509356932f265c5e346b98bda3c94b6686b92d9f1a6cb4a46b9ab8a1ae4b4156cd9e4a2f1c43f93e12d97094c71c56c1a23207125e6c0252c1245420e2c0252d82277c32481c50292044c1238bccad930a3ca9956c786162f5c14c56c5ad720282595cb2b14d614d4a0d56c3851e17fab60c1490226091c5e35325861e4c9418a56438c9200944ef880f2b5e50b436490172906590c3b456b7901e00942d287691b6e2094b5b8232acdf59bc71c4107820e1eeab5fc2ff11a95af61e18298ad772ed41668b86ad730204148866ead6f0a2c67d56b58d3646ea0eac113178e265c4bf81cf19a207541a585291a9d07560ea8d5eab0314d42938adeaa7b0cd418652e3a5c60822a5ecf872a7a3dfaa0dc887283550a600e94bc8b7f1414aed94290b7d55366c38ebe8a331464aa64117822e0c52731d185067525c60948ebb1cc61f944b89540a27b43347f74e418846390228dc51b0909340e5df8bbb0a4e2ee25ebc201210e4cb25e6cbcd17ae14a45e74bcd8a5a14cc5e644fd901e340a0e2c025101e0524094908d0e6e220496181c50dc6560427e4f298fba1cccb014e07838644f249ac93514cd340e895873906061da2642c6272b81265e3f085330a6e3214676424b816a464a123c24b048e265c70340bf817e340c79454698e6e51a2b59cdad0bfd5ac635280b7058947ce8f985fead5f14142838515114133ee3148cfaad571fbc8168744a97b006c0b490a4a27f520c80b46538c1e194a843c6670cd62d3a230d4bd0fba1182380c0e505ed1bee0b4809a8d7343948e745df8e02177c37d456b8d72421c931400b8ad64a54005890d036a23dc89f5669a14a464a8aac4a922a9599e819887f0a3a147c31893eaab8b25fc11893e7046604c4ae2555997d212bc533541bacce32541d08cf4994f223c27a8e568bef1c4caac9668804317dc279802099433284663839d16992cae6538b2b19b20e8464553a5a74a104a634cc691766084460d5035993a330c1cf8d2a9f9f114c81a4ca796560e8c1ce8ca69cff0eb4a0d445388a63f3c22a8e7e9ac32a8424d8cb896bf2d7c6b056a19dde13a477353b9a7723b92b33c887167559967ad9046a74b2474816454182a615020cbc1c92749062e0cb818b03b158be0b08562952f2b5c1cf8a9683271c6428341878326061c0ec55e38fca578a1f6c7d507d903960729666ac271c7c18a4ae390222b8aa91d6652d55395e72b8eb1089e3a9a21ec5fb0879155e2ab9650a72714142838d690a8e4e4a81bd037178218e45e1417182e23d5a96dc4dd088545ee73092db1e75412eb508f3489ef13dc7574f53a096141a7a3c3ab262d13763329522865f151c26e42bb8be20cbc15d4e6d9b6e563a732d6131e6d1d6633586670eb1398e8bd962e8893399473184491cd9398e22a84471cc539967328f47089e3d4a7a5c3ad137d11262248f4aad5b3e1420c8f7aaccb18fcb328cf0ad5759945d951d58f8a4752987c469261e4ed2af5c8110ec949ee2d9927b0b5d56ceaf58eba87b30f64ad956a9a4da5352b50d6a11e7d5a9e9fc9316ad4b3d6c10247058e0a49b2b51d0df20f14de62d893790a095a862278e60a657) (ReplayFast.packedGroup 6 0x52bc804859cadd33d4c9af421b854a013410d56e78a2a18bc3738744adcb42bc0a356e38fae1f7c3d9525f8246497ab70d35f05310a5e1d6828d052d484690885b0ad931e0c40587b281d74abc075934aac0340b4209456d8ada2c22077d57101dd096e721825aaabf4d7ca6948718c6e2b922acc48501121564438549fa93e557a6abd60104f931ee66c8c7b068e355ab4ecc6b1a1a0d1c65d41ff83fe017c01645598ab2110a86dd0db05ed48c67458524946f107c51b5021aad259b23c3d0210f0d1f6e3ed9230ad2f573496a89faacf33ccc96a8c4aacbb08b42ff4e659cca03e420b49c39386223a21fc54f087d3e7670684231dd50b168c282c52d62530a73ace751f393d167408fd308ae3f32708d225276a1cfc8664bf99c222fe2718ce3108363d123c3c7870bfd2f6e5ed8bc2a9af535c59d4b658b8e2d9430c563994b2299433c8a68ac5b0a3c14c5413828204e401e843a9e7358b48358e0d047a386a721cf39282538067258e43089e3802b19cec72b67181c79e44d180461344b19557d843e494263ccc7908850afe8a895a5057d4bb6089810b0b65496e1fa8fa29f43330455d82cd18511bae74586eb2b653bceabe81209ca70b2460e4b71a4b62dc46964bf99de6394a117c22f21812dae1668c2696c7144c7d08b0a88572fe42158b4716d615d45b14d71ad0a4542561c5c114ed04de09e8041026e042c21d448b89162b442478d328917122c2528ac296e3496c5b885831ae13e862c18bea9dbb0adc7d04d6d9dba0c52124c34125d9002612480088c3f3a2c30f44d5a5fe13525fccbf91ad94cae043932aabfb0d54b4e55e7804a5a5aaaec1f12ab908c602b82308b531a842d449df8f165b222fcc5f913bd01a60128068a8a3080ca28424f9002093a8c7c1ff231d484669c9210aaef1394b1c4c7d83fe31f28a9c4ad22a553fe3f295e6a953199cb2e543b839a59e2976d2ed2aed06de2bc81b6a50f080ca1d46df8c1e1b7a917c081250d28a6514922e93bb077c4ee4f959f2a3b92381c8070e052e4ea548b928adb2f8c2b68be88597477416554b7843e0cfa7eed26704521f948a54fdb85a22a423ddc20f1b3e1eea778d10d013e410a745c7d529fd272e7788fdd1d16272c7ed4d6b96d215dc6b54fe193ee1f2a7c5cf8b0ea21d4c7f0543783ca50da5b2c5830ad22d92599d633201257f2591cb2316b20d1c599528389f64a0aa47c34b06922a126b6d4b71ad90dfe1bf8983153e0e745274d619ac2330a674d48f16612cd66748b3516795b7e94e88b89e9b24fc7a656dd9582331c16c8d2aaa1b0b64a8644d3804603bc2698442a9a721fc7f594d288fb12049f3847c99d315dc2c68ce8966b15d459a539d83e24aa2690cdb3273a2fba2b9c5731a4108c615b8230adb7088486b418fa1ae08e20c1c18f03063632564c49f09121284564496d812e25b2375c6eb0a395b6692a8482adaf058458f56d585120af2b69c0552a8957f63ea95fcab172dfc2d944d5804a4cdc26a54fba7ea4c02799ce2708363cca18fc31f29f54fd68a793f4aad3562c05980b7081d4fd6ab495c70bd24fd2b68c4f925d546be8d7920ead9f070c2ea56cd873a328a6b6cd270aee35b2b3dd67b05850186030802ca487490c98b56c7a9e23fa429a8efe857b3e7c15e56c397e22fa42c28b089c23098412a8e10ad8355a49f3565b86ae596ab5bcaf5012e2de22ced6290b395abe5e189d7170d59fe584809714cd56760f8959ca507379c941567ba4fe466279cc26104aa3832276cf391e8213b479d566da29e4d7c7f5425b9d8e3cf412d8e26a6a74d4cb3d85b2ac9f027404f802ca887027404f9442820f083c6cf8106a8e351c49f3544383d242bc9525033a30a40cc980447fac9e59fa23ec47f08fa02d4a215569a29e571c8429569057959a610f8276ac6b072c0e181a086bf09dc1af8dca9d973e7c80a4e2f9d963d5c12d8e2eab9b5734b1a964388463912b1ad5cd1f7d534e9f3823129a6015c2424e899d1258d292ac0b124a958160728d789c7b58ec71e49758faa25d26afc5370a52357a2d4c4070b512f369228bccabfb53fc29055cd8842107c7244191832206140ec5581893e12845325283abca1524b02928284833b9478682411c8928361cf8a0ca80b32bc676839d16d14a0e6f390e4a2bf4a0c5f749f793ee162c2c48bc493ef2c2c2c38afc89cf139c4fb4b678b0e16242b78b669597457c5655377825214843ea95809fa34ddc658940493ef27dc7e85405872a0e4c375940496ab18ec35b47cb96aa1f2aac0c7dd0fca3aea356c3d30d59542604b80c8a2bf457c35b54ff8fba1f943f48eba8863073c21854e3ad6221fc7f5548395d6025c5b4546985d658c43ee8394a7db3304a718b468317062c2d94f759eea49ca5c7d3550d8d2c7e69c856295ef2c7c57b47e18fc22e3a9aac72b09694b4657d809714ad2c9652c84ef09562efa58fcb1f06960d1459246fba74a006c00e86faa1d72ac42c28a42896715f42598d269c0707c440a85d498eb334c63a83471a9d344e69285311a25363e6c796c31c053fee8758ffaa3ff4b943c68cb0a3e741bc3d951178136076428580b1005935464048d510d913fee1e18ffa80c3401403050eb82163dd283fc73d232d41661eb95cd236d3fee08592729eeb027c04e900521d53ca6041907e9ce3))) (q (ReplayFast.packedGroup 6 0x121c04791e5108624dc3568b4b25be54d443883fa8d5b121c598808f148a479480588b71226078c2b287ff0b9239f45a383470b9a4cfc99e812722d6475c0a54323966229140f18b2912f23284243808f041e367c19185cd0b2e2d142dc8155191a5bbc58886ad023637b438d8146991b25e465085a11c6e0e6c10f8c8d0a6e4382646c7131d0a4c92191c20f166229140f189791942121c1cd8a2d0aca023c9f688050b92244448989191136402c45d91e51622087c590832316964b7c25e4323948a4cdc97f8729068e3eac1918b4905be447c646804121ad25e64bc94dd166125e61d18978a9db43448088e6ca0b7070c0e8905aa76b32249da8c4aa347468c95954539bde073a6f3c3db1ba255a46f39666a86b191413e5431826653ea0b9c4f302e60012a0ec3170699506632c911902314f6e306803504ae08229bac26f26ab014c48b531fad0a0b0a971c54726bd4a4e8178004a503117c25b522f9c9a108c7ea5217a14a56d2885c2cd1845375616c8dd51f553e26516922b032d377e72f94c68fc75b8caf047db856e0a6203bc7db00ee0eba353ca2d100e191c32691f2820304049ba40778e2653ac35394c51366183c1e48a2d011e1f8c0cd80770e891f8e353809d013e183c32887db07921f8c13881e9061243e490b81a48fc71a9c30786510c521f6c13983c9145a1a9c3ed87e3013e50c23f1c60f0ca218a404e8f8904e51f6e3ed87130d4e19623edc3c90d4e4d6c04f87b90312066c0ca8a2d013a40143ed865883d71f540f547dba9761f8c6de81448e8b1eac3d28ddf2d6503160f180c48d4f45c435384b507923542353c3c905421f6c353869910120f24516808f013e02740ca8077245e442c6d687ef169e183c6ef96250556195a095c74509b604aa917c7db0d4e023c03b81950312027434c83c9145a1e0c3bf84c3245e0764242922b190948be05b931ea3db2ad42558d088d4f1a6440486a7079228b43dc87b723da183c837922f0c4e52cc24247db90120f2451692e325261f6c3db8c7f22ca0a8404f818d030236f494052e387921ee40cd82a0a527066c9ad52818c1e44641848118a42f072c0ab9216a4134594aad51fd8c164b8a162c2c51fd53ab67588ead08963a9a688c5bb0b723442890c03d1b7937f601c80351bf9446e40b91308a37074428d50a9a52612ea82dc03f028d3e8e07c8fea8a3314640ec4b6589ca2d926c4cd890ea64f6a5b2d0df09cd18665b286189f1301ac8574e779dce13ac7484e118c1e1fbc8c3952e9bf7073c08291989ba34944adb4d9d86da1c642d24d5fa7f6380420d8fa3089e39da58fc5d30baa205425b4acf9c224d2a4e4c4b51b3a12da4bdc26f24a123e6214916891c301b47cf47ed8fda2004a0e47ed97ce1fec5f442858cc20a1227ecb4f09f91e7e6e88f888dd327248f442cf859e1f0c1fd46b1852a4c9215ac71f0569086e310821a8cff1fe43cf456f9f823ebc2258fbc8a83208c82543b78fae591a0e9c1d3076e299a0e9c1d30d6114fe1e294c0876f074c0f6c6c7101e4d520e9c1d314be009440a86c50d2e1a540f68a67265a568a0f6c8150d8a1a1c953955b12f629443638a590962296c0e98a5f090e1fb41db8a6903da2984904853714b907b63f983d30b7a121c214857523fa1ddc47088e5123e23e4394918113a614fc529814f147a12fc94081ed22350ede4bd8a5114b2296c1db91fd0cfe29821dbca59004a448452e869712f6294452d88e111b623e433f8a610ade10a4a1a845914aa023c1db8a3d0a8212fca29467f804a165c854905a83a7074c40786c50d2a17e495380250a521d9433f8a5c83a714c453341c18c4e37ea0cec595099a48242ea87dd283102361b48d5f0c9e073c40a81f10baa186c012864b0c8a070437489c3033a192c01286450bfe193c0a38149039207440e9812300a2049c036802d0e8a52a404649c3a1be439407381468dd3193c0e78def102a1afcb7581c10c9e073c6f78d5f102a07c435f92b90c36192c32286e90fd21f8c0e982ab06160bfc37846e98bf61b3c0e781f10baa121c012823b1bbe1ba44e18acf20f206760ce829b0d9a043ca7585b1163e5b5c966c06b218d2b3e8518d0d05361b34228888f259a081a4e1c53707363344b05819d0ffe14c4a768d05159e025c4e191ad2b7a30da0e0c64f039e37bc6af881503e2175435f80250c961914047965f0bfe070403b960c838300940e781f1102a1754b2f85ff0c36420c0cf830b0e36070403e85b1163e5bae1ea8de6acbf067c99b92ff004a17ec86f965f0616010450f81c12dae16c2b2fd3370bf6437c047802500ee051c0a481c9024e135458f874512d216c26afc64f039e07c440a80250c9619146af85ff2cbe0a8414c808f00fe5bac03b8147024e52a2b2fc64b004a19146af85ff0c9e073c40a835d05420a6403f94a92dd6597a6afc3690c9e073c40a8def1abe1afc18796f387aa1ba26afc64f039e37bc40a86bf08630f546ef41cf8862073c6af56f1802a007403740b9809e02e24dacaa915622a4455189b514dd5bbe5888a45059a2cc2b76d5f92bb533a62038522966b2cd467456eba3521c6c8ae569f83ba025c0bb4e79a14a39e2a31cafb2d3e2eda6b9c63d1ae538c6266842a86631fbc198946296a715d46a58b529c5338c420c8e2896cb2d946b5459d8a0e) (q (ReplayFast.packedGroup 6 0x1c4981892b0b9a10ec28b841b1f510a16775860b1c9200d48238283273e066c0ca819f1d5e3cf47ea8e4910d6212c142816b04a613acaba8fc70dc61af2142c16b00090a0e7da939f1dd60a0c75786d51c9213d4142816b252642e2142cfb505063abc775939f088e3efc36a84f51d5e392426f894310c621ec050807100fe3c7414283771b2601ec03e8867125221ac42588bf0de60f54305865f0a0a034c833800501aa035c7b58eb925ca155c19981d903b619f4219853b0b5e0f1414c467d88be4c2c25c88a70d524a6433e43339c920cb419981330ed641ac13c8fee8aaf141499b85cd2bb63c3c21d44df9286218c43d80a100e201fc78e828506ee219c494886b109622fc1ea860b1256173421d855720ce3f1c06b8f6b09be4b94787c51724ad24ae32f85b30b561e4429d867d08661aa449546d59d5e13d47578f0f0daa1b5c7e38f6b259635fca588f1d00e2250c431886910f62274142837725ca0c5c1a98f851e7a09443a8834ca59703b401283d5031206540cf8d8d221a00b2787c03b1e1e067c9658f9a9e1f00ec6bf8f1d1b264b3c0fb82a30c263cf4a7c8f0f290a1d447c242839f6a4e7c775865f07aa38dc09b871b1c923e14038807f27b61d4412b8f1d10c621a443d889d0506106c1a682a31f520c5c9808f0f054a312a9cfcfb508963f329c4c7512839352606b86d72711282e2d3859f1961254e0948ded1415000600089528aaf21ac01d8d48839b07342ab4e798e264e7a646c77b1919377e1008dde858b02dc16247e98fd239e2268c01509a1234e1ea88d2a77b202c9de41018246040228dc7e50a3533a639f8ce8a86f0ae4b30532b8162565a76ec0571db903a6074932aa4b70fdc92d50b383ce50da1afc35f04f9093e0f2824e801712bc00546658cca42ca7b1d65b04f920761a5881c9b1f28b46c74557837e155a121cf63048550fe1009608a86b059c3c695328f631c443d853ed86a23b129dec7812a2d4e7e1b583c507f54e5e39a876ca69320443b68ae32bb94cfe9cb943ea67b1d443ce531980da44348eb4d758b0a31fe8f188a5121e09fc4288d7505350f5e32583d7076a25dc63f962d0e894c4e243920ca6230d4426052df811e3d7a969c1f128e949d69cb8e6ea4d301dc4048b8ea4771a6425a521987a21fcc39487d0929b02ac0a984292d3e213c46f88f708ca1f144a651d7821a410a13dd3bd04f529ae77286071f7d0dfe1bf84ab14d534ae8eb88030ff234aa8ebccc30fea331a8cdccc31a520d1c637516589ca5a8a87bc03d06d201ba870d64506291a46188869125c9401e1a9831089c34bd42a385fb064213849cf8da29257117c25c420ba00e2b02003c927125622fc4368007041542b60408025007a135480294aea0ff014c0374d9fa97201ba2f7c8150bdd016e1078d9f25fe015c02d94aea0a709d46c39446a00f30bc1668cc69f971424969433d83a20cf4ad242c1a2a20b04a1a82389cfb4c04b0a43ed825e0ce21abc35707da401a738d2ff232538de1ea91d69b63578c8d84d51967254345214d1ba6224c4c8cd4ca1a6320a4a646c15524751af607880d102924aa464690df0d7a138a646ce6b05fa3f2a574c22720fd2746012944292f30f0c886489783d2042c1b68147076707a401283b324ea443404f900490bf217c5f58575177d217e2b48d1a90271984829904483fb1b5c0fe837b10be225c6d8473da6921cf226dc4e109b643dcb7892a886b7204c1ad89d08d5b2e1457446a7a43225922fbc979194217dc6468e3721c117de64686ad21c10f6e2988cbc87b349446074323948a39f459883db064654d416c83d912f23284389839b0d4e54c42fb846087b325e46508713090e0e6caab81eb07b22b92191c97919420e6c516832310e22d2a1ecc5652bd60d0c82a93ec864725e4650839b298225e4650880907b60e6c1ec87b706460a821eccb310ffe0f6c243897919420e6c51691872a620b4c1a580670a722d841ec8b4687b725e4650839b1aa20e6c4bc8ca107b654c48568e711a3a2d1a856c71306d60fee35394ca87b72cc44bc8ca107f60d0c1a5834507b50fee5989535165225e4650839b07f639f68708e711cfa2d1a1fdc63d095a3eac9c28b3f100e1c4c45b8933117222bc1fd8b110902555c90984270aca43745a245f78bee12f473e8c8d169517de2438b3105a6078c31b834312f232841cd965921c21ffc1f488b511720d4c4a5891516421ca43aa86f30bee1ee49f685650b913f9e1b684609cfb25e46508e378a6e17f471b4e718a724382646c97919421c4c1cd81eb106921c64038713223e53cc8b286c48d5b14e49f6432392f23284243839b0aca023c5988a4506460d0c1b48afd05a641545a385f72a6a019c6ea45f785a60d0c24384b1167e019c0558a23169659642fb43d989622cfa191cb3112f23284243808f148a0c8c57e83d9162247943568e8307b72d2c934933c86470c8c43843d987b64cdc4bc8ca1073628b4b408c8d0e360c54186871d0f4a1c2c3d5892105ee1fbc1ec8335051639c2646cafd07b64cdc97f89791942004c03f8c8d1696201c38983db0b4a3f9c73690ac991b291459882d303c62ca44bc8ca1090e15943ff834b20aa0fa45a388b90b9a16842cb88af087638dc5a2900102522d0a438c871162209cc9ea94b090e3291459889791942) (ReplayFast.packedGroup 6 0x2cc423f8151114a45248b741fd83fa3c244d741fdab1a07f439884db0a7220b226dc1fd0e6214e45df4333ac8a052200cc1270031071e2c281c683fb186c1ea81b7290e205434d87310e8e136c19983770fa22e3436295c32b6e56f455c96f11b3e52e448b803f144235e401782a107362e6c183853703fa08f47808e951e22415c72d41fda146496c8078ee11da6396475e8eef1dc63bb406b86210cbe01d40fe4b9b836e409c0e8910695731cc43a384db0fa2521c5c68ab92d963b6255cc815036e1a6c362868503e20514504c3d5060a04dc15047d1836e1f44144869b24ce0094b228a0783e245aa3e8c1b70d36499c14d8917036e56fc8a8433389b606dca4389bd0666321a26dc4db173626f40db44db89b62ef440a873125a614dc5dc44db86ee29640db9487174e078c40a869b0e621d1c29d87d1171a14c45dd81f1163e15943628d832b6e4d2c25f84db288a417c48085f7117653823e8c1b7102a44c40db95b70e621d1c3e8874317b51f463a3920f17b51cc639887d1140e26bc50481b7101e2ae43b795ad09692ae632480250c86203c34d8db71a72453c928966d1bce50fa504c3d5140e06dc4d7869b0e621f4432182bf004a0a2c4128bd706da4dfa503d1350fa111fe23f8cc08fa32f0c55f82d705a634a4ac68cc48efb2d2c64f8d2d1412281c8f34731836e1cc45e18abf05ae0b4c694911b19891cc639891a7036d1cc689a89ae836f3c2468d9025036e378439885ef1f69082e40a92d2836f1cc43e887ff0efa00948128de1009619143258ef12dde077c7ea8fa1102a4b4c2fe8ab904160e8c1ea81f106d2044c8b5925f21de5bb4afc86f30bfe06dca5491469de340943be802503d204341e183691de2539a7c9c06d13b51f4660783d30efa1cc48128de100963e4c2008fc71faa3e8440a92d30bfa566c3648cbf041632e4ae384870b721fcc3bb86932372238c90c87d12af6317a7eac5390e613f1e3988fb5204a19147c9877d2aba51fa7c9c77d0e6240947c98fc7197a04a428f92a70a723e840f892af09f60aaa7e3c5310e613e4e607877d0e6200948128de100963c7410587f31f263ed629c8fa09f270f541e9881525a6483c30d86c90fde344465e8cb9090e1dc439386932396118a5b5c3ad05422354b1685ff0e1a0bcc9df91a906252ae65b58ab89c334a9c78e47319bc21cc23becde10efa364e662853719751df66c9910b15690f5e4048f1d0efa0f14a6094eb0fba386446a83d700ee4cdc38d94b1061a09cc19a82f69b27378429b8d929ed74c4499496449e3b0f54404964b0d893c3e8a491d89d03193ca6d422786d60eb41134de1a04a49d468d4da58a724cfc55f4d93aa562afa641c38d1b1a4a1a54bc113220d276e012968e935307a4483492b9f26106c71f48f38bf62e946c147c790f621bc00447a1823227522d6c5ad10c5045e38c8116844f28b439c833b1b72525c11387170e0e558a3a6c06b02851ad63bc87f90d6a0d0c8e846b5a56e276c4aa80f1113e58841884605916e24cc459893d0cee1ad430287a08cff0b648f4417b8af21ddc0a981df117222cc42a88af127a26a40bd91810a8619fc06c87c68d4f0ed4b644393850e0e4c0e586a68dab01ac036815e8da7088415e46d191aa52c415046bd83d242d2355c2d101524af233ec69b27a1178e91d84bc8b3b01ac036802c8a8f1e943d58d86874f18a489f43799b5a1db2174c79506f20ba2190c1950102151c97a84e1064217ec2ce42e9874e0ba22efc37d05a62a5c8344557983e2edc1648ab089bf077c9a1443b82ae15546d28ff686670b4c54942a7a24e53da142c68f05650a0e2fa88ab046d05be83787b682db24b483040f78c164bf447940d5880a178c82740d39f6a113c0008e808177182c8234001800600bc7758fb500823abc07b8fd5007a03547cd860b208e219c494865f2baa1e54434892d10d6212c27a800501a605b483085df02de1b4c368874d1c9237946f0860b1e7a096c3558001017643b206ac003005e3bac3058fb500823abc823886b109603dc7ea803d1c9237946f0844b07360a5479e825b1e3a364c15384f520ce001406980d5000207748d140f7800600f412d8fb50cbe3bac305939f088e3efc0018011002a00bc0208eaf007a3924823833310d6212c1418fb51dd64e7c0018041007a111c7df8015005e00447578e490c16411c435884b0cbe0ccc14280f702d610ec2d9879123fa1aa425e443b9d5e411c435884b050a4c0c2e692a88667218c45f83d5001a03647e384f9252e14ec2a4843308be12d42e5841b2a4e3ea2142c4e525d10a0e99d8fc680073ed477584471f7e0a0c7ea939f0006182c142931b066638dc75743338c160a1414c87af266e00ec823886b10960c047b580d706660f544a980fb09ca320c9818fc68667173482685b2850b00941ea807f1afe1c6c0b58189032a3abc6c6803b005a411c068957280073bac7da8e49006a0a0c7ea84471f7e4e7c305865f208e218c43388bf12520a1421d8eaf09fe0c2c1818f9b1ed61c6c03f83331e3a000c7e3443b850a3bac3058fb51c9200d482388671252218c1418fd5088e3efc9cf843b0c16392401a904710ce24a4435884b10c622fc97480d91f8e13e4199443b917e3ed472482831faa111c7df939f1dd6182c27284eb1f8e0cce1ea80a1266e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3961ea80e48eb30f543ac418787aa061a26ec3d509b939b61ea8e6c9dfb0f54b284e0b87aa382a778c3d52ca93aee1ea8eba9dc70f54a974eab87aa588a3d6c3d50f59396e1ea95f89c770f54ae04e2d87aa549a70ec3d52b1d37d61ea94929be70f548ad4ded87aa42926f3c3d5231d1b7e1ea86de8a170f54285409b87aa026a6f0c3d5207137661ea902c9b970f547ff4dbd87aa3fb26d7c3d51d5536b61ea8df49af30f546bc4d9587aa3652597c3d5165d36961ea8df29b470f546f64d9987aa37626c6c3d51b9535de1ea8dbc9a870f548f548ef87aa23ba694c3d51b5d349e1ea8dac9a470f549b44c6587aa368a630c3d51b312fd61ea8d8c92d30f544b44b8b87aa350a5a7c3d5169d03761ea80dc8fdf0f543f741d987aa07624b8c3d52a9d0d8693284cd2a1d0916407902b048a544ca8e4245901e40ac36395af0c9e20bc1b08b8b06c200943638649101e1b2484a95af0c9e55444b88b7700ce0914716497186c220bc363880f0d92193caa88bf51762193ca2083d5004a192434a880f12e20db49614bf58592019c7164b8ba7820d046b18de31a462e2c6328bf518c20b242018f429a47348c60a852d1831348e6938d230a5a2ec2691c2c91a45349e5d6922d1a47084477e4361905e1b1c407902b15560d849e08d631a450d86363864f2b5e0094324880f0d9242544178aab2aa20d8438392c31a4714b4553436194ae0d84b1e8240848b0db44558e3b2c7a091470e4d1b87aa0604857818d013534566a38d5519aa35745ab4c9f87aa0ae481c4c9d9b0627f2100c20100fe46a410096071aed320e1ea8c82840301fc100809f1937042c8214c6f807a57fa62dc58503c2478c8478dc697b70f547948292973709bc4fd49a987aa07a46f689a88d7b042c35e4ab3821625ca41bc65b238a2dda318c837171908be318822e950f38dc13e4a258fba560a501c3d5027636624ffc3d5282526be1ea88112bf6220a4c8c01300462ae223fc01308fd24861438298870722d4458889b113e0e0c19348a98c9617ba0fec90f10a2243444f8f0f1b8d045e0fe8369022d22960ee81df15411cc638584938e3a17fa0dbc10729cd045e2498149022e07f424981b704e60884398915105121df601296448e63009405791c1056e42bc8d5468784e608842e2c0250292381c8a882892c89136e1ea8f292c45124e0fe806d00d6045c95c86a9036e009496284db043e09bc89886c7092617bc4048487229e02dc13f85c5200a0a1c34f87310efa22941a38686914b321c5988cc1114a331a3becc5b164231b44528c728e632afc3be8d248d0f0f540db802503fa01ac0368117258a136c1378493016e44c42e28687037e588a343c3d5036e00940fe806b00da045c96284db04de124c05b92b9226217bc40486c7090e453c2e290050d3e0a1c343827f0fe207640ed83e51162227c39886a903fa14e43be8da48e63326c5a391d91a4d1a7e1ea81e928b11a1e1ea81fd073617dc15094af221d17167fe81b689b706dcb438116892717bca15447f80465b5218ec3d5029201b4b1141af83e2427a0d3c4ad09262aca08bcf0903fa06dc4168117157a069c0d783c5158e0c3418a919b0dca1c7486580b719fe12dc24a8f7e835f069c08b8abd1e12330c0f181b703fa26f464e882d004a40d4b6e831d06522d240d78cff229e494413f91d9113e22c44b0919b0e324aac137906c865307a47fd83c326310c7608b81fd034e0094685831d0e622d2218ec1b71e1226f408b8c9d2dba1de481a8d2b157a330c0f1858b035e33fc8a7827f23b2490444f895509ea1e720d7c1b7137a045c64e81a708be06bc88984b71a2a20bc2988d28835f2af44ff8a031fe2479c69141a7836e07f478489bd022e32744168c6f198603c4081810f0216044c55c8b491a161a1c3528cff0b7a06bc69581a72db906be49081b6822f06dc0fe8f09137a20b408b8aa115262a1c40181af01e2040c087810b02262ae42fb8a45156a1a1c3eb87df0d4a077c55985bd0652069c4c88ac0834f077c1e6877928da162c2e29123063a069a194c151036e1bcc49096dd0ef250ba0d7c1b703fa3c2441689bd022e2a1c55081af078a2b1cb09830d157e2ad49728347144906be78481fd036e26f408b8aa1100620b45438a932dba0e7c3bc83290de611fc55f87290c720d1c3aa8949129e06bc49e88bb041e1e7445e92510aca2aec25b95ca88ff06dc0fe87070e2e2382194ca930ef20e7c40183cd150e07f40db83af2c16291416f92e502a2077c94c88a3114e227c454889b116253941a38abf2bbe2adc2dd872f023e248c0de83290d0e028cae7411785b23c240fe81b709b633145cd869f022e07c44d792aa822f0f540fe8f0905b2136c6628b9b158e1a7c25681b7004a3304400847f03d23fec1e1910f221a018c035806d022e0c342b2919d26a6039404780a31ebd2b1e1e28ac68d3f3c2416c84db198a2e6c0fe84ad036e009435186a50d3e4cb425b83af062a20bc1e2847e973707f40db8103021e044c55c8cbb0d4a12dc299882f19812ae6b6d91ba91c35a14865482da792087c3f282730586257447044db89b607c416c8f0903fa06dc4168531197a4b244d7d25f00d601b486b482d8fca1a8c352945f07b51f4608587319ff60f0c7c944db85b23c2429c8cc088ff33046638c870bee) (ReplayFast.packedGroup 6 0x512421e93349883369c2c78dce987f045c6d544e989d2375a61ec811258530ee71b9112987318cc9074c37a5e22ec41648c18986312d47f285cb1c5910561298208880b105420249fdab86360c51689fd0c1e31c43a245999b4616646d694271df916662cc854b25fe36ba611c8df11ee119c3e285429827433490781f1102257646f9882e980738dc04f89da97ef02748214b7d8f2613c469f4b7381a63f7a3afd0730be641cc3af8b7296275bcc1884a75822e56e479349f983d2009488692a492db00ecab9904687c700947cf828912d904261e181a103d20f8c08482a113c700f40c48d7682130da408449b3a6360a6a0c8c8150d8904260f48fe303d206841f181910212051c0e489b3007a49da4d9c3e3032206840f48109028e048c01289790059170e75284191d5d06460128011003604940c8904287c700941f185c30022006c64d45c3834207a458f83e31366009408481470b86048c01e809d005904260128109026a1a7a4d9c1e9004a074402780b12dc90f8e0f481a1027e0f8c0e5804f21ee068a1f1c1a1027204fcae581e9163e5764ac39171211e055c0ae83e308d23fdc9af92af0bd617ec4d98ef10e4645944fc85d5293e13dc7a245d5804a01b4035869e89ef061c14c43e3834204e409f83432b96121c0f485d50fae2c7caec958703e6018c242840113a201b401e80f903520e6c4f185071bfe196481b84f7197634341f188b5119610924f1c1a1027e04e4ae581e9163e17543eb848513a200f41e581a893a3009423880550d3d266608b8c4a92db40140ec49319abe24c24a6c94d08361064724494d9c823ea20d0c10b0372049486481e9078627440d04931822e3cca3cfc53719891af60858149078625cc01e89da8b4732ec2948cbc830b2cc42d18cc082eb06141b68185226a1af43cf8174906b0a04399937e8f3f20d4b418c1316fa06141a2894d17ee0d046f141758d7a18dc609896d18821fe453a81e3106a5a0c5be8067030a00941f488b5117222cc43c8843127a099c7d8820f1862378c9c181750de61c1c5a787710f3e2c4c44b81e902160f0c92f93f28f3f1fe40c283a30f3a15942c295d9187505d660988352d0625b462086bd02ea061453a937f2542544461e8c3b23662c4a0bac6370ff229d40f1883516fa019c0c287470e721cdc3ab8bf7186e0d141f488b5117221e444d885504d2493416f9511061e0c44589839b075a03c4601815105c61e7c0ba46bd906a2df40c290d10d7a1f5449846bd982606143b6936f102230f435e8c3a92631ce4498496d830a11861e28460915328c48684835830a20d47408c3c906b29d40c291351826078c991883518762044aec856511522c4c44b91712266442c6118c41187219e48e948a9830a44d460988a91cf2310241ac185226a304c35ec1850a5a30dc39b812914ea20d462091b30d7a2c4a4a6c185068a2fdc39c912b1ff258c441a82df1626300c3748c40926358f412148ab96a21b22454ca75238a308a2e9c3c5115651a4514963083fb16140fe4185987e51940c28c3f0ba6278cac684b6830b174c61f81852d063bfc02588a9102a24c458991711dc60eba498cc3f0ba6304c0c2968314ea30c424a80ab03e23bfc6118b1f0aca24c42988c370252012c012896d188246fc70c8c39055603c44a6496d812e07c41d193ad00c649ba498ca7506860d1c1ef8bf722d6042c09380f11626052c031896c830b304c0f88999102a17540c28531186d061661187ff14ea078c61880ab092a24c41f4929b1172018c42192a90196025c58981851e66312c04d936492630d2c1a389309333304c6188a75187a266431c853106863f1461b80632591278e2ec8def18262664298834b068e30dc498cb7d27da2fda2e9cc3f14ea14e461d81f10c3630f43fd84ad0c72445c77f8c1303c6278c2e98d1d0aca31046118679238a1adc58989311272166449e88bb18720fa43bb87510f31278e61f85391876186c88b8eff0a6230dc0948ce913c62df432c8c4b232a090a4f1cc3f0a6230dc29c8c3b222e186c61e87fb06d2308c0758c130c363bfc094874b03e229d401292c9028e01b403580f1223611c40ec869f029e1b540b08b132a0e30e42bb89e2a23704a428f89c70909445e61f85391876186c8e48c3f187a18e453a8b7d0cb20b5c79e40eb825207c4234846d01d60762885cc131806541c1cf9171188143b638e870b219542d66ff8116a15b1fd48d050a59bda38726adc77f0f4e480a31ad2050c6a05ba4cccc13187a30c44cc8a7492a70dac9a7482784ee51c413e4075815645a46ad8075104d126e5228b3f09362d221eac3d512a513861ea84e086f30f541bc432187aa0c82847c3d528f11c061ea870085830f54160508787aa42b2042c3d50109060e1ea81828a330f5428c4f2987aa3ca23a2c3d50e8941be1ea9120a09f0f54a764e1187aa3842826c3d5242d13f61ea84fca0730f54b00503587aa5bb2198c3d5066104de1ea81369aaf0f546ab4ebf87aa3afa816c3d52505062e1ea818a83230f540c8502587aa4dda7ffc3d52c092f361ea8bcc86bf0f541af4b2b87aa2caa5b9c3d516e51bee1ea86fa9ffb0f54a574fed87aa445a7eac3d52a993f1e1ea93a49f6b0f54b554c8587aa32127d0c3d528512f5e1ea8bd69f270f548434f4387aa4b6a787c3d52c51)) (q (ReplayFast.packedGroup 6 0x312a217d18b079217cc03b9633004a07a4085910d200a015c0b594b3034a1a7c0ab842f252e443c0108e99000a2124434843d04862ee49d793c2887b014c80e8232885f0f244cd422d80a627e2056c025079207a4085910d013e401402b870b0e3a17fc21783b7296606944ab80ad0d3e595c11691ba885f009402b870b0e3a17fc03b87ab0f4a3764644442d8e26015e1d7805687ff07a40d193990396175488043c7a19650f455c4231856e379a097d2091b6d015e9ad809f00ae0f1c03b87e280af0f1c085831320e2282c0ca85a70312015c1e091710f2205ac04e829907fe10b4a5d87830e0247d4118812e885b0f1c02b810b062641c48b8829900ee02740f58a0b004a40147fe8231048644f2097d38f24a212e4097907913890ffe2fd8cad05ea0f8c98e412f9d923a6c7a68f5480af0f1c012812f07fe0d4c18a807b078e066c857897500ae452a1ffc03d23f104be012812f013e049c34f412f878e004400d812f1ffa25d41a98315020e452a190c2f128b908168f6849d09422b4207ecffd25fd030630784310bfd026e18c8b908133574ca7d4049804a00f410240398092372404d8099007235ec01e95610182235c4368d9704764ad2060c0c10132009401e80fd040b4014a58810913a212d207bd043296100e62118de50c4e00e43078063013603c40a4876106d2195a04dcd8b0132026c07b813b027a03f46cb8d7b1b76235c01a825710da081207bc099031a46a204dc3210132009407b83ff0302026c85743ff813246a407bc099007201ec03e88ef06064c8407e8dd701ee36d21b0c199145a346a190c0491b91070602e801d008206040c68fec809307046f580491bae030401c86e306420094307840101320d841ff933709aa35fc86f94ff241d0ffe04c840100721b8c1ff842d2606039cb7881e9055510b604c842d00f601f46fa442d804a026401e80390c1e1004942927d00ee1cdc9a043ff804a00f487288d3019e46a40c0818d250a013c28c4361864202649ba803909f213940128099007a16e42db8da11bba2a2c46288c3120a234407e94b102d627242c8859308961e5c6e78dc308da40140c34321883635ea0ddd3550485012601c832109d6362c1b0804903750c86190836191d623045458da10132106c20c8d7b26ea3792190c4c5009200e46c581bb860636d20cec51b028d03de809804881db1cdc60940d5833a1f5406a40db887e3f942e685cb013638b206ac7d306c102666c2809901aa377204ccdeb0182361406d80991b2e03b40dd8d7b0ae203dc23594b481ef03042b884c300720ba407b8de485d3183c3608b4f1a4e195a0ddc0c10b7a16dc6d58253017a296c2588a6281db36146cb80db0132030401c823b2762218c40f80ed1af6108c6f2860f0c8a1afc36084310367441414d40ed818203b46e48a8b1b4209bc0e040f7818203b420c8dc881db11a402a8c3081b7036c25b80c081b703046c280390b7a12f406d80f709ca13fc2ca84f91b1603b46eb84c511da23442178dcf08d24d2a07bcd8501ee0ba404ccdcf089e365c2de842f117e249c46b886d10721f340d981bb0f82182c9d8809907fe4122174c5970182172c01c846908d615346e484fd038310646f240f78182172c6c280390b7216c43d280ed01d61d2c22787ef1a0e1cdc29b8d1e81db16e42dd8b5d1a22025c56c40db8182042425e40d59bd6115c61f40498dba036c4b740399be203b433180ed007237c42dc85b71b0a37ac6ee87930642373c02488631206164c0b58a19119a362a024c0391b0a37c46f580ed1bba0c846e787930b7216dc06a859302d628646c58049085a250206acdf11bd603dc484886d038101266f8881f018237ac0768ddd0642373c3c980f70b7a16e42db8d8b0092372423485071a6634c49de8d36809316f42dd804901a903de01280ed007237c42dc85b71b0a37ac6ee8d7b0f2603dc1908dcf09aa05ac17485931b162424216c86d11990c86225842c85d316e42db816b030206342c98bf5120622fc47480fd2612033c6eb40f781da03da0e0d0b91b2d03de3318df081db365c07680c109e24bfc6f880f71b1637ac2de85b91286218c43588bf109603f4a588d7b20ce0034211841b1bca37240e08dcf0cbe10ca07ec08100fe310207bc0f701da37ac27880c11be216f42dc84fb1c6e13848d481371af6365c6e780711b76197c21e843281ef37c46f586091bae13a498488e9127603dc8208dc281ef13c46f884e91bae4c2447688d11bd60a546d3858f1b9e02047e48d7b1b2e00d407b40ed9be237ac30484f10b72066c0cf8d8b1b8613d43ca80ed1bae156c26440ed9be213c40cf8dc30336362c6f5816b09ea03f46d382e91b6a027c04e8a2d03120654060832101da373c016858f00b6026c4678da11b92230454540fd8f2a16f42dc8d970076083449f886310d621a46eb88bf109624b497180fd20c2373c0069358919b250c6cb46e789aa421c084846d096913c601c8d84887b23349ed403980720302197cd0f099a346201ccdf11b2e37ac197843d1b9e30fc01c8dd708ae377404792e3053500e601c80f7261110f664d8dea865f13c46ee84e51bd637c42748c7101c6326c6e79335087a0cbc373920e993716f46cb842f26ba235a638c4f51b152a2e2de85bb1515113e2278dce89e313c46f8443d88d2) (q (ReplayFast.packedGroup 6 0x20419443d7915620545a8938b2aa200949a8870d0bfe5ae4194c02502920ca4a5840ef8c9e2d4401286c1086610c41eb80ee8867193c5a8802507ae0034360842f0c9e2d4458980ee885f066471b811881df0c640068433085e1b04325864f16a2191411d80250bfe197426292ff266e03bc3378d39144a16bc2d8861b0b9a13949b284fd023238dca58916b00e20bdc10e854703ea3a5c752821b1d29151e7808f1704363d8210ecee71db23af410e8ed289fb09bc2c844c5804a1312219c025086613160cd809f17ed10ce3278b510d8210bc21980250c8a192cb7585ff266e03bc3378d392062579488985ae81df4bfc03f82950cd60a2c6bf871b0fde09cc0778238886700941eb442f943e1b9c0a4400d885e0a8414d83190c9e2d44325864504760094a7594e70b6616bc29d84c5115612d422f811309ca396c2ff91050cba11447fa8e572d4a07d46c0886310d2003406c88bf113a10cc27e84f90d224e2444744fd8a0a0c047b844c5804a191432583190b5e34e42d987d50d8241dc87e84fd220a06643868eb90de110be18c85470b2a139415083ad29ce193c40a88ab0b9a186c14d86cd16a2192c322823b085e11447fa8119098a0c0418584f91cae39ac6c044c588a21394012888f21461d441038869125a1bf436785ff0cd60a2c14887ef01723c3c0b48c61098a07622a3c2a1075a539ca7583190c9e205445585cd0c360a6c5a8864b0c8a009436f85b1085e34e404681191d76365419f828b052202e4380831100d6591227ec0250a8d0c661b483190b2638dc27e855b1c6e141c137808d067e0ebc2c744fd8632164c01e864f16a2191401284fd011a167c404918700ae5b14060459f8c96193c012934125d6409227ec3190b2638dc32586450a061b8c27e84d5220a5af227ec0250c8a192c18c85931c6e140c37185ff09ca00f43278b5104763ab49e181f5256a21ac425800502d64bfcb6286d12a4a1f4c8c3830121fe13f22c9c1190b2306640a444fd88563da218ccfcf1bfe0c6427e811903320cdc2c844fd9f9e0c646ff826f0d0613f42c8c5070b2113f6012803f00d6021409d802d261a13f406e45919f9e1b043278b510c96009404685910bf61baa2c8cdff0c9619140d9458fa66e1faa2adc5fb0a0e0094325808d204a1bbcb0543198c9e0c6414d44e98c9e1f5c35f869909d1153601a8c8e8a8f2dac9214519809e061a27fc6831b4a441227ec46d017113c613884eb822e3c92274c8ab0d9252549c3442f833209bc327864b2b6205220ccc1130c9e192cad8826f1c0e431c0cc8645004a02349648df505420a6c343842f04724c0400d801d2696483c8d7838b29d61f543f2866d0e5a36b2217c2ff207d0b060f893628333066497f81992352193c32595b104de009403d807f01020b04b5f8db083330104327864b2b6200940cc818d030237b421787bb013a48ac14c80e31df22ccc1458e7c885f066cac3864f085d132625a920b0b550c66322860f22f63f3c6ff8b510d8210c4882421d84763bb47638117043a39649dc93bb0d06132210ec4bf063238dc10e82e71dc2225423d88f11cee3f2a264c31909921b649d844c9843a3b82262d61f2069124ea86952088df5aec1698e5288af24844ea444f99b614e466f444b8c1e349c32a42359b0e08d221fc5d523e110f6237840c885f04340e743c7804a42521e0c0251cbd0ede184827486bf43ec87c94b30ba900e601c9018866300e495f4321807248f2118c03910b506f601c81bc845b00e4414412b8072248a083c039123d040601c891a81df54f413940ad8e161c7487940779d8e00ec74c4057804a45c40b583c900ee015c056874904ea09f402992690e1e0a8446a84bd271e2a1c01680d11dca25b475440ad83d202b403b83c907820a8404f80ef076e041caf089d512ae46ea077c3c90542027c02b819b13b5015e02b81010f4a1eac2d3859f015a01dc1e4802507820a8446a809f03360624095822d046217a42fa889113aa17c49bd900505fa1cfc077423182020f2415081890336027c14c88d500ae00948028ffd06420a2c1188f9e86430f241e0822d015a01dca6089d4845b0f2414c805702021e942d380ad00ee0f048b8822d06420cc402595e12d8d0cc63ac8702864308b41e488d5004a0a8404f81010312065403b812b04ee2fd401682990be60c84149422d80ee04ac13b810107920a840cd809f0532015c3d287ab0b4e167c012828b045a17a42fa86a31d760bf4ab883c6845b0404095805707920a6414588d5004a0a8404f8189032a2fd4016819b045a0744118cc05092508b60128bf5005a0b0c7438c65284104ae08083c9054206540c4809f0532235402b87a50f5602b403b854700b604ac15b90ed046104ae11a948506620d7c025410787920a8404f80ad025600940839005296608b434f412b813a5a6c85a410180ee0f241db95e1015a015c1e091710e161c4c38e871f061252cc08095e72d8d04061e482a1013e015c18490f929660a6438e870b00ee0edcaf080ad004a0f04887869f13aa0a2cb2e40ad87920a841e48299004a0f240f4810b221a027c802842d00ee015c05685f30bf619ac333828b0cda462c21785a70f5606247fe87ef087a00b4095874300ee10b408096e7191104061e481e90216443402b802502020bf4821443d809e) (ReplayFast.packedGroup 6 0x1ac03686d5223a00b492a81d90c6e1db4868932f0a3511c60f8814b024a59e2224c82f090e2d245228fab117222dc421893308924ab45884449948a2d247d588b5113620445a186a5016e11243f78db71642047cae8444dab5a2c82224cb430a5236745a0443183c6045c055849516c2431451187bf10762d2c46f92071ac510be79f89251e691036089961c881706fc47a4355804a187c31391ae863330dca0a8a6284f702f48b3424b84a24ad20eac0e121ad0706029824283670094094908d219a051c02a8571019d066635293f52a5209ea0c9cd5f022d063682586652ce9061e2c08bde80a34bfc0288518802b005400694db06d6005207bd3e100760ca202dc4b50ae20424a58401586da005440780250bf21d9c32486bf00b61cec5d288f3030e046401e8e3701ed061e09684dd0cd211b48828739202a58f2096c4851fd6092a02dc02506da1d9c25a86bf0c9221c42fc805b025a2f5c1748d39021212d435f92ff0b62245c58f8119038640548c9412d804a1d9c40792a10e7204b4366909719f644cc26a811880b70db400a880f0e324f3435f805b096a4a7c9509337106a4b0c0968a192bb5016e012873b00b6046401e91d72961016e39d96930e32203c0c987690b4a016c39c8e1c83030eb41798312825b19240128733104a1ce43ad8b97051e1ac2086c2292bf9037639c963c80b313cc74c4015802a38dc020810d001a1afc02c80dd0632028206ec10d002a190c012818d03020704285847101ba593a086c80f002a04343b2830926dd0436012873503aa070497f405d9af20c4a02cc80f0232043402f87dd1cd9005602c9337003a00541e193cd25aa06cc8cf812c80b3016440781d500ba061c3b2830726dd061e02c800d122e4aaa02ec059101e0754aa2802500ba00345028917021a06646bc87610625017640780592a8a1b1202cc05d25fe01647fe880f030e015402f811922ba0d54012808f0bc612d4a4d840b081a0c4c6bc815b13be363c8a28610881b04644078761171d0aae01290952c9108767e984231c9506ce40781b3004a003432487610eae558484a810c83ab1f7439b9038839b190c5eb829a836710c43718699164d066639c8355021b1924006880f02321da46f096c081fb013c242408d882252b409880fc80d35224a61400d801a192c01280691bde20540f886bf21fe045c046812916560aac2fd810d241e4d2c3ee95e501c64cd42a5866f1e52280c799410d83321914aae83690231023600680691bde045c24381090c364ae4322864f011a103410585fd021a345c6628abf1696340468f8d2d01562772086c1171e6614c40318ab7197a33e45a18d1903c643148b991e880d300343278069016b344c29685391a2d01a6006811700d24ae432781290556076c0e181e9016a018c278827104de0cfc81386d107360434a7e85391d3a30b455f88b9015212ac226410d998231b41a38d24816b51fc006811700d24ae4a40864f039e0034278827104de0cfcb4e85370a663492058c4c50a5a14e42278adf059a311a034c44900d202d4009801b26ca02c40948025033210bc1b481190276136c14d40b580d2009405a90cd285a12d4204964481df04ec26d40b58c8a193c325806901de14540cc8025016a4d94067869904e604f498286c108e2073447740ef8a2a04a401284cf099a13ec082810d1b7a102421584b509223d3a034c12900d206cc29140b580d64b82034c069004a1a6424281d1016202d428f80cf06d2381a034c64b0c8a0094034804101024024077927d250a17eca168a19043a12d2077c06901020094020900901de11a4204942d142e00b2077c069004a191420881c1143101a60cc80691ba203ba0d9c4b5285903beb53829a80d3192c012829b0cda46ba006c64b0c8a003407781b3033259d482584e300d21b0492884e903aa0a6a274c1b30893044c04641b386d206ca034c0ef00d2003425a88230891138e077800d0d7e59d20d9c4e301de003432586452cea412c36086bf1cb606ca271c0ef001a192c322808d2cea412c0a481290d821afc27f829a81df0034325864f0c8a009427480ef011a138c99b842f06d2052413786d109aa0cfc14a938729fe1b04af68e111af2582a217c369085d138e077808d025207a408582aa843b441423684f681df51fc01282711c6e00f45fb8e370c9613a4034800d0c8a009436884d5052a4e1c3608e5b2c061f7469c918701de066e2158f3a80d3003432586450476009440a8e0309fa13a436485cd00d2139482f8595266e066c1b4947f16d6044c8b5826f1cb63a646bc84e3043a07d4790419b89fa2054034905f1c0613a436485cd07a901a627e88150c9613a4364861b1c061734322808d07aa00940c4819f033626cc7c4809f013a142c7fe8b2b281e3b74034859889fb003430d8540898b131429894d0898b113c56d82cd188500361b4800c8867186cac543d79c4a38d2194ce0508363a9218cc30511a903be0128f1d0fde34e42d7400d8632193c5a8864b01de4e2c19496d10652193c07788ab102a2d449c59551001a10bc32583190c8a0f5c219831506220a54337944e886743f4b7489b28653193c07788ab102a2d449c5800d085e0c64194850507af4ce42d943298c9e03bc455881516a24e2c006842f0632192c32283d7065216cc0cf8d6c8653)))) (q (q (ReplayFast.packedGroup 6 0x4fbc5e881270a8235340f8851f044a4db488a895d0fca0bac139806d00d646ec0168bdb1b460a6a112c127004a087c11282492c8a151e6d184e88a834fbc6a98cd5024e0d2c5e8834315a6078c3ff85411a8250943a194b7067e328c0ba9537041e09bc05491f116ae0e740a885191cce22c43e283208a8314bc6a9452b9a9a1294685400180023ada290c03b27ad03562ca80d48a3f17cc2f581d48a3b04a48f7451b84fe44a228cc2cd2afd142e69381d489ff08d4121432d9ea22dcc08b418790be2ef40c38be481cb0c5418980e5065a0bda278d43917d6161c5e743f597e22fa45da933117850f2e8db851520b90cbea8282c283f324d4a4784f083ab195c00686508187461413940bf8d3600643428343001a0afc15186a9027e52e40a080bf0736030c86b802f007a360c17c8353079656d48518dd103aa07e4823886310de0cbc75295bb1d290cbe823886712520cbc27290792a7613d46fc8fd71f72223c82441f9a1463b84776900f1d7a3b4c77783f50c4207e406b86d709ea03ec6a4884710c219d408b440d809a188411e879a865f411c431886b10de212c97480d71e0256ec7b041d5a8163cfc74c8f211d8e415c73040c3801a5bc205fc00d0d36367c049c03d054100662068809102a1b043ea800d057e1a6c01286a9017e5a1c31480930186499c8d8801909fe075491c9151234a142c017803d05420c0419784e50a3211ecb5480b48a334aecb3a8f410ea23cfc76386b90bca4b3a197c6a928a6142495d85212cea502c658832f193227bc4f98de9049e08148f38d088187003420687d5102e02fcb4386290126202440a82bf0d362e4cb448cfb10fe47c4859814904fe0a1c9078af701e2044c3f085350a4e15fc65592411acd02fe2068809102e205436087d5001a0afc34d85192d12381c0a490c7204e45448d2904d10fe07a490780bf0226030a05fc295017e044c2954519881a1b0427f850b007a54fc275450b8d3600346cf41d5807e075227fc69b24ce1712206c00d0d3613fc206803f1b3d103600684ff081a0afc012958d1c0e409c8a882890c52024c0a581f10a165914515805f0452265cb37450b8c1e506227fc40d0622003415f869b0c1e446491c82c2881b003434d840d2d1213fc00e95b5023113feb7989bd05ed103634d96f30ede003415f802524ce13fc6cf8917024e570cb78803f028e070c0f8894522a259c419a80c10fde0e3ca75878f0a16471c206450b839e483c95d86832816412cb0844ff8232003415f869b2232183c17696951ae213fc150804128ed13fe14a8a8289fb0f441e683cf18b10afe1b682be89ef3e8411b42bfa34e190c00682bf0e724dfc5eb915121564ccc19e42bfa34e1924321800d0d360afc5eb85a505165642098c5210a3a04c49b244f387462902278ca67155e0d1454644e99e520a6a22ac455022d138e23f930c899f00942f485f315d10ba600682e8898b025c08b449b8cf2045a193c21112ce1f24193447183961562226d077022d11263d287ab0fdd0fb611283ec846348a41184431801a1b1a215c30115dd093e2158b430a62093a215c24f0856126c598424f849e0db45a54323abe24342127cb4b049e44d4598424f849e2d2c29683231685093e5a58b4700eb01d4a438b3080eb10c403a8afd049e11c459f844d089111c62189281105d10c603a8afd105e121c522861b167e019ca438b311f6220ec80588df116e10c4226c345089910c652281e30156045c1f484310f7e45845a140759022045c1ba84c516620c8c03a861b1cde00343ee8d99191101d61ba84c516620c8c0f88075169a46fc24b895108e1125e25b882e80eb1314598882f00ea17dc4de849680eb13145988b4910064a2c590837506462d0c3978a4503c60f44aec85651022045c1f388b1116624f403a81010f3a1a3c34686f316222cfc8368769016e193439990ca80eb29142628b3103c62d24401811707ce22dc49988b911ca0dd441784872bb215944c5898f0f8a1dcc3bc87770eea1aec3028b290c6e01d48088b3f08e202dc8d244c583e24a22215c36507e610aa24dc49b085714e45a3432387ba291408b802502521cdc6b195df049e203c3b4936f0dc6451400695ef0c921a544b48a3b03661fbc19181f11a722d1c21584ab22d9126e52281170936186c59f84c50862018c0338afd001a312a262c343068e3b14590449b8936444c29b81131681126e5a481f10ffe2914094811706863eac45a88b9116e252c457893309361d2c2568b2d0c7249743e487c50d6e1d545888537016e2d0447785fd239a053c5a68b450f26150c25f83692cce0b0a24dca4516920d0c7d588b71266045c59f849b22b20da457e424f9692093c41784c5092f11c425b424f86da2d1c2678919117629146b18401092e2cfc4c695df138e0f7440181172afe17dc1cd898d1316263c9c1824f234a2c42267ca45168e1cdc85d85331682471c951842a892f12bc0f18803022e02ac34692630ad6125c92c88e70c6e22ec7d5957f06861e5cb268b4c898b20bc25b95d9102207c4aef8d630d4a40b49e24471902229145a48b111f6e2bf41ba95d9131a4e0c2388d632bbe40b48894471948a2d245888fb715fa20bc243880303c6263408b84712afe0b3c45c8843084623fa238c1f106ea497c40883dd022e0e6c2fb847100c6) (q (ReplayFast.packedGroup 6 0xd3c1de80af0166074405187f914ce04545f489a509420cd4082959d220e018c1a1956a877b469480a851b17450d3e2c6816b2cfe1fe46ae8bf30cd50b2e0a18bf1178605acb3f8bb507461fe45338b87094246b20a1cbc302d62ed4533811517d259fc0a182cb179602ac1a785970a8a2f8a1a7c1151c062fa2165ca67028605acb3f811517d22054258959b24362e1c8f2883d10a2174408a8be90aca16846fb8ba3076a27f44bb414394ce04545f4848f0c362f2a08ac1151612050c5d1815105962fc41d087f70be2299a0a1cbc302862e1c1658bf1022a2c2453389d701522fb4935958d08dd050e1658bf10fee04542e396c3161226948ee8287176a19d41d18a67229e45445e581c303a202cc0578499038e45b41a18335020a050c5e180631de50b2e08a8b090b8e1a1c5f687ed069e0ed4533955905960ef45da857f1b224e8c0a781bf03922f8c2b685db20aa243c489834310a2402c5e195092d3e018c87a457f8d0e2fb453381152d5e2c221deca67069e1a1c5f6811516124774b5742cb8596491a1a7cbc3022a2c241a78bd30afe2e8c3438bed03c2177448788512cfe37dc89b8bb4869f2e8c5e185c70d0e2fb434f8bb52ab2299c08a8b0913ae160c5c39179121a32a447b834f077a2f8c86e91bd084e2f2ca6992508d3f045458481510b8e1a1c3f68bed073a2f0c25185831f0241a40788343078a584a343c1151612299cac68bb5100a1a1c4f0871f12ed1a560a981208d0f2e8c1ce86868ba71d042e9468782a217c60908bc2877b1e042cd83bc87eb17c4453411594ce3c245da868700ae2fc41fa8b87022a4b645e143f59e122ed40f3868707ea2fb402b8bf10d1e1c845e1468787ea3c2492346838b0244ea1fac3f50d790e4e4bc859e822b26941cd93a90726477c17880b32c9e0452288c7f70a210fd6a118a6700ae2fc45e184a50b8e0d0c5da83f527220e6c9d4846f07260a1c34d8d6f05e2027c765433597a61a0c584858b14ce02dc5e58495015e02cc0e181cb0146045cb3f854517c656345da83a30ff2299c0ee869b0d52269c4d289a32c8a35945d1877923ce393c2f0815122522fa442786f304fe0644855904d06a6401c19a83208d0704245e3467597e22c245f68bb514ce47145e1466b974635945f146698e0e1c5c865465196ce2d4c5ad4573849e19442b98d0e818b018c0624541aafa12ce25b8f3685df0f1417794991ba61d04514424d897a3cda10dc3f32b1a12f206dc4b30f9501ee23480db096901c633c90ac80071354b40800304e213ac1388f25296209bc138800d00fa01fc038823b297a3c6412684bd0b9a30ec6428f0521aa086c7bd40038a8252c403e807b007a423c7c78003022e3caa2a0c6070c6e5a0411d94b11c6e01fc03d807d211e3a84b56841f275e218c7be8f1910f6256415196d3004a09d479291852602150408b91132a96093425e8f1d1141199627c929685d31afc1744663801a578232ec0a903c6200cabf82cf116218dc849898904f10a16347883b1086424c49b828524661aea328c58b0af2341a327ccc3095a2a82321c4bb1fe23cda2d6c8351b0515662ac81188ad7199c3358b8a8acf147c9ab455194aa2e6416c8ba089bb50941d68e628993003413e40178022005c009964488970cdc4a6439193aa09f4139862904710e1e01296f10ae2280a1a2c82f0137007c327809a851f3ac427a8fd683073d0474c8f3f1d8e250c79a85ad1cc1026e1b6801f2d3215c404d871729164e6c147923903050a3e00f82812de2026c01296990e26112c2b8813b18c20a6c1c8878f0aa2194204dc36d003e5a642b896f1004a1694af98db71442026c09d8c610396060e161935681370db4af985a51b6e5bc418883151af20e1c14d401f86da0a6c324800d0ad6485400f96f10c862f5c41a87ea803f003401f813f027601bc5fa801f106a042c04d8182847f0a3c1ca418380de014c6f19325061e059ca96829e81370eb489a800d007e558409f801f106a5bc409a954302764b1c86f8649004a203c2b38571021601bc5fa81692416014c0c182ff073657cc6f1814f01e21d1c11f95890aca153c6cf829b01363fd48e78a74813709fc0378053068a5a0c08b96a11ab23ecc785803104a214a404d4345a096093c4528179109e214444f88b324f2168c1a291e918e508fe86f85b3096a12445b287cb1395060e32e937f0f2244441d88169237e482c2a784c909223dfc83b8d031f2a397411f917f1e29007e006803f00de04ec5fa813f0c92190c40787570cc617ec7c984dd2c06007c0c18ab28cc700945d2465786da43c2328d5d90979193e40884bc8c97203c3954089a4aa00b4044901a8c8b0214b22461f9eb6396401b8e908c131a6c34b86992ce652d2044c08903b118167e781168beb1fbc8688bd70ed10d0605f83408917122cb4841a7834e33fc24a8abc8baf121c9c785d7092117c648a92948bdf00342f744798ff211e44ca43f18fae0fc22eac6cd0cda2f322e2d011141d16f630781d48b771f94b73848481fb015407e45b9802631ba2dbc1290366148a2cfc149145a25cc01e90428b334b9c91c459380be4d9a2c8c6b721a654222c7d0b313da2cda20fcf7f083e3e122b5c053273602fc8c9455b852a0c522acc01923251506a18918484930f0480a42259aa6335401283430696) (ReplayFast.packedGroup 6 0x1f7ca03850b0fbe1f5c01283af20a6066435284bb082d0ebe006911f1c3107f654487e1095601b403580630b8e00942e98513075e1a6c4c890050efa07f41e1843f221e15941f641fd875e31ec54484ab1646478c54481e5137a07f4645871b19490ebe3f08513001a171c2e98a8900c60d0c0ba94470152589c1d78b2313d65a72289d3ef151212ac2e389a105b20932142ca89004a1f841a185131ff6161c59193ef050a46cc33e958518f60f1487683148a272a240f280250fc2018c03684ab0e6a243c48988512016479406480c702ea0b641ef80a3036a4fbc8a88513051231ec802928f087e2c8a39aca890fc212ac40281e50686172429c871716b2160cb4e4587801a529a142ca8902ea02a43f0834327de54dc2578801050a161a397ca89004a0d0c04b8ffb16451cae54481091646025c0ee817501521f841a19323094e032c14287fb1006335a391ca8905b2200c3f08343011e1c8c0ba80a92d3a129c14291e48e4700941a18ffb16462a243f086a92b0a09f4b4e89bd238a31ec1e28721a1da20c4992467d82162c8c081810f15120b6454484af0b8e1f84b4e89d702ea2ae433e8f368e370d1c62e4717804a1f42386c2d1015207748f483a30cbb22e432e88432491124e2498d508e0753540d3449389264c9a37ecff318120b3454d46f1a9aa0a6a2b7cf370ade045a059c0b3096a1bac15f82990dde0a1c00692512b624d3418946ef8542148e46a8da8816702cc00683530e0902cea1682bf0d361a1401295b7017e148c377847f204e02cc6fd46efab6e0afcad8876f20ea00349a6942d0d361a1429186eb0626044ca2946eb8c1e1a6c15f95b1204e02cc15090f72cf5164e98384b500ae0a8446a91a90532596428f88090dd6183c4bb96632dd24c747f592510b260c4a375c51f0a1656c43c1925126391b9e012875b14091b8e3c2878911511b76510904e81df00fc09a80ee8db33e4433dc76b015d19466a586508c77181c814457d8ef2283206dc57d2cd6036a2bac1dd012e01c2289c00d16a23862278c34b0c7628cc1f487c92319061e170805705c2061c08484f0830f15940c3871921390c960f4916a85c319ec1708b630aca0c9458585750a250c9633d82e10b1a15dc1928be48cf70b844fb8aff0b1a2f52192c2e116c61594192853b0a27144c33d432585c216345b1853b064a1594289d5d90a6202ba170c3c50a260b8436c85650b12266c5e746d985c22c14289c56522050b862b2963b29560b840c3c187015d0b863c087b0830f1b643a385391fde061c71e8513238e2fac3ea82b4830f1b643a38fef0aca0b8402b81868db31594aec85fd021202bc29886d90dba15dc2ba8b0a8dbb04245e28579049d1b66192867b0b1a2ef406a8bba8cf72c0406a8b02864b2f9406a8bdc8583431c70382c083734ff48c1419782163dd20c2c10903d2042c0cb8ced030a2ec41b490ef0a62336a0c2c10919822aac250867b047604241928f3706321a6c0128185013a027c802810b1b3e06e2192c185013e08ec084819703d2178c25a86d91aee01bc9aa80fd064a3fda36cc025030a027404f9005249519ee0848cc1155633ac5c284a70499065e0848aab032e33ac25685f117622e1412645f18786042c1ba859f83d20e4a0cbc185002a09120c2c3c3021639440ac859f02120d4c6338343021606a42f885a7032e07a49638ced297e33bc0b581852c6a10fc5d8912f192239440ae8ce30ef618fc500867b06263ae4744467b8e5215943798755128e252444c893d023a1e6433d93bb12da395a2f8c10915660db42f843ed81464b7cb1a42eb875a0bac988932907da01040af8a2721811b4e2c693ff0746488a358cecf04c2095470a46ab8ea602ba28eca57042229ba192c51f04850b860ae851c823b0b8408e83248d3f21fc20b468790fe090a0a2c10b03d205144fc809f032d19d66c692cd047119ae0f381e5155d18ae25a84168be326844cf45d3900a59f215dc7e9057517462e9963080eb042403a443f86d210fa2d0c0111fb9161e25786aa8aff0dac56344d1824a1d321bcc0110da5074639a837881cf039c0e8423f8f1608fa21ec62b0879105601a8414805300a426844cf86ba133a0fdc1fb1025002e0f2800a85770aec7ea456d945a1cf228bc60f0e891366516878689333994ae643bda45a2b0a19ac2eb06710b2e1418722858b13bc59241d18a2e564caca4143a226424427c930309b2270a08ad14f2abe4942057c11517d2521c057924702862ed40578bed100604545f482cb22e22c240ef82c507ce22e45e181d10aca4a7453341d1858a04545f482cb22e22c240e8833517a616247cc42c5822a2fa41659171161207445da839d17464804165811517d245c45848bb5073a2e8c5e18783028602bc5f685650b42165c5f1815314ce59fc162969f01e20ef480588b71f560d0c8899548877b47940648b8700c64324a6742c5828604545f482cb22e22c245da839d17462f0c2b2859717c659fc53380af17da213c429885111be402c46e88b311f2479406484591f562f2c5c38063084e0d0c14392c905890746057811517d20f140e8434f8cf2161c8ea8a98866b04542fe8be8859702bc08a8be903a3042433a4143815e2fb42568a66815f04545f480af02122c22057ca67176a05ac0a18bf107462f0cb3f82cb0d36))) (q (ReplayFast.packedGroup 6 0x27c41d7437383324ae465d8ab5001a045c6878473049e47a445c891509160dcc127811703324ae465d91e9117224542458843156a066495c8cbb03c6003408b959b19ee43140318c4a8917342410291e288e73434084960e86e71254acd8cf683332ee40cc8067156906660cc83731a1211ac4078473033244d465d8ab5177214b415f8d0502ea358c47f93e71d06378c635446b9a12045c68584a904990dce0cc8bb9022e20bc89a8075156a32ec0ee83731a1612dc31e8fb7100605d4928820f278e56b4aa34373833244d465d8ab517720afc4fa817519ee4dccad68c6a83332ee408b8d0d06e62ad42358f3700ce14e468484b119ee02acac68cbb0332288a235cab508d6125467b446b88d60dcc30d8473890e40ac245437386e6136c1b9848708d64f721b9c46b06e6507c65d4373956a0dcc084824f03ba045c6868d0b0ff658dc5dc819914664e143478cf702ea49441078067278d11ae25d84f108d611ca278c4bb09b6206423944db9a1612a468444bb902a5842239cd0d08e6343c405960e88e7342c65d8199156a58dc68687ff022e078c1f488b712662ee43c8881b095a1ffc79b84f116aa172c3c986591ead11ae08b8f37290e12f2060c0c10eba16f2041c0830116121221fc1cb23ed0fb66cd81ce83134bcc8638e3a80b3016479d4183801a014207fcff10add030e085859e810f11ec061405180a2021c07f9375004a0fcc0c18109296230ec2b893d508f6062439d86230d3a48840254189892e505a0c1c051010e03fc71b8025021207c461d923924be13548b5847b2c5612dc24286230d3a488441894c50fd503fe08489fe810f014401281f107c609bc138806d00d60a6c07f818908be4944043804b0fae53149ee846b08e6136c09a818283130a6c25b818907271bc408b408781fe147c02883e3053609bc0f8925126ae022c0418087072503fe02883e3053609c40f88109004a2044326864707da17d45eb8733220a53ac07f43ed8c8e0a6c333922087c70d1432c4393890a23bc23d4189896e1c0c79b40ffa54236fc61e80252b1203fc25b8485039648e42cc921080a33c241c9803d271e12f4028860f1e6e062413782710c9a0f8cb5e80a127aa43a21f1ce370ab5062625e938f1e6e01442f58601072600f4ab089d524da38dc8418ea90ade3b94b40816b136607a40c483e301a225b2028c39326ea12f49c78f37072600f41f6843f1c6e0a64028806f2d7a028426a93d529e214cc2968eff293a39e438c8d9d1d8110fe1f684bd271e3cdc418908521d10fb625e938f1e6e0e4c01e83ed00de2754a4594b887db0e4c03f827129620a546014393872612f41f6826f20ee0a6ca6a808b0cda49449ab43ed897a0e4c83b8fcf07da11ecb4c86590ae24e9caef43ed872612f483b96990ae2110493693e32ce90e4e9c78373822e09320d5c37317b206ac2948bd086e70dcc0f883930e6e0efe1b685b6872702bc0d5853717a10dce5f381ab0a662f420d5c43f17ce06ac1b3c539015d06ae0d58bef14ca10fc5f381e517824e3c0c38511121e246442888bb06ce2c1c7278ba1226a2ecc1f691e917c235944ea4367887e2f9c0d58bef17824e3c1b38bb3021607a444b8ba1073e4cc41a183c3072506ae21f8be706e62ecc4028a6503560e6c1e483b50a162c1a0d5c43f17ce0dcc5d988050a2612ec53281ab0f021e0c02b8be123f62f0434a8b0686e70efc1b984ba8a2710fc5f384bb0e22169c583859b17c2054c28983bf06e5144e5838bc114ca2ecc4028121073627a48fd450b974205440908bc0897702bc21f853917cd10fe21f81090bfa2c1ca4383ed17c216545f7948707da12ec5f043ed94ca2f045d98bef074605ac0a983ed2566213c44f88f713a62f2405b86a5229e469413f91da89772f04a438bb30746299425d850b174235944ea8f308a17025c0ee89c0897729945e0809717660e8c3fc81dd075a2e840a88e4f0bc21b4c42786f30686227c94c82df145510fe0c38bc0837306e48f443ed93aa2ecc5e087f9030e173a0fecd4f06962f3a0cccbb906963432095cad5154a0d2c52e40c983fa0324544819918ea042459181dd0fc20d0cb4e809702564fbc1f689bd191601c463d83c5087e561439094a6887f066463a812b27de2a240848b2303ba5a7404b81fd01920fb44de8c8b00e231ec1e286d087db04ac9f7969d03fa032466b8a89033231d40848b2303ba05d4a9b872b01521a3c03191528257066463a810916462a24b4e809707da2a240ba80a9033231d440a87e1001a07f40648c6307a2335c39481091646077401283432b36161c1d78cc920a6018c63d86930ee2031c3f9884502550fb60cc8c75102a1f84142c00d226107f654484a12d3903260648a89033231d43f082d90bde4fba064c0c900c6066463a87e10b0e4fbc391810916462a24b4e91c529d631ea064c19918ea04245918a8901925a7404b8e6081931f84544819918ea042459180250686023c064900b116e47a463d83c5075e4fbc3918e3729624cdc18a830d00fa01fc38590da833306644d082850e5e5a720ccc7e10b8e2a24012834300d607f41e283af27de06641f6899121c243b405b864305b214e466b43ed8fc200940fe83af27de2a24255806303ca05d4a9b80a90d1e03348a9900b19ae244c39a41998fc207f42e383430fae) (q (ReplayFast.packedGroup 6 0x20240068015025e0afc705809b0363405c08c417d83e20f52062c3b52401030e112817d1a82047c0de8d53018a06ac1a482171aaa089c4e280c316ae33548f488b511362b4c4589093064e05d49488215249a22cc49e889f117221540d883a30fe628740dc8d6519461de472791d91fb20b8c85381fa837303140d58225037a354c1a4817d1a82085c6aa8227138a030c5ab8cd523d222d444d9291042a22e445781b107462b4c0ee8a1b1a8e34548c189e7037211e404b8e72844f521c19a817d9e12030c5ab82171aaa05f46a68585037a354c06281ab044a0d2466a89c5064241520bec1bd1aa6031410b8d550fe6030c5ab8ad303e2521c66a89c503620e8c8f488b910aa089c156817d036a03c48c882af80c64aa2112cf0918ee06f46a982171aaa1fcc06280c316ae33544e281b1044a2fcc68a928d1945089610b8d550362030c5ab8cd5074603140d581bd1aa60d2c4e28c7706a61fcc56981dd012e089465183ad1e4508968f488b3127a22c444f88b910aa0e8c3bc86e90afa47640158a39214e4eccb2090448363030c0d88b56842f06f4062913719aa27146a9821701862d5c06281ab0696137c45c884315a6019ca848074842f121c1728d1d1a9906f603a80c316ae06f46a6858315a6129406281ab08d6077403395092016244c2e48511100a0c6c6aa41bd818a06ac569806708d657644178565090e071c6aa807501862d5c56980972a1220f48058851116e06f20e3c36d08c106f656980c316ae07746e391e91946524466a41b18b1a01d2062c22501862d5c56981c7018a06c46a08d63056635541d187f9037a229c45c851902ea4fd413f828723b2328a0dec2b31aaa577c25f80c316ae245445789e71a8e03b40618b571a9a0c848f141b1836214b46a641b1838e03141a183cd15a6030c5ab81dd251631dc08f81b11d0a085c0de88b9055e0d7c198c64d28010abe0e380c506860f740618b5715a654dc8f484611aa9085e0e380c50686030c5ab8025029e05440a98ca31a8e277c6b28a31042d071e0e38d53055e53ba0e3c2af1a820f745698375038e05d4a9b82170152191c2968d4d03e220bc0c4848708c259bc6aa80631099071e01283310c9a191c1af8d4d038e201c1e2871323e50d7e1ba8e8511c10cc61ba882d18ee0abc6a080c316ae2b94ad08d55041e4f7c9ff42af81862d5c15795df097e0acc6aa81c7244e35340768d46838f35540618b5705ca071a159c3752bed0abe56980c316ae07746a987ff055e22e448a82b303e2353419085c90b0601d2159c2b3025200941b481030296151c2ce42b382524e52157c7ff07ba2b4c0618b5703ba137c9ff83e51dfe0acc6aa40c395a60abc02b8d55077633540f187f902120cc46a685650b92246445d80c307d20f9477f839f137a328a19acd4d0a5a3502157c2af15a50cc619883bb19a90cc656981091a9a042c1ee8075094a0cc46a3856900ae355419a89c5070241a41a183c306bd0e061ee81091a9a01d402b8d55066a27141cd910e866b2b4c25280c327210cc608581e902ba1b0a190c52b15a50c6e89b8cd485cb2b4c2528074856728d4b6642af894201d213cc0970da5089e04b8074836306c4112cf0919a906c60d881b515a602a40ba80ab1a6a48d46519251041e453c13f822516ae0884352899101460c5c012839d044e0d0c06286692c8a0c44348857f05be577c6aa83811a822a54451422787062584a708d551cf2354a112c0c300ae0d8c6aa8cd50ff20e7c1c183e4842f2b4c11d87471a762b9466a8eff1aaa078c11282170ff2328c1f4839f117222c442a822707860acc5ab42279eee3b5c523860710ca208432086170c2a0cc210bc22507ba3bfc5698ae51aaa1d1c0ba80a90476089c1d68c77112e2d5c1d18f771dae291c3038865055e208478182170c8108961a180c3018a2d5c5728d5515a605d405483dd1dfe0d0c062822518ee078c8f483a3063622e46518843075a0abc13c806313760332157d1e91162424c0ba8c77041e4c041578d6304fe3504a1a811f05ca351a112cad307ba567c6f184bb02ea3bfc19040c581862d5c1ee83431aa608949f787ff07fa049c56983dd02ea3bfc0628d550642445419a82df09b50c866aa91e91162424c45c88550152083c157827f099e0eb419044cf9aaa47a445c885528d20c8665182b39c9e01d2062c0a903c60f142e88ca3073a0544abf88b9116221544219093113e031469a84cf041e0abc159827f0f8a0a7c190808f240a15946fb44cf899e465c19f91150c5a09e42b682df25e6482c8328d46818b02a49c6899304fe083c14f8279011e031226dc6e9194512ee39c895289534f641e0431ba3d222c40ef83cd0dd2054418d822c81870f0c1a180c289171ef43e286ba88d744d44e241b98372279c29e91d2875f015481c437397f238ba177c10b03d21344939806d120d0b3e1da8964833316c4aec407583320da403a83731a162ad4256846b0332045c16781750a825a7479242cf83320ebc1b9846b00ea04241278d0b1a1a18e465d8ab503c612b408b868f0e1a0b3c4ce8d0f0bee0bbcb4e407586e6342c55a84ad08d632ec1d7819913e207c41ba8075092e497c9c1847302ea1c3473c8d0e88e7264455c859d021e16e4021446b875e20648da8198875f11ac1b9c37324ea06621b9c3730332) (ReplayFast.packedGroup 6 0x3b94485886711160b7405e8e4504d6138a12cc0b11f7e020473d8a6b019e08ec1518f371dca09f4485886711160b7402693f5051208ec012859d01a2013402a8e7b1e6e1df475484c52ae902067df8f370d66033c1b48080819f013479b80f91c1e06aa040cf371f7e3dfc12f804d01621acc1518ee501023aa412c886711160b6c1ef8f97052a4fd2040cee51e6e3efc7bf825f148e02c4431887b0102043c02680251a360282058cfbf009a0094058823b1f82180c77280cf05320a8446a827104fa09d4103803d0dfe4c0443182ed062e33f44468f65061e0c3417393211f7509c606782a101620134413805521ed033e79b80cf1e961132067cee51f8202c411d8fbf052a3c6c067804d1e6e291c43194710f8e3c32067c295019e3cdc058804d04ea026418083cc819f02c40268f6304e24c0406783b90531033e0268f37019e024c15088d50dfe0bb41ab427181620dbc13a40cf9e8e0a5422640b19f7e013479b80f92c85013679b804d019e02c4125cf0913a902c6067804d1e6e50b4ac6920f1bde0c64058852d048a0ef492940cf819e003420b40cf882e01447d2841b1c89013620b82a504763b941518fa503ee01347bf826d04e23c347228047105501361528fad04963e941a1804d13f50206151828901020af2026cee503ee08ec1518025007a09bc786847f0c420134802879b019e00ec09d8ea8857b3c6c4ac8fae854b27ec15280bf0d8d0a9677289fb1e6e0a947bf82510356014435942a5854a27ea15dc31706564ecc7b242a59dca3f0430582a31f4a3cdc09f8ea900760a942068f0c854b4d54125d26d07263cda0fbc60b1f81067e00b8148819f494415180251dca3c3411d8f371efe09cc9e08fa526d621d4437889310c6092c7548017057a033c7b293d31f750656247921e80f3139483c807906a6067c8ff92e505f2058ca3794d9032a3f4203cd1c320f213940188079054a0d2427081f6854b01e42108e0480f300c427a80791c9a10841a44079a38641e427284e100f1080e74884f51ddd067e189819f052a00c20cfc31307364c541a1829b033e000c807419f89ea000c777407986d201e20cac203007a40240a08c8280f301e4189907903ee13d4777828f022e3ee422383490cbe470c14c95771d4600c41a992e5033e19e415281951c990a9612981ab002a14dc05741f780f20a3c753865f006241e41478ea31d663a441b48795238655dc1a9819f85320c4c972819f032b27fc01e81951f12320a0cfc37721461534190831b10d21aa445683a507ba115a03cc28f238641e485184e50062045c1a1839b05f2067c1e282950b6616c42a5854900f23acc74f8ea7201e3a5c36b844700060c841a4854d10c617342e581f710f6184c4ac82a3054a4494ae482ba80f3470c83c84e50062067c1e285b10a92152c2d9829505f20a3c8518117068613d47dc8f6f1dde3c7c1fb844701ae000c19080790692393443185cd0b96385c43d8f1312b20aec6c382a32b9100c608b803105420a6c183907923864b8c653403186fa00c408b834305424984a7394eb075a0a6c18396e906d22bfc5d58bd5173a29740ef83fd82a209e21bec031022e0d0c11d82a124c2539ca7583ad05360c1c98b86cd2dd2271415f861b0b661f2c1be84530bbe2682018c61f022e395c22882a102c60c1c851966510d6212c07d80d700610086010807487f74d7c14d43e98dfa2ff47ed86fd19250f9608583fe87ab5ab4028966e80c30094008801b003a01ac7038060879b1dac7c58fe8857b0384a288f2905790e0e25b8d1c870304ec01f813f004a02142368eaa86ab00fc09f913706aa0e0409f8460870301bc02985712de2196412183c5015e2bbc4ea96e323390d56085830b0da10d267e184f51d510c862a69046842b559482d8482805f56a410a8309060e00343b0860f005e0c840f48ee921f252cc0ae81d5193a57bc77843218ec20c1c17e8309042a00bc307800d193a147c1aa8321053223543758292866b2dc405a85390a622d7a190c321054100be0068761060e27f4272860f03aa188c31395b10a3e0cd410a96d106120bf414c82a10da22354a8a967b052600bc1bb93fb27c23ccc1eb83290c1607d497d823d04a6387a19ac00d03d20c9e0d089e329cd085638f8307001a1d844fe82148643371499b8d9a8637182cb1f42e583c6077c52542b381561a348449188855b1484748422995f60b24521422793aa3cda112c117063e1634249421f89f2138210bc6cd01ff12e407f41eb96ca139c07191c282670f1409985ed0bd65b8c0f5821f04da0a8414c88d5263a4c949338216843f087c1878a090625087e0f581330bda17ac9a6932505420a6446a931d0452085e10b810f218104ce3538977097a04ca0fdc739202d04ce0dc813304da07ec112821f146a4fd41458c7d0bda0f14992422583f604cc1e2826d26020fec15082990a3e137498e41fb973604ce0dc8051037227ec8c2887f227204cc1e296990cb21ee444092f5054106e6983812f001a1afc02b94eb037207ecad886290c1e4bfc11b9193274246a410bc3c528ed07ee0dc812f0a3e1afc01281fb0a2e0ba43d38215a206164a0fdd4eb037206f4097851f0d7e25dc1e282992cf64c720dec05713fd06e6a758057001a06e4b408118837353ac00c8057001a39c2097c6bf004a))))) (q (q (q (ReplayFast.packedGroup 6 0x96c79c80fb26ce035c79042e1805e312a02cc9ff060a4bfc1b982e100b2096c79c802f26ce141c1a0807485c30dcc1828f3b00b20b84af48bb886e70c1c239811713fe0c1497f83fd06e638841a995b487fb141c8e18aff14ba07741a183ad077255545ce8bab07fa2f52239c11713fe0b84239802f1c8511ce1dc8295060a555408b82e103aa141c4e280db21b2454440a96ce88d713bcac084890942186c52d43419c4e3cfc7a08e991e760b84835825b1e4256d418b8340804b0094a814325804a0c92199c02506651186012859c818300940604453804a11ca228c0250dc51136012873085d700941754447804a1912044c02501110c8e012832288830094b274431804a18d20cbc025032d02b601280ac88370094a8d431d804a0c720d7c025035d106601286d482df00940b7415f804a057a20ac02524611046012962e881b0094b6c43ff804a49521fbc0251d150f96012959c879b009438443c7804a503a1dec0251d750ec60129624874f009499643a5804a4e0a1c9c0251a710586012816086fb00948a64379804a55021adc02522590d5e012909e869b00948024349804a17fa1a0c6d7203e4eca12bcf251d8e095c713433da9ea306a19ad4df057e17e400681191d7e156480b87392875096623d8258860302040d5404583f618a402241fb83f60e9a06ec80f26de434489880dc85b706e429f424daab613fa0cdc13700b904160698e5481df4e3c126407d9ef219ea036c02501dd00b6006807d005a0cd408b8c88805b009400692a7086206cc2f18f1d04da556c03e806d00d61af42d985af02c24cac802802d020a222421a84d31ea60c04368407da866198c03e9185067901f60d9826d00fa11a4218407d80da01ac35e81b3004a01f42d985af02c2471c3ee872c80fb06cc136840700da01ac35e807d022e0034012955b0ac2066a03ec07d286601b403586bd1bfe4cdc0c7833c80fb50cc0068a132bc21af40d9826d0d8e11a450a955b004a3be42ce82db2a9601f4396903f206632c409388a111aa16d484e407d80fa51aa19ec00d04e90cd60d9826d001a10c40358335150e0e046ff4335836609b434c9239090a0094036833d001a4a9c9078334867b0f9439d9042866b06cc13686992bc207b426a8f4508320cd47d3431b807a1a64218956483db06cc136869903da0c6c0068015007a559218dc01f03d90086281802084db124425a803483db07b40d9cdef102a06cc00692a70d8a4dbcb698b51191106ce258805b0ae206cc00c809b0acd06ce08481b30962016c18d83f3102a4a9c362936f2a32465c13681f886573c447e98f6d14223ac2192c06d03e201ac755431b89620c6c006805b0ae2026c28f84411fea13aa18dc8150d8a5b4cb5641b383e212c4aae92250c5e06ca106c0250ad645120fbca5722da298a0b6c20d03ee21a42f2816c85df0f1c3644195812e0652176c3530b6d0b9e3bc87d885bb078c054865d07cd0b6e006923722610af608583248577161499e42a5804a3daa13dc00d2b3109c62cb83b1101909b65c6825f95ee025cabc4259a30a09d2124c023002646ea120c3c50fb643b20ffc1ff04e908f61b483c305dd007600e806b157257d41bc4219878a0da4187830d24fe43b2101c35d105907fe006805104e507560ea820303fe094ca0541ff9c9a13d470241d583aa080c0ff917d04aa502a0ffd68b068201420fbc79506350756101823d2815067e2b28d2d22c618620a6c057167504ce03d894c81c71f0c35b40d1a99a33d2067c20f24a230a205ece3101b502363588f58810318e431e80ae80d3034c7e9404d8ca215ca023c27d015d01163ab8707193e0cf412440359e6e013402380f91c8a01a415180810c4e4fd4ab48287011a18042f6860f1f863f04772803504a61054431886910de24b405e86590e8e1cdc06795c7082252b4786804505860864af9831712be3d945be90031f7a13941a4813d196d033e0238f37009a03e472280810c4e01a40468ee504a602f40d586591f82183c382925106b604cc24d8d20817b3cdc026804701f23914040862700d202343008ee5082a218c44682530c1e3f0c9fa8289004a3744adb82bf0c36006402f887f178e0aec0828ea8811b195415f81d4810f043ca2840478102021c7bf826d00d201343139251295a0b0c9fa8287019e3c3405e8e45008e0a8c11d8f37005e0534772841510c621bc10c831710d224b47e18fc1164e4b947b28b7d1f7a09ec0468e7a819f01a404080871efe09b4026925109ad021e02680810686021c0348241229e0a2414584810d4a013404080bd1c8a3cdc1a180cf1dca07dc20a886311d2189c012850901823f0c0cf81ff01a2096407080e31eca3eec36b84cb0a761d8a12cc343019e01a4120914f051201340cf81ff01a202047728627004a1a9414580c104763aa41a48d80833f01340408069068602f40cf4241809a0d0cae380cf809a02040348273017b25ec9e04069809a020479b806906863c24058800d00a23c2479b8081009a01a41a180b104e64c0418b8ee504a207dc722841510d222741a687470c4e16f4a0440b181f24f9c3d040699efe0da47bf804d27ce3cdc07c80810482189c9f1958d1bde554418c85390a6602bcb4186491716348c03440818d8e3cdc359808101623efc12c8f37089a033c11d8e7b0546) (ReplayFast.packedGroup 6 0xee41e181bc83eb0ee401b83ad032504ae01b807305a206ac00b80af2b1a04ac0e6c539063104ae01b807305a206acac6837703ba05ac00b80af0fe60b341cd861b022e061cb3b92d10416178437c968280e7005c01b80af07360ee41e183ad078a06f452b819303621ffc3bc812b14c601cc0ef87ff1162255415d94e0825700dc1e183b9037a295c0ef8017015e1ffc1e281b1075a064c4ea839b00e622c44aa94e105ce0d0c09581b328ad01ce00b80af113e040494c87250e520b7ca268a52806f0ee400b896307860eb41e281cd006e0b4c2378b0f0aae2ff429c83190c363044055849503ba045c04b8e4f00ce450201bc1cd078a0eb41e189630736005c51f8a6f150229b453f896b0ffe0d2c9ff81df0ef2054445a88b9116222cc43c891510aa22bc44f893d23b24a64173817503ea082418c858523c24a3c84d89d908ea429c3a78037106601cc06b90b70cc21bd4845837b04c9082630d80d514e629e44e9811683eb005c53f81db8a6229da0e6c3c5075a0f0c1cd8017058e0b242ab822915222abc3f981cd0b821c9c080895505ce43640ed852f0631076e16482c712c6186c551820b1bde045c9898aa8839b0b1c00b82c9155e0f142ab87f3075a2a441e18229073607340e8968305ce255408087292b562a120e8c129002e2a5c089831912fe57140a490eb03f22a1407c851d256216bc78341cd87860b1c11483ad05922a440a883c50aae1de400b8aaf0fe6258c1cd8353150a1ca4080884f12aa0b9c86c81cd13da0c646ba928f08aa27620e6c61b01aa37bc08b8487136907260dc95e082031de41e9889f02020aa48ec41bd95ea2bec1668a3c83632edc5c482cd14d1064e5cc8b75059a295208ec7a914bd005e08e8017279d05be2468aa282632eb416c8a5e802f0db400b412f825e06aa00bc16f229e49440988193002e1c120c9c28b04560e9a00bc01702de49440c9811d0979064e40890ff15c64f7486894d31afa04ca0b7c131002e4044868816f10222b8c0e895a705160e9a0b7c11d0972005c808816f01f2381cae382c282df005c20b4131802e1daa022c30f010e0c5200bc017008a0bfc14c8017008a0bfc181811d05120a1c04385a105024c92086c1b72a29011608e80512555005e00b80450621005e00b80458c1e1c1c02283c1263d005e098810d061e0a541e19337002e57cc76541318e260f14187410d823a0144150830b021a57cc197410d85360a2413f94e71ade005c89a811d0c52043443f93eb1ac64d140a589c501e2076c0f8813100b2149c0b78aa705aa2b720b7c2d305ae3372098cd21035615447f09241025f28f416c8afa823b0afc08e80150536047400a93cd02de1afc5c586e7054219242fc83930eb60734097880f041a4c5cb7581930262186c28690b483274f3408e86bf02de1b9c5c591f500364c5c32485f90726005400f812f101e3f1c0c9416f802a1afc0e6801f101e16940b740b9827205046e58bdb01720e24847416f9b6e06c208ec80f006a1dbc815811d226a091416382d314e6122408b411d806a11ac08b4115890e12543b7902b16f503fe08a80ff07e60d9407f411581fe2bcc57685350a5e2b5c570836503de519a07fcaf301fe14e457640ff822a253c49c8901151e03fc57981f107360eb454f811d15e22054811816f0a6e2b5a0b7c4b1159a2b0440a820b21fe2b9c2b291bc823b2ac40848a4f03be48fc45a889b023a22c444f88790ffe1ca44c389850d5218e429885370eaa2b8456b81bd025203540898a9715ce4e741b4906500c629a469082e304d218340b741bd893e2b020b7c63902a6077c596848b15961a2c344905110ba15dc47884c70a85045654780ff15e60e6c45d83b91562538445e81df15da042452740ff95e60d1c5588af3068614e41f98aec81ef0adc865407f83c6292203bc07f1016000473487130e160c2403b82db1a3a440c1a981bd0ebe1e948cc80f71f6a121425b40f7815a12da03fc71f0e26073c03bc05700ed01ee2a682ac80ef000414c80f725fe1c7c385871d005e0b6c000807f2962377c03d87a50f5611241de8743051619b403b817d0b5603fc85f81bf0aba14544a640ff93aa03ba03dc07f296203dc01782db000203fc3e991f50f0205f4902807f1e861c743858ddf05b601ec10b943f0482045207fd2050e161c7401788410f6e202c10b80ff02de30e4882416fa71e12f42b740ff84ee490c92889d5085e17dc79740f78e3e0bf4385871d005e0b6c00093710f06438c6e28395059e08fc0e4841526be11341fb947106f216a446c844901fd01ee16d8449086205bc20380fe80ef1b4446a8299194209da02cc6ad170a4d82000c3c3000100260a9827880030da4000802f001201dc4ff830505f24f8407b832927f60f5c05d80d710d6212c02c81d525d10166194802f00f207d2004c001005e01dc02c8305052a4bfc9b292d527ea00241dc89d480130b6c219400193fe253403b811705c211ac02c89ff060a002403d800102663ad203dc30513fe00242118e0480130a5403b82e100b227fc9fa93e7022e1c3c2908f9d09320874104807b01a6218c211887b10de388c0048e1a85c327fc14a8243088a253203bc07713fe312a03bc0771d8e0c1474c802f281607d417c8f2080ef3b1c97f830513fe0b84a058e991eba0c84435884b00ee)) (q (ReplayFast.packedGroup 6 0x6de40a8284804f06c40f891bf198e04a445288ef1a86059c0b28461190e009c9ce410782a6317c1e88aa111ee08b48c180ab084e538c65c409b836206dc0948a97036206dc0ae809b198a03542fe8109166a07c45d38c5f0686044c850863f020e380cad48fcc820f2e9c0d8815d013633149ce80630c7e17f466387f30e52042412788a501aa07c465f85091542045c0de8def2046193c3ea8107219906f65d381b102ba026c662939d00c618fc2fe8cc70fe61ca4084824f114a03540f88cbf0a122a8408b8487020e2b3c90e8cc31f1a0f62083c77707a212fc27c89e7214623ec47e88af119621e4805810704d2099c862861d2cca084c20284248137576441795df0e6e13ec3d1809b273906de03a81b706da364a0dbc1b1259206cc02888830f3d06c608b80ef154254040e38cc7198212ac0f2811704da1a640db824f23c6244c80586ed174e019c06680a3015206c460741b7aa020db435e41b18d522a8425589cd139e46940e48c8723ce331a0d4c9690799069e008801b03e20d6a0d2c1b900a212f4722411da47204720cac1dd0329068e1d082e683270da438b418186a20baa009c10b002505ee258827a82bb04240be415b805e38e20acc10b0765055e00b92468097012c0044155874605ea0a2c3a30d690476268831c81d3128c34140bb8e6e26ba009c013135100ee1b4836506da0d4c00295a9021212f49c78227078603bc14c8705022e491c3668b730c7e0c02002c00503d20da41934005857a0db408e83c31dd205640ae8157021606a4a5980e9021207a40b58155006a027c220814504da178c36d935501fa10fc1f685fb0a3e0f1c380843b09ca170cab68005065600ec81780ba82ab0f0c2438ee9021606a4084826d0636432208ec3c3221d03a608581e902b6069400081a280ff27b4859807f0b1d024e56481a6810f002462540798d4a529202dcaef0fce02ba012c6a3004900de46a80868013016c1a98079049600dc02d809300121a5c0c881cc8013016c01b80790496024c0e882a1011e530436384872ab60024119824303a606c416687f301d20554a308dc5072e06f45d7814f037e15e40c08319210203c408e4181801201e412581d3059a1b1c243861b1752483408b411d806e016c12580792982024c0d8857903a607443f9800901520a8404786c7090e14bc7af82af0239055601b805b00f2092c04981d1298206c43f9800903a602a416682a1011e0a6413f88d50d8e121ca6381910632518c29a9683022e16042978f5f023a018c93840e9801201e412582330486074c166803700b6530404981b1053209fc46a86c7090e556c16f82fd01d21844b4696190ac62ebc3bb8181298e064c0c8815506320e140f283f4830332b44ef834881270a8446a8299254e205c38a83590d2e0fc4a6382fd05e20bcc30882aa80f3092c049803711aa0a848d4958d036e016c017803705320a8498e818106260bc404980792d0607340be95da839b07340e8c009002e02bc23782c7155d01e602d802f00f106de00b851e81cb03940ec409380b600bc01b8017053223540858313012607a4058d4e7013e0d340ec851f263a0bc41ff810904d9024e28f8f2c80e7005c32c405b8126002402d82c9006e0b440d58d2f00e602c44a64073802e002402d82c9006e0b440d581b72c5a074414c81f500e60c3c18a80e9070d07d6004805b05920b440d581b9006e34bc00b80af193a14e40898319036605220e8d50b1b720cec31480c0836f00dc14c88d5002e147c149405b806e0fac02d40738a3e046480b91931b72554a02dc05b13aa06e40398093036e16fc01b80b11255024e01b80930d7a07d20dbc037028901ce02d8009058e01cc4b181b703722ac20dbc6bd00120b1c00b8073155e1e440db83190a6214d42e081d121b107d6a8a82a0836f01cc4b18009058e005c55781b3259214c42e04073806e0faa02dc05b006e01cc1f58a5680e7090c01b88d52756024c8ca822f2581016e00483dd058e074c4ea4009801206dc121805b002e01cc53f95c503b506de00b807314fe002401b824b00b634bc537834b03722a040db86291f0e16f47b941b794fe091c0d9853914f5016e039824b001200dc0fa8a7b0c3629cc14c88d5054208240db8117091200d402d8f38836f00bc15088d5202e51dc0db91a884132054aad824303220934b1e86e128e64bfa0fac01700e6045629c8a7e80e7092cac68073002e14e42374105812641fa039c24b001200dc00b8073218611bc08a81f50322546408b860900ce18fc08241f5822a0024169803700e6430c8c9818502574bfc15041158012090c169803700e6430c125861b182202ac00b846f030a2c3c0ee8067092a06e42ab8117012e031c41d88f70a6e274c0ba820b182d01ce125958d06310026004812b1705002652880372186275430d8b7b0156205408a81170012015c73481bd2d6e15145c04009806e430c0d880372186045c00b80af001214dcb414009806e430c08481bd03e229445bb81e313aa005c0578113041645ac5c0881d001100de00b839b006e02bc0fa820902d6054403983cf14a207741dc83c513aa2ddc0d887ff041a2e0c30d8b7b0156045cb5b818704f208c42f0834302361be410bca9702e9083601b812b802e0d9a039c3b903ea08240958073059a0f142ab4209806e) (q (ReplayFast.packedGroup 6 0xa6497b8e29083a503408b8253030d01ee02d870f029e04dc706832110d6212c06c807b0d8d036670281731c8d01ee02d81371c0a39240a7800502be087403d86a901b213940b040d99c1a05b431d8e4d01b2035c17e821f1ecd05869db82db032216ca0afc05b000a053cac682db005a057c12d8af901ba389a0afc42300b6563409b814f000a057c387832110ce24a47e986a902c2108c0694161804e093c1d1868082bf016c1a9815f0486016c002814f2b1a0b6c0168af901ba3b1a0afc02d10fe50320a7c05b0002532206ec02d137a002202dc05b002a0464407802d0ede0374324901703f61ce43b486e505dd016e0a4810b029e00b402d8e710231016e291830b02be00b402d415f805a00240a7c69b0402541480a414ba62e059c9af411f860a00c2088cabf0b062932083c185166d03ae0c28b0e805b0da4016409d822e3cf2016c02d099101262558abe800f018c001ce39000e000a006c0190011001e028800d1e4a02fc00440039c723c9420f8ed91f0a3e1cb5680f904ea0cdcae38f7d08be001c7fa8003013a0122003c65f04aa001c96e40e78d3a19ba06fd245179a075c0ec40c99412013205dc4ed010b45ec03a404d821e044c02592c903e20424703814b218e0b041ad80852bb2380c88190ff2b962c7c0f987d30fae02ec064855f009a3e0a064cb2f01ce4caa05dc0c90176253471d80e72c4e139a05dc8310dbe07aa042c1f10096069c9648085243a103c4a68087801a1562042c04b034e4b24b4b84b7010a012c964894d087a461413a81f10096043c1ad8249010d0216025811303e2043c1ad8085017604240d392c910624b544e180df0b624cac21b87df0821037e32c81a725924b540f8810f06b60b0486380df0d4a355a06fc8312c361cec04187ad053902ee96481f102122044417809b2be60cd425b932b038e16c2042c30b009607c408788d506b5012e0f88109027e00fc0d9804b17ea34a4089925f2d0a111c1ff84b7163e125c1c185d927ba16c43ea87d308220214990962728bd021625b809300a23e2c7f48f36809704fc0d98e37007e042404293dd21fe12dc06f80bb01d60d54089806f00a6558402885b10a9e03f47f590110d42012c0c640eb810a43fc09f81cb1c6e04241928165022653ac2d840df827e021410d93dc8177045c04290ff007e042408980bb00a605840af85b10bee0f1479740bb827e06cc0288275022e014401f8089aac23222042c0df039604fc0d98051026a38dc01f81f102121f543eb8819102202ec04485cb01d61214042838108c2014c8cb81070c620f52083c1c504be07e2075c113007e01540b081f1026a037c3eb813f01760224ab0841908d2172c40c880b0fe2053c71b80f10212013485a8dff049e009c2fb88a525f20f9a044c40d00aa022205dc80b007e06cc02881f1021212dc58f81130b62058402a841681370624313862f0ed9009e0d880270176026c2ca85a2813706c404d882f090e56b455081c7102202ec2b280eb0212093c45281f100522e9c0138cbf0df6041c65c861b198634ac7c68c0f1fd64d7cb588fa109ee247470e40bb8362009c05d8cbc81d706c40138cbd01d602eeaec80ba81d706c407584871bde193a075c111023e06c408481f10b62044c8b58c5f166a32fc5508029174e019c12788a5020e32e430d8cc301d632041a18b8d181e102c6ce94ce823f06c401381c70bfa3342088c027036204442fe82708223044466181b10212093c4528029174e2a846958f8d1aca303a088c1b1004e082c2d14107804e32f42018aa10156045c0148ba700ce06c4084824f114a431441d88df08ce1f3c0a98c230a1e08b2075c029174e18f43548aa100ce06c4084824f114a009c65e81170136071cad6882f198e34ac62f84b71f1a047c6079251050e083c083887704cd00a60138cbd005202ee2988cc48137331401383da805306c44088027022e07c41ba8039031200a47d681b7092e02dc3528991064a59e2014c1b106ea204401480398c8e4e5a014c1b1004e56b41ba81f1022e062433a806104ea060cb3c40278362009cad68039004e1d0c0d88aa1022e331492b936d279200a410795c7181e186c0548885198500e60138743036207c4176402983622a84327817b2a3d009e0d88109013606c40138cc3001a52840c840278d52193c0138039005201d201cc5fd036100a601381c70f3d009e0d88027102200a401c8737036251ec04d40398b6243fa014c0ed0361009e0d88cc5004e32fc06a80ba804f317c39486a91a56331c0138c0f0d1e0f4408b87770c7200e2013c09b0362009c3ea87d701d600a44c88ab908c204449ce40eb836220446c940bb8a6e01d2013c027197e068c0d8809b036e330c55081170c9e06f405d8cc50ff618e415990ff1972159491a914f190e17dc13f8c8c817706c40db864f022e3cdc05d84b6804f06c40139133049d009e04d81b127ba03540db80ed096e331435280b701d6009c7f541a38362026c0db81a31ac2045c25941a3837a093c21381b101361a9405b8feb081202ec66281f10252009c0d1925113220d5c13583e4834706c404d81f111de43fc2d881a30832516a0d1c1b103e2026c7ff8218804f06c487f856503e203541e58027237e01d46438855198e256c0d140bb83621a94928914f06d602ea0dec1090361) (ReplayFast.packedGroup 6 0x412a00fc005002a001c7004019800a00b400c847d1bde09b200cc0070231001600f8005000e00b400c800900424f9c7994021800e001408c401f800a001c08c844b2b99001600f80212b361a6400a803108d20014af082a1053600bc2d98113060e5ba2017c007005d00c601086c6805f00540d689988043001c00a82a1005e0f14010402f802a0a841828042804300541fd8049005a007c01e8d83086e0ec400a82a1060a007c0178021096200f428f80150542016c6b491c300ea00c48bd405b88da062c5e6813d1ad1012600a8021054200f4360801f08d212c401786990fde0a6c045935f0716130c2a986850a4a14040e7403d803e1a6400a86e7057e26fa010c01f0042203c8154021802a007c01a8021054200b41628d83000a001c34c83050a3e00bc8cc81d509060814b748f530a0e141414f85af18f214543d640218c36007e00a8822800f018c00f80032b1a008400f81b304da1a640f6805b000e00fc0168571002a00f40248b93020e2aac2608c9103920a6c28d8cee8093127401a804900f6005482593f1053501ee00a904b261e00646444049893a1a6400a802d001203e40e4829b1ade09fca318251003255b201ec01f03da016c0d9802104da1a64003803f002200b42b8803d0a7206cc0318049075a1b42024c02d015e127403f801500920b4c03d8809034a0f141219131062a356c11a407b910e2dc48b64049893a29340888a9d039231fc579403d803e07b401081b304da1a6402d8007007e00540168049007a00240e4829b1ade09fc03d834b05a62baa03dcb0514c62fac8948b9e80932e4c024834b098241ea024c4c1280900f6016801f036607b45c9805b00fe0084003803f00c600f457584a116d22baca84900b116e0f9c3f89483005a13046578151228616246b58b71056a07f201ec07f06961ffc162818703ee2c14b6f83e68043007c0f681b3016a007c03180030042007c0f69257005a0122010c021003e06cc02d8007007e00f427291c30b5616cc40483c5242500f6010805b000e00fc00f81b304da1a640f68075016a141c2828b7f0a2a1eb418a4021803e07b40d9826d0d32008401e86330b5202d2024d58d171900f6016805b000e00fc00f923908164bcc47781ef03da018c00a8003171a16d415040218c4e147c060401f80b6001c01f802d0ae25bc400f826d007a01241b6807b08ee022484782c5010a028422192450aaa0082050c5f30bd610d4336830705fa13640b4408583aa01d49c98b7f0a0a35a428a896880f700b42b8805b000e00fc00f803d00920db403d82c5010a147c0178d6903aa01d2042c07b090e007c01e836d0d96483c05a407b80b6001c01f801f007a0db4ac68027049e045c03f834300c601ec82a8ddb0aca02d401080750a0e1c7c05e404986da021401e8089014214e402440a1803e09b40428089090e120401682c52b1a00f4013805b022e01fc1a180631a4a30a431f87ff278e08441a98c6c8113563401e802700b6045c00f807f0686018c03d808920a901ee013811704da00b46928bbf157601ec31f87ff0152033c9e340898aca563401e802700b6093c08b801f04da04e41a18007007e376c05a802100ea33a428a80bd0352141a042d58d007a009c02d824f022e007c13686990686018c2eb84850146072c1b6807b20aa13cc29c819e80f7045c6928a23157500f600f826d002a00b401e904b1f46002201ec01f04da016c003803f002a01ec042803d005a016c003803f003e09b403d808526be19b409c814108da037c847814b0aaa192c81396670a06073a042c015005e06e485e8fcf08da423c05f814a80f7005414d403d946e00d200fc01f0079013e05380cc807b00b430d8815032244c434b80092769007e30d8015003e147c15080bf009d001e003802d00de014cb7896b500120222003c02d00de014cb7896b500125634ab08571002a007c01e85bd005e1a5c31281b304da03f410a800705d218c4261917a807b005400f851f005a01bc02996f12d6a0024ab0857100f604fca05803d006a59d46f785d71ad201d201ec02d00f6005400f851f054201bc02996f12d6a00f4258804f81720a6a01ec6c10d7e00b403d813f00de013c8478015003e147c02996f12d6a0024ab0857104da03f42389245222200f203dc015003e147c016806f00a65bc4b5a8009009e15c41a69561036609b434c80fd081a110c0dc803d027634a406f85550a0202ea01ec015217a35a41538084802b00b400a803d0ae2028402dc0050d79005609980b100f6036436086bf002a016c01782db005a360c28f80b30962420c0008313000a4cdc864919902ba43fc0f880e520b24de2059c05b000a016c000807b01b2005428f802d1b0604cc05886c10d7e016c01782db053202cc06e8313263a39fc1c787ef2c3649ec06d8f3a826704dc02d40b180b601ec01780d90d821afc0588001016612c482f89bd2b6e04dc99b819b24ae40d2058c05b000201ec06c805b005e1b0435f80b120be04dc99b817d206902c603d80d9002a016c017851f05324c7446a802d1b061b0435f82db096a04dcb7485070a0a0c4c73f838d071e1fbc2dd961b038602c493d40d9ab1a016c000803500b60b6c6f7803b01b20dfc2108e3e81bb00b4059800881b30374982407b82be1b1c099815f0d8e01ec02d8001005a)))) (q (q (ReplayFast.packedGroup 6 0xe0b4802d1dd6002c00182511e79012604d804b0186012405d80ed0a52021204dc04b0136030a025c04901760354042804b0a620302025c04901761654aec404981b602f425080a502d203040f881090a76036c0058067007a02f4064804b00920024b36902101f24aa2024c0cf01b601240059509107e20ec43c88f7230645ac213811929a6099c928815e814b042406780db03ba0294061800b00ce005c94f80cf02a600f4024857901b602f425080972a1220ec41e88f710a2279c0bb8719097e03c428240a589ca14ec01e81090332026e29b80c08097012c59a80db019e012406f80bb0182025c0ee87f30156274c0a9842911f623f4480894b201623744718857032a031c22d84652566097413087c90f2a1d52025c04b094e05ba005c00b01362edc01e94108137026c0d2800b0e8e05a40168ba70cf214c45d6815d02124b44746409b976214e4005407182a20484013400b80e2002ca204071815e2ec4417803d176e295c0c28afb03ba07c40d2819b174e025c41b8071016e1a948d28b98801702bc39b809b034a295c25780af2bbe12fc09487370016071c2998063176e2eac925926515f621f45d7409b976207c41df400b94ae02bc0e38bb702960694a2095df097e002c5d784cd0a662eaa03ad455095101963a380a4809f019402740698756373201ac05b0069017602d926c807b032401e809b2206165c2fe80ad078a17f48818075007a0d4c1b4913706da165c40591712d921eccb71805d0efe008c99b8443005a39d4034888f0e9e439a056d07919620f14189403d90b2440c68e803d0b9a01cc056819d089102a68bd824f02ae05c2052c63f0365026e03b94ea801f003c67a8aaf0182029459d809b183a196c013409b801e33d455780c10136029459d81b10aea359464a40a792e221ca052c0c1013606c4557800f19ea33b433587b5121e236c2c080d1095e539c047845c801f0534060809b19da06c40548cd70af6200455784af02d6025c4eb8c1d078a359464a8151210203c4007814b053253ac1b482030432156c99b9566801f026c676857b155e025c060866b0bba243c0a88801095e420407a80f31226402c46d853b13ca032c0ca80a5014e0314339800f08b103162ee890f11b6455c344800f08b502a62cd924e8137042459d8cc5013632540608aaf0aea33d42cb91028137059c3c6809b299e047a04dc0c1013633d466281670f1a2abc6b28c1d0d1e02a432d83f9167624bc84982b104fe0e6204dc597018901ee8be86af051d012e06f848f01b500ae94c802b05be2602023c17d0c7e068a00dc36d008e006c0f895d9105e2044ad6810924be01ec04d811b0096051c205812520de1b741a285c50ed643c41d3814300e6482c2d8404b83e2006c025811b8292043c1ad401b802e006c011857100f659e2023c01f03e2011c025811c808f07c4944804680f7576407681290379011e742802300c656b40e482f7008e0e6c026830c808f07c401181cb02c256b40e484fd2bb2159441784870212011c5588c1f167a325c05481dd02a2046c066404783e2008c0e581c92bb215944178487102204240238a81016a293c54f868f22ee300445c8637115e2394a0090d111061db480890f106fa2b8456b829108c640043378acd086a2b9a023d5d90aca20bc24381f10212078c0e6804300f6011c05488ff02a2046e69e883b01e208b408d8146839b078caec8565105e121c08482d9100645d416e88b9163a4a7461741cb804a114a0e4c32329b10046008801b00d60d6a0e2d14f00e506f661e8665110106e633c8f3e836f4d140038656836702040d24005800a0cf20d6c00505c906ae00283e88353001411241a7800a0f8a061c0050185069600281aa834700146b9419f800a15420cdc005215106460028390831b0014329418b800a115a0c1c005092d05f6002915e81270014049417b800a124a0b9c0051a410166002805882db00145b64169800a548a0b2c0052c710586002831e82bf00146344157800a40da0a7c0050871052e0028156827b0014ad44137800a25f2099c0051dfd04be00294f0825b0014a25411f800a3fa208cc00517290446002938e81fb001454d40ef800a32ca072c0051835037e0028ccc81bb001462240db800a2ab206cc0051495033e0028b388183001467840bf800a33aa05ec005198502ee0028ce48173001462940b5800a2bc2059c00514f902c60028c088147001462640a1800a2c62045c00517f5022600289b8810f00144db4085800a337203dc00516dd01ce00284b680b7001425e4051800a30aa024c00519e5011e0028cb48087001462a403d800a12f43d785972dc100c6577802f8fce011a016c0050cb1008600280ee80330064002802116720b4c525402185ae0b545214019800a04ba00ac00500e500361b6876a800f0144002c007001a00541508019000a047c8254019800a005435481170032563400a82a107360a6c13f8027022e00341a1802d29ce53ac1d6824f114a0f84458889f24f2019c56091d9152500667198e2b1c12197c6fe86b8801b00640028007001a0464016802104da178c08b802f025a312a017c00d005e001c4cc402f800e046402f80868043001c00fc04d02910036002800d002a3fd2006c00d0c6e585c016801f001a098c355400d800a00540168069001a) (q (ReplayFast.packedGroup 6 0x10c02780868147028c056803d001e029c08483690226444c05980b10a623122059c531162902c605180ad0226003c05383692226076c05180ad0226003c05383692226010c8e285311849028e08480a2815b14dc0ba40a3807a006c0218a7f1636315c8e28c2c812b313c04a80aa811302ac628401b81120eb400d80a30a6605d2051c00f014e02861b587192795022600d808b0055006e0508c290212028461480a30086006c050824f0cfe22c444f8811001e029c1b58e85066200e41a480ad23b2012c4ef81bf011102b600780a706d600e419883490142028c021801b074630d4610867f117222bc13f88c72306309c228843501cd028e53880a18146003c053836b014229ec0848811038e139487f818301920e9401c85b1222607c4008811d08264caa050c04305b2008405080a3836e05d2050c01b0086129c16c81e3001e029c1a7839f013f012c0f880888037071c00d8c50810f2c5c8e28c288087021c021803d0146022e1e28539013d021e00780a7010e022c3c880a10156028c05c812706ba14dc10b40a1801e029c043808b06ba1e44ad6873901464df4152802a810f1e4404380ab0172028c29b8175001e029c1b48a97025214c406e4087862e003c0538375010e20440f88039002208e40ff408986ea497c0e484610235021e3c8800f014e0dd4051802b00a30eb414c8201054100ae033802b183e05840258051009e2c72028c043150212bc1ce8a2f185d00ae055804b014200ac059808701120142015c0672166012c3bc800f014e02c425780ad161e0e842c291e3121a243c1ba889f10a224f401586f3219d02b63bc839f236602b2058c0672166012c3bc898301d229c2050c0ab001e17c40534067a26a019c05080ab8a7202aa050c00f014e012c8e483bb00ce314453d80a301422c5a056c0e9049d02862ba8c2880a3028402891e68097012c6058539180e02ec53680b1016a303405e80ad17f902f60258c0b0a72301c00791c9014d02d60258c0b007a14e4603404b8096071c606404b97fe02c405a8c0714da003c053804b03262c3205ac03d181a523405a80bb82122c3205acbfd016229b4056d1c517fd02ae0058c56813f3f9c04ac115007a02e4257803480a3129425780508123002c03383bb163a003c0538069181a054408a87fd06de0fac1cd8121185d019e00783ef014d002e005809100ce29c2048c1e103ce28fc1dd8a6e80cf002c05987b5123222ec0488a3f1e12002c537806723d1024600780a7001602cc3da890f127a19e42c083c306c629bc7ec8a6d012207a4085823d02b21344186809f250d02460078369014d002e005804f801e064c053400b801614e458d400b8016013c08b40678a72047a027c4a5012e316c027806705b2003c0538f0917fa0da41d688d50da20a8497f833280cf02c400780a7075a1b4415092ff03023c241b48190809f1294279804b1e120392025c4a5012e16140f28511121e236c33c845c801f08ec784800e8093001c121400f81560424055803d009e000c0538009001e0244021400f814e013c055803d0006078c00484ad0c7a012c4d58c2f135a093c8f483a3116a038c43c804902ea06dc053804f00ce000c004802d001e30b2025c0a70c7a013c2568067015600f400180091e7e19e458e80971baa0d2c00d804a81233cfc02880a123d20e8c04b858d117241f42438c332cea1354797800104ad013e0048a710166008401e81b91501012631e84ad00ce078c40191e9074619dc338858b117222cc600907d10aa210c49e87c50d16024404a804f019a1e740da86f7009205e2007c243041e003a053c0ad170600f45c481a50012029a056c5c70157002401040a783722de2042c0d901fa02d446480da80bb0b4c16c81a4809729fc58d8c5700ce0212013c03d14d214c429b8a5f02aa297406a8a60801f0d2c562400b8b8e0082001c00f0006002c29980c28017009c001800f0096002c2998cd8801f06dc007404b838e003a005c00f002e06e2001c00f002e000c0058aab017e012c31e81c700ce02ac67740598386497c1ff404b8006041a024c0f32211003e02481690006002c025807f00b2052c67680c1001e2cec25588011f1a418c67394d700ce307466785db22aa1a9405b89110f8a232c6a28427090a10042124059800600b4005853900b2017405383530a6214dc2278cd3207e0cfca2b842b0209029e01686870015017600185390016012c03f8049025a02fc8318ccb1f1a017460c404b80761af2024caaf000614e455540038016000c0258067154a012429b8aae8093012401e80030016019c558804b154a018c408882f014e000c00580672b5a2a1400b80630a3a312c80b8efa814f07c401380c900e619e49ce91990d4a029a025c00300c64d14001800b00ce07c40318aaf01924aa42988aa68007012c024803d02d2000c0a58cf5155e009c0428109167502ae0138085893e19e42c8400380060212052c0732ca5026e0e0806e810b05a401680491caa14c4013803d0cf233840f880c92551012e00180171c4d000e0058003102256b4003804b027e43446be817e809756b440881f100160db4868817f08164292001c02d03e2002c001813f0096334404d8242809704fc0f8804b010a026e8b590a0810b00b4121404b805a090c09f96f100a64d5414193e52bb5) (ReplayFast.packedGroup 6 0x6c00390c700d201ac013805a801f04ec09a800f0ef9006e02881c704ea00440c9913500350086137807904d9006e0888021011a006a008c1f10022013a013c1f125923212011c063006200ac01192ef004d001603a8004807300e4002401b8546006a014c029000900261518008804b0094002401d803a0012047c2a30355023615181a881170d7c002408993220012000c0011b11021e23f8004810b0a8c0bd40838546058203fc0012add01f6000956c80f7567c0024079a4a2001203bc9bd000901ce151813680e30a8c099406f8546047a035c00127d101a600093e080cf0b0c002406380023b32029c0011da901360008eda80970884002404984460012021c28b000900fe0008ef4807b0004763403180023a3a015c0011d85009e0008e0880470004768401f8002384a00ac0011d2500360008ef680173b7c000c03d0002002c0068015003e0082005c00b00460c2c37740238002008a005c001007a002c187802b022e009c1e283b9034a1b6433c8db2805700043b580308003014c1a1800b001a282401f8253000200ac0ad8312807f00f40298009137a28241a1800d06a60d940cf8043060e4f9414c807704fe068401f4043807a000c02e8117030e005c0059315062600641e280ff03be05940a2402b80a6045c0068255011a034c0008299129a4bdcae6400180a600041dc829b04fe00aa020c0030032017416a839d01f900fe0018173003223240cf403d86d200f401f8043001a09cc020810c80870a8401fc3690016003401f829504e602644fd81c5001a0da401f827300160a5404c89fb090e3ccc01e808f078a0f0c1dc839b01e205840bd93f7009a04ba01fc3ad06d20034139829b007e088415c8991066500fe005800d262e575c498403d86d2008a01bc6e901dd002e021803d007e002c09e8036808700f401f800b006e08ec00682432132253201bc23b001a1f9c1238629008623541508299006e327c0c64037a3520c52005c00b027a00dc005803f007a0034a828149021e0384181802d0b5a57ccb4a91a5264900de1b4800b007e00f40068273044600dc372860f25ae0d2201bc03d062a00f401f800d04e6088401b400b807a01240d2800b05f60d4c1b282fd0096062c03d92e50a0a26c2005c049007e00f4006814907d651f418180030ed601f4018801900ba0e7400585be809300fc4de800d04fa0bec17e803f2cd24b9483c870f064221a4496861104ee00f414c80f70d9e53249179061043900fe01f80490012014e09e804b801a312a024c369007f00fc01e8043801a065a018c00d006100fe011803d025600da01ec2ff0079009e0068026807b0be4011403580ca052a013c25304a238e2011c00d0291003e46984e8801b003471b80c90042016ca7592ed0c090036006836906ca003c1b6813902820d0c003803b0046009cad98f3f040e27fc054886310ce0a6c2ea88bf125239840d9903d1e91009e00180af0012006402e89bd03be29541ce853929c2009c5314023800e00341a9836d06d20d94007803b0ae2000c03189ff0da20eb40d9869f0086494498680930659003601a8007001e042488980230ae25a04025803f082e01cc15083ad001a02bc1f980032de2444c01e806300ca010c928902100a608dc14185e90fd60b2c2ca8f450139010e0d28005001244740218a58807f0154ab484130be64d5a006c1f1021220bcaec90f1280200340a1803e804700d48898109000e01ac13a8259009601249fc8022809352c405280790e75008e889825904ea01ac0f8841700e6019c0118123009202dc6a1902080cf01ac03c846101060a6a027c1f124be072c9a4404b940e00d2024cca10535010e14d9317209500fe0398883102200f42d890d10eda0ebc905837c806b044401a4039a29e4fd43154029851209d423082f501ed006e03f812f02c205ec63f81aa801f006c014827f1e12003c010802b8476000c12882d305aa539c15083ad29d6021200dc04900a608ec037803f0036444c8c2800f034e322412896ac80370124014827f04763c24001800f0036002416982d5050e0d0ca7594e70109006e00782a10736083c09f834304763c24001806327ca539c0b1940b00363d043a7900c8053003c14d401b84ce54e41f093810359003e11d80070375002e51a819e800b003c053800b000a019c1d485e6800b006c0028175005214dc60e40058016032400240298036003c0538029001600f460f80e514de171c0758575013d001600d8a6f0016171c00780a703e203ac0028c1d102220bc81d83750072066c00381af222600a40c49011012e1cecabc4005803629bc00585c701d60774072803d183e1fd400780a70056305c0028029012e15d46e0804b07360da40d7828d053100ae00d800b01aa528a005c01b0086002c1cd804f14de0394400802b01560f241da8b0f00e2012a015c0690086002c1d6802a80d3010c00d804f14de0394400800b073610b41da8b0f0096054409081b0809f019c1d4800b8086003c053804f00160dc40278043001e029c00582a106d61e440158201001e029c00d80a102ea3f44aef85271829013e021801b009e022c60f404f801e029c1b8804301220252021c00f014e006c60c806900cd006e00780a70036028c1b4804301120f14a74801b014602b404a40438146006c04a853914f6))) (q (ReplayFast.packedGroup 4 0xb436d807c801700041a18005000e00b417c83c3078a0ee4001800b001e00240a5803502e6006400a8053001a007c01f86f90f264ffc01980d7117222c442a889f216203ec6fb91d92806211a007c005000e00b4011400b800a001c016803d01f201f2000c005000e00b4005810f000202bc04d802e8017001c002802d06220c5416f83c3078a3c241d680030002052c0028007005a018c0b680470102019401b4007800e015c008810f29d60f14a8a4007801e0044087800700d20a8446a83612a29001e0038011021e529c0058309076e0c0c03e805f2b8e026402c806c8017003c008800b00fa04d4002813f00aa0004022801311a63c2414b941a801f006c007807d000a053c034401b8022003c01e8069026a04fc002839b05fe0f0c1d683b90672006c04380610ef9006e047806f0106021403987790fe61ca408089550fb2044c038400f801e18cc8c2805f00360042007c011060a09cc02a800e8037043c17f8305075a40fc04c94370206063a00bc079164e019a008c3690292001ca53836900fe01f412c911300b500160028017007900161b5801b00f60014323864d01160084139804b0022043c0818025031d004600d80050c9a022c01092aa800b006c3a4827504fa001400e8049002202249a380390efa00a4021841a8037) (q (ReplayFast.packedGroup 2 0x1dc7cd8f09000600ec02e804100320e7452a400d800a001c016800b007a00040268f090006052c1ef805d06963e6c0fc81a50b6a14c4098400b800e00f47848034800300045048001000a001c016800b06260d4c006800f001201dc972894d2132466400b400f801a0014003802d189500361508005000e) (ReplayFast.packedGroup 0 0x16001c01e800900020014016800d060e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36161 : (runProg 6 (evenMask 217) (s36161,get4 s36161 0) p36161).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3991 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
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
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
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
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h34 h36 h44 h72 h76 h82 h86 h88 h90 h98 h100 h102 h108 h118
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36161 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u63 Z3272 63),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4610 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1765,Z5446,Z1765,Z1765⟩,⟨Z2541,(R (R Z6721 u34 34) u98 98),Z2541,Z2541⟩⟩,⟨⟨(R u65 Z227 65),Z3524,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1045 u22 22),(R Z4812 u72 72),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2027,Z5643,Z2027,Z2027⟩,⟨(R Z2777 u22 22),(R (R Z6998 u34 34) u98 98),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u76 Z486 76),Z3741,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u90 Z1321 90),Z5067,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R (R Z2183 u98 98) u108 108),(R Z5794 u102 102),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨(R Z2991 u26 26),(R (R Z7322 u34 34) u98 98),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z702,(R Z4042 u72 72),Z702,Z702⟩,⟨Z1470,Z5217,Z1470,Z1470⟩,⟨Z2362,Z6016,Z2362,Z2362⟩,⟨(R u127 Z3153 127),(R (R Z7646 u34 34) u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3320,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z949,Z4668,Z949,Z949⟩,⟨(R u44 (R u36 Z1836 36) 44),(R Z5473 u102 102),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u49 Z2610 49),Z6775,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3591,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R Z4850 u72 72) u102 102),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨(R u36 Z2043 36),(R Z5679 u102 102),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u127 Z2849 127),(R (R Z7108 u34 34) u98 98),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z536 u12 12),Z3773,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1361,(R Z5118 u102 102),Z1361,Z1361⟩,⟨(R Z2238 u108 108),(R Z5810 u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u90 Z3011 90),(R (R (R Z7491 u34 34) u88 88) u98 98),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z718,Z4243,Z718,Z718⟩,⟨Z1510,Z5255,Z1510,Z1510⟩,⟨Z2386,(R (R Z6255 u34 34) u98 98),Z2386,Z2386⟩,⟨Z3202,Z7731,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3395,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z973,(R Z4756 u72 72),Z973,Z973⟩,⟨(R Z1920 u102 102),Z5493,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2669,(R (R Z6839 u34 34) u98 98),Z2669,Z2669⟩⟩,⟨⟨Z369,Z3644,Z369,Z369⟩,⟨(R Z1179 u88 88),(R (R Z4875 u72 72) u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2084,(R Z5721 u102 102),Z2084,Z2084⟩,⟨Z2902,(R Z7185 u82 82),Z2902,Z2902⟩⟩,⟨⟨(R u76 Z608 76),Z3849,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1393,(R Z5158 u102 102),Z1393,Z1393⟩,⟨Z2317,Z5840,Z2317,Z2317⟩,⟨(R u127 Z3062 127),(R (R (R Z7530 u34 34) u88 88) u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4364,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1542,(R Z5282 u102 102),Z1542,Z1542⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6494 u34 34) u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3235 63),(R (R (R Z7752 u34 34) u98 98) u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨Z139,Z3467,Z139,Z139⟩,⟨Z989,(R Z4779 u72 72),Z989,Z989⟩,⟨Z1989,Z5600,Z1989,Z1989⟩,⟨(R u49 Z2707 49),(R (R (R Z6949 u34 34) u88 88) u98 98),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3682,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1247,(R Z4893 u72 72),Z1247,Z1247⟩,⟨Z2134,Z5742,Z2134,Z2134⟩,⟨(R u113 Z2943 113),(R (R (R Z7248 u34 34) u82 82) u98 98),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z657 79),Z3881,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u76 Z1430 76),Z5180,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2345,Z5859,Z2345,Z2345⟩,⟨Z3112,(R (R Z7588 u34 34) u98 98),Z3112,Z3112⟩⟩,⟨⟨(R u15 Z762 15),Z4543,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1627,Z5304,Z1627,Z1627⟩,⟨(R u49 Z2514 49),(R (R Z6557 u34 34) u98 98),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3255 127),Z7831,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3292 127),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z887 u22 22),(R Z4615 u102 102),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1809,Z5451,Z1809,Z1809⟩,⟨(R u49 Z2546 49),(R (R Z6750 u82 82) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3540,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u86 Z1052 86),(R Z4831 u72 72),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u36 Z2031 36),Z5655,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u63 Z2808 63),Z7012,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u76 Z496 76),Z3749,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u90 Z1330 90),Z5071,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2189,(R Z5798 u102 102),Z2189,Z2189⟩,⟨Z2997,Z7340,Z2997,Z2997⟩⟩,⟨⟨Z706,Z4148,Z706,Z706⟩,⟨Z1481,Z5221,Z1481,Z1481⟩,⟨Z2366,(R (R Z6130 u34 34) u98 98),Z2366,Z2366⟩,⟨(R u127 Z3164 127),(R (R Z7651 u34 34) u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3327,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z960,Z4680,Z960,Z960⟩,⟨Z1873,(R Z5477 u102 102),Z1873,Z1873⟩,⟨(R u113 Z2624 113),(R Z6797 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3596,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1133,(R Z4854 u72 72),Z1133,Z1133⟩,⟨(R u36 Z2047 36),Z5694,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2859,(R (R Z7130 u34 34) u98 98),Z2859,Z2859⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3813,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1367,(R Z5129 u102 102),Z1367,Z1367⟩,⟨(R u44 (R u36 Z2244 36) 44),(R Z5814 u102 102),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R u63 Z3025 63),(R Z7505 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z722,Z4328,Z722,Z722⟩,⟨(R u90 Z1527 90),Z5260,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R Z2395 u102 102),(R (R (R Z6362 u34 34) u88 88) u98 98),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3213,(R (R Z7738 u34 34) u98 98),Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3417,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z977,(R Z4764 u72 72),Z977,Z977⟩,⟨Z1928,Z5498,Z1928,Z1928⟩,⟨Z2684,(R (R Z6845 u34 34) u98 98),Z2684,Z2684⟩⟩,⟨⟨Z376,Z3651,Z376,Z376⟩,⟨Z1188,(R Z4880 u72 72),Z1188,Z1188⟩,⟨Z2108,Z5725,Z2108,Z2108⟩,⟨(R (R Z2909 u88 88) u118 118),(R (R Z7208 u82 82) u88 88),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z3859,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1403,(R Z5162 u102 102),Z1403,Z1403⟩,⟨Z2327,Z5845,Z2327,Z2327⟩,⟨(R u44 Z3074 44),(R Z7543 u88 88),(R u44 Z3074 44),(R u44 Z3074 44)⟩⟩,⟨⟨(R u79 Z747 79),Z4472,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u86 Z1546 86),Z5289,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2478,(R (R Z6535 u34 34) u98 98),Z2478,Z2478⟩,⟨(R u63 Z3241 63),(R (R (R Z7757 u34 34) u98 98) u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3493,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z996,(R Z4783 u72 72),Z996,Z996⟩,⟨Z2004,Z5605,Z2004,Z2004⟩,⟨(R u113 Z2743 113),(R Z6955 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3697,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1260 u26 26),(R Z4898 u72 72),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u44 Z2139 44),Z5746,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u113 Z2953 113),(R (R (R Z7253 u34 34) u82 82) u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z669,Z3886,Z669,Z669⟩,⟨(R u90 (R u76 Z1434 76) 90),Z5188,(R u90 (R u76 Z1434 76) 90),(R u90 (R u76 Z1434 76) 90)⟩,⟨Z2350,Z5863,Z2350,Z2350⟩,⟨(R Z3120 u108 108),(R (R Z7593 u34 34) u98 98),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4548,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1631,Z5308,Z1631,Z1631⟩,⟨(R u113 Z2525 113),(R (R (R Z6562 u34 34) u98 98) u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3296 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z922,Z4628,Z922,Z922⟩,⟨(R Z1814 u100 100),Z5456,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R (R Z2593 u82 82) u98 98) u118 118),(R Z6760 u82 82),(R (R (R Z2593 u82 82) u98 98) u118 118),(R (R (R Z2593 u82 82) u98 98) u118 118)⟩⟩,⟨⟨Z249,Z3557,Z249,Z249⟩,⟨(R u86 Z1059 86),(R Z4838 u72 72),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u36 Z2035 36),Z5659,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u63 Z2824 63),(R (R (R Z7043 u34 34) u82 82) u98 98),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u76 Z500 76),Z3760,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z5093 u102 102),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u44 Z2199 44),(R Z5802 u102 102),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3003,(R (R (R Z7360 u34 34) u98 98) u118 118),Z3003,Z3003⟩⟩,⟨⟨Z710,(R Z4156 u102 102),Z710,Z710⟩,⟨Z1493,Z5241,Z1493,Z1493⟩,⟨Z2370,Z6156,Z2370,Z2370⟩,⟨Z3177,(R Z7687 u118 118),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3357,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z964,Z4694,Z964,Z964⟩,⟨Z1896,Z5481,Z1896,Z1896⟩,⟨(R u113 Z2635 113),(R Z6803 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3614,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1153,(R Z4858 u72 72),Z1153,Z1153⟩,⟨Z2064,Z5704,Z2064,Z2064⟩,⟨Z2875,(R (R (R Z7135 u34 34) u98 98) u118 118),Z2875,Z2875⟩⟩,⟨⟨(R u79 Z556 79),Z3827,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1376,(R Z5139 u102 102),Z1376,Z1376⟩,⟨(R u44 (R u36 Z2250 36) 44),Z5818,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨Z3042,(R Z7518 u88 88),Z3042,Z3042⟩⟩,⟨⟨(R u15 Z728 15),Z4344,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u90 Z1533 90),Z5264,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2399 u102 102),(R (R Z6396 u88 88) u118 118),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R Z3224 u118 118),(R (R Z7742 u34 34) u98 98),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3452,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z981,(R Z4769 u72 72),Z981,Z981⟩,⟨Z1938,Z5505,Z1938,Z1938⟩,⟨(R Z2694 u100 100),(R Z6854 u118 118),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z406,Z3665,Z406,Z406⟩,⟨Z1192,(R Z4885 u72 72),Z1192,Z1192⟩,⟨Z2113,Z5732,Z2113,Z2113⟩,⟨(R u49 Z2914 49),(R (R Z7214 u82 82) u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u15 Z621 15),Z3866,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u90 Z1422 90),Z5172,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2331,Z5849,Z2331,Z2331⟩,⟨(R u44 Z3087 44),(R Z7549 u88 88),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4520 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5295,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2501 u108 108),(R (R Z6540 u34 34) u98 98),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u63 Z3247 63),(R (R Z7765 u34 34) u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨Z194,Z3500,Z194,Z194⟩,⟨Z1016,(R (R Z4804 u72 72) u102 102),Z1016,Z1016⟩,⟨Z2010,(R Z5623 u102 102),Z2010,Z2010⟩,⟨Z2755,(R (R Z6972 u34 34) u98 98),Z2755,Z2755⟩⟩,⟨⟨Z459,Z3704,Z459,Z459⟩,⟨(R u90 Z1267 90),(R Z4902 u72 72),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u44 Z2148 44),Z5750,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z2961,(R Z7274 u82 82),Z2961,Z2961⟩⟩,⟨⟨Z689,(R (R Z4014 u72 72) u102 102),Z689,Z689⟩,⟨Z1438,Z5192,Z1438,Z1438⟩,⟨Z2354,Z5871,Z2354,Z2354⟩,⟨Z3124,Z7606,Z3124,Z3124⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4594 u102 102),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1656 u88 88),Z5312,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2529 113),(R (R Z6567 u34 34) u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3264⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3300 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z938,Z4660,Z938,Z938⟩,⟨(R u44 (R u36 Z1826 36) 44),Z5460,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u49 Z2597 49),Z6767,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R Z270 u22 22),Z3572,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R Z4845 u72 72),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2039,(R Z5673 u102 102),Z2039,Z2039⟩,⟨(R u127 Z2840 127),(R (R (R Z7085 u34 34) u88 88) u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u90 Z505 90),Z3764,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1343,Z5099,Z1343,Z1343⟩,⟨Z2231,(R Z5806 u102 102),Z2231,Z2231⟩,⟨(R u90 Z3007 90),(R (R Z7424 u34 34) u98 98),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z714,Z4172,Z714,Z714⟩,⟨Z1497,Z5247,Z1497,Z1497⟩,⟨Z2378,(R (R (R Z6196 u34 34) u82 82) u98 98),Z2378,Z2378⟩,⟨Z3198,(R (R Z7693 u34 34) u98 98),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3380,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z969,Z4716,Z969,Z969⟩,⟨Z1913,Z5489,Z1913,Z1913⟩,⟨(R u36 Z2664 36),(R (R Z6819 u34 34) u98 98),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R Z349 u72 72),Z3618,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1168,(R (R Z4871 u72 72) u102 102),Z1168,Z1168⟩,⟨(R (R Z2080 u72 72) u102 102),(R Z5717 u102 102),(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨Z2883,(R (R Z7174 u82 82) u88 88),Z2883,Z2883⟩⟩,⟨⟨(R u76 Z599 76),Z3832,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1388,Z5145,Z1388,Z1388⟩,⟨(R u44 (R u36 Z2259 36) 44),Z5826,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨(R u127 Z3051 127),(R (R (R Z7525 u34 34) u88 88) u98 98),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4359,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u90 (R u86 Z1537 86) 90),(R Z5278 u102 102),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6454 u34 34) u98 98),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3228 u118 118),(R (R Z7747 u34 34) u98 98),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3460,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z985,(R (R Z4775 u72 72) u102 102),Z985,Z985⟩,⟨(R Z1946 u34 34),Z5587,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R Z2698 u100 100),(R (R (R Z6907 u34 34) u82 82) u98 98),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u1 Z415 1),Z3671,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1202,(R Z4889 u72 72),Z1202,Z1202⟩,⟨Z2128,Z5737,Z2128,Z2128⟩,⟨(R u49 Z2927 49),(R (R (R Z7228 u34 34) u82 82) u98 98),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z646 79),Z3875,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u76 Z1426 76),Z5176,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2341,Z5853,Z2341,Z2341⟩,⟨Z3101,(R (R Z7564 u88 88) u118 118),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z757 79),Z4536,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5300,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2505 u108 108),(R (R Z6548 u34 34) u98 98),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u127 Z3251 127),Z7799,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3510,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1020 u82 82),(R Z4808 u72 72),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2019,Z5636,Z2019,Z2019⟩,⟨Z2767,(R (R Z6993 u34 34) u98 98),Z2767,Z2767⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z3735,(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨(R u90 Z1315 90),Z5061,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2168,(R Z5790 u102 102),Z2168,Z2168⟩,⟨Z2977,(R Z7308 u88 88),Z2977,Z2977⟩⟩,⟨⟨Z694,(R Z4030 u72 72),Z694,Z694⟩,⟨Z1452,(R Z5213 u102 102),Z1452,Z1452⟩,⟨Z2358,(R (R Z5990 u34 34) u98 98),Z2358,Z2358⟩,⟨(R u63 Z3128 63),Z7642,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4602 u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5439,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2533 113),Z6670,(R u113 Z2533 113),(R u113 Z2533 113)⟩,(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u63 Z3273 63),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4611 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1770 36),Z5447,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2542 49),Z6722,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3525,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1046 u22 22),(R Z4826 u72 72),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2028,Z5645,Z2028,Z2028⟩,⟨(R Z2778 u22 22),(R (R (R Z6999 u34 34) u98 98) u118 118),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),Z3742,(R u90 (R u76 Z488 76) 90),(R u90 (R u76 Z488 76) 90)⟩,⟨(R u90 Z1324 90),Z5068,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R (R Z2184 u98 98) u108 108),(R Z5795 u102 102),(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨Z2992,Z7332,Z2992,Z2992⟩⟩,⟨⟨Z703,(R Z4044 u72 72),Z703,Z703⟩,⟨Z1471,Z5218,Z1471,Z1471⟩,⟨Z2363,(R (R Z6062 u34 34) u98 98),Z2363,Z2363⟩,⟨(R u127 Z3154 127),(R (R Z7648 u34 34) u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3324,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z950,Z4672,Z950,Z950⟩,⟨(R u44 (R u36 Z1838 36) 44),(R Z5474 u102 102),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R u113 Z2621 113),(R (R Z6783 u34 34) u98 98),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z300,Z3593,Z300,Z300⟩,⟨Z1129,(R Z4851 u72 72),Z1129,Z1129⟩,⟨Z2044,Z5690,Z2044,Z2044⟩,⟨(R u127 Z2850 127),(R (R Z7118 u34 34) u98 98),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3774,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1363,Z5120,Z1363,Z1363⟩,⟨(R Z2240 u108 108),(R Z5811 u102 102),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3012,(R Z7501 u88 88),Z3012,Z3012⟩⟩,⟨⟨Z719,Z4245,Z719,Z719⟩,⟨Z1516,Z5256,Z1516,Z1516⟩,⟨Z2387,(R (R Z6256 u34 34) u98 98),Z2387,Z2387⟩,⟨Z3203,(R (R Z7733 u34 34) u98 98),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3397,(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨Z974,(R Z4757 u72 72),Z974,Z974⟩,⟨(R Z1922 u102 102),Z5495,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2678,(R (R Z6840 u34 34) u98 98),Z2678,Z2678⟩⟩,⟨⟨Z372,Z3645,Z372,Z372⟩,⟨(R Z1180 u88 88),(R Z4876 u72 72),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2104,(R Z5722 u102 102),Z2104,Z2104⟩,⟨(R Z2906 u118 118),(R (R Z7202 u82 82) u88 88),(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R u76 Z612 76),Z3854,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1394,(R Z5159 u102 102),Z1394,Z1394⟩,⟨Z2318,Z5841,Z2318,Z2318⟩,⟨(R u127 Z3063 127),(R Z7532 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4428,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z5283 u102 102),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6495 u34 34) u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3237 63),(R (R Z7753 u34 34) u98 98),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨Z141,Z3488,Z141,Z141⟩,⟨Z990,(R Z4780 u72 72),Z990,Z990⟩,⟨Z1999,Z5601,Z1999,Z1999⟩,⟨(R u49 Z2719 49),(R Z6951 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3684,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1248,(R Z4894 u72 72),Z1248,Z1248⟩,⟨Z2135,Z5743,Z2135,Z2135⟩,⟨(R u113 Z2946 113),(R (R (R Z7249 u34 34) u82 82) u98 98),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z658 79),Z3882,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u90 Z1431 90),Z5183,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2347,Z5860,Z2347,Z2347⟩,⟨Z3115,(R (R Z7589 u34 34) u98 98),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z766 15),Z4544,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1628,Z5305,Z1628,Z1628⟩,⟨(R u49 Z2515 49),(R (R Z6558 u34 34) u98 98),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3256 127),Z7839,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3293 127),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z888 u26 26),(R Z4616 u102 102),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1810,Z5452,Z1810,Z1810⟩,⟨(R u49 Z2548 49),(R Z6752 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3547,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u86 Z1053 86),(R Z4835 u72 72),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2032,Z5656,Z2032,Z2032⟩,⟨(R u63 Z2811 63),Z7018,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),Z3756,(R u90 (R u76 Z497 76) 90),(R u90 (R u76 Z497 76) 90)⟩,⟨(R u90 Z1333 90),Z5072,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u44 Z2191 44),(R Z5799 u102 102),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u90 Z2998 90),(R (R Z7354 u34 34) u98 98),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z707,(R Z4153 u102 102),Z707,Z707⟩,⟨Z1482,Z5236,Z1482,Z1482⟩,⟨Z2367,(R (R Z6131 u34 34) u98 98),Z2367,Z2367⟩,⟨(R u127 Z3165 127),Z7670,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3335,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z961,Z4684,Z961,Z961⟩,⟨Z1885,(R Z5478 u102 102),Z1885,Z1885⟩,⟨(R u113 Z2632 113),(R Z6798 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3598,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1141,(R Z4855 u72 72),Z1141,Z1141⟩,⟨(R u36 Z2048 36),Z5696,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2863,(R (R Z7131 u34 34) u98 98),Z2863,Z2863⟩⟩,⟨⟨(R u79 Z550 79),Z3817,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1369,Z5131,Z1369,Z1369⟩,⟨(R u44 Z2245 44),(R Z5815 u102 102),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u63 Z3031 63),(R Z7509 u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z723,(R Z4333 u102 102),Z723,Z723⟩,⟨(R u86 Z1528 86),Z5261,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R Z2396 u102 102),(R (R (R Z6363 u34 34) u88 88) u98 98),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3215,(R (R (R Z7739 u34 34) u98 98) u118 118),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3418,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z978,(R Z4765 u72 72),Z978,Z978⟩,⟨Z1932,Z5499,Z1932,Z1932⟩,⟨Z2686,(R (R (R Z6846 u34 34) u98 98) u118 118),Z2686,Z2686⟩⟩,⟨⟨Z377,Z3654,Z377,Z377⟩,⟨Z1189,(R Z4881 u72 72),Z1189,Z1189⟩,⟨Z2109,Z5728,Z2109,Z2109⟩,⟨(R Z2910 u88 88),(R (R Z7211 u82 82) u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z3860,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1412,(R Z5163 u102 102),Z1412,Z1412⟩,⟨Z2328,Z5846,Z2328,Z2328⟩,⟨Z3075,(R (R Z7544 u88 88) u118 118),Z3075,Z3075⟩⟩,⟨⟨(R u79 Z748 79),Z4488,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1553,Z5290,Z1553,Z1553⟩,⟨Z2494,(R (R Z6536 u34 34) u98 98),Z2494,Z2494⟩,⟨(R u63 Z3242 63),(R (R Z7758 u34 34) u98 98),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3495,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1004,(R Z4800 u72 72),Z1004,Z1004⟩,⟨Z2006,(R Z5618 u102 102),Z2006,Z2006⟩,⟨(R u113 Z2744 113),(R Z6956 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3699,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1262 90),(R Z4899 u72 72),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u44 Z2140 44),Z5747,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u113 Z2955 113),(R (R (R Z7254 u34 34) u82 82) u98 98),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z671,(R Z3991 u72 72),Z671,Z671⟩,⟨(R u90 Z1435 90),Z5189,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2351,Z5864,Z2351,Z2351⟩,⟨(R Z3121 u108 108),(R (R Z7594 u34 34) u98 98),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z787 79),Z4552,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1653 u88 88),Z5309,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2526 113),(R (R (R Z6563 u34 34) u98 98) u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3297 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z925,Z4652,Z925,Z925⟩,⟨(R Z1815 u100 100),Z5457,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2594,(R Z6761 u82 82),Z2594,Z2594⟩⟩,⟨⟨Z256,Z3559,Z256,Z256⟩,⟨Z1075,(R (R Z4840 u72 72) u102 102),Z1075,Z1075⟩,⟨(R u36 Z2036 36),Z5660,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u63 Z2826 63),(R Z7050 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u90 (R u76 Z501 76) 90),Z3761,(R u90 (R u76 Z501 76) 90),(R u90 (R u76 Z501 76) 90)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z5095,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2215,(R Z5803 u102 102),Z2215,Z2215⟩,⟨(R u90 Z3004 90),(R (R Z7361 u34 34) u98 98),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z711,Z4160,Z711,Z711⟩,⟨Z1494,Z5243,Z1494,Z1494⟩,⟨Z2371,Z6168,Z2371,Z2371⟩,⟨Z3194,(R (R Z7688 u34 34) u98 98),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3372,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z965,Z4696,Z965,Z965⟩,⟨Z1897,Z5484,Z1897,Z1897⟩,⟨(R u113 Z2636 113),(R (R Z6804 u88 88) u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3615,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1154,(R (R Z4868 u72 72) u102 102),Z1154,Z1154⟩,⟨(R (R Z2077 u100 100) u102 102),Z5705,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2878,(R (R Z7136 u34 34) u98 98),Z2878,Z2878⟩⟩,⟨⟨(R u79 Z557 79),Z3829,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1381,Z5141,Z1381,Z1381⟩,⟨(R u44 (R u36 Z2253 36) 44),Z5819,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨(R u127 Z3045 127),(R (R (R Z7522 u34 34) u88 88) u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4354,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u86 Z1534 86),Z5265,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R Z2400 u102 102),(R (R Z6410 u34 34) u98 98),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R Z3225 u118 118),(R (R Z7744 u34 34) u98 98),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3455,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z982,(R Z4771 u72 72),Z982,Z982⟩,⟨Z1939,Z5506,Z1939,Z1939⟩,⟨Z2695,Z6878,Z2695,Z2695⟩⟩,⟨⟨(R u1 Z408 1),Z3666,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1199,(R Z4886 u72 72),Z1199,Z1199⟩,⟨Z2116,Z5734,Z2116,Z2116⟩,⟨(R u49 Z2917 49),(R (R (R Z7217 u34 34) u82 82) u98 98),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z622 15),Z3868,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5173,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2338,Z5850,Z2338,Z2338⟩,⟨(R u44 Z3091 44),(R (R Z7550 u88 88) u118 118),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 Z752 79),Z4524,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5296,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2502 u108 108),(R (R Z6543 u34 34) u98 98),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u127 Z3248 127),(R (R (R Z7766 u34 34) u98 98) u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3501,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4805 u72 72),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2013,(R Z5624 u102 102),Z2013,Z2013⟩,⟨Z2756,Z6975,Z2756,Z2756⟩⟩,⟨⟨Z466,Z3706,Z466,Z466⟩,⟨(R u90 Z1268 90),(R Z4903 u72 72),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u44 Z2149 44),Z5751,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z2965,(R Z7287 u82 82),Z2965,Z2965⟩⟩,⟨⟨Z690,(R (R Z4016 u72 72) u102 102),Z690,Z690⟩,⟨(R u76 Z1439 76),Z5209,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2355,Z5872,Z2355,Z2355⟩,⟨(R u63 Z3125 63),(R (R Z7633 u34 34) u98 98),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z794 79),(R Z4595 u102 102),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1657 u88 88),Z5431,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2530 113),(R (R Z6568 u34 34) u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3316,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z940,Z4661,Z940,Z940⟩,⟨(R u44 (R u36 Z1827 36) 44),Z5461,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u49 Z2598 49),(R (R Z6769 u34 34) u98 98),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z272 u22 22),Z3575,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R Z4846 u72 72),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z2040,(R Z5676 u102 102),Z2040,Z2040⟩,⟨(R u127 Z2841 127),(R Z7088 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z512,Z3765,Z512,Z512⟩,⟨Z1344,Z5100,Z1344,Z1344⟩,⟨Z2235,(R Z5807 u102 102),Z2235,Z2235⟩,⟨Z3008,(R (R Z7446 u34 34) u98 98),Z3008,Z3008⟩⟩,⟨⟨Z715,Z4212,Z715,Z715⟩,⟨Z1500,(R Z5249 u102 102),Z1500,Z1500⟩,⟨Z2380,(R (R Z6228 u82 82) u118 118),Z2380,Z2380⟩,⟨Z3199,(R (R Z7694 u34 34) u98 98),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3392,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z970,Z4721,Z970,Z970⟩,⟨Z1917,Z5490,Z1917,Z1917⟩,⟨Z2665,Z6822,Z2665,Z2665⟩⟩,⟨⟨Z359,Z3619,Z359,Z359⟩,⟨Z1174,(R (R Z4872 u72 72) u102 102),Z1174,Z1174⟩,⟨(R (R Z2081 u72 72) u100 100),(R Z5718 u102 102),(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨Z2884,(R Z7176 u82 82),Z2884,Z2884⟩⟩,⟨⟨(R u76 Z602 76),Z3842,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1389,Z5146,Z1389,Z1389⟩,⟨Z2295,Z5827,Z2295,Z2295⟩,⟨(R u127 Z3056 127),(R (R (R Z7527 u34 34) u88 88) u98 98),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4360,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u90 Z1538 90),(R Z5279 u102 102),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6455 u34 34) u98 98),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3229 u118 118),(R (R Z7748 u34 34) u98 98),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3462,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z986,(R Z4776 u72 72),Z986,Z986⟩,⟨Z1948,(R Z5589 u102 102),Z1948,Z1948⟩,⟨(R Z2699 u100 100),(R (R Z6922 u34 34) u98 98),(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u1 Z426 1),Z3672,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1204 u22 22),(R Z4890 u72 72),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2130,Z5739,Z2130,Z2130⟩,⟨(R u49 Z2930 49),(R Z7235 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z647 79),Z3878,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1427,Z5177,Z1427,Z1427⟩,⟨Z2342,Z5855,Z2342,Z2342⟩,⟨Z3106,(R Z7565 u88 88),Z3106,Z3106⟩⟩,⟨⟨Z758,Z4538,Z758,Z758⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5301,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2509 49),(R (R Z6554 u34 34) u98 98),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3252 127),Z7819,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3517,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1021 u88 88),(R Z4809 u72 72),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2022,Z5637,Z2022,Z2022⟩,⟨Z2770,(R (R Z6994 u34 34) u98 98),Z2770,Z2770⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z3737,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R u90 Z1317 90),Z5062,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2169,(R Z5791 u102 102),Z2169,Z2169⟩,⟨(R Z2988 u26 26),(R (R (R Z7310 u34 34) u88 88) u98 98),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z695,(R Z4034 u72 72),Z695,Z695⟩,⟨Z1464,Z5214,Z1464,Z1464⟩,⟨Z2359,(R (R Z5991 u34 34) u98 98),Z2359,Z2359⟩,⟨(R u63 Z3140 63),(R (R Z7643 u34 34) u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4604 u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5440,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2534 113),(R Z6695 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 Z3274 63),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z885 u22 22) u26 26),(R Z4612 u102 102),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1791,Z5448,Z1791,Z1791⟩,⟨(R u49 Z2543 49),(R (R Z6738 u34 34) u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3536,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1048 u22 22),(R Z4827 u72 72),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2029,Z5648,Z2029,Z2029⟩,⟨(R Z2779 u22 22),(R (R Z7000 u34 34) u98 98),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u76 Z489 76),Z3746,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u90 Z1326 90),Z5069,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R (R Z2186 u98 98) u108 108),(R Z5796 u102 102),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨Z2994,(R (R Z7333 u34 34) u98 98),Z2994,Z2994⟩⟩,⟨⟨Z704,(R Z4045 u72 72),Z704,Z704⟩,⟨Z1473,Z5219,Z1473,Z1473⟩,⟨Z2364,(R (R Z6063 u34 34) u98 98),Z2364,Z2364⟩,⟨(R u127 Z3162 127),(R (R Z7649 u34 34) u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3325,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z951,Z4676,Z951,Z951⟩,⟨(R u36 (R Z1841 u34 34) 36),(R Z5475 u102 102),(R u36 (R Z1841 u34 34) 36),(R u36 (R Z1841 u34 34) 36)⟩,⟨(R u113 Z2622 113),(R Z6794 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3594,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1130,(R Z4852 u72 72),Z1130,Z1130⟩,⟨Z2045,Z5691,Z2045,Z2045⟩,⟨(R u127 Z2852 127),(R (R Z7128 u34 34) u98 98),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3794,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1364,Z5125,Z1364,Z1364⟩,⟨Z2241,(R Z5812 u102 102),Z2241,Z2241⟩,⟨Z3018,(R (R (R Z7502 u34 34) u88 88) u98 98),Z3018,Z3018⟩⟩,⟨⟨Z720,Z4246,Z720,Z720⟩,⟨(R (R Z1522 u22 22) u26 26),Z5257,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2390,(R (R Z6310 u34 34) u98 98),Z2390,Z2390⟩,⟨Z3209,(R (R Z7734 u34 34) u98 98),Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z88,Z3399,Z88,Z88⟩,⟨Z975,(R (R Z4759 u72 72) u102 102),Z975,Z975⟩,⟨Z1923,Z5496,Z1923,Z1923⟩,⟨Z2680,(R (R Z6841 u34 34) u98 98),Z2680,Z2680⟩⟩,⟨⟨Z374,Z3647,Z374,Z374⟩,⟨Z1181,(R Z4878 u72 72),Z1181,Z1181⟩,⟨Z2105,(R Z5723 u102 102),Z2105,Z2105⟩,⟨(R (R Z2907 u88 88) u118 118),(R (R Z7203 u82 82) u88 88),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z3856,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨Z1399,(R Z5160 u102 102),Z1399,Z1399⟩,⟨Z2319,Z5843,Z2319,Z2319⟩,⟨Z3068,(R Z7536 u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z745 79),(R Z4436 u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z5284 u102 102),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6519,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3238 63),(R (R Z7755 u34 34) u98 98),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨Z147,Z3489,Z147,Z147⟩,⟨Z994,(R Z4781 u72 72),Z994,Z994⟩,⟨Z2001,Z5602,Z2001,Z2001⟩,⟨(R u113 Z2738 113),(R Z6952 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3686,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1256 u26 26),(R Z4895 u72 72),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2136,Z5744,Z2136,Z2136⟩,⟨(R u113 Z2947 113),(R (R (R Z7250 u34 34) u82 82) u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z659 79),Z3884,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5185,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2348,Z5861,Z2348,Z2348⟩,⟨(R Z3118 u108 108),(R (R Z7590 u34 34) u98 98),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z767 15),Z4545,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1629,Z5306,Z1629,Z1629⟩,⟨(R u49 Z2518 49),(R (R Z6559 u34 34) u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3257 127),(R Z7852 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3294 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4620 u102 102),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R Z1812 u100 100),Z5453,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2550 49),(R (R (R Z6754 u34 34) u82 82) u98 98),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z244,Z3553,Z244,Z244⟩,⟨(R u86 Z1057 86),(R Z4836 u72 72),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2033,Z5657,Z2033,Z2033⟩,⟨(R u63 Z2814 63),(R Z7034 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u76 Z498 76),Z3758,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u90 (R Z1335 u82 82) 90),Z5090,(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R u44 Z2192 44),(R Z5800 u102 102),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u90 Z3001 90),(R (R Z7355 u34 34) u98 98),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z708,(R Z4154 u102 102),Z708,Z708⟩,⟨Z1490,(R Z5238 u102 102),Z1490,Z1490⟩,⟨Z2368,(R (R Z6132 u34 34) u98 98),Z2368,Z2368⟩,⟨(R u127 Z3166 127),Z7672,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3341,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z962,Z4688,Z962,Z962⟩,⟨Z1892,(R Z5479 u102 102),Z1892,Z1892⟩,⟨(R u113 Z2633 113),(R Z6799 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3602,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1142,(R Z4856 u72 72),Z1142,Z1142⟩,⟨(R u36 Z2049 36),Z5698,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2871,(R (R Z7133 u34 34) u98 98),Z2871,Z2871⟩⟩,⟨⟨(R u79 Z551 79),Z3823,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1370,Z5134,Z1370,Z1370⟩,⟨(R u44 (R u36 Z2247 36) 44),(R Z5816 u102 102),(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R u63 Z3036 63),(R Z7511 u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4335 u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5262,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨Z2397,(R (R (R Z6364 u34 34) u88 88) u98 98),Z2397,Z2397⟩,⟨Z3219,(R (R Z7740 u34 34) u98 98),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3428,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z979,(R Z4766 u72 72),Z979,Z979⟩,⟨Z1933,Z5503,Z1933,Z1933⟩,⟨Z2688,(R (R Z6847 u34 34) u98 98),Z2688,Z2688⟩⟩,⟨⟨Z378,Z3661,Z378,Z378⟩,⟨Z1190,(R Z4882 u72 72),Z1190,Z1190⟩,⟨Z2110,Z5729,Z2110,Z2110⟩,⟨(R (R Z2911 u88 88) u118 118),(R (R Z7212 u82 82) u88 88),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z3861,(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨(R (R Z1418 u12 12) u26 26),(R Z5164 u102 102),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨Z2329,Z5847,Z2329,Z2329⟩,⟨(R u44 Z3083 44),(R Z7546 u88 88),(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4517 u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5292,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2495,(R (R Z6538 u34 34) u98 98),Z2495,Z2495⟩,⟨(R u63 Z3244 63),(R (R Z7763 u34 34) u98 98),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3496,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1005,(R Z4801 u72 72),Z1005,Z1005⟩,⟨Z2007,(R Z5621 u102 102),Z2007,Z2007⟩,⟨(R u113 Z2745 113),(R (R Z6957 u88 88) u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3701,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1264 90),(R Z4900 u72 72),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2142,Z5748,Z2142,Z2142⟩,⟨(R u113 Z2956 113),(R (R (R (R Z7255 u34 34) u82 82) u98 98) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z677,(R Z3992 u72 72),Z677,Z677⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5190,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2352,Z5865,Z2352,Z2352⟩,⟨(R Z3122 u108 108),(R (R (R Z7595 u34 34) u98 98) u118 118),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4592 u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1654 u88 88),Z5310,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2527 113),(R (R (R Z6564 u34 34) u98 98) u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3298 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z926,Z4656,Z926,Z926⟩,⟨Z1817,Z5458,Z1817,Z1817⟩,⟨(R u49 Z2595 49),(R (R Z6762 u82 82) u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z258,Z3560,Z258,Z258⟩,⟨(R u86 Z1110 86),(R Z4841 u72 72),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u36 Z2037 36),Z5661,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u127 Z2834 127),(R (R Z7058 u34 34) u98 98),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u90 Z502 90),Z3762,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 (R Z1340 u82 82) 90),Z5096,(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨Z2229,(R Z5804 u102 102),Z2229,Z2229⟩,⟨Z3005,(R Z7381 u118 118),Z3005,Z3005⟩⟩,⟨⟨Z712,Z4164,Z712,Z712⟩,⟨Z1495,Z5244,Z1495,Z1495⟩,⟨Z2375,(R (R (R Z6194 u34 34) u82 82) u98 98),Z2375,Z2375⟩,⟨Z3195,(R (R Z7689 u34 34) u98 98),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3376,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z966,Z4704,Z966,Z966⟩,⟨Z1911,Z5486,Z1911,Z1911⟩,⟨Z2645,(R (R Z6808 u34 34) u98 98),Z2645,Z2645⟩⟩,⟨⟨(R u79 Z344 79),Z3616,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1155,(R (R Z4869 u72 72) u102 102),Z1155,Z1155⟩,⟨(R (R (R Z2078 u72 72) u100 100) u102 102),Z5706,(R (R (R Z2078 u72 72) u100 100) u102 102),(R (R (R Z2078 u72 72) u100 100) u102 102)⟩,⟨Z2881,Z7155,Z2881,Z2881⟩⟩,⟨⟨(R u76 Z593 76),Z3830,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1382,Z5143,Z1382,Z1382⟩,⟨(R u44 Z2254 44),Z5820,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3049 127),(R (R (R Z7523 u34 34) u88 88) u98 98),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4356,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u86 Z1535 86),Z5266,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2401,(R (R Z6411 u34 34) u98 98),Z2401,Z2401⟩,⟨Z3226,(R (R Z7745 u34 34) u98 98),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3456,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z983,(R Z4772 u72 72),Z983,Z983⟩,⟨Z1940,Z5507,Z1940,Z1940⟩,⟨(R Z2696 u100 100),(R Z6881 u118 118),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u1 Z411 1),Z3668,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1200,(R Z4887 u72 72),Z1200,Z1200⟩,⟨Z2121,Z5735,Z2121,Z2121⟩,⟨(R u49 Z2920 49),(R Z7224 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z634 15),Z3873,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u90 Z1424 90),Z5174,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2339,Z5851,Z2339,Z2339⟩,⟨Z3093,(R Z7551 u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z753 79),Z4528,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5297,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2503 u108 108),(R (R Z6546 u34 34) u98 98),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3249 127),(R (R Z7767 u34 34) u98 98),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3503,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4806 u72 72),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2015,Z5634,Z2015,Z2015⟩,⟨Z2761,(R (R Z6982 u34 34) u98 98),Z2761,Z2761⟩⟩,⟨⟨Z477,Z3724,Z477,Z477⟩,⟨(R u90 Z1271 90),Z5058,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u44 Z2152 44),Z5752,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2966,(R (R Z7290 u82 82) u118 118),Z2966,Z2966⟩⟩,⟨⟨Z692,(R Z4024 u72 72),Z692,Z692⟩,⟨(R u76 Z1440 76),Z5210,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2356,(R (R Z5915 u34 34) u98 98),Z2356,Z2356⟩,⟨(R u63 Z3126 63),Z7636,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z811,(R Z4596 u102 102),Z811,Z811⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5432,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2531 113),Z6576,(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3317,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z941,Z4663,Z941,Z941⟩,⟨(R u36 Z1828 36),Z5462,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2607 49),Z6772,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u86 Z281 86),Z3585,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R Z4847 u72 72),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨(R u36 Z2041 36),(R Z5677 u102 102),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u127 Z2846 127),(R Z7092 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z524 15),Z3769,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1345,Z5101,Z1345,Z1345⟩,⟨(R Z2236 u108 108),(R Z5808 u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u90 Z3009 90),(R (R Z7450 u34 34) u98 98),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z716,Z4228,Z716,Z716⟩,⟨Z1503,Z5251,Z1503,Z1503⟩,⟨Z2381,(R Z6232 u82 82),Z2381,Z2381⟩,⟨Z3200,(R (R (R Z7695 u34 34) u98 98) u118 118),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3393,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z971,(R Z4751 u72 72),Z971,Z971⟩,⟨(R Z1918 u102 102),Z5491,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u36 Z2666 36),Z6826,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨Z365,Z3620,Z365,Z365⟩,⟨(R Z1176 u88 88),(R (R Z4873 u72 72) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R (R Z2082 u72 72) u100 100) u102 102),(R Z5719 u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102)⟩,⟨Z2885,(R (R (R Z7178 u34 34) u82 82) u98 98),Z2885,Z2885⟩⟩,⟨⟨(R u76 Z603 76),Z3847,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1390,Z5147,Z1390,Z1390⟩,⟨Z2300,Z5833,Z2300,Z2300⟩,⟨(R u127 Z3057 127),(R (R (R Z7528 u34 34) u88 88) u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4361,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u90 Z1539 90),(R Z5280 u102 102),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6456 u34 34) u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3232 63),(R (R Z7750 u34 34) u98 98),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3464,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z987,(R Z4777 u72 72),Z987,Z987⟩,⟨(R Z1950 u34 34),Z5591,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2700,Z6925,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z434 65),Z3675,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1205 u22 22),(R Z4891 u72 72),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2131,Z5740,Z2131,Z2131⟩,⟨(R u49 Z2932 49),(R Z7237 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z648 79),Z3879,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u76 Z1428 76),Z5178,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2343,Z5857,Z2343,Z2343⟩,⟨Z3108,(R (R Z7566 u88 88) u118 118),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z760 15),Z4540,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1606,Z5302,Z1606,Z1606⟩,⟨(R u49 Z2510 49),(R (R Z6555 u34 34) u98 98),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3253 127),Z7829,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3519,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4810 u72 72),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2024,Z5639,Z2024,Z2024⟩,⟨(R Z2775 u22 22),(R (R Z6995 u34 34) u98 98),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R Z484 u26 26),Z3738,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 Z1318 90),(R Z5064 u102 102),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2172,(R Z5792 u102 102),Z2172,Z2172⟩,⟨(R Z2989 u26 26),(R Z7313 u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z696,(R Z4036 u72 72),Z696,Z696⟩,⟨Z1468,Z5215,Z1468,Z1468⟩,⟨Z2360,(R (R Z5992 u34 34) u98 98),Z2360,Z2360⟩,⟨(R u127 Z3151 127),(R (R Z7644 u34 34) u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4606 u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5443,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2537 113),(R Z6717 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u127 Z3291 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z886 u22 22) u26 26),(R Z4613 u102 102),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z1808,Z5450,Z1808,Z1808⟩,⟨(R u49 Z2545 49),(R Z6748 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3538,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u86 Z1051 86),(R (R Z4829 u72 72) u102 102),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2030,(R Z5654 u102 102),Z2030,Z2030⟩,⟨Z2806,Z7009,Z2806,Z2806⟩⟩,⟨⟨(R u90 Z491 90),Z3747,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1327 90),Z5070,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R (R Z2188 u98 98) u108 108),(R Z5797 u102 102),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨(R u90 Z2995 90),Z7339,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z705,(R Z4047 u72 72),Z705,Z705⟩,⟨Z1478,Z5220,Z1478,Z1478⟩,⟨Z2365,(R (R Z6064 u34 34) u98 98),Z2365,Z2365⟩,⟨(R u127 Z3163 127),(R (R (R Z7650 u34 34) u98 98) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3326,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z952,Z4678,Z952,Z952⟩,⟨Z1871,(R Z5476 u102 102),Z1871,Z1871⟩,⟨(R u113 Z2623 113),(R (R (R Z6796 u34 34) u88 88) u98 98),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3595,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1132,(R Z4853 u72 72),Z1132,Z1132⟩,⟨Z2046,Z5692,Z2046,Z2046⟩,⟨Z2855,(R (R Z7129 u34 34) u98 98),Z2855,Z2855⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3810,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1366,Z5127,Z1366,Z1366⟩,⟨(R u44 Z2243 44),(R Z5813 u102 102),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u63 Z3024 63),(R Z7503 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z721,Z4247,Z721,Z721⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5259 u102 102),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2393,(R (R Z6311 u34 34) u98 98),Z2393,Z2393⟩,⟨Z3210,(R (R Z7737 u34 34) u98 98),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3412,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z976,(R Z4762 u72 72),Z976,Z976⟩,⟨Z1927,Z5497,Z1927,Z1927⟩,⟨Z2682,(R (R Z6844 u34 34) u98 98),Z2682,Z2682⟩⟩,⟨⟨Z375,Z3649,Z375,Z375⟩,⟨Z1187,(R Z4879 u72 72),Z1187,Z1187⟩,⟨Z2107,(R Z5724 u102 102),Z2107,Z2107⟩,⟨(R (R Z2908 u88 88) u118 118),(R (R (R (R Z7205 u34 34) u82 82) u88 88) u98 98),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z3858,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1401,(R Z5161 u102 102),Z1401,Z1401⟩,⟨Z2326,Z5844,Z2326,Z2326⟩,⟨Z3071,(R Z7539 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z746 79),Z4444,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u90 Z1545 90),Z5285,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2454,(R (R Z6534 u34 34) u98 98),Z2454,Z2454⟩,⟨(R u63 Z3239 63),(R (R Z7756 u34 34) u98 98),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3491,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z995,(R Z4782 u72 72),Z995,Z995⟩,⟨Z2002,Z5604,Z2002,Z2002⟩,⟨(R u113 Z2739 113),(R Z6953 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3688,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1259 u26 26),(R Z4897 u72 72),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u44 Z2137 44),Z5745,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u113 Z2952 113),(R (R (R Z7251 u34 34) u82 82) u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z660 79),Z3885,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u90 Z1433 90),Z5186,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2349,Z5862,Z2349,Z2349⟩,⟨Z3119,(R (R Z7591 u34 34) u98 98),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z768 15),Z4547,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1630,Z5307,Z1630,Z1630⟩,⟨(R u49 Z2524 49),(R (R Z6560 u34 34) u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3295 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z917,Z4624,Z917,Z917⟩,⟨(R Z1813 u100 100),(R Z5455 u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2569 113),(R Z6757 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨Z247,Z3555,Z247,Z247⟩,⟨(R u86 Z1058 86),(R Z4837 u72 72),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2034,Z5658,Z2034,Z2034⟩,⟨(R u63 Z2815 63),(R (R Z7039 u82 82) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),Z3759,(R u90 (R u76 Z499 76) 90),(R u90 (R u76 Z499 76) 90)⟩,⟨(R u90 (R Z1336 u82 82) 90),Z5091,(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨(R u44 Z2193 44),(R Z5801 u102 102),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3002,(R (R Z7359 u34 34) u98 98),Z3002,Z3002⟩⟩,⟨⟨Z709,(R Z4155 u102 102),Z709,Z709⟩,⟨Z1491,Z5240,Z1491,Z1491⟩,⟨Z2369,Z6140,Z2369,Z2369⟩,⟨Z3175,(R Z7685 u118 118),Z3175,Z3175⟩⟩⟩,⟨⟨⟨Z35,Z3352,Z35,Z35⟩,⟨Z963,Z4692,Z963,Z963⟩,⟨Z1894,(R Z5480 u102 102),Z1894,Z1894⟩,⟨(R u113 Z2634 113),(R Z6802 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3613,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1150,(R Z4857 u72 72),Z1150,Z1150⟩,⟨Z2050,Z5703,Z2050,Z2050⟩,⟨Z2872,(R (R Z7134 u34 34) u98 98),Z2872,Z2872⟩⟩,⟨⟨(R u79 Z555 79),Z3826,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1375,Z5136,Z1375,Z1375⟩,⟨(R u44 Z2248 44),Z5817,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u63 Z3037 63),(R (R (R Z7512 u34 34) u88 88) u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4336 u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u90 Z1532 90),Z5263,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R Z2398 u102 102),(R Z6372 u88 88),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3222,(R (R Z7741 u34 34) u98 98),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3451,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z980,(R Z4767 u72 72),Z980,Z980⟩,⟨Z1934,Z5504,Z1934,Z1934⟩,⟨Z2691,Z6849,Z2691,Z2691⟩⟩,⟨⟨Z379,Z3663,Z379,Z379⟩,⟨Z1191,(R Z4883 u72 72),Z1191,Z1191⟩,⟨Z2112,Z5730,Z2112,Z2112⟩,⟨Z2912,(R (R (R Z7213 u82 82) u88 88) u118 118),Z2912,Z2912⟩⟩,⟨⟨Z618,Z3864,Z618,Z618⟩,⟨(R u90 Z1421 90),Z5170,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2330,Z5848,Z2330,Z2330⟩,⟨(R u44 Z3085 44),(R Z7548 u88 88),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4519 u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5294,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2496,(R (R Z6539 u34 34) u98 98),Z2496,Z2496⟩,⟨(R u63 Z3245 63),(R (R (R Z7764 u34 34) u98 98) u118 118),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3498,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1006,(R Z4802 u72 72),Z1006,Z1006⟩,⟨Z2009,(R Z5622 u102 102),Z2009,Z2009⟩,⟨(R Z2750 u118 118),(R (R Z6961 u34 34) u98 98),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z455,Z3703,Z455,Z455⟩,⟨(R u90 Z1265 90),(R Z4901 u72 72),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2146,Z5749,Z2146,Z2146⟩,⟨(R u113 Z2958 113),(R (R (R Z7256 u34 34) u82 82) u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z683,(R Z4008 u72 72),Z683,Z683⟩,⟨(R u76 Z1437 76),Z5191,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2353,Z5866,Z2353,Z2353⟩,⟨(R Z3123 u108 108),(R (R Z7596 u34 34) u98 98),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4593 u102 102),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1655,Z5311,Z1655,Z1655⟩,⟨(R u113 Z2528 113),(R (R Z6566 u34 34) u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3299 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z935,Z4658,Z935,Z935⟩,⟨(R u44 (R u36 Z1823 36) 44),Z5459,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u49 Z2596 49),(R Z6765 u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨Z262,Z3561,Z262,Z262⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z4842 u72 72),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2038,Z5662,Z2038,Z2038⟩,⟨(R u127 Z2837 127),(R (R Z7072 u34 34) u98 98),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u90 Z504 90),Z3763,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1341,Z5098,Z1341,Z1341⟩,⟨Z2230,(R Z5805 u102 102),Z2230,Z2230⟩,⟨(R u90 Z3006 90),(R (R Z7413 u34 34) u98 98),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z713,Z4168,Z713,Z713⟩,⟨Z1496,Z5246,Z1496,Z1496⟩,⟨Z2377,(R (R (R Z6195 u34 34) u82 82) u98 98),Z2377,Z2377⟩,⟨Z3197,(R (R Z7690 u34 34) u98 98),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3378,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z967,Z4710,Z967,Z967⟩,⟨Z1912,Z5488,Z1912,Z1912⟩,⟨Z2647,Z6818,Z2647,Z2647⟩⟩,⟨⟨(R u79 Z346 79),Z3617,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1167,(R (R Z4870 u72 72) u102 102),Z1167,Z1167⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),Z5707,(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨Z2882,(R Z7170 u118 118),Z2882,Z2882⟩⟩,⟨⟨(R u76 Z594 76),Z3831,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1387,Z5144,Z1387,Z1387⟩,⟨(R u44 (R u36 Z2256 36) 44),Z5822,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨(R u127 Z3050 127),(R (R (R Z7524 u34 34) u88 88) u98 98),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4357,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1536,Z5267,Z1536,Z1536⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6412 u34 34) u98 98),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3227 u118 118),(R (R (R Z7746 u34 34) u98 98) u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3458,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z984,(R Z4773 u72 72),Z984,Z984⟩,⟨Z1944,Z5508,Z1944,Z1944⟩,⟨(R Z2697 u100 100),(R (R Z6891 u34 34) u98 98),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u1 Z414 1),Z3670,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1201,(R Z4888 u72 72),Z1201,Z1201⟩,⟨Z2122,Z5736,Z2122,Z2122⟩,⟨(R u49 Z2921 49),(R Z7227 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z645 79),Z3874,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1425,Z5175,Z1425,Z1425⟩,⟨Z2340,Z5852,Z2340,Z2340⟩,⟨Z3099,(R Z7561 u88 88),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z754 79),Z4532,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5299,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2504,(R (R Z6547 u34 34) u98 98),Z2504,Z2504⟩,⟨(R u127 Z3250 127),(R (R (R Z7768 u34 34) u98 98) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3508,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4807 u72 72),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2016,Z5635,Z2016,Z2016⟩,⟨Z2764,(R (R Z6992 u34 34) u98 98),Z2764,Z2764⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z3733,(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨Z1287,Z5060,Z1287,Z1287⟩,⟨Z2155,(R Z5789 u102 102),Z2155,Z2155⟩,⟨Z2971,(R Z7291 u82 82),Z2971,Z2971⟩⟩,⟨⟨Z693,(R Z4028 u72 72),Z693,Z693⟩,⟨Z1447,Z5211,Z1447,Z1447⟩,⟨Z2357,Z5968,Z2357,Z2357⟩,⟨(R u63 Z3127 63),Z7640,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4600 u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5436,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2532 113),Z6588,(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3318,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z948,Z4664,Z948,Z948⟩,⟨(R u44 (R u36 Z1835 36) 44),Z5463,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R u49 Z2609 49),Z6773,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u86 Z290 86),Z3589,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),(R Z4848 u72 72),(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨(R u36 Z2042 36),(R Z5678 u102 102),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u127 Z2847 127),(R (R Z7097 u34 34) u98 98),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z531 15),Z3771,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1355,Z5116,Z1355,Z1355⟩,⟨(R Z2237 u108 108),(R Z5809 u102 102),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u90 Z3010 90),(R (R Z7452 u34 34) u98 98),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z717,Z4241,Z717,Z717⟩,⟨Z1504,Z5254,Z1504,Z1504⟩,⟨Z2384,(R (R Z6254 u34 34) u98 98),Z2384,Z2384⟩,⟨Z3201,(R (R Z7696 u34 34) u98 98),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3394,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z972,(R Z4753 u72 72),Z972,Z972⟩,⟨(R Z1919 u102 102),Z5492,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u36 Z2667 36),(R (R Z6829 u34 34) u98 98),(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨Z366,Z3642,Z366,Z366⟩,⟨(R Z1177 u88 88),(R (R Z4874 u72 72) u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2083,(R Z5720 u102 102),Z2083,Z2083⟩,⟨Z2891,(R Z7184 u82 82),Z2891,Z2891⟩⟩,⟨⟨(R u76 Z605 76),Z3848,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1392,(R Z5157 u102 102),Z1392,Z1392⟩,⟨Z2316,Z5839,Z2316,Z2316⟩,⟨(R u127 Z3061 127),(R (R (R (R Z7529 u34 34) u88 88) u98 98) u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4363,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u86 Z1541 86),(R Z5281 u102 102),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6483,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3234 63),(R (R Z7751 u34 34) u98 98),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3465,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z988,(R Z4778 u72 72),Z988,Z988⟩,⟨Z1977,(R Z5599 u102 102),Z1977,Z1977⟩,⟨(R u49 Z2706 49),(R Z6947 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3680,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1235,(R Z4892 u72 72),Z1235,Z1235⟩,⟨Z2133,Z5741,Z2133,Z2133⟩,⟨(R u113 Z2940 113),(R (R (R Z7238 u34 34) u82 82) u98 98),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z656 79),Z3880,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1429,Z5179,Z1429,Z1429⟩,⟨Z2344,Z5858,Z2344,Z2344⟩,⟨Z3110,(R (R Z7568 u34 34) u98 98),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z761 15),Z4541,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1617,Z5303,Z1617,Z1617⟩,⟨(R u49 Z2511 49),(R (R Z6556 u34 34) u98 98),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3254 127),(R Z7830 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3521,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1023,(R Z4811 u72 72),Z1023,Z1023⟩,⟨Z2025,Z5641,Z2025,Z2025⟩,⟨(R Z2776 u22 22),(R (R Z6997 u34 34) u98 98),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z3739,(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨(R u90 Z1320 90),Z5066,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2181,(R Z5793 u102 102),Z2181,Z2181⟩,⟨(R Z2990 u26 26),(R Z7317 u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z697,(R Z4040 u72 72),Z697,Z697⟩,⟨Z1469,Z5216,Z1469,Z1469⟩,⟨Z2361,Z5996,Z2361,Z2361⟩,⟨(R u127 Z3152 127),(R (R Z7645 u34 34) u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4609 u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5445 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2540 113),Z6719,(R u113 Z2540 113),(R u113 Z2540 113)⟩,(R u63 Z3271 63)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36161 ok36161)
