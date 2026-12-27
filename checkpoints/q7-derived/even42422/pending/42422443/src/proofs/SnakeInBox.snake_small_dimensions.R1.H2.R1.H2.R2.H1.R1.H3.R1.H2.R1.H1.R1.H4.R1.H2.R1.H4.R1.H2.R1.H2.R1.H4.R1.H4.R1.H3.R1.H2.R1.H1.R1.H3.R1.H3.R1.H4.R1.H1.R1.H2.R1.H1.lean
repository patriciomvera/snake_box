import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s36097 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195235) (lf 7748524305053594992660) (lf 90117)) (node (lf 56628540203047) (lf 756683907336044560) (lf 56628540203047) (lf 56628540203047)) (node (lf 59928551710733) (lf 105558217064492) (lf 59928551710733) (lf 59928551710733)) (node (lf 7986896947) (lf 13556768842) (lf 7986896947) (lf 7986896947))) (node (node (lf 92918464454791) (lf 963859940119330832) (lf 11409063978) (lf 92918464454791)) (node (lf 59927477723179) (lf 95660598984728) (lf 59927477723179) (lf 59927477723179)) (node (lf 14430134423) (lf 954863182198439990) (lf 14430134423) (lf 14430134423)) (node (lf 16712114361) (lf 1099008064269221996) (lf 16712114361) (lf 16712114361))) (node (node (lf 1224996691971784712) (lf 105564055535660) (lf 134154512400466) (lf 1224996691971784712)) (node (lf 9076653869361651925158) (lf 9150341751067296202780) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7315726437) (lf 9150548944137946316878) (lf 7315726437) (lf 7315726437)) (node (lf 3260675) (lf 74772965195784) (lf 3260675) (lf 3260675))) (node (node (lf 14698111123) (lf 954868685058244672) (lf 108857825738820) (lf 14698111123)) (node (lf 1564855) (lf 7084369471799921393704) (lf 1564855) (lf 1564855)) (node (lf 15906726091) (lf 860280997248581652) (lf 15906726091) (lf 15906726091)) (node (lf 3506487) (lf 8560117989505461846028) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1597575) (lf 3539313) (lf 765702102780821540) (lf 1597575)) (node (lf 8486322024707295297670) (lf 1134986279256424464) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040714439) (lf 981897974504865836) (lf 16040714439) (lf 16040714439)) (node (lf 13724936103172250681444) (lf 1044932977064927282) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 11476770955) (lf 113262784528408) (lf 8707755008982864412714) (lf 11476770955)) (node (lf 131403384971407) (lf 1116988373152940056) (lf 131403384971407) (lf 131403384971407)) (node (lf 138003407790235) (lf 9150449853951027707962) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846119099) (lf 6567707497755597504520) (lf 16846119099) (lf 16846119099))) (node (node (lf 14161207443) (lf 878301994572759086) (lf 8707755013380910923826) (lf 14161207443)) (node (lf 12416639145) (lf 9297942725255005323292) (lf 12416639145) (lf 12416639145)) (node (lf 1099008067021611172) (lf 738665112055087112) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3277077) (lf 909801897694150664) (lf 3277077) (lf 3277077))) (node (node (lf 86321998758028) (lf 119859854393420) (lf 909835982554611782) (lf 86321998758028)) (node (lf 1630403) (lf 9150449844055423057960) (lf 1630403) (lf 1630403)) (node (lf 68726792233005) (lf 1062954525352886292) (lf 68726792233005) (lf 68726792233005)) (node (lf 3293509) (lf 8560181039900245147660) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630814725) (lf 3391869) (lf 945846087204765732) (lf 4630814725)) (node (lf 128104447402149) (lf 963849490866470928) (lf 128104447402149) (lf 128104447402149)) (node (lf 102158438020456222074355730) (lf 819750794793762862) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 9298276040563618513108) (lf 111057050353732) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 81000833945388945089052676) (lf 107212853313564) (lf 115461069619256) (lf 81000833945388945089052676)) (node (lf 133603213598867) (lf 954868679756480536) (lf 133603213598867) (lf 133603213598867)) (node (lf 12839492372788973043788) (lf 9150512907644345892928) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 139105000128748) (lf 93467615510536) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 10537312389) (lf 864791194952532022) (lf 1098979471933341752) (lf 10537312389)) (node (lf 94905178124558541550665770) (lf 9150449837458353291292) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9076870068535266164902) (lf 1044909887320743944) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490079) (lf 6789068428839538032652) (lf 3490079) (lf 3490079))) (node (node (lf 1269903) (lf 1135023667417153620) (lf 8707908148962381332554) (lf 1269903)) (node (lf 963883583311200390) (lf 9150539916047970631720) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7584211047) (lf 1044940127917113380) (lf 7584211047) (lf 7584211047)) (node (lf 3408207) (lf 91269397528596) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13355786375) (lf 107212047581200) (lf 765703200144965670) (lf 13355786375)) (node (lf 25841543503883) (lf 954848888546885656) (lf 25841543503883) (lf 25841543503883)) (node (lf 51132995510293) (lf 7896161322331974303790) (lf 51132995510293) (lf 51132995510293)) (node (lf 2039929) (lf 111057050501194) (lf 2039929) (lf 2039929))) (node (node (lf 5301739535) (lf 878307491728326696) (lf 753732) (lf 5301739535)) (node (lf 134152365310100) (lf 1080980466318344216) (lf 134152365310100) (lf 134152365310100)) (node (lf 106994141370981130044981282) (lf 1117005965339246668) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056439) (lf 127552476479496) (lf 2056439) (lf 2056439))) (node (node (lf 18143619751945) (lf 107214866579514) (lf 945864778902454332) (lf 18143619751945)) (node (lf 68723570860077) (lf 783718697226567720) (lf 68723570860077) (lf 68723570860077)) (node (lf 136905372803241) (lf 76972189843468) (lf 136905372803241) (lf 136905372803241)) (node (lf 3391789) (lf 101164465455116) (lf 3391789) (lf 3391789))) (node (node (lf 1351843) (lf 79167790186512) (lf 1351843) (lf 1351843)) (node (lf 99740291233317385855918146) (lf 1116988373152940076) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13577380161132323242088) (lf 945860936517435434) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3490135) (lf 801722103706828820) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 155655) (lf 3178857) (lf 7748542319452104507412) (lf 155655)) (node (lf 96218610196615) (lf 8043537100045640073232) (lf 96218610196615) (lf 96218610196615)) (node (lf 59929625468941) (lf 981890277923356716) (lf 59929625468941) (lf 59929625468941)) (node (lf 16443662547) (lf 778332) (lf 16443662547) (lf 16443662547))) (node (node (lf 756683911430455428) (lf 1080971122617221136) (lf 129753781469226) (lf 756683911430455428)) (node (lf 59926403915789) (lf 5100634136) (lf 59926403915789) (lf 59926403915789)) (node (lf 1108003719927611542) (lf 1135007169977614390) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8389615707) (lf 76974940848136) (lf 8389615707) (lf 8389615707))) (node (node (lf 9731956873) (lf 113260637044780) (lf 129757942218856) (lf 9731956873)) (node (lf 1515577) (lf 837755296490553372) (lf 1515577) (lf 1515577)) (node (lf 7852630117) (lf 8855419056655101018196) (lf 7852630117) (lf 7852630117)) (node (lf 3350935) (lf 891787497708224520) (lf 3350935) (lf 3350935))) (node (node (lf 8043618171440365453450) (lf 981890282822516800) (lf 1044946171204288580) (lf 8043618171440365453450)) (node (lf 11806208975238779568160) (lf 9150404808059149271080) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16846250187) (lf 81370236289044) (lf 16846250187) (lf 16846250187)) (node (lf 3277117) (lf 76971988451340) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1597587) (lf 3342709) (lf 11006345252) (lf 1597587)) (node (lf 57727112241189) (lf 9297942718657935556624) (lf 57727112241189) (lf 57727112241189)) (node (lf 1974479) (lf 981901273039798316) (lf 1974479) (lf 1974479)) (node (lf 13724936103172250566740) (lf 945860937456959544) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 11476885643) (lf 119859854393368) (lf 101167015591986) (lf 11476885643)) (node (lf 1071961176664260750) (lf 100060658843672) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 137453651968154) (lf 8855392020763685584954) (lf 137453651968154) (lf 137453651968154)) (node (lf 68727732019261) (lf 7748299118475156291592) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 7748434236364146507923) (lf 95662612267043) (lf 8707809056576439468082) (lf 7748434236364146507923)) (node (lf 12953526441) (lf 7822239228152575868956) (lf 12953526441) (lf 12953526441)) (node (lf 7449927719) (lf 9127583752) (lf 7449927719) (lf 7449927719)) (node (lf 3424537) (lf 8560235080896750436360) (lf 3424537) (lf 3424537))) (node (node (lf 270363) (lf 138551552344140) (lf 8707809067571555745862) (lf 270363)) (node (lf 6778626117) (lf 963862685006004264) (lf 6778626117) (lf 6778626117)) (node (lf 110016824881924623630434348) (lf 12819136548) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3227975) (lf 8707773006888699510796) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10000375941) (lf 3506557) (lf 1098968476817063972) (lf 10000375941)) (node (lf 101716168319113) (lf 1134986279256686608) (lf 101716168319113) (lf 101716168319113)) (node (lf 8043744303020015894674) (lf 864786791067549742) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986798647) (lf 6376095812) (lf 7986798647) (lf 7986798647))) (node (node (lf 81000834017453136398098436) (lf 981891931620196380) (lf 134152767569976) (lf 81000834017453136398098436)) (node (lf 16443187379) (lf 113254932774936) (lf 16443187379) (lf 16443187379)) (node (lf 105181121517887267174711324) (lf 9150539929242110165056) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 16980541676) (lf 7453250292487068925960) (lf 16980541676) (lf 16980541676))) (node (node (lf 954848892909928580) (lf 927848737836482614) (lf 8707773031077955321912) (lf 954848892909928580)) (node (lf 138001260109995) (lf 963856087936237596) (lf 138001260109995) (lf 138001260109995)) (node (lf 7584161893) (lf 666609717040283660) (lf 7584161893) (lf 7584161893)) (node (lf 3260709) (lf 6272631652368769122316) (lf 3260709) (lf 3260709))) (node (node (lf 1564815) (lf 1135024764781297750) (lf 1098993765584699474) (lf 1564815)) (node (lf 7047012421) (lf 9298122875837170237480) (lf 7047012421) (lf 7047012421)) (node (lf 7449731119) (lf 12819152934) (lf 7449731119) (lf 7449731119)) (node (lf 3539279) (lf 8560054943508725055508) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13355901063) (lf 89619861700624) (lf 11140562982) (lf 13355901063)) (node (lf 102816082649227) (lf 783718697226534936) (lf 102816082649227) (lf 102816082649227)) (node (lf 12544308438262509764628) (lf 9298276001523035996206) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 13872528070710259515496) (lf 115461539463250) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 11745239183) (lf 963877533915988008) (lf 111063962566726) (lf 11745239183)) (node (lf 30239992635415) (lf 1135039055815114776) (lf 30239992635415) (lf 30239992635415)) (node (lf 1876163) (lf 1080980466318344268) (lf 1876163) (lf 1876163)) (node (lf 2023615) (lf 801715505026449416) (lf 2023615) (lf 2023615))) (node (node (lf 10330428896601853558792) (lf 963872585778118714) (lf 1098987168514752572) (lf 10330428896601853558792)) (node (lf 68723839311901) (lf 92364077367336) (lf 68723839311901) (lf 68723839311901)) (node (lf 1117020816129425576) (lf 909804096918732812) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3440943) (lf 111060070252556) (lf 3440943) (lf 3440943))) (node (node (lf 1351717) (lf 954842291477086224) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385788735498) (lf 100060658843692) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1657395039200723048) (lf 12819251250) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3440987) (lf 7748461254658811691028) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1106053) (lf 3342701) (lf 1044916484390486036) (lf 1106053)) (node (lf 127004935774343) (lf 783705503087034384) (lf 127004935774343) (lf 127004935774343)) (node (lf 43435743043599) (lf 113254932774956) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846315731) (lf 15839256684) (lf 16846315731) (lf 16846315731))) (node (node (lf 1138699) (lf 107213658325016) (lf 93464662868010) (lf 1138699)) (node (lf 25841409253391) (lf 131948911886360) (lf 25841409253391) (lf 25841409253391)) (node (lf 2040021) (lf 9150539923744552026166) (lf 2040021) (lf 2040021)) (node (lf 16980599027) (lf 7305541231908302716936) (lf 16980599027) (lf 16980599027))) (node (node (lf 3422724115) (lf 117660831105068) (lf 97862709379122) (lf 3422724115)) (node (lf 31339772715033) (lf 954848888547016732) (lf 31339772715033) (lf 31339772715033)) (node (lf 7852564517) (lf 9298276037806919712880) (lf 7852564517) (lf 7852564517)) (node (lf 3293453) (lf 1044909887320522760) (lf 3293453) (lf 3293453))) (node (node (lf 51129237020685) (lf 1116998271643877440) (lf 1062964968028782660) (lf 51129237020685)) (node (lf 11806492703664705568800) (lf 8855274917277769089064) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1941613) (lf 891794096455729172) (lf 1941613) (lf 1941613)) (node (lf 3440961) (lf 945832893065232396) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1409359877) (lf 3424633) (lf 11006607396) (lf 1409359877)) (node (lf 31338833158153) (lf 7084387473004291375120) (lf 31338833158153) (lf 31338833158153)) (node (lf 1728595) (lf 1080981565829988396) (lf 1728595) (lf 1728595)) (node (lf 16443662549) (lf 6375899196) (lf 16443662549) (lf 16443662549))) (node (node (lf 1155085) (lf 138551552344088) (lf 11946131506) (lf 1155085)) (node (lf 11289668611578869858322) (lf 1116992771199516696) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 51133398294557) (lf 927847081589702720) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727329366077) (lf 90169080578056) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10182728842672787832836) (lf 954870335063883822) (lf 8707908135768241799218) (lf 10182728842672787832836)) (node (lf 1116998273120780456) (lf 7822257242551085383708) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 16577798375) (lf 105012487749640) (lf 16577798375) (lf 16577798375)) (node (lf 3375389) (lf 1062924286098636808) (lf 3375389) (lf 3375389))) (node (node (lf 221207) (lf 1080977173353726030) (lf 8707908146763358076998) (lf 221207)) (node (lf 5839118407) (lf 7822347321140702724136) (lf 5839118407) (lf 5839118407)) (node (lf 139104396091621) (lf 105014366863396) (lf 139104396091621) (lf 139104396091621)) (node (lf 3539273) (lf 1098955282677727244) (lf 3539273) (lf 3539273)))) (node (node (node (lf 1105927) (lf 3408255) (lf 8707773020082839044132) (lf 1105927)) (node (lf 828755251310133384) (lf 9298275985030361579536) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1744981) (lf 927837185985052718) (lf 1744981) (lf 1744981)) (node (lf 16712130775) (lf 134153237332036) (lf 16712130775) (lf 16712130775))) (node (node (lf 702640716170477700) (lf 1135014318951071772) (lf 14093533244) (lf 702640716170477700)) (node (lf 12416491669) (lf 131948912148504) (lf 12416491669) (lf 12416491669)) (node (lf 778319) (lf 9298122889031309770816) (lf 778319) (lf 778319)) (node (lf 1056863) (lf 97865662087176) (lf 1056863) (lf 1056863))) (node (node (lf 5838921751) (lf 1080963977066709046) (lf 1098979471933538360) (lf 5838921751)) (node (lf 1126004372998078634) (lf 1134992876326453276) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 8121032745) (lf 860280996711710732) (lf 8121032745) (lf 8121032745)) (node (lf 3211559) (lf 7453223273088327909388) (lf 3211559) (lf 3211559))) (node (node (lf 4362346525) (lf 1135026963804553306) (lf 1099008059235991644) (lf 4362346525)) (node (lf 180326886850628) (lf 9298239969427482083368) (lf 180326886850628) (lf 180326886850628)) (node (lf 16175194287) (lf 1044926379995160614) (lf 16175194287) (lf 16175194287)) (node (lf 3277139) (lf 9932668948) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13745036271623) (lf 878301992559493136) (lf 134151559610406) (lf 13745036271623)) (node (lf 1053944579064422562) (lf 92364077334552) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16443416725) (lf 9150422830154240180278) (lf 16443416725) (lf 16443416725)) (node (lf 13872528070710259417144) (lf 1062964968028889170) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 11745222791) (lf 1116999921246863400) (lf 129755660517446) (lf 11745222791)) (node (lf 101717107957927) (lf 6862945485923151052828) (lf 101717107957927) (lf 101717107957927)) (node (lf 1892547) (lf 1117010363385823308) (lf 1892547) (lf 1892547)) (node (lf 8658067569) (lf 828737102790721544) (lf 8658067569) (lf 8658067569))) (node (node (lf 3959660571) (lf 1080966176089964602) (lf 1044950569250865212) (lf 3959660571)) (node (lf 11658900736126696652828) (lf 981877083783659560) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 7449976939) (lf 76972190040076) (lf 7449976939) (lf 7449976939)) (node (lf 3162419) (lf 129751768203276) (lf 3162419) (lf 3162419))) (node (node (lf 10773348921001831055364) (lf 702640709660016656) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1053955576127045770) (lf 1135007169977434156) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194345) (lf 778300) (lf 16175194345) (lf 16175194345)) (node (lf 3178845) (lf 891794094777925652) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1597573) (lf 3441009) (lf 9003056024455457079316) (lf 1597573)) (node (lf 6715398561535624495238) (lf 927820693310373904) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12322920488879339913230) (lf 131948912148524) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 2007157) (lf 105015306321970) (lf 2007157) (lf 2007157))) (node (node (lf 2885902347) (lf 105564055535640) (lf 93464662933546) (lf 2885902347)) (node (lf 11142328850567594852366) (lf 837765192095219736) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 104576584825608357357961242) (lf 864793388137316410) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315739) (lf 8707493781512778776584) (lf 16846315739) (lf 16846315739))) (node (node (lf 10403094675) (lf 131954482479148) (lf 97862709444658) (lf 10403094675)) (node (lf 66524816023593) (lf 1116978477548273692) (lf 66524816023593) (lf 66524816023593)) (node (lf 15638241445) (lf 860264503768612872) (lf 15638241445) (lf 15638241445)) (node (lf 3457297) (lf 7748524298456525225992) (lf 3457297) (lf 3457297))) (node (node (lf 85837127663781805736280084) (lf 113262784528460) (lf 1062977062656868420) (lf 85837127663781805736280084)) (node (lf 565315) (lf 7822284270745919422504) (lf 565315) (lf 565315)) (node (lf 68727060930661) (lf 105013293318164) (lf 68727060930661) (lf 68727060930661)) (node (lf 3547567) (lf 1098955282677530636) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483134469) (lf 3539321) (lf 1044925280483246116) (lf 2483134469)) (node (lf 10920940896786378440712) (lf 9150449830861283524624) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 102158438020456222141603906) (lf 1117024657037197356) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712114389) (lf 6376095804) (lf 16712114389) (lf 16712114389))) (node (node (lf 42333143965709) (lf 878304192388087836) (lf 12348522552) (lf 42333143965709)) (node (lf 12282388627) (lf 1116994970222805016) (lf 12282388627) (lf 12282388627)) (node (lf 68725718556749) (lf 1116998268757835840) (lf 68725718556749) (lf 68725718556749)) (node (lf 114852675792889672658419772) (lf 8560027915313891016712) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10182981046451145187332) (lf 1116999921649516590) (lf 945857082321043512) (lf 10182981046451145187332)) (node (lf 67624059232307) (lf 864776895462899740) (lf 67624059232307) (lf 67624059232307)) (node (lf 16040911015) (lf 945860934235734024) (lf 16040911015) (lf 16040911015)) (node (lf 3522845) (lf 9003074032256896827400) (lf 3522845) (lf 3522845))) (node (node (lf 778263) (lf 963886881576763476) (lf 8707809069770579001418) (lf 778263)) (node (lf 127008023109831) (lf 9298086847040151207976) (lf 127008023109831) (lf 127008023109831)) (node (lf 138554573168874) (lf 909832139095752740) (lf 138554573168874) (lf 138554573168874)) (node (lf 3260747) (lf 738671707312914452) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4765048839) (lf 10939293740) (lf 1098968476817260580) (lf 4765048839)) (node (lf 1044936279962468488) (lf 837755296490422296) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 64327135158341) (lf 1116988373153185838) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577781975) (lf 1044943972181205062) (lf 16577781975) (lf 16577781975))) (node (node (lf 85771571798148) (lf 878301994170105896) (lf 16375513148) (lf 85771571798148)) (node (lf 101167016476820) (lf 963883575726948376) (lf 101167016476820) (lf 101167016476820)) (node (lf 827459) (lf 954876376337989708) (lf 827459) (lf 827459)) (node (lf 974959) (lf 108860778528776) (lf 974959) (lf 974959))) (node (node (lf 14429642887) (lf 1135014320695902262) (lf 6174572604) (lf 14429642887)) (node (lf 35738222026797) (lf 9150539909450900865052) (lf 35738222026797) (lf 35738222026797)) (node (lf 136904835915945) (lf 860288693293219852) (lf 136904835915945) (lf 136904835915945)) (node (lf 3162411) (lf 93467883945996) (lf 3162411) (lf 3162411))) (node (node (lf 303139) (lf 1135043456478969976) (lf 303139) (lf 303139)) (node (lf 1663051) (lf 864786790262095916) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 860288695306485802) (lf 16040911023) (lf 16040911023)) (node (lf 3359063) (lf 127553281785876) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1677860873) (lf 878307490117713936) (lf 1062940778772856870) (lf 1677860873)) (node (lf 33538124898341) (lf 981877083783626776) (lf 33538124898341) (lf 33538124898341)) (node (lf 12618104422856248672278) (lf 8855301946572114755638) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130793) (lf 129755190755420) (lf 16712130793) (lf 16712130793))) (node (node (lf 1187857) (lf 107214061027372) (lf 129755928952906) (lf 1187857)) (node (lf 135802102669479) (lf 7822176177757792567324) (lf 135802102669479) (lf 135802102669479)) (node (lf 1925283) (lf 7896161339924160348238) (lf 1925283) (lf 1925283)) (node (lf 8657969217) (lf 9002839845076273135624) (lf 8657969217) (lf 8657969217))) (node (node (lf 10537361547) (lf 105564055633984) (lf 1062977062656868412) (lf 10537361547)) (node (lf 516151) (lf 7084333443002902364200) (lf 516151) (lf 516151)) (node (lf 7449960523) (lf 1098983321835044876) (lf 7449960523) (lf 7449960523)) (node (lf 3309875) (lf 828739301813977100) (lf 3309875) (lf 3309875))) (node (node (lf 1026913085091496068) (lf 756683905188560912) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 59928551710789) (lf 954865381221548076) (lf 59928551710789) (lf 59928551710789)) (node (lf 8255348851) (lf 13288128575) (lf 8255348851) (lf 8255348851)) (node (lf 3342685) (lf 909808493555908628) (lf 3342685) (lf 3342685)))))) (node (node (node (node (node (lf 155653) (lf 3260771) (lf 891794096254402580) (lf 155653)) (node (lf 88859811084653856798556166) (lf 7600815242275805528080) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59929625468997) (lf 927847081589604396) (lf 59929625468997) (lf 59929625468997)) (node (lf 7718199347) (lf 14094426194) (lf 7718199347) (lf 7718199347))) (node (node (lf 92918464454789) (lf 963877532305375248) (lf 108863060230186) (lf 92918464454789)) (node (lf 59926403964941) (lf 100059182366744) (lf 59926403964941) (lf 59926403964941)) (node (lf 16577650887) (lf 963870381587398710) (lf 16577650887) (lf 16577650887)) (node (lf 16712016057) (lf 5460866824533992112136) (lf 16712016057) (lf 16712016057))) (node (node (lf 1224996691971768328) (lf 107215269134380) (lf 15570108508) (lf 1224996691971768328)) (node (lf 9076653869361651925142) (lf 9297915703657241051164) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7852597349) (lf 9298122896727891165262) (lf 7852597349) (lf 7852597349)) (node (lf 3285391) (lf 1044909887320457224) (lf 3285391) (lf 3285391))) (node (node (lf 12550627467) (lf 954870336271843392) (lf 1062958370958917700) (lf 12550627467)) (node (lf 1564847) (lf 819747496258879528) (lf 1564847) (lf 1564847)) (node (lf 15906726059) (lf 12819005460) (lf 15906726059) (lf 15906726059)) (node (lf 3359035) (lf 8707691942095406694412) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1204363) (lf 3178869) (lf 8560054952304818077732) (lf 1204363)) (node (lf 1384489) (lf 783705505100316688) (lf 1384489) (lf 1384489)) (node (lf 13893165199) (lf 1080977167783411756) (lf 13893165199) (lf 13893165199)) (node (lf 13724936103172250681428) (lf 101161445589048) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 13624254603) (lf 116561319460888) (lf 8707773023381373927466) (lf 13624254603)) (node (lf 131403384938639) (lf 1135002771930857496) (lf 131403384938639) (lf 131403384938639)) (node (lf 137453652033738) (lf 9298023806540972556346) (lf 137453652033738) (lf 137453652033738)) (node (lf 9298289549712696230074) (lf 666607515668217864) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12013756563) (lf 837765199141748782) (lf 8707773027779420438578) (lf 12013756563)) (node (lf 16711622839) (lf 6863008536317934354460) (lf 16711622839) (lf 16711622839)) (node (lf 1892455) (lf 747672311309844488) (lf 1892455) (lf 1892455)) (node (lf 3293461) (lf 8560199052099731406856) (lf 3293461) (lf 3293461))) (node (node (lf 10537353364) (lf 131954482479180) (lf 8560199086184591867974) (lf 10537353364)) (node (lf 1663171) (lf 9298023796645367906344) (lf 1663171) (lf 1663171)) (node (lf 110016824881924623630630988) (lf 1062930883168428052) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3342661) (lf 8707754992490189996044) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9463472261) (lf 3416479) (lf 90166128050212) (lf 9463472261)) (node (lf 101716168335497) (lf 981863889644388368) (lf 101716168335497) (lf 101716168335497)) (node (lf 133605361377491) (lf 7822239238048180518958) (lf 133605361377491) (lf 133605361377491)) (node (lf 2023543) (lf 115461539381316) (lf 2023543) (lf 2023543))) (node (node (lf 81000834017446539126980612) (lf 927848736091652124) (lf 12348784696) (lf 81000834017446539126980612)) (node (lf 8929061901273685835922) (lf 1080969471201902616) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12839352759550854397980) (lf 9298086860234290741312) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 139105000128748) (lf 6567806576947399835656) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 117108525670533) (lf 878307492667850806) (lf 891813887463702584) (lf 117108525670533)) (node (lf 94905178124558541550665754) (lf 9298023790048298139676) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1908841) (lf 1062924286098661384) (lf 1908841) (lf 1908841)) (node (lf 3522847) (lf 666609715228344332) (lf 3522847) (lf 3522847))) (node (node (lf 1564827) (lf 981902379597906006) (lf 9003074068540780544074) (lf 1564827)) (node (lf 1035941177349128326) (lf 9298113868637915480104) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584211023) (lf 1044925280483532836) (lf 7584211023) (lf 7584211023)) (node (lf 3440975) (lf 93468420816916) (lf 3440975) (lf 3440975)))) (node (node (node (lf 11208351879) (lf 734172510832263184) (lf 8707628905994274553894) (lf 11208351879)) (node (lf 90068884532267570048622626) (lf 1116978477548142616) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 64327672045589) (lf 8855392014166615818286) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528440393785) (lf 1044946171204460618) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 5301985295) (lf 107213658619944) (lf 15570108484) (lf 5301985295)) (node (lf 134152767963284) (lf 1117009263874179096) (lf 134152767963284) (lf 134152767963284)) (node (lf 1892581) (lf 1135020364117164108) (lf 1892581) (lf 1892581)) (node (lf 2056431) (lf 129751499767816) (lf 2056431) (lf 2056431))) (node (node (lf 31337759285257) (lf 927843788759089210) (lf 108857825738812) (lf 31337759285257)) (node (lf 68723570860061) (lf 819747494782402600) (lf 68723570860061) (lf 68723570860061)) (node (lf 1117024664621465828) (lf 891817738975625228) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3457325) (lf 9395732492) (lf 3457325) (lf 3457325))) (node (node (lf 1368227) (lf 819734300642705424) (lf 1368227) (lf 1368227)) (node (lf 99739700883462732043010058) (lf 1135002771930857516) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13577380161132323242088) (lf 105014769713194) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3539287) (lf 8560090972305744085012) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 155659) (lf 3178861) (lf 909808494763917332) (lf 155659)) (node (lf 127005338443943) (lf 8855193839290336739344) (lf 127005338443943) (lf 127005338443943)) (node (lf 12249124504285601153036) (lf 1080969471201902636) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16443662515) (lf 15570108479) (lf 16443662515) (lf 16443662515))) (node (node (lf 92368171745412) (lf 1116999919636250640) (lf 134151828045866) (lf 92368171745412)) (node (lf 59927477723149) (lf 113254932512792) (lf 59927477723149) (lf 59927477723149)) (node (lf 1761493) (lf 7822347328837284118582) (lf 1761493) (lf 1761493)) (node (lf 8389615675) (lf 6567671468958578475016) (lf 8389615675) (lf 8389615675))) (node (node (lf 9731940489) (lf 113262784528428) (lf 134155988795496) (lf 9731940489)) (node (lf 35737953558569) (lf 864776894657429532) (lf 35737953558569) (lf 35737953558569)) (node (lf 7315693637) (lf 9150666041026793046100) (lf 7315693637) (lf 7315693637)) (node (lf 3293449) (lf 909801896486141960) (lf 3293449) (lf 3293449))) (node (node (lf 1286173) (lf 981891934036115520) (lf 1062960569982206020) (lf 1286173)) (node (lf 11806492703664705601592) (lf 9297978760649094119464) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16846250155) (lf 105013293121556) (lf 16846250155) (lf 16846250155)) (node (lf 3350935) (lf 1062926485121630220) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 11006410788) (lf 7158066364012550996100)) (node (lf 31338833174537) (lf 7084369458605781860368) (lf 31338833174537) (lf 31338833174537)) (node (lf 1695889) (lf 1080980466318344236) (lf 1695889) (lf 1695889)) (node (lf 139104933028083) (lf 1062950674377728056) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13624369291) (lf 131952334995480) (lf 11945869362) (lf 13624369291)) (node (lf 1071961176664227982) (lf 927841584031383576) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1126020317460381850) (lf 9150539925943575281722) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 70926889558125) (lf 666607517815701512) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1220629) (lf 95662612439086) (lf 1044932977064902706) (lf 1220629)) (node (lf 16711688377) (lf 9150404801462079504412) (lf 16711688377) (lf 16711688377)) (node (lf 7986798631) (lf 860285394489851912) (lf 7986798631) (lf 7986798631)) (node (lf 3473689) (lf 8707809033486695284744) (lf 3473689) (lf 3473689))) (node (node (lf 270359) (lf 954876383787122766) (lf 1044943972181180486) (lf 270359)) (node (lf 5704818693) (lf 1080956277062467624) (lf 5704818693) (lf 5704818693)) (node (lf 110016824868412175078228012) (lf 801730900001177636) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3342663) (lf 8707809035685718540300) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074117765) (lf 3539325) (lf 891802892347424804) (lf 11074117765)) (node (lf 128105521160357) (lf 8855391997673941401616) (lf 128105521160357) (lf 128105521160357)) (node (lf 8929188018558074372242) (lf 7822284274044454305838) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986667575) (lf 127550328922180) (lf 7986667575) (lf 7986667575))) (node (node (lf 86321394720907) (lf 1080971123422527516) (lf 557116) (lf 86321394720907)) (node (lf 12013838485) (lf 116553870311448) (lf 12013838485) (lf 12013838485)) (node (lf 12839492372788570325020) (lf 9298113881832055013440) (lf 12839492372788570325020) (lf 12839492372788570325020)) (node (lf 1056891) (lf 765686709618032648) (lf 1056891) (lf 1056891))) (node (node (lf 1237015) (lf 954870335600754742) (lf 945857082992246840) (lf 1237015)) (node (lf 138001260109979) (lf 981870486714155036) (lf 138001260109979) (lf 138001260109979)) (node (lf 8121098345) (lf 860277698176778252) (lf 8121098345) (lf 8121098345)) (node (lf 3309861) (lf 90169349013516) (lf 3309861) (lf 3309861))) (node (node (lf 104463940632718) (lf 1135024766928781398) (lf 9003056058540317540434) (lf 104463940632718)) (node (lf 4765294601) (lf 8855419032465845207080) (lf 4765294601) (lf 4765294601)) (node (lf 16175194347) (lf 91265841004582) (lf 16175194347) (lf 16175194347)) (node (lf 3162451) (lf 97866467393556) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13356032135) (lf 107212047745040) (lf 11140628518) (lf 13356032135)) (node (lf 129205167055019) (lf 819747494782369816) (lf 129205167055019) (lf 129205167055019)) (node (lf 16443416787) (lf 7084387493895012302902) (lf 16443416787) (lf 16443416787)) (node (lf 113643749955258445950943288) (lf 115455097012306) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 13892722831) (lf 981891932425502760) (lf 115462009143366) (lf 13892722831)) (node (lf 65424633258023) (lf 1135043453861691416) (lf 65424633258023) (lf 65424633258023)) (node (lf 1876131) (lf 1117009263874179148) (lf 1876131) (lf 1876131)) (node (lf 1958079) (lf 801715506637062152) (lf 1958079) (lf 1958079))) (node (node (lf 10330428900450345598984) (lf 963877535123947578) (lf 111056849027132) (lf 10330428900450345598984)) (node (lf 68723570745373) (lf 927833887449907240) (lf 68723570745373) (lf 68723570745373)) (node (lf 1117024664621465768) (lf 945860934504169484) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3457327) (lf 115458116829196) (lf 3457327) (lf 3457327))) (node (node (lf 10773096719422698307588) (lf 1116971880478343184) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 129207314800843) (lf 954863182198259756) (lf 129207314800843) (lf 129207314800843)) (node (lf 1657395039200706664) (lf 12819300408) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3473755) (lf 828743701471100948) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 1062930883168403476) (lf 1138821)) (node (lf 100617059360903) (lf 819734300642869264) (lf 100617059360903) (lf 100617059360903)) (node (lf 61028197523471) (lf 116553870311468) (lf 61028197523471) (lf 61028197523471)) (node (lf 16846315699) (lf 15838576735) (lf 16846315699) (lf 16846315699))) (node (node (lf 2885787659) (lf 10939105304) (lf 1044928579018129450) (lf 2885787659)) (node (lf 61026049810471) (lf 136347495268376) (lf 61026049810471) (lf 61026049810471)) (node (lf 16644751572) (lf 9298113876334496874550) (lf 16644751572) (lf 16644751572)) (node (lf 16980599019) (lf 7453115184498247565320) (lf 16980599019) (lf 16980599019))) (node (node (lf 5570207763) (lf 119857706909740) (lf 1044932977064640562) (lf 5570207763)) (node (lf 66524279136297) (lf 963856087935975452) (lf 66524279136297) (lf 66524279136297)) (node (lf 6778560549) (lf 1564767) (lf 6778560549) (lf 6778560549)) (node (lf 3326221) (lf 1062924286098440200) (lf 3326221) (lf 3326221))) (node (node (lf 51131384569877) (lf 1116999922857476160) (lf 127550328897604) (lf 51131384569877)) (node (lf 1581246) (lf 9297996775047603634216) (lf 1581246) (lf 1581246)) (node (lf 68727060930667) (lf 909832138022010900) (lf 68727060930667) (lf 68727060930667)) (node (lf 3473729) (lf 76971988516876) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2483101701) (lf 3449251) (lf 127554355527716) (lf 2483101701)) (node (lf 57728185999397) (lf 9297996761853464100880) (lf 57728185999397) (lf 57728185999397)) (node (lf 50033618231379) (lf 1117010363385823276) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028069) (lf 108858027065404) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 15944059559947) (lf 89620667007004) (lf 127555295051826) (lf 15944059559947)) (node (lf 11289920813158002606098) (lf 1135007169977434136) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 68725718605901) (lf 954868679756578880) (lf 68725718605901) (lf 68725718605901)) (node (lf 68727329235005) (lf 738665110243147784) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10182981046451145187346) (lf 963877534318641198) (lf 101161244262456) (lf 10182981046451145187346)) (node (lf 1531963) (lf 8855274910680699322396) (lf 1531963) (lf 1531963)) (node (lf 15638257863) (lf 74773166522376) (lf 15638257863) (lf 15638257863)) (node (lf 3440925) (lf 1098953083654471688) (lf 3440925) (lf 3440925))) (node (node (lf 221199) (lf 1117005965339246659) (lf 9003056051943247773766) (lf 221199)) (node (lf 6912925767) (lf 7896134297435675148328) (lf 6912925767) (lf 6912925767)) (node (lf 1135039063399416036) (lf 90166329376804) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3162443) (lf 8707908114877520871436) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1006706695) (lf 3441023) (lf 945846087875969060) (lf 1006706695)) (node (lf 1044936279962468516) (lf 756690501989793816) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 51132995625029) (lf 954858784151928878) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130743) (lf 909835982755938374) (lf 16712130743) (lf 16712130743))) (node (node (lf 79174300680324) (lf 92369915838504) (lf 753724) (lf 79174300680324)) (node (lf 16443187365) (lf 136347495530520) (lf 16443187365) (lf 16443187365)) (node (lf 843877) (lf 9150666030031676768320) (lf 843877) (lf 843877)) (node (lf 1007735) (lf 101164197019656) (lf 1007735) (lf 1007735))) (node (node (lf 12282159251) (lf 1080971125167358006) (lf 108856349327420) (lf 12282159251)) (node (lf 1126004372998078618) (lf 7822347314543632957468) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 108807751488355205487820840) (lf 12818939916) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3309863) (lf 738667310877016076) (lf 3309863) (lf 3309863))) (node (node (lf 2214797329) (lf 1135026965952036954) (lf 9003074085033454960744) (lf 2214797329)) (node (lf 180324605132808) (lf 9298275998224501112872) (lf 180324605132808) (lf 180324605132808)) (node (lf 16040943823) (lf 1062940778773078054) (lf 16040943823) (lf 16040943823)) (node (lf 3342675) (lf 108861583835156) (lf 3342675) (lf 3342675)))) (node (node (node (lf 22541129293831) (lf 837759150552727568) (lf 91264028999718) (lf 22541129293831)) (node (lf 1053937981793255562) (lf 927833887449874456) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 134154714497172) (lf 864791189114060854) (lf 134154714497172) (lf 134154714497172)) (node (lf 13872528070710125199416) (lf 1098993770618060882) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 13892706439) (lf 1134999476013858856) (lf 134153707094086) (lf 13892706439)) (node (lf 101717107957911) (lf 7084306414808068325404) (lf 101717107957911) (lf 101717107957911)) (node (lf 1892515) (lf 1117024657037197388) (lf 1892515) (lf 1892515)) (node (lf 8658067521) (lf 7305739390291907379208) (lf 8658067521) (lf 8658067521))) (node (node (lf 6107144219) (lf 1080971125435793466) (lf 127550328897596) (lf 6107144219)) (node (lf 1564735) (lf 1080956277062205480) (lf 1564735) (lf 1564735)) (node (lf 8255283307) (lf 1044912086343999500) (lf 8255283307) (lf 8255283307)) (node (lf 3195187) (lf 134149814779916) (lf 3195187) (lf 3195187))) (node (node (lf 10773348923200854310916) (lf 7084252365015470014480) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1053962173196812426) (lf 864793387331960876) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175177961) (lf 557119) (lf 16175177961) (lf 16175177961)) (node (lf 3244381) (lf 81370034962452) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 1138823) (lf 3457393) (lf 91270471270436) (lf 1138823)) (node (lf 8486322024707362447522) (lf 954842291477250064) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 13893198023) (lf 136347495530540) (lf 13893198023) (lf 13893198023)) (node (lf 68727329415253) (lf 97862910771250) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 5033517067) (lf 107215269134360) (lf 1044928579018194986) (lf 5033517067)) (node (lf 11142328850567594819598) (lf 864786790262095896) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 104576584825608357357895706) (lf 7600923351756606799930) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315707) (lf 6051198663690790535176) (lf 16846315707) (lf 16846315707))) (node (node (lf 12013707411) (lf 136350381572140) (lf 1044932977064706098) (lf 12013707411)) (node (lf 66524816023577) (lf 1134992876326191132) (lf 66524816023577) (lf 66524816023577)) (node (lf 16443613413) (lf 630578720997998600) (lf 16443613413) (lf 16443613413)) (node (lf 3490065) (lf 891787499184635912) (lf 3490065) (lf 3490065))) (node (node (lf 85837127663781805736280076) (lf 116559171977292) (lf 1099005860212703300) (lf 85837127663781805736280076)) (node (lf 581699) (lf 7896071247040891846696) (lf 581699) (lf 581699)) (node (lf 68727060930637) (lf 81370236551188) (lf 68727060930637) (lf 68727060930637)) (node (lf 3178821) (lf 7453376395475658784780) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630618117) (lf 3187075) (lf 1062939679261163556) (lf 4630618117)) (node (lf 10920940896786378424328) (lf 9298023783451228373008) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 102157552558725185994768402) (lf 1135039055815114796) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16980549861) (lf 127556167467068) (lf 16980549861) (lf 16980549861))) (node (node (lf 42334217707533) (lf 864780749122306076) (lf 12348588088) (lf 42334217707533)) (node (lf 16308953267) (lf 1135009369000722456) (lf 16308953267) (lf 16308953267)) (node (lf 51132995575837) (lf 1135012667535753280) (lf 51132995575837) (lf 51132995575837)) (node (lf 114852675792889672658288700) (lf 8707601867903835865096) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10537312403) (lf 1135002774548742190) (lf 101161244327992) (lf 10537312403)) (node (lf 33539064422427) (lf 7600923335263932383260) (lf 33539064422427) (lf 33539064422427)) (node (lf 16577781959) (lf 945830694914506760) (lf 16577781959) (lf 16577781959)) (node (lf 3359007) (lf 6051198665889813790732) (lf 3359007) (lf 3359007))) (node (node (lf 778255) (lf 981901280086278228) (lf 1044946171204436042) (lf 778255)) (node (lf 118211393151111) (lf 7896161319033439420456) (lf 118211393151111) (lf 118211393151111)) (node (lf 138554371817700) (lf 945860936114782244) (lf 138554371817700) (lf 138554371817700)) (node (lf 3342667) (lf 7748371182666264117268) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9597689991) (lf 113262784528419) (lf 8707908128071660404772) (lf 9597689991)) (node (lf 1044936279962452104) (lf 864776894657298456) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 46734814781461) (lf 1135002771931103278) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781943) (lf 1062958370959122502) (lf 16577781943) (lf 16577781943))) (node (node (lf 1171471) (lf 837761900606865448) (lf 13288128580) (lf 1171471)) (node (lf 134152768077988) (lf 1117005965339246616) (lf 134152768077988) (lf 134152768077988)) (node (lf 876647) (lf 963883575726948428) (lf 876647) (lf 876647)) (node (lf 974943) (lf 111059801817096) (lf 974943) (lf 974943))) (node (node (lf 14429905047) (lf 864793393975787578) (lf 127550328700988) (lf 14429905047)) (node (lf 35738222026781) (lf 9298113862040845713436) (lf 35738222026781) (lf 35738222026781)) (node (lf 136905372803301) (lf 105012756185100) (lf 136905372803301) (lf 136905372803301)) (node (lf 3244331) (lf 765688906493804556) (lf 3244331) (lf 3244331))) (node (node (lf 319523) (lf 1135043458626453624) (lf 319523) (lf 319523)) (node (lf 50033081294923) (lf 95662612267052) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040714415) (lf 105014769451050) (lf 16040714415) (lf 16040714415)) (node (lf 3408215) (lf 129752305074196) (lf 3408215) (lf 3408215)))) (node (node (node (lf 2751602697) (lf 107212048007184) (lf 1098969576328888358) (lf 2751602697)) (node (lf 24741897609229) (lf 1080956277062172696) (lf 24741897609229) (lf 24741897609229)) (node (lf 12618104422856248573974) (lf 9150449851752004452406) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 136905775456441) (lf 129749620613212) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10035172900632860393480) (lf 100066497314860) (lf 14093615186) (lf 10035172900632860393480)) (node (lf 100617327796375) (lf 7895963154052764991516) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990851) (lf 8043735292514105196622) (lf 1990851) (lf 1990851)) (node (lf 3162371) (lf 74771354583048) (lf 3162371) (lf 3162371))) (node (node (lf 12550643867) (lf 107215269232704) (lf 1099005860212703292) (lf 12550643867)) (node (lf 516143) (lf 783718699239850024) (lf 516143) (lf 516143)) (node (lf 7181262891) (lf 860277698713649172) (lf 7181262891) (lf 7181262891)) (node (lf 3326259) (lf 7305739392490930634764) (lf 3326259) (lf 3326259))) (node (node (lf 1368103) (lf 6715371526736136437776) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 1080966172666970156) (lf 42336231399437) (lf 42336231399437)) (node (lf 7852679251) (lf 13289119814) (lf 7852679251) (lf 7852679251)) (node (lf 3318163) (lf 81370035027988) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 286725) (lf 3309923) (lf 8560181044298291658772) (lf 286725)) (node (lf 88859811120682653817520134) (lf 7822176171160722800656) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51132458639373) (lf 954868679756480556) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577896691) (lf 14093639762) (lf 16577896691) (lf 16577896691))) (node (node (lf 756683911430455428) (lf 981891930814890000) (lf 11409260586) (lf 756683911430455428)) (node (lf 33538124849165) (lf 102258474057752) (lf 33538124849165) (lf 33538124849165)) (node (lf 14430036119) (lf 1080963973643862070) (lf 14430036119) (lf 14430036119)) (node (lf 1121531563521933496) (lf 6051162634893771505672) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 79724190736521) (lf 10939367468) (lf 15838576732) (lf 79724190736521)) (node (lf 9076653869361651826838) (lf 783712100156801052) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7047258181) (lf 9298276019115222040654) (lf 7047258181) (lf 7047258181)) (node (lf 3293443) (lf 1062924286098374664) (lf 3293443) (lf 3293443))) (node (node (lf 14698111115) (lf 963875884313002048) (lf 1098987168514752580) (lf 14698111115)) (node (lf 1581121) (lf 7822239234749645635624) (lf 1581121) (lf 1581121)) (node (lf 16040943819) (lf 9932890132) (lf 16040943819) (lf 16040943819)) (node (lf 3391803) (lf 76970377838604) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335435) (lf 3277173) (lf 97867541135396) (lf 1335435)) (node (lf 31338833174565) (lf 7822203192758487072784) (lf 31338833174565) (lf 31338833174565)) (node (lf 131405532717255) (lf 1117005965339246636) (lf 131405532717255) (lf 131405532717255)) (node (lf 13724918087124272316500) (lf 105015709040696) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 11476787339) (lf 117658683621400) (lf 1062942977796309034) (lf 11476787339)) (node (lf 855780147877691534) (lf 837769590141796376) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 120410617757850) (lf 954865381221695546) (lf 120410617757850) (lf 120410617757850)) (node (lf 2072701) (lf 666607516205088776) (lf 2072701) (lf 2072701))) (node (node (lf 14161240211) (lf 878304193596047406) (lf 945853784457363506) (lf 14161240211)) (node (lf 106115288719529) (lf 7084369465202851627036) (lf 106115288719529) (lf 106115288719529)) (node (lf 7047274567) (lf 860280996443275272) (lf 7047274567) (lf 7047274567)) (node (lf 3326229) (lf 8707773004689676255240) (lf 3326229) (lf 3326229))) (node (node (lf 10537353356) (lf 136352529055820) (lf 8707773038774536716358) (lf 10537353356)) (node (lf 1728707) (lf 927833887450169384) (lf 1728707) (lf 1728707)) (node (lf 110016824881924623630630956) (lf 747687704472633380) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3162439) (lf 909804096717406220) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10000343173) (lf 3441021) (lf 1044925280483311652) (lf 10000343173)) (node (lf 128105521160359) (lf 1080943082922934288) (lf 128105521160359) (lf 128105521160359)) (node (lf 120410953375891) (lf 9150404811357684154414) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121147479) (lf 115455096930372) (lf 8121147479) (lf 8121147479))) (node (node (lf 81000834017453136398098442) (lf 954870333855924252) (lf 127555697705016) (lf 81000834017453136398098442)) (node (lf 12416606373) (lf 1116998268757737496) (lf 12416606373) (lf 12416606373)) (node (lf 12839492372788973043740) (lf 7896161332227578953792) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16980590836) (lf 765686708007419912) (lf 16980590836) (lf 16980590836))) (node (node (lf 14295474325) (lf 100060658950198) (lf 8560181064089500958776) (lf 14295474325)) (node (lf 94905178124558541550600218) (lf 927827290380402716) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66528037642343) (lf 1098983321566609416) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178789) (lf 8559955859918876213260) (lf 3178789) (lf 3178789))) (node (node (lf 1237135) (lf 1080981571400237142) (lf 1044950569250947154) (lf 1237135)) (node (lf 1035945575395639430) (lf 8855401018067335692328) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584210991) (lf 1062954526426628132) (lf 7584210991) (lf 7584210991)) (node (lf 3457359) (lf 765693305077186580) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13355835527) (lf 878287698908119056) (lf 97867675353126) (lf 13355835527)) (node (lf 90068884478223274941366282) (lf 1134992876326060056) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 64327135043605) (lf 9150539919346505515054) (lf 64327135043605) (lf 64327135043605)) (node (lf 70926621122617) (lf 1062960569982378058) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 9731956875) (lf 927848736896958504) (lf 15838576708) (lf 9731956875)) (node (lf 1499191) (lf 1135023662652096536) (lf 1499191) (lf 1499191)) (node (lf 1925349) (lf 963886874261880908) (lf 1925349) (lf 1925349)) (node (lf 2056383) (lf 134149546344456) (lf 2056383) (lf 2056383))) (node (node (lf 10330320810210796666888) (lf 927848738104918074) (lf 1044943972181000252) (lf 10330320810210796666888)) (node (lf 35738221912093) (lf 837761893560320040) (lf 35738221912093) (lf 35738221912093)) (node (lf 9150666052579048063144) (lf 891789698409218060) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3359023) (lf 9395798028) (lf 3359023) (lf 3359023))) (node (node (lf 1400995) (lf 864770297587499024) (lf 1400995) (lf 1400995)) (node (lf 99740291179273090748661770) (lf 837769590141796396) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1657386792662171752) (lf 1044940128319766570) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3359067) (lf 828743699323617300) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548875) (lf 3244397) (lf 8560199058696801173524) (lf 548875)) (node (lf 100616656707719) (lf 9150341744470226436112) (lf 100616656707719) (lf 100616656707719)) (node (lf 1695823) (lf 1116998268757737516) (lf 1695823) (lf 1695823)) (node (lf 16577880275) (lf 15570821224) (lf 16577880275) (lf 16577880275))) (node (node (lf 92368641532038) (lf 1135014318145765392) (lf 93463052255274) (lf 92368641532038)) (node (lf 11068532865973856059404) (lf 116553870049304) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16711868629) (lf 9150512902146787754038) (lf 16711868629) (lf 16711868629)) (node (lf 8255266907) (lf 630578718649188360) (lf 8255266907) (lf 8255266907))) (node (node (lf 79724123619464) (lf 116561319460908) (lf 134156257230956) (lf 79724123619464)) (node (lf 35737953558553) (lf 85767007600668) (lf 35737953558553) (lf 35737953558553)) (node (lf 7315693605) (lf 9298239993616737894484) (lf 7315693605) (lf 7315693605)) (node (lf 3178765) (lf 945830694041976840) (lf 3178765) (lf 3178765))) (node (node (lf 33537319477269) (lf 1080969474624847936) (lf 115454895603780) (lf 33537319477269)) (node (lf 96718788228421268288241696) (lf 7084387486198430908456) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15772246187) (lf 81370236354580) (lf 15772246187) (lf 15772246187)) (node (lf 3375425) (lf 891789696731480076) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1089541) (lf 3375481) (lf 108862657576996) (lf 1089541)) (node (lf 57728185999399) (lf 819734302119346192) (lf 57728185999399) (lf 57728185999399)) (node (lf 1974417) (lf 1117009263874179116) (lf 1974417) (lf 1974417)) (node (lf 16712114419) (lf 1098983324787834936) (lf 16712114419) (lf 16712114419))) (node (node (lf 13624500363) (lf 131954482479128) (lf 11945934898) (lf 13624500363)) (node (lf 8781505959233624260750) (lf 954863182198259736) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51133398294605) (lf 9298113878533520130106) (lf 51133398294605) (lf 51133398294605)) (node (lf 70926889492541) (lf 8559955857719852957704) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 46731190509587) (lf 107214061273134) (lf 1062947375842820146) (lf 46731190509587)) (node (lf 16711622825) (lf 7084387479601361141788) (lf 16711622825) (lf 16711622825)) (node (lf 6912794663) (lf 801715506838388744) (lf 6912794663) (lf 6912794663)) (node (lf 3490073) (lf 9002956938666584981512) (lf 3490073) (lf 3490073))) (node (node (lf 270351) (lf 963883583041880142) (lf 1062958370959097926) (lf 270351)) (node (lf 97926681115943859833552900) (lf 1116985074618302504) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 110016824881924623227781164) (lf 105014366797860) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3375433) (lf 1044912086343974924) (lf 3375433) (lf 3375433)))) (node (node (node (lf 11074183301) (lf 3359103) (lf 8560181053094384680996) (lf 11074183301)) (node (lf 128104447385737) (lf 9298113855443775946768) (lf 128104447385737) (lf 128104447385737)) (node (lf 8929206032956583854226) (lf 9150449847353957941294) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130803) (lf 129755190755396) (lf 16712130803) (lf 16712130803))) (node (node (lf 86321394720901) (lf 1116999920441557020) (lf 13288128572) (lf 86321394720901)) (node (lf 16443138213) (lf 117653516156952) (lf 16443138213) (lf 16443138213)) (node (lf 778331) (lf 8855401031261475225664) (lf 778331) (lf 778331)) (node (lf 1056887) (lf 8560054936911655288840) (lf 1056887) (lf 1056887))) (node (node (lf 3691192343) (lf 963877534855512118) (lf 9002956965054864048184) (lf 3691192343)) (node (lf 138001260044443) (lf 1080949679992700956) (lf 138001260044443) (lf 138001260044443)) (node (lf 66528037642281) (lf 738667311078342668) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326245) (lf 738667308729532428) (lf 3326245) (lf 3326245))) (node (node (lf 2214830105) (lf 1080983770423492698) (lf 1062977062656868444) (lf 2214830105)) (node (lf 7047012361) (lf 9298140890235679752232) (lf 7047012361) (lf 7047012361)) (node (lf 16175194343) (lf 945847187588923430) (lf 16175194343) (lf 16175194343)) (node (lf 3195219) (lf 101165002326036) (lf 3195219) (lf 3195219)))) (node (node (node (lf 7305658333200028598407) (lf 878297594512916496) (lf 108862791794726) (lf 7305658333200028598407)) (node (lf 129204361715851) (lf 837761893560287256) (lf 129204361715851) (lf 129204361715851)) (node (lf 14295916693) (lf 837769591349788726) (lf 14295916693) (lf 14295916693)) (node (lf 13872528070710259515448) (lf 1044950569250971730) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 11745222795) (lf 1080956280485314600) (lf 13288308806) (lf 11745222795)) (node (lf 93696104730989123407855638) (lf 756690502258327580) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1925351) (lf 1135023662652096588) (lf 1925351) (lf 1925351)) (node (lf 137455464202430) (lf 8560090965708674318344) (lf 137455464202430) (lf 137455464202430))) (node (node (lf 10330428900450345582600) (lf 981886984287633466) (lf 1062960569982206012) (lf 10330428900450345582600)) (node (lf 11658630518499585654812) (lf 954855485616783400) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 1117024664621449384) (lf 945832893937762316) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3506479) (lf 9395994636) (lf 3506479) (lf 3506479))) (node (node (lf 10773348923201055662114) (lf 1134986279256260624) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1053962173398212802) (lf 1080963973643681836) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 132507192107241) (lf 12348809272) (lf 132507192107241) (lf 132507192107241)) (node (lf 3490139) (lf 9002839851673342902292) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204357) (lf 3375473) (lf 1098959680724238356) (lf 1204357)) (node (lf 127005875364007) (lf 864770297587662864) (lf 127005875364007) (lf 127005875364007)) (node (lf 12322920488879339946054) (lf 117653516156972) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16309182643) (lf 16376127604) (lf 16309182643) (lf 16309182643))) (node (node (lf 5033271307) (lf 13086588952) (lf 1062942977796046890) (lf 5033271307)) (node (lf 11142112669538808283150) (lf 138546786959384) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1794139) (lf 9150666024534118629430) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 630578720796672008) (lf 16980599003) (lf 16980599003))) (node (node (lf 5570453523) (lf 119859854393388) (lf 1062947375842558002) (lf 5570453523)) (node (lf 66524279136281) (lf 981870486713892892) (lf 66524279136281) (lf 66524279136281)) (node (lf 15906709733) (lf 12818571356) (lf 15906709733) (lf 15906709733)) (node (lf 3375377) (lf 1098953083654275080) (lf 3375377) (lf 3375377))) (node (node (lf 51131384569869) (lf 1135012670153392192) (lf 129749620588612) (lf 51131384569869)) (node (lf 12953567416) (lf 864783492532666408) (lf 12953567416) (lf 12953567416)) (node (lf 62129722712141) (lf 909808494965243924) (lf 62129722712141) (lf 62129722712141)) (node (lf 3506497) (lf 1044912086343778316) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630585349) (lf 3473785) (lf 129753378816036) (lf 4630585349)) (node (lf 57727112224777) (lf 864770298393133072) (lf 57727112224777) (lf 57727112224777)) (node (lf 63228026216531) (lf 1080983764853276716) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980582645) (lf 111057050353724) (lf 16980582645) (lf 16980582645))) (node (node (lf 15944059559941) (lf 878301993364799516) (lf 129754318340146) (lf 15944059559941)) (node (lf 11289920815357025861650) (lf 864793387331960856) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 51133398229021) (lf 963875879145537600) (lf 51133398229021) (lf 51133398229021)) (node (lf 68726792364093) (lf 7305649318299359805448) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10182981044251920580612) (lf 981891932828155950) (lf 891813885987291192) (lf 10182981044251920580612)) (node (lf 33539064487979) (lf 9150422815860589019164) (lf 33539064487979) (lf 33539064487979)) (node (lf 15638257831) (lf 74773166587912) (lf 15638257831) (lf 15638257831)) (node (lf 3473693) (lf 8707908112678497615880) (lf 3473693) (lf 3473693))) (node (node (lf 778267) (lf 1117005970372755534) (lf 9003074066341757288518) (lf 778267)) (node (lf 5839052807) (lf 8855364989270316662824) (lf 5839052807) (lf 5839052807)) (node (lf 1135039063399416036) (lf 891817740586237988) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3195211) (lf 9003074034455920082956) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2617319431) (lf 3506559) (lf 9002956954059747770404) (lf 2617319431)) (node (lf 1044928033423917192) (lf 85764859985944) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 64327672045651) (lf 963865983540887598) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880279) (lf 945864786217418822) (lf 16577880279) (lf 16577880279))) (node (node (lf 85771571798154) (lf 107213658357800) (lf 15570108476) (lf 85771571798154)) (node (lf 16443187349) (lf 138546787221528) (lf 16443187349) (lf 16443187349)) (node (lf 876645) (lf 9298239982621621616704) (lf 876645) (lf 876645)) (node (lf 1007727) (lf 9127297032) (lf 1007727) (lf 1007727))) (node (node (lf 14429642899) (lf 1116999922186387510) (lf 111055641018428) (lf 14429642899)) (node (lf 1126004372998013082) (lf 7896134290838605381660) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 136905372803303) (lf 9396019212) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326247) (lf 8707601870102859120652) (lf 3326247) (lf 3326247))) (node (node (lf 4362346521) (lf 1117024662070427760) (lf 4362346521) (lf 4362346521)) (node (lf 180326886850568) (lf 819750793317302316) (lf 180326886850568) (lf 180326886850568)) (node (lf 16040943791) (lf 12819185706) (lf 16040943791) (lf 16040943791)) (node (lf 3375445) (lf 115458653700116) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1677795335) (lf 878304191582781456) (lf 891803990382575654) (lf 1677795335)) (node (lf 1053944578863022218) (lf 954855485616750616) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1761367) (lf 7600923349557583544374) (lf 1761367) (lf 1761367)) (node (lf 136905775554793) (lf 127550328922204) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 13892968591) (lf 1135014319756378152) (lf 13556744266) (lf 13892968591)) (node (lf 135802102669491) (lf 756690504405811228) (lf 135802102669491) (lf 135802102669491)) (node (lf 1990891) (lf 1135039055815114828) (lf 1990891) (lf 1990891)) (node (lf 8658034801) (lf 7748461248061741924360) (lf 8658034801) (lf 8658034801))) (node (node (lf 6107389979) (lf 1116994973108994106) (lf 129749620588604) (lf 6107389979)) (node (lf 532543) (lf 1116985074618040360) (lf 532543) (lf 532543)) (node (lf 7315742795) (lf 1062954524816015372) (lf 7315742795) (lf 7315742795)) (node (lf 3227955) (lf 801717703512834060) (lf 3227955) (lf 3227955))) (node (node (lf 11342749829) (lf 702640711807500304) (lf 11342749829) (lf 11342749829)) (node (lf 8634058124478159274122) (lf 102259682132012) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507124990184) (lf 1564740) (lf 132507124990184) (lf 132507124990184)) (node (lf 3277149) (lf 1044916484390223892) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 747687702123823140) (lf 1204359)) (node (lf 8486285992611741450374) (lf 1080943082922672144) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16040714443) (lf 138546787221548) (lf 16040714443) (lf 16040714443)) (node (lf 68727597867093) (lf 945860937054306354) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9597722763) (lf 10939367448) (lf 1062942977796112426) (lf 9597722763)) (node (lf 96218744414351) (lf 95662612267032) (lf 96218744414351) (lf 96218744414351)) (node (lf 138003407855819) (lf 7822284280641524072506) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846250203) (lf 6272559592575707807752) (lf 16846250203) (lf 16846250203))) (node (node (lf 14161191059) (lf 136352529055788) (lf 1062947375842623538) (lf 14161191059)) (node (lf 66524279021593) (lf 783712102170083356) (lf 66524279021593) (lf 66524279021593)) (node (lf 15906676901) (lf 860268901815189512) (lf 15906676901) (lf 15906676901)) (node (lf 3522833) (lf 8707754990291166740488) (lf 3522833) (lf 3522833))) (node (node (lf 86322065875085) (lf 116561319460940) (lf 1099008059235991620) (lf 86322065875085)) (node (lf 614467) (lf 8043645199630836695080) (lf 614467) (lf 614467)) (node (lf 68727060930605) (lf 1044940126843371540) (lf 68727060930605) (lf 68727060930605)) (node (lf 3227973) (lf 7748524300655548481548) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483200005) (lf 3219847) (lf 891802890871013412) (lf 2483200005)) (node (lf 101716168335525) (lf 927820693310636048) (lf 101716168335525) (lf 101716168335525)) (node (lf 102158438002440724053245970) (lf 1135043453861691436) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16980549845) (lf 129749620613180) (lf 16980549845) (lf 16980549845))) (node (node (lf 42334217805837) (lf 878307490923020316) (lf 108863999754296) (lf 42334217805837)) (node (lf 12550824083) (lf 105558217064472) (lf 12550824083) (lf 12550824083)) (node (lf 68725718556701) (lf 7822347334334842257472) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672121417788) (lf 91268592222216) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 117108525670547) (lf 1135014320159031342) (lf 1044936275599589432) (lf 117108525670547)) (node (lf 32439015923739) (lf 7822284264148849655836) (lf 32439015923739) (lf 32439015923739)) (node (lf 16577781927) (lf 74773166784520) (lf 16577781927) (lf 16577781927)) (node (lf 3440927) (lf 81373255860236) (lf 3440927) (lf 3440927))) (node (node (lf 86441664369572614215221262) (lf 1080980471888609364) (lf 1062960569982353482) (lf 86441664369572614215221262)) (node (lf 127008023044231) (lf 8043735271623384268840) (lf 127008023044231) (lf 127008023044231)) (node (lf 138554573168868) (lf 105014367060004) (lf 138554573168868) (lf 138554573168868)) (node (lf 3457357) (lf 738671708923527188) (lf 3457357) (lf 3457357)))) (node (node (node (lf 10134560903) (lf 131954482479139) (lf 9003074047650059616292) (lf 10134560903)) (node (lf 1400875) (lf 85767007469592) (lf 1400875) (lf 1400875)) (node (lf 64327135158293) (lf 7822347324439237607470) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577650871) (lf 945866978798223434) (lf 16577650871) (lf 16577650871))) (node (node (lf 1140973575) (lf 878304193193394216) (lf 13556596804) (lf 1140973575)) (node (lf 134152768077972) (lf 1135020364117164056) (lf 134152768077972) (lf 134152768077972)) (node (lf 942183) (lf 981897974504865868) (lf 942183) (lf 942183)) (node (lf 909407) (lf 115457848393736) (lf 909407) (lf 909407))) (node (node (lf 963870385950048390) (lf 878307492936286266) (lf 129749620391996) (lf 963870385950048390)) (node (lf 68723839311931) (lf 9150666010240467468316) (lf 68723839311931) (lf 68723839311931)) (node (lf 132506789388457) (lf 76972189777932) (lf 132506789388457) (lf 132506789388457)) (node (lf 3260715) (lf 765688907030675468) (lf 3260715) (lf 3260715))) (node (node (lf 352291) (lf 702640708586242064) (lf 352291) (lf 352291)) (node (lf 58829979623499) (lf 954858784151683116) (lf 58829979623499) (lf 58829979623499)) (node (lf 8855513644349823500462) (lf 93464864194602) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3424599) (lf 134150351650836) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2751668233) (lf 927848735286345744) (lf 101166478721066) (lf 2751668233)) (node (lf 59926403964965) (lf 1116985074618007576) (lf 59926403964965) (lf 59926403964965)) (node (lf 14430134471) (lf 9298023804341949300790) (lf 14430134471) (lf 14430134471)) (node (lf 16712130745) (lf 134148203970623) (lf 16712130745) (lf 16712130745))) (node (node (lf 1224988445433233416) (lf 102265520603180) (lf 127557442535506) (lf 1224988445433233416)) (node (lf 135801968418983) (lf 8043537106642709839900) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990819) (lf 8855392031758801862734) (lf 1990819) (lf 1990819)) (node (lf 3187075) (lf 891787497708158984) (lf 3187075) (lf 3187075))) (node (node (lf 14698127515) (lf 927847087293972544) (lf 909835981346619460) (lf 14698127515)) (node (lf 1581247) (lf 7822203205952626606120) (lf 1581247) (lf 1581247)) (node (lf 16040960235) (lf 738671709124853780) (lf 16040960235) (lf 16040960235)) (node (lf 3359031) (lf 7453313345080875483148) (lf 3359031) (lf 3359031))) (node (node (lf 30239724216359) (lf 6862945479326081286160) (lf 30239724216359) (lf 30239724216359)) (node (lf 59929625469003) (lf 1116994970222805036) (lf 59929625469003) (lf 59929625469003)) (node (lf 7852679219) (lf 13288333382) (lf 7852679219) (lf 7852679219)) (node (lf 3514795) (lf 1044916484390289428) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 90119) (lf 3342691) (lf 8707754996888236507156) (lf 90119)) (node (lf 100617059377319) (lf 7895963147455695224848) (lf 100617059377319) (lf 100617059377319)) (node (lf 59928551661581) (lf 963875879145439276) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846332147) (lf 1564764) (lf 16846332147) (lf 16846332147))) (node (node (lf 79174032212100) (lf 1080953530431176720) (lf 127554758180906) (lf 79174032212100)) (node (lf 59927477723173) (lf 105557411594264) (lf 59927477723173) (lf 59927477723173)) (node (lf 16577650839) (lf 1116992771199696950) (lf 16577650839) (lf 16577650839)) (node (lf 2056315) (lf 6272523563778688778248) (lf 2056315) (lf 2056315))) (node (node (lf 9731956877) (lf 13086851116) (lf 16375513180) (lf 9731956877)) (node (lf 9076653868811560468630) (lf 819740897712635932) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7047258149) (lf 8855401042256591503444) (lf 7047258149) (lf 7047258149)) (node (lf 3326211) (lf 1098953083654209544) (lf 3326211) (lf 3326211))) (node (node (lf 14698373275) (lf 963877535526600768) (lf 111056849027140) (lf 14698373275)) (node (lf 35738222010401) (lf 8855256902879259574312) (lf 35738222010401) (lf 35738222010401)) (node (lf 16040943787) (lf 860285395295158292) (lf 16040943787) (lf 16040943787)) (node (lf 3178813) (lf 891789696731414540) (lf 3178813) (lf 3178813)))) (node (node (node (lf 1597579) (lf 3309941) (lf 101166076067876) (lf 1597579)) (node (lf 22542605918217) (lf 8855220860888101011472) (lf 22542605918217) (lf 22542605918217)) (node (lf 1071970524325265550) (lf 1135020364117164076) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 13724936101522781798484) (lf 101161445654584) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 13624270987) (lf 117660831105048) (lf 8707908131370195288106) (lf 13624270987)) (node (lf 1071961176664260774) (lf 864791188308672536) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 137453652033690) (lf 1135009369000869946) (lf 137453652033690) (lf 137453652033690)) (node (lf 68727732084845) (lf 7305577260705321746440) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14161436819) (lf 864786796906020910) (lf 8560235103986494619698) (lf 14161436819)) (node (lf 136901614297257) (lf 819740899189112860) (lf 136901614297257) (lf 136901614297257)) (node (lf 7047274535) (lf 12818907144) (lf 7047274535) (lf 7047274535)) (node (lf 3375385) (lf 945830694713180168) (lf 3375385) (lf 3375385))) (node (node (lf 10537304204) (lf 138549404860492) (lf 945864779573641286) (lf 10537304204)) (node (lf 5704884293) (lf 954855485617045544) (lf 5704884293) (lf 5704884293)) (node (lf 110016382146554406048989228) (lf 860280998322323492) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3211591) (lf 8560199054298754662412) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074084997) (lf 3473789) (lf 1062939679261229092) (lf 11074084997)) (node (lf 128104447402121) (lf 1116971880478769168) (lf 128104447402121) (lf 128104447402121)) (node (lf 8929206034056162730178) (lf 7822257252446690033710) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8121147447) (lf 12818546756) (lf 8121147447) (lf 8121147447))) (node (node (lf 81000834017453136196747268) (lf 963877533110681628) (lf 129754720993336) (lf 81000834017453136196747268)) (node (lf 12416606357) (lf 1135012667535654936) (lf 12416606357) (lf 12416606357)) (node (lf 12839492372788972978204) (lf 8855392024062220468288) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 16980590828) (lf 7305676339897124077576) (lf 16980590828) (lf 16980590828))) (node (node (lf 14295408773) (lf 107214598144054) (lf 909828285973217336) (lf 14295408773)) (node (lf 102816351084699) (lf 954848888547278876) (lf 102816351084699) (lf 102816351084699)) (node (lf 7584161895) (lf 860268902083624972) (lf 7584161895) (lf 7584161895)) (node (lf 3227941) (lf 8707529812508821061644) (lf 3227941) (lf 3227941))) (node (node (lf 1564823) (lf 1117010368419266646) (lf 1062964968028864594) (lf 1564823)) (node (lf 8486466157489704943750) (lf 9150548923247225389096) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449960495) (lf 1062939679261450276) (lf 7449960495) (lf 7449960495)) (node (lf 3490127) (lf 765693306687799316) (lf 3490127) (lf 3490127)))) (node (node (node (lf 11208417415) (lf 878294295977984016) (lf 101166210285606) (lf 11208417415)) (node (lf 90068884532266470469812234) (lf 92361929850904) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12544200348022960848916) (lf 9298113871936450363438) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 66528306077753) (lf 1098989372571549770) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9731956871) (lf 954870334661230632) (lf 16375513156) (lf 9731956871)) (node (lf 31339772796967) (lf 1117024657037197336) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990885) (lf 981901273039798348) (lf 1990885) (lf 1990885)) (node (lf 2023663) (lf 801715504489578504) (lf 2023663) (lf 2023663))) (node (node (lf 10330428900450345598996) (lf 954870335869190202) (lf 1062958370958917692) (lf 10330428900450345598996)) (node (lf 68723839311917) (lf 864783491727196200) (lf 68723839311917) (lf 68723839311917)) (node (lf 1080992019110461608) (lf 909832137485139980) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3408175) (lf 108861046964236) (lf 3408175) (lf 3408175))) (node (node (lf 1466531) (lf 79169937670160) (lf 1466531) (lf 1466531)) (node (lf 99740291233316286277107722) (lf 864791188308672556) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1657395039200723052) (lf 1098983323848310826) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3391835) (lf 828743699860488212) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309933) (lf 8707773011286746021908) (lf 77978150488493595035746308)) (node (lf 127005875314855) (lf 9297915697060171284496) (lf 127005875314855) (lf 127005875314855)) (node (lf 61028197556295) (lf 1135012667535654956) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577880243) (lf 15570108511) (lf 16577880243) (lf 16577880243))) (node (node (lf 92368641532036) (lf 107212852920344) (lf 909820588183748650) (lf 92368641532036)) (node (lf 1433647) (lf 117653515894808) (lf 1433647) (lf 1433647)) (node (lf 2040023) (lf 8855392018564662329398) (lf 2040023) (lf 2040023)) (node (lf 8255135803) (lf 630578719186059272) (lf 8255135803) (lf 8255135803))) (node (node (lf 1204243) (lf 117658683621420) (lf 97861098766386) (lf 1204243)) (node (lf 66524816023607) (lf 927827290380140572) (lf 66524816023607) (lf 66524816023607)) (node (lf 7852564549) (lf 9298276023513268551766) (lf 7852564549) (lf 7852564549)) (node (lf 3244301) (lf 74772965261320) (lf 3244301) (lf 3244301))) (node (node (lf 33537050976269) (lf 1080971125838446656) (lf 1044950569250865220) (lf 33537050976269)) (node (lf 11806492703664705601568) (lf 7822257249148155150376) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 9224444023324234301610) (lf 891817739512496148) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408193) (lf 909804095509397516) (lf 3408193) (lf 3408193)))) (node (node (node (lf 872488965) (lf 3408249) (lf 111061680865316) (lf 872488965)) (node (lf 57727112241161) (lf 9150404794865009737744) (lf 57727112241161) (lf 57727112241161)) (node (lf 16107815056) (lf 1135023662652096556) (lf 16107815056) (lf 16107815056)) (node (lf 16980549875) (lf 12818350140) (lf 16980549875) (lf 16980549875))) (node (node (lf 7453250302387237781643) (lf 136352529055768) (lf 108863597101106) (lf 7453250302387237781643)) (node (lf 1466419) (lf 1080963973643681816) (lf 1466419) (lf 1466419)) (node (lf 68725718605909) (lf 9298276008120105762874) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727329366109) (lf 8707529810309797806088) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 46731190542357) (lf 927848737299611694) (lf 1098976173398655026) (lf 46731190542357)) (node (lf 136902151184553) (lf 837755297698627612) (lf 136902151184553) (lf 136902151184553)) (node (lf 16040927463) (lf 860288693024784392) (lf 16040927463) (lf 16040927463)) (node (lf 3522841) (lf 1044909887320719368) (lf 3522841) (lf 3522841))) (node (node (lf 778273) (lf 981897981551394894) (lf 1098987168514932806) (lf 778273)) (node (lf 1630279) (lf 1134999473396219944) (lf 1630279) (lf 1630279)) (node (lf 139104396091627) (lf 90166329311268) (lf 139104396091627) (lf 139104396091627)) (node (lf 3424585) (lf 1062926485121892364) (lf 3424585) (lf 3424585)))) (node (node (node (lf 738671712145571973) (lf 3383707) (lf 909817290856939556) (lf 738671712145571973)) (node (lf 128105521160329) (lf 9298239956233342550032) (lf 128105521160329) (lf 128105521160329)) (node (lf 8929206034056095482002) (lf 9298023799943902789678) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130791) (lf 129749620613188) (lf 16712130791) (lf 16712130791))) (node (node (lf 702640716170477700) (lf 1134996726765027356) (lf 13556596796) (lf 702640716170477700)) (node (lf 16443138197) (lf 119852807847960) (lf 16443138197) (lf 16443138197)) (node (lf 778327) (lf 9150548936441364922432) (lf 778327) (lf 778327)) (node (lf 1056879) (lf 8707628889501600137224) (lf 1056879) (lf 1056879))) (node (node (lf 5838675991) (lf 981891933365026870) (lf 1044936275599786040) (lf 5838675991)) (node (lf 855786745484361882) (lf 1116978477548535836) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7584161833) (lf 747674510333100044) (lf 7584161833) (lf 7584161833)) (node (lf 3162407) (lf 738667309266403340) (lf 3162407) (lf 3162407))) (node (node (lf 2214830097) (lf 1117012567442522202) (lf 1099005860212703324) (lf 2214830097)) (node (lf 7046995977) (lf 9150666016837537234984) (lf 7046995977) (lf 7046995977)) (node (lf 16175194319) (lf 91265841201190) (lf 16175194319) (lf 16175194319)) (node (lf 3227987) (lf 9932603412) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1122313) (lf 819744752043212816) (lf 127554489745446) (lf 1122313)) (node (lf 837765199679471754) (lf 864783491727163416) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 134704470319253) (lf 7822257256844736544822) (lf 134704470319253) (lf 134704470319253)) (node (lf 13872496543863466164280) (lf 1062964973599031378) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 13892706443) (lf 1080971124227833896) (lf 127556637229126) (lf 13892706443)) (node (lf 93696104730989123407757334) (lf 6715371533333206204444) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990887) (lf 1080981565829988428) (lf 1990887) (lf 1990887)) (node (lf 8658067577) (lf 8707664918298619166728) (lf 8658067577) (lf 8658067577))) (node (node (lf 1269787) (lf 981891933633462330) (lf 115454895603772) (lf 1269787)) (node (lf 11658900734477227884572) (lf 963862685005742120) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1925227) (lf 105012756447244) (lf 1925227) (lf 1925227)) (node (lf 3522863) (lf 127552744914956) (lf 3522863) (lf 3522863))) (node (node (lf 88255274378863047984037892) (lf 6198808649475800924176) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 981897982089117834) (lf 1116992771199516716) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194349) (lf 1564732) (lf 16175194349) (lf 16175194349)) (node (lf 3539291) (lf 81368424349716) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1335429) (lf 3408241) (lf 8707908119275567382548) (lf 1335429)) (node (lf 127005338427527) (lf 79169937834000) (lf 127005338427527) (lf 127005338427527)) (node (lf 12322920488879339945998) (lf 119852807847980) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 9224480056519836713138) (lf 16375513183) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5033287691) (lf 107214597963800) (lf 891806189405896746) (lf 5033287691)) (node (lf 11142328850567594852390) (lf 819750793317302296) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 51133398278219) (lf 9298276005921082507318) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980598971) (lf 8559919828922833928200) (lf 16980598971) (lf 16980598971))) (node (node (lf 10134659219) (lf 131952334995500) (lf 945853783786160178) (lf 10134659219)) (node (lf 35737953443865) (lf 1080949679992438812) (lf 35737953443865) (lf 35737953443865)) (node (lf 16443580645) (lf 127556167467103) (lf 16443580645) (lf 16443580645)) (node (lf 3440913) (lf 7453376393276635529224) (lf 3440913) (lf 3440913))) (node (node (lf 85837127537679366701088780) (lf 1135014321366990912) (lf 134148203970628) (lf 85837127537679366701088780)) (node (lf 1597507) (lf 7600923341861002149928) (lf 1597507) (lf 1597507)) (node (lf 68726792478797) (lf 945837291984273428) (lf 68726792478797) (lf 68726792478797)) (node (lf 3522881) (lf 1062926485121695756) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1409392645) (lf 3506553) (lf 134151425392676) (lf 1409392645)) (node (lf 57728185999369) (lf 8855301925681393827856) (lf 57728185999369) (lf 57728185999369)) (node (lf 50033618214931) (lf 1117012562409111596) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712114405) (lf 115461539381308) (lf 16712114405) (lf 16712114405))) (node (node (lf 24740957921293) (lf 837759151358033948) (lf 134152364916786) (lf 24740957921293)) (node (lf 12550856883) (lf 102259682131992) (lf 12550856883) (lf 12550856883)) (node (lf 68725718605853) (lf 1080969471202000960) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658419804) (lf 738665111853760520) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10182981046450943836164) (lf 1080971124630487086) (lf 909828284765208632) (lf 10182981046450943836164)) (node (lf 33539064487963) (lf 9297996768450533867548) (lf 33539064487963) (lf 33539064487963)) (node (lf 16040911047) (lf 909801897895477256) (lf 16040911047) (lf 16040911047)) (node (lf 3490077) (lf 9003056017858387312648) (lf 3490077) (lf 3490077))) (node (node (lf 188431) (lf 1135020368882270286) (lf 945866978596896842) (lf 188431)) (node (lf 98531217821735768159698950) (lf 9150512894450206359592) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131957302051044) (lf 891802892548751396) (lf 131957302051044) (lf 131957302051044)) (node (lf 3244363) (lf 90169885884436) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4764803079) (lf 3539327) (lf 1062939679261425700) (lf 4764803079)) (node (lf 8560118005452542083208) (lf 819740897712504856) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 51132995624981) (lf 1080959575597350958) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880247) (lf 108858027245638) (lf 16577880247) (lf 16577880247))) (node (node (lf 85771370446980) (lf 878297596123529256) (lf 15838576700) (lf 85771370446980)) (node (lf 16443023509) (lf 954876376337989656) (lf 16443023509) (lf 16443023509)) (node (lf 942181) (lf 9298276011418640646208) (lf 942181) (lf 942181)) (node (lf 1007711) (lf 9127362568) (lf 1007711) (lf 1007711))) (node (node (lf 12282159239) (lf 1135007172595253302) (lf 115454224400444) (lf 12282159239)) (node (lf 9224227823600260169882) (lf 8855392004271011168284) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 132506789404841) (lf 860285394758287372) (lf 132506789404841) (lf 132506789404841)) (node (lf 3424553) (lf 747674507984289804) (lf 3424553) (lf 3424553))) (node (node (lf 4362346513) (lf 1135039060579942512) (lf 4362346513) (lf 4362346513)) (node (lf 180326886834184) (lf 837765192095219756) (lf 180326886834184) (lf 180326886834184)) (node (lf 16040911055) (lf 11409285162) (lf 16040911055) (lf 16040911055)) (node (lf 3424597) (lf 9932865556) (lf 3424597) (lf 3424597)))) (node (node (node (lf 22541666230281) (lf 864780748316999696) (lf 909818389160558630) (lf 22541666230281)) (node (lf 8633913991695749628042) (lf 963862685005709336) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12617996332616565440534) (lf 7822284278442500816950) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16712130805) (lf 129749620588607) (lf 16712130805) (lf 16712130805))) (node (node (lf 7600842263877932630150) (lf 95668450738220) (lf 127556905664586) (lf 7600842263877932630150)) (node (lf 101717107859607) (lf 7600815248872875294748) (lf 101717107859607) (lf 101717107859607)) (node (lf 1925315) (lf 1135043453861691468) (lf 1925315) (lf 1925315)) (node (lf 8658034753) (lf 8560117987306438590472) (lf 8658034753) (lf 8658034753))) (node (node (lf 10537361555) (lf 1135014320964337722) (lf 134148203970620) (lf 10537361555)) (node (lf 516155) (lf 1134999473395957800) (lf 516155) (lf 516155)) (node (lf 7315742763) (lf 1062926485121916940) (lf 7315742763) (lf 7315742763)) (node (lf 3277107) (lf 828739301277106188) (lf 3277107) (lf 3277107))) (node (node (lf 15369314469) (lf 7822122127965194256400) (lf 15369314469) (lf 15369314469)) (node (lf 51132458688581) (lf 927843783054671916) (lf 51132458688581) (lf 51132458688581)) (node (lf 1990771) (lf 778308) (lf 1990771) (lf 1990771)) (node (lf 3293533) (lf 891794094777991188) (lf 3293533) (lf 3293533))))) (node (node (node (node (lf 1335431) (lf 3506545) (lf 93469494558756) (lf 1335431)) (node (lf 8486322021408760414342) (lf 1116971880478507024) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13893197967) (lf 954876376337989676) (lf 13893197967) (lf 13893197967)) (node (lf 112434676557187077582389332) (lf 105015306584114) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10403029131) (lf 13086851096) (lf 8560181056392919564330) (lf 10403029131)) (node (lf 131403384971431) (lf 954858784151683096) (lf 131403384971431) (lf 131403384971431)) (node (lf 138003407855771) (lf 8855301948771138011194) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846250171) (lf 81372987424776) (lf 16846250171) (lf 16846250171))) (node (node (lf 12013723795) (lf 138549404860460) (lf 8560181060790966075442) (lf 12013723795)) (node (lf 12953526455) (lf 7822203199355556839452) (lf 12953526455) (lf 12953526455)) (node (lf 16443547813) (lf 666607518017028104) (lf 16443547813) (lf 16443547813)) (node (lf 3178773) (lf 9002902895471056437256) (lf 3178773) (lf 3178773))) (node (node (lf 86321998758028) (lf 117660831105100) (lf 7748542346939895201862) (lf 86321998758028)) (node (lf 680003) (lf 8855301938875533361192) (lf 680003) (lf 680003)) (node (lf 62129722466349) (lf 1044916484390510612) (lf 62129722466349) (lf 62129722466349)) (node (lf 3260741) (lf 891789698207891468) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630683653) (lf 3375485) (lf 909817289648930852) (lf 4630683653)) (node (lf 92919941079177) (lf 954842291477512208) (lf 92919941079177) (lf 92919941079177)) (node (lf 102158438020455122562727954) (lf 7084369475098456277038) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16443547861) (lf 108858027065412) (lf 16443547861) (lf 16443547861))) (node (node (lf 80999653353768227677749252) (lf 89620667269148) (lf 111063023042616) (lf 80999653353768227677749252)) (node (lf 16308986035) (lf 927847081589604376) (lf 16308986035) (lf 16308986035)) (node (lf 68725718491165) (lf 7896134310629814681664) (lf 68725718491165) (lf 68725718491165)) (node (lf 139105067245805) (lf 6789149491433807593480) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14295408787) (lf 878304194132918326) (lf 1062950674377506872) (lf 14295408787)) (node (lf 67623924949035) (lf 8855301932278463594524) (lf 67623924949035) (lf 67623924949035)) (node (lf 15503777959) (lf 1044940126038065160) (lf 15503777959) (lf 15503777959)) (node (lf 3473695) (lf 6567707499954620760076) (lf 3473695) (lf 3473695))) (node (node (lf 1269911) (lf 1117009268907638868) (lf 1098989367538188362) (lf 1269911)) (node (lf 1035945575865442498) (lf 8855392010868080934952) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1957999) (lf 90166329573412) (lf 1957999) (lf 1957999)) (node (lf 3359055) (lf 9002749779680795328532) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11208302727) (lf 89619861536784) (lf 93469628776486) (lf 11208302727)) (node (lf 32438747504683) (lf 927827290380009496) (lf 32438747504683) (lf 32438747504683)) (node (lf 64327672045637) (lf 9150512897748741242926) (lf 64327672045637) (lf 64327672045637)) (node (lf 9150697582724241866934) (lf 111063492952138) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3154255887) (lf 864783498371137576) (lf 14093533252) (lf 3154255887)) (node (lf 1098979476094877844) (lf 963886874261880856) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 942187) (lf 1080977167783411788) (lf 942187) (lf 942187)) (node (lf 115457138689183988937637950) (lf 9127559176) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 31337759301641) (lf 102265520750650) (lf 134148203774012) (lf 31337759301641)) (node (lf 33539064438813) (lf 9298275991627431346204) (lf 33539064438813) (lf 33539064438813)) (node (lf 136904835899561) (lf 105012756250636) (lf 136904835899561) (lf 136904835899561)) (node (lf 3375405) (lf 97865930522636) (lf 3375405) (lf 3375405))) (node (node (lf 417827) (lf 756683904919994384) (lf 417827) (lf 417827)) (node (lf 50032947060747) (lf 1080959575597105196) (lf 50032947060747) (lf 50032947060747)) (node (lf 1974385) (lf 105014769516586) (lf 1974385) (lf 1974385)) (node (lf 3473751) (lf 801722102096216084) (lf 3473751) (lf 3473751)))) (node (node (node (lf 79790579942186610048679940) (lf 954870333050617872) (lf 11408998442) (lf 79790579942186610048679940)) (node (lf 33538124898317) (lf 1134999473395925016) (lf 33538124898317) (lf 33538124898317)) (node (lf 16577650899) (lf 927841584031563830) (lf 16577650899) (lf 16577650899)) (node (lf 16712114409) (lf 1062977062656868447) (lf 16712114409) (lf 16712114409))) (node (node (lf 1224996691971784716) (lf 107214866432044) (lf 129756465823826) (lf 1224996691971784716)) (node (lf 7010591510958326464662) (lf 8855193845887406506012) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8929278100447367282850) (lf 8043744299713359953998) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3219847) (lf 945830694041911304) (lf 3219847) (lf 3219847))) (node (node (lf 12550627475) (lf 927848738507571264) (lf 945864778902454340) (lf 12550627475)) (node (lf 1564859) (lf 9297942731852075089960) (lf 1564859) (lf 1564859)) (node (lf 16846266603) (lf 747678908379611156) (lf 16846266603) (lf 16846266603)) (node (lf 3424567) (lf 828739303424589836) (lf 3424567) (lf 3424567))) (node (node (lf 30239724199943) (lf 7084306408210998558736) (lf 30239724199943) (lf 30239724199943)) (node (lf 51132458688525) (lf 1135009369000722476) (lf 51132458688525) (lf 51132458688525)) (node (lf 7986896979) (lf 13557555274) (lf 7986896979) (lf 7986896979)) (node (lf 3162467) (lf 1062930883168206868) (lf 3162467) (lf 3162467)))))))
set_option maxRecDepth 524288 in
private def p36097 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe0417f430387020c0a161c1e7058509de0f28276878f0e841e343c387420f0a1dfc3a1077d0f061d083c087e30e8c1f843f387460fca226c3a5089945261d19148a603147493852ab83ca4aaa911c381244516a60f185a8a5ff40dc232902aa5fb04441599283026d1ca641987288553086410f853905514bee81b86af20611d5e41987568fc31ff43f0477f90661dfa97cc5d10be94bde3d08826a5eb1c8c41352f380c64ba410e52f18a7a14d434252ef8b5e16c427f52ed830a480a151c6ed0546072a975c1e70d2e1a4416152e981e203b401552e7803213a406c52e589e2008410e52e39fae434c0c78f6ca5c31a54362444b874a112a960c1e1008e4b0427180d8a5bf07441ad92dd82e2066296dc18501ca072a96cc5150ad11ce63cc8738a5af05d4347843309314b5634b8350a5a73ef48208fb908ae410a968c5350ad12e062e685cb09fd20c64198830954f2a9c5c08a6f061e29aa5c0c31b062a2e02553c31d06260c6455348e1a5a2224418d88e0a5a30c7418c889a9d1b3a349688193032a3a0a968ceab031e3a52746cea31d1a06447805015a02a465c22d91c897131b84360444b8c2a112a558cb8915612cd66508b41166a0d6458c52cfa1ce3f7422d91008897049c22548f191e2264c18b88aea59b0e8c2c684fe99433284606835b17f90d4e1bf8352a597011c02f808497134b2c18b830d17114b2e5d0831118f52ac65588a7d06162b12964c11d08994b1e00c802101094b1695f92c0a5870b0c015826903060d52960c05f043d4afe29e85390dd90ace0ef82b299430d7c1b28ca0a57b0a2c7a552bb874a047422552b98d2e0d4a7ded2b91f76114c7de52b988c2116c82952398aee07741409238a56f0e94225470b8ff61c2a95ac8e511420c5c4bf52b3913e0c5c4bd52b1808a022a3d3c3a10a660f0a3b2c1e30a6a086a384c7a70ec9180606f829a8a5714ac30082eb09c20814384880686ab0dfc1aa52af86fe1a5c1aa52ad82f60692955c58d015a09d2155c38305554aa67ac8f6305023dc2953c2a7254b17642ea84fea547077404982669f533ea49518f9307f23eba951cfa925460fdc7cb52a387fa3ea67d48fa508063e3a950c3ff07f6465294fc03b25354a760ee809b04cd4a6e28583ac8f431fec3d05219822600f422e92192533484c09a47238ff61c8a94bc7a30e4b1e2c39252959e4e3ccc22c8f0ea527100c2028e98a52313b427786a2a51f139427386a2a3d714fc8f5528d8dca1b8c3708215060e071415648179082210c40b528b8b8a16742f352898de60e32922c50900664912943c5090d6216aa942c7590e894a0e3b8871ea5034994376467b8cf61bb293fc09b04c91dc641d8770a4fb49f4288850d233949f68238509209149ee27f862b0b6549e6093844e85db0de417652778a32036293ac2f123d549ce28c927180960362937c0a307dd49b60be817907dd49ae0aa802b02ee072a934c84f0ec9499e3d387bea4cb1a4c34884fe83f316142ee40d983c207e206ac0d50026036210ec1e30439498e05183f0a3d7078c8f552618b120fc41f680250d3213fa1cac37d0729497e0d980fea4bb1a54363525b82e6126a92cc0a307e5495e1bc81fd0b8a0a6c0db82eea4ab012408b802aa4a70dfc34f85cb0dd949461bf86a10dd9493e074810ca473138491c85aaa49b11940888136a4970c5c1888c72a493141c0f8524782160222922c1d9050e07ca921c80d0e8d490634a86c0a47f1f644278726a47b1abc20485aaa47713a427183c2a473202c41d87fea46f1abc2318626a46b076401c828903e548ce2ba85a6a463062c09b522f83b209e40f9522d8aee0a0c2d3522b819e48a60ce81caa44f1e74406c82b1019489635886268e071c0c4128626a44719740ad83028f671ecc41d879aa4431ecc41d8744a43f006c009810b010d4876287803f08ca0eb290dc45d022604da90cc51103e5485e1cf85fb022610fa90ac13724271d24390c8130e41484633a86eca41f053c322920d82d6482e33892098e5a1ff441b52078ba20aaa902c379029a191c17786710efa213c41652038d2a129a047c0a1019d02360478011011948062b191fd8cf21bb22d6c3a323f916a629a824505ee019c10f44d58b5a13542d451ff8aea0ff42d551fd8b1a02b41f841198d3e0d4208bc119022e072a8fdc383055140862ed84268eab0a0481047098e121d528fcc6df0bd221343d3c84f10291e9641d87b28dfb1bf43d24005800a000c3d347bd903a1ef23acc83b0eb147de1fe90e08fa31c0c3e847a7866a17f415a47778e061dda37fc6ff0f4d20f63d9883b10151d4641e8750854b0e0c15251f5806a00cc0178f4e8e9f20ec3a7475b8eea1c66415875a8b7b207438c415582aa056401545b98b7a13942dc51f382ae054c015439386fa0e4a8f8c69523df05f425351ed81be04028f5c06b043d47a63c1884f107d0e3e1ba838ea3cf0204041802aa3cb3d641449088a3c73d2c81a91e18506407a8efc1e3053a09ba8eec2891ee5476e0df81a4a28f476c89d83fb228d476e1ff8405226d45260bc817d07e544fe89f9149080e44da89fc40107f644fa8ecc45f08a645320f7c1d903dd3cee031806703953a1674291d9005e00cc79d51d99d0a3a6c01c8e829d0b00c401b803d1d09475e14582811eb147561408287203d) (ReplayFast.packedGroup 6 0x4f361928394a68305c4345934103351cee394873aa79701542938740811f012404753c990961aea9e3c207054e0a9437381c506094c0e07a9302a78b030c38987a2a78701bc0fd854304b14f0637286c6a77f1bcc9ad8390a7170dfc9c553bd808a4a7c01553bb8e521e441c853b989ca09ca9dbc0db0e0d4ed60978196a7670e3c0cd93b18e6e1e529d7c5190ad14eb60bb817923cd49ae066926aa6f705c49bd53ab82ee05e4015537b86c64dea9d4c14d02d54e9e0be81a4a74b1c743d853a38db211ea39fc5bd0e7d1f063f387c0a743153c03d92c4a73f4d9c080539d82f64aba9cdc6e10d8d4e663898810a6e31bcc1b39370a72f1a5c36353959eda3d941fb8f68a727097c83f53918caa1bb29c7c3db271b172420b538b8d360d4c307c60f0dd94e262e48298a70f00ec0635385a70a10141ff90dca70b43841fd90f4a7071a7c1aa538181be1714945537f86d21bcc1c7537d8dc60d529bdc68b06894de62c18270a6ef1bcc9bac38f0d7a4dce412878ea6e3075c05d9348a6df081c18281c5240d4db63ee847aa6d701e408045eb81b606cc2f553458df24d129b4c2a50556175413a53678e521c5a9b2c1b326914d8e3a687a2a6c349a438a535f8d1e0f6c24d535d871a4d6e987816aa6b347cc182535781c610629aac6a109554d4e0978166a6a30ec49a7c64b02a211ea9a6c0e108320f342f4534b809203429a4c38f264203fa160c69b02fe0b041ab53478b8a4d169929343a622179a998c59b0de212fc0b9868907b61af4998849a8fcb1f9439853418d7a212e39c884aa67f09cc1ab525fa4be066a99ec53504394cee990838ea673053c0b5533782fa12a299ac07b02014cce29f83c4a6631e2c424532f8a1a0a2491a932da48616aa985c68b240a171412f881524d21e0c9858298a657061c35084a8a65304bc0cc53278e5e1fba2f5c34504ba47ea2f2c5eb0d9e1792992c1d126471be41c753218e361e5298fc0e923f54c7628b8568a637206c2f453198146035a98bc69509514c562e183b108314c4e200819aa6231e5c410530f8e5a1e52986c3b107a94c2e0d98344893310cc24c5309a5120402983c7bf0e294c162e891faa607176c8fd52f38b920a6a96bc5330ad14b1608092890bd14b0e3e8879ea57b1a2424c52a7845e40ca94fc05b00ba072a3a0c7050e814a6e0de8806a51703fc2f392898e3a208293fc01b010949ee0708100a4c340ac2879036a4b711647e8524d81da0a92924c5d1054d491e0f392c285470e0c151522b809248aa91ec51b24f50aa60f182a88a57076c295523787064a9a917c1e3258948660f192f2a40b1bc494551ed8a1248da558c51124492a9e284923c91e30c5490248e1899a4b5a42bc40125412156203929e90a723844784851850e4af2300c37b0c01213e5538ab090870dd494441d983b24862420c399253520ee2bd927e9067133492d482b8a2248ba40ec1d924911ff61d192608ff700fc92647ed8086491a158c1df056107ae0ec81ea87230dd41c8429986f60a62131c1dd04c5099e0ee826684cb077413243e9873a0fa23ccc1d723d90bbe1bc82ee840b076c102420383b6080a14dc37b05350a561bd829487cb0e741f2434186ee0d0214bc37b052d07c60ec81f083db07640f641f383b207ca15ac1df05690e361ba838c87170dd41c5438986ea0e221d6c399075910f61cf843c876f0e6c1db4439873e10e2220c39f088110ee1cf843a8937133424d441789a2105a39ec7990e791e5e3cc87968edf1e643b7472f8f321cba38ec7990e3906f63fe81bc8e6f1ff439b47c78ffa1f1a3c5c7fd0fd91c6e3fe871a8e5b1ff4396400f8f16003a3a6c78b0e991c4e3c587128ef71e2c3bd47058ff61c123fbc7fb0fed1c463fd87109037207440d47c5903a1f123b5c81d0ed51d8e40e87628faf20cc3eb47dd90661f723d7c8330f5d209642188408fcf210c3f3478590861e123b0c8430ec1200e42788028e0f213c38347e5909e1f923ecc84f0fb11efe42787be8f07213c3c1477d909e1df2409c81310491fd640987f48f13204c3c447f390561fca3dbc82b0f6d1c3e415870e8fff20ec3ff46fb90761bea3e5c83b0f951b7e42b86de909b214436f480790aa1b7a402c8530dbd200e42686de89c3200c2704801900213823ffc7ff09c11d0e40384e08e83201427041bd8e8206f239fc73f03791cf63a181bc8e771cf40de47078e7606f2007c707001d1c16382800e8e031c0400746fb8df6003a1a1c37706850d161bb83448933133424c4479899e11e223bc4cf08ed11ee267847a882b134420a441989a210621f1c39d07c50f9e1ce83e687c30e741f0443f873e10fa960c23f25814b561bf92d4a59708fc96552cd83ca4b3295cc37f25714b261d292c8a4eb14fc93a529d8af64a72936c3a324d949be1d1926ea4f3185493c52598746496290ec399243948d62869234a477018491d52638746498a903c383240d04661bf8118854f0e0c15342ad87060ab2137c1e504dd09ce0f2827284e3079413843f587460fd21f7c3a307dd0fb61d183ec86030e04180430587020c12183c381060d111e1d2844686af0dfc1ab435186fe0d421a7c37f069d087e0f1821e8437078c10d422183c6088213ac1e504e9477e05291de889f0e942274449874a112210cc1e304310f161d083c485ff)) (q (ReplayFast.packedGroup 6 0x25c2fd84cf087948961648e14812f025c0f84e818d060cc26f3c51529cd344e6c18d531a2638541648dea9a270104a498de703e6380c68980969bcf520c6ea82791bdd025e2fd845d02260e7c6e481db06e61d143a587490f961c8c409843d087e486c09a86250c4e19140a78689096e05cc0e686ef0ce2483c41b80550f1606f437d8097093501fe02a816300fd363e22e85fb244935666fa82c71b9201046ac88290e9a07c46b5c2251bd53566a6a82cf2926356470a8d6b1bdd35e6187831b152d35ae2fb86270d66381a6acce1508b2380a697c251109d34661288568906707a4a498dc9045237d40208833059e53542fb82c7103a1d244098d591a320f3c69c8d451a5e359e22c86249ab335ac6bc8d671ab134662a18dc903f6094c68c4d6788b2199c3124d1982160232419cdf51066351c68c8d1d879e347268cc0430792359c6c748339bea01041cc8dc90a4e08a4a4981db103a1d143a587490e461e844098de708ca48741e783c91a3220cc69c8e551ccf010c6b3c10b1ac7018404348338f96044c2fd921b026a1ffc21e843f0c4a189c0e6814f07ba1a2425a88330cce4c9c0b54d198f9637240ed8d6b1a32358c08985fb00c21ffc21e843f08ea0f741e0841b1acd379e6e4854303d207ec1bf83811bce35e430583cf0586346400a801d0592094c0454de780823724114881d0e961c8c733948329260dfc1c08de11bce044c22d860b026e0f3c161818b1a4a0054011810b01a1399e0208dc9045220740f494931cce53bc7398015003a0b2474083cf1a713a062a18dc903f6042c12980889ccf1d2c3918dc90a4e150c1bf83810226116c09b83cf0316399c161801500460344a7f82c91d0153fe0858d449d03007400a8dc903f6094c0458d269ccf17dc30583991b92076c3a287cb0ffe10fc2bb857b092a3a04a548e66a9fb106c21754c386fe0e0c2c194c2a9f70a240f754f9892e0f9aa7bd2430b4d522619a9488a9eb017c9f254bf8c124ada6fdc6b523fd37266e494bf1bea0e041c18765048e52b46fd83cb1a4d53ce33f8562a9e3044ca77c37f0702524c161860b1ce553b63308624a9d71604a74c5150be616daa73c5f30ac5539623592b6a9c70c5418d8be6a9c3004406c54df89da16caa6ec7c50fbd52fea5f8dc8a9b7146c32084f50b65536627194d789da16daa6ac37f0702534e08d82c2a9a3042c9f254cf829e5044a66d20902cd532e2c09262a993204c31254c789da16ea697cd450cce34baa62c609023a11bc95b54bfa97e3832a61c0a104ed530604980c2a97f37d4a5694bd879237eaa5dc58d015a09daa5cc7a30e9a2072a5bcad3296752cc64354b589da0fc2a59c30d062a32e2a58c1130bf610f2a57c56f24c5278e4f1830f13c952b61c08383295714fc0358220a953160492c51ff8a1a07cc92191fea94f021ca52c01b01a1528e04a874b0e22031aa50c41b0b59527e23e949d80c20f12a4dc09b0af60f9aa4cc36317e5525e3c0872d02cd30fe3a488130c412a6e61f8315153552563048640a9270dfc1c09491824e1854161548f901a1692a46c1eb29171c3c06154898002000c133875b056931e6669831518f1521e40a85e8a90b0dfc1c1837d156a2a6c12f8a86a9070dfc1c19474a90330341868beea8ff0dfc1c19378a8fb0c3c186813528f74bd431254798126031aa3bc3350aee4a8a387c70f0e8d51d6050826ea42700f409a921303e151ce23e92baa8e311f4a37c533078951b63018115087951ae0f994698c4a519e4098748a8cb17f431254638c124b22a30c3810706517e02f8218a8bb17142f3545b86ee1a2c40154598efa1e32a2bc6f92693075c9a45455a6c607baa29c1e503c60a9aa28c5610be9183e309860e8d7b1a2c35e544f807a07aaa26c0b9039e066aa25c6450cd151262e285e8a88f160c2d9538d81c64e32a22c6e70be9510e322814f08f551060c386a1094d50fe07280e7005550f69908390a87705c41a1c68b068550e632d8306a86f192c0a882ee865f0cbc1ca5435829e191423c5433897e4d02a18c59b14e150be87783cb21c550b6157861905c150ae1189032a8530cac1ca534186c64d02a13ced3218a08d48135425a3e600ac15c83028e6b206c39a52558142079492a54238142035aa10c3290729507e18a814d283b191c177541b9ede0a2481954199ec20a248134763905a05c41b1868b0ec5505e2a888f0a82b152c5e9541382b612228eed03723ba4432a08c6450cd946f67d48857230e101c8de4121824a04840e5540f8b3e166c61e540d834a4ab40bc8274a81705340a78c82a813004c00d808aa80f004400d80d6a80b05ec0cf540386fe05ec0e5540182f60d529ffc07927514ff610382aca7f709ec6d453f9a0523d8c13d907ea7ab05449ea53f7868a0e3c3c2878ea7eb02849f9c58304e51d8e3c183448ebf097c1ac828d0ebe1d8c934879305321b3c1c7456da4d21e341c8456b8ad6138c2b6525f839e1c6c39b925e8e7f1cfc07f53f1885e4f662ed93d8a7df01e40b553ed8b1609d29f5c1b106894fa634486bca7cf1cb43c053e5808a021a9f1d29f010d4f8607080df18bd4f7e2278472a7471efc3ec93a308314f7697482aaa7b70e941d184a4a7b303d415553d782f6068a9eac64b05d94f4e39d816aa6db4db43e153d18e7a1f229e7d3070201) (q (ReplayFast.packedGroup 6 0x10141d6531b826a4bd697a8626a54705140d15283841e13fa93cc0e3271148c67238472a44b1be42e181d71cf339a41c84e738df20e2a734d31b0f2539469b986ba9c9b04742244e47874a49e2721c58107d938be03083c09c5b12fc05c81cf0de20da49b293b29c4b19140a786f706360e443c887290fba20c40b58e1f88f638761e686709c331a840c383549bc70da41b18ab49bc31bcc34493749bbf15d4558c50b1561376e9c293949bb3078c0f082529b8b01ac9994dc1a5060ad26dec12129c9080e02c82029b771a0c2b44db9812a0ffca7c4db58e8a48d26d8c4df087d363e1428d8e9b5b1a542514da7892e339a6d0c5830b7536662c185b69b2715bc3ff4d8f831e48540f94d878b020fc26c0c58d07e512ae0be84aa87cb02542ba83e49aeb363c0c788270e46486a6b7c57705064a8a6adc42b0785351e03a813487cb10041f2443d8c4a351c21e4d578fa6354639281349a8f11d4330849299571974a094c6f89ca138c20d83c31573006c1f84263807200cc74741ff822a0ad455c81f2831b00f419a811104ce1d743ac87770e8a0ad426b81f2812f36a403f809708a237d4020851305c207fc6ab8d471ab6063408881f30e961c8c131813683ff37bc020851308a232ac3a587a1075a1c8c3a287590e9a35440ff94831b0209e419a929d1b261b940e1846b094e52a463741ff8c7a1dc41cc845107060df40888137032611ac7348603056a0acc19a836306b6378c0ff8c4e9aa3144c0208d871c3232ac3a587231aa2064c70f4d5f856a1fec1b186269aa3114409b811308d6387268bc8031a2b20b43384c6f9b32100c6d04ab98ee21d123a1c7070f191cce0e893b28d5b20c43994373875a1e8c3a681f285630454158436d8a2601040f942b18c0610fa04bcdef1b5201fc04b8d5f1aae351c0208513031a07cc3a587230222098c09b84611add098e0c98d6e84030fe42ba85aa83ff37240ed837f070608040ff87430df615bc0488276831b09e41438d5128fe35d204bcda900fe37d416c82e11bd2186463780971b05026600582b4812f01042898cab0e8e20343a487890e961c8c3a287710eb20c246e4837f06e604442308da704f20cd415882b505d2137c2fb826304ce0a4404c818d0d02025c320851715721ab468a812f06da07541c887910f2a1ca40de816b079e345a68ac37f06fa04c41b48ab495730dbc0978aba812f1a9404b418d95721a040c686409573146c73c418d86121a941b7812f031a345455c4da7a90611846f14cab83e609e46554c6f9b0631bc655d4831ba931be08883090a2601046e4837f07020e0c1be8279066a07cc6378c47193a1d2c17581fd0e462e3c09b832d031a32ac6c5c6f70cda0e446bdc7971071356615a877b0e85352e3b88786957337241bf837306fa0ba40de8795156a2ae469cc6f707212ffe1b48bfe9a27100c4204ca189ca13d43204097874e16aa03fc07f012e36a254bc18b01ad09864118620812f2a5c13082cb012e524c6fa8d831c0637bc01f8d8f104e1c8c90d81931c0d2a5e1668e1484c30b3470a8df51c22025c1308d529067199c59a4261a8fe1864a49837f0dd20df498082cb058a09846c08de11bb2376c01f8465022620cc90d813502c6349412686851bca199c65048338bf6119439188270c4a189c33386a51bca13662f985b884c337ac6f79301073218641bf86e906fa360c701803f08ca17ec0898261049a1a1470686671942189497a813684c3360c6e481db07020e0c693805502c604d4a42871f28fa1bec5418261152d025e04b850f1be9025e03f949306fe0e0404b8e150c160b0c16682cf021e36ec6bd845b007e141428584d709b237240ed837f0702182c161801d059a36b46e08d4b1b8a530c6d388330e3e1f2c21e843f08ea1254a548db901361bec02c946f1b6920ce09b81931b79025e6d882cd1ca101fea498dc900fe144c288850d1abe390c7288e4d05920b3ca618e251c5e362c6ef8225007a48c413c944f0e961c8c04b84571c8d025e09b81931c8d01fe6fa8d59106601fc6a98d831c1a025c3308e731a7248946894d39a92634e4918804106fe0e040f8874b0e4604d409b818b1a5e35ac161860b1a8a058c3418e2c9ce7524c232804101aa380c0c585fb28f6486a714c5770b4d34e622d867f1ce5025e04b845b08ca53bc68cc023002a034a04bc0412926025c6898d1903e21d2c39180d50316486c09c8e2902c634e4737c0431cab021c71bc01b01a53466689804103d237240fd837f070248c40f8874b0e4604dc0c58d2f058613bc2738d191ad7010ca534d2f802a008c0684d139ad63722558c3ad244e169a04bc2c9012e3852385c18b01a9025ea4980970bf6380a04bc38106fa0cc418480412926088c12781f1012e1d2469c8813079639542998de71cde2ac471b407f9ab2360c6e48d13044a03e46fa80411ab220cca4981f10e961d24391870b102601fc6a993271a5e539e22d8e029a5f372402080f9044a07c43a5870b00fe1c8c6975231821e53c2697c04103d20dfc1c08d2f29fe0b0ca73810f246153fe3058e14a9cf010c1bf83810586535601180d69a5f0c246e481fb07020df469f8d450cfe34ba993d49308ca042c69c81130bf604d4312861929260e041be8315063611cc63b4d139bea35644198d12812f07c43a287cb0226) (ReplayFast.packedGroup 6 0x187433656278032009c06b5625861a2fc2b11c1170291482690495189a2b3454af6561186425842b10c6192821584610396108fbf152c3ef561f80920522b0ec207064e0962b08c2bb0601538e373832d2c215206a719480ac37079c1d2861509fd5866449889509fd247648d891d09fd585e15d8302ac2b1f1c98a5613892230aab08c62d0d09413682683cb2089345632287d91a2955ee2a5957a8ce707940f195688cdf19cc366866eac1f191433851a39e2e468c1e7917cac1b0d74345960b8c3a1aeab04c0a504e51f069af87c1271d4db6071815126d9212e35d884b0331581e0fd825286831a2c1a0536d8762192c9b6560580be021aac2c32d2b09580e03c95f4a99b53343365601817602dc58e55ff8046007407b55fd856e488aafdc15b060d11e60a88478a8b351649b455f980de09529b6d36d083157de366957c992b0c6c1868c94abeb053caf6923fa47e05aaaf9c32105c51f7e18795728f8b05341d8864b08f61f7c3f187c50e5e4c540d6816aabe30e9c25d8f92abdf081c1908252abdb053caef55eb856e4ae2af4c2b72572579e0df8306abcb0534a9c55e3825e5462af0c4a90946060495b55df8762191423d55dd829a059aadbd5b70e4d576e0db841891e3152c47853e990864dcc9f4503d879e0f3481e55d980820eb2aebc11702b957561a381caaba7191c18a86708e771cec0b355d1860e573e09181caa41b191c0a6920ca27f48240b54f83a27e3e0c7bc83f91ef957365ec831b1501572e29683b6ab930fe442055c7830e05fc22655c587964622ae1c16b241219b2ae0c329181556fe0ad830491e31bd447855bd808207c2addc01d010d3e8e7d98fa31f2d56e630e8672a3633cd48cc83cb2361523ea478746907720ec3a242038a5a080aadbc77d05dd56d60e88369108553063f3878ea44300e4a60870f03dd0f9e91083e682db18dc341852082d305b40d581689f470f247d155b383620662ad8c0b916d156be2328372ab5b0f0c07882a4ab57565c03585db2a5156a60bf91e6ab4f1bdc9ae55a5863a2b0aad1c067043d568653d8b9f061a2e1a9aec1d526b9566e27284e32b35567e05180d2ab3b0174244559b88561772acccce90b3a33b2828c18706ad03260649051208e0fdc82b559780d60872abfc59d0b3e2eba905c64724164ffaa2cc0ed2afd3cde37b81d528b13c7e78f8f3707923c52acac069090a0f12ac9c079252940667fe95212031564602f805d060d529600894a4ab1f1abc60e558d89160efaaadc0132ab5562e1d8930d08f61f643d65459a83e51641c65589985a0c6c6025587861e2a0aac2c6e70c6e157c3425581ab022daaac1c0311d6556061d88b6ea6eb0e349ba8790aaff0284152557d876211ea926c41d0b5a493241dc759107555ee2a88b72aaf307140865183879a0f3c8c155778242113aabac207060955ce32386708193032482183fd207d03261fc8403209d03160648001018955c603087a6aadf05ec1a9556d96ee166c5b4556b90622062ab4c0e90549559e341856aaacb2dcc2a58b74aac70a7c2ee556196ce2ddc1ae8b64aabf0284069555d983a2fd41ae8c009cab042c72a555b8036021aaacc1c1021949362ee924d07e1555e085804301a555565b98bab0b422f42aa9c41d24c555465d183611719553e03083c2aa9b17f408882b4aa972e8c1b58af2aa930444a84554796ee2bb41b48b66a9f302a4139439f873e53e20ffc60303fd515622b9454a9e3024ca78461f8a12187a6c7c0391b1d35d62848d749bbf0fe46ef541ba83644229ffc1d327fd4d1e37c9346a6170d84985522fa8c248baa95c52f2a550dce2898372a9f700e4a7d5545807a07c29c4c03b27114c9e01d93268403142c1005477850251da9c7c0e3271d4d7e0ba935e84cb0a0c132553d848e54f2a92c1572a4954761b2932484c70104131543b86c650eaa39c46d28e54dfe0e8937e90ab0e6442a483b83ba20ea92bc3130c8e495aa31c0472a3911be2379462aa87144c23083729def0f2477b4265812615dc1325541a6d209baa9fc061256154f628b867f25a154ee29785310dd954e632382ecaa6f094428c8258aa6b028404e91faaa671b9c3718617170154c627884e90ac554be03483c0aa5b06fc0d0552b8afa145427f55298a6e0f0aa93c065039554961068304a85708dca15552381ce072aa90c45f08ca4042a8fc249011954761269276aa3737241138d26aa3307540b348a783c60e8429f9264914b229445384fe93bb07440eb81d513b91f3e3f987ceaa2f545c20183f922d5545e8ac83fd22a94d362e180e10f2a1e4c38d87c710364d3408055158ba613faa89c59d0de2179aa88c0e10b861062a87c60b0c810dce0208372aa1b028413a550b8dc61b02a84c5fd0565485601e921503e136e6a0887d9105936c624b8db11b71541e124808aa8ab064c3599454aa0b519c0f8550389ea139c2dd5501814209ca6d3c45307ee369aa7fc14501a953e608a86031ab153c613f8195018d187e357861e8c4b17ec31254ef8b0609d29e8d3d1082d53960228243298f017c04554a78a0e00e40f9547d8cd251ee4188804a8ab17ec97a921aa82717f431353b3863a483a381c7030f3d4e5627194c6a7130fec1d64d519aa21e8a9c2c0ad0b1a0fd29bac8310ce14d9641286b8a6670104a2a83aca64f)))) (q (q (ReplayFast.packedGroup 6 0x5aae86390bb080e3d827f4cfe92d825aac65c56c186320c7455e56ab862e2b4a8f2c015003a022a81dcf492075478e8f196ab23ca09ec7b851e184721d5c3c84f4d938a273421989bc9e933d247a64f5b98025b045864f4985160a041438f489e9b47847a6827d1eb5478614491e0ae6f005c00f808aae6b0184a94573383aa4c42b98c0472e5d5bde0b5930f07115bd626087f38fe61e72967cc4718960d6c58f4fbf99660d945a34fbb9f765bd47df4fbb88b211947dd525badee496c967572f8a3a0362b96d72d1fba117c7e8572d88c61184873572ba20643b41e490e0ae530744b8857278a72086a988d3112d6d5c46b8896b6ae4b0adc96a55638a72558a117ced3218a08bc8334b8394e22e541868b82ab6704bcad9572396ce2dd41878b62ae432d9c533831b16e95aae8f1827d23c94c4698896aaae3f5c44991571da18a5c6e85d83cf1da55c662ee962eae2f01f40b5571588be0eb274bce8f1d233a441e48e96a3670f3c1e591b2ae2715442a78d0a9c4b07547125711a6225acab87cb3318155c366028b1106b62fe2976d2ed1b0d3cb622f84531e595c2e09092b69fdb438c202910280b301643a04fe994e22eb418d8b949fcf3f9c7f684591fd15c2618c831317cd5c1e1188ebcae0b0b8c17882e0a0b7142c282905aae07141c286851323315c0617d82d8adff14e410e56fda21a11947ed56fb88da5a42930d2610a22144c873514dadf6119422d914cadf7450422e9138adeb116c82a52a7a54e3b84b7a8eb0a54f5bec953901aadf708d4113906eadf33b841198eb0adef4b3c22e846521bd535600a94d4adeb08d41148ebcade717ec31356f1a0823ee422e9048addf3ac413e8ec0addb18d42b456eb830e4ae2b74c54d1af55b9e29785150acd5b9684390d504f240cab71d42f1dc23b641e48ed6a85f50bc1e683cf21b55b8631d862f17015b7e96a8188adbb15442a78cf295570c3c55556db853e59da212c42503f15b66144932cad371854b4d548d812609eca4641eb8e1e07aab6bc03d1d495b5628681f0ada7142c93e56d19e0a45e41e7915cad9f42ec85e83cb1da55b1687290f107963b8a8ead1d52d895b36840827d20555b2e816827d2105566eacd96baad9318d436051d5a3aa422413c9034ad8f41fc14190d6a3af09fc8eb9088ad8b41fc86b827d20515b0ea408a869cd31be47349324ab0f07840fa802a98eb0c5463a5095a902561c5494a63825e2b3a4c9c99314c540ee7c5909504f640eab60c35b06ca2fd26bdc6f71af60e42b0bc35f19312cceb0b8b1706b22cca4c9c31b13255afe00b802501ad5af62a585e8ad771b8c3634955912e2552b5cc1f70b6d5ade37c8390ad6b0c3c18d8aa892873dbc3338f72912f225c18d8942ab37566c2e8857d0b6e18ecb5856b38df2179ab58c6e30d89496e92d8fd4ab3717bcacd56af8a2a16daacdc57d2b3616da7d0c3cb1f414ed60e693b4ad5b206c2f156ab8df2178ab54c6e72d4f18d434256a5a6224c8ab0bc36506b62fea941c3212c6e056cadf96172505488613d9220ac874b54b2192b894c72cac1868a629f5307540e88a6292ab255445748579f5246f442b8409080a462a6bdcd7b0cdd5a8e0438254ad430164102541180f205a289fc14f227e50429bdc145034d4ca625e9328a3d347a49bd569f80f23aaab4ec6e32d1d27ce0ea81cd13e558160219604ad37049c226566d856e59b41a955cb8c8e0c3c9ba4a2f80b2572a515c043010d278e51789e306360c545154a2f947227ac1868a2e94af0aec30b499394b60c3c52b489792860c3c44b495593260c344aa5699880a3e9ab4bc51b0b65573e08f95ceab53060cad45695849208fc18256938dee0e32b48c11d02915a3e31e86c4a6eb1bdc9ba4c9581ce01b2557caaf061e2b0a63ccc9518f15a36a929424ad17145cb1856898a6e0efa2eec4e30bb95a1e00f801b002208348f9806cad0b47041fb9198ad071bac371953b2c62177627285dcac8313c4b2056818b0a0fc2b3fd197239e0f248d7567d8a963cbc8d5d1ab0796464ab3dc09f013a072ab3cc0650785576e32283b12bb611eab3bc58704e559d605481caace714bc29c8258ace3067406b566f856e4ae4b36c1bf060559ae2c29262acd3012406b966780460522b2ac3152ca9387e18d8e1eaccb0c6cb2351e9a3d21af2b31c14b060d5986ab5866eacbf0d9409784bb2b6559761b2812f096256cab2dc01b01e24da2b2cc5d12c5d595e02e815cacab1bbc0e6812f0c3a5332b29c31f07294d4e0e69352aadf0afcab7494391360c544a143d38762053c9ab87c30e521ebc3ee816507a6116c23b56518a5e159ab27c01f0785593637185ef0d81592e0f181e104a157c605c95f0a6bb13bc27a85dc9c3f053c32281d50dee0da4421935d0f221f744188e1e909b13449af868f109956ce0e695b30719592660f8c1307b630a2b23c12f03aa0da425e88432b671e443ca87290e6e56caa66c14d0c8e53326a5cd4b06dd5916181830102ae0872a7cc35129f20d4ab21c18304e5212e25e884aac8313dc2ee563f8a9619c2b1ec57d0b6958eea6e9314ac7305ec15b8352ac6f078c0f38300ac6b161ca805633ac5e542aad9d5b302cd21363f3884cac6314bc2b1562f8afa16daa8ac5d72a29580e0e99602ac5b0afc1a9562b962e0da461d56298dde) (ReplayFast.packedGroup 6 0x3f40d68102b03b1bd43c887931062206cbcc581b86f2053439e5819837e0d4aa88c6f302e612dc39953cf83ae03849e79510a3ef0fe48fb562d8d3658b2933d267271d59d613793eb814a59d2177d3eb05dd605e18f95beae0f08941138ed2a29b5c1c8334fe7a29a3f9aa0bc1fd282d6056b4d8caab02725ec4bc802a913f227c44e802ab023153411c580fa446124a9ddc1d527756036bff885685670454159580b8b020fcac04c5590abe13faaebd5d70395601e27c84eb0b755b0e3708488994f13cc275856297eb329c60e835d17e9329e1b38359194d425684a96c2a3a7142c282850f23a51c3e01c81f30e1e02faad2c3192b496016573831719a5600e2cf85a11a19503ea078c390b4234422b2c4ed09ca1592c00c4f909d616cabffc4f709d216cabfecc0118360c6c54457fb89da13942b157f98706174437657f78ca60c0abfac2b905fd583e3718352a4131bdc0a792092c1d5fce9d5819eafe32e042fa52878a1a53dca7d481190224a1abf7c30d152142561c29094a63b19fc98e536d8b924db2bf6c30b03fa419abf5c5770b555d36ba68f3d03263d8abf4c04d24ed07760ee80930df501660ed8058aa0b1444a8296f2887f044c22e85fb087d5f9eacb80f51d715a4e35c86d50bc538c60be81a28fcf12bc470473f81be1cfa3edc7e70fb5061629983be830306140c04d899c7238c42308d88a89f0b341a953738d764dccb495299a89e00f40889298afcb146c2dd57e3830e1a841a953c986d24f22bf0c53329395f7e27584fd0c815f76a108af4a79312f49e49328afb7145c32057c78746146cbe34181830200aa905c31524155f662998488a6ab061c9aa57d78d321a7427f57d58a22115435996f2afa702ac1f94cfb89a213342458cfaaccf004cb3357d18a62195427f57cf8fea130abe6c57f0b02128abe3c58109fd527e6b697c71aca346c277949eaa0f011ca83483d8aea5efc41e85a2af675efcbd997c0af9700740a457c9a48a38c2996c57726595ef626884cd2f795f1e6b68d4928e63592be2c46502655f0626697c0af87133426785fb08711f3e26684cf0bf61154be187cf08715f0e26686af08aa1302961c4cd099e11642fd92c310815f0635784c0a5874b0c21c57bf89a213342ba83e0af7b02541f157bb83225edc3e784c2af73064426157b7899a133c089843aaf6b0f8cbd9c7a50fe10ace30182b2af631ac428485a4af5f0e0432986eca767074c03b93b2af5b1be4ad54d81815a360275cc06b1d715ea62ad855509fd4a163288684a137005c01280d2a12f3cec110504da12e426c1e68ec4a07b3eb47cf83c91f253ace759903d20993ae629f83c29d6b4a140f94eb39d723acc1e48eb4a8d75ea4153544d89da13942b447e5a6be1f94a2650138a2251aa807d0131ffe0fdc80757ab803603b410f92068c1b184430686eca0831154820505388b2414abd4c0ed04e94b5e34192d6af4f181c30286ecaf4b090c04657a3848a4b4235bc689095e1adabd0c1d72f3f0d9c1c7533583ae4cd2bcec13b02824ba2bcdc1d706b20e3a979c0e325e558fe322963eaf335af436c8670af2f14542b157958c9e193427f57938df21e649449448af230e440db87910e524fbabc7c1d7061a4eec9ff578da5de19343158684a87b075ca1e52c583ae038437c85c3258950f6a1e8100a7df074c9f7578ba61e5adabc4c463243a1fcc264573b8a1e1fec2fe92f4ab57171406f93a084675cecad58233045a406a1fac58107e95e1e2e19342af0b0efcb4497838a761bb2bc0d53b0ac55dbebb7856aaeff0f2c873577d9b8a0aac2ed9688a397114c22f91caaef7514c01592e900be0aaabbcc1d72e3d59862a596612d795d8e0eb838ea897152c2e2976328951c260eb86f9269a0e3a14dc5c505361c24b5e57778b8a179c384829aad7b1bd4b5e5775895e10cc8e457738b861bd42a585e91032207c3ee87c72bb55dc63048446aedf094429a8562aedb13bc2b1576b8a66158ab27c4f32c9d4cee99d8102aed313bcb3c5767ae5a438488384651fad5d9623090dea9bf138ca6f573ba18a5cec8135039850240e2bb1d56b0bd15d86257861d20295d7e87083cf1dbd5d765e0854b177d52f66fa94bd1c195d6e87090fb08b63f5abacc58907d95d5e2e185e8a7ef1b8c2fa47858dc65d4c2fa47678ab6155493241a986b2097c37c85c503520a640d681b327ed06a63b392690f0a1e341a281a926454e3693c938d2eab1f1c3b657538aae157493253438df24d0c1c541398a26116c0899212826704e40018132aea30914ab3441787b6170c378859b09661a242f0881f0f161f1c24d81b3082d445e0898111222d5d3e29794f295e30d74578574d832206547e74c9b9676326c1b18cc2ae972bcc5d1836317195d262a785e4ae8f3dbc13d9086ae8b438c7b783fb21ed35d601b8d74aac7161cab1505b8a26416ab69c5912da527ce0e989f2ac23195cb0855e5862a57929abc5c926ad53ee28694faaadf1a6cab756ed8d2a4cdaadfc65d2b7d565e29f9596aaa71614aa953d189a24f426acc1df1ab15b9e371852f2dce5bb2acec0612b395d0e18b8c00addb5bb43605741a18a42f41e490baaddb18ecb7655aba0de089481945398a7256aab9fd6dd174d5cf62109528adcf17b4b73573b8452419ab9cc14d26b55b0618b831915c5)) (q (ReplayFast.packedGroup 6 0x262a499c3a1074a24846558932b16b0e841d288e919562362c59c6970d8962c62e1971eb15f42ec85f83f9218d1d6e301875a81d703ac21358ad8de650f2c55c68b0d1225bac54c3b126ad629e37c85e8b14b00a401080270032227ac51c5c5136162861138ed0ab7b0e5448148538612627c4294d678a2656f2159c50f0bfa0acc3bd88291acd51a6ade845928d1627e32983008ee70b9c3b982b2b1271d3c7d347738ee61d447d3475b822a0ad619a82b50eb64a72c48c17b069d110626784cd08814cce2899332a9ef00cc28694f703dd61eeacd931eb03323a41d888e4b02715d41fc85a6ad430adc18082ff0dc26062998c51303dd4ace2e285c3125a62344cc51e9a566238a8d2c49729353e9e29696a0932f0b5c0d3498f817603f24c5c9591956272a4bfc90b01c623e24bdc37906f62482481c97f085a240c27484f70b6e627a481c97f12f613a427b83a1085a042c4c789030b6e167cb624983874e43824bfc0290042009c00c981330f60e8c6ed495d8c7a1b2245ed1ad0792465243cd88d234a260c1c9897f117a265c43c898f0de2624cc48895d12f612fc2cd933123d2262c12e8fa6b123624c4c191a50726265c43c898f311a25fc45e80290042009c00c83a3074a4d54c48898ab12746944c18393132e22f41b5890290f310b443c5891a662604a208c4110e75260e1c991a5117a62344bf83a107463aa44bd898b07b612d44c151a590f210b41c98903311a25fc27484f7131e46944bd85b70b3e0e8cb76898b12f60f6c87c51a58726263c27484f7132e16d41c9988d12fe240c2ce83a107460e94c48836112ba4d544c5897b07b6105c8d283c92315624643c8393311a25fc01384f707460e948b6989104ea4c7c37184ab31256246c46839312fe00a4010802700320e8c1d293553122262ac49d8931315627e1d1885712f562768d683c92399626e6558946b12b0e8c42b53b390e232ac4414879872621e27d3c3a3074a4f6c25181c10dc647ea7c7c6f50a9a4eca754c3a3074a36b274bc4e909ee16ea44dcea9118921e643c988d12fe25ecc4a889b117a45844c583db30f6626c4c3c3a10746215c7cd8f8f0be60f247d3489b92f621e4010802700320e841d1818b0172034442b85f31136021c03c8e969307461c8d083a70762260c2458986b13702ec4815899828a11cac4bc2b705b545c68b8917308a6456ac4ad88d085d624e0148021004e0064c48c3db3025623e24b8f28b11b176c1d083a301ea109a8c6c3a52276452c22c9150a14b06fc0d15003874a400c8c6845d1ff5400e1d083a5214a0f248d3845b200542968e2845b2021415e1d083a30b9e109a3aad0a50eaa415a852c279050e4292754c88f0042006443280871d51622ea678029004200642168f9d10ca021c44781491d5301e475492ad1e1e116c75552ad88ae114c7524ea9874a3aa479384611e193e76c428f9ca2c305f49ed4f9d885210b401083a323b6069c9d392ad27ca3e748b088570be66224c43c3a7310d622625c84ad13a5621e1d0919fa3263c3c8b1c3cd230145860148021004e00644d089a912c212bc8b0835d0726604a8b0c3a122b2458c1e58f009f3b177c1d083a3074a1a94c438857273626844cc8489133e10cc1d89161234e3e748d4919f1e3200bc14584d52732031ac43c5f331070e84b7154cf87462314a678ddb1339533e4dc817b12ce13a427b987b085a26f44ce890d0b6e533c2cf835921ad26e64dc94cf8726260a4dcc99d27b626ec4dc89c10966533a4dcc8a3034604ac0d298831372621c36449b983aa0e841d289b8b10f13a427b85b7310b009c00c9880b107069401380190df226f4c40c42d01a561fe95c869730fb0b3c362502181ea4082c3dc0270032034aa67c9c109d213dc486899d0b760d9c2d09174a99b0adcbfb49b98c3218d44df831b299a533c4a58cab137161e627184ef0aaa5fc2c3bc65306024bc4b22587582ee04ec0d158738c22111ac38c31d06322b1ac37c3232bf961b69ec9529055561ae376849d30c561a628d985cb0cf0d8c8f458658836361ac31c60d0899618615b8306b0bf16dc42b549d8a761944a4e4e5f880a0fec72f457d8afa15fc376585da54a13fc2c191fab0b715f42c1931ea0b74f64b40905aae0709b42ea931ea0b716b415350478c121132822d70320b6411c2809044b0b318ac31984feb0af4f642d658558156072ac29c27304de61462c58352a78b215401d93c4b09b160cc2640c3812a030ac27c0eb01ca0fc2560c3931581026619a809904cd6136a778271014a0aaa91fc14f247e510ac25c0e905556126043804704a5205e2c1950c8bc7205c2f151d7a3ae4aa2428c851206a0a147b85847b08e27e403e89e0b08f01ec03c8a66abf71974afd584585a60b3491158438a3e0362c20c41b1d7160fe6c0930307dd60f6053841f07dd60ee27784e70ac560e62038409223160de10f876500c647eac1ac41b078560ce10382aab06345dc2329158a677075c1b280b726754c8699080fca703073c05c9380b05f0c34b88419b82e20d8c0cd53a9861a4ea2063c095032a0ffc063582d8a2a17cc2d9582b88be4c9a6dad4770eb236d2c14c4ef09ce15a2c13c60f0585609627385b2b047146c2db4733817a1ccac10c51d04b5607e83e90a9066a42e2573c59f2d65040e63c8ae681fb) (q (ReplayFast.packedGroup 6 0x402a447c6f7063656ca3c5c90306b6074429286f702ea0e841d28cab12aa0e343ca87370f1606649af812f1141220e37a83a1074a4acc40388658c8a191cc4d899e909b170c426485d90ba26844328883139a065c4dd8525074654c41d3854b2312222e1fe9192910727340cb89bb0a4a54c41d3854b2331219642e84e909ee16da42ec1971376009c00c8915085a221406989a101760e9c7b24479886611e2402c5c30b8a21f4c46886c8e63170c2e489368a4b2694292842d0a4a10a44da8197137e1cc48b0868d139d1cc60cb89bf1116009c00c88cd01a257c2292c197137e13ec2749531100a19044ed8525139e458446684bd005200641d0967f0292400a292c197137e149439889b4900b3aa44e78525136a3aa44e78197137e1cc64d2868d874612b41ed83a7230d15e67878f1b07923cba292d531032e26fc01080190856269425683a9810e621a0cbc197115e15e444581d3075221e4481893901be122c4e38079029e104e08087170e5214921d4c19709f613a427b84f10826065c45785791116074c1d489b5311a24e421489d5264601e41eec7950e361e621d4c1970af2222c45783a91d52273c010801907420e8c24589c7010e01e41d883dd1e2d104e209891c8b8f566cc254579832e0ea475489cf07420e8c216842b091654c44d289b5138e0f6c1d8917d0766468408584051f35104e0cb83a906ca4b9c46643b580f221c20cbc19707523aa427d802109d213dc27880190746122c4e188a5076a10b42148883010e26b403c899f07b63c847858405310a261a1dac4f709e2065c1d484e909f6122c4528ea913862714a98854b076a008400c83a3010e10ac085899f135a0f6c8dd969923110ed61d4848b2a623aa44e183a3076a10ac4cf89ad07b60eccae28f22876b0e8c44183b500f23c8a101c3cd08f503ae1d083a301d5065e101944b111e065c3ec87bf07523aa445480290042009c278801907420e8c44f84b50826218406880b910ae379c81e4413885a10ac45688a10b86576a0cbc3a91d5222a40b9863d005200840138019074a1cc4239812b113e12d40cb81d110b5065e27d84e909ee13c40cb920b2c31080ea2583a91d520e940a7863d040623240e684130e4e11cc095857902cd104e1d48ea92896080c46481cd029e133c3be87d9082657b44d7988d126a0dec383816f02e225bcaf592b9129e0abc18a95388af30c7418d947d11d5104e1d4820301b618f475484e907420e8caf689af085258cc2134203875218f40a7944b0c8a133c1d083a31c3a080c432857906ea1bdc18d95a702d648fc39387290efa5a7436286870d2e20142e3870701b6104c213896506b6230a2e3c173117115e6432814f120625ec393852582d610d61848394840738741d4980d10b6053c32284cf0d4a11441cb83750dee07540b595c3247e483c39387290a0614943ec9435086a5bcc41188130e9e152c2a883c904061384216885c8407008400c83a30d1a20142bc85c71e1644dc101808b048641da70ec6452d0a1c9c39687d9106e510cc06885b0dee38724bdc8650efa18f40a784cf08ea3aa40148021004e0e9443c890306fa0e5423986c5063e1a5c4bd8189317a575c0ba93b6ad0b0ea431e814f074a603442d9519025611cab3ec37706f6249245cc16f02ea22e495c95eb055e579445a547da842240aa25c3a925cf0e9431e9898a41700a40108027003202f444f51a38dea512a70fc3c91fa121960e681d310c9232e1d083a50c8a62da45ec0e93065216e1c98902886f07ec97943a99c3e4b9c1d49531091610dc46688cb0a96232c1d197ff1182166cb4291cc886f54c48d184f7074a45840a2847310b64f5c30c9697315622f421b947d0b36482c8cc91950a9612cc4e7520b8742482cc4e547d934a267c959854b0c8a51f2905c3a309660fdc4e7854b238122f68b083a1139a268c25989190b4222f48e651a38de21bbc4ea48c78e2a03ea42dc37506ee0dec43c93d7124910de26784cd13850f7e2a5920a87bb0e841d28f1b092e3c621dac4fb09d213dc27883a1074a22944e38883138a270c03c854b311e59f21d9c3a10746468a1d4c3a1074610a41d4842d10ca21f48b0848b110a21ec1d98882875310a427d8029004213a401384f709e200641d083a30752223c450848b22c22294454889f07670ec41ed84b323410ea607c842900420e5c00c83a107460e94043848b118e230c4d6885b22c2051403c8999135e12cc7908f271e363aac78783df07ba10dc21a83b3076a00fc1d48740918f0e841d18079118e0ec4c608f091e2e3c6c1fb89a4918f122c1d188c722c2270c4cf83db09663c82c60c07903a657d4c06c309063656f2973ce1f004200641d083a3074a22c44ed88d122c205144e984730c32122c4e592e713ae10a421689b7111a021c4d483b100f20f6c78b52e78c8a1bd42a58669106e20d43f0881b2bda26dcc4694491279387e0c58e1f317e26a281dc3a33019387e0c580270032035cc6084e909ee16ec24580290042009c27b8019134a227c4cf89071c3e0dac43c890304e60e5481d832925cd63060c598bf89d213dc1d185bb2c4f589c42b58bd870a21e4492831f065224fc46e81fd283d62ee15b82dca5bb0d8c96e58b987420e944a48cab13594ece1d083a52765262e1d083a5029e05344c558b78c8e) (ReplayFast.packedGroup 6 0x25844ce887f128e1a5c44b84cd06f2191c0a6831511820734097817302ce1cec393877d05da0abc1a981bf09121b9c075899901c624b443c86f72cba241a207c0210032021c207839f0e620ddc0cb802912c2267443d889700f2052420892ad025e3aaa208c0290032052444d440f8f7a0e841d28cab073e1cc41bb8525032e00a40108027003225844ce887f128e227c1bc814d062a225c460840f0962102c3f2440f90fe133401080190e6200a4013889f032e26741d083a3074a23040a48173039a04bc804841120010e7e39889a910fe0e7c3c585250c3a1bbc42e84d109f613a40cb86410e620e841d284af0d121adc42688af1cfa20fc207886510050e7e1cf878b095e21fa1cfc39f110a13ec27481970c821e2c292861d1cfa213442e88af081e1bbc268873107420e9435d883f10061914323989b0e62267a457c3a1235d0e7e3c585250c3a22e401084f1115e21e44818221072a13ec27481970c8221342ba878b09f613a40cb864106ee0e841d29197235e472480a907b0a160b1c0ed852d073e44ba457c78b0a4a187445748b98f16149430e9653120622be1b484fb09d2065c32083a1311654c4b3f48858d1221fa429d2e511ba0adc429487f8e620ddc1d183a512c24d544d0485d8f1613ec27481970c821cc41bb852507420e8c1d28961135226649aa861d08522684a9884af2cfd1e2e398819713391cc63c5887f0746461c1d38730909b0e8c8df478b8f161cc41bb8525032e13ec274802700320e8c1d2887f10ba4d5475491610c8225dc30e884d085a034242ec87f0f1610a43988525032e13ec274885d0c82221430e8e9723a20fe48cb488593a60f6c4db485d86ee1e2c214885d12de0f6c4b2485d90fe009c00c878b085a065c3988f9d01a21a5c21486c5311621741ed95f110f9217601384f7110a245442e80b904e63e241b2887890ff1e2c39881970976622a426d19707f63ec23c5c84d10fe26c43c58731074a0e8c1bb897326aa27342568021003222e243fc84d074a0e8c1bb897326aa273434687308f171034398884d074a0e8c1bb897326aa2734256878a8d1f21fc25c868f11a12176398939d1d52232425d869725aa2174481852507460b24b92894f061e220e8a38f7e90bb0e5416486c4909b1cc41bb84e909ee220c4268ea912de12b442e484d91061cc41bb8525032e13ec27486412ffe21344bb4883874a0e8c9aa8731032e13ec27488af0c82622444148af8e6213a427b88af10bb16dc42e48af874a0e8c9aa84ad0976232444bc17b30fe068a441c3a5220e43ec22c90e090bb0e8c42dd10523ee43d2426c61d0b364432417c3a1074a25ac655893e8fcf456422c916e8fbf1b8436247dba3263e541ff91888e670c64b7447318a4a216c37b8197074a0e8c1bb896726aa26ec486873107522312398c19706ee259c0bd89b8875305cc25a83650e650dde1bb81970fbe533a1bbc73106ee12e4292861d09f613a40cb83a90c820e9c8cb47318a4a0ddc27d84e9032e0ea432083a1074a1cc48b0899d134218743ed8cab2eea267a3edc197133a0ddc398852522c226844a38647095e1bbcc5283152c5220bc412960d10b51cc63ef88c08dbf1cc4c51892e88f311e43ed87e686ef0ea44d483a907420e941bb8cab13961f7c4688525032e270434786df13a6238421987e90fba50d445846df87521f7c8b088d08d1f4584c4443778fbe0ea44688197138245844d4988907521f7c468916113a614941bb81970d1e256436f89b71352232c426988b13ad21361bb86f510991b7e26688cb311a10a449e89d710ba1bd436f872f116210ac4c5831527de223242ec5c90b8a26dc21489d68d1f0e8c1d286870d1e12ac4e947df831613ec274819707521904292802900320e943ef888310ba26844ce81492ec1220e1d4885d135121fe43f84bf0976270243fc9a9097a26723efc3a3074a1f7c37084a28fbf1f7c9ed485d83160ea4c5f47df87420e940df84890f7b065c2494739aa2e45b48ae83f722e90ea675483770a4a2174266868f07521ce43ef87bd032e267425887e590f626740c580290042009c00c8087113e0524097969e8fbf00a4010802700320e841d2842d13461bd495988830a961f843e395db133e32ac4a3889f0c8e51ecae947bd8e7210341d487bc87bf1bd41ef47bd832e26744608f9d085d1ce61d4885d0d1e13341bb852507420e944cc988d085224b44d185c50dea152c43291f8881710ac4cc43a990ba1f7c25a873908161e2c217988d2a62009c00c818b01a212d429281970746215c2c883a910fe24c43de89bc8753008400c83a88f7b1bd49c0478b8a4a065c2159531136226ac2a583a72325102e39c885d0fbe12d40c583a307b64d7c3f587bd0f16102c2c896268f1713a427b83a30162617a39cc7df10ba0e4c0138019031610b40688429096a065c1d2890306b61f943c5873910fa26b405c83a708663e4239cc4b507b64d7c3f7873925be04ac45747e5896a05d44d587e510fd1f7e42e81970fbe12b4a6747df912e1f7c42d4897832e533a3efc85d112e1fbc41c935f11c2149437b8197118662e43ef988b1361230e01080191185225e0108019112e230e21584291173021ca989886912f0e1429283a1074a065c2498cab112e1e5c37b868d114207541c848af87460e948c391b708b6))))) (q (q (q (ReplayFast.packedGroup 6 0xe9420591390cfe15842288fe7032e00a400c8149091e45847a6440b832e008433f832d004e0e9420591d92319102e0cb80210ac20ed624889bc811307f475f402181b60ed4010819700320e8421680890816009c769440b8d065b8a1dac3b5085a22b403e88ee876b102c1da8890881701f403c8866876b01ec43043a3804e0e84b67439f9dee3bca176c3cb079e451213bd3ef00f24e7a0d4c5f32dc501667888f2908a63cba013c1a905da01640148021004e006413b839f0852218444a88b1114203849b8889e873f09dc0d484e909ee16d402c802100320e840438895116222b42ce96c484ef065c24781a905da016427d84e909ee13c42158895114222944588367085a22b42e1859d2a265c7c40f81ad2c2906a60d48ea9032e123c07c805909f6008427484f709e20064248808711522294451843307420e9476e90eb0796437a0d4c05910c23aa40cb80590052008401380190856124445488a1113e1a3445140fb8b8a499cb5940db804213a427880190742159c04596e280b3036c1d1819709220c2427484f100b2159c07d8653072a56f4b5391e9062e239c347988681f7036c18480fb2b790166216805881b7065c02c80db06120cbc481830d0352104401384f70a4a09dc2168973126e065c21589b1091e27141d883a11232097c84141a980b2065c1978903061a1244215848f01b60c241d081a90a4a25344a58947074e25241d890da8353177c02c8197065e240c186842b091e59040d486d30d0e5ebc4a68949073e053cb1d957c835301640cb832f120610ac06d83b500b210ac06d8197065e240c0ea830d091e06a426881d506ea23fc47c897f1222053c98a87c90ede1e5c39e841724f106a621585df0dbe1be420580e3035220bc98a87c90f7e1dbc3cb881524f24c8c14085e6881710ac2ef86df124a0d64b8f859f12590ed64b2892f0352242a1d9c5610d090e8e02c8309072a240c18680db085a065c24784f709d20e841d283a302163aa424885b7312a2684205899f133a10cc1d890ea874710ac0cb848f004e13dc13a80190042022c1ca890303aa13a42da810b312a12444838947133226748f18653278e0eccb4a40fb861a0c5c46c40ebae0e453202cc0db00b203ac07d831705d903ee01384f704ee008400c808711ba219c46b88d500f2097c76040eb80b2008400c8087311a21e41c2830d062e4ad4c5a8867076201e41d08ed880b3036c1848197004e016443c830d01d6103c1da40eb80420064043819701d64ecc2478879311a065c4a689ad0ca64dbc4e292c50a865872075c879311a065c0758875127e2594329936f07624f3c4b940eb90f207541ba988d0042006404383a1074614944a4887101c20ec40758f091e2e03ec1fd89468a4b065c013840f840e0ddc0e2936880b3149420780210032021c398802701b613dc13b8309032e19fc1118059032e19841d28edd1dae3b947589261072f17eca344059832e19fc1cb83a107460e94120989f05963b0476c8edd1dae3b6c7728ebd1d3e17ec287803f013615ec296811300b11cc60108019010e620a35bc79926c21802292c52500f221b2292c079004e036c27b827710ea149412f886a8a4b0e8484183cb210112be1e7909e882f0cec991440f861256f406d967d061a24fc1da887112420e7c3cc80eb83aa065c38a848f129a133c0a7870702ea05c44a791611169036e176830d01d6065c247894d01b60ed41d283a326aa253c0108019010e12444a584331db9036e1d283a326aa0bb418680eb129e036c2078411885a254a207c42b1292065c247894d029e0ec498a87c30fba104423b40eb882e0adc1848197299a06fc176831701d6627c103840e8767103421695790dbe40ec037892d07a6267a075c19706120adcc4f83a1074a32ac1c283a326aa0ccc42988eb10ce03acc4684e909e2006421694c70ace60641d983db23d1105e0cb83a1074a32ac176831707464d5418480f9095e103420b82b7313e081c47588e9258e1244473981900f210cc78c44178612105a257c2ed062e0c240758417832e0adca6681bf081f009c27b8273069d03ae0cb988d081d036e1768317061a0c240cb80eb311a036c0708949081f239410382b7313d036e20782ed061a03acc468949074a0e8c9aa894f01b6065c01480210742123c0ae894d28060ec445a894707b612d48d04411892210cc4a5440f85da0c3418b80eb311a0e141848197056e627c10392b510ce10b41d083a51956065c15b989f040e0e8c9aa88eb0ca659bc47a988d0032103ca63981907660f6c471440f91de150c20b88e281d70c240cb839f0ca6103cb3780ea881f036c0cb802709ee0e841d180df01c224bca6682b7095d03ae1cf80db061203ac2079057085a21b4071887c881f0e7c06d8309032e009c27b83a1074610444368889100a533415b840f095f06fc21386e3267d10460cb839f074a0e8c9aa83a108561b7c207892f126a24cc2488931076212bc21991a6881f065c0d983a507464d5407189af3172533415b8491037e627c4d581fb095e10cc95e87eb0ed60a5c12e834e81d7065c013893d111a038ca6682b7136e06fcc4f80eb0dc65b6c1ab439f9242037c0718871085625221bbc65306090bb618495bc832f1cc40148021004e006444f840f07420e943de8cab073e1cc41bb8525032e) (ReplayFast.packedGroup 6 0x10a44bc83f112fa5bb44c4938f0f821f0c25687dd130212442458991113257b44c2401787261aa439d87bd002e1fbc4a0401783ce078cafd87bd07262614267882b04461cec3a180df0d520dec00f8017113202140e98077029e4f4c0f381e506760cdc761482b91320c240f381e306220c744a0989f13211fbe0fe818c8fd3075c38a85bd24d21e4c30086cf07211ef60b386a906b2241484d87bc8e870e4c354887706b221a2354c1e703ca001496a887303c223f44af909b01760e2e7ac82791e95059e1c9816686af02ec2cf928a82cf0d5c0b3838b003e07840f180172d450e2e35488de82cf079c0f2800525aa059c1c584fd12ea0d6448d438b86ae079c0f2800525aa1aa446d835911a5059e1ab81e703ca001496a81670d5223b41c588da8d53007c0f081e3002e0214953438b86b20e2c2a688d282cf1bdc0f381e103c61aa43a1885f03aa0c6cb5b87911062059c43795fb06422204b1082da8e87007c0f081e3002e1d0c184808704ad1d0e39d80df03c2078cafc87308d531bdc39d81e103c6221c45580df03ae0c6c1c8879102ce1cc44a8806f0642095a27ec00503ce078431a849b865a0b6a1c5c1e703ca42cc19a908686af079c00281e1194e18d434182da85d70d5c175838b11650d5e1758357072622ea1abc1e703ca001496a886485d70bac0f381e5000a4b54012801707260d5c434886310e90d5e1ab842b121210b448281e703ca001496a88fd0e7613ac27c85b724ba244c205c4b50f810d5e00296bf0726079c0f292d506ae256c43287e485d70e4c24d840b01f2009400b84fd019e1aa43f482eb11f6053444942eb89361d0c0b884fd0e76102c0e780df01f20dec0f3802503c6005c06788fb120a02e47ba8f571aba0b9c175474381f2009400b80cf0fd113f624d840b039e03e40f381e5000a4b5439d802503c6005cafd80cf0e861fbc27e84cf1bba25a412f890e8fdf1aa43f4890f029e224a3f4c1cf0e76037c0f081e5016e3d243af46a9800a079c0f292d50d511d0e00281e703ca4b540b886a98fca23f227ec73b01be0dec0f381e30e0e06f43c6876d2ec60e2436786f706120a64c4f897504be246a24dc0f903ce079400292d512b6009400b80cf06ae2402205c39308160d6c1af89008817079c0f2800525aa0e4c432895a87175afc3f2435786be1f92002c00503c20794c0391d485d71d0c1c440058726079c0f2838b123e00141ab8369069e05ec459400585d6247c1c5800509fa13ac27c84f32c320c8447d832d12360c2437981e103aa102c42142eb8716247c37980050e760dec0f381e31bb2150c44981d50936627c2b088fb122e0c342e296b721724c448338ded21521e3435482eb1005126e449891f0716079c0f0891b063642e416c82db06d25f7c0a288b28817059c3c8438b87262402002c393000a24020c6c1e703c6079482f833520c900164698005072613f40f084eb09f2078c279891f11fa0d5c37990691be240a4112838b0f2a1e340c681d52c310d5e4358900831b1cec1bd81e703c60794834907f215607f41498291067a23eca2d81bd0c86598a002c3930e76079c0f2835706a20d3c43c868702de05ec205899511e6255c4e888cf061607440fe8005031a126c25a89a6831b1fa43f7877f0f2e50dc1c889c90dee123c4ec4005881623cc43c895706661cec0fe8393132a079c0f081e303ca5fb4834901b20be419494e857b013606343ae87591f821ddc3a282d5000a41c2205c1e703ca0d3c0bd840b11650016002882a90f700eca3c440b8726102c1b4890083ff180ca4481fe88171cec43d840b03fa234a43dc87911f5102e0f181e1203a079c0f29061069e05ec1a8868706ae0ccc1c9890111a6244c459830b096e0744a88840b1bc200e42888eb51add21e60f381e303ca0d441a786e12bcd21d606787e485d30cfc17482eb253521c60f181e524910c1e321830690db1bccbd0486390ee21cc1ad886290d70d7447e486783aa0c5c1d040db83ae1be406d486590ca22cc1ad88fc90cb0d641b288b690c357ec249485d8df25e3a429c917131a0d644b8484d80f61cc241fc1d7316120be1ae9762900b078427581e309e6159c341825088f3192c23c47eb89d613e42db473b8e7619ce33981e327b20794924842e8f7b009427c842907e2376a39dc73b11ee07840f287e50f7a47523f2c1e103ca4fe23dec4eb09f21ef42db473b91ee0e4c493835906ce248c39d893a8f7b10b484d416980ee05a23c5c48307891dae0f390aa86af061c1ab473b83ce079496a47318dee50f236fc6f307151a3e1d893a28cdb615cab441678c8e0534394877f1062059caf2866d025650b2346c47d1b8914961a9834f0b16540227dc5c3074113de33b86ec89e3028c9a544e9a9a2042c90f805d00b648aa20bc5ef2f4d1046230845b2295103e327854088171bcc728838a876b006434d869f2f510e96ba692e286af079c0f286a106ad0e8e7b490dd080e43e21d0c6f91cf10e5e28a85b2832f065c77d83cd22b5065e1e583c91e05036e9a696b6804f0754bc595188033009c00c85df01b5009e01383a1076a0e8cba0802721760e948608223032e198433f824d219249841cb9026876b0cb40cb4029879a44d2010cf8107923dea00cc19700420cb401383a12e82065c0108561076a065c010832d004e)) (q (ReplayFast.packedGroup 6 0x210a4d6d85b0b6d26ae24283c093530c84a5549a7a72a553a4d2c57f2401268e28a94d70ac5268648088ca933f59ec069499da57e13fa4ccc2bd0055046e08d802a932b1abc35a90d8932720ac360499195062a04545936d151d2636acd8842823f047c0ae498b930e0174043410398f22abc081498999820c34646498786ee0c142988562930b5b2c8784981a062421413e910492ff1a0c216856a92fb1444aa2497ba832431a061c039018525e61448575250d0f9e2ba83e692ef00e43b54975893e1aa24b9c6b509a925c68f083908fd31fa41ed496f916212a24b6c8b112710ed61bf83b50dd924960898191006e249438f813692d7060c4b4c17f0055259e186831b190d25960fb85ba8fd30c2c0fe87e892c7158497c49619c325a6a4afc5332b29256e347948692b301dc0e9831726b60ce24abc26903064df48fd49558dda23a4b9e49538a2657624a8c0473085253e1fb91a490ff0c8443f494d87e20fbc2c484a69297442487283cf07923b8cb9a90f092933dbc7b283cf07923a24b9a8f66928f19044a086050c0e17c43764941aeda19020f6c50d03d924fea1596f8927b1bbcb05493b9e423c2c2028e9292731834abb49378ac218d4b5386e10c9e227c361493591d20f0a499d48b294d1c3e0c782850e1d24c627784e70acd24beb1684fe925b1a0cbd14927804609d2492c7a50f9636c2491c03304625412490d21d0f361dc408885fd2a92143c90e89130f3e0c54a64491f84fa5faa48ec5350acd07fe19a81fe92331444a0949178a96153c58049158a0a00fc1d64913a43a00fc6a849119ace144c9b195d8921f010c93f80d2892f125c22b8ce6921b13d427385b69217004471b4909889a182434886c4920f0dfc34b88c4918f074c463408583aa0214ae5814d03f6150cafc8174920b378c52c835d14b5240eaf782072c2207d40fb815310d622da480c6370c5a13fa47fc1d50dee483247ed849011923ee2fe85090d6215dc31388230eb21dc404c47038a1e117c20186af0e06210247cc25f01be1db43ca82990d9e5e6a47bc40921c923d6c1c932d29f523ce0a686de91df1a0412948d3896e234a1ecc3d9029a4f42476c7950f8e62a2475c5c5074123a6034952691cf02e492f48e5816e4d22471c86903412386056858d04e5237ea5483f30b121b1a46ec5c30b3e5c7a46dc4ad0f8103ce079802a91b303340cf48d7a80e043246ac6f30b420d9c9f448d382e64af4a6095b480db13cc29a853300da00aa467c049119d23463b78838919f027cb3848cd8bea232e3738684918f03840a780790d1e231a464c1d300f24c24b5e48c58a6e5e0a461c69530fa38c200cc01930b9230600c986891770064c2c48b9803261e245bc01927b922d600c980891630064beb48af80325f42456c0192fe1060600c818091570064bf948a980325dea3c2c0190f09229600c926a914700649d548a180325d4a3b3c0190ecd227e00c978c91370064bca489980325e7244ac01926b1224e00c97a891230064b70488d80324a0a444c0192b0d221e00c95a8910b00649d6488180325a1a43fc0192d1921f600c951490f30064a994877803254aa43ac019287d21ce00c942490df006492a486b80324a92434c0192779219600c921890c70064977485f80322e0242cc019248d214e00c923690870064940482f803248f2415c01924c91fbe00c91f282ab00640aa47e58032479a015c019005513fe00c84fe8f7b1abc26a476b8bfa404a3a1c1e703c60c8cc4f4707822217f46ac46df83aa5bda354c1c30dd9168e379882e8b2b0d9c36f452b8b8a629a27ec3692a2113e637a963e89d7075cbd643db81c24cd21e9c5172e9d0cfe0209330867b546c6d4433b8a1e60aa19cc1d72d6d054e0a997f4866f0064147873b25d10c1e2e483d285d700e4a4642e9870a264a113c1cd2651063637795b882eb0c6cad341678c1236f2075c31527fd02161868f36804b03ac80d902704563ac200bc50b0b45001639d81e5002e02149c981670852001417584f9004a0fc4b768017120a242448983db219d059e0b38175002e13ac01284f9085616dc48283f10e7105d61c980170ed605d4042873b06f6079c0f181e510d2245c48080df0b8a075c37c932320fe41a46f8878d067a0cfc38382e91006052c18388fa82eb021400b873b03ca4e4a042c1e703ca001496a808511fa005c84d87e4810b1cec0f381e5000a4b5421689710726256c4af801705d6009427c842b07e2258cb76951701f625b200bc17510b2079c0f2800525aa23f439d80850b8a177c00b837b03c213ac27c81e30b6e241419b8339066a0cec085839312021be40c68ec1203e375c8448055044e14342ca88d30a5609542a191f8867705d448284f909d602142ef85b7003e0baa19bc175120a13e427580850bbe16dc175801f09d602142ef81e703ca001496a817511fa005c0f081e309e6042c812818d3142234c12a84fd0ac505d604285df02cf078427584f903ca16dc8ea408583ce079400292d5010a0e4c4294085885a005a00fc1a52292215a00bc6a90e86005c00f8359010a13340ba81d70e76037c1bd81e703c6234c27e889312361bdc18d83910f2a06f40a6814f11f657ec48740858d52007c1ac800502ce0bac01284f912265bb421483f0803f0e4c3548167000a0bac39d802509f2) (q (ReplayFast.packedGroup 6 0x1bb25f7cbef17c230949b68c32a67f30f41ae8bfca5d34ba45435335919e5562998c5d12e4d4cb679d821ca65318241705311819603340155309a0520dcc86552bfa1aa3d8c814907f01264afa452d3950be905660ac88a4a45f5024917869729dd2a0e18b830b15054bd60e88390a5df2c641b48c3c97ff0d6c5ff4c07ab7e301a974ca9506ba2a12973c13b028200aa972c6f70de630f2971ca9506d2295296fc14f02d61a3c39352c78d7e16ea962d709181a0c2c5f752bf807224ca95ed2bd181a0c5c54952bd86320c7454352b5808a47940a449a196ce299c1868b62913f227c32796a68b9b172c2e689a0a56707ec10d92ad9b924afa952d52f25494aa6afd959719554a96acb9439077d4a2e9ca9092a50f32741af8b3ca5075b9493fd27f04f24a0684083cf1d8149fe81583cf1d6149ae1e490cca4cf00140d281a7008a228a492c457124949960df80af0fdd495645195d6a4a70d641b28b2ea48f0adc1a7434b8a361902091c34b02460b0a91fc3810fde5744015523d97460c4463e523797320c345c241fd83fa4bca849c3c32dc524fe49f9426a0475e9c32046598cb215020bac14f02e93aee8118287204609f48494b4396863aea78ec4611e3948ae5808aef061e2bca5a1cb431d9d40e6008801b27720362811d0392045328e27184ef0c812d0e13c8f04966f162c1384b2d99462cdc5968361168541d602b805520e9487e2c586eca43342e48138287218d4836a4183b523fa162ca86520b917251142fa86850b9624028f9c26f1bda59d24d5c8e91356072a8f4c9bf250a5e128f3cd531c220a246d451c98cba056c8e451d7a4da067a8e4c305058a57ea8d8c3bf0782138ca7051af8702056caea9222a34f0f3c7715135a1aa44d476a51a59ec2431c14590b8a32f475cb6392a8a31b5b3487251879d7226128c1d02921aa08d476a4985930a5b14b6683cb2ddd45fe0ad865d30c145d66ea8e1104fa36a276dc5310cbd32661e58eda966f0d641b38b3694cb24145324bf597ea32641b08cba99470d941b5835f194545be23e844ea2db37d469383cf1c193d5e1078f56a2cb37541408e10a2c33dbc13f9086a29b3dbc7b2914587923d9a89bc3c921a944d61e790caa25f3ac481683cb2055448682e8254a13f40cc81683c92055426e6ea82791b510e2e9fc838b050a09fc80f50838c260b6a833d47f20cd41ee85c8f61050a409a7abc5af0b6220ac7ab485190a240a47b1828921ad41de328815c9c3f3f6470f8fd2a0cf37549fd8d52a0cb21d40865061807e3eda82fcf5f307242d282eceb92dc53afea5b8ebf2d6a2af275fcebf2965415e32d8302a0a30534a4b941ea09b07142d482aaa07b01e44f7503b80f22832489c46512253c26bd38f088b1f163c27f5005a00a094280ec0a904e9405e28a8fe6a02b1bd43385013820a045c3f250099dde44841e5911ca00f143c28996d320b9401629a9096a00715f42db413982c604e24b6c96d0dd90a7e14f82509d5f401c1e58eaea0031a6c34f88b49ffb0dfc3768f1ba4a63c6a7d8c6e11f613fde32a86ec9fcf15f42da4fc1a5e21a143298220914b032c4524fb18b1e196a7d0d49108e53e7635090509f3759ec06b4ded803637b232ac8c5078a19544314f978c1a4ada7c8c1c902193e3647483c49f133cec10c4f819eb259ec0c44f7ba57e425a7bac94d10ad3d6608381ca9eaf196c3764f4d864624043424f3787060a9c8fd80631e513c8e031821e9153006c4544e919e463a441e78fa0941701e45054f2f8ca60c8cb5349fb93be0c344fd4b8b861a2e2a794d2bf043d3c8e7c68f95079a3a3a78ece3b23a13c6e34d84fe915300444544f19a722196427f4f178916197a788c3cf079a45fc8c2845523013c2e28e8da09bc7122c6f14f098c1a11ca77bc69f09fd39e62768e789de7405c7ff83cf1d5d3b36025955e9d8f1834b854ebf92ce3afa761c12911113afe18a8c729d6b331c570830d191d3a9e46283c29d4b3a947fe8ead07964012752cea5079e0f247534ea59d4a0f347fb4eab8a3a366232dc65b0cae13fa754c8b1030306042544e9784ea13d41614e938b121bb273ed3d72a1939e627a865e9ca31394a864e3b88ca118c8ca4e37920215fc27b4e1db09a0a9a6f8c58309fd37b6011815c9bc7072c24995d702ba04842394de1890e1bb26ebc67d0dd9327e45086c6988b1754435956f04e903de05280f6967f2cfc1af8c9e954331141868aa09b7b37d469883cf1c7536c697a81369ab30554a974355800a221c1aa4d51a362460c78983c91e3912be8268d51095e3b1a6a8c3c907963b32673c5bb0d2213fa646cfb3079e3e5a63cc9011137226c34249b1832e26c48a94a3194620d8451d4b818d8a1b84557c54110552966aac819e93b75b2437096a693b31a5cb6449d78142149413749d5813e033a4e9c65f0af927463298684939f00140e08899033d273628e944693973b2476583f71d8927260fd8dc90c1e0bf44e3c57d09fd125e8aa91591fde125c8ab49c583f637240e587ef212d26b628e89ac925f00140fb892e938710ac75c48a9803a22a24e0c1c1034526fe3708684937b26f41b3836516b526f6665836b167926ee0308eb930d926e6aa5836506ce2c0a4dbd7a70c1e0b824dac51b133a16ea4d8d165079e3bf24cec5b1082e1afc4ce49af9136) (ReplayFast.packedGroup 6 0x2c06283a302da5aac154942912a216142c4858d23c65ebc4994951a8122e2c04644fb8daa4dda154c00b055213ec06283a3008e0234a048f5089f75cc4154c16d011a002c82d80c52d560e8c1ca842b257a16b48f1416da0b6002c06283a3011a50247d189510d02254482d800b018a0e8ca04808d08561244b4083ef02da4e9c95a416d92a219f482d816d0d060c8c00580c5074640e4a04808d297a1bb42c484fb26920aa42074951a0b6002c06283a3011a50244a88fa3808e3d4606c84e5171710ac1f849519ea215ac82d800b018a0e8c046940912a20b54428842b171649741f74b8b8856475c1d293f91636442488186b521a925467a8856b20b6002c81c940920f621448f282c7018a0e8ca728b8b20be57ec24984512e563e8c4a890e49f4710142018fa2a0f7416c00580c507465024046907b23cb0e4c198507b870210acb4083f10b121bb417a82e0a0b70234a04905b0856361a82dcddb001540e6a04800b207203141d1903f883652d4aa75039a812002cc328dda9ea70c5c1858ab29b1f0adcb754b8ba0b63d4a5c1d7e31b01031606292a11ee12d763fe86ec818b0fe40624951a1ce432c47d9080818b10047b2400b80160e540624233971648f2062c9510016031411980470116531c5c1492188ca2482119c0c504662144541ca892e862da24d0d30325564082062c00b04660314023808b00c2011c93b9740818b42ec7b0803b218e142c04680f912f64e74813845103e61d2c38880c503164ad47e68191218521ce3298872926724cc4d04977808241ea4a8c00b04663fa47a8856b21765d04030953f01163f34023902712f6550c861454d92a229ec2a68b9e92a35694c02456789da13942b3493395062f9c1888a8689f7162c9b08274801713ec34184fb064608cc005895105a2541c960806120e224ccbb38491182524ce8cb903911524f644a5828b1291002e04680f923ca5024b9b84fb0cc208cc82288510d02002c02282c729ca4ac4a9f887500ba24cc22881492806550495f8b5d16d124ce984922f1eca40ac856897721cd002e428904501f25d9c984903f245e3d948158fd11266002c6c7523f80c25cf27a9cd812fc652ea27dd409011a001418482331ea204247a98047058a0364a6384e507260cc427d923f232e1b9cc2582729ea70e4c1198851011a3d4418484fb88563d4c5448c19180230440ea84faa6df43647e78465219549ae536835d14fd48de91b936f18ee0c44560524ba1923f3423290baa0e3435493590ca971f2e3c5cc835d17852d769308b5d245e5cac838845f221608a481b522f86e63d2c81b803b075a1e8c3cf871310260314a32818f204a0b1c7db4411a17610447e65071a0d6117c8384b8380ba0ddc5add24b17050bae5988b5b06ba2cf2119cf51284e5cc4175808d2e6e5024a14942b28323cbcb53922f0c9e527411994252e820e2c4d0542b85d65cc4046942928320c8c91794092b36612c9f985911ea20e2ca158c00a45f023491782a8a8572fa460c8a89277a2f6aa13c5150ace13b4b5754258b064fcc48088cb30954fa6a77931e96bb4fa48714917922e2d742a88afe85d70e4c175541f90d60aaa142cf6f20660a1486a507b80763d2a175d73105d5153618d8bce85d70bac7a88fe920f62da460c8c1b0ad6153486247338a9e152c5d0470fa336118c8c942eba83e0cc40468f5128125064acd984b27e65c9417592b105aa0b1c3ef959085d70e2c2b580f9257e069c59a970f0a963f647b79033210e063c049870f05d62c2c52a851103aa1ccaa0fc33105f2017c1c08f5125625c14801c51b200550667a885b892673d947e8902b006e24ca9fdd8930f354fe60d383a5162e2c642a68aeca7d341ac114902a8553518402f945f01d20aa2492d0c11ec242fc86189251f994f7632d8894a7a30c0432b8640a09f13d4c12503fa1c60dcc8194f5398322da42a68c1a9ea310b40464f4f9ea23d4c82183ff1e9d3d4e1fb83fb1ea53d467a8903f080a413a4d6c42d135924de196893691cb0d9447248ff863623fa481c3211205235625988d4803319cc00c48c18ce623029dec1d527a1482600288aa9ab3593c6ac491f8a1a247a45bd453116d21c618d92088f0b21c43c253638df24ef24abc4652e75223632e888c90a719cc429469b8d364d8a309c0ed12ad048e3098122a7b716c42d793d3800a13fa956c1fb25594f2637993c8a7a31714c174805900a329a9dec54f2ead21ceb1b8872a77311aca4a53b7822240929d9c3350e0d4eb665c8cbb0c3a32ca51cc31d14714eae91182152c354e3e9778c0ca6b740ac87282891ec94af695e9720971b00149ad4b79973a2de45c687c1172d492e925938ea47f564491f53a38be21aa282bd05703c60bfa9ced0bb06e6409a9c9cbc117320c6c53a5207842a481a9b9c6ef26e52256b1b8894a723145c16d5237a46e29d29c7cabd06162aa29bece11080e354a9b7c31706162ab2189cb4106262c92578d36f15e148f691e8ac697172e2c53f536fae960da41ad8b9295e32c0c5788af2a6c70afc1a84fa19f420b829b0c34905c14d7e27a858b1db61bb29adc85f0b1d4d666398c49196a4db4658534d8242618a72fcdf51cbe025a9a4d4092e6e22c41f948638b62218c4159390838f071c244514f8792453a7abc1fb1b92078c7ab4f199e32)))) (q (q (ReplayFast.packedGroup 6 0x2fda8c2c58924c53a3e9498f1308123a3a78fcf1f236646141e6919a924f162c1a48927304d0c2e185922aa4a7494cb0b8b389657006ca77431395e602e44ff430b86260c641858b2aa11f15dc2ba908ea9cb106c014538ba1c23b7c1e590eca707146416f535588520efa7d3d06b1f4e436a7ced50123a924d647481cb126a03bc0154479a7164e0a0f6c4d5248607b21cfcf9d11c24d52176c39f08f20bb4a728479073e10a4176848f272a52361df96e285db11e412c82eca8b730045448b0d183a304cb328c1aa87f120ca1f42ed85da11e41ca884f0852326291bcb5b193314ecb714ab99aa23a442048407233d27ee1df83c109da2ae21cfc47904b20e7a47fc48f0781097e633825f19590e7e21482ed08f20e542fa96e32d1214ec247884e85db11e4b8e402980520bb41cf489388be1abc55a44798be610b4002839511fe15842aa855b091e124433c945b085217c41da84790702627cbd7860f11625d64449858b13f6215c8cb8a8293f706149398c99130a2a0a23cc679263a001491b8b5b074e37d4a4691fd108627ec4589873046611e425c9592a8b723fc24784292a0d27ae4f5945a993f1bdcbc74a6b800a327a47fd52111ee548421688ff0096034c00d80a308521e9c64c48ff84a223fc53583952a2a213aa90c8ff14d60e5475f9515ab7e124a648cc91061a332253bc315063631da47fc8ff14ee5aac216804b01a6028cc574a7784a229dcb5548ff94d60e542a1842d2a2a124cadf91a51802285c5448c1b17d201e447f551b91fe2fa2a8ac42d2a2a49cc025855701a6006c214951787865b3aa8ac251085a00947699511940201e45384ed991421b0273ec47f30d53266b6291f721ba32648744a778852513493198ae94d739f447b8e7d072a29ac53b82510852114421695111d7e07d417281530a762aeca8a8ed926f6545a76cc0791db25b12a8bd51715113b6676b8e891d7a3b649fd8854aa2f2b4c54e8abd14ba1bdc06f88e4aa2b291c51a831b13cd54462459507830a5b3a73ec39514d629dc128842d01aa012c0a2809f81a6027c0d14a77885210b4245818514ee23dca2680d524e6498cc5792bd028a39f44c24a77975a2e545388e25175129ae5358145034e0094111927294d7088ca26848b072a10a40c280250a32517c06c801307e2215c7f496ce88f329fc5358a6d14f211e453b4b6396c62ddc5b28b6d16e211e45b754e5800a227aa70ca952c4a303aa6bca55061a2c1aa69cc01061a2fa24feca0f13fe0d744fe547d869251f2a30d46115ea02dc5004b43adde2d0a4fdc9fb13fd533e86c90d70d5e434aa66c47d2d11420e841948ea9933dbc1e78e88956b2ad442054c786fa417aa5bcf6120fa09fc85c521fa906487ca86513d816e0ba61748b2514b60c545a04029a27a00a477852658aee2ac232dc30105fe196c0e2858124c952d650a8a1f06362782a59c0a7039528cebd386bf118a4f6a518ca3106ce28ca7fec5411ff9529e16e95cf1111047e08f95d4a89756245464a3394760d645194bf597ea557255ad227002d0d86a258ac706c22ad2a4ecac926ae2a72935d26b14dd4e4e9c996c115820c7466454978c1a111a51cd7a72fb527ae4f58317147127ae4f2831913d5523e16d94d305c5523676b822b20d52aee2e888b694cb523c0f74905920a2994563835b1575522e026972ea86b0074a1a52c5a58a5c8a91ec54f18713d4eab68b72846748f47a98232a913522405e80bb13ed52265a380b7147d43e61fb90f8a90f168453f547d8b161a8aa3dd2ad265914ee75c853aa8130794a048900a8f340e40e55469aa7613fa29dd5bf077e54bc29d8304a8c302f405d89ee855b176c156545f885a0352156c0f50559516e4ef8a0d063627fa9c1d38309fd514e29a9836a8970d9c1ac8abaa87f1bb4462865ea86b006c0c48f3aa85b196c180542ba1ca432c1458f64a84b59143b254199dc63ac41448e88a813161c2c59210a7f307041564629ab9e0b0a311c1172c3d135e31484d70c454eae3c9881b25814e760ea96b6a6cb013406c5361914e1bb29a4c6d526c94bae03e8ed2a58316742f252a181d2582264ed57f2aa925a61a8835304d225a2175d2a105d6332c1b18c9ca57f4bac36252b583aa0c1a958d1591fde115c8ab52a185d60da41ad8cac8adb1bdc2b692789f773eecb784aafaa162aba8ebc59f23ad48be4de8c2f180a0da45884f43a45e3e4c0c98f42a45f06540c78ffaa3af02f4146400b811a042c00551478746573c16e4fb18dce3ec283dc42d0b712cfe5998b3f2e1d417e1c0884f1bd53df631e82e2905f1afc956882e910733946298cd926da32021d1c6e90d0905b68a3888307460fdc7be40c582da03121f6ce9307d93f567e884531fa9416e0ea83a0a07325d49a65019adba2eac2a58bac9f473a4c1f948f79f463d9447b90e09f473e8c20184051ee13e8e88284071ed91c3e2d6885681174064045870e9ef314d4c254e938b0a3a4a5aed68116b93da62c285891bad3d469d58caa9e535ebc7944b8b800a210a2b2c5652d5d25461c086530af91cce20483fd1ed10e8e8a38f7886ef18f478c84928553159c1cb416d8aa21ccc66940c58e662e7a045d0192a4211848e7400b801602340b682a92852416cb5580c507462544023808b298e19b402e837711c2465c4994951a0b6) (q (ReplayFast.packedGroup 6 0x11148cb843111a55926749984e9eeb215c7ba983d2d02111473e5645a5924d74c3156418da619aab04d60930a259d2b1fc50d2db253eab1dc3a5162150e63ef857c918b23141e243c7abf650e41e356379dea08c428342b385ce0acab19c41d07e558b621383f381560fcc354562781c6256a8dad087221642cc87191091fb2119447d519da33a3ce41e591b4ac4b5c4cbae50cfb02a488a802d00504b5369e86890d32196369c867527d84b2485e6e296e2869b1aa41a6921e89fb30bc6028c2909fa2c42803d00724f9355e6ab921690fb538cac2887c8bbb1774b2855db8b3e3ebaab6c0ab07e14d1628e85b68943170c9a243f389420fca8e9c6952bc1410600290409d2f474c4d843478152573c1a38e96a3a712bc13f8e90a33703c4ab65199abb63b8a280d1d30a02466c28491988a031404281919c8d37046434d56219fb20f3c74f56198a1216ac913921caaf709e4143909caacb5cf4b71544188064cca977d6c527161abcad3523dab7a511a8e6d595084d464eab2957b24793eb68c98f951f66100c7d65193a326466420291cca327102420391928d3b4bbc1b3836516bd07fe2bb81fe8947510495582750d3a128ab0bc54b303958562dc960da9b2410234dc69b09fd132e0c884caac17305460d8c192ee6304273cc179229239e47d155ffa1ce420485688fb21c957e649c95ff089d234e60e8b0d1802234c60b4b9386b20d9c5c9473f83a61cfaaf7c85717e9579e88b92148e1f1c3c8f155db9d823b5477288fb1da1576679c84031e653bae77784031dd5575e20183f920155756ba39032aba356f41c555cba13637baae3c20727b14dde1b39376aa974bcc3008a3ca87f01244cf44a5929a129250cc45f08a644024e3c0df01c6286232fc9b70cbe271a8bec57f287e15f25b8c3a51bb62c3255fc51b20451f065b48b6116ca2dac3e08b7094b70e641cd917c93bb277452d4aab95562afaa0fd2ad0441414e8658fcf08c2434a796c1fb1b9217bc79698269e9b1bb42a088b09e5b083c4e4429da1f6116488340f7853a03da626d0531e591d0e3a18f4c933b16bc4ce4c4583ca31124c4cc4d131107fe13c81fea3cf10b42db4873864621ca833c673283d24de0028936920719cc48148fb850223ea32cc5d70cb122e6379979e8b0f419c8f344f389e622e2150c5870541079e190800a8237079c08d4df183ca37c26f1c4911bc5256e2e1895a936b078c4da48f58a1a23d29afc58726bd47a61d191e89e9b194c7a6499d83c62672622cc452ced27160f189c49393079c4e449478a2e251a46fc0a311bd4f260ea93c891e70c344794969857e25a29dec81309ad31d6aa584e7257526665468beb17ba30149de8c2a809f0b840278998989b0c6c63a4aa1954231320b4c31d02d12cc61ac8b30aaeb5ac4b1e4f419eee06540c98f40a7fb0aac70e81c12571494e1d282e8a267228c0d24fe5aaea07149fe4f779fca44cc0c88f76a28347648a04f5ba4a63d6aae2d649143601dc49d55c38172286aadec5832c864de207dd2a716fa2e9c5de8bbf176203ec5cc55bb924e1bb2a59d1c11bda602a94ad85711c10a861509608a3834704a59980a9e1b081cadf4ef989de195cb224337866e21ac8fd4ef59e1a4a52778cef91de2116477a55b98dea1782057c179015d08668f59021043136e6322814f1b7211eaaa5ce4d02fa552aadac24f001556ce00a95baab5b56742495479890211fca3c408599d62b2c6598085190156a6323814d2b850dde35f837697170cb4005440f881e2e2aad3d0f32efe3b92a64d4c91ec954fea9f94aaab4b117c48852a5abf64a927d0c48b1f4145a68af916907963c1aa9fd3032a7d03c6bbe80f101ea0f02160c8530582472aac9d75f220554fea9f8eb909c656b29efc48b27bd56461259566ab131afcbc051cb866e0a927d0cfa12656472aac3d53f2b2d49560a09254aaef437c873845521c155be9ec984b085d55b69818d81204155aebad84572ec93a6e01a803f1d3504f6aac813d033d557681590e3046a3b5a4d4c9a92b2d552e95d8e4d09de25baa9fd3031d72214cbb482a48c23184492d5539840e0952a99c1c1033d050e0fd8dc8827b04f40a19064aa630cdc8fd552fa062440c11a8edea82b152c2f2956b20294bb628a891c8433565c10c972700c6109a079c0ef01e548c6131851103e6519c48c51cfab9e609a8e5d23105c147164ee9710a31f4bb472146598772196282ac5c52685410e7218d87274e599a61fc511187e07ca430c8610661410641586c49e9f3a347658f43079e40440c78fac8fb760749ce4507a0864154820436d9e9e098c1b681f30a0e1f6a8bbc5c52e513c9e30692ba9d973c048ac83cf22e51d6e7938eeb1e023b2c3ad8f20a0b350545e85053a396414a824d049097a12ec5d75049960612e457a5041a0824122829d18f08aa466a821d05920a6410a796d1cf232611648e247e78fce45da786cf2d1e1a115478a552b99da32cc1ae8ca49c334b8448446119c325a6c1a8834f0c22571a7f9d8311fe5549e0ea85c52e2154860a68026aa2b05f425253f9800a1a6c1a7886b27f1541e00897caa6530b1c4b0925aa0ab117c22990548e7f0dec39f5293817203f2915c6e10dce1ba478c51c18b025f4a4b0c961292146ceb4d93290899309e1fd840723812fde6138c0306ba) (ReplayFast.packedGroup 6 0x5b8a142c1a7074a245c770828515da01ec4f842f781ee1a0428d85b9082e10a43209395136d03de07b82f7024703549eb88171a32242c0028e310346228c02582e102460c84b8282bb254e4f7cbb3913525062db2091c2c302461b14a81440fa042109c0e081c52d863dea17bc2f7193a0bdc07b840f064208f441d485d89065b8a41dc2e1000a16e4a6c842f2c2a5ac436287df09ca249c41d440f800a24ec2074235a1663b4411a9024881f0bdc07b8393034e5c141d2885c85ef03dc17b840f06420cb41948255058a09542f784291396069cbb383a5167a2ca44fb8a61193e2d624e5c48b1e1211cc4e593fd25c257e24e5c965272a274a431c65910c51fa605d94c8881f0e4c17b85ef08521fa428e972f0022272c4e6867d11fe15f420785ba939b0cc48e484929397122c8d896e28fd303dc17b8393085217bc17081a713962734198867d2b760a9c99487e8939b0b840d382b7309a0e2cbb3963a93970b84248848b08e60cc472382f525c225d49ca8f8d2dc526de245948c85ef0bdc002825512771474b0a42f781ee0c2417b85bf0b22069c1c99575074a14749538af3238a2bfa17bc0f7034e0e4c1d2885d06460bdc48b90d5050a458428e82c5247a4ff44e6485d86621244bb38b3d14c22ca44fb885d16ad1fa61d287e915f124de78f8ea508ca118c8cf47e9963e2d4c4fb8b290fd22cf224fcfd9046a3a7a23cc2e1136e0b0c23c92af272903de07b8049287e233cacf849f038a10a44d596e28a0f141c6b39576893f071421785b929b25ac48e642f7b08e464c77040f785a20b1c17b849f0d4a03dc1c598471dbe3b947588ed11dae117c91840f7893e1b142bf87df2d620bdc07b82d1064210bca6c883b84aa4c0ca9f8221212e018cb164147828e2cd23f7c3df17e10bde1638583281a127cb5886c52b7a1a5c80e82750036599c0528de303960bdc9fe449f81ee16e210bc3c3042e0efa1b6cef51e22313210bc48b2a0d03de2f782d1058e10a407b86c50d2e1f7c970869127b6390c10b838b093e0db449b8491091e611c7938ef516da304cae28a8c893f0c8494690f686db0e4c168812b06120cc412a820b03f63ae41b6814509162fbc4c889f320a2376c5f4436d89264b2424491db13623d6cb8697451e223bd210bc6c50d224f6c34986970bde5034ade8275309a40748ef9207042e378cb3340f788524e5407b848f291903de2f784290fde13949ca839305a20b1c77e833101ee0e2cc23948d2a064e54245865d2bf6056c82186ed1d721224964849f274e4cb4a2d828f06da272c41d893a81ef0e4c19882c7281a523424580f72bf53bf621482d122413276214905c8fdf540c9ca839305a20b1c2dd8df10afe04642be838b1bae1fbc19082f90cba611c92492a5254e5584ac08efc8fdf540c2dd917d2dc508668f582191cfa122207bceb92a0e124c07b947919551f0664e8f52878f0f1c52c8005078e04f406681070196469c3f78f592806228c9f49675085a05f4215926d0f820b1487b47c1ae0a47549538b690f82464c83253e9842651628d3c13d23c90f1e1c9813d06620f1c36491a6878f235c21582c52dc63ae48d88485078d469e21682e12e0a0adc9538af121ae4354aaa957f232545eeb7e90e491af039c46b50f7a1ee5b8a8afce25178943deacb92a4a0cb44241fe90f69b6b439c77283cf221523d6783915f079e45ea09ec32d009d03968d390e4809f04f421689a3009e039409e95592af2069419482c705a20c242168851249e072cb0497fb309e0d3cb1544fd8b8a598209fcf73080e439a09ec04f000a039409e813b0282419209ec13f009e0b44163832101ca10b409e96672a0e16e4a6c959b04aa556411092b927d104f602780e5027904fe02782d101ca0b1c09f41478a962cfa09fc85104aa55e4aac82230856493c0868eb92c123a442578d511d663c7c4d88db50d6223d209ec005027e051c83240e5809e0c844678f59000a012407280cb028a055424940e5919e041c08b80490292501c6f1404f827a1a0c09e842d134604f427e95792ab210b40e597fb01ca039cc27839304960c244288a59000a013cb15c8571eb658aa27ec329027a10b4bfd842b24c6041cb5786c9307602c4125832105c2573c16193d72656501c27e8347023e3d64bb393df090248bc6d344fd85c21b248ea95cf05864f5c9ef932909f958aeb158c1aac53600cb624b418c8611ea49ec9d702f651d234ec69d19ae0dac5a04537927a1b4cb1444258a6e10920aec06902b95976c019598aca3008c15e94eeac5710b46008a8918320754b0b8388ac43122cb4d55ffa81e33dc2ce8cf293872f846068c1b18722c64a079346827b04f412a89c32dc5550635796f2a36b58ac605413d827a14742168c458b6e15fc36285b8827b04f408382c503ee012c11e91b50142550406b817b188a612c29251b5858a44d48da97672bfe0f3c8cc560d89025c2a09ec13d085a16e409e851d03c210b4b0649958d662654886547da20a1ac4883460f8c1e51f43764445ac423f4209ec44503c204f436483a5226a23dc1c98b5116720d9c5865439a932303a557c6c117122aba7bac5270409234e74598391ddd111652c8309085a0cb419481f7058a11142dc842d287216da222c1f503c255e4aac86c908560434927849301ca21d47ba96090252))) (q (ReplayFast.packedGroup 6 0x2c441d38b0c882725643c08b05136e27c403c80df03a626bc589814f1c4a104c58549d3a73e4fba4e6c0df0b8a23224dbc781160a26bc589814f09222c644cc95df29ba62a24acc49116311e064ac878107262c2c1c185d3116626dc184831b29ae2c6410386532c22627c3768fe5056e162c13a88b52ab61a141668256936f0e4c585878113e226bc589814f27de1ca43c88339162e01e40ea8429161e038496f49598f0227c41c98b0b135e2c4c0a78aed062e4fbc4ac872b162e16f41ed89d28f030e4c58581d5135e2c4c2168b170f022bb418b939d0f221ca43f0c14f2e2d1e061c98b0b135e2c4c0a785d33096081c0fd8b0729ae192ca1b87810fc255f44cc49af935e123c58c49af935e27344db89f093a710a458749cd885a2c5c2e189988fb70c6c3ed49af936e27c42168b172d7a152c40c8757106226bc2168b170dea152cae98b07279a2bb403e831d3022272e0fd9816936f26741c98b0a933b074c03c86f706361cc6bc8943c8ba716fc2e98b19133a2c5c21685cf0ba227c45878b0501c2295403c81d324f61c5c38a87290fba49a407595ed0c022c1c58981fb2b7e0c243989817161526762e98b190a9616fc52a899d135f2c2c0ea831b074126762e98b190b7e5af440c88310a961bd452a95d3160e1d5c9e68aed00fa0c74c0884f903f6605c58945d3933a174c4ccc42b161d174e52a848f1626053c2e9854313322c5c2df88b3135e01f4576855f065e2c2c37c81d50742535c4ad80e3160a584443549af829e4c34ac587af0d9a20642f4499d94aa123c589814f13e201e40e9899d161e2696070927b0d1e1c524ceca5513e201e42e986830a86266458b85db160a5e4c4c8c3951615174e52a899d0baa2c142e98b0f01c6266458b85bf1321267652a8999162e16fc4d285d90bae2c1458780e31323267424796a916262c6c0a7868f0de220544c885e6934b22cc4808a550dce1a144cec30913322c5c2df832d06562bb4585854f20b5266621685cf0ba227c45878b0514aa01e40e9927b0e2a1efcc54848f162526462cd8b0c92ef1604c114953828a124a3fec7fd10ad25062bb826692775a942954397ac7a26941cb4907885a302c21697ef17d922be65397fb0a2a5e5c45797d891e742ec99990268e1f5a2ca8541eb885a07acbfd96af0e1d07e685d90272186432422f933283d7002c2af81f9021609342168d9910a207e4216800b0abe366421595710ab2123c2d681e502160204041867f0922215c7548c111826305460b83b12ece10cc72690ea817f00e40f580be83f301bc005824d049e0e54085842b0ab2157c12395690922123c0fc867f085a41042dc41f9a3c607e442b8a8918022f6c6088c13256a30520fcc67f085a1ff40fc86c124025ebc1bf8df526fa26446008bf511e62fa2420c51712811c3e216856b049e0e541268223048e042c21595710e1e241c9ad897b12ee3afc17295bf09261144488902d206a406c9fd8840921f439c99990368e1f10ac085842d0ad609343878907885a15ac1278395048e150c037810b085623dc216960b18362a2460095bf2a35238e28a89af2f2d20ee29998348f17114c4a9465f88c2100c4884507ab5a021a1fac241049a0bb217bc03903dd057633f8946828f12140ae40859d560e0c216808481ef051c2f980f7284d051e042814729860bdc980890f1a4e572cc2342f7828e242c0428dc903f628ac12a82d105a6048a0a3c085028e002c8b64147810a051c124916c828f02146e481fb04aa556c196837f03860df40d282f71bde051c70642f7810a070c0d2947f06fe0df42148d8705ee397c1d5cf5b1bdd0bde0e181a50dca0df416a86c51bb6197a042c0850be6509c04280f78be60cb44d1408581ee39bc07b8005011a56ccaad832d010a238c0be82f726f6069c933890909260b543ef959c85ef03dc046832d2a3e079c00282f7075610a42dc43ab810a069c042800501ee56ccaad88e302fa0fd40e097a5011a05ec9b494ef06520cb4111951f03ce16449f2814500c20e2c249878b2c8a26642838c4d2aee1d2c1e483ab0e225cac86690e9018e3d9a3c5c5ef28f211e66ed837797ea369a042c0f72a3e5e94002808506ee11e49ec94d9121a1e2c16482d52f8e57445b8478b81ee556cbd2847927b24fcc1bb951f2b66079c002844d058e21a497096de88f30214217444da57e0b821bbc5b9010b03dc046832d000a17bc21480850b6216bc1bb97a5089a62cc70e444daab65e9400293f308f22e02042c0f7011a0cb4a8f81e7000a021417bc2d505ed021621480f7011a17bca81955b1b0e0ca4196951f2b665e940f3878b15763874022932b27be113492d922f1bb602123c5c42901ee0234aad8d8706520cb4a8f81e727e6376c32f97671f4248bc042465fa7ca541c1c58451183a2c346008369261111e6aad951f2b66079c00280612a9e3a9c48393e50d2a062423c441781d64f9caf2428580c24f9207bc28501ee0b5406a8e312952242c0d181c1081e17bc214883b2515103e485851b085e5364801962f0f16109a142c0f70a360b5416980050d020a1419082f70c7a18bc35f849304aa2674956962f085e16dc80197c722fa11fc20742f78a36197c20b85ef0c824e5417b465f8a36536cb1e94df05ef122c32f428581ee0b5434082d305ee0a142f7883b9466) (q (ReplayFast.packedGroup 6 0x4c4408580fb0d8e1b248528681024632540d2c63d0c76124c1de882a824703ec3648681003e068c0bb81c11c623ae4169863d23661e1424940fb803e069c85281a3038605e4aab80fb085a16bc2f9899f0096048c4da80f705d903ee00f81a7034605e4aab817b102e05dc0e181c1000a103c0d296ed0b2224342748853263e0e4c42e96150fbe4f7c28a851d2072496c17187c5089a04f417880fa90bb007c0d381a309d253640bc95570386146c35f900309ee480431e885d0925214e217840f803e068c0bc81c30382069c852842b000a10a40d2840f133e555cb0a804b0a2a048e09182e2834b007c2c091490345007e00f88b30b02452442994cb0349214e4598429121a007c20f8429116625dc429801f116616048a48145039658348f888750349238e23792c90d221b02459c6c91166497423748b3803e47c446f91f1003e06949e0939b02f23e8a457c7f307590a76abb8a19053921d6a5486c88fab124c91584892e7a4d821ddc253001503ce4df86c0803f051400f80f30d92084631a849281e7051400f80f3092618d436289bf0d2653a20e3c005085a124c31a86c5137e1b2428a961481e700140a282d513221b24b5886c5085a10aca6c86e50d26124c1df88e317165b8a00fd6ed30ea25a40028141003e03cc16a89910d921b143ef9615085621d437281590912072c91d933481e7007c24796ed30ea25a4002814104220e54079842b10ea051c1dd878529b2379c3ea86e9038d1f5600281592806072c46781790faa53bc0148e972129056600281588f0b00149cd93c1091205660ac91da877761d400288750856123c241848528060eec36486c7278218ec0e5882b077a228a1ddceb9028e243445794d9291e553c8018257298d03ce1ca801f09d2123c002814130ea10bc0798427077212141dd93e5226650fc9e094ad2f2e096482f44e98dce1bacb5890032d75007eb76987512d210b42148991028e0e5400f41478a7632aa00fc42d1322123cb76987512d200140a282111b4e22cc36486c7278218ec34b86931056266484a884f1d7e29ac3c2801f01922cdc274943f04f2051c25749998d8e4f04b5d939b13321b224d7c99d1801266600293f7058214cc00596ce916710b44c8848f000a0504c3a82110bde16bc2d885f32456225c4cc89af034a070c35488b3210526be21688cf243e034ca98955b04b60bb46f58f889333213c75f825b04a658146ed499185aa03dc364421184220b5c0d286c90d8a4c0416886e50d265ae427494e9085241741764211809a0b5c0f081c311461b24b5886c50fbe15f4a4582d10a3a20aca7496b904222e0421482ed077a38ba4b4c46d08de386217bc03929460bda4acc223001624fa459c4710d7e3c6427b849290b3570c609434987160e9404442bda91e0b6c15e834910b122862e185c518bd214e37286c48fab221400547c585ba0b8407b9301021604f224cc5170d7e16bc2f697a728d10b0628b86ed1142408a0b9c173093105fe28e817f2cb238720bfc17f009a011c28e867305820bb43e293f905ba511c317886b27f91f160bf804705820bb428e82cd057e214ca2383490d890b0628e82c5010a4fe20bfc51d0582160c0bf85d10b6d05fe28e82c10b065cbc45b817f2ca24ae44b247818a3a19cc980804b0f8a1e0440b858301421a5c3ea85c701a51f56104820b12d213fa3e2c04b0a3a1f14a9a98810b711f162e8963c8f03012c28e987b1a325964a984743af5e41da044c08914a91a7eb0b8338882707ecc2543dd8bfa04446d84311af5e1a4434988b51e5d09de18b8390811309dc4f8842d162e0c4404486190f022c144d78b13234650a458c4277862210d43c08b0501be074c4d78b13029e09da188c0890c321e0458289af1626053c585841316320c444f883dd00f24fbc39585bd0f31174e0a793ee87bb26bc58980890c32104c58c831113e21e04582830929ae0c5c5768635163601e41ee85d32f5e22cc2d18b092d4211a6800869f041e1d0a209c1d50c8a0c6c6c54311811210b458b89af162626dc31a8b1b162218643c08b05062210ac587814f0df2038c4ad85c503aa0c1c3478163079e1e343ea8815071e11a435a96b2862326bc589842d162e1be43c08b0503aa0e443ca87c731522662044c9af0826124c4ac89f1085a2c5c4d78b130ba6274c5198089137e5ebc58389f70f8a2662044c67912b227c40f58a3313a6104c5888781135e2aec576808930ee112c7788317132102265768b05160e1d941888088957707ac2168b1716260cbc58581d51576535c9ce930f26712aee58585590abe2c4458985d311660e04bd78843200222c458d8b09162a525c1ae84331dfd28ce4e9895913e210b458b8781160a174c459807d15da0cbc58581d51466535c1c086532f5e1a142a1855f0ab2210c58d900116120d7449d4a3392b227c403e8aed065e2c2c0ea89d30f022c142168b170b8a26bc589814f273a1e443ee83a10a860f345a0868493a7274c03e832d15d9274e4e981d506562c2a4e9c95913e226bc589841316221e045828307133125664ac832d12b20c243c08b0501be074c4d78b1315da01dc9cf933892b31e0458280df03a626bc589814f00f2274c2098781160a01e406f81d30ba6040438b87af12b20f5c2a189bf2f5e27de58394d706222c2c1978aec92b3) (ReplayFast.packedGroup 6 0x1504589c42d01ed218e00288628a8317cc2f7968f0d7e1a5c2a082531eae420a2a0d68f0b6210b4002882b0dc217bc2f98b13047e150403088fc96275a3c00285b1105617cc1768b118a7e5b8a1a4c1a706912c3e2168b0b803e0352584d4e71b05275e8708911206122de0d380888a4b07141818f22895322945bb425fa32a3cc41e591ac813b03540a2819d05960b4416b8005020a0274bf48241038e12a412f801f072d097e364825e895304ec0ce81050092226445b886f2395097e1ca946313ae1494254825f114b533c4ca947c84bf1b9486590d921a6097c22f8c2e8dcb0d8403c8a31144112a676f91991dca117c76b425fa0fe432c86c90d308be097a04ec049013a034a17fc15705fd02761688395020a0b5c16882cb033a05142548b092cf6028c04e852513ae229412c930126ca1b24273960d2a2a0a746d38b8f0dca466411b822e914b12a408282d705a20b2c0ce814516122294b3d80a3013a006c2928005161649c458784ef041e59cca6c960d24aa1b24a8a92911bc12c3e254801b05ae0b4416581450442488c7e08492961b100c87c48a580360bb44528b0b89c607dc10e48a580360bb47e0967b013a001400f8429092626ac2408cab10f222941104b09833a041402493e28c2f185c8a091508c2f185c8a584592275185e8ec845522710d861b092e889530014082819d1132072c09d814505960b4416b8049072a1e0436488b710de00acc48953101461b9c37185d90baa232c25486170902393230bc61709fe07dc6d38bf5053a4e4cc5748b79e76596cb0788b6960f4c2c6294b05a22a1abc88846e5a166442484388fb221508461d19094820b02c4082948300fe37d410886e50d8a16e46f78e151bd2381c6ea8e1108be23ea283c0491ca90cf6111800b0679084621686eb042217d428380f71b9207ec12c862392165342283c6eb042217d42168dc903f64c0407b83bb05d908461088dc903f60e041be87651d020bb2108c1c72906088c21681050092141c8ba8df51b52401c19f874701a6203405182108a0f155c2b08de68423177c6ff98131c21041616b8211020a0b541c0837d290637ac499800b213636f2108c1050dca0e0c3b2867f042215aa082cdc903f6188c16a8b050c4619fc23882d50a2e37240fd86e9009209440828507003e5252582c1eb04a12bb659a8dee8c470b54311410580920524ad981eb0209188eb038dc8828740c47b6828922090416082862302860eea55dc11114cb064c52ac461146700fc09b929707592866515805f0775126628d84992b11284ead98a2b2c3e017402d9228872f1454a6f839693ef5a2c28b860910bd27c625f8fae93a7543480e819e936f19e480b499f827a096a4b5c50f0c4d047e00291f311b625ac08f9852933307340e88a869323078cae782fb30aa00aa4b4c96b255d25665c995608b670aec77c434d869a16ca46fc58b2b2a210c458860f20ad236e6f693ea918701f40ea86f90a9e478413b48b3a7b232c244bc1fb2b7d21d62bf8ce690bb256429a802490a7090448e4139846204e234cc51729e514462b592d105d907c62888033046207c2112c2252a891126299811d28e611f422484e70d3206142109200905f0114b7d47d581aa048e09185b88f8b091c0054785885a611a3b2c1eb01190216009808527e51d7628c824b25ad1cfe12592728c670924005458f8486002a24bc24902791136a3b83350eba1e241b7440f9f46008cc314339a6420ce21fac09504024e649c3434d905e226a13cc82b0b1d08461c082d525660bb20e3c24b07e901b60e0817700d903ee21692d1011a0bb200fc0fb0246001400f840f0cfe18cc31588ac803f03ec00f86c8805b3ae4176401f805a18f400f8123085a1cfc00280fb0c7638c40d390a527821b1c484890b2cf61a4caab87d505d900b6016863d003e048c1a68897085203ec1698e31034e237ca3a81c70e7209e46168c25186e2ff446d8be0838f475460d402d869a00b400581c723ca048c07d82ed2e4e1d942fa41c78c7a048c2498429038e488c0a388c32d35071e31e8123092600b400f842d0e7e0d341648e3112124aa2016c1230726088c31e801f085a1cfc30c834d112e001421480fb0d4a062c24987c50162242ca3a844d145618ec4488e31214a068c36388df14d62424b3d899f02de07043498889005a22343ea9045239e0bb418481c7077a032439c81f104f21d2c3a487230f121e141b881d51b16191c4ce8a12838f08445a18497038e32941ac8cb2892f2d0c24b96d1079e3aea3e2c01f034d1e1609981310222044c88b846122490d3609185d101f6007c0d381a3273607041a693048eab1434532473f800a005400e8d191155048e00f8123034d16be5658ceb147e267465944e9946a312465c8cb7139a2af2226c0fb2781048e091801f1c6203ec36396bb11be068c0e08427081e001431d882b07720692207c0fb0d910ef680795d71ff60ff47fc4279819255ec3aa8279050e0fdc8514211942e30445f48a8917b613441084123824610ba108c14d0e7d071e96981c7079e3aec8b88279214d071eabd92b0834b18f41084123803e068c0bb80fb0d8e1b2485281a7000a042c9888123034a3ae400f81a3038203ecb5d93c10d9238c431e81c7269a1e120d2c005192a18d40d24123803e069c0d18177000a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11944ab88fb006e25ac0c58e87104e012c3d095c926323b22408cec511f6118c78746bd856a013c16281110c66021416982d10ef61ac440889570d7920460c586ad1d191dee78a8f332bb2142c53242b5858a18cc042804f05a63ce47828f13056a3b3c3bd89570d663cc215ac2d3010a18cc79c804f1e26119416285fd1e0a0cd42bd954d1d321de43b8804b0e46208c3fd896b03160dac15a93191e491dee0c5818f0d5a3a6235ec6b10a120b14319804f1e1e118c69546ad8096508a20bc2d3082d00de01b818f07b9105e7288de6858b18cc162877b05a6021477386bd082e092c85b804f1dd249cc356477b858a105c3ae90ad079642ba35ec417058a18cc042875d20111ab623286b114b23a2c469869a882f0b1416990b7010a013c3648417222a444c582911108c6443c20186bc882f0b1402780850c660b4c85b86ad082e1dec7758ee88ef71dec1e7911c8ef71dec20190ac8ef70f3c88c4417810a0b4c36482c5216e013c3bd912d0d62105c676846522311dee16282d3216e0214364804f08c61acc35ecced082f105c2488cf6882f152c2a88cf5175e10b41908a491912105c56a46ada25644c477686b3032614240189455224e446c381840314aa0f2c2fb9789021e447c24a916e80a705c435e934130ce21240ee8053037909266a5954c833708f48f54131a43a1e7c40987a30e4a1e6c3b88465022217f4aa4954d01825194489896b22f21bbc0e686af2ae61ab40cd40c188ca0922007c11103be1dec007954900ae0b948f5915280e3437476b8f65073a02542ba88110e4a1c4c098800f00e20302695c95707ba00c476b4d258226355a68ec5fd25f92966745828b1ddd203e284850f22b91c360e88d388d372e0c26f96188af7063c01b81110bfa0cd46e08136875723ec15a918a8493143c08885fd1abd031e1bf83aa810b03dc15e8085009e0b4406393012e6229647448ec11daa063c6d840c785a603dc15e842d010a147402782c50496092424b85b71b9235146fa8d3f1a623494695856f0a4e0e6428793b2810b021400f8b130b710216589857b018e0784162851d010a3474037804f2c5e16dca13857f0b0203dc7c88393226a53247ad818f1bae245cba240c780de0b4c06380f68b57063c6f7457ba602092c03782d301aa45b424b40c79f22125a027c2c505a60b447ee85ab101e0cb4005804f2602021434d8ff51e8a3f8c7568fc9005e367413f900d0af6026438680c720211a6e407832d009e0214980851d0656002c19182d1058a07846f08ea31d423a0c74e827f066a03dc184842d0d362f945f98a852a422fea6f0c2d1079e3f426cec04f0a3a16048f380f6809f0b44027880f065a002c2d58ef2901f0b4402785ab101e18cc779469ba5aa537c34d4d1da5aa4e5434d480f8c66203c07b85ab05a60b4424b8df51a3a3672407d3010b560b4407b82bd085a3f3c7ec8fc31e7a09fc8c945ab8d06092c02782d10b5615ac2f98ffe8b57013c168875d0d0656d4125856b0be63aba027c5ab05a60b447ee8de10d62013c40797671707142431392f710a9203e1688b831e7916ae1688fd0809f0b4c1688fdd058a17f47ef84df009e0b4c1688fdd0a12378435882c5170617f479f98390b56203c3d0833b1fc1386612593ae99cf1ac428485772fd6202c04cc7590ee217f404c4b8385a62e0c1688de1009e339a6f3cecd2906125c9384ce78b221b247ee86b1077a30725c1c2d305a23f746f08591058a339c5c18e190d925d9c35888fb1bce33b270cc2d1058a3f2a673c2c5170611446f082d305a23f746738fca9bcf3f1c2018fc4970716345c1950c9bc318cc1688fef05a23a8c1e78ff507961d747f8404f85a23f3c02782d105163cf47e892731fb20f3c0058e9e809f0b4c168828b1bc20cb41248d831e7a013c7664de185a23f3c1408fc29b7b3a3c12f8f0f080e3a52583cca519da33a45838c129b6309fc04446cb8d965902673c8fb1f8532ae27f882b0afa1b1a653c68d136107fe28681fe993f0edc26e91ec989b08c4909488b989a0fe44454c5f822217f498d42b5822217f415a4c4da312100c8dd4c37820a404a5a0c461168125a6002896887cf14341f34c2d8a16604a13bc1d504ed05ce258817283930724b244a57820a50fa32bc65714ad29ae2f98a6a90df04144374a5b873a296a15ec42d0579033e02480cf182f041491446e9a94e0b8a32ac6e90ca9262e0f5898a8b0b161492646739cfa3e5a19bc673066d305600291329127100c44949278dc6249a4c9c005132516d67a895be823310b415e811925aa16d2608c0f70be92ff6a288b8f8ac20cb42e649f984e209d482693ea93cb518404495b113f126b6b108e46933f07340e781d113c9205e34b944f0d890216042972e857b16e45fe80e9171e0af4005810d3166205a15ecbfd0b8e2ff44d68b8f0706160cb57899f0102020c486858f040e0af25fec5b9171e62cc9bc4bf19e823ddc7bf818f1fd52e4e0749066971f146c6cc45658d0615925b8cfe91e5e2d6a5acc22300152d0e194800a96830fdc48a4b3d967a1be43798cf4967b32dc3788cba91fb23f412c48538a32214a594c0bd21291006248856a87cf100404a94fb07ce15d4200828905ee12dcb1f40d9809614640e380d89637242c41d4b19847e002a58bc0432b3d2c562f994268a83) (ReplayFast.packedGroup 6 0x518c6938163290a0e1c15a8a891b920a446f7837f04fe1d7c55b42b586fe0e0c540835915310996063825d0386025cae58264818f09746fa837d020a0ad419e95cb1b52354c19f80930e961c449c3818b018d0ad616581051b920dfc1c08def1aa637a4007827f03c70cd46f582e717c9066e12e859103c604148cb819b05ae0b2c6f78e1519ce37a20cdc1e3020a04ac19e859104ba465c6fa8da90336354a0f1c59104ba070c0f1809723aa0996058824b833e0926044823d8b56360a0f1c00f1b0637bc6f581e31bd2524c03f82cd1c0635d470a41e39bde37241bf8381066a0b9c63641df9c2a0cec703419b8a2600ec0f7874b0f4221542038747101a1c443a287592442066c43d4149ab6605220eec105012d066e0e78407245a09946b7887b2fd612f437892dd0e6a5122068c60928e5026e23e8184813307040be8938811714d4a12408583c6217c2e88ef9266101c623e94be809f1be497a403780f601f44f3400f801a00dc04290e4801b003412580d1009e0ad401882c5010a0b4c28784652ace10b40078c5f00f201f43648a0e801f0034125804f058a0ad4018800f01a2559c2168465022201c43bc87230ff604d41b4807900fa0e4c4ff4071801e0344042800d0496146401b804f058a0ad401883cb08ca143c088954d06c604dc391882728ca19842b4853321e100de006824b006e177cab3403781a2003c1628037050215dc04c823c806f013c16282b501a2003c358800d049617f401b846512d6255c41187712a9a0d7c34187850ad500de02782c5056a034400780310136003401b875d00e2063c1459181009e0344162800d0d06092c04587712a920b948f2408b856a015c1cd804f01a2003c35882c504920ccc00686830a12092c018811103be1e1c40583710b4a0e142b7833105ca54243bc8705012209d2038c00d009e0b1400780d1056a1cfc018809b1f2500de02782c5056a00c400780d101364262006c2c501a2003c0278071011600dc35885090bfa0a0419a85772a9a02643ba880b10461c642d28621128215140068706826310b453d4037806e0ad404583cf210100de01b82d10d5a4f5c20b408b8116438a04dc6b10a12118c0c983dc8117003c06880710d62142401b804b01620b143198085009e0b4c168830908ca255c09888fb0316222c3568de5013612ba038c03700960344162804f00e2022c048819b2a9a1de43918a970ff5066e01b82c5001e0ad40428333066a105c1e790a681170344027800f056a00c41628111010a0f2c045805503ba1dc4aa4954d05ca0cd40cd8333082d066e850819b20c5077623280310e3e351a045c3990222077c37d87010e3e208c3bb80c080e30214068804f1c76013c06882c5006e022caa68771010a0b4c280800f00e20ad2045c00f058a02141998335082e4272038c04b0bfa00c4088871f104604dc313818b06d61ab484e9319075500de0428037009e18cc16282b5001e0344169850100e232346a88e3b009e003c0c780d1056a00c4162811103be02142bd8d1d026e427417287212942066c8c59079073a025402a870080e332340c7811108ca28cc2bd8d51079e309ca5090a6806f003c06886b1010a0b4c28082c50c66013c168807103ba022c01b41dd8d6204447ca80751e9e255a038c00f01a202141698501058a0ad4027807103ba0f3c7ae88fb08c63e4a0eec6b1031e0a2c01b844d12ae118c84c4071801e034435882c5009e07740c7828b04920ccc955808503ba003c06886b1058a013c0c7895705160ad4018811103be18cc42b8070847b202cbd841dd801e034404282d30a020b1402782b505a207742328f6483bb1ac401883dd079e3d0a068c63305a636d43ae95a680eb100c532400f801e0b4c31988f505a6003c319875d22d1003e15a804f058a0214007880f01a2432c2fe80310222119420388551706244c519879b0f3e1aac3b888132a925534a328399079e01d4ae981dd0ec5034615a8633010a457406896d0801f021400786332da20214007873f1f1503461e5875d22cd003e02782c50bfa003c15a823d0eba062c177824b0d06146428480310222077c1bc92d10ad6148c83a842d00961ab406880910146423c52d874086f3003c28c824b1b750bbe7c283cb1f0d003e16285fd009e0ad40188633001e1c0c765400f8c6608f40c589b11f0a0bbc2bb804b1bea1424319808505a60b4400742ef9f0a1ab4846423d85de15dc1bc90ca801f003c8aa809b89c20fbc7b483c6801f18cc4d8915b058a17f402782b5006204440ef839d013614a4839823d194e3714007915708ea1f4c22e946c87df028c20d80d11c620fba294c39d01364f2a270c41b24c50de628482c50bfa013c15a803103be0e6423287030ff61c7c39183cf0ffe209c29194650cc238648b942ef8a120b142fe804f056a00c4088830909c2119497e8a3307960de41fc82ef1bba38d4a508e3289c3013c15a8031058a044427081370e3e1dc4aa683331f0a105c84644e1809e0b4c16884631fe50bbe28485fd006204440ef839908ca255c3fd92fd14661aac353871f0e421c8c1e785970ee21384413954d0c92519468b86710a5220b43be878305dd0ad615a86bd0c663bec1698f07009e00fc16285fd0e063c0235ec2b5009e0b140888633010a0b4c35e877b0bfa14243588811007e)) (q (ReplayFast.packedGroup 6 0x1f6c1ea4a338b3e17923c2c54307aa2a7c0ea842d18c610ac62e85c314660e8454f83d50e761e12519c42d18c610ac62e85c307aa2a7c0ea8c6717ba1674509c3672e3d1e1618d830d18ca310c2ac855f0ca61e124fcc6f12865277621681eb027a15aa1eac9f913ba50a46258c05085a331c5198ccb0b3a10ac65e85c32a2620643ee83d5091e33121eac42d198e0f549a8854f142528ce2168cc71966167c215959b01d232f42478cc5076247ec07882bd21e10f561d8842d198e2b042f288190f5e1f741ea935100fa284e63b89fb173127e61c98661158210b46258cc70dea152c4fc89fb18ee574c478883503f6206cc2585c70b7e070cadc49fb81d2081cb0883211206612c152906703d6146414f49f995822e6403e842d0ad627ce0058ee093bb0e4c6644499800a12624ebc67b05b126de84a913d13c526a612a89a904b5026630c86c8801b003404c49b5801a27e24d5c00d195518a60068628823f003408f48df801a237a4cfc00d136d2646006962291b7003446d498d801a26424c4c00d14250e5e00683968933003424c4863801a218a224c00d089125b600693ea892f003424b496b801a38da160c00d0581103e006840e82b300340ac413d801a04f20aec00d02b9231600688c48433003410c43c7801a0f1a1a3c00d068d183e006860e92af00348024955801a4cb24a3c00d1cf125060068abe927300347a64935801a4702493c00d296523ee006947891eb003479348e9801a473a339c00d0ce5234e0069496916f003451c487b801a24d2434c00d124d1ba600686e890b30034a3d4843801a3e5a40ec00d286920560069408902300347d1480f801a573a3ffc00d1fcd1e260068f688f0f0034b854785801a26323bdc00d16b91de60068e9287db00341f64777801a3ca23bac00d20051d8e006934c8ebf00349af473f801a3c6239ac00d20451c8600689aa8e3300347c04711801a378a383c00d1f351c16006896c8e0300347ac46fb801a3fda376c00d1d4d1bae00689b48d97003479d46bd801a2552355c00d128d1aa600688e889ef003427b457d801a15f2353c00d30c51a6e00696748cf70034c13465f801a5e02324c00d2cf51836006860c8c670034bd34621801a5e122f3c00d2a4516ae006953a824300340904597801a21a22c3c00d25b515ee006929e8a8b003433d4539801a210a294c00d242114060069200822f003408b44e1801a1bb20e5c00d039512be0068ec688bb19fc2358840889b00340ce88e925cd10f60f282730416240220bcfcf21a6432c814865f21ad0fd6bad89d687df0abc30c812b04950f765b78b7316d65dcc5ba423d88c208f21d5d2b7074700349ae860c873b170c98a868f0f8620543ee95f70bcd0e1e0e9936a870751ac8334381874a465c044437d965a0df20bfc23f02fd0dfe0ea93a886fb02245ff943886f321ac98f43719dc6058c7ed436f9f3a21421b5c00d23f90d8e3708f1a86bf2af403b8b94868330dc005433d839a577219ac00d1c6e1a12199c25d06810bde21685db2ac60a7c0f5825285df122c9d642e183a22af2168c48d219d0b1642883a5116d0ad6006953b255a0962148c40306e50a1674f94c51db909fe00695530836099c8c289ab09061aa2133c41b13f5059e006847d02cd08dec2096e28457088c005822a845f101c358869a84574a9c133822f046e08ac8374267a54e3af4770822d045f003c1174265866a143435a857706de1e1c3c487590e92099c00081f284970b8400782dc8493003428c875d0a66090442985391b8a5f9c96891eb2b2e120c98288df23f908f622f8fdc8453001432996a1312e59b410786370c5a3bda108c5fb08ba044c21e41e38d961ae20efc1d32f164fba0eed48910b202220e1ccb31996166c663419b848249ca082c10514ee2ab41878ac0820b324457140c7a776546204bc98915562b6a03fc99f13e62772006cdc906fe070c1c0837d001a37ac04b807f1aa637a4082948305ce37546f7833518d62f941b281a31645025e06380b1001a37ac6e4837f03860e041be819b03ba025c1668de9033e37bc11e82e7164a0d645914097816200346f580970a860dfc0e1837d1c2a0e8c333819f15d907760068deb012e150c6e4837f07020df416582d71bd238541d18def05ce199c638835918f5066e06380970a8600346f5838106fa066c6c182d70421066e09580b10386092a063c0971b9200342a181fb0776025c2a1916c801b025c2a1916d1bea025c00680c71aa637246d48229008220743a587a10a862e2c0cd80f71c222154a5e8451050a124c23e8b08833737d40068097018e354c6e48da90452010440e874b0f42002c041808103be37d400680c70b0e354c16a92090491031e05881dc812f37bc0638dc903f60dfc375819b309a38340f1807f1b920dfc1c08dd51aa637a40828335012e360c00794631bd6349c17381631549078e6fa83fb29d637fa0cdc37f0706066c058810528ea01fc04b91651b920dfc1c0800f1baa078c6f4419b818e4df46fa40c7818e37d46e4837f03860e041c18def1baa52ec6ff9379290609c41378e111aa615bc27a80230a160a2c1618de903360b9c6f5824b05160dfc1be82d1067a36a417b963f06d252620cdc28b06fe0e041be8be517ce0d6c1ae83f4818f066c06382651c1a37bc6c1800f1bd6) (q (ReplayFast.packedGroup 6 0x540ca3943e98d9a19b470b84cd1aaa0fa472084651cc20cec20284d887d3385c33686cd1aaa0fa428186db1bed1e1626683ff2f710fa61f487d91ae50fa63c283e90fb2398a26cc4d90f3d1f662f985018a2a53a4a6c962f0afe14023c2c46508c639221f4c3e90a1e1b0a1f4c09507d2392a26cc1912f9d0fa62f984d1099a1364a7486a50ade5fec1f48661277a1ee236dc4650d851b362c094e90db631bc366472b899a0cec202845f2de91b3670786cd1bed1b6e2c094e90b6e383c36d8d291bee1604a7480aa8db710b4aad8df7207e1b361e48dfc8d870fecbde87b327111aa623e82668cdb1aa4336842b299519b66fb8e010d52042c70b866d0d86536426884cf0856122c2488cdb2f2e0fdcac946c3821616e4a6c84d10d86007ca03842b1ab633641fb938a8d8716e4343801f2cd11ab626683f709811aa633687d48d0f117c2328d9a8cdb10b406a890b003e10a451593951a520f0c6fb83cb1bf902ae1e78e0e814f619420d80a701561c82309c3f92f7d17660858b168bab3cb447e4595957a134465884cf196a1b7436d81af037206ec36885d5196e165465d801f1672122c659812f02ca10ac51a416580f20e1c9b381648bab13442e3c4291961165635284cf196a123c65c96bd0a9620642458831275a19a22a2c58b06d511ee46782e2887b1d9428843b388061ef21bcc6e32aa64cda192c23f077e18840bd9290848b1514a26423f8d520f02075c1ab144a2a7c075873b047e0c241928c4b061a0c5c6218b7d0ca60de463186f90766150c2ac855f087a319cb3785390b7e17a441082450f2e5d8a21ec3b30a860de463181ab144a0c946258bdd07ab4eac43643b3864a312c1bc8c630df208fc54f830d188606ac51281d301d63cbc6338bdd06ce21b42ce83b30f1e5c7c30c9348876703ac11f8a9f064a312c1868c430ca60c24342437997ba0c9462580eb153e08fc1868c43062e2df42b08f2f18ce1bcc39d8b8f2f5e1a1c1848653076618640d58a2506ce21b43c788250d7216846294325886a08fa17bc14f073908fe6298a9f035628940758079091e31842e9872b0b7a0bda11cd597045503ae6328a9f0356289403c823f18ba038419283870e2e1ca43ee875701d657b46218c61279a2df42a8831d139608e2192cc650356289454f899d18950bde4c78bdc848b312c62392cf06ba007c633423f847e10a4631423f8356289411f8c4b048a2df403d85df0ad631942a58b591dc109166328395035628941928c4307be2a7a11fc1ab144a31944ce8a9e83570f5411f81ab14ea07542168bbf048a0bdc3c9881b06f22f0c2168bbf0856544c2e18bb086f329d40ea842d177e007c5d38af906ca23742158bb085ef22e4a8e8bc3003e2be20d5c24507aa08fc21682f7062e2b840d5843d0f26206c2158378887b22e4a8e8ae5003e29820d5c42d062e2b842a786f92d8206b40d5842b091e2b5c4ad8ade85ef10ac17b843d03aa07441bc8a611042007c3cb859515c910f6b5b879310364d8c2a78a3319b10de69b18ad685ef10b457081d506f21e4439482f70fc2341a17bc42d15c207541bc87910eae1ca403e837f02d6323c0a5848f0cba58942b5823903f656fcc3081e705ed0de61c488b906ca343400f8b5685ef32a41ac8f02856b07540a787e10e4e1ca43ec879108f61b341c84245885a0f5411f8c2b16da2a3437c82770f26206c9b1842b183d08fe1ea873b0f0a02f411f82b5085a091417b820b0d325c7217bc42d30960f4c12c4245885a1a04122984b2d16003c12a42458416082412282d38856424a11fc9fb01d208fc169858f054a0af416a810b058908fe03782b5085a0bdc11f90b885ef30ac5468beb03aa5ce49ce423f81020e141b3835905ee171cc3d823f057a486217bc1eb01d248bc6569741280626ecc368dc50772565215ac0e9070a27ec082862d091e18dc1bc88db20ce21ac134c43d01e7162c27b40bd8f0a0f5439d82690d860e14216842b017a03cc15a8eb506a6167c17b81d5061a237464542f794c2128456b42b586124f1c10382bd0b5a0bdc356885681e72b2c18689fb190102f621586c304d203a421680bd092e04f40f5858f021626ecc2582a50cda0af442b85211296304c5579598817b10ac21690c30baa03cc5ab8ce9096a02f425f8d091ec2343434a940702160ad4a8b40f3885a39cc3c796170ec203cc2df85c3263e2d4c66c825d23ad03ce739879310361be457393430bd233ac2c895990a8603ca2eacc2b0112304c60f84b5097e5e1c6148c2f0b2249021a9cbeb061a2a32134c2690d8603a41a9820911090d4e07494592cb661b4866810d03d644dc865426981d205ec13482090c262362134c0e9054a09a4c2585d50bb21b8c0bd8353101e1f9409e892f053d1b0e07483850d86612c4ed85d90baa48bc52c861302f624bc37482f7010204f252cc38501d20a9415e9459255657ba361c0e904121b0c442c6e90026032c60a46e9a5ce236437488850279236697388d90496203c01546c3870a48bc51c869730f60af43614a39870a5c341b28b3093b703a4c2582a5057a542a17bc0e930960bdc152478597ba1e1462983d5153e07542168c6311ba10ac62e478587aa0d9c6338365163e28e43c283d506b2311c19689db0d2e0af4a004a5589c21a541f64a3998ca10b4631854b153e) (ReplayFast.packedGroup 6 0x13340d781b9037611bc26281b508560bac5218165159d0bae9d3846f098a13040da841b0856180c6fb80012a0e4f9416a83952fc63d6c71983cb1a6506d6237800105ae0bac9d381b485d713442668d8123c630820dac46f00020b541ca84c10c06134492e97e30d5a488c0da8ad7197a0bac64586d7861a388a0dac60300025f8c237925d05aa0e5409586190dae13440da81af0da21c7c3858b3b1986326c425471f8002186436b84d1036a06bc3688a5f15ba2414425470b88de131492e84d119c6000423784c50c321b5c26881b527922d12356c0010c321b5c26881b5099e33e45aa8cbf15b24f24681446f800211c4237468789a21334267842919fd11be00085810a361a1c30492bb08de1274002873f10be58ba343c0010d0e160428d918f0b751a1e000842912ed180e1678000898b37dc6aa8407080a39ea260c4710001118e1e48df6812b02546d14441899a39846ca97bb1cb9025673d80951cc90fa622b97b687cb145c29485ab0ad1030e26883e50f4a202c3dd874d0e261b740d781bb0da2143414494fb01864e84919424982fa0682112c603022a1102018c581093260b2003c57f0a5100061f480011c2e001c0188225049235847278e4908c6363404e8db309821d14be444c18f4a13c472083fd2f7d09261128031000e0fa40008e1708be11643438e7b1ae239ac04e8dbf04921d143d283cb0c2622ba124d2451c71089601880070002385c11280350f660924262872b09e239941fb84c089e30124acf44c5844a00c401a87b3000e092402480011cf60ffcacf8e608983385c28783ad0f3e1fd400084cd0e5613043598e3c8493089401880351c2e131412483cb0f961c2cbe180011c2e13c43958e1289e3000473d8e6b07fe1aa47304249844a00c401a87b31c2e143c0378007000a000438f87450f360f3c1d683cb09e21ab438587d11cf639d41ff82490eba1f3c73047d18062089401a806f000e00140008e170e560fdc73f800f1cca09243e7c2ed29f91c2e0008e171cae1cac72d46ad8002385c6df872b1b8d13c64be807d0e1604ca262c0011c2e366c3958da2844b001c1f480011c2e13346b08e4f1c921abc11287f1098908961f48d611c2e00047278e490d5e001c2668225098b1c2c26242259c2e000472783e91ac200c400387f90fee1d344138225013a2212112ce170f965f0c72286fd0002393c72484f11c8200c46c682250d5238fa112c4d1099e015c64f4031800e0fa40008e17006235847278e491a6a08942788b171c8113c61fe97b2844b00c469a8e4907d235840038e1708c611546c684f11c8900c60038e170062089422f84590d0e34f473584f1a7ca20bc02e805b182d08960188007000a00041128e7b1a7a1ab46cd809d1b7e01041ff8e61014613c40ce813b0b2d1ab60008e7b000e00fc1ff8b171cc1089601880011c2e1ab401f872b1a86000470b803f0e56001c3e78e7f0f8a374c021850f2b6a38ac3e88e5b0cda1eac3a6822528c6371a3e8c0071ac51f3e0218e17007e1cac00083c91ac6396a356c00700621ab43e7809d1b091f3e0008e171b8e35f469088db27ca53d43f880611b4a1bf43368db68d5b000470b80410e56368c2838d428063385c00383e9000235dc6b88d1b0806117c3e797c10f661fc401f80410dfa35349658d4f0cda527a003c031000e1ab44ad87d107d200046bb8d1b03d635cc70b84030f9e0f24a4f495b87d235c40858d3c800f001c6fb4885af9236ca003ce17110a001c01a8e170f660ffc083872b1cc209fc1e58e568e57143c39548db88065f02442c0011c2500c60008e17099a04ac442803112b6058c6fb868707961ecc69281071c261ecc1ff898f11b5256e442895b1bed25fe34189dc92b700c40958e170d0e1ecc083895b079625fc1ff898f8806398413f8e5692ff000473d8e5b07ee09fc732495b8062385c09586870a1e01bc00084cd075a1e6c3e583cb087e236c715813d12fe0f3c73f48db9c2e143c1d6879f0fea0ffcbe08e6b115f39843548e56910b04ac70b86ad0d0e00fc3d987d1821634a23d9ce170a1e0fa40008d771ae21cae20188af2f811b3669e84031a851ab61f48d61021634d226cc6ff0cd90ffe30987b32b910fa670b83ff1bee00ec20392c31c0a13646fb8e1707fe00ec2848407075a1e7c3fa83e90f461d343cd86fd0d86398491a86a91cae36fc1e483cb0cda39d469e8dcf03d64b2a253d3a3094d19b626884cf145d13667048e1708be37da1ffc00109b2393a04ac09509a213341ff97b50f09136670b850f0002136472d866d1ce21aa473286c308be39ea336c0010cda385a26cce1700021364738866d88b25f0c3e8879f067639ea26cc0010796350c73d80011c2e133419d840508be1e7c3fa84c3031606444178da287d31024be04001800237da1f1ce4b07c30f3469a40018d9a385c28780010d86001e22f8e08800319b470b86cd07d23524000845f1ae100066b884d1099a133c1fb80010f361e7c37e87a50f961fd41f183e12f86130400384db1ada1a941db84d91ac900061fb850f09a213341d6800107c635743dc86b30fea1ab236dc5ef2c5d1b363668e170cda35a472083e91b2a3984266833b080a117c3cd879f0f961fd4be184c31cba062c36d8e53079620bc69b46db8e56117c19d879b0f965f0c72e86a509b3)))) (q (q (ReplayFast.packedGroup 6 0x42c2029c25304b6017ca0f40018002014a261c0012535130600091f889330004c0d41bd800206f2237c0010e79118e000880688b7000440144579fb611848824447b03e3f3485d90c308c22fe2220c44120c240aa220c041007a3f4221dc06104b110e612994f504b50ffe2f989a285470a8c42c421fa56614f410f8b2b1e6d0fee4b68274819f033c17143e9aad63f54bad43e3a9b21454bcb887506d50f8621181ca82ff05fcb9842eb82fa4a8a160c46b297d08962be85ba83c317bc0f0851b09ee15fc96341e1885a242c2f985ef03c239bc07b89bf04b61ddc17641e1885a1e04980800f038e1a144df8653036b242ca0f88fc835f46fc8db94b12015049623e93548157145c31984fe80631abc51080791529000e2418266800302ac00180010a2e14cc33f8563085a00140188125035e22c48f780d4835f02ac00180010a2e14cc33f8563263a17c400286870906122c160407188d601c20c7c1630226115c909412580021824235847d00e21aa4223801d024a4c5c65183c482cf11f42494003800637f2055cdf70156000c0188dfd1cce34a20aec5172ed504de00d800526960256034801d0092067443d4007800e02540028876800f6004a6f8006812b126435f8528800f21dc28b9797000e13fa001c001000611ac0b381af012a05743528df7079604dc0c786cd1a6e142c30981b50f6a136469141b5800219fc28b953d0a6a34dc2b185df107906be01880c30369059e0018167031e16440d781b587c60f241e58d40835f00c4000846b0cfe05740d7842d2ff6497492c41af800211ac0ae8b0b0061063e0c78e4f1a6a02541e68e4a831f0f241e58d41012a350a0b3c5d90061000e0018031000239141e483cb1cda34ec04a953d0086042c7388dcd0cda1ea43db86132b3e397209bc0310187042c73740038006000409b8d8d08e2030a09bc137000600c408997b70f9a1bfc3368dcb031e059c725810b07c1059e3368dcb02ce063e00085170cfe54f404a97a325a234d47278e270482058c6d9850d1899059e3368dcb0062392c1e68d3525965e9450c4137800611440618d8d08ae3922061c0030062030c11287cd0dfe19b46e5813702ce34d209bc00109a2133c02b83cd076e392c291931d0a2e19fc0ae8a6b0ac5030e00082cf1c35000e001845308b6114406182250fa61f343a686ff026d030e1e583c9000206bc6cd800101860b3c71040c3806207ac4c4400380061e6c3d186fd0f961d34bdb81368007000426884cd099e030cbdb8225087610e4001800909ba0edc1e483cb0f561d340c781af9a3e0b3c696418f831e367c04a8da31a26366a0c7c00100160b5c16782231ace36aa061c7d30f9a1d3437f80c3026f0f243368031000204dc0c7953d03d635fc2388988831f00c46cf8dd102cf042ca7a41378cda0f2c6918d1f026e0f246a041378002145c33f809505ae4b446a18d2104460104b6a40c38f9a1bfc33683cb0fa61d3400083c90186350469185170cfe025429a92d11a86158c11181c70a16551469040c3807e0f243e686ff0cda1f4c3a680310216030c6e892cb1b86002c28982232a89030e33687c5012a374c68982ea812b0fec000403182ce02546aa8df7000213347048405026e030c0c884c30fe21fd43e5879f07d2215448a818f014e396433f8030831f025472d86a91ce1030e04a80c31bee00046c8841b2c9e063c68f83cf1b3e145c33f8533030a158c2b4848b090617c416041379aaa37dc04a80c30002118c09b8d9f0cfe00c46d18855035e1e6a09bcd551bee101401d84d1099a133c0c884c30fe21fe43fa86fd0e4a1e7c99384d3076e002409b418f812a000420d80612e7a38bc91d88ff0dda18cc2458cfb0d2a19020b3cdf702ce118422d8e6b031e395c0da84631ce906d66fb816708c2116c735818f1cae000422880951aaa19fc0ae8499036a0bac3d5874d246a36fc1e581e11a7a27dc0f595b30ce50bae00083cb0cda34f4a9e8dce82cf030c6fb80011b36114c6cb818f1b22118c6cf81670fe206be37e83cb0cda347ca9e8d7e831f1aa404a41678002030c6fb8d9b1aaa101422884cd02ba1a94263818f1b1102560d780c31aaa37dc00084cd012a39846ca819108c2110426187f50f3e245442a8e631cca19fc2f9849908b902560d780c31aaa37dc01d80012f7a1ee43fa816707fe025417583fb8cfe17cc24c839685d737dc6aa86c30a0a030c73a87851b3d059e0618df7000211442378d9b08a6365c1758d9f079e347c1e481671b210bae0d7800107f60baa237c451035e37dc00084cd08c2116c735846f1cea05741fd801f14c62d2a237cdf700020f3c69e83c91cae059e23e8e2f0846059a1fdc6090a2e057433f93170d2a474c32f847f2745063e0618d55031e06546cd41bb8f2a06e638d8386836b030c6fb8da308c239ea0d7cdf7035e3552061c1b51bee355406181af87f6101473040c3836a04ac00084d1099e0bac061842b1592336c99593a7059e0b541ca92231eb6165436b8c7e818704ac17581b51aaa000436e84d1035e06ec36881b91592279c2148ad1274229c499593a705ae50842ca8f5b2e3e38d40618dae837304ac0d781b9037605942678a41025600040dc86d1059e0b549118395145a165418680c685d7134426681af037206ec66e8acf0856059452141b58256) (q (ReplayFast.packedGroup 6 0x115c29186a503d904d68188eb1206a3edc813850b080611840b183ad1bbe49943d1902f203e1c9496681350c164eda087c53d0001005e0008031038e15742b085f30aae088c00285df0be214f405584410ade043c00b90351f6e100c2308ab50d6a40a200bc5df044617cc2b0855d038e00c4000853d0aae10b400285f10156043c2b7863303f2359c0b3874708a2115c40697db08061a9400b410f8ade260481891050b1a359c87a874707f220341fa80170d4a4ee2000c1c70be600040879031026f441408dc28721a5043e0008031038e07e42ae85f30aae088c216811b0be204dc0b39767021e0a720b3cd670e961e8402089111a262c3458d96c4826f088c8ee88f72b49046e2f980050062071c0fc855d0aae177c7589035206e00d4449856f0aea15dc27f902f203e23842e880ad0c1a128cc1f40018bbe17cc0fc81c70062000408d8eb1206a40dc01a84030766489c269411b8002071c81840c18796412a000c031044604dc19f80010182046c2ef8747101a30b43a287cb03f215742b0855702ce11cc249842908ea06bc9c584830f4e006c3bd41678062088c00080c1023607e42ab81670bb24e2a0b3c1f90ac2124c23e938a826f0304bb3411b847a5102060c001044600c419f8747101a1d2c3d081f90ac2177c060840328820ecc3c584512b4e059c88040c1a20e071c2ef822300620cfc3a3880d000230b42f990070aba15842ab800501824ccc71484d50b4e1144358856f092613fc21490910fce45ac22193848183177c1118031067e1d1c4068001185a101c0fc80310be610b4060811b0092567c79081258796468208dcf9f079636f2060c55d0aae030408d8fa4800317cc0009104823720ec133841b003607ba060c557085a04dc21487a6800300041118031067e1d24409874b0f421d143e5804103f20304269833b031e046c09282c705d9063e01881f90aba17cc2ab8f47077a0bd4757412580620fdc22f855d0be6155c0c781250be2043a092c5f3085a04920c7d7d5222a0ac42598918824b3eac27891b8821f00142368262818317cc8864001844600c419f874910261d2c39181f90be6155c78e9333021e000420283f7018246747da91c308360492060c3f7049e030489191290d524022060c7fb097e2462000c33f0e92204c3a587230e8a1dc402083991e6239dc8e8912d01821fec3b589192a9255340889299039a1bbc0a68000821f088c018833f0e92204c3a287cb0be6071c803855d0aae063c093810f23a208448e34127800a049cb0d85cb096d043e01882230be63c7499983f7080a063c08784290256071c0fc8557085a10fc092824f1e5601e450d4125a33a470cb3c827e821f063c01882230be63c74999812b067e1d2c39181c7200e07e42ae8557024a10141fb810f087e07648ce91c305eb4d5420d80a303df120c3bd41d9885a093cbe28f2b03160f2ca528429078646a2087d61b0b96043a092c25f23a2076409291c6831f04ac2ae855708e6586c2e58615024e071c0fc8561000a122c9ef88b109c20bd476d4031838e07e42ae85f30aae088c00285df00621a1c0c786c321c240ac76b88f71eca07bca7b83e70ade15dc86e84ff210218143038609094e3602361c5f321c9043e0029213021e12da355ca6b0d551ab600293b908d6007c69784b68d57158445b418f8d0e00c40e381f90aba15842f982230bbe438481590e51dae14340f78b0f27721aac86f818f21751aae87086ab0326432a0f7d02b0a1a04ac22081ef0e92204c87386af23da137c3aa46aba05604ac9dc82c907d2579a343c1c70be640ac8728673850e432a018c1c70be610b4339803126b646347e880492abd19ce0e3902a8063071c0fc85f3000a10a47e8811b05da0b5476c803121c9098e08e84b68063401c111868704c607bc3a3880d085a177c870867308123a3c0188f988d0f088c2ef90e11dae229401991ff0eaa52bc86e46738f7a439a336c0332dad1766214958c849f00f412744b78ce6210c353896f08fe25d221fcf551e8e3ed47428fab049f25f43a587230e8a1f2ca82843f096e486a0fcc24f072a10b47378247049e1764adf80fb049a15842f982230cda25ecb5581f88cdb3afc84a91e3252a215a2ecc42d049e09342b085f30446124c1ca84511cde176442894b511ee2a244d78c1a8cbf3cac1e591a88a7b11c429e411b848215842ae97a3048e10b432f804929fe124c2f8811b119e3464aaf953112ad197e2f985610cbe10a475c855d2f460e5424982470aae0014b6785f111ee3afc32e90cf1162138232fc2410ac21574bd182470be6088c00285df08a211c476c848b1b8a176447b96c52716569cac7864191ee401ca0c935b028647748fa83ad0f461d340f89035225e224cc208575205d184e89796c52716569c14886af21be248c76b411b809208340ad92230c92046a301d4ff1a5e587a2cac407266503ee07d85f3049a1654238842d1cde0b122ecd6ab12f623ca07dc67f0a2e56d407d4115a18642ec86390a921823f3485c84030a1604545324595ab6a19fc28b80fb0a7b29ac291c5610d551416446849289bb42b486f906b0ee6436a26cc2231221134e287971485eb0bd417e825089a34ab410e44cf85fa094a266c00510bd131e147873b10d513167db8fdb050e3f3a0ffd03121f6441484290d303fe) (ReplayFast.packedGroup 6 0x14d496c82630726051409d814110ca4af424991d502b646bc1fd40958002002c18482ed0a6a02549989453102a5fa41b5886905b502560a0800100160c241768535027621940a283950ab600142ef801f0ca65fa433f81270ba20304a9884e1015a09b446f88b10b6a39346d080950016376c14e86411505049e000830900160bb4329867f2fd214d40a2855b000a0874acb808b0b66006c15b885f024e0a7413789c923aa184a131c309072a213a12fcaa11af22a6a0f6c14f03a601e44d240e983da03a459c8a5d04be10b44ce89f484bf03a459c81ed14ba0c6c37b81d50722585c5a641d98ad601f44f940e983b229740f68647062a097c5a6854b11e20f7c80a81fb13ea20d440d8263163a03a415585bf2d79098e0f6831504be2d34323854b202a20e43cb939d167220b43be926924ae5f7212fc1ed04c61bdc12f4263885a27d4bc7825f87262ce2103c49d081d07b65a781ed14ba10b44fa807903a6123c5a4814f040d08f63b3836a840f10b44fa8429134a2d120f6cb4f169a081c0f68b390df2297413b87910e520c5c0ea87e10479081e5a78a5d169a07b459c8af504be081c1848327273a2c9c3c887dd091e2d249a8827e840f08f413182af169a07b459c8a5d051e080c593989f03f6081c58e842b168a4bccbaa98a88407053c0ea830d0c964e743c887290fba080c0b5428f84c60abc52e8b4d03da2ce40ea828f164e0c349ce879107421dfc2df85c5286e104c58e428f94ba053c0f68b390df2627c103828f163909fe2158b4484c72d340f68b390df22974131830d164e27ec2478b1d1692053c13f8543051f10acb138b4484ff29745a681ed1672098c1868b27091e2d242488b4713f62c7413f81d508562d14183806f24f9098e5a68a5d03da2ce40ea939d0f221e543c987290f8e206c1318b27091e2d240a7816b00de0a3c2a1961d08562c74c548b44851f0e8429585bf117a2c72131ca5d03da2ce4131939c84ff29740f68b3906120c9c9ce8b2704c71e443bf93d50479097e5a78af5169a27d452e807903da2ce40ea86f92f1e2c9c193825f16a2098c58e85c50f321adc2de81fb0f26627c99182b71eb5098e1938b39040e627c15782b7165e3d6c2d187090f1a2d143c183330559097e3298327167222fcb378f2f1eb6150c2ac855f0e125e4c29c8b450bb62c7211ec48f1691086698398a8842316749bb41e38de207e441881e30cd6211c36c96ac83f31bc440c88452d2507b61978af514ba0e54005854f00fa1a0c77041d9aca62c9a0e3d0e523ee4372011c0230b0609c49f980a930fd008e01181ed03b2160c138869727e602a400d8013057a57ac7be941f038e5cba011c1ed03b2007c2c182710d2e4fcc05480230036004c47082bd27ea0794af58395283e071cb9782e30c6a06041d28909061624920f7c8171ef907b62c194e883b30af407b41c781ee4fccaad8258835f1154312418f800209520b3c545116904d61e58fd2824b032c23d89c4817b10b41e98125085a043c21581eb12fe02f42b596312d061464a9b829f230d02f64bf8125085a043c21581eb100a12442478185026a02f408382a1232d02f6a85839508561b8c216810d2cd6059c05e828f26ba58d43c395e1031e50044de8da6831f58a45834167aece0a7463a9668826b10b449885dd051e03a40d5878705390496216810f085607ac1e98125085a043c1e9950b0a5e07ac1e183bf2cf21c84a6688d7091604340ce925b114a30ba092d50b25de5b149c58c1d23ee100c47b966b21b9043e373857d2d5d03262c28856802b078400a800517f9005600a81e1085a001409284911216346408785550ab617c493987ed06d60bb433f88b101924cf435395310092496c4c281298c265b3a092c683021f002c00a96e2819300143708363243d03061098872812b00142e892f9241a47ea00ac42d002a188c04a945f033a1af437180c105da371475c848507c103060f086830be90256002864f01820254a5240158922078421680c9003a34bc733973d28a2007406084e1000a005445184f3003e17d4aca855b0d0651c445882ed0252183cac340c981920014b9e80c109c2399c08780010aaa156c3d3868328de5654176821911be561a087c0c92e7a07842fa40c983c210b4030806b294a0bb434086c9091e10a4718832481831b8432888c480630004216843b11f9005e4cb92528007138445888108003000408781c70be60b12000c10f006217cc1118017000603040008457266500060608003000204d41648017016217c4355803104461144000846b067e1d143e5810f03f217cc2ab818f0bb2144c12f90090cbe044415884b52429030600b82230062000c19f8747101a000409a82c903f215842ab80050bbe30b406084030be21aac23580ab0c660c842ec848b1db61d7c3bc81250eb503060018017000200c411185df266607b422886a50a45000e0b381f9038e00c40878e9b002e00042ae85610be6155c21680050bbe17c405586ad0ade3ef4558840301923adc3bc80030181059e0e385f3206904d600b81f905da043c0008031038e15742b085f30aae088c00285df088204d4289833f0e8e20340b38edf220a3f5c861813921f64ee44fb86a5015615bc2d24167806207e42f9816708062c34c2096c482cf043c00080310be6088c2ef933308a2))) (q (ReplayFast.packedGroup 6 0xcd60208d128667096c000867f0a2e5dba193c2890b2909be137970c861711f4723961b29220efc1f5932a860f1464299821e86071144bb392c905390bf635f84e085eb02e405d808885e7035c6f68706800f001cc1d862b209d067e9368e3124de067a16ec0411d3500fe01f803d2b0500de01b951085a313b4272821e85873de410f42bba5120e1a158d2910b550ab61b582ab8b56087a150d5cd17c10a7e37b86f31a210a5632284c0852713441154191832203a2147cbad14e226745ca401d803a4ada13fc2e30496203c17982c284ef1ccc8de4275807a0a1c6fd426f94724a1a04fc16d013d09b634e938e84c71454c1042379372551a10fc5690002158a10dcfb10601084e4ac95512ac107d636484a883772b746618d051c4a340a0dad00106d506866e28250828314ec4404127a90e299a077ca7f286229ea067c53301831a64000931c815f1a0c1ca40ab8cea1de4055409f97e203a2045cc2515160c6c60140538a3e1cd2009c309072a049c216808b296a004c006809f003e014c0678903015e16449bc8141018257341bd80df01de2a1c6078bf3036a1bbc345876d034210a45fb85c925e6118c0fd8645180d06864248c0f0d161bbc1bd86b90cc6118c2e48429180503be1bd842d296a0c24972831b150a2a541b080ef0b461a2c0fd82930f1a56fc22d8645151d055e0eb81d3150d050618483950116049c009800d013e007c0678903034102be009800d013e0c2402980cf120602bca3a94452a4a4fdc2168140815f00340938013013e007c18483950116014c067890302ae09640fd80af150e2a041b092e501df2a1c21694b52ec61e34934842925e62a2a057c01f06120e5404580cf0026003404f80531206049c0ab825903f606842168005288a096c0fa887f296a0c6c5ec80df036a1db414a92f304ba300c0778237015d06d621681b92969068621694b5152630f46068be1267e074c379838f01be06ea0abc309288a5494216800527ca23f496582df0a420aec45641419456096412d820f03ea07dcacf8b8d0cae1a34b714129a21a199c88441278026003404f801f0612014c0678903085a049c129825b041a4f94515955b2b660b7c13782fd23c63cb42f784e104924a3a093c127002600341848053019e07dc04f842d000a0b7415c82bb10be069c2fa890b0ba9049e184808b013e0514165980e819f027c00680cf27ee58e2067c17b013e014c00983092c725a84c4b857f041e24ba060d0870cce422a04fc09f06120e540459095085a278c006801f08524e5475f80bb01823dbca648f652a9e4512060c90b1456424a04fc309072a022c84a842d13c6004c006944527ee17d421497f91d7e02ec0da894880a7003402985f5003e146ca81808b0696027c045801f272a540c2dd8f170af9027e04f814506120b3c045980e813f004c0068309013e096c2168a19034d027e4cb842d002607d404f409586ce0d6418d8cae80a7173c0458013001a10b418480c10926014c29d9845219e10e47184053818217443718013001a0c2402982d70129030600286310c7e217a04ac5d10026022c3718309072a003400f8053020a147ca4a83e88117022c0028309001a139c27a84ef18f1022e04a808b003e4e5204ac491001a022c00283090bde0cd400980950ca619dc171851d1be2007c4b2858103ea19440f080c104b2033c0bb81a0819f0cdca5596e2818310b40bf95b3256e10a492d8ddb110502560a28309003e0034009808b03c20e542168005012a1a1494289bf1196193c32688f50872147444d8df1280216042558478812b0c24006801305ae10b421c408b801a0014184920a80270c2400680050026482c009800d000a0c2404585cd012a25442be857f0b06500410f40958026003400283090b9a022c04a8685137e4bc43298f232b46500c10f40958dd6022e005830905d9004e005830905da0034009800b010b565cb71401386120e5495e80130ba200342fa8309072a10b44f5800b001a4c043f48fe880271744002801323f622644e040138612007c2e88013010a0b6416d814512810216009858304c60bec15b83fa80274be4006c00106120e54006826300160bb429a8005257a004c37185d10b9617b4b1c85b309fe09c428c91d4802700340008309072a4af4131800b05da14d4009821d0022006c93b808b056e09bc04291d481170004005830905da14d4009821d001a098c0ab809506061b8404540138002002c184800d04c6025417680130dc20bf4045c00107ca4e0c968401380020034131800b06120bb41098395257a025429a801323f64c0c29287a72a6649cc4c28535010b14544e44063b0e229fc18d8ba280271384000800b06120034131809505da14d4002801f0b1602acc5d921f04ea004c93b82df0492183a006c00100160c241768535000a19e4060855b0612000400582ed000a02140008309085a19e433f855b012a002c1768535000a5ebc1da88b1024e0874acb808b12aa2cdc008801b02ae018c16889c9001a49dc92d80cf23c604a2093c0050002002c18482ed0a6a156cbd788b10cf2007c093860f23f600544e7412780020c2433c8005076a5ebc04a800b05da14d4bfb852523f6162ca86952c810b217c15d80848183086c99894532f560dac1da93ec812b0004005830905da02549688519289a) (q (ReplayFast.packedGroup 6 0x89a09dd3e502760b5c00581f702fe0184aba85b905ae002c12681f729ea00145c0413ba9ea05fc09d80f7008a0eecad981490a2a262c1cb8471257e0b6a0bfd4f501ee002c1ca8001027620bc00280450446094c0fb82d7059621e49f2955b2b66052401885410af60624370835106fa42e486890cd21561dcc834413ba7ca04ec02e801b01ee007c002859702fa06740bf85b8851b43ac83690f3056642ba0bfc013085224d40b68398821f556c9f9817f0ba25b6c08783ba844f4f94aad88a927e508464a18f60832f57fc60d412793ca089c53f8a53024e29c406a821113e1049e0938196844f023406a82111ee23a24c23803700f2168450742118422089c2f785f318220e52113c08d0b721f040f18e98842302342ef856b0b721f0474c8fb3006e41644f8891681770e4c5d682270422007c58080bb178212ec1d39158844f084400f8b0117420d945ba421197422f4c108836716e9086627d971e81772e8405d8bcf003e2c0499287950e3629f410c8a0d20764a4a10ccba101762f3c00f8b01264a1e543e387371f5210ac2458bb7178e170c98a83b1094206cc20a83fd262508465d080bb179e1be45e9821114fa07541c7879310362eb42cd971f0bca170c0fc8bb70856283205dc2191602007c5e98a7d175a2e842168a0d03ae2dd405d88b90f2a1c6c81d80fc84332dd4216818b01aa283405b8a7d011a40ec744421197a62e845808bcf14fa08449bf8793103617942cd8bac84232c045d08bd3042228342158bcf20320da40ea8bb711ba2dd2108cbcf1c5a40620fcc54b072603140fc801f20b203e4046807903be2dd42ce840f1dc5077e03c98ad036e077a0fcca7b0a9629f20f1ca0b14f506b607580df057651720b9d37f06d24ec4113400d832e2b2c10c8ad5001a2b4454481ad14e2153c0b98ad30c3a078c0fc8819106210d40c641e395a6086456a800d15a2167455e8fe906ce078a0fcc00d15a229c42a7821925822b520b9c17328522af20d6d42104322b540068ad1151216740cb8acb0de22af41b3817315a618742a581f9106219a436986d90bc61ae20b9ca890422279c2158ac904322b541b3800d15a216742e195132e3e207c0d687c7262a05ca108c21915aa2a241b3800d15a216742dc819715961bc40eb886d107e5de43c78ac90daa16fc2e2882504221ae454e845f08aa03d424784af2321065e0cb89e7051a2af40eb821915aa0034568844307b612445698fe91d7e152c22d8a9d1276037c14d835d0881116eae3842e88870c241edc491032e279c0068ad1051a2af434f8ad2851b086456a800d15a20e54184849109162b4c5668645282a16745444197801a2b442158ac909222b4cbb9819684332a241c98abd001a2b4400f80e92a3a1e4c40d821909222b4c2a585e50b22257210ccacb04322a241c98abd001a2b4400f80e906ca0f6c2588acf248216442508ac9085600345688a8907262af4074836509422b24a8e879310361e3c3b086f913ce0a34a2e825d26062a721edca8907262af40068ad1003e03a4a8e879506ca0f6c4f380b724bd0f6e1ed8a8907262af40068ad1003e03a4a8e8793103610ac56485c32d7a123c56943db95120e4c55e800d15a2007c074951d0f26206c3ca87c70f221f74566842b15924d8c9a883b114e22aa44fd949c8433007c0748a8907262af40068ad12a3a1e4c40d8791106218d456986190df2152c33486d92d79065e2458acc82a3571c75f402d8f26206c3c692690f2a1c6c37c85c50c0251249e18798801b0e4c221842d13ce038455e802d15a61bdc00681d702a22a2447280e9003e2b5443683670f2a1c6c080806f032d0546544842d13ce03842068abd005a2b4c37b800d03ae2394074801f15aa21b43ca871b0f8e0404a4e806f0ba2004c608971c805b10b42148ac902a22af4016832d13ce0384538803707b650f438a86cf0f7e10641d88173891e2b32016c42902a20034247802d1c5e5d02016c02d00510546006848f159a10b44f38abd03ae10a456481730dc2194c3108aa902a250bc4d24173801a05cc2148309091e2b3455e8685043217444b182fd0afa5f9210ccac907622a74a4e82190f9201bc3b7843705d9086621689e708521e6410c8ac882e70034184848f085a023490b82ec801b2af444e845b0ab615540068acf116217c41b5400d800210b401b808d14e2150c4f381d7113a123c2488683159a2b2c17681fb08c62b54379868912e20034074817329824dfa231c5550182593411e445b957a00047f4842d13ce075c5698d390f2a1c6c538842d13ce0f6c221c42915910a361b280b7051911060fd96a1156d10fe26396fe8877007c1d280e888270e940d380e8881f007c00985b887f7166c4fc43f7885a048a1fac1d703a62b0a1f5ced726663ac21f2c53b109d0f868158eb1079e40ca1e1c5150a210ef65108a9518761fbc61e4003883a000a1dac43900150ece3298894873342ec85f8399085e1e6c86185f3218a2d047e6800b29ea00c4ba043998f4a42fc83e949b092a42ec3ac90c3129e430473789ad217e41f4a5b981f25390d8e60c842d142d06d60da8679243d0d8608b886f0fca04321acc6f70dea302a1a5c48b17910cfe03e89ec83133ff449c8188845b30cc5498a1f03da3092004c7710e9e0b9c116950900123dd219bc517043d) (ReplayFast.packedGroup 6 0x16fc2f58a6883f312442a6859b0a9a27ac05d81f9011a15ac11f8a6f00f216e479a423f86360f54533419d81a605f409380130852122c24880bb0dde06744ef89ff1406281c0ea95ed07621f8c6dc87970d660e320cec429033a29bc53980e126e2299a0cec4290916124405d86ef03a601e40ce8b97176605d4359913e833b122c24880bb2c0626745cd417d824e283c0be8ba3092202ec4ce8a7e82fb124405d8a7f141e122c5e483950612174cb01872d177220dc21482f682b305f49d380270345049e2168127033a056411f84b92c4908fe216905882b306742a1812701a610b40ac800b091e2f0c21584ad179a05f411f82d30b723542169c42d0f8106760938393085a067405d848f085605645e18bd117462f245dc86f9074e0ec42e183d10f5a1ebc3df8819082a0ff42f041598856123c093842d097206ac5df8a7517762ec42cd8158833b049c1c9842d0cc2067425c81ab177e29d45cc93930b8a166cb99419d872610b45e88a7f0fb62e8a093c393085a124405d812717a229fc5d190590fb5049e0698491017610b4259812705d60672093c49101760e4c21682eb179629e43ed8b9c81cf21c40958e3081a7039c0938393085a0c4c11b80d317462c0c5e88a7f16ee0744a8e834b0f2212443ee80bb288619140318175079a4dd2069c393062612fc06941278626039c16980d30922049a169c31301ce12fc1a584910176283c0938ba3046e0b4c53f431381ce412457c84bf1785034e5798a530922034c71280ba85ef13e45e842d380f205d20acc0e305ed039e0ac8393085610b407384bb0626122c24883dd017615ac1dd82d306dd0eee216813122be2e7a1b7c59f0a964422189cb99177e2db45d881d106ca2372169c42d29b2002c46b82d2833b152c5e5415982b203541ca80f711ed056607384bb062605645028b99177e1be453a807926762db20acc0e7097612d40ce8491011a18f40ac431386de2e644ff8313091629bc5cd88c708522e5a1b7c36f140a02e453a899d0176123c5dd88c708522ec21b7c36f13be124405d86f7085229cc07088e514cd0dbe24584910176048c7128a068683267405d419d977a28240ce83931739067653c8123933a124405d40e782462be42568afd01ce18d497040e781ce294a0acd24101ee03541e189e52991039e0ac89ef033a039c57f419d817626741ef8af32ca62bba0acc0bb085a2bfc48b83930fb62bca091ca53092202ec0ac842d0916048c57f891708562bec37a8d1515ed056652989ef207a06742458afb086a074c05d81592bea2bfc2148af6833b02ec4f78a53133a2bca0acc6f50bbe074c03c8917241d048e184831b072a2bca073c9e501aa10b403c808d1d11034e2458afa80cf5a54005402782b2051401380150925009e0a281590926001406980cb004e039c973402781a61a0400280cb068204f40ce81230d921a0c095830903962364195814b00ce22941158a7f17a2009c5d142f9884610ba069c15901a50bc645281e1853a30ba069c04901a6295c0c7c3231bd9048e0a28159024607842494159828a00140ce818f02b2032c2f392e6831f0bc43118a57090a063c2d496e2831f188c04e8255031e013a178c393091e0b1c002819d066221840ad86cb0c924b9a06cc42d01aa10b402580d3001e0364009955b2e390a9e03c8387274a0f5a151c8f703eb0eec0064041806a0104758415d801e1a0c1688309009e00042f9815d05460dbc216839308521b2445281f517c630f45108c0f138e2132151c15d0d06013c00085f3085a003c16895b505aa0b14a8091d5308e3ac47718ed71dbe3a7c201954282bb1a0c0278001305217cc216800f02ba145c16a892d20ce0b144e080d482bb013c2f8904d0d060004c1485f3085a003c168815d23aa0a9c982945303820be417882a3069e1b241d086a314ae38c406a415d809e17c4826815c87431b2445288f71839057602785f30be210b4007868305a210a44da85ad0132295c9eb80d481331b2442883da809f1a0c1ff800f009e1a0c16880992a0221441f982c481331a0c04c89dd2ea24fc204cd75107a6001cab782d5001e1a0c168804f2a020b12027d7510d060264027870f054d026600791d50d0615ac18480991872570461d8543114a18646bd81d51521026600791d52ea21a0c2b585430612026461e86f102ba2f842e285e910421e5c1948c0d273a2a4a0aed56927b20e4c50f8c25244a303204cc00f23aa5d44341815d07260a9cb45809882bb003c8ea86830ad6088cada830906520fcc04c861902ba1174164840f03fe105c35a96c481330c244ee88a514421a7c607404f801e4754341856b28420c242a18683003e0224221804f181a0264220404f809e0744c0e83a10b8a2f82221c01f01121a0c2b58543061230e4a108c0b03a202646bd4441803e022433786f5303a20d4027881b0bd217141c98bd8881f2f8c61e84fd18750fce34182d513ba1b244528a9517c6288461e89cd18750f6e42b88a518390eee60c8a1717b6273460d424f88aa093a1ccc317118501b60df806c872f1de41f9429f8df20a7a1a8c0410cd90b860e682e0868f07041a3426d84da270a15dc2d70d910ace08b9146844f1d0c270418982fa251a0bcc6e10ca901b60bc806c82b307140ac417f8ef258ca09dc8fb095d043e07b813b021e))))) (q (q (q (ReplayFast.packedGroup 6 0x67416a8348840716e400f80d50b6e160462282d51bb6104a042c0f7085a02120d6c00b2dc50216101808504062c54005800f07260af418485912ad208ac09881ad0439080e1fb8202843b299c5b3952716c10216976800b249e0212101c393057a0c242c885b9020e501c48694d90aca080c0a28089043a55a41158b6122ee2d9a101c565001e080a10ec21d11825ac48fd4203857a5b94005927f2269078e2ce8370832f1a4c34888b5137d039e1c980e70b5e00341c98cb301ce28fc03c81e319d21be40cb80e92676304a0cbc0e7147e01e40f18ce9072632cc37c80db1336007c67682032f1e32043298197194a54ac2d1868b0e121e543c68cd90e361e0c1c38799036603ac1a285db04ba3f92101c01f19da039c51f83931966078c674830903bd039e0f18ce90356171400683931966304c073801f01d23efc73485430a9633ac2478ce504063cbc64040e798260e4c659800d03aa078c67481ab0b8a33b40738a12847f0f7c00641e3885a28fc11f8cb3001a26740f18cea847f10b451f800d03a601e406d8395279a10a41848c8119b24ffc9b3927a83b3153c47540db83b22e9c00694291966036c51f842d035633a42e2854f10cd036ea148cb301b633a40f1c42919b207b42478ce481b70c5c275839901b603ac0fd93d919b107660ec8ba719d610b451f807b0aa2002c00689f3063a057476941d9ae7e2e9c0ec800c83a3026493188f6838f071c03e807b13d1071e502807914e90686bf081a08133071c42d40038eca07ac217824727b208fc0f5955b049a074428081e3000619e404c423f83d6556c12681d10a02123c04c41e383d6556c12681d10a0213b42ac81e28007091c9ec81eb2ab609340e885010006124404cc2d103c5000e06081eb2ab609340e88501000a124c2af80030131078e13991e3054507460f58e6e839b1454b1783e2838f2c340e341adabaa53241f0827b250104c60e8813103c6002c76f413182620e4c5cf413182622efc1c281ad039904c61698b87035a0ad400f8bd1070a153409881d505d62e44b1c86a1179608fc5d542eb835a02ec15a801f17a2187409883850a9a0754345835d03a24dca169c1ad01760ad400f8bd10c3a04c41c2854d03aa191c6c542b5826206b405d86f7070a153457f8bab2cbe2dca0fcc35d068506b61c281ad0922123c0fc423f91aa2dca0fccbc5177e10ac5da8bab0762034c1d3913b2b4214ec8c041cd8176122c1dd41ad835a123c5e241ad861204c40a781ad0fc607349a78323170d07460698baa839b0ec42158bb4835b04c40ea87970e5e0e443798bd10922007c5df95e315fd014e3718052834f491c1be409f834e027a0ced4d50e3100761df83c109de00720c1c63d0fbd05f618d8cf282eb1714b8f417398aa00346248e2518b1056660c819d031606b40a28a1d01aa57c20a2c14518622a440e68c0b02b22dcc18b81830569056660c81ad02fa0e9c0e6819d09760cb40ac89072275056660c81ad02fa0e9c00289fb02b230ecacd831082b307346058c19033a06b425d8a91025e0514618937f02e61e443c681710fae1e0c5fd846702ea05620e6d42902f906b6615849102fb05f461c419d82fa30e40448c19003e30ec0ce84b92c2506760be8c392c26260c60c4197ad4211a4b1c4183876210ac611417d828a30c454883931c4a302a0a2ca91072605120b4c3152b5105162458c0b03aa051400f8c3b185605a41ae8bfb091e30e418d861d1af6362c3238bed2bfa0c848c9416982d2051400f8c3b0de607541c7878f104a1e44418848f18720c6c29b4169828a007c0ce8c3a828b02240a28c3b02d2302c0be8bed061a122cb238c2a82fb060c61c848d030630e40a28c3b011205a4605937f0f1e20943c687830f2a1cdc615986f02f9060e0a28c3b011205a46059665032d05a61ca81451876022418f832b17da30e4b2a8196828b123c0cb8c39011204bc0a28bed062a074439487910e1a0e4c6054145987206b404481cd02d2594c6058359167e060c1c784b10f2230d4394814483072ccc44741698d2e57acaf4972509c2060cb6d414582b630e4044812f035a1a546c784e117f616fcacd8a1d02d22dcc1908f0d060a2f7c0fd86010eda1cdc0a284bb183105160448171028a4ed20e8c315067906b6044865d0ca22fb461c814d062a0e4c605870d0f221ca49a98196833b12e460c4197891630aa0bec089187612f460586f3236a07445fd868b25ba50ec1f786ba82eb0abc15b943b17f505662188433073e30d20a2c2f5016e3062093c51d0ffd03beb2e80ee8247503c0cb40ef9856039eb2e8c2f0b36304a069c0d3003e049c07384b914fe283c04683a70289039e09180ef01a6039c0938a75173228141a08bc3091e2eec5cc86f3140a29d40f6978f17622e142148653177e166c0d685db01ea494409d951504ce2682091c0ef0246034a0a2c0791dad048e0ac839481df039c0778bc3095a2f32077c4b909662ef2073c39302fa12cc09380d3092202ec0ce81f901ce2e7c245859b17361914a0a40e783f2124405d86ef028a4f5c07780e71722122c1ae8bc503c605d2073c49101761bbc0fc814527ae03bc0918a090916281c2a580e68247124405d86ef03f205149eb812301df277c53c80ef24d629b453d81d704920e4434580b10f1a5c4482a94570f06) (ReplayFast.packedGroup 6 0x10b40918053005607ac07c81590152421c88590e30126101c027861d183902a62a5812280a700ac00580810212079408f811706c202a415e842b0b5a042c42b8053053a039c388848b092200341c9842d2c160c8445291a519760c6c67b411f8212002c041842b0b5a0794040842d02421f944b684812cae047c22796110745047e0f2932b03021b8c2c588bd04e1045e085842b0b5a0af4015847324b6215c0734053857a00ac364404f880e4f12015c10b0056021416a804f0856497410e97590d8d013e005808300560b5408580812412003c0428851065a2d0c0d880528057002c04080830216042408b81b10056499c4c8402b822e002c085804f284200ac58c9295043900ae0b68117023e06c4015810b10a2014a0b6c04f0056047c08b81b11942042ca0289d2809f045c08f81b10056002c0f58dd90102020c085804f1156042c8f1839500a705b4a2d404f8056047c08b81b11942042c0848b190a3e0b3402981bd054a53e41c9804e823f045c015800b0106042c084801f0c7a18bc31d959b2842264408f820f0926488c96a804fa32e013a107c02b022e18bc31d959b00165084085801f0106042431e8991023e083c58c8b930453238410ec8570825083e00f863d13220b6208fc01f001607ac6ec80810106042c08482cd101e094c42887e50112047c4b682fb212a2fc208fc9690c52083c4c68278822f002c0408083021207ac15e907b2b3625a417e8117059a133c4744117a0f6007c0058083021218f44c882bd010225a4a10851b005607ac6ec810b05b22c6432d8017296e013a015c02b0c6a41ea015c10b00562144085800b01060204316802b023e18dc0848116823f047c8f1402b8c7200ac00580810106042c0849267040726441c0411f85ae48241c0402b8c5a18dc005808101060424015811796320b345c9989f091e047a015c635001607ac6ec810b00de094c0fd8117041600acb818900822f10b40ac825d2852238442b800d167a2f6c60085c503aa0a5c3b492690e521e341bf838f17d208a45fa402b8212002c0f58dd901060204015880f022e0b620d8c10b08e2104c0b6c10b11ed0086b55816d0b0253a401081b0814f05b4b558581309e0434010c2032d5605b40f580a70041080eb55816d039e05b420d84290006008685d81f9080a00820fcd14f2285073eaad8d86836305b40e781b105da610401441cfad5605b42c0984f021906c6a72842e822b531422582da81f701dc5b440cf85a21a4c29440c181aa506201fc03f1f71013e84a8446800f03ec216804f0cfe03ec216856b072a001c060851703d614d429880cf04a20b5c1668301039e4ee408a8ebf03625b120e7c0c10a6a14c407d81eb0cfe10b42b58251059a0c0428b8395000e14bc16182d1003e590c215925d05565d640e781d11d7d073e1ca98af1eb642e207dc0c10a6a19fc28b81cf05aa10f416b80fb000609420e7c1cf03f2001c06a88f7082507e60ae80fa839f19fc060801f039e38c49eb82b0839f11c400f8ca281f7030429a80fa837b543c9e841b1885a42542cf810281f703ec17641aba48607ca0b8c5f1000a08f205bcae1035602dc09882470726331a05bc0b71952080c6638ae1036207e45ab81ab1496056403c81711a1a1bcc99d41718c6a62ca05bc1f916ae05641018cc706ca0dd457081b10356292c05b81cf02e2123c683814f00f2231c67e86df1d6a571c07580df037a23e2101c32f036350840d88cc683f32b840d58393198e091c0988a4b00f2007c68681f91a0e080c0ac886d03da1e5467e871b2b8e1e64075420383560e4c6638a4b003e3434379978f191d07e624781ab0726331c525899d1a1506c60d58a4b1a16267457041ab84e608740d581b1065a05642dc965d218d06ae2498ae11a1608746868393198e1bcc0ea827303560e443c887950e5220c43e38203191e574c1bf83cd26ae07e2101c20303620c84adf4203843a34341398393198e1bcc57081d507221e3493481ab03f64bcc0fcc42b19f906c610e8d0d0726331c3798ae103aa09cc0d58131072201f43c8878d0e5220c43c187e11a0e080c6859625282e05ac4b88671191e052c0d881fb0c866184afd8ca9055e07e2101c21d1a1a09cc1c98cc702622b840ea86f307221e4439487e1040509ce1848273072a331a139cae10636342c57081d5043a34340d5848f1a0e10ac0a78cfd01c61a3c3c688b9185508761c98cc7003e2d5c57081d503560dec2158cfd01c609cc683814f31524db43e48c8f043a11ba139c1ab01c61724acd8ae103aa0dec2478d0b0dee09cc684869509c211fc32e92031b5a323c0b783d884e7039c1d48c2a848f09cc1238b57149601dc18b81d7003e4efc6864273848e2d5c5258077062e06dc00f98ad1a19091e0738a4b01720c5c52581d704e616f43c98247071109ce525807701f9091e1b28c2a843b05bc0b895eb1951080e2478d06834b5614263411986fa184491740f7a74e0c92042cb1301ee10ac0d280850232146c09e808101060af42dc8969065a147427384e32a9e566c00f87df0212124c09d899104fe12220d2c1190a3616e49708085027a0c8419682bd048655a428a851d091610ac0858927071605645f7960b0a965d1208cc00f040631142dc82c9023258bc2db800529b221d46cc84e1003e0694243847f2f9a)) (q (ReplayFast.packedGroup 6 0xc6c60d8109017e0d941b380e9003e33da084c0cb020e0034216842b0726033c75f80930636316467080e318361be47f4806d2b7e051c911815b2bfa07ec10689ad0572161c34d977711123d22049cc49196232e40718093112e0a6a083c00d017a033c065806d072610ac015842d020e52dc12e810b021214ec014410b996e315c66f8cf303aa15b2084c109273a31246588cb918e649e437a854b11a2574a084c78d2c2e49a462c927919c1041e006842d1836051460096172739035e37c8359181902f605e82d129d201b4015810d2542001c8cb83a0817b033c036842b005610b405e94270212159cb6780d7020d02f608b85590abe02f4067802b091e592c08541178ab2157c05e806d08561f643fe836a8217001c1b584911162039c469829c820f033c1c98fe908562d6c247800d019600ac2168543000e1244c3b80e708963bd403e815f02622e545d28b7b17521be4b1340f78a96153c05d40db819e032c1c9842b005610b400680db25d62e5206dc1d501b604c462b8cdf00fa038c96f8cef01ee49a43c68d39091e33ca07bd2f303fa07ecadf8c8481b707549ce87950f261f1c40d80db174a2decc54852b1752123c80c40db83b24d8c62840d7821a613c42b40cf80da00ac067813d010a0b5400782c4819f033c248848f019601b4215802b085a035c06d80f7023a0eaa07bc49101ce021434086c90d06123c08380f706d9041e24880e70d061a04a8388ff06d9036e036841281af0214067867d091e01b421588570f120fb41f8818f0b0d033e042806d085610b42b5800f019e0b5406b88571f5a16b48f1919281af0214007842d0ad64064a0d83a0819f01b416240cb80da00ac92740a3ac6e185a036c0a300da10b4ab3802b01965b8a066c59b0431032e2158eb90456028c042806d020e0e4c21680cf003e033406587c11ab2500c10990d6819f10ac75c80a3010a01b408383930056501c1e0872111fe122c467886105920f1a051c06d072610ac01580a307ee035c06796e3280e23fa06bc0a300da2c52051c0d70146150c0368393085600acb8d96e3091e14ec1df8b5b09da0742051c0d700da0e4c215802b0146036c8629109111648da06dc0d7014601b4083842d1262123c003849101321e1c14e80da8213123c0c240a380da10ac015842d01460fc43bc85670ca2099cb7140d7885a01b42b58393085600ac067d6e307ca5c72036c107005610b4084810b017a033c036956f263e066c29a820910de035c19b82e281af592c0da40cf821600ac084964b085a0732036c11f0916042401580d704a2012cb25810b2a6e033c10f811f00da1c1c0df82d1111a10ac9319501085a02f408383932cd2045c420812112c2496c073922f0e71045e98b8763000e045a090c42d1082092a036c02b019601b40aa8700823f042c084802b01ae54dc06782d104a2012cb25811f059650b44a982f2823f042c084802b01ae54dc067821f0a6610ac16892632a020944025964b023e1c1c17981bf04360b341c9842b00561b240d38739017e5b3a08fc21f00da068a08bd25b0132039a067c10b0856041c084802b01ae0944a9b848f030a156402580bd2c960e4c067811705e6032c24884af000e1ba464a81bf03460b2c252894d127a0d3c04c8376822f042c2ac810900560944a9b804b017a592c0838393076656fcbd786532d42032c0518705116212441be8da681af042c05e802b0212592c0cd853501ae004402480cd0442045c2af97af200222c4b80819c822f042c29a80d700220884024819b066e57ca06bc10b0a6a066c08480d7022e501c383822105f64e4208bc0d70216145c29a819b0212041c09240d7821614d40cd80bd00560424b258107072610ac216976f01ae032c4e288cf114605dc0bd814113ad035e29a819b0a8602c421694d5280e1c1c06b8227014220ac80088b106fa47540a280891332047c49d8be317ae0fec5ed410b80560424215905d04b10426015813d0856001c0079120819f087c4c980cf117502fe006842d012605cc6788cb919e633840ea86f911da0e3a049c31b196e32d4bb98cb0812314340f940838cc6199433384c0810317f40048260809f1194117402b805607ac049800b065a013c029c7df2d4d013e00580810106042c60a800b03d6024c1968dd9021200ac15987e50122042c029842d0b72465c4df8355065e020c07c837d0406435c7b18451009e432a049c11700a600ac0058223021604240f5842d01f204842dc908922123dc40498129092e0e4c2c79197206a0a940ac80bf0316152c1364129885a04842dc811700a600ac005810b03d6431c8cb812902b230f45498395290230349e381d517c205d44ca91048243014c0858121232e10b4a6c810b00a600ac1c5851d2081048608b81eb085a05640b681812212152c00f8089085a0564029987b0726246c5f081210361060608b816d003e0224216815900a661ec1c9802b021607ac04287eb024206045f081b1966a4d1a0c0c2110a961f6c8719103080a00320b6c42d02b20e4c08581eb181a30042a58fed1edd045e02985910216465c08b959b0b2200ac085842d085649045c486c114aa1a440b6960b0606122c073416d8b2209da090c0530016221c957411f97b230046048c0308162fca08bc59100a6042c8cb842d02b202a408581eb1ede) (q (ReplayFast.packedGroup 6 0x293a064c01d144d02f600e8a44812f007451a4095803a285a046c01d1475021e00e8a48810300742174067803a035202fc27d0356247a02ec04109a5010e056804280b7002c76a4047801200741da40438946360200bc01d011a002400280070d0219dc00b80310086146c2be834c808700240238043008a0b12028c06b0be9011e004801d011a021c02f8017800e23ba004c009003a547c0238087011a2c640288061049a12441ca82d72e82007416682ff1216005a028c01d011a0934023808700c25cac00482d71c3e547cba080510062088c58c82cd05fe016c1f48395016e04142a486350cee137409383c921e242bc86684031575016e00e951f1632011c04380092b660234030824d059a0bfc16b974100b60b048238395091e04ec2bd801706f22752028c01d011a011c004808700c20b5c737824d2206438c8a6840508250026023801d010e15ec004808d049a440ca8f839500ba01848778b1920de14b4862910b0062016c028822321c6117c07c848b085e02542138067040a1d4c3d0833b1cde3dba033c2e505ce062485982cb1216494a02ec047003a021c030808d049a00248778b1920de14b40ed910b2a3e56cc002972b21c6143c465866121de0e6c885848f0922210c87e81f70bf606bc44d8d931045002600e951f008e021c030808d049a56ccaad8b19010242f4879866700120ecc46589bf022e436c2478491108615ec14682cb0cf60d1c86686c528020462004c01d011a07dc023801d010e0184a8f8081217a43cc3338395023a43b4018808d049a2c64004805d1d7e242c202914c80bb2c64023801d010e0184a8f8081217a0e5406490f3011a00c4333811d049a22a42bd816f00ba016c2138005017a1604557812321e1017600e8047010e018458c906d0a4e076c281951f217a199c6fc803100ba0144046822300de4f8404b82e52b7e019c05e8f750c8615bc3a787511012154c450811f0df24f3c0eb8adb13663404400814f0bf2130a08fcac5198207b46674097a7c2040c12f809726ae4f3c3e48c7b158a074c24c40c9808e007404380612a3e020485e90f30cce00c402e8b1900de1b9c2df8305022e04740818095012e03849e78419158a1f2438e8386812b0074046951f008e021c02e8b190dce0c140fb80310bae3afc48586db0191020600e951f072a0074a8f8047010e023458c8095049a26fc1e490bb00c20934111972b0792439c281906b0cc2432c36286b3010242b41658e1f2ece064c26b8823104e1d3c3918fa702660c342488cca812b0f2400e951f0062011c043808d163242ec8738667023a0026126805d00c242ec00e972b0012007ca52914d136e1f7c0334009a1ce140c85d866720d6007404a82ff215a040c84a80090102208c2ce946521ca043cb964095a1961acc66b8aeb1a2230f437c978f012a0adc64b411d808e0074043806100ba0234126951f1632278c50f82ff00ce0adc3ef8a3120e1045e00e951f0729043603593f70525042e03594448213567c04c410780d600743ea4031885a0234000803100d617d491f9740806300c4083842d011a0004aad842900d617d421c8a19002648fcb408857001a03a408484cd0c7e039c0978e1e821318241f4863101cd00c6216808d0002556c2148395000a01ac0238b19288a17d401888952d025d040098d6b10ae2e3c75f410780d610b404680012ab610a41ca8107008e2c64a2285f50062233444a85cb03a23afcba04107885a0234000843905c503e624995bf0209036e03585b8817f000497c406b885202fc21680c3039e376c061842d021e17cc03580852e82387c8a6972b00260642067c579019746ac1e79162817f01ac0d440bd800a556c9ee406b810a10a475c806b05d9027e000825880d710a44d38005010a16c404f85cf017a0bb403588a70df502f604f85cf0b6200140428061001600042a086fb113e229c4318492813f10b400280851d720bb4ab88061001639bc44f93e50a8205e437695290a7638bc1ca86bf14aa11f404f925b0209029eadf844b313d024e47b80e680db05fcab6402b801e2142014d6a50bc9007606780bd0052123c00e80cb00da0e4c215802b085a02fc2dc9719003e029c07c8e9101b6197404940db81b616e207cc42d0b72122c00f94d90a76120c23e8217020a1dd492d40bf8052007405e80cb00da00ac2168ab910ae1214241842503920e5c0e54029803a02f4036802b00522ae41338856805300a400e80bd019601b41c9842b005610b42dc94d92e32007c1df80bf0926060c06dc77514aa138478f97450d2e20cc4d840bf817a10ac21694d9019e16e406597190fd625ac029409396520ba2014c01d019e01b4215842d0052099c1df94d91f0500a601580cf017a00a200ec0bd019e10ac0158093091e124407380f9017e036c0148eb923d2007412b82d7082103e6049802b0856033c05e848f01960e4c64c9358817f10ac1c980cb017a024c24780bf001a1be40ea830d01f2320ca0594d31882251463f83b13152589c07187c30f9215242a3839d0fba1dbc3cb859d2afa11dc93c838f0bfe48e207cc42b017a033c0158c98817f003421680f9196e0d8c62b8cdf19de075418680e3029e32143478f2f0f1a22e467a4093801a0e4c2168107012605f465b40938726041c75f800d019e032c215842d0126) (ReplayFast.packedGroup 6 0x347f48317091e2e940af81ed1751028e04b801300d6215a04bc429012e0574051801b002a559402840a3812e0004b4083f10b121de4122810a813f4af404f4097812e00541764097802a000404b801300d661041ca96cf11ee2a0a04fc17d1da5025e04b806b0026465a04bc4290b59025606e8100802b000400540138002002c009815d002900c697d9034802b004c2148031012a009c4e0819f1c624294a018221002a2c3c1c98001017601ac10b8739043206244ce926a812b004c2148015161e0004a0383930662085c06980cf1d963ae41e0917f15e100c61108001031e0432009c06700263b4c0358013218e42ec00080370806430a000c03101b2000404a8c9d04a902560618031817e00c2049c0e301264e341d78979013d00c60008051085201ac04b894b129223dc018811f012a038c141828901260ebc04fd6e30012427a018c00108520144035894b0b7e037c055803105060a643b681b9001900c605180312842014a018c0df000201442df98ad0d6e0c240fd8031013d02ae03c800c81470004028806b183a05dca854097812e0004028842900d6252447b8bdb18a204a4b0080e1001a004c03c8387315a1c5c0298729279a4ffc620409780020144214806b129223dc5ed8c5b0252007cb0040938b924d5cbaa829880e33f34925841108c201c40fc4059853a024a029c00d012e010c5ca81d300a604bc65c8005018232dc59e95ab189203c404b8053196a07b465881d3018232dc0218b95025e32e40028b3d2b5631242ed80f50a9e002c03b80a3092204ec02c80e68147025c0298cb503da32c40e980c1196e010c5ca812f1972001459e95ab1892408402180c1012e014c65a81ed1962074c65b8b95025e32e40028b3d2b5631242ed93d903f614d4429891d0156028c0a6865324a2466a0a6c053196a053c021809718e62d6c32581508147010c04b8b9500ee002c0298cb503da32c406081d3196e04bc65c8005167a56ac62493d903f6176c0a7814d014631cc5ad8151ab6e174a051c6532f5e124419180e7040e028a0a6c64309c24a3c248849d1dea039a097c09700a632d40f68cb100862e547c78429196d010e0068043197204bc65b8097038e02040a880ae825f0034060c053196a025c21481ed1961010e04b80051976014c65a800d03da32c42148cb7008603046244043812e014c65a800d03da32c42ed812f1b8a40840a686e10922081c0219302829b025c0298cb5001a07b4658812f1b8a176c07a8429196e001465d8c010b3a036c24884f706d6039c09d8d510306496a097c09700a632d400681ed1165030606f83870e36207c9028c0080a7123c029816501d20b84097815b0cba025c0068079018210a405f8cb102d63122060c18d00a700340298cb7091e32e47f4814c80a7123c04b8165172a002c0358cb90b8e15440068fe900f603841c38053054e1c5c41c87290eae19bca08823b2b5e07a40604165891e05940b8818d996e32e4006812f012e071c05783091e1905c60b28097001a074c097815b0cba02fc2148c49196201e40b5c5c924f61c5493481d903f60c8418241659fd22e540068cb90916039c00f8cbb012e15440298839031905360578096825f123c04b812f001a01e40e9801f197631cc65c86ef05de05a2097c48b01ce03a404b816b1892037c639800d029a04bc0b2416b82d602fc65b8c73012e123c11f8cb882d731cc5ad816b091e0cc20b5c00d029a025c0e9820d02d61c9c3be848f001632e41ef941d196e07ec17640af8a961bd4029882110725e62029c71d0e5e0e1c0db93ee800b05c40298635000a1b12029c0af0c6a014c0b8c635010a1b22057d6e70cf2138434a869702e224c4057801f0c6a002c2488303037a09bc76a406d8ef201b206bc5df01ad091e035899e847b01ac9a2422f810a098a116c06b12ed089e0358d98844301ac97c40bf80d602fa10dc06b27ed08660698b78842f0a3c0af416583a605920f7d87f03dd084e2638382842301ac622420f85020992106c35f012d01d62858074829311b42244045808a0522027c28b009d060607889a081e703cc0c04205a8523012101c44b1f7504d674f81351fa10186030816e83fb498481590e71dae189ca3381f083ef094c004825881f7003407d809483eb009c0f241eb853a039a0cbc59f010d00fe16e8351007d042600f8066803b007408440c1803a0302002c005032d079600e860283bb007417c410f803a043a0edc01d03e9052600e814883b30074aa541d1803a08b20e7c01d067d0736002887c839300741de41c7803a13a2055c0050155059e0028166837f00744db41bd803a071a0dac01d03b901fe00e807e8363001422641af800a26aa0d5c01d29fd027600e809c8353007437241a7800a50b20cec01d2b65066e0028c7483230074a5a418f803a242a0c4c01d13f9023e00e808e806f007401b4185803a567a0c1c01d29e90606002890082ff0074aaf417d803a611a0bdc005116105e600288a282ef00144484173803a556a0b7c01d27c905b6002882a82bf00745004155803a286a0a3c01d1441051600e89e08283007450a413d803a2842099c01d145104a600e8a22824f00744f64125803a2812091c01d1499048600e8a36823f007451e411d803a28b208cc01d148d045e00e8a0e81f3007452840d5803a)))) (q (q (ReplayFast.packedGroup 6 0x1760048e88805700ac1ca403780ba018c042801f00ce376ca758581047a00dc02382e280c7007c033822d1bb5017602e81070a3610ec11382d70715017608380850d4a0174bb380631f9a42ec86490c31ec2132c3f9921c80c70174bb3801f010a0e5403f8591001a03a4029808101ce0c5c186831b06ca124464380bb00be571c0ba8c5880bb041c042810f00ba52dc2c194e92e3901760878085072a1f645b8822f0421015600f83930272017403180f900aa335c37c8079024e015407c807906120c5c18680bb192e026c68295c718d21714bc986b7015f150c0fd81f6813703e403c81d303da49ec68787151e1a56fc934843718d1018e02e81390726007c04d8057011a27341ef8c4f18fa02bc18480631e1a571c0dd81ed19a1026e00f805d063604e408681d50722585c04d412783aa1cc204dc01f00ba267404d405d8102007c02e812707262b1c0eb813915d61be4006813b00c60c3c55995c71546171406f8357152904ee00f805d024e0e4c56381390d3e2baa091c079024504e600f813901b6005209cc1390276007c02e8a950b3e003209dc01f00f2026c0cb8146827304e409d813f029a3b4c0a7848f1dbe3b5c0a4846108a60a120a7c4910726007c665830d1926194c0a78015045e08920a7c01f092203ba0a6c32d027105267728ed708be3b7a09fc139065a12441c9801f002e04fc05b8ccb02461be4bc78c9300a2274209dc1390922007c572813b065a04fe00b848f00121244bb38115053904ee00f849115ca00341d38ed6827304e4248801f0016036c00a80ef01c604ec76f813f1dae118422f8e9f05ae3b9209fc93f1d62001c772801d2ecd04ee03d81ce8273007c042801501c6002c247815d242e08aa09bce9f1d623b7c1278edc8263122c0d08000825f166c00a40f781ee0482000c001080102a600080a8816f000405b4121800204c2077c00101dd047e00081da823700040ac411780020fd2089c00103910436000829e821700040e141038002214a07ac00116790396000814881c700043e040dd800260ea062c0010189036600082a881ab00042a640c98002040a060c0012ac502fe000856a817b000409040ab8002334a051c001196d026e00080d4813300040644097800202f2049c001158502460008ccc81030004040406b8002315a02fc00119e501760008ae880af000466a405580023442024cee50d5e3b7a022c0012b2101060009566807b064c107403985163a2201bc93f04b6034cac94033810a00cc0fa95b500c2021400a914d0512000401b801f010a0b1c0f4800b05aa229424d81e7039100de04280370072011201bc2d5006e0184ada90f322160f248734037810a00ce0fa8027803a009c00a8033006e36d409f80011dca00f411182312ace432201ec00103d2243cad38149053900de16a81e9000e24fc01388f7006e3b5c1f596e301a23b742298ede806f00540f48007127e00dc19383cf2dc6034487e8453220500de00a94fb0e8a00dc86e83e721c100de00390e321761d3c1e690db308241ac16780551eea0b9c85640339ee6001ca644027802a0a24a6481e9000e477400ec015004e3b5c01990e10d5e007486e867323fd007601b801d11ed00de00a802721c21abc76b803303d2142402f9081006e3d949ad9235265e1d143a384db09be15cc2b886fd101a30fc3de86f51be616b4a50840d21b60f3402b8295076d00de024817e804f00e401388f701ce000430c845f053a564c0a4938a804f07a402080150a121864024802708be04dc0f98747101a2294100818521e9009e00081e9008200e400a80b7004e00f408d8036807b0cd438186af08061e7c2fb87f52592079424a818b0991009e0f48041002a009c38182910bf60a1c8684027802a43ec76f8037004e167449190c2807307a4228846d007200f402081ab00b900de01b837280bb07a400a850911ee0eb41b9879f0512050c40995411ed500f60f480150a12186476b90e121be00cc35785fb03fa189c85d88290e9a0244013935a807311b422880150016088c01e90e121be1abca82803903563d9201ec9110a0e23da00ac001007a3b8c035803d1dc6005403090f107924392013c02700920274a1191d4807b4394000806f002a00d41e796c52212001c0a4910d21fe143c22c85fb007a23dc1d6879f1026017481a94ed060d017601a8007221a143c1d687a30e9a07c40ae90c6807b0004003910d002a052487f845900de027481a9105006e01743d1874d03e2431c26c9566806f007404c40158002000c00a90e5006e4424003800f22f640d4b6285330d06559c10f8223122231bc04c40378006039200ac001218e000c7718fdb21ca5b140729109002a40d409c90ff0d1a026c23e81dd04a2108420084ae802b00047ed90c7000603948848007221a5b144af853321ca3b8c0b180150a32214c4898921130e044c85a830b21fd000e00080030016088c7ed9109001240d401e94b902e64424872803701320f2481f90f080d7000c88440518002000a01bd0e51fb6487488680072212115c48a401d8092061200ac8f700960072009ca7f00f2045a000c0150002057401b40018002327411540018436042c0358001012e004c42b85df16d210a402897f912922e945bd894b0506024a01bc015014600042148395015600dc76940ab80a6) (q (ReplayFast.packedGroup 6 0x1be49bf83690b32164c25e87950f1e39a492f87370e36209436a85c1016602d400f81010d7606cc30d80430331009611581fb00ad006e005801916fe04845bd801381a6166c00a80d92b250046008800f0022027400480250026006c16b95932e3a36d4a648667226a0064359819500aa2d7a00dc0110012004c00d4011802600bc02380108037123c00d4011802600bc49f825b004a5b8c07b848f002100be009802f00660f82017c0330026018484f4025802600940048047006640ca012c013220600ac01290330066096c49f80d3005e438c99996e308a6034487e402fa21656948714025801e0b5c00990c52206438c04e8f6f080a442c22f833b0f461e7c3ce8713102620340178015004a039a017cee1013a3dbc01780191e1644d4a789086804b004c8818e0b00561144236847121fa442c55385fb0c3e1ef42b985710105007687184071edd004e3ec801d013a23dc0268103000e02049ec8013004a123c248804f00b1009647b802b023d004e00c8045072a03d4029800d0a32040c095841d083e0ab4370858900da072c0a580c70596004c0d38966803b05740288019000e2294015801d01ca04c40f0401d800e569c00e912e8027123c24880110026006401280070056091c08a82f080630d4c1024025800e123c0088013005650a400c81030596627c12388a529c1006e00896e280271a0c0078b8b00663aca008c0191b8a0184008868304560b54042800f065a00cc01880131d6100460308dc50056124400c805b0022006ca83806900ca0ecc0d89403274e3934192841b004a376c0f5402585ae09440128b6280b701846e2802b285251bc1e2805b03ee138c27682cf034e24ccb8e405ba8de26fc462405786326042011c07b00fa008a027c19b2df5012e0a38a9500ee2dda021c12d0e8100ee01d802b008601ec0a040438076010c2a7804f0096014c1d3801913e60364248810b0029013e00580c5017e3b82025c00b008600ec0298f0f0a9e0f5c3d887af0e3a20640258043003200ec04680fd08125d22025c59b2e91010e00c803b017a015c03d80a3008602dc1d384b900163c3a021c491012602f408b803b00f6006402b80ab01aa0314377920f0916024201dc02b16cd00e6a7181a4804f006406d402380560512010c5c50eda207c30080af0bd1007e03980948033007c01086c90c761b1c349802300325084002803b0096124c040801f00ce0084364863b0d8e05b49cb925d0772001c32c881d00b5008e00c800500761412010c023003e019c00c9421000a00ec010802700560224a2595f10321009e074804306ca5ff2010c07f010a008401c80e906ca010a011c01f000a00ec011950707fe05bc89a4023803e00ec8298067036a3d8a00cc01f003200ac044802700ce013c01183a50d2e61f496a4027803200ec00f925d0d8e4e5c59b80670d9200ac0448005017e0e9415d800b11c60b3c013913503fe06547a540198726006402786c90c5e18ec9cd81af0d8e1a4c92e8005003e00ac10988a7103a0854962806700b700ac04486c9074a0b540b796ce809f001405f801f010a019c0058395005602241d2948b127e2d9c5b2835b2269006600f8697272e1b14033851b0c5e00ac2638089074a61fc16781c127fa4ab400c404b80ce041417480c91d7e42540df84bb2bb500ee31e801f00ce00ec92084910916020401588f72336047a01cc0530072046cb0b8c1a80771244015811b010a0e5406b801f01121644033848b010200ec08f802105424e040c8403b8302466c0c381ee807334e4b5b805e806b046c015c02b01b600d401d91d50142555c01c8007006a005489a828707c100e601d8067006a00e4228801500aa00c42d0859d001a013c04b4039809600e4452805480970054015804b01dd013e00a828721962444111807700b5012e01a84c5002a4dbc14392fe807700d44284039806a214404791d4806b00d401c8015013a00ea01cc0350a3a0b5c1084037860e5b3a01ac063006a012c033818f02f2068a01ac03500ba00540048106806b00d400a9463060e50ac01c83cb1ece0a2c8664035806a1a041ca8851001200d400a9197059a1a048d2851f0c6a001c01b98430022013c115989f02421674119404f8c5a001c21f8b1101e500de01a9197000e1a0412c8037014a02b402781cd0181013e8cb803501e614fc2138080806f5b6c134403580562144004801510a200d4a15803905960f2c01b95a7026a43340278f66806f005442880350072003c8d282cb00de1234bb38037016e078c091406fa32e03c41144035802a026c428942b0cc2005403788f728c600d422f80f8806b142408688270f4221541d680351d110436284810e80df1424330806f021a1e7c409810fa8ca135c35790b0821b215402ec009299100ee2c8885128560b5c01d8f731eda0b2c7af85fd0e0600d402e403b8b22214416b88a52856142c47b828b00764364869845f09a61e7c40982cb282642aa07ccf6d0516434a037c09b01f201bc004803980723b52037c5912856026c22c976708a201bc07c804d020e3d8c7b586b100aa5a42083c28b226903e62c8935b08be050a04dcf7305164362031c02b01b500de572859d016d00ae01b810910a200dc15d800f006e04248cb802b25560872015c0370056007c34b939b13b20e948d2966d05d1) (ReplayFast.packedGroup 5 0x7600a801f003a000c0f480110496001c11a918300460444aae80752a5d008e001849e803f003400a801901c5005e0118012801b004400681e90006007419982de801b021400a8011044607a4001803f2daa007c00b8025006a0424196800706423b540148619001a0fe40018f210102106c067400d86420cb41948309001a03d4029812703aa04740b48118802f007c11181e9000600fcb6a8321065a0ca41848025006a1864003803321aa0424014802f002e222a017c003005e111201ac01d049500ce1e78024805f0034029816100f235ec08c4017802e032a014c2870e8e203420186b512e600340438c8907be33da012c01d004a001c1254025a19600748568fd1004a438401e9080804b3f4400190e104ea4374a5096e2803f07a404282c4803b007400f82230051007e00181e9004a24fa00ec01d02ba007c00ec01303d2000c12d82c9010a148400e8255041654e401782bf27a65b8c135953e805f07a4001825b05920b1c0428329003a54e4a4880151b6a44d400c81370d6206a2013c1a50ca6059c7f2401d803a009c014c00300825b8c93a801a804f009c00181e913525b8a013c15d003900960038024803b004401381e9003a0b8a013c00303d2096c00fc00703d2009200ec00303d2004c49f885d2639005e20d80808007004400b8b59002600ac08d82431716079c0428003010200649ec81130b36047a00bcb5900a207a400c80db0186004c0ce802b072a005c00e8903212a5aac00f401d8056046c06d8015023e02a400e4017802e0b8a00fcebf16b242ec0388910803708ac009c3930076007c09086f9003600a400c80270242002c009802b1505009e02a8026805301e40934027803e006c01d81d50032048401493230f2a00bc5818027175d00be01d801b03aa00a4017802b16d100be09080d3019900a600c8236804f034c473401f803e1244092815f01a6260a00fc01b007602ec18d81d50242585cb5b401b8056299a002c029000a50a4015811b00362f82002c02f0052006400f8133000a26746344005803e0014019401f806a00ac013812f17b5006e09e801f00360f7c9e68bd4806700ac5f1402f80562f62014c02b1501007e1118393003d009600882e2803f006c01d8033003e0154012806b001a0c5c0ef40258016006c019807b003200bc76b801508063b7a00fc02b0236006c01980190076075c2a780431252316c49580e926fe0da43c880290eae007c0758491003600cc03d803b017e009462c4043803600cc03d8019007600bc00a859b164202e419c8317154500ce094809900360064099859b002a00be06c82390359007e2a7807b03ae))) (q (ReplayFast.packedGroup 4 0x1c006c0110056007c92580090922010476940058056001400190950322001c008811b2ece512c245800d008e022c0e897730b8603844648a8e801b001401580030a86001c008811b03225d9ca2580dd0032055c84a80d7009a512401080df03f6208438d81530f2e03fc1c393df01622a1c12492e32ec500160018007002200ac248800d000a00b2006c4910006001c24780190022150c015800d04820074016d76700610076015811b313e029c15b925b17f230bc6028155005a168a006c02b023600340178c0502aa2a340b197928007013c0fb8003006600d402280110056425401c8491091e00c402180510c6e13dc079817b003a5dc40e081c5007a00fc12d82cd1d85014649b80090019000e001804f803e0024b8e400383ee07ec026848f1b8a5b8c0048002809b00ac08d80d70322008406f871b05360e1c549404182aa01e454640058082001201fc02b001200fc0184027802e002c011401b83ee006a002c027000900e601c80048007000c84f4047ab8e0012022c9030009010e078800480835844002403f80064b4a01ec0ed000900d610480048067082c002402f80063eda014c0032061009600190288047000c758401f8006409a00ed1fb00090036001820305bd000e006801d0032036400e800d03d20214001893f0025) (q (ReplayFast.packedGroup 2 0x5fa40048019007600ac1238015002600340be9767062e012457240118006009a005cb8b0046012c2cd80fa800b0014005800f0046000c00b400b800a000c015809f003600142479216800b002c001c00306420cb40428015001e00ac00c811300521ad4012400380060014008801f001200da008c0050006) (ReplayFast.packedGroup 1 0x3930006001405f8001001e000c0428015003200ac005811a8003001400180bf000600140088001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36097 : (runProg 6 (evenMask 217) (s36097,get4 s36097 0) p36097).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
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
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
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
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6365 := (m.poolC false [23, 34] [30] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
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
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h76 h86 h88 h90 h94 h98 h100 h102 h104 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u48 := (R u112 Z2454 112)
  have u110 := (R u112 (R u108 (R u104 Z2491 104) 108) 112)
  have u128 := (R u112 (R u108 (R u104 Z2497 104) 108) 112)
  have u80 := (R u112 (R u108 (R u104 Z2498 104) 108) 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s36097 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3767,Z7139,(R u1 Z4 1)⟩,⟨Z935,(R Z4775 u102 102),Z935,Z935⟩,⟨Z1934,(R (R Z5364 u86 86) u102 102),Z1934,Z1934⟩,⟨(R u49 Z2927 49),(R (R Z6371 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z173,Z4026,(R (R (R Z7401 u24 24) u88 88) u98 98),Z173⟩,⟨Z1085,(R (R Z4937 u76 76) u86 86),Z1085,Z1085⟩,⟨(R u108 Z2219 108),(R Z5618 u102 102),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u108 Z3113 108),Z6710,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4270 u86 86),(R (R Z7556 u24 24) u88 88),(R (R Z378 u24 24) u40 40)⟩,⟨Z1389,Z5071,Z1389,Z1389⟩,⟨(R u49 Z2542 49),Z5826,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3323,(R (R Z6835 u94 94) u110 110),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z657 79),Z4526,(R (R Z7737 u98 98) u110 110),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5236,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2732 113),Z6110,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3578,Z6979,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3832,(R Z7198 u110 110),(R u65 Z27 65)⟩,⟨Z969,(R Z4798 u86 86),Z969,Z969⟩,⟨(R u104 Z2009 104),(R Z5392 u86 86),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z2987 u26 26),Z6439,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4092 u76 76),Z7459,(R u65 Z226 65)⟩,⟨Z1171,(R Z4964 u76 76),Z1171,Z1171⟩,⟨Z2341,Z5661,Z2341,Z2341⟩,⟨(R u127 Z3166 127),Z6735,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4320,Z7603,(R u65 Z447 65)⟩,⟨(R u90 Z1422 90),Z5101,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R Z2593 u98 98),Z5963,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3417,(R Z6859 u110 110),Z3417,Z3417⟩⟩,⟨⟨(R (R Z719 u80 80) u110 110),(R Z4604 u102 102),(R Z7772 u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5266,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2773,Z6162,Z2773,Z2773⟩,⟨Z3639,Z7006,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3874,(R Z7251 u98 98),(R u1 Z45 1)⟩,⟨Z1000,(R Z4870 u102 102),Z1000,Z1000⟩,⟨Z2109,(R Z5434 u102 102),Z2109,Z2109⟩,⟨Z3012,(R Z6539 u98 98),Z3012,Z3012⟩⟩,⟨⟨Z269,(R Z4156 u102 102),(R (R Z7506 u24 24) u88 88),Z269⟩,⟨Z1280,(R Z5005 u76 76),Z1280,Z1280⟩,⟨(R Z2369 u48 48),Z5730,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R (R Z3224 u110 110) u128 128),(R (R Z6779 u24 24) u88 88),(R (R Z3224 u110 110) u128 128),(R (R Z3224 u110 110) u128 128)⟩⟩,⟨⟨(R u90 Z502 90),Z4426,(R Z7651 u98 98),(R u90 Z502 90)⟩,⟨Z1469,Z5146,Z1469,Z1469⟩,⟨Z2645,Z6019,Z2645,Z2645⟩,⟨Z3465,Z6889,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z748 79),Z4672,Z7815,(R u79 Z748 79)⟩,⟨(R Z1813 u100 100),Z5296,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u63 Z2811 63),Z6222,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3682,(R (R Z7054 u24 24) u88 88),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3976 u76 76),(R Z7296 u94 94),(R u65 Z118 65)⟩,⟨Z1026,(R Z4914 u76 76),Z1026,Z1026⟩,⟨Z2154,Z5488,Z2154,Z2154⟩,⟨Z3071,(R Z6615 u110 110),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z309 15),Z4212,(R (R (R (R Z7527 u24 24) u88 88) u98 98) u110 110),(R u15 Z309 15)⟩,⟨(R (R u90 Z1339 90) u94 94),(R Z5039 u76 76),(R (R u90 Z1339 90) u94 94),(R (R u90 Z1339 90) u94 94)⟩,⟨(R u49 Z2524 49),(R Z5794 u102 102),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3253 127),(R (R Z6803 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z576,(R Z4480 u102 102),(R Z7699 u94 94),Z576⟩,⟨Z1509,(R Z5193 u86 86),Z1509,Z1509⟩,⟨Z2691,(R Z6063 u98 98),Z2691,Z2691⟩,⟨Z3528,(R (R Z6947 u24 24) u88 88),Z3528,Z3528⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z4735 u76 76) u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1892,(R Z5325 u86 86),Z1892,Z1892⟩,⟨(R Z2880 u40 40),Z6326,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3722,(R Z7103 u110 110),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3793,Z7146,(R u1 Z9 1)⟩,⟨Z949,Z4779,Z949,Z949⟩,⟨Z1944,(R Z5368 u86 86),Z1944,Z1944⟩,⟨(R u113 Z2946 113),(R (R (R Z6387 u24 24) u88 88) u110 110),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z190 u100 100),Z4040,(R (R Z7409 u24 24) u88 88),(R Z190 u100 100)⟩,⟨Z1095,(R (R (R Z4943 u76 76) u86 86) u102 102),Z1095,Z1095⟩,⟨(R Z2241 u111 111),(R Z5624 u102 102),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u63 Z3127 63),(R (R Z6717 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4282 u86 86),(R (R Z7564 u24 24) u88 88),(R u104 Z386 104)⟩,⟨Z1394,(R Z5076 u86 86),Z1394,Z1394⟩,⟨(R u49 Z2546 49),Z5844,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3328,(R Z6839 u98 98),Z3328,Z3328⟩⟩,⟨⟨Z669,Z4534,(R Z7745 u98 98),Z669⟩,⟨(R Z1627 u24 24),Z5245,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2743 113),(R Z6127 u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3602,(R (R Z6988 u94 94) u110 110),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3849,(R (R (R Z7204 u24 24) u88 88) u94 94),(R u65 Z32 65)⟩,⟨Z974,Z4812,Z974,Z974⟩,⟨(R u112 (R u104 Z2064 104) 112),(R Z5398 u86 86),(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,⟨(R Z2991 u26 26),Z6470,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4104 u76 76),(R (R Z7489 u24 24) u88 88),(R u65 Z237 65)⟩,⟨(R Z1179 u88 88),(R (R Z4982 u76 76) u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R Z2345 u110 110) u111 111),Z5690,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3186,Z6742,Z3186,Z3186⟩⟩,⟨⟨Z455,(R Z4333 u102 102),Z7621,Z455⟩,⟨(R u90 Z1431 90),Z5120,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u49 Z2607 49),(R (R Z5975 u24 24) u88 88),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3434,Z6871,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z726 15),(R Z4620 u102 102),Z7785,(R u15 Z726 15)⟩,⟨(R u36 Z1724 36),(R Z5279 u102 102),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2777,(R (R Z6178 u24 24) u88 88),Z2777,Z2777⟩,⟨Z3645,Z7014,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3878,(R Z7256 u98 98),(R u65 Z66 65)⟩,⟨Z1010,(R Z4875 u102 102),Z1010,Z1010⟩,⟨Z2131,(R Z5455 u102 102),Z2131,Z2131⟩,⟨(R u63 Z3036 63),(R (R Z6555 u98 98) u110 110),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z273,Z4172,(R (R Z7511 u24 24) u88 88),Z273⟩,⟨(R u90 Z1318 90),(R (R Z5021 u76 76) u102 102),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2373,Z5736,Z2373,Z2373⟩,⟨(R (R (R Z3229 u94 94) u110 110) u128 128),Z6785,(R (R (R Z3229 u94 94) u110 110) u128 128),(R (R (R Z3229 u94 94) u110 110) u128 128)⟩⟩,⟨⟨(R Z507 u76 76),Z4440,Z7665,(R Z507 u76 76)⟩,⟨Z1491,(R Z5159 u102 102),Z1491,Z1491⟩,⟨(R u36 Z2659 36),Z6031,(R u36 Z2659 36),(R u36 Z2659 36)⟩,⟨Z3493,Z6902,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z754 79),Z4690,(R Z7839 u110 110),(R u79 Z754 79)⟩,⟨(R u36 Z1821 36),Z5302,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u63 Z2826 63),(R (R Z6238 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3688,Z7079,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3986 u86 86),(R (R (R Z7309 u24 24) u88 88) u94 94),(R u65 Z129 65)⟩,⟨Z1063,(R Z4922 u76 76),Z1063,Z1063⟩,⟨(R Z2162 u44 44),Z5508,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z3092 u44 44),(R Z6658 u110 110),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z334 79),Z4232,(R (R Z7531 u24 24) u88 88),(R u79 Z334 79)⟩,⟨Z1355,(R Z5055 u76 76),Z1355,Z1355⟩,⟨(R u113 Z2528 113),(R Z5799 u102 102),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3259 127),(R Z6808 u98 98),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4490,(R Z7704 u94 94),(R Z589 u44 44)⟩,⟨Z1516,(R (R Z5199 u86 86) u102 102),Z1516,Z1516⟩,⟨(R Z2697 u100 100),Z6071,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3539,(R (R Z6951 u24 24) u88 88),Z3539,Z3539⟩⟩,⟨⟨Z864,(R Z4744 u76 76),Z864,Z864⟩,⟨Z1897,(R (R Z5343 u86 86) u102 102),Z1897,Z1897⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6350 u24 24) u88 88),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3737,Z7112,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3817,(R Z7167 u110 110),(R u65 Z19 65)⟩,⟨Z953,(R Z4784 u86 86),Z953,Z953⟩,⟨Z1990,(R (R Z5382 u86 86) u102 102),Z1990,Z1990⟩,⟨(R u113 Z2955 113),(R (R Z6394 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z194,(R Z4056 u76 76),(R (R Z7440 u94 94) u110 110),Z194⟩,⟨Z1141,(R (R Z4949 u76 76) u86 86),Z1141,Z1141⟩,⟨(R u112 (R u108 Z2280 108) 112),Z5636,(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,⟨(R u127 Z3151 127),Z6722,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4292 u86 86),(R (R Z7584 u94 94) u110 110),(R u1 Z414 1)⟩,⟨Z1402,(R Z5081 u86 86),Z1402,Z1402⟩,⟨(R u49 Z2550 49),Z5872,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3378,(R Z6845 u98 98),Z3378,Z3378⟩⟩,⟨⟨Z689,Z4546,(R Z7757 u98 98),Z689⟩,⟨(R Z1631 u24 24),Z5255,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2753,Z6135,Z2753,Z2753⟩,⟨Z3616,(R Z6995 u98 98),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3860,(R (R (R Z7211 u24 24) u88 88) u110 110),(R u1 Z37 1)⟩,⟨Z984,Z4838,Z984,Z984⟩,⟨Z2083,(R Z5405 u86 86),Z2083,Z2083⟩,⟨(R u90 Z3001 90),(R (R Z6495 u94 94) u98 98),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z247,(R Z4120 u76 76),(R (R (R Z7497 u24 24) u88 88) u110 110),Z247⟩,⟨(R Z1256 u26 26),(R Z4989 u76 76),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2355,(R Z5717 u102 102),Z2355,Z2355⟩,⟨Z3195,(R (R Z6750 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R Z480 u26 26),Z4344,Z7630,(R Z480 u26 26)⟩,⟨(R Z1445 u76 76),Z5131,(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u113 Z2622 113),(R Z5986 u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3451,(R Z6879 u110 110),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z731 15),Z4640,Z7794,(R u15 Z731 15)⟩,⟨(R u36 Z1770 36),Z5285,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2790,(R Z6194 u98 98),Z2790,Z2790⟩,⟨Z3660,(R Z7033 u110 110),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z88,Z3882,Z7270,Z88⟩,⟨(R Z1017 u88 88),Z4903,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2136,(R Z5473 u102 102),Z2136,Z2136⟩,⟨(R u127 Z3050 127),(R Z6566 u98 98),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z295 u102 102),Z4188,(R (R (R Z7516 u24 24) u88 88) u94 94),(R Z295 u102 102)⟩,⟨(R u90 Z1328 90),(R (R Z5026 u76 76) u102 102),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5742,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3235 63),(R (R Z6793 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4458,(R Z7684 u110 110),(R u15 Z531 15)⟩,⟨(R Z1495 u94 94),(R Z5164 u102 102),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u36 Z2667 36),Z6042,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3500,Z6909,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z761 15),Z4706,(R Z7851 u110 110),(R u15 Z761 15)⟩,⟨(R (R (R u36 Z1839 36) u40 40) u44 44),Z5311,(R (R (R u36 Z1839 36) u40 40) u44 44),(R (R (R u36 Z1839 36) u40 40) u44 44)⟩,⟨(R u127 Z2841 127),Z6283,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3703,(R (R (R Z7085 u24 24) u88 88) u98 98),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z146,Z4000,(R (R Z7319 u24 24) u88 88),Z146⟩,⟨(R Z1071 u86 86),(R (R Z4928 u76 76) u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u108 Z2178 108),Z5596,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z3096 u44 44),Z6667,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z343 79),Z4248,(R (R Z7537 u24 24) u88 88),(R u79 Z343 79)⟩,⟨Z1369,Z5061,Z1369,Z1369⟩,⟨(R u113 Z2532 113),(R Z5805 u102 102),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3266 63),(R Z6819 u98 98),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4502,(R Z7720 u94 94),(R u15 Z621 15)⟩,⟨(R Z1526 u26 26),(R Z5203 u86 86),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u49 Z2701 49),(R Z6087 u110 110),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3553,(R (R Z6957 u24 24) u88 88),Z3553,Z3553⟩⟩,⟨⟨(R Z888 u26 26),(R Z4752 u86 86),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1920 u102 102),(R Z5351 u86 86),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u104 Z2891 104),(R (R (R Z6359 u24 24) u88 88) u94 94),(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3742,(R Z7119 u94 94),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3828,Z7171,(R u65 Z23 65)⟩,⟨Z964,(R Z4791 u86 86),Z964,Z964⟩,⟨(R Z2002 u40 40),(R (R Z5387 u86 86) u102 102),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2965,(R Z6406 u94 94),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z211 1),(R Z4078 u76 76),(R (R Z7449 u98 98) u110 110),(R u1 Z211 1)⟩,⟨(R Z1153 u24 24),(R Z4954 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2318,(R Z5654 u102 102),Z2318,Z2318⟩,⟨(R u127 Z3162 127),Z6729,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4304 u86 86),(R (R Z7593 u98 98) u110 110),(R u65 Z437 65)⟩,⟨Z1412,(R Z5086 u86 86),Z1412,Z1412⟩,⟨(R u113 Z2571 113),Z5954,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3395,Z6850,Z3395,Z3395⟩⟩,⟨⟨Z694,(R Z4592 u102 102),(R Z7766 u98 98),Z694⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5261,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2764,(R Z6154 u110 110),Z2764,Z2764⟩,⟨Z3620,(R Z7000 u98 98),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3864,(R Z7245 u94 94),(R u1 Z41 1)⟩,⟨(R Z995 u24 24),Z4857,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2104,(R Z5415 u86 86),Z2104,Z2104⟩,⟨(R u90 Z3007 90),(R (R Z6519 u94 94) u110 110),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z262,Z4144,(R (R (R Z7501 u24 24) u88 88) u94 94),Z262⟩,⟨(R u90 Z1264 90),(R Z5000 u76 76),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2365,(R Z5723 u102 102),Z2365,Z2365⟩,⟨Z3199,Z6761,Z3199,Z3199⟩⟩,⟨⟨(R Z485 u26 26),Z4364,(R Z7646 u98 98),(R Z485 u26 26)⟩,⟨Z1454,(R Z5139 u102 102),Z1454,Z1454⟩,⟨(R u113 Z2633 113),Z6006,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3458,Z6883,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z737 15),Z4652,Z7806,(R u15 Z737 15)⟩,⟨Z1808,Z5291,Z1808,Z1808⟩,⟨(R (R Z2803 u86 86) u102 102),Z6202,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3666,(R Z7043 u98 98),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3911 u86 86),(R Z7289 u110 110),(R u1 Z104 1)⟩,⟨(R Z1021 u88 88),(R Z4909 u76 76),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2144,(R Z5479 u102 102),Z2144,Z2144⟩,⟨(R u127 Z3061 127),Z6591,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4204,(R (R (R Z7521 u24 24) u88 88) u94 94),(R (R Z299 u86 86) u102 102)⟩,⟨(R (R u90 Z1335 90) u94 94),(R Z5030 u76 76),(R (R u90 Z1335 90) u94 94),(R (R u90 Z1335 90) u94 94)⟩,⟨(R u49 Z2512 49),(R Z5789 u102 102),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u63 Z3241 63),(R (R Z6797 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4468,(R (R (R Z7693 u94 94) u98 98) u110 110),(R u79 Z556 79)⟩,⟨Z1502,Z5176,Z1502,Z1502⟩,⟨Z2682,Z6054,Z2682,Z2682⟩,⟨Z3517,(R (R Z6932 u24 24) u88 88),Z3517,Z3517⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4730,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1871,(R Z5316 u86 86),Z1871,Z1871⟩,⟨(R u127 Z2850 127),Z6302,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3716,(R (R Z7092 u24 24) u88 88),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4008,(R Z7360 u98 98),(R u36 Z159 36)⟩,⟨Z1081,(R Z4932 u76 76),Z1081,Z1081⟩,⟨(R Z2212 u44 44),Z5605,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3105 108),(R Z6694 u110 110),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z353,(R Z4256 u86 86),(R (R Z7544 u24 24) u88 88),Z353⟩,⟨Z1376,Z5066,Z1376,Z1376⟩,⟨(R u113 Z2536 113),Z5817,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3273 63),Z6828,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4518 u102 102),(R Z7730 u94 94),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5211,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2712 49),Z6098,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3560,(R Z6972 u98 98),Z3560,Z3560⟩⟩,⟨⟨(R Z913 u86 86),(R Z4768 u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1930,(R Z5356 u86 86),Z1930,Z1930⟩,⟨(R u49 Z2917 49),(R (R Z6365 u24 24) u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3749,(R Z7129 u98 98),Z3749,Z3749⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3771,(R Z7141 u110 110),(R u1 Z5 1)⟩,⟨Z940,Z4776,Z940,Z940⟩,⟨Z1941,(R Z5365 u86 86),Z1941,Z1941⟩,⟨(R u49 Z2932 49),(R (R Z6378 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z179,Z4028,(R (R Z7402 u24 24) u88 88),Z179⟩,⟨Z1086,(R (R Z4939 u76 76) u86 86),Z1086,Z1086⟩,⟨(R u108 Z2223 108),(R Z5619 u102 102),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 Z3117 108),Z6713,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4272 u86 86),(R (R (R Z7561 u24 24) u88 88) u110 110),(R (R Z379 u24 24) u40 40)⟩,⟨Z1390,Z5072,Z1390,Z1390⟩,⟨(R u49 Z2543 49),Z5827,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3324,(R Z6836 u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z658 79),Z4528,(R Z7739 u98 98),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5238 u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2733 113),(R (R Z6114 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3589,Z6980,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3842,Z7199,(R u65 Z28 65)⟩,⟨Z970,(R Z4804 u102 102),Z970,Z970⟩,⟨(R u104 Z2010 104),(R Z5394 u86 86),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z2988 u26 26),(R Z6451 u94 94),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4096 u76 76),Z7466,(R u65 Z227 65)⟩,⟨Z1174,(R Z4965 u76 76),Z1174,Z1174⟩,⟨(R (R Z2342 u110 110) u111 111),Z5662,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3175,(R Z6737 u94 94),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z449 65),Z4322,Z7610,(R u65 Z449 65)⟩,⟨(R u90 Z1424 90),Z5115,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2594,Z5967,Z2594,Z2594⟩,⟨Z3418,Z6860,Z3418,Z3418⟩⟩,⟨⟨(R (R (R Z720 u80 80) u94 94) u110 110),(R Z4612 u102 102),Z7773,(R (R (R Z720 u80 80) u94 94) u110 110)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5267,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2774,Z6163,Z2774,Z2774⟩,⟨Z3641,Z7007,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,(R (R Z7253 u98 98) u110 110),(R u65 Z62 65)⟩,⟨Z1004,(R Z4871 u102 102),Z1004,Z1004⟩,⟨Z2121,Z5436,Z2121,Z2121⟩,⟨Z3018,(R Z6546 u98 98),Z3018,Z3018⟩⟩,⟨⟨Z270,Z4160,(R (R (R Z7508 u24 24) u88 88) u110 110),Z270⟩,⟨Z1287,(R Z5009 u76 76),Z1287,Z1287⟩,⟨(R Z2370 u48 48),Z5731,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R (R Z3225 u94 94) u128 128),Z6780,(R (R Z3225 u94 94) u128 128),(R (R Z3225 u94 94) u128 128)⟩⟩,⟨⟨Z503,Z4428,(R Z7656 u110 110),Z503⟩,⟨Z1470,Z5147,Z1470,Z1470⟩,⟨Z2647,Z6023,Z2647,Z2647⟩,⟨Z3467,(R Z6891 u98 98),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z749 79),Z4676,Z7817,(R u79 Z749 79)⟩,⟨(R Z1814 u100 100),Z5297,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 Z2814 63),Z6223,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3683,(R (R Z7068 u24 24) u88 88),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3978,Z7305,(R u65 Z126 65)⟩,⟨Z1045,(R Z4919 u76 76),Z1045,Z1045⟩,⟨Z2155,Z5491,Z2155,Z2155⟩,⟨Z3075,Z6619,Z3075,Z3075⟩⟩,⟨⟨(R u15 Z320 15),(R Z4220 u102 102),(R (R (R Z7528 u24 24) u88 88) u98 98),(R u15 Z320 15)⟩,⟨(R (R u90 Z1340 90) u94 94),(R Z5040 u76 76),(R (R u90 Z1340 90) u94 94),(R (R u90 Z1340 90) u94 94)⟩,⟨(R u113 Z2525 113),(R Z5795 u102 102),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3254 127),(R (R Z6804 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z579,Z4482,(R (R Z7701 u94 94) u110 110),Z579⟩,⟨Z1510,(R Z5195 u86 86),Z1510,Z1510⟩,⟨(R Z2694 u100 100),Z6066,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3531,(R (R (R Z6948 u24 24) u88 88) u94 94),Z3531,Z3531⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4738 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1893,(R Z5326 u86 86),Z1893,Z1893⟩,⟨(R Z2881 u24 24),(R Z6334 u110 110),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3724,Z7104,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3810,(R Z7148 u110 110),(R u1 Z12 1)⟩,⟨Z950,Z4781,Z950,Z950⟩,⟨(R Z1948 u40 40),(R Z5370 u86 86),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2947 113),(R (R Z6389 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z4044,(R (R Z7410 u24 24) u88 88),(R (R Z191 u76 76) u100 100)⟩,⟨Z1096,(R (R Z4944 u76 76) u86 86),Z1096,Z1096⟩,⟨(R u112 (R u108 Z2269 108) 112),Z5625,(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨(R u63 Z3128 63),Z6718,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4284 u86 86),(R (R Z7565 u24 24) u88 88),(R u104 Z392 104)⟩,⟨Z1399,(R Z5077 u86 86),Z1399,Z1399⟩,⟨(R u49 Z2547 49),Z5850,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3357,(R Z6840 u98 98),Z3357,Z3357⟩⟩,⟨⟨Z671,Z4536,(R Z7746 u98 98),Z671⟩,⟨(R Z1628 u24 24),Z5246,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2744 113),(R Z6130 u98 98),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3613,(R Z6990 u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3854,(R (R (R Z7205 u24 24) u88 88) u98 98),(R u65 Z34 65)⟩,⟨Z978,Z4827,Z978,Z978⟩,⟨(R u112 (R u104 Z2065 104) 112),(R Z5400 u86 86),(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,⟨Z2992,Z6487,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z238 65),(R Z4110 u76 76),(R (R (R Z7490 u24 24) u88 88) u94 94),(R u65 Z238 65)⟩,⟨(R Z1180 u88 88),(R Z4983 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2347 u111 111),Z5691,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3188,(R Z6744 u110 110),Z3188,Z3188⟩⟩,⟨⟨Z459,(R Z4335 u102 102),(R Z7627 u110 110),Z459⟩,⟨(R u90 Z1433 90),Z5125,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u49 Z2609 49),Z5978,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3436,Z6872,Z3436,Z3436⟩⟩,⟨⟨(R u15 Z727 15),Z4624,(R Z7791 u110 110),(R u15 Z727 15)⟩,⟨(R u36 Z1727 36),(R Z5282 u102 102),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨Z2778,Z6183,Z2778,Z2778⟩,⟨Z3651,Z7025,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3879,(R Z7261 u110 110),(R u65 Z67 65)⟩,⟨Z1011,Z4886,Z1011,Z1011⟩,⟨Z2133,Z5457,Z2133,Z2133⟩,⟨(R u63 Z3037 63),(R Z6559 u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z275,Z4180,(R (R (R (R Z7512 u24 24) u88 88) u94 94) u98 98),Z275⟩,⟨(R u90 Z1322 90),(R (R Z5022 u76 76) u102 102),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2374 u48 48),Z5737,(R Z2374 u48 48),(R Z2374 u48 48)⟩,⟨(R u63 Z3232 63),(R Z6789 u110 110),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z512,Z4444,(R Z7674 u110 110),Z512⟩,⟨Z1492,(R Z5160 u102 102),Z1492,Z1492⟩,⟨(R u36 Z2664 36),Z6034,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3495,(R (R Z6903 u24 24) u88 88),Z3495,Z3495⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u111 111),Z4692,Z7841,(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨(R u36 Z1822 36),Z5304,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u127 Z2834 127),(R Z6255 u98 98),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3697,(R (R Z7082 u24 24) u88 88),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3988 u86 86),(R (R (R Z7310 u24 24) u88 88) u98 98),(R u65 Z130 65)⟩,⟨Z1064,(R Z4924 u76 76),Z1064,Z1064⟩,⟨(R u108 Z2165 108),Z5587,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3093,(R Z6659 u110 110),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z335 79),Z4236,(R (R Z7533 u24 24) u88 88),(R u79 Z335 79)⟩,⟨Z1356,(R Z5056 u76 76),Z1356,Z1356⟩,⟨(R u113 Z2529 113),(R Z5800 u102 102),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3261 127),(R Z6814 u110 110),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4492,(R (R Z7708 u94 94) u110 110),(R Z590 u44 44)⟩,⟨Z1520,(R Z5200 u86 86),Z1520,Z1520⟩,⟨(R Z2698 u100 100),Z6078,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3540,(R (R Z6953 u24 24) u88 88),Z3540,Z3540⟩⟩,⟨⟨(R Z885 u26 26),(R Z4749 u76 76),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1911,(R Z5345 u86 86),Z1911,Z1911⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6354 u24 24) u88 88),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3738,(R Z7114 u110 110),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R Z7168 u110 110),(R u65 Z20 65)⟩,⟨Z960,(R Z4786 u86 86),Z960,Z960⟩,⟨Z1996,(R (R Z5383 u86 86) u102 102),Z1996,Z1996⟩,⟨(R u113 Z2956 113),(R (R Z6395 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4058 u76 76) u86 86),(R Z7441 u94 94),(R u1 Z200 1)⟩,⟨Z1142,(R (R Z4950 u76 76) u86 86),Z1142,Z1142⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z5637,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R u127 Z3152 127),Z6723,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4294 u86 86),(R Z7585 u94 94),(R u1 Z415 1)⟩,⟨Z1403,(R Z5082 u86 86),Z1403,Z1403⟩,⟨(R u49 Z2551 49),(R (R Z5899 u24 24) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3380,(R Z6846 u98 98),Z3380,Z3380⟩⟩,⟨⟨Z690,Z4548,(R (R Z7763 u98 98) u110 110),Z690⟩,⟨(R (R (R (R Z1656 u80 80) u88 88) u94 94) u128 128),Z5257,(R (R (R (R Z1656 u80 80) u88 88) u94 94) u128 128),(R (R (R (R Z1656 u80 80) u88 88) u94 94) u128 128)⟩,⟨Z2755,Z6138,Z2755,Z2755⟩,⟨Z3617,(R (R Z6997 u98 98) u110 110),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3861,(R (R Z7212 u24 24) u88 88),(R u1 Z38 1)⟩,⟨Z985,Z4848,Z985,Z985⟩,⟨Z2084,(R Z5406 u86 86),Z2084,Z2084⟩,⟨Z3002,(R Z6499 u94 94),Z3002,Z3002⟩⟩,⟨⟨Z249,(R Z4126 u86 86),(R (R Z7498 u24 24) u88 88),Z249⟩,⟨(R Z1259 u26 26),(R Z4990 u76 76),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2356,(R Z5718 u102 102),Z2356,Z2356⟩,⟨Z3196,(R Z6754 u98 98),Z3196,Z3196⟩⟩,⟨⟨(R Z482 u26 26),Z4348,(R (R Z7639 u94 94) u110 110),(R Z482 u26 26)⟩,⟨Z1447,Z5135,Z1447,Z1447⟩,⟨(R u113 Z2623 113),(R Z5987 u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3454,(R Z6880 u110 110),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z732 15),Z4643,Z7795,(R u15 Z732 15)⟩,⟨(R u36 Z1773 36),Z5286,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2800 u102 102),(R Z6195 u98 98),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3661,Z7034,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3883,(R Z7279 u110 110),(R u1 Z89 1)⟩,⟨(R Z1018 u88 88),(R Z4904 u76 76),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2141,(R Z5474 u102 102),Z2141,Z2141⟩,⟨(R u127 Z3051 127),Z6571,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4190 u86 86),(R (R (R (R Z7518 u24 24) u88 88) u94 94) u110 110),(R (R Z296 u86 86) u102 102)⟩,⟨(R u90 Z1329 90),(R (R Z5027 u76 76) u102 102),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u49 Z2509 49),Z5750,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3237 63),(R (R Z6794 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4460,(R (R Z7688 u94 94) u98 98),(R u79 Z550 79)⟩,⟨(R Z1496 u94 94),Z5165,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2669,(R (R Z6046 u24 24) u88 88),Z2669,Z2669⟩,⟨Z3505,(R Z6913 u110 110),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z763 15),Z4708,Z7852,(R u15 Z763 15)⟩,⟨(R (R (R u36 Z1840 36) u40 40) u44 44),Z5312,(R (R (R u36 Z1840 36) u40 40) u44 44),(R (R (R u36 Z1840 36) u40 40) u44 44)⟩,⟨(R u127 Z2846 127),Z6287,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3706,(R (R Z7086 u24 24) u88 88),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z147,Z4002,(R (R Z7343 u94 94) u98 98),Z147⟩,⟨(R Z1072 u86 86),(R Z4929 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R Z2187 u98 98) u110 110),(R Z5599 u102 102),(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,⟨(R Z3097 u44 44),Z6670,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z344 79),Z4250,(R (R Z7538 u24 24) u88 88),(R u79 Z344 79)⟩,⟨Z1370,Z5062,Z1370,Z1370⟩,⟨(R u113 Z2533 113),(R Z5814 u102 102),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3268 63),Z6820,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4504,(R (R Z7727 u94 94) u110 110),(R u15 Z622 15)⟩,⟨Z1553,(R Z5205 u86 86),Z1553,Z1553⟩,⟨(R u49 Z2705 49),Z6091,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3555,(R (R Z6958 u24 24) u88 88),Z3555,Z3555⟩⟩,⟨⟨(R Z889 u26 26),Z4757,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R Z1922 u102 102),(R Z5352 u86 86),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u104 Z2897 104),(R (R (R Z6361 u24 24) u88 88) u98 98),(R u104 Z2897 104),(R u104 Z2897 104)⟩,⟨Z3745,(R (R Z7124 u94 94) u110 110),Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3829,(R (R Z7174 u24 24) u88 88),(R u65 Z24 65)⟩,⟨Z965,(R Z4792 u86 86),Z965,Z965⟩,⟨(R u104 Z2004 104),(R (R Z5388 u86 86) u102 102),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2971,(R Z6411 u98 98),Z2971,Z2971⟩⟩,⟨⟨(R u1 Z213 1),(R Z4080 u76 76),(R Z7450 u98 98),(R u1 Z213 1)⟩,⟨(R Z1154 u24 24),(R Z4955 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2319,Z5655,Z2319,Z2319⟩,⟨(R u127 Z3163 127),Z6731,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4306 u86 86),(R Z7594 u98 98),(R u65 Z440 65)⟩,⟨Z1413,(R Z5087 u86 86),Z1413,Z1413⟩,⟨(R u113 Z2572 113),Z5955,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3397,(R Z6852 u110 110),Z3397,Z3397⟩⟩,⟨⟨Z695,(R Z4594 u102 102),(R Z7767 u98 98),Z695⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5262,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2767,(R Z6155 u110 110),Z2767,Z2767⟩,⟨Z3632,Z7001,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,(R Z7246 u94 94),(R u1 Z42 1)⟩,⟨(R Z996 u24 24),Z4858,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z2105,(R Z5416 u86 86),Z2105,Z2105⟩,⟨(R u90 Z3009 90),(R Z6522 u94 94),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z263,Z4146,(R (R (R Z7502 u24 24) u88 88) u98 98),Z263⟩,⟨(R u90 Z1265 90),(R Z5001 u76 76),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2366,(R Z5724 u102 102),Z2366,Z2366⟩,⟨Z3200,Z6762,Z3200,Z3200⟩⟩,⟨⟨(R u90 Z491 90),Z4366,(R (R Z7648 u98 98) u110 110),(R u90 Z491 90)⟩,⟨Z1455,Z5140,Z1455,Z1455⟩,⟨(R u113 Z2634 113),Z6007,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3460,Z6884,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z739 15),Z4656,(R Z7812 u110 110),(R u15 Z739 15)⟩,⟨Z1809,Z5292,Z1809,Z1809⟩,⟨(R (R Z2804 u86 86) u102 102),Z6210,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3670,Z7047,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3942,Z7290,(R u65 Z115 65)⟩,⟨(R Z1022 u88 88),(R Z4910 u76 76),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z2145,(R Z5480 u102 102),Z2145,Z2145⟩,⟨(R u127 Z3062 127),Z6595,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z300,Z4206,(R (R (R Z7522 u24 24) u88 88) u98 98),Z300⟩,⟨(R (R u90 Z1336 90) u94 94),(R Z5034 u76 76),(R (R u90 Z1336 90) u94 94),(R (R u90 Z1336 90) u94 94)⟩,⟨(R u49 Z2514 49),(R Z5790 u102 102),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3242 63),(R (R Z6798 u24 24) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4470,(R (R Z7694 u94 94) u98 98),(R u79 Z557 79)⟩,⟨Z1503,Z5177,Z1503,Z1503⟩,⟨Z2684,(R Z6058 u94 94),Z2684,Z2684⟩,⟨Z3521,(R Z6935 u94 94),Z3521,Z3521⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4732,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1873,(R (R Z5318 u86 86) u102 102),Z1873,Z1873⟩,⟨(R u127 Z2852 127),(R Z6306 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3718,(R (R Z7093 u24 24) u88 88),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4016 u102 102),(R Z7394 u110 110),(R u36 Z160 36)⟩,⟨Z1082,(R Z4934 u76 76),Z1082,Z1082⟩,⟨(R Z2214 u44 44),Z5606,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3106,(R Z6695 u110 110),Z3106,Z3106⟩⟩,⟨⟨(R Z375 u40 40),(R Z4262 u86 86),(R (R (R Z7553 u24 24) u88 88) u110 110),(R Z375 u40 40)⟩,⟨Z1381,Z5067,Z1381,Z1381⟩,⟨(R u113 Z2537 113),Z5818,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3317,(R (R Z6829 u94 94) u98 98),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z647 79),(R Z4520 u102 102),(R Z7731 u94 94),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5213 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2719 49),Z6102,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3561,Z6973,Z3561,Z3561⟩⟩,⟨⟨Z917,Z4771,Z917,Z917⟩,⟨Z1931,(R Z5360 u86 86),Z1931,Z1931⟩,⟨(R u49 Z2920 49),(R (R Z6366 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3756,(R (R Z7133 u98 98) u110 110),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3773,Z7142,(R u1 Z6 1)⟩,⟨Z941,Z4777,Z941,Z941⟩,⟨Z1942,(R Z5366 u86 86),Z1942,Z1942⟩,⟨(R u113 Z2940 113),(R (R Z6379 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z188 u76 76),Z4032,(R (R (R Z7407 u24 24) u88 88) u110 110),(R Z188 u76 76)⟩,⟨Z1093,(R (R Z4940 u76 76) u86 86),Z1093,Z1093⟩,⟨(R u108 Z2224 108),(R Z5622 u102 102),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3119 u128 128),Z6714,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z380,(R (R Z4278 u86 86) u102 102),(R (R (R Z7562 u24 24) u88 88) u110 110),Z380⟩,⟨Z1392,(R Z5073 u86 86),Z1392,Z1392⟩,⟨(R u49 Z2544 49),Z5837,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3325,(R Z6837 u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z659 79),Z4530,(R Z7740 u98 98),(R u79 Z659 79)⟩,⟨Z1606,Z5240,Z1606,Z1606⟩,⟨(R u113 Z2738 113),(R (R Z6115 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3591,(R (R Z6982 u94 94) u98 98),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3847,(R (R Z7202 u24 24) u88 88),(R u65 Z29 65)⟩,⟨Z972,Z4806,Z972,Z972⟩,⟨Z2015,(R Z5395 u86 86),Z2015,Z2015⟩,⟨(R Z2989 u26 26),(R Z6454 u98 98),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4098 u76 76),(R Z7484 u110 110),(R u65 Z232 65)⟩,⟨(R Z1176 u88 88),(R Z4979 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2343 u110 110) u111 111),(R Z5673 u102 102),(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨Z3177,(R Z6738 u98 98),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z450 65),Z4324,(R Z7619 u110 110),(R u65 Z450 65)⟩,⟨Z1425,Z5116,Z1425,Z1425⟩,⟨(R u49 Z2597 49),Z5970,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3420,Z6861,Z3420,Z3420⟩⟩,⟨⟨(R (R (R Z721 u80 80) u94 94) u110 110),(R Z4616 u102 102),Z7774,(R (R (R Z721 u80 80) u94 94) u110 110)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5277 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2775,Z6171,Z2775,Z2775⟩,⟨Z3642,(R Z7012 u110 110),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3876,(R Z7254 u98 98),(R u65 Z63 65)⟩,⟨Z1005,(R Z4873 u102 102),Z1005,Z1005⟩,⟨Z2122,Z5441,Z2122,Z2122⟩,⟨(R u63 Z3024 63),(R Z6547 u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z271,Z4164,(R (R Z7509 u24 24) u88 88),Z271⟩,⟨(R u90 Z1316 90),(R Z5010 u76 76),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2371 u48 48),Z5732,(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨(R (R (R Z3226 u94 94) u110 110) u128 128),(R Z6783 u98 98),(R (R (R Z3226 u94 94) u110 110) u128 128),(R (R (R Z3226 u94 94) u110 110) u128 128)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4435 u102 102),Z7657,(R u90 Z504 90)⟩,⟨Z1471,(R Z5157 u102 102),Z1471,Z1471⟩,⟨Z2652,Z6026,Z2652,Z2652⟩,⟨Z3488,Z6898,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z751 79),Z4684,(R Z7837 u110 110),(R u79 Z751 79)⟩,⟨(R Z1815 u100 100),Z5300,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u63 Z2815 63),Z6226,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3684,(R Z7072 u98 98),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3980,(R (R Z7307 u24 24) u88 88),(R u65 Z127 65)⟩,⟨Z1046,(R Z4920 u76 76),Z1046,Z1046⟩,⟨Z2156,Z5492,Z2156,Z2156⟩,⟨Z3084,Z6623,Z3084,Z3084⟩⟩,⟨⟨(R u79 Z328 79),Z4224,(R (R (R Z7529 u24 24) u88 88) u98 98),(R u79 Z328 79)⟩,⟨Z1341,(R Z5041 u76 76),Z1341,Z1341⟩,⟨(R u113 Z2526 113),(R Z5796 u102 102),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3256 127),(R (R Z6805 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4484,(R Z7702 u94 94),(R Z587 u44 44)⟩,⟨Z1514,(R Z5196 u86 86),Z1514,Z1514⟩,⟨Z2695,Z6067,Z2695,Z2695⟩,⟨Z3536,(R (R (R Z6949 u24 24) u88 88) u98 98),Z3536,Z3536⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4740 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1894,(R Z5340 u86 86),Z1894,Z1894⟩,⟨(R (R Z2882 u24 24) u40 40),Z6338,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3733,(R Z7107 u94 94),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3813,Z7149,(R u1 Z14 1)⟩,⟨Z951,Z4782,Z951,Z951⟩,⟨Z1977,(R Z5371 u86 86),Z1977,Z1977⟩,⟨(R u113 Z2952 113),(R (R Z6390 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z4048,(R (R Z7434 u94 94) u98 98),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1100 u24 24),(R (R Z4945 u76 76) u86 86),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u108 Z2271 108),Z5630,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u63 Z3138 63),(R Z6720 u94 94),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4288 u86 86),(R (R Z7566 u24 24) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1400,(R (R Z5079 u86 86) u102 102),Z1400,Z1400⟩,⟨(R u49 Z2548 49),Z5851,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3372,(R Z6842 u98 98),Z3372,Z3372⟩⟩,⟨⟨Z683,Z4542,(R (R Z7755 u98 98) u110 110),Z683⟩,⟨Z1629,Z5247,Z1629,Z1629⟩,⟨(R u113 Z2745 113),(R Z6131 u98 98),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3614,(R Z6992 u98 98),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z35,Z3858,(R (R Z7206 u24 24) u88 88),Z35⟩,⟨Z979,(R Z4829 u102 102),Z979,Z979⟩,⟨(R u112 (R u104 Z2076 104) 112),(R Z5401 u86 86),(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,⟨(R u90 Z2995 90),Z6490,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4112 u76 76),(R (R (R Z7491 u24 24) u88 88) u98 98),(R u65 Z239 65)⟩,⟨Z1181,(R Z4984 u76 76),Z1181,Z1181⟩,⟨Z2353,Z5692,Z2353,Z2353⟩,⟨Z3192,Z6745,Z3192,Z3192⟩⟩,⟨⟨Z466,(R Z4336 u102 102),(R Z7628 u110 110),Z466⟩,⟨(R u90 Z1435 90),Z5127,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u49 Z2610 49),Z5979,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3437,Z6873,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z728 15),Z4628,(R Z7792 u110 110),(R u15 Z728 15)⟩,⟨Z1737,(R Z5283 u102 102),Z1737,Z1737⟩,⟨Z2779,(R Z6190 u94 94),Z2779,Z2779⟩,⟨Z3652,(R Z7031 u110 110),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3880,Z7262,(R u65 Z69 65)⟩,⟨Z1012,Z4888,Z1012,Z1012⟩,⟨Z2134,Z5462,Z2134,Z2134⟩,⟨(R u127 Z3045 127),(R Z6562 u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z284,Z4184,(R (R (R Z7513 u24 24) u88 88) u94 94),Z284⟩,⟨(R u90 Z1323 90),(R (R Z5023 u76 76) u102 102),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5740,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3233 63),Z6790,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4448,Z7677,(R u15 Z518 15)⟩,⟨Z1493,(R Z5162 u102 102),Z1493,Z1493⟩,⟨Z2665,Z6035,Z2665,Z2665⟩,⟨Z3496,(R Z6906 u94 94),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z759 15),Z4700,(R Z7849 u110 110),(R u15 Z759 15)⟩,⟨(R u36 Z1828 36),Z5306,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u127 Z2837 127),Z6271,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3699,(R (R Z7083 u24 24) u88 88),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z139,Z3992,(R (R Z7311 u24 24) u88 88),Z139⟩,⟨Z1065,(R Z4925 u76 76),Z1065,Z1065⟩,⟨(R u108 Z2166 108),(R Z5589 u102 102),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z3094 u44 44),Z6663,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z340 79),Z4242,(R (R (R Z7535 u24 24) u88 88) u110 110),(R u79 Z340 79)⟩,⟨Z1364,(R Z5057 u86 86),Z1364,Z1364⟩,⟨(R u113 Z2530 113),(R Z5801 u102 102),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R (R u127 (R Z3263 u111 111) 127) u128 128),Z6815,(R (R u127 (R Z3263 u111 111) 127) u128 128),(R (R u127 (R Z3263 u111 111) 127) u128 128)⟩⟩,⟨⟨(R Z591 u44 44),Z4494,(R Z7710 u94 94),(R Z591 u44 44)⟩,⟨(R Z1521 u26 26),(R Z5201 u86 86),(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R Z2699 u100 100),Z6079,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3542,(R (R (R Z6955 u24 24) u88 88) u110 110),Z3542,Z3542⟩⟩,⟨⟨(R Z886 u26 26),(R Z4750 u76 76),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R Z1918 u102 102),(R Z5349 u86 86),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2886,(R (R Z6355 u24 24) u88 88),Z2886,Z2886⟩,⟨Z3739,Z7117,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3826,(R Z7169 u110 110),(R u65 Z21 65)⟩,⟨Z961,(R Z4788 u86 86),Z961,Z961⟩,⟨(R Z1998 u40 40),(R (R Z5384 u86 86) u102 102),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2958 113),(R (R Z6398 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4060 u76 76) u86 86),(R Z7442 u94 94),(R u1 Z201 1)⟩,⟨(R Z1150 u24 24),(R (R Z4951 u76 76) u86 86),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2295,Z5650,Z2295,Z2295⟩,⟨(R u127 Z3153 127),(R Z6727 u110 110),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4296 u86 86),(R Z7586 u94 94),(R u1 Z426 1)⟩,⟨Z1404,(R Z5083 u86 86),Z1404,Z1404⟩,⟨(R u113 Z2568 113),(R Z5939 u110 110),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3392,(R Z6847 u98 98),Z3392,Z3392⟩⟩,⟨⟨Z691,Z4550,(R (R Z7764 u98 98) u110 110),Z691⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R Z5259 u102 102),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨Z2756,Z6139,Z2756,Z2756⟩,⟨Z3618,(R Z6998 u98 98),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3862,(R (R Z7213 u24 24) u88 88),(R u1 Z39 1)⟩,⟨Z986,(R Z4850 u102 102),Z986,Z986⟩,⟨Z2095,(R Z5409 u86 86),Z2095,Z2095⟩,⟨(R u90 Z3004 90),(R Z6503 u94 94),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z258,Z4140,(R (R Z7499 u24 24) u88 88),Z258⟩,⟨(R Z1260 u26 26),(R Z4991 u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2357,(R Z5719 u102 102),Z2357,Z2357⟩,⟨Z3197,Z6755,Z3197,Z3197⟩⟩,⟨⟨(R Z483 u26 26),Z4352,(R Z7643 u98 98),(R Z483 u26 26)⟩,⟨Z1452,Z5136,Z1452,Z1452⟩,⟨(R u113 Z2624 113),(R Z5991 u98 98),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3455,Z6881,Z3455,Z3455⟩⟩,⟨⟨(R u15 Z734 15),Z4644,Z7796,(R u15 Z734 15)⟩,⟨(R u36 Z1774 36),Z5289,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R Z2801 u86 86),Z6198,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3663,Z7036,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3885,Z7282,(R u1 Z91 1)⟩,⟨(R Z1019 u88 88),(R (R Z4905 u76 76) u86 86),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2142,(R Z5475 u102 102),Z2142,Z2142⟩,⟨(R u127 Z3056 127),Z6578,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4192 u86 86),(R (R (R Z7519 u24 24) u88 88) u94 94),(R (R Z297 u86 86) u102 102)⟩,⟨(R u90 Z1330 90),(R (R Z5028 u76 76) u102 102),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u49 Z2510 49),Z5751,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3238 63),(R (R (R Z6795 u24 24) u88 88) u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4464,(R (R Z7689 u94 94) u98 98),(R u79 Z551 79)⟩,⟨(R Z1497 u94 94),Z5166,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2678,(R (R Z6047 u24 24) u88 88),Z2678,Z2678⟩,⟨Z3506,Z6915,Z3506,Z3506⟩⟩,⟨⟨(R u15 Z764 15),Z4724,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),(R Z5314 u86 86),(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨(R u127 Z2847 127),(R (R Z6294 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3707,(R (R Z7089 u24 24) u88 88),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4004,(R Z7344 u94 94),(R u36 Z150 36)⟩,⟨(R Z1074 u86 86),(R Z4930 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2189,Z5600,Z2189,Z2189⟩,⟨Z3099,(R Z6691 u110 110),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z346 79),Z4252,(R (R (R Z7542 u24 24) u88 88) u110 110),(R u79 Z346 79)⟩,⟨Z1371,(R Z5064 u102 102),Z1371,Z1371⟩,⟨(R u113 Z2534 113),(R Z5815 u102 102),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3269 63),Z6823,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4506,(R (R Z7728 u94 94) u110 110),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5206 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2706 49),Z6094,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3557,(R Z6960 u94 94),Z3557,Z3557⟩⟩,⟨⟨(R u90 Z904 90),(R Z4759 u102 102),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1923,(R (R Z5354 u86 86) u102 102),Z1923,Z1923⟩,⟨(R (R Z2907 u88 88) u128 128),(R (R (R Z6362 u24 24) u88 88) u98 98),(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩,⟨Z3746,(R Z7125 u94 94),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,(R Z7177 u94 94),(R u65 Z25 65)⟩,⟨Z966,(R Z4796 u86 86),Z966,Z966⟩,⟨(R u104 Z2006 104),(R (R Z5389 u86 86) u102 102),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2977,Z6426,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4086 u76 76) u102 102),(R Z7451 u98 98),(R u65 Z221 65)⟩,⟨Z1167,(R (R Z4957 u76 76) u102 102),Z1167,Z1167⟩,⟨Z2338,Z5656,Z2338,Z2338⟩,⟨(R u127 Z3164 127),Z6733,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4308 u86 86),(R Z7595 u98 98),(R u65 Z441 65)⟩,⟨Z1414,(R Z5093 u102 102),Z1414,Z1414⟩,⟨(R u113 Z2574 113),Z5958,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3399,Z6854,Z3399,Z3399⟩⟩,⟨⟨Z702,(R Z4596 u102 102),(R Z7768 u98 98),Z702⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5263,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2768,Z6158,Z2768,Z2768⟩,⟨Z3635,Z7003,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3868,(R Z7248 u98 98),(R u1 Z43 1)⟩,⟨Z998,(R Z4868 u102 102),Z998,Z998⟩,⟨Z2107,(R Z5417 u86 86),Z2107,Z2107⟩,⟨(R u90 Z3010 90),(R Z6527 u94 94),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z267,Z4148,(R (R Z7503 u24 24) u88 88),Z267⟩,⟨(R u90 Z1267 90),(R (R Z5003 u76 76) u102 102),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2367,Z5725,Z2367,Z2367⟩,⟨Z3201,(R (R Z6765 u24 24) u88 88),Z3201,Z3201⟩⟩,⟨⟨Z492,Z4368,(R Z7649 u98 98),Z492⟩,⟨Z1464,Z5141,Z1464,Z1464⟩,⟨(R u113 Z2635 113),(R Z6015 u110 110),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3463,(R (R Z6887 u24 24) u88 88),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z741 15),Z4664,(R Z7813 u110 110),(R u15 Z741 15)⟩,⟨Z1811,Z5293,Z1811,Z1811⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6218 u110 110),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3675,(R Z7049 u110 110),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3962,Z7292,(R u65 Z116 65)⟩,⟨Z1023,(R (R Z4912 u76 76) u102 102),Z1023,Z1023⟩,⟨Z2146,Z5481,Z2146,Z2146⟩,⟨(R u127 Z3063 127),Z6607,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4208,(R (R (R Z7523 u24 24) u88 88) u98 98),(R u15 Z305 15)⟩,⟨(R (R u90 Z1337 90) u94 94),(R Z5035 u76 76),(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨(R u49 Z2515 49),(R Z5791 u102 102),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3244 63),(R (R Z6800 u24 24) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z562 u76 76),Z4472,(R (R Z7695 u94 94) u98 98),(R Z562 u76 76)⟩,⟨Z1504,Z5190,Z1504,Z1504⟩,⟨Z2686,(R Z6059 u94 94),Z2686,Z2686⟩,⟨Z3522,(R Z6936 u98 98),Z3522,Z3522⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4733 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1879,(R Z5320 u86 86),Z1879,Z1879⟩,⟨Z2855,(R Z6307 u94 94),Z2855,Z2855⟩,⟨Z3719,(R (R Z7094 u24 24) u88 88),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4020,(R (R Z7399 u24 24) u88 88),(R u36 Z161 36)⟩,⟨Z1083,(R Z4935 u76 76),Z1083,Z1083⟩,⟨(R u108 Z2217 108),Z5607,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3107 108),(R Z6697 u110 110),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4266 u86 86),(R (R Z7554 u24 24) u88 88),(R (R Z376 u24 24) u40 40)⟩,⟨Z1382,Z5068,Z1382,Z1382⟩,⟨(R u113 Z2538 113),Z5820,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3318,(R Z6830 u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z648 79),Z4522,(R Z7733 u98 98),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5215,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2727 113),Z6103,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3572,Z6974,Z3572,Z3572⟩⟩,⟨⟨Z922,Z4772,Z922,Z922⟩,⟨Z1932,(R Z5361 u86 86),Z1932,Z1932⟩,⟨(R u49 Z2921 49),(R (R Z6367 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3763,(R Z7134 u98 98),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3774,Z7143,(R u1 Z8 1)⟩,⟨Z948,Z4778,Z948,Z948⟩,⟨Z1943,(R Z5367 u86 86),Z1943,Z1943⟩,⟨(R u113 Z2943 113),(R (R (R Z6386 u24 24) u88 88) u110 110),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z4038,(R (R Z7408 u24 24) u88 88),(R (R Z189 u76 76) u100 100)⟩,⟨Z1094,(R (R Z4941 u76 76) u86 86),Z1094,Z1094⟩,⟨(R u108 Z2225 108),(R Z5623 u102 102),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3124,Z6716,Z3124,Z3124⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z4280 u86 86) u102 102),(R (R (R Z7563 u24 24) u88 88) u110 110),(R u104 Z383 104)⟩,⟨Z1393,(R Z5075 u86 86),Z1393,Z1393⟩,⟨(R u49 Z2545 49),Z5840,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3327,(R Z6838 u94 94),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z660 79),Z4532,(R (R Z7744 u98 98) u110 110),(R u79 Z660 79)⟩,⟨Z1618,Z5244,Z1618,Z1618⟩,⟨(R u113 Z2739 113),Z6118,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3598,(R Z6983 u94 94),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3848,(R (R Z7203 u24 24) u88 88),(R u65 Z30 65)⟩,⟨Z973,Z4810,Z973,Z973⟩,⟨(R Z2029 u111 111),(R Z5396 u86 86),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z2990 u26 26),(R Z6455 u98 98),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4100 u76 76),Z7486,(R u65 Z233 65)⟩,⟨(R Z1177 u88 88),(R Z4980 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z5679 u102 102),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3182,Z6739,Z3182,Z3182⟩⟩,⟨⟨(R u65 Z452 65),Z4326,Z7620,(R u65 Z452 65)⟩,⟨Z1429,(R Z5118 u102 102),Z1429,Z1429⟩,⟨(R u49 Z2598 49),(R (R Z5974 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3432,(R Z6870 u110 110),Z3432,Z3432⟩⟩,⟨⟨(R (R (R Z723 u80 80) u94 94) u110 110),(R Z4618 u102 102),(R Z7783 u110 110),(R (R (R Z723 u80 80) u94 94) u110 110)⟩,⟨(R u36 Z1723 36),(R Z5278 u102 102),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2776,Z6174,Z2776,Z2776⟩,⟨Z3644,Z7013,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3877,(R Z7255 u98 98),(R u65 Z64 65)⟩,⟨Z1006,(R Z4874 u102 102),Z1006,Z1006⟩,⟨Z2130,Z5447,Z2130,Z2130⟩,⟨(R u63 Z3025 63),(R (R Z6554 u98 98) u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z272,Z4168,(R (R Z7510 u24 24) u88 88),Z272⟩,⟨(R u90 Z1317 90),(R Z5011 u76 76),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2372 u48 48),Z5735,(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨(R (R (R Z3227 u94 94) u110 110) u128 128),Z6784,(R (R (R Z3227 u94 94) u110 110) u128 128),(R (R (R Z3227 u94 94) u110 110) u128 128)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4436 u102 102),(R Z7663 u110 110),(R u90 Z505 90)⟩,⟨Z1490,(R Z5158 u102 102),Z1490,Z1490⟩,⟨(R u36 Z2653 36),Z6030,(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3491,Z6899,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z752 79),Z4688,(R Z7838 u110 110),(R u79 Z752 79)⟩,⟨Z1817,Z5301,Z1817,Z1817⟩,⟨(R u63 Z2821 63),Z6227,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3686,(R Z7078 u110 110),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3984,(R (R Z7308 u24 24) u88 88),(R u65 Z128 65)⟩,⟨Z1048,(R (R Z4921 u76 76) u86 86),Z1048,Z1048⟩,⟨(R Z2158 u44 44),Z5493,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3086,Z6626,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z331 79),Z4228,(R (R (R Z7530 u24 24) u88 88) u98 98),(R u79 Z331 79)⟩,⟨Z1343,(R Z5054 u76 76),Z1343,Z1343⟩,⟨(R u113 Z2527 113),(R Z5797 u102 102),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3257 127),(R Z6807 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4488,(R Z7703 u94 94),(R Z588 u44 44)⟩,⟨Z1515,(R Z5197 u86 86),Z1515,Z1515⟩,⟨(R Z2696 u100 100),Z6070,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3538,(R (R Z6950 u24 24) u88 88),Z3538,Z3538⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4742 u76 76) u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1896,(R Z5341 u86 86),Z1896,Z1896⟩,⟨(R (R Z2883 u24 24) u40 40),Z6346,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3735,(R Z7108 u98 98),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3816,Z7150,(R u1 Z18 1)⟩,⟨Z952,Z4783,Z952,Z952⟩,⟨Z1989,(R Z5372 u86 86),Z1989,Z1989⟩,⟨(R u113 Z2953 113),(R (R Z6391 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R Z4052 u76 76),(R Z7436 u94 94),(R (R Z193 u76 76) u100 100)⟩,⟨Z1129,(R (R Z4946 u76 76) u86 86),Z1129,Z1129⟩,⟨(R u112 (R u108 Z2274 108) 112),Z5635,(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨(R u63 Z3140 63),(R Z6721 u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z406,(R Z4290 u86 86),(R (R Z7578 u94 94) u98 98),Z406⟩,⟨Z1401,(R Z5080 u86 86),Z1401,Z1401⟩,⟨(R u49 Z2549 49),Z5862,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3375,(R (R Z6844 u98 98) u110 110),Z3375,Z3375⟩⟩,⟨⟨Z688,Z4544,(R Z7756 u98 98),Z688⟩,⟨(R Z1630 u24 24),Z5251,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2750,Z6134,Z2750,Z2750⟩,⟨Z3615,(R Z6993 u98 98),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3859,(R (R Z7207 u24 24) u88 88),(R u1 Z36 1)⟩,⟨Z980,Z4836,Z980,Z980⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),(R Z5402 u86 86),(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R u90 Z2998 90),(R (R Z6494 u94 94) u98 98),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z244,(R Z4116 u76 76),(R (R Z7492 u24 24) u88 88),Z244⟩,⟨Z1235,(R Z4988 u76 76),Z1235,Z1235⟩,⟨Z2354,Z5707,Z2354,Z2354⟩,⟨Z3194,Z6746,Z3194,Z3194⟩⟩,⟨⟨Z472,Z4340,(R Z7629 u110 110),Z472⟩,⟨Z1438,(R Z5129 u102 102),Z1438,Z1438⟩,⟨(R u113 Z2621 113),Z5982,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3439,(R Z6878 u110 110),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z730 15),Z4632,(R Z7793 u110 110),(R u15 Z730 15)⟩,⟨Z1765,(R Z5284 u102 102),Z1765,Z1765⟩,⟨Z2781,(R Z6191 u94 94),Z2781,Z2781⟩,⟨Z3654,(R Z7032 u110 110),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3881,(R Z7268 u110 110),(R Z87 u98 98)⟩,⟨Z1016,Z4902,Z1016,Z1016⟩,⟨Z2135,Z5463,Z2135,Z2135⟩,⟨(R u127 Z3049 127),(R Z6563 u98 98),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z294 u86 86),Z4186,(R (R (R Z7514 u24 24) u88 88) u94 94),(R Z294 u86 86)⟩,⟨(R u90 Z1324 90),(R (R Z5024 u76 76) u102 102),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5741,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3234 63),Z6791,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4452,(R Z7682 u110 110),(R u15 Z519 15)⟩,⟨(R Z1494 u94 94),(R Z5163 u102 102),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u36 Z2666 36),Z6039,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3498,(R Z6907 u98 98),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z760 15),Z4704,(R Z7850 u110 110),(R u15 Z760 15)⟩,⟨(R u36 Z1834 36),Z5310,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u127 Z2840 127),(R Z6279 u110 110),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3701,(R (R (R Z7084 u24 24) u88 88) u94 94),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z141,Z3998,(R (R Z7317 u24 24) u88 88),Z141⟩,⟨(R Z1070 u86 86),(R Z4926 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2172,Z5591,Z2172,Z2172⟩,⟨(R Z3095 u44 44),Z6666,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z341 79),Z4244,(R (R Z7536 u24 24) u88 88),(R u79 Z341 79)⟩,⟨Z1366,Z5060,Z1366,Z1366⟩,⟨(R u113 Z2531 113),(R Z5804 u102 102),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3265 63),Z6816,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z618,Z4496,(R (R Z7719 u94 94) u110 110),Z618⟩,⟨(R Z1525 u26 26),(R Z5202 u86 86),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨Z2700,(R Z6086 u110 110),Z2700,Z2700⟩,⟨Z3543,(R (R Z6956 u24 24) u88 88),Z3543,Z3543⟩⟩,⟨⟨Z887,Z4751,Z887,Z887⟩,⟨(R Z1919 u102 102),(R Z5350 u86 86),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u104 Z2888 104),(R (R (R Z6358 u24 24) u88 88) u94 94),(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3741,(R (R Z7118 u94 94) u98 98),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3827,Z7170,(R u65 Z22 65)⟩,⟨Z962,(R (R Z4790 u86 86) u102 102),Z962,Z962⟩,⟨(R Z2001 u40 40),(R (R Z5385 u86 86) u102 102),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2961,(R (R Z6399 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z207 1),(R Z4072 u76 76),(R Z7444 u98 98),(R u1 Z207 1)⟩,⟨(R Z1151 u24 24),(R Z4953 u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2300,Z5652,Z2300,Z2300⟩,⟨(R u127 Z3154 127),Z6728,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4302 u86 86),(R Z7591 u98 98),(R u65 Z434 65)⟩,⟨Z1411,(R Z5085 u86 86),Z1411,Z1411⟩,⟨(R u113 Z2569 113),Z5943,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3394,Z6848,Z3394,Z3394⟩⟩,⟨⟨Z693,Z4552,(R (R Z7765 u98 98) u110 110),Z693⟩,⟨Z1659,Z5260,Z1659,Z1659⟩,⟨Z2761,Z6147,Z2761,Z2761⟩,⟨Z3619,(R Z6999 u98 98),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3863,(R (R Z7214 u24 24) u88 88),(R u1 Z40 1)⟩,⟨Z990,Z4856,Z990,Z990⟩,⟨Z2096,(R Z5410 u86 86),Z2096,Z2096⟩,⟨(R u90 Z3006 90),(R Z6510 u94 94),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z261,Z4142,(R (R Z7500 u24 24) u88 88),Z261⟩,⟨(R u90 Z1262 90),(R (R Z4993 u76 76) u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2358,(R Z5722 u102 102),Z2358,Z2358⟩,⟨Z3198,(R Z6760 u110 110),Z3198,Z3198⟩⟩,⟨⟨(R Z484 u26 26),Z4360,(R Z7644 u98 98),(R Z484 u26 26)⟩,⟨Z1453,Z5137,Z1453,Z1453⟩,⟨(R u113 Z2632 113),Z5999,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3456,Z6882,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z735 15),Z4648,(R Z7804 u110 110),(R u15 Z735 15)⟩,⟨Z1791,Z5290,Z1791,Z1791⟩,⟨(R (R Z2802 u86 86) u102 102),Z6199,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3665,(R (R Z7039 u24 24) u88 88),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3886,(R Z7288 u110 110),(R u1 Z92 1)⟩,⟨Z1020,(R Z4908 u76 76),Z1020,Z1020⟩,⟨Z2143,(R Z5478 u102 102),Z2143,Z2143⟩,⟨(R u127 Z3057 127),(R Z6587 u110 110),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4196,(R (R (R Z7520 u24 24) u88 88) u94 94),(R (R Z298 u86 86) u102 102)⟩,⟨(R u90 Z1334 90),(R Z5029 u76 76),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u49 Z2511 49),Z5752,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3239 63),(R (R (R Z6796 u24 24) u88 88) u98 98),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4466,(R (R Z7691 u94 94) u98 98),(R u79 Z555 79)⟩,⟨Z1499,Z5175,Z1499,Z1499⟩,⟨Z2680,Z6050,Z2680,Z2680⟩,⟨Z3510,(R Z6921 u94 94),Z3510,Z3510⟩⟩,⟨⟨(R u15 Z766 15),Z4728,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),(R Z5315 u86 86),(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨(R u127 Z2849 127),(R (R Z6295 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3710,(R (R (R Z7091 u24 24) u88 88) u110 110),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z158,Z4006,(R Z7354 u98 98),Z158⟩,⟨Z1075,(R Z4931 u76 76),Z1075,Z1075⟩,⟨(R Z2211 u44 44),Z5601,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u108 Z3100 108),(R Z6693 u110 110),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z349,(R Z4254 u86 86),(R (R Z7543 u24 24) u88 88),Z349⟩,⟨Z1375,Z5065,Z1375,Z1375⟩,⟨(R u113 Z2535 113),(R Z5816 u102 102),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3271 63),Z6826,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4512,(R (R Z7729 u94 94) u110 110),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5207 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2707 49),Z6095,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3559,(R Z6971 u94 94),Z3559,Z3559⟩⟩,⟨⟨(R u90 Z905 90),Z4761,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1929,(R Z5355 u86 86),Z1929,Z1929⟩,⟨Z2912,(R (R (R Z6363 u24 24) u88 88) u98 98),Z2912,Z2912⟩,⟨Z3747,(R Z7128 u98 98),Z3747,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3831,(R (R Z7188 u24 24) u88 88),(R u65 Z26 65)⟩,⟨Z967,(R Z4797 u86 86),Z967,Z967⟩,⟨(R u104 Z2007 104),(R Z5390 u86 86),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2986,(R Z6434 u110 110),Z2986,Z2986⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4088 u76 76) u102 102),Z7458,(R u65 Z225 65)⟩,⟨Z1168,(R Z4959 u76 76),Z1168,Z1168⟩,⟨Z2340,Z5660,Z2340,Z2340⟩,⟨(R u127 Z3165 127),(R (R Z6734 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4310 u86 86),Z7602,(R u65 Z446 65)⟩,⟨(R u90 Z1421 90),Z5095,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u113 Z2576 113),Z5959,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3412,Z6855,Z3412,Z3412⟩⟩,⟨⟨(R (R Z718 u80 80) u94 94),(R Z4600 u102 102),Z7770,(R (R Z718 u80 80) u94 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5265,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2769,Z6159,Z2769,Z2769⟩,⟨Z3637,(R Z7005 u110 110),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3873,(R Z7249 u98 98),(R u1 Z44 1)⟩,⟨Z999,(R Z4869 u102 102),Z999,Z999⟩,⟨Z2108,Z5432,Z2108,Z2108⟩,⟨(R u90 Z3011 90),(R Z6535 u98 98),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z268,(R Z4154 u102 102),(R (R Z7504 u24 24) u88 88),Z268⟩,⟨(R u90 Z1268 90),(R Z5004 u76 76),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2368,Z5726,Z2368,Z2368⟩,⟨Z3208,Z6767,Z3208,Z3208⟩⟩,⟨⟨(R u90 Z495 90),Z4424,(R Z7650 u98 98),(R u90 Z495 90)⟩,⟨Z1465,Z5145,Z1465,Z1465⟩,⟨(R u113 Z2636 113),Z6018,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3464,Z6888,Z3464,Z3464⟩⟩,⟨⟨(R u79 Z747 79),Z4668,(R Z7814 u110 110),(R u79 Z747 79)⟩,⟨(R Z1812 u100 100),Z5295,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2806,(R Z6219 u110 110),Z2806,Z2806⟩,⟨Z3680,Z7052,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3974 u76 76),(R (R Z7293 u24 24) u88 88),(R u65 Z117 65)⟩,⟨Z1025,(R Z4913 u76 76),Z1025,Z1025⟩,⟨Z2153,Z5486,Z2153,Z2153⟩,⟨Z3068,(R Z6614 u110 110),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z308 15),Z4210,(R (R (R Z7525 u24 24) u88 88) u98 98),(R u15 Z308 15)⟩,⟨(R u90 Z1338 90),(R Z5036 u76 76),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u49 Z2518 49),(R Z5793 u102 102),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3247 63),(R (R (R Z6802 u24 24) u88 88) u110 110),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z573,(R Z4478 u102 102),(R (R Z7696 u94 94) u98 98),Z573⟩,⟨Z1508,Z5192,Z1508,Z1508⟩,⟨Z2688,(R Z6062 u98 98),Z2688,Z2688⟩,⟨Z3527,(R (R Z6946 u24 24) u88 88),Z3527,Z3527⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4734 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1880,(R Z5324 u86 86),Z1880,Z1880⟩,⟨Z2859,(R Z6310 u98 98),Z2859,Z2859⟩,⟨Z3721,(R Z7097 u98 98),Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z162,Z4024,(R (R (R Z7400 u24 24) u88 88) u94 94),Z162⟩,⟨Z1084,(R Z4936 u76 76),Z1084,Z1084⟩,⟨(R u108 Z2218 108),(R Z5617 u102 102),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 Z3111 108),Z6703,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4268 u86 86),(R (R Z7555 u24 24) u88 88),(R (R Z377 u24 24) u40 40)⟩,⟨Z1388,Z5070,Z1388,Z1388⟩,⟨(R u113 Z2540 113),Z5823,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3320,(R Z6833 u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z656 79),Z4524,(R Z7735 u98 98),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5221,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2731 113),Z6107,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3575,(R Z6978 u110 110),Z3575,Z3575⟩⟩,⟨⟨Z934,Z4773,Z934,Z934⟩,⟨Z1933,(R Z5362 u86 86),Z1933,Z1933⟩,⟨(R u49 Z2926 49),(R (R Z6370 u24 24) u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3765,(R Z7135 u98 98),Z3765,Z3765⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36097 ok36097)
