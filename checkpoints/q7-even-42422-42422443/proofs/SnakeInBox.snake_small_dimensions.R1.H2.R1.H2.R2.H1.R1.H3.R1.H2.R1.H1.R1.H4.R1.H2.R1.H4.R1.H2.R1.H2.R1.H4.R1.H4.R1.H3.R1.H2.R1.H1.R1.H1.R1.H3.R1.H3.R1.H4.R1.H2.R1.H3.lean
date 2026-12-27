import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s19062 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109955995041808) (lf 57349) (lf 57349)) (node (lf 93696104730989123407757334) (lf 7379562420672666271798) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098999269653250196) (lf 882796790993436680) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 8658067577)) (node (node (lf 13892706443) (lf 131949717749776) (lf 13892706443) (lf 13892706443)) (node (lf 96718788228421268288241696) (lf 954873077803089992) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1827023) (lf 107756703416332) (lf 1827023) (lf 1827023)) (lf 3506497)) (node (node (lf 12550643867) (lf 819747494782468136) (lf 12550643867) (lf 12550643867)) (node (lf 48933703852041) (lf 122606686879756) (lf 48933703852041) (lf 48933703852041)) (node (lf 2056427) (lf 882796790993616934) (lf 2056427) (lf 2056427)) (lf 3441023)) (node (node (lf 100617059360903) (lf 837765196524503086) (lf 100617059360903) (lf 100617059360903)) (node (lf 5436416017) (lf 1099000916973879352) (lf 5436416017) (lf 5436416017)) (node (lf 16577781975) (lf 114355115524156) (lf 16577781975) (lf 16577781975)) (lf 109964249628744))) (node (node (node (lf 1089541) (lf 864793387331960848) (lf 1089541) (lf 1089541)) (node (lf 66524279136309) (lf 7822284280641524072506) (lf 66524279136309) (lf 66524279136309)) (node (lf 5973401685) (lf 882806686598234120) (lf 5973401685) (lf 5973401685)) (lf 3219847)) (node (node (lf 5570453523) (lf 837755296490618908) (lf 5570453523) (lf 5570453523)) (node (lf 97926090784102505085681668) (lf 1080973870054113352) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990887) (lf 1044946171204288524) (lf 1990887) (lf 1990887)) (lf 3375437)) (node (node (lf 121506840682645) (lf 9150422822457658785832) (lf 121506840682645) (lf 121506840682645)) (node (lf 58829979639883) (lf 134155384815628) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911023) (lf 134148203937834) (lf 16040911023) (lf 16040911023)) (lf 107212853313564)) (node (node (lf 128105521160359) (lf 954858784151928878) (lf 128105521160359) (lf 128105521160359)) (node (lf 102158438020455122562727954) (lf 122608700555332) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 136905775554745) (lf 9002902928456405270596) (lf 136905775554745) (lf 136905775554745)) (lf 113262784905294))) (node (node (node (lf 13355901063) (lf 1116998268757737488) (lf 13355901063) (lf 13355901063)) (node (lf 16711688377) (lf 900825483691229248) (lf 16711688377) (lf 16711688377)) (node (lf 138003542139091) (lf 107758045659144) (lf 138003542139091) (lf 138003542139091)) (lf 3277077)) (node (node (lf 14295408787) (lf 7896071240443822080028) (lf 14295408787) (lf 14295408787)) (node (lf 98531217821732469624815622) (lf 1117024657037197388) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257863) (lf 801722103438393364) (lf 15638257863) (lf 15638257863)) (lf 3408225)) (node (node (lf 1269903) (lf 981877083783921704) (lf 1269903) (lf 1269903)) (node (lf 12249052440094493458444) (lf 1004410480183771174) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16846332147) (lf 891813885987225656) (lf 16846332147) (lf 16846332147)) (lf 954870335063883822)) (node (node (lf 7583834159) (lf 1116988373421981742) (lf 7583834159) (lf 7583834159)) (node (lf 48933972369429) (lf 1099000918181838922) (lf 48933972369429) (lf 48933972369429)) (node (lf 8255135803) (lf 8560226107782356140102) (lf 8255135803) (lf 8255135803)) (lf 85765396856848))) (node (node (node (lf 111061010333835) (lf 8322121744) (lf 111061010333835) (lf 111061010333835)) (node (lf 68723570860085) (lf 9150512907644345892928) (lf 68723570860085) (lf 68723570860085)) (node (lf 51133398294557) (lf 127550328864776) (lf 51133398294557) (lf 51133398294557)) (lf 3178801)) (node (node (lf 14429905047) (lf 8043735265026314502172) (lf 14429905047) (lf 14429905047)) (node (lf 48933166964805) (lf 127558314950719) (lf 48933166964805) (lf 48933166964805)) (node (lf 108807751488355205353373736) (lf 8560181044298291658772) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3482023)) (node (node (lf 12953329821) (lf 95662612316206) (lf 12953329821) (lf 12953329821)) (node (lf 8781650092016033906830) (lf 122610311200810) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 112434676543674628493180980) (lf 891820483057057852) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 963877534855512118)) (node (node (lf 133053390700723) (lf 1116998268757737524) (lf 133053390700723) (lf 133053390700723)) (node (lf 64327135043605) (lf 91262015340552) (lf 64327135043605) (lf 64327135043605)) (lf 14093889000144529899582) (lf 1116985074618007568)))) (node (node (node (node (lf 155659) (lf 117653515960336) (lf 155659) (lf 155659)) (node (lf 135802102669491) (lf 8855301946572114755638) (lf 135802102669491) (lf 135802102669491)) (node (lf 48934106488855) (lf 990883183660941320) (lf 48934106488855) (lf 48934106488855)) (lf 1056889)) (node (node (lf 927837190347636870) (lf 7084306414808068325404) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1153027620231119008) (lf 8855365006862502707272) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1585337443753328720) (lf 5906071564) (lf 1585337443753328720) (lf 1585337443753328720)) (lf 3195205)) (node (node (lf 12550627467) (lf 954855485616848936) (lf 12550627467) (lf 12550627467)) (node (lf 99135754527527676485877768) (lf 14965768204) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1966314) (lf 1098969576328626214) (lf 1966314) (lf 1966314)) (lf 107213658325008)) (node (node (lf 1035927981128999046) (lf 7896071250339426730030) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 14027440328) (lf 114362027737148) (lf 14027440328) (lf 14027440328)) (node (lf 2039929) (lf 115454627168316) (lf 2039929) (lf 2039929)) (lf 1117002671837872200))) (node (node (node (lf 4630618117) (lf 954865381221548048) (lf 4630618117) (lf 4630618117)) (node (lf 35737953542185) (lf 9150449853951027707962) (lf 35737953542185) (lf 35737953542185)) (node (lf 5973385289) (lf 1044936275599491080) (lf 5973385289) (lf 5973385289)) (lf 3178761)) (node (node (lf 14161191059) (lf 954848888547082268) (lf 14161191059) (lf 14161191059)) (node (lf 117111478853765) (lf 1080977167783411788) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990851) (lf 990907372917112844) (lf 1990851) (lf 1990851)) (lf 3440975)) (node (node (lf 120956816408724) (lf 7822284270745919422504) (lf 120956816408724) (lf 120956816408724)) (node (lf 1053962173398212802) (lf 1004413777510744084) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584161873) (lf 990889780730888242) (lf 7584161873) (lf 7584161873)) (lf 92362466721827)) (node (node (lf 10994736874783047434250) (lf 1116988373153185838) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 120410819158163) (lf 1098986074036666436) (lf 120410819158163) (lf 120410819158163)) (node (lf 136905641238713) (lf 8560226106682844512324) (lf 136905641238713) (lf 136905641238713)) (lf 1117009268907638868))) (node (node (node (lf 40133315338245) (lf 954873077803057168) (lf 40133315338245) (lf 40133315338245)) (node (lf 33539064487979) (lf 8043681241621995257920) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003407855819) (lf 936857579513495560) (lf 138003407855819) (lf 138003407855819)) (lf 3490077)) (node (node (lf 14295408773) (lf 864776898684125212) (lf 14295408773) (lf 14295408773)) (node (lf 127008023060679) (lf 8043744299713359953998) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781959) (lf 9002839851673342902292) (lf 16577781959) (lf 16577781959)) (lf 3514795)) (node (node (lf 1564823) (lf 9150512894450206359592) (lf 1564823) (lf 1564823)) (node (lf 61028197556295) (lf 1004423674323501094) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577880243) (lf 1098979471933276216) (lf 16577880243) (lf 16577880243)) (lf 107214061666350)) (node (node (lf 7583637521) (lf 900822184887795764) (lf 7583637521) (lf 7583637521)) (node (lf 64327135158341) (lf 122609640079442) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846250171) (lf 990902974870650954) (lf 16846250171) (lf 16846250171)) (lf 963856087935844368))) (node (node (node (lf 15944059559941) (lf 113258019799056) (lf 15944059559941) (lf 15944059559941)) (node (lf 68723839311901) (lf 9150539929242110165056) (lf 68723839311901) (lf 68723839311901)) (node (lf 6241820701) (lf 1099005860212703240) (lf 6241820701) (lf 6241820701)) (lf 3424567)) (node (node (lf 10738647188) (lf 963856090486456348) (lf 10738647188) (lf 10738647188)) (node (lf 57729796874311) (lf 12818284552) (lf 57729796874311) (lf 57729796874311)) (node (lf 136905372803273) (lf 945837291514511380) (lf 136905372803273) (lf 136905372803273)) (lf 3449251)) (node (node (lf 417827) (lf 1080959575597154350) (lf 417827) (lf 417827)) (node (lf 5436465225) (lf 882810542271004722) (lf 5436465225) (lf 5436465225)) (node (lf 136355885498580) (lf 107758045659196) (lf 136355885498580) (lf 136355885498580)) (lf 963877535123947578)) (node (node (lf 33538930286643) (lf 1080973869248479284) (lf 33538930286643) (lf 33538930286643)) (node (lf 121510330785941) (lf 111055640559624) (lf 121510330785941) (lf 121510330785941)) (lf 2105567) (lf 864786790262095888)))) (node (node (node (node (lf 1204357) (lf 864791188308672528) (lf 1204357) (lf 1204357)) (node (lf 7010591510958326464662) (lf 7822320307239519846454) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12618104419557713690646) (lf 127550328487944) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 1056833)) (node (node (lf 5435957261) (lf 756690507627036700) (lf 5435957261) (lf 5435957261)) (node (lf 614467) (lf 9150539933640156676168) (lf 614467) (lf 614467)) (node (lf 1585337443484827680) (lf 107758045659148) (lf 1585337443484827680) (lf 1585337443484827680)) (lf 3162439)) (node (node (lf 33537050976269) (lf 1116985074618105896) (lf 33537050976269) (lf 33537050976269)) (node (lf 128107132035269) (lf 122609103093772) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449731119) (lf 1044926379995103270) (lf 7449731119) (lf 7449731119)) (lf 109964249595920)) (node (node (lf 2751782921) (lf 900815588086579246) (lf 2751782921) (lf 2751782921)) (node (lf 16107839688) (lf 14965997628) (lf 16107839688) (lf 16107839688)) (node (lf 66528305946681) (lf 127550328864828) (lf 66528305946681) (lf 66528305946681)) (lf 117653516156963))) (node (node (node (lf 1613957) (lf 102262903357456) (lf 1613957) (lf 1613957)) (node (lf 94300641436780481776877608) (lf 8855337977568157040698) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 12691900403601495457864) (lf 114354578489352) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3293449)) (node (node (lf 14161240211) (lf 7084369465202851627036) (lf 14161240211) (lf 14161240211)) (node (lf 116561454579844) (lf 981901273039798348) (lf 116561454579844) (lf 116561454579844)) (node (lf 7852564549) (lf 134148203937804) (lf 7852564549) (lf 7852564549)) (lf 3277139)) (node (node (lf 221199) (lf 900812289551695912) (lf 221199) (lf 221199)) (node (lf 8634058124478159274122) (lf 1004423673115541524) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17248952553) (lf 9002893911361545863218) (lf 17248952553) (lf 17248952553)) (lf 864783491727163427)) (node (node (lf 104465350049934) (lf 9150539919346505515054) (lf 104465350049934) (lf 104465350049934)) (node (lf 8043744303020015894674) (lf 1004423676470984774) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1153058410315284664) (lf 990899676335767620) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 1117010368419266646))) (node (node (node (lf 9740205152082650513412) (lf 1117002666804314128) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 104466155454618) (lf 927847081589702720) (lf 104466155454618) (lf 104466155454618)) (node (lf 9224371956933029609626) (lf 111056580591624) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3162407)) (node (node (lf 1237139) (lf 900805695703154716) (lf 1237139) (lf 1237139)) (node (lf 118211393151111) (lf 963886876812034132) (lf 118211393151111) (lf 118211393151111)) (node (lf 1908841) (lf 990873288056471572) (lf 1908841) (lf 1908841)) (lf 3309923)) (node (node (lf 1318945) (lf 963862687556223016) (lf 1318945) (lf 1318945)) (node (lf 12322920481182758518798) (lf 1099000915765919782) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 9224480056519836713138) (lf 891813887195267128) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 116561319460916)) (node (node (lf 1466419) (lf 102262903357492) (lf 1466419) (lf 1466419)) (node (lf 64327672078421) (lf 120959097602136) (lf 64327672078421) (lf 64327672078421)) (node (lf 14020102025499227619420) (lf 9003056057440805912656) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 783718697226534928))) (node (node (node (lf 9887797105876965343236) (lf 116556554731536) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 516151) (lf 963875881695756352) (lf 516151) (lf 516151)) (node (lf 68725718556701) (lf 1044926379994693644) (lf 68725718556701) (lf 68725718556701)) (lf 3391803)) (node (node (lf 12349341844) (lf 783718697629237288) (lf 12349341844) (lf 12349341844)) (node (lf 57729259986953) (lf 14965997576) (lf 57729259986953) (lf 57729259986953)) (node (lf 1117024664621465800) (lf 1098959680724205588) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3375485)) (node (node (lf 88859811084653856798556166) (lf 7084369475098456277038) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436465169) (lf 105015306551346) (lf 5436465169) (lf 5436465169)) (node (lf 8121147447) (lf 909835981346619452) (lf 8121147447) (lf 8121147447)) (lf 107215269232704)) (node (node (lf 64324987412501) (lf 136347495530548) (lf 64324987412501) (lf 64324987412501)) (node (lf 134705007206597) (lf 747678904554258440) (lf 134705007206597) (lf 134705007206597)) (lf 2056415) (lf 963865983540641808)))) (node (node (node (node (lf 1597575) (lf 954863182198259728) (lf 1597575) (lf 1597575)) (node (lf 9076653868811560468630) (lf 1116992771199696950) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 999917328870719638) (lf 97862440861704) (lf 999917328870719638) (lf 999917328870719638)) (lf 141303889133760)) (node (node (lf 1812111379) (lf 783712102170083356) (lf 1812111379) (lf 1812111379)) (node (lf 1663171) (lf 963880279742267464) (lf 1663171) (lf 1663171)) (node (lf 942183) (lf 108857557303308) (lf 942183) (lf 942183)) (lf 3457353)) (node (node (lf 85837127663781805736280084) (lf 9150404808059149271080) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 127557309112518) (lf 122610311200780) (lf 127557309112518) (lf 127557309112518)) (node (lf 16175194287) (lf 1098976173398310954) (lf 16175194287) (lf 16175194287)) (lf 136352529055760)) (node (node (lf 7046897705) (lf 8855337970971087274030) (lf 7046897705) (lf 7046897705)) (node (lf 47834460741651) (lf 1004411581708681284) (lf 47834460741651) (lf 47834460741651)) (node (lf 113643491687329514818043960) (lf 1099005860212703292) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 136352529055820))) (node (node (node (lf 4765048839) (lf 954868679756480528) (lf 4765048839) (lf 4765048839)) (node (lf 136901614297257) (lf 102262903504954) (lf 136901614297257) (lf 136901614297257)) (node (lf 51133398212635) (lf 134148203708424) (lf 51133398212635) (lf 51133398212635)) (lf 3244301)) (node (node (lf 46732801187861) (lf 837755300919853084) (lf 46732801187861) (lf 46732801187861)) (node (lf 56630687899719) (lf 1080981565829988428) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449927751) (lf 8560036929110215540756) (lf 7449927751) (lf 7449927751)) (lf 3359067)) (node (node (lf 1319055) (lf 900812292772921384) (lf 1319055) (lf 1319055)) (node (lf 51132727140421) (lf 860285396503117862) (lf 51132727140421) (lf 51132727140421)) (node (lf 1990771) (lf 1098976173398622258) (lf 1990771) (lf 1990771)) (lf 1116999921246863400)) (node (node (lf 4362461225) (lf 963865986091106350) (lf 4362461225) (lf 4362461225)) (node (lf 1744981) (lf 1004418179181199434) (lf 1744981) (lf 1744981)) (node (lf 2056315) (lf 9003002007648207601732) (lf 2056315) (lf 2056315)) (lf 1117024662070427760))) (node (node (node (lf 5033271307) (lf 117653516156944) (lf 5033271307) (lf 5033271307)) (node (lf 35738222026805) (lf 1080969471202000960) (lf 35738222026805) (lf 35738222026805)) (node (lf 6241869901) (lf 990906273405468680) (lf 6241869901) (lf 6241869901)) (lf 3162411)) (node (node (lf 12282159251) (lf 1116978477548535836) (lf 12282159251) (lf 12282159251)) (node (lf 8486466154191170060422) (lf 9150566962934502342742) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807751488355205487820840) (lf 882786896731209748) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3309929)) (node (node (lf 4362346513) (lf 819750793317351470) (lf 4362346513) (lf 4362346513)) (node (lf 8781650092566125297862) (lf 122608700391466) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 66528305913909) (lf 9002947957855609290808) (lf 66528305913909) (lf 66528305913909)) (lf 136352529055796)) (node (node (lf 133603213631667) (lf 954868679756480564) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327403610133) (lf 134155384815704) (lf 64327403610133) (lf 64327403610133)) (node (lf 14020102025498824769596) (lf 1044956066809086040) (lf 14020102025498824769596) (lf 14020102025498824769596)) (lf 900812289282998288))) (node (node (node (lf 3154255887) (lf 117656066375696) (lf 3154255887) (lf 3154255887)) (node (lf 1564855) (lf 9150666030031676768320) (lf 1564855) (lf 1564855)) (node (lf 14832844956) (lf 936849882931986444) (lf 14832844956) (lf 14832844956)) (lf 3350935)) (node (node (lf 6107144219) (lf 783718699239850024) (lf 6107144219) (lf 6107144219)) (node (lf 57730333745221) (lf 134153237331976) (lf 57730333745221) (lf 57730333745221)) (node (lf 1117024664621220008) (lf 9002812839971183280166) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3539325)) (node (node (lf 127005338443943) (lf 7084387489496965791790) (lf 127005338443943) (lf 127005338443943)) (node (lf 7583965261) (lf 1099000916571226162) (lf 7583965261) (lf 7583965261)) (node (lf 16712130775) (lf 945866977925742652) (lf 16712130775) (lf 16712130775)) (lf 981891934036115520)) (node (node (lf 1499191) (lf 1117012562409111604) (lf 1499191) (lf 1499191)) (node (lf 1098999269653364932) (lf 1098959680723648520) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2023615) (lf 95665833492496))))) (node (node (node (node (node (lf 90117) (lf 5100699664) (lf 90117) (lf 90117)) (node (lf 93696104730988573316399126) (lf 864791189114060854) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1761367) (lf 909818389160312840) (lf 1761367) (lf 1761367)) (lf 1056893)) (node (node (lf 11745222791) (lf 136347764326416) (lf 11745222791) (lf 11745222791)) (node (lf 106115624272032) (lf 1080973869248512072) (lf 106115624272032) (lf 106115624272032)) (node (lf 6241853521) (lf 108856349261836) (lf 6241853521) (lf 6241853521)) (lf 3522881)) (node (node (lf 14698127515) (lf 864783491727261736) (lf 14698127515) (lf 14698127515)) (node (lf 57729796874249) (lf 122607492284428) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925323) (lf 91265371176998) (lf 1925323) (lf 1925323)) (lf 3506559)) (node (node (lf 127005875364007) (lf 7379562416274619760686) (lf 127005875364007) (lf 127005875364007)) (node (lf 62127843385361) (lf 107764957872188) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577781943) (lf 990906273405468732) (lf 16577781943) (lf 16577781943)) (lf 954873085252239432))) (node (node (node (lf 872488965) (lf 900822184887795728) (lf 872488965) (lf 872488965)) (node (lf 35737953558569) (lf 7896071256936496496698) (lf 35737953558569) (lf 35737953558569)) (node (lf 5973401673) (lf 936849882931986440) (lf 5973401673) (lf 5973401673)) (lf 3285391)) (node (node (lf 10134659219) (lf 864776894657495068) (lf 10134659219) (lf 10134659219)) (node (lf 97926681079912863791333380) (lf 1117002667073142856) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 114355115524108) (lf 1892547) (lf 1892547)) (lf 3391821)) (node (node (lf 87971467575444) (lf 837761897989619752) (lf 87971467575444) (lf 87971467575444)) (node (lf 99740291179273090748661770) (lf 122605479100436) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040714415) (lf 828760191998033970) (lf 16040714415) (lf 16040714415)) (lf 954870333855924252)) (node (node (lf 15637881001) (lf 963865983540887598) (lf 15637881001) (lf 15637881001)) (node (lf 120410953392339) (lf 1004423676336767044) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905775456441) (lf 909834882774548548) (lf 136905775456441) (lf 136905775456441)) (lf 963886881576763476))) (node (node (node (lf 13356032135) (lf 105561438289936) (lf 13356032135) (lf 13356032135)) (node (lf 16711622825) (lf 7600959383852160712768) (lf 16711622825) (lf 16711622825)) (node (lf 138003542139083) (lf 990899676335603720) (lf 138003542139083) (lf 138003542139083)) (lf 3326229)) (node (node (lf 117108525670547) (lf 8043645193033766928412) (lf 117108525670547) (lf 117108525670547)) (node (lf 118211393167559) (lf 131949717749836) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638257831) (lf 8117369114535909539860) (lf 15638257831) (lf 15638257831)) (lf 3440993)) (node (node (lf 1564827) (lf 1080956277062467624) (lf 1564827) (lf 1564827)) (node (lf 12249052440094493409292) (lf 1004413778718703654) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16443662547) (lf 945857082320977976) (lf 16443662547) (lf 16443662547)) (lf 963877534318641198)) (node (node (lf 7583686673) (lf 864791188308672564) (lf 7583686673) (lf 7583686673)) (node (lf 51132995625029) (lf 1004418179583852624) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846315739) (lf 1044943972181147718) (lf 16846315739) (lf 16846315739)) (lf 864776894657298448))) (node (node (node (lf 15944059559947) (lf 963883575726948368) (lf 15944059559947) (lf 15944059559947)) (node (lf 68723570860061) (lf 927847084676726848) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718605853) (lf 134148203937800) (lf 68725718605853) (lf 68725718605853)) (lf 3244337)) (node (node (lf 12416376981) (lf 954848891231698972) (lf 12416376981) (lf 12416376981)) (node (lf 57729259987013) (lf 14965374984) (lf 57729259987013) (lf 57729259987013)) (node (lf 136905372803303) (lf 9002902902068126203924) (lf 136905372803303) (lf 136905372803303)) (lf 3277173)) (node (node (lf 1581217) (lf 927837185984856110) (lf 1581217) (lf 1581217)) (node (lf 1712209) (lf 127556167467050) (lf 1712209) (lf 1712209)) (node (lf 136905641320661) (lf 909834881834975292) (lf 136905641320661) (lf 136905641320661)) (lf 107214598537270)) (node (node (lf 133053122240658) (lf 105561438289972) (lf 133053122240658) (lf 133053122240658)) (node (lf 102762089264516544363790356) (lf 101158827950088) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2105595) (lf 95661001654288)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131948911951888) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101717107859607) (lf 9150449851752004452406) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426781003847) (lf 1044926379994693640) (lf 65426781003847) (lf 65426781003847)) (lf 8658034753)) (node (node (lf 1140957193) (lf 7379454319987958022172) (lf 1140957193) (lf 1140957193)) (node (lf 1597507) (lf 9150512912042392404040) (lf 1597507) (lf 1597507)) (node (lf 1585317652275527712) (lf 120952453562380) (lf 1585317652275527712) (lf 1585317652275527712)) (lf 3260741)) (node (node (lf 14698111115) (lf 963862685005807656) (lf 14698111115) (lf 14698111115)) (node (lf 99135754527527676485861384) (lf 107764957872140) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1957999) (lf 8560172046994641551398) (lf 1957999) (lf 1957999)) (lf 107214061027344)) (node (node (lf 1035927981531652230) (lf 8855301942174068244526) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 131955422773448) (lf 122609505796156) (lf 131955422773448) (lf 131955422773448)) (node (lf 66528440295481) (lf 990907372917112892) (lf 66528440295481) (lf 66528440295481)) (lf 109964250021960))) (node (node (node (lf 4630683653) (lf 963872580610506768) (lf 4630683653) (lf 4630683653)) (node (lf 66524816023605) (lf 864793391358541882) (lf 66524816023605) (lf 66524816023605)) (node (lf 8120901717) (lf 1098979471933243400) (lf 8120901717) (lf 8120901717)) (lf 3211529)) (node (node (lf 12013723795) (lf 981870486713958428) (lf 12013723795) (lf 12013723795)) (node (lf 116561655931074) (lf 1117005965339246668) (lf 116561655931074) (lf 116561655931074)) (node (lf 133056612319426) (lf 1098993765584617484) (lf 133056612319426) (lf 133056612319426)) (lf 3457359)) (node (node (lf 120957017759892) (lf 8855301938875533361192) (lf 120957017759892) (lf 120957017759892)) (node (lf 981897982089117834) (lf 1004418175557320724) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13577380161132323209296) (lf 1044932977064640562) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 92363473453096)) (node (node (lf 10994736881380117200906) (lf 95665833738286) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 133605361377491) (lf 1099000917779185732) (lf 133605361377491) (lf 133605361377491)) (node (lf 141303956185273) (lf 945863679793578052) (lf 141303956185273) (lf 141303956185273)) (lf 116561319788628))) (node (node (node (lf 40134926016521) (lf 963880277192015888) (lf 40134926016521) (lf 40134926016521)) (node (lf 94905178124558541550665770) (lf 8855337980866691924032) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956933029675210) (lf 108857557303304) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3522845)) (node (node (lf 954848892909928580) (lf 7822320292945868685340) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 118210990497927) (lf 9150548944137946316878) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781927) (lf 882786895388966932) (lf 16577781927) (lf 16577781927)) (lf 3539297)) (node (node (lf 1826967) (lf 8855392010868080934952) (lf 1826967) (lf 1826967)) (node (lf 43435743043599) (lf 1044940128051331110) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846315731) (lf 7674728341350577111096) (lf 16846315731) (lf 16846315731)) (lf 107214597963828)) (node (node (lf 7583834129) (lf 102259682132020) (lf 7583834129) (lf 7583834129)) (node (lf 46734814781461) (lf 1004423677276291154) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846119099) (lf 8560280153176907939914) (lf 16846119099) (lf 16846119099)) (lf 1080949679992307728))) (node (node (node (lf 42332338626565) (lf 963886874261880848) (lf 42332338626565) (lf 42332338626565)) (node (lf 68723570810909) (lf 954868682440998976) (lf 68723570810909) (lf 68723570810909)) (node (lf 8389369933) (lf 1098959680723648524) (lf 8389369933) (lf 8389369933)) (lf 3522871)) (node (node (lf 101165808402580) (lf 981870488995971100) (lf 101165808402580) (lf 101165808402580)) (node (lf 44535120453641) (lf 107764957872136) (lf 44535120453641) (lf 44535120453641)) (node (lf 136905372803241) (lf 8117513229723985657876) (lf 136905372803241) (lf 136905372803241)) (lf 3539321)) (node (node (lf 1384581) (lf 1116988373152989230) (lf 1384581) (lf 1384581)) (node (lf 62127843434569) (lf 1004410480989077554) (lf 62127843434569) (lf 62127843434569)) (node (lf 16443654356) (lf 990899676335603772) (lf 16443654356) (lf 16443654356)) (lf 1116999922454822970)) (node (node (lf 64325255864371) (lf 109959484866612) (lf 64325255864371) (lf 64325255864371)) (node (lf 134704470319301) (lf 5905678344) (lf 134704470319301) (lf 134704470319301)) (lf 2105535) (lf 900815587817930768)))) (node (node (node (node (lf 1597573) (lf 900819985864507408) (lf 1597573) (lf 1597573)) (node (lf 9076653869361651925158) (lf 8855337975369133785142) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164807) (lf 97860561813512) (lf 135804116164807) (lf 135804116164807)) (lf 17249018097)) (node (node (lf 5435957257) (lf 783712100559470620) (lf 5435957257) (lf 5435957257)) (node (lf 680003) (lf 954873080487510088) (lf 680003) (lf 680003)) (node (lf 843877) (lf 990899676335603724) (lf 843877) (lf 843877)) (lf 3260743)) (node (node (lf 51129237020685) (lf 92367298658344) (lf 51129237020685) (lf 51129237020685)) (node (lf 1044949476249747652) (lf 122609640030220) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16175194347) (lf 1098969576328855590) (lf 16175194347) (lf 16175194347)) (lf 116561319460880)) (node (node (lf 7046766631) (lf 7822320302841473335342) (lf 7046766631) (lf 7046766631)) (node (lf 1728595) (lf 120959097602108) (lf 1728595) (lf 1728595)) (node (lf 66527500640313) (lf 134148203937852) (lf 66527500640313) (lf 66527500640313)) (lf 117653516156995))) (node (node (node (lf 1105927) (lf 900825483422728208) (lf 1105927) (lf 1105927)) (node (lf 12953526455) (lf 900822188377571386) (lf 12953526455) (lf 12953526455)) (node (lf 1794139) (lf 5906071560) (lf 1794139) (lf 1794139)) (lf 3326217)) (node (node (lf 14161436819) (lf 7084387479601361141788) (lf 14161436819) (lf 14161436819)) (node (lf 1630279) (lf 1117009263874179148) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 1044956066809085964) (lf 1892455) (lf 1892455)) (lf 3424597)) (node (node (lf 10551816850932691550222) (lf 7822320299542938452008) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 51132458688581) (lf 1044957719029415956) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175145169) (lf 891810588660383794) (lf 16175145169) (lf 16175145169)) (lf 927848736896958504)) (node (node (lf 130854635823270) (lf 954858786836348974) (lf 130854635823270) (lf 130854635823270)) (node (lf 8929188018558074372242) (lf 1044957722384859206) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1121531563521933496) (lf 1044942872669519940) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 117660831416406))) (node (node (node (lf 9740205152083120300038) (lf 109959484866576) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 137451705688242) (lf 954868679756578880) (lf 137451705688242) (lf 137451705688242)) (node (lf 9224371956382669815962) (lf 990902974870536200) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3211559)) (node (node (lf 1237127) (lf 954848888547278876) (lf 1237127) (lf 1237127)) (node (lf 8486466157489772093634) (lf 9150566961834990714964) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 66528037642313) (lf 1098959680723976212) (lf 66528037642313) (lf 66528037642313)) (lf 3342691)) (node (node (lf 2214830097) (lf 981877086065737768) (lf 2214830097) (lf 2214830097)) (node (lf 114912858300615) (lf 122607492284458) (lf 114912858300615) (lf 114912858300615)) (node (lf 2007157) (lf 909828285704781880) (lf 2007157) (lf 2007157)) (lf 117660831105076)) (node (node (lf 32439284441139) (lf 900825483422728244) (lf 32439284441139) (lf 32439284441139)) (node (lf 51133264076821) (lf 122610311200856) (lf 51133264076821) (lf 51133264076821)) (node (lf 14020102025499227619388) (lf 990907372917162066) (lf 14020102025499227619388) (lf 14020102025499227619388)) (lf 92362466721808))) (node (node (node (lf 9887797112474236461066) (lf 981902372551442448) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 516143) (lf 8855419045659984740416) (lf 516143) (lf 516143)) (node (lf 68725718491165) (lf 5905924108) (lf 68725718491165) (lf 68725718491165)) (lf 3440955)) (node (node (lf 1269787) (lf 6715398561528040243240) (lf 1269787) (lf 1269787)) (node (lf 48933703852101) (lf 122610311200776) (lf 48933703852101) (lf 48933703852101)) (node (lf 1117024664621465768) (lf 9003001981259928535060) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3391869)) (node (node (lf 88859811120682653817520134) (lf 8855256906177794457646) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 62127843434513) (lf 1004423675128807474) (lf 62127843434513) (lf 62127843434513)) (node (lf 7986667575) (lf 108857557303356) (lf 7986667575) (lf 7986667575)) (lf 927848738507571264)) (node (node (lf 33538930286613) (lf 8322121780) (lf 33538930286613) (lf 33538930286613)) (node (lf 121510330671253) (lf 882786895388639240) (lf 121510330671253) (lf 121510330671253)) (lf 2056383) (lf 981880382318559248)))) (node (node (node (node (lf 1204363) (lf 963870381587218448) (lf 1204363) (lf 1204363)) (node (lf 1515577) (lf 7379562422871689527354) (lf 1515577) (lf 1515577)) (node (lf 1108007568553951382) (lf 1044932977064558600) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3162371)) (node (node (lf 3422724115) (lf 8855220867485170778140) (lf 3422724115) (lf 3422724115)) (node (lf 1728707) (lf 8855419050058031251528) (lf 1728707) (lf 1728707)) (node (lf 942187) (lf 990900775847247884) (lf 942187) (lf 942187)) (lf 3162443)) (node (node (lf 85837127663781805736280076) (lf 7084387486198430908456) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 127557309112516) (lf 127556167467020) (lf 127557309112516) (lf 127557309112516)) (node (lf 16040943823) (lf 101160975794218) (lf 16040943823) (lf 16040943823)) (lf 13087244304)) (node (node (lf 7046766601) (lf 9150485876150976970798) (lf 7046766601) (lf 7046766601)) (node (lf 63228026216531) (lf 1004413780731969604) (lf 63228026216531) (lf 63228026216531)) (node (lf 113643749955258445145505848) (lf 7674737355146901635140) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 13087244364))) (node (node (node (lf 11208351879) (lf 963875879145439248) (lf 11208351879) (lf 11208351879)) (node (lf 16711622839) (lf 954865383906115642) (lf 16711622839) (lf 16711622839)) (node (lf 12765696388745191374922) (lf 891820483057057800) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3260685)) (node (node (lf 10182981046450943836164) (lf 7379562406379015110684) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 47833655336967) (lf 1117010363385823308) (lf 47833655336967) (lf 47833655336967)) (node (lf 6912794663) (lf 9002758786880050085908) (lf 6912794663) (lf 6912794663)) (lf 3391835)) (node (node (lf 1564833) (lf 927833887450169384) (lf 1564833) (lf 1564833)) (node (lf 44535388872717) (lf 105014501015590) (lf 44535388872717) (lf 44535388872717)) (node (lf 7852679251) (lf 9003001997752602951730) (lf 7852679251) (lf 7852679251)) (lf 107213659013160)) (node (node (lf 3154452497) (lf 8855419035764380090414) (lf 3154452497) (lf 3154452497)) (node (lf 51133264076883) (lf 122609103208522) (lf 51133264076883) (lf 51133264076883)) (node (lf 8389615723) (lf 9003056050843736145988) (lf 8389615723) (lf 8389615723)) (lf 131954482577520))) (node (node (node (lf 5033517067) (lf 119852807847952) (lf 5033517067) (lf 5033517067)) (node (lf 35738222026781) (lf 1116998268757835840) (lf 35738222026781) (lf 35738222026781)) (node (lf 8389369947) (lf 1044949469739221000) (lf 8389369947) (lf 8389369947)) (lf 3195179)) (node (node (lf 14429642899) (lf 85770229088284) (lf 14429642899) (lf 14429642899)) (node (lf 8486466157489704943750) (lf 1080981566635507798) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108807456308923179341512744) (lf 8117450179329202356244) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3342697)) (node (node (lf 270353) (lf 837765192095268910) (lf 270353) (lf 270353)) (node (lf 8191291231262545068174) (lf 122609103093802) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727329300565) (lf 945857082723811384) (lf 68727329300565) (lf 68727329300565)) (lf 13087244340)) (node (node (lf 133602945163411) (lf 963875879145439284) (lf 133602945163411) (lf 133602945163411)) (node (lf 64327672045637) (lf 1044957723861254236) (lf 64327672045637) (lf 64327672045637)) (node (lf 1056887) (lf 1098999263142838360) (lf 1056887) (lf 1056887)) (lf 92364077334544))) (node (node (node (lf 5301739535) (lf 1080983764853276688) (lf 5301739535) (lf 5301739535)) (node (lf 1564847) (lf 1080969472007602240) (lf 1564847) (lf 1564847)) (node (lf 14832795804) (lf 101160975794188) (lf 14832795804) (lf 14832795804)) (lf 3375425)) (node (node (lf 6107127827) (lf 7822203205952626606120) (lf 6107127827) (lf 6107127827)) (node (lf 48933166948361) (lf 134155384815624) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925227) (lf 828753594928267302) (lf 1925227) (lf 1925227)) (lf 3359103)) (node (node (lf 100616656707719) (lf 837765193303277614) (lf 100616656707719) (lf 100616656707719)) (node (lf 5436448785) (lf 105015708975160) (lf 5436448785) (lf 5436448785)) (node (lf 16712130743) (lf 111056580591676) (lf 16712130743) (lf 16712130743)) (lf 1080971125838446656)) (node (node (lf 31339772796967) (lf 1117024657037197364) (lf 31339772796967) (lf 31339772796967)) (node (lf 990909030104334484) (lf 91262283989000) (lf 990909030104334484) (lf 990909030104334484)) (lf 1958111) (lf 100059182432272))))) (node (node (node (node (node (lf 90119) (lf 113254932578320) (lf 90119) (lf 90119)) (node (lf 101717107957927) (lf 7822284278442500816950) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106587207) (lf 936839987327189000) (lf 48934106587207) (lf 48934106587207)) (lf 8658067521)) (node (node (lf 13892706439) (lf 756690502795198492) (lf 13892706439) (lf 13892706439)) (node (lf 140750441922744) (lf 1117002666804346952) (lf 140750441922744) (lf 140750441922744)) (node (lf 8657805401) (lf 114354578489356) (lf 8657805401) (lf 8657805401)) (lf 3547567)) (node (node (lf 12550627475) (lf 900812289283096616) (lf 12550627475) (lf 12550627475)) (node (lf 57730333745161) (lf 105015708942348) (lf 57730333745161) (lf 57730333745161)) (node (lf 16846250187) (lf 990883183661121574) (lf 16846250187) (lf 16846250187)) (lf 3539327)) (node (node (lf 819750800968704134) (lf 864786791067549742) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 7583965201) (lf 122608700391484) (lf 7583965201) (lf 7583965201)) (node (lf 16577650871) (lf 1044949469739221052) (lf 16577650871) (lf 16577650871)) (lf 963880284506996808))) (node (node (node (lf 1409359877) (lf 102259682131984) (lf 1409359877) (lf 1409359877)) (node (lf 66524816023607) (lf 8043645209526441345082) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120901719) (lf 101160975794184) (lf 8120901719) (lf 8120901719)) (lf 3293443)) (node (node (lf 10403094675) (lf 900805692213329948) (lf 10403094675) (lf 10403094675)) (node (lf 97926681115941660810297348) (lf 954876376337989708) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 990906273405468684) (lf 1990891) (lf 1990891)) (lf 3457357)) (node (node (lf 990879889489084564) (lf 7379562412976084877352) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 99740291233316286277107722) (lf 882810540257738772) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 8855513644349823500462) (lf 9002839868166017318962) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 963877533110681628)) (node (node (lf 127555698237606) (lf 981880382318805038) (lf 127555698237606) (lf 127555698237606)) (node (lf 133605092925651) (lf 1044942878508122180) (lf 133605092925651) (lf 133605092925651)) (node (lf 141303956283625) (lf 8560199085085080240196) (lf 141303956283625) (lf 141303956283625)) (lf 981901280086278228))) (node (node (node (lf 891803995751956615) (lf 109956263641104) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 1116998273120780456) (lf 7822320312737077985344) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 121510733373595) (lf 1044942872669356040) (lf 121510733373595) (lf 121510733373595)) (lf 3375389)) (node (node (lf 10537312389) (lf 8855301932278463594524) (lf 10537312389) (lf 10537312389)) (node (lf 127007486189767) (lf 136347764326476) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040911047) (lf 9002812830075578630164) (lf 16040911047) (lf 16040911047)) (lf 3473761)) (node (node (lf 1826971) (lf 1116985074618302504) (lf 1826971) (lf 1826971)) (node (lf 1695823) (lf 122606687289382) (lf 1695823) (lf 1695823)) (node (lf 16443662515) (lf 101160975827000) (lf 16443662515) (lf 16443662515)) (lf 1080971124630487086)) (node (node (lf 4362412049) (lf 900819985864507444) (lf 4362412049) (lf 4362412049)) (node (lf 64327672045651) (lf 122609505861712) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315707) (lf 9003056051943247773766) (lf 16846315707) (lf 16846315707)) (lf 900805692213133328))) (node (node (node (lf 42332338626571) (lf 1080977167783411728) (lf 42332338626571) (lf 42332338626571)) (node (lf 35738221977629) (lf 8043735284817523802176) (lf 35738221977629) (lf 35738221977629)) (node (lf 6241820749) (lf 1044956066809085960) (lf 6241820749) (lf 6241820749)) (lf 3424565)) (node (node (lf 12416458901) (lf 8043744272225569259548) (lf 12416458901) (lf 12416458901)) (node (lf 40136939708425) (lf 105014500835336) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789404873) (lf 9002920916466635718676) (lf 132506789404873) (lf 132506789404873)) (lf 3252619)) (node (node (lf 319523) (lf 954858784151732270) (lf 319523) (lf 319523)) (node (lf 5436465229) (lf 127558314950698) (lf 5436465229) (lf 5436465229)) (node (lf 136355885498580) (lf 936856480001851452) (lf 136355885498580) (lf 136355885498580)) (lf 878307492936286266)) (node (node (lf 133053390676114) (lf 109956263641140) (lf 133053390676114) (lf 133053390676114)) (node (lf 102762974726248130400518164) (lf 4026630152) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 2105591) (lf 819750793317302288)))) (node (node (node (node (lf 1106053) (lf 136347495333904) (lf 1106053) (lf 1106053)) (node (lf 135802102669479) (lf 864791192335286326) (lf 135802102669479) (lf 135802102669479)) (node (lf 12618104419557713788998) (lf 1098969576328445960) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 1056881)) (node (node (lf 44531361882121) (lf 756690504405811228) (lf 44531361882121) (lf 44531361882121)) (node (lf 565315) (lf 7896161336625625464904) (lf 565315) (lf 565315)) (node (lf 1585337443753328672) (lf 127550328635404) (lf 1585337443753328672) (lf 1585337443753328672)) (lf 3293509)) (node (node (lf 14698373275) (lf 981877083783725096) (lf 14698373275) (lf 14698373275)) (node (lf 114912455614661) (lf 122608700391436) (lf 114912455614661) (lf 114912455614661)) (node (lf 7584211051) (lf 891803991590617126) (lf 7584211051) (lf 7584211051)) (lf 13086654480)) (node (node (lf 1384489) (lf 9150449847353957941294) (lf 1384489) (lf 1384489)) (node (lf 16107839694) (lf 122609640030268) (lf 16107839694) (lf 16107839694)) (node (lf 66528306077785) (lf 1098993765584617532) (lf 66528306077785) (lf 66528306077785)) (lf 116553870311459))) (node (node (node (lf 1220741) (lf 1080966172666970128) (lf 1220741) (lf 1220741)) (node (lf 66524279119913) (lf 900822185156345914) (lf 66524279119913) (lf 66524279119913)) (node (lf 66526426865737) (lf 107756703416328) (lf 66526426865737) (lf 66526426865737)) (lf 3227913)) (node (node (lf 14161207443) (lf 1116978477548339228) (lf 14161207443) (lf 14161207443)) (node (lf 954873085387358340) (lf 113258019799116) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7852597349) (lf 120952453791756) (lf 7852597349) (lf 7852597349)) (lf 3490127)) (node (node (lf 270359) (lf 9150449844055423057960) (lf 270359) (lf 270359)) (node (lf 1053955576127045770) (lf 105013293285396) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194345) (lf 1098976173398392882) (lf 16175194345) (lf 16175194345)) (lf 107213658423336)) (node (node (lf 3154468903) (lf 9150512897748741242926) (lf 3154468903) (lf 3154468903)) (node (lf 133605092909203) (lf 1004413780866187334) (lf 133605092909203) (lf 133605092909203)) (node (lf 1153058410315284712) (lf 8117513256112264724548) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 981902379597906006))) (node (node (node (lf 9740205138888510980100) (lf 981894675969933328) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 94905178124558541550665754) (lf 9150485886046581620800) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8191345281055680184474) (lf 1044943972181000200) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3359007)) (node (node (lf 1237015) (lf 8855337961075482624028) (lf 1237015) (lf 1237015)) (node (lf 127007083520135) (lf 8043744303011894837332) (lf 127007083520135) (lf 127007083520135)) (node (lf 15503777959) (lf 936830091722719252) (lf 15503777959) (lf 15503777959)) (lf 3162467)) (node (node (lf 1826959) (lf 9150539916047970631720) (lf 1826959) (lf 1826959)) (node (lf 12322785372643846045710) (lf 1044957720237375526) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 16846315699) (lf 882806687940509752) (lf 16846315699) (lf 16846315699)) (lf 107215269134388)) (node (node (lf 1369129474180055056) (lf 954865381221548084) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 64327135158293) (lf 1044957723190165586) (lf 64327135158293) (lf 64327135158293)) (node (lf 1130536563082215610) (lf 1044949469739286608) (lf 1130536563082215610) (lf 1130536563082215610)) (lf 1116978477548142608))) (node (node (node (lf 42333143965709) (lf 1080980466318344208) (lf 42333143965709) (lf 42333143965709)) (node (lf 532543) (lf 8855401031261475225664) (lf 532543) (lf 532543)) (node (lf 6241755165) (lf 91263491948556) (lf 6241755165) (lf 6241755165)) (lf 3277113)) (node (node (lf 12349259924) (lf 1080949680798302236) (lf 12349259924) (lf 12349259924)) (node (lf 57730333745223) (lf 122608700391432) (lf 57730333745223) (lf 57730333745223)) (node (lf 132506789159081) (lf 9002956945263654748180) (lf 132506789159081) (lf 132506789159081)) (lf 3187075)) (node (node (lf 1376388) (lf 95665833541678) (lf 1376388) (lf 1376388)) (node (lf 44535523123217) (lf 1004413779524010034) (lf 44535523123217) (lf 44535523123217)) (node (lf 16645005524) (lf 1044942872669356092) (lf 16645005524) (lf 16645005524)) (lf 107214866972730)) (node (node (lf 33538661834773) (lf 116553870311476) (lf 33538661834773) (lf 33538661834773)) (node (lf 117112149942421) (lf 120952453169160) (lf 117112149942421) (lf 117112149942421)) (lf 2056439) (lf 95662612267024)))) (node (node (node (node (lf 1138823) (lf 100060658843664) (lf 1138823) (lf 1138823)) (node (lf 9076653869361651925142) (lf 9150485880549023481910) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 118211661586583) (lf 882803388063301640) (lf 118211661586583) (lf 118211661586583)) (lf 17249018049)) (node (node (lf 82209907356971112272592904) (lf 6862972507520915324956) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1614019) (lf 8855401035659521736776) (lf 1614019) (lf 1614019)) (node (lf 876645) (lf 1044942872669356044) (lf 876645) (lf 876645)) (lf 3342663)) (node (node (lf 51131384569869) (lf 7084369471799921393704) (lf 51131384569869) (lf 51131384569869)) (node (lf 114362699792580) (lf 12818513932) (lf 114362699792580) (lf 114362699792580)) (node (lf 16175194343) (lf 8560280133385698639910) (lf 16175194343) (lf 16175194343)) (lf 117660831105040)) (node (node (lf 57727112241161) (lf 7896107279136445759534) (lf 57727112241161) (lf 57727112241161)) (node (lf 50033618231379) (lf 127556167467068) (lf 50033618231379) (lf 50033618231379)) (node (lf 113643749955258445950943288) (lf 1044956066809086012) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 117660831105100))) (node (node (node (lf 2617319431) (lf 105558217064464) (lf 2617319431) (lf 2617319431)) (node (lf 136902151184567) (lf 1080966172667117626) (lf 136902151184567) (lf 136902151184567)) (node (lf 51133398278219) (lf 120952453562376) (lf 51133398278219) (lf 51133398278219)) (lf 3178765)) (node (node (lf 7748434236364146507923) (lf 8043618171436002656284) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 47834058006599) (lf 116556554731596) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047274567) (lf 1098999263142838284) (lf 7047274567) (lf 7047274567)) (lf 3424599)) (node (node (lf 1319067) (lf 8855337967672552390696) (lf 1319067) (lf 1319067)) (node (lf 42336231399437) (lf 1099000914557960212) (lf 42336231399437) (lf 42336231399437)) (node (lf 17248952529) (lf 9002902918560800620594) (lf 17248952529) (lf 17248952529)) (lf 963877533915988008)) (node (node (lf 130854635823246) (lf 8855401021365870575662) (lf 130854635823246) (lf 130854635823246)) (node (lf 8929206032956583854226) (lf 1099000917913403462) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1153058410315186360) (lf 1098986069003272260) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 1117012567442522202))) (node (node (node (lf 9740205152083120300036) (lf 113254932774928) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1126004372998078618) (lf 963875879145537600) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1810525) (lf 1044946171204288520) (lf 1810525) (lf 1810525)) (lf 3227943)) (node (node (lf 1499287) (lf 963856087936237596) (lf 1499287) (lf 1499287)) (node (lf 7896134315035445444742) (lf 981901275321548884) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500509225) (lf 7305793440084505690132) (lf 66527500509225) (lf 66527500509225)) (lf 3178857)) (node (node (lf 4362346525) (lf 9150666016837537234984) (lf 4362346525) (lf 4362346525)) (node (lf 131405666967751) (lf 12818284586) (lf 131405666967751) (lf 131405666967751)) (node (lf 68727597867093) (lf 936849883469054008) (lf 68727597867093) (lf 68727597867093)) (lf 119859854393396)) (node (node (lf 30240126951443) (lf 105558217064500) (lf 30240126951443) (lf 30240126951443)) (node (lf 64327403610181) (lf 127558314950744) (lf 64327403610181) (lf 64327403610181)) (node (lf 114852675792889672658288700) (lf 1098993765584666706) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 819747494782369808))) (node (node (node (lf 9887797112474035109892) (lf 1080981565829988368) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1581247) (lf 9150566950839874437184) (lf 1581247) (lf 1581247)) (node (lf 121510733455517) (lf 1098976173398310924) (lf 121510733455517) (lf 121510733455517)) (lf 3506491)) (node (node (lf 1946378251) (lf 7084333443002902364200) (lf 1946378251) (lf 1946378251)) (node (lf 57729796874309) (lf 127556167467016) (lf 57729796874309) (lf 57729796874309)) (node (lf 1080992019110232232) (lf 9003056024455457079316) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3416479)) (node (node (lf 100617059377319) (lf 9150404811357684154414) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436448841) (lf 1044940128856637490) (lf 5436448841) (lf 5436448841)) (node (lf 16712130803) (lf 990900775847247932) (lf 16712130803) (lf 16712130803)) (lf 954870336271843392)) (node (node (lf 64325524299797) (lf 963886874261880884) (lf 64325524299797) (lf 64325524299797)) (node (lf 134705007206549) (lf 891794094777597960) (lf 134705007206549) (lf 134705007206549)) (lf 2023663) (lf 1080959575597105168)))) (node (node (node (node (lf 1597587) (lf 1080963973643681808) (lf 1597587) (lf 1597587)) (node (lf 35737953558581) (lf 864793388137316410) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108007568553853078) (lf 1098976173398310920) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3187075)) (node (node (lf 5570207763) (lf 9150368772665060474908) (lf 5570207763) (lf 5570207763)) (node (lf 1613893) (lf 9150566955237920948296) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 111056580591628) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3260747)) (node (node (lf 85837127663781805736230924) (lf 7379535391378320605224) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1663051) (lf 127558314950668) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 120952453562410) (lf 16040943791) (lf 16040943791)) (lf 878307490923020316)) (node (node (lf 12416524455) (lf 900815591307804718) (lf 12416524455) (lf 12416524455)) (node (lf 50033618214931) (lf 936856480001851455) (lf 50033618214931) (lf 50033618214931)) (node (lf 113643749955257345633878072) (lf 891820484265033796) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 954876383787122766))) (node (node (node (lf 13355835527) (lf 981890277923356688) (lf 13355835527) (lf 13355835527)) (node (lf 12953526441) (lf 981886981670387770) (lf 12953526441) (lf 12953526441)) (node (lf 12765696388745191309338) (lf 909834881834975240) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3326221)) (node (node (lf 10182981059645083369476) (lf 864776895462899740) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 47834057990151) (lf 1117012562409111628) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040927463) (lf 1098959680723828756) (lf 16040927463) (lf 16040927463)) (lf 3318163)) (node (node (lf 1826977) (lf 954855485617045544) (lf 1826977) (lf 1826977)) (node (lf 51132458639373) (lf 122606687060006) (lf 51132458639373) (lf 51132458639373)) (node (lf 7718199347) (lf 9003056040948131495986) (lf 7718199347) (lf 7718199347)) (lf 107214061076526)) (node (node (lf 7583686697) (lf 9150666020136072118318) (lf 7583686697) (lf 7583686697)) (node (lf 48933972369477) (lf 1004423676739420234) (lf 48933972369477) (lf 48933972369477)) (node (lf 8389615707) (lf 909835982286176326) (lf 8389615707) (lf 8389615707)) (lf 136352529088632))) (node (node (node (lf 13624270987) (lf 131948912148496) (lf 13624270987) (lf 13624270987)) (node (lf 68723839311931) (lf 105561438388288) (lf 68723839311931) (lf 68723839311931)) (node (lf 6241869853) (lf 1098993765584617480) (lf 6241869853) (lf 6241869853)) (lf 3244331)) (node (node (lf 12282159239) (lf 7896134290838605381660) (lf 12282159239) (lf 12282159239)) (node (lf 1646665) (lf 1117012562677792858) (lf 1646665) (lf 1646665)) (node (lf 108807751456828358694338600) (lf 8560172037099036901396) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3285391)) (node (node (lf 532513) (lf 864786790262145070) (lf 532513) (lf 532513)) (node (lf 8781650092566125297806) (lf 122609640030250) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727329169461) (lf 990893079266000952) (lf 68727329169461) (lf 68727329169461)) (lf 900827140072210486)) (node (node (lf 133603213598867) (lf 981890277923356724) (lf 133603213598867) (lf 133603213598867)) (node (lf 51132995510293) (lf 1099000919389798492) (lf 51132995510293) (lf 51132995510293)) (node (lf 1056879) (lf 1099005860212703320) (lf 1056879) (lf 1056879)) (lf 954855485616750608))) (node (node (node (lf 5301985295) (lf 119855089664016) (lf 5301985295) (lf 5301985295)) (node (lf 1581121) (lf 1116998269026631744) (lf 1581121) (lf 1581121)) (node (lf 1827035) (lf 990893079265738764) (lf 1827035) (lf 1827035)) (lf 3408193)) (node (node (lf 10537361555) (lf 8855220874082240544808) (lf 10537361555) (lf 10537361555)) (node (lf 57729259970569) (lf 122605478772748) (lf 57729259970569) (lf 57729259970569)) (node (lf 7181262891) (lf 828753596807315494) (lf 7181262891) (lf 7181262891)) (lf 3383707)) (node (node (lf 127005875314855) (lf 8855274920576303972398) (lf 127005875314855) (lf 127005875314855)) (node (lf 62127843418129) (lf 882810542673657912) (lf 62127843418129) (lf 62127843418129)) (node (lf 16577880279) (lf 1044946171204288572) (lf 16577880279) (lf 16577880279)) (lf 1116999922857476160)) (node (node (lf 93696104730989123407855654) (lf 136347764326452) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098999269653364884) (lf 828753594659684360) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 9445859000902036996286) (lf 102258474123280))))) (node (node (node (node (node (lf 155655) (lf 116553870114832) (lf 155655) (lf 155655)) (node (lf 101717107957911) (lf 7896071254737473241142) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426915254343) (lf 91265370996744) (lf 65426915254343) (lf 65426915254343)) (lf 8658034801)) (node (node (lf 13892968591) (lf 6862945485923151052828) (lf 13892968591) (lf 13892968591)) (node (lf 140750441922720) (lf 109959484899400) (lf 140750441922720) (lf 140750441922720)) (node (lf 6241853473) (lf 115454224334860) (lf 6241853473) (lf 6241853473)) (lf 3178821)) (node (node (lf 14698111123) (lf 92364077432872) (lf 14698111123) (lf 14698111123)) (node (lf 99135754527527676485877828) (lf 12818284556) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1974507) (lf 1044926379994873894) (lf 1974507) (lf 1974507)) (lf 107215269134371)) (node (node (lf 1035923583082487942) (lf 7822284274044454305838) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 132505178595529) (lf 122608834625596) (lf 132505178595529) (lf 132505178595529)) (node (lf 9150697582724241866934) (lf 1098992666072973372) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 981894683016511560))) (node (node (node (lf 4630585349) (lf 927843783054671888) (lf 4630585349) (lf 4630585349)) (node (lf 66524279136297) (lf 8855301948771138011194) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526426882121) (lf 990893079265738760) (lf 66526426882121) (lf 66526426882121)) (lf 3326211)) (node (node (lf 12013707411) (lf 85767007666204) (lf 12013707411) (lf 12013707411)) (node (lf 97926681115943859833552900) (lf 963883575726948428) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925315) (lf 115454627168268) (lf 1925315) (lf 1925315)) (lf 3359055)) (node (node (lf 120957017759898) (lf 864783492532666408) (lf 120957017759898) (lf 120957017759898)) (node (lf 99740291233317385788735498) (lf 1004410478975811604) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974385) (lf 97862440943666) (lf 1974385) (lf 1974385)) (lf 1116999920441557020)) (node (node (lf 10994520702000933650442) (lf 1080959575597350958) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 133605361361107) (lf 1044957722250641476) (lf 133605361361107) (lf 133605361361107)) (node (lf 141303956283577) (lf 936856480538820676) (lf 141303956283577) (lf 141303956283577)) (lf 1080980471888609364))) (node (node (node (lf 40133315338247) (lf 927851479636181008) (lf 40133315338247) (lf 40133315338247)) (node (lf 1531963) (lf 7896107289032050409536) (lf 1531963) (lf 1531963)) (node (lf 138003542139035) (lf 1098986069003108360) (lf 138003542139035) (lf 138003542139035)) (lf 3391773)) (node (node (lf 14295474325) (lf 9150449837458353291292) (lf 14295474325) (lf 14295474325)) (node (lf 113812943986823) (lf 7896161339924160348238) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040911015) (lf 828743699323617300) (lf 16040911015) (lf 16040911015)) (lf 3490145)) (node (node (lf 1237135) (lf 92367298854952) (lf 1237135) (lf 1237135)) (node (lf 44535523139655) (lf 990896932522786854) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577880275) (lf 1044936275599523896) (lf 16577880275) (lf 16577880275)) (lf 1116999921649516590)) (node (node (lf 7583834153) (lf 864793387331960884) (lf 7583834153) (lf 7583834153)) (node (lf 51132995624981) (lf 1044957723055947856) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846250203) (lf 8117504252211544850506) (lf 16846250203) (lf 16846250203)) (lf 85767007469584))) (node (node (node (lf 42333143932939) (lf 1117005965339246608) (lf 42333143932939) (lf 42333143932939)) (node (lf 68723839311925) (lf 8855392024062220468288) (lf 68723839311925) (lf 68723839311925)) (node (lf 8389369941) (lf 1098999263142838280) (lf 8389369941) (lf 8389369941)) (lf 3359031)) (node (node (lf 101165808402580) (lf 8855401011470265925660) (lf 101165808402580) (lf 101165808402580)) (node (lf 48933703852103) (lf 105015708942344) (lf 48933703852103) (lf 48933703852103)) (node (lf 132506789404841) (lf 9002947938064399990804) (lf 132506789404841) (lf 132506789404841)) (lf 3424633)) (node (node (lf 352291) (lf 963865983540690990) (lf 352291) (lf 352291)) (node (lf 44535523155985) (lf 105015306321970) (lf 44535523155985) (lf 44535523155985)) (node (lf 16645005554) (lf 945863679390810172) (lf 16645005554) (lf 16645005554)) (lf 954870335869190202)) (node (node (lf 1089973376620322962) (lf 954873077803057204) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 121510330785989) (lf 107756703023112) (lf 121510330785989) (lf 121510330785989)) (lf 2105583) (lf 837765192095219728)))) (node (node (node (node (lf 1138821) (lf 8321925136) (lf 1138821) (lf 1138821)) (node (lf 135801968418983) (lf 900819986133090358) (lf 135801968418983) (lf 135801968418983)) (node (lf 12618104419557713788950) (lf 5905924104) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 8657969217)) (node (node (lf 2214731789) (lf 9150341751067296202780) (lf 2214731789) (lf 2214731789)) (node (lf 581699) (lf 8855392028460266979400) (lf 581699) (lf 581699)) (node (lf 1585337443753263136) (lf 134148203708428) (lf 1585337443753263136) (lf 1585337443753263136)) (lf 3342661)) (node (node (lf 1286173) (lf 1080956277062271016) (lf 1286173) (lf 1286173)) (node (lf 128106595147973) (lf 122608834625548) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449960527) (lf 990883183661350950) (lf 7449960527) (lf 7449960527)) (lf 107215269134352)) (node (node (lf 3825541159) (lf 864786794288775214) (lf 3825541159) (lf 3825541159)) (node (lf 131955422773448) (lf 12818513980) (lf 131955422773448) (lf 131955422773448)) (node (lf 66528306077753) (lf 120952453791804) (lf 66528306077753) (lf 66528306077753)) (lf 116561319460940))) (node (node (node (lf 13221666949) (lf 1116994970222805008) (lf 13221666949) (lf 13221666949)) (node (lf 66524816023593) (lf 7822320309438543102010) (lf 66524816023593) (lf 66524816023593)) (node (lf 8120901705) (lf 108856349261832) (lf 8120901705) (lf 8120901705)) (lf 3260681)) (node (node (lf 12013756563) (lf 85770228891676) (lf 12013756563) (lf 12013756563)) (node (lf 109964384813188) (lf 963886874261880908) (lf 109964384813188) (lf 109964384813188)) (node (lf 7047258181) (lf 127550328864780) (lf 7047258181) (lf 7047258181)) (lf 3162451)) (node (node (lf 221207) (lf 864783495753891880) (lf 221207) (lf 221207)) (node (lf 1053962173196812426) (lf 122605479329812) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194321) (lf 7748515314347014651954) (lf 16175194321) (lf 16175194321)) (lf 878301994170105896)) (node (node (lf 7449468967) (lf 8855392014166615818286) (lf 7449468967) (lf 7449468967)) (node (lf 8929206034056162730178) (lf 122608834773062) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9445854497302812360888) (lf 9002956971651933814852) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 1080981571400237142))) (node (node (node (lf 79791760605864921497911300) (lf 1080973869248479248) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 138001260109979) (lf 900825486912454720) (lf 138001260109979) (lf 138001260109979)) (node (lf 9224371956933029675162) (lf 1098987168514752520) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3490079)) (node (node (lf 5838921751) (lf 9150485866255372320796) (lf 5838921751) (lf 5838921751)) (node (lf 127008023109831) (lf 9150548947436481200212) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076870068535266164902) (lf 81369766526996) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3228003)) (node (node (lf 8191210140627507527822) (lf 954855488301465640) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12322920481182758551566) (lf 1098983323579875366) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16309182643) (lf 7674737348549831868472) (lf 16309182643) (lf 16309182643)) (lf 109964249595956)) (node (node (lf 1369155862459121680) (lf 1116994970222805044) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 51133264076869) (lf 1099000918718709842) (lf 51133264076869) (lf 51133264076869)) (node (lf 68727329235005) (lf 1098992666073038928) (lf 68727329235005) (lf 68727329235005)) (lf 85770228695056))) (node (node (node (lf 9887580933094851559428) (lf 1117009263874179088) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 516155) (lf 9150548936441364922432) (lf 516155) (lf 516155)) (node (lf 8389369885) (lf 91265370996748) (lf 8389369885) (lf 8389369885)) (lf 3359035)) (node (node (lf 12349341846) (lf 1116978477817331740) (lf 12349341846) (lf 12349341846)) (node (lf 48933166964745) (lf 122609103093768) (lf 48933166964745) (lf 48933166964745)) (node (lf 136904835670185) (lf 990873288056700948) (lf 136904835670185) (lf 136904835670185)) (lf 3219847)) (node (node (lf 1368103) (lf 6863008546213539004462) (lf 1368103) (lf 1368103)) (node (lf 7583965263) (lf 1004418177570586674) (lf 7583965263) (lf 7583965263)) (node (lf 8121147479) (lf 1098986069003108412) (lf 8121147479) (lf 8121147479)) (lf 900827140743299136)) (node (node (lf 64325524299827) (lf 131948912148532) (lf 64325524299827) (lf 64325524299827)) (node (lf 134704470319253) (lf 127550328242184) (lf 134704470319253) (lf 134704470319253)) (lf 2056431) (lf 954858784151683088)))) (node (node (node (node (lf 1204359) (lf 927841584031383568) (lf 1204359) (lf 1204359)) (node (lf 9076653869361651826838) (lf 1080963973643862070) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568553951430) (lf 891810587452260360) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 17248952513)) (node (node (lf 1204243) (lf 7084333436405832597532) (lf 1204243) (lf 1204243)) (node (lf 1630403) (lf 9150548940839411433544) (lf 1630403) (lf 1630403)) (node (lf 876647) (lf 1098986069003108364) (lf 876647) (lf 876647)) (lf 3424585)) (node (node (lf 85837127537679366701088780) (lf 819747496258879528) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 127556839325892) (lf 14965997580) (lf 127556839325892) (lf 127556839325892)) (node (lf 16175194319) (lf 9003056034351061729318) (lf 16175194319) (lf 16175194319)) (lf 131954482479120)) (node (node (lf 3825541129) (lf 8043681231726390607918) (lf 3825541129) (lf 3825541129)) (node (lf 63227757764691) (lf 127558314950716) (lf 63227757764691) (lf 63227757764691)) (node (lf 113643749955258445950812216) (lf 1098999263142838332) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 119859854393420))) (node (node (node (lf 4764803079) (lf 927847081589604368) (lf 4764803079) (lf 4764803079)) (node (lf 12416639145) (lf 1116994970222952506) (lf 12416639145) (lf 12416639145)) (node (lf 67626206978123) (lf 127550328635400) (lf 67626206978123) (lf 67626206978123)) (lf 3195149)) (node (node (lf 1220629) (lf 9150422815860589019164) (lf 1220629) (lf 1220629)) (node (lf 43435608825863) (lf 981902372551442508) (lf 43435608825863) (lf 43435608825863)) (node (lf 7047274535) (lf 1099005860212703244) (lf 7047274535) (lf 7047274535)) (lf 3178841)) (node (node (lf 1319063) (lf 9150485872852442087464) (lf 1319063) (lf 1319063)) (node (lf 51132458688525) (lf 105014500868134) (lf 51132458688525) (lf 51132458688525)) (node (lf 1153054011731804368) (lf 9002947954557074407474) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 1080971124227833896)) (node (node (lf 1071961176664227982) (lf 9150548926545760272430) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8929206034056095482002) (lf 1004417079669555274) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153058410180968632) (lf 8560280149878373056580) (lf 1153058410180968632) (lf 1153058410180968632)) (lf 119859854671962))) (node (node (node (lf 2885787659) (lf 116553870311440) (lf 2885787659) (lf 2885787659)) (node (lf 137451705688218) (lf 981890277923455040) (lf 137451705688218) (lf 137451705688218)) (node (lf 6241869909) (lf 114355115524104) (lf 6241869909) (lf 6241869909)) (lf 3260711)) (node (node (lf 1761431) (lf 981870486714155036) (lf 1761431) (lf 1761431)) (node (lf 8486430125394151096454) (lf 1117009264142909524) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807751488355205487820872) (lf 7748515297854340235284) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3211625)) (node (node (lf 270365) (lf 1116985074887098408) (lf 270365) (lf 270365)) (node (lf 114912858267791) (lf 107764957872170) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727597867061) (lf 8560226100085774745656) (lf 68727597867061) (lf 68727597867061)) (lf 131954482479156)) (node (node (lf 102816619585683) (lf 927847081589604404) (lf 102816619585683) (lf 102816619585683)) (node (lf 48933972254741) (lf 134153237332056) (lf 48933972254741) (lf 48933972254741)) (node (lf 14020102025499227422780) (lf 9003002015344788996178) (lf 14020102025499227422780) (lf 14020102025499227422780)) (lf 864783491727163408))) (node (node (node (lf 9887797112474236461060) (lf 1117010363385823248) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1564859) (lf 981890280205271104) (lf 1564859) (lf 1564859)) (node (lf 14832845012) (lf 101159096745996) (lf 14832845012) (lf 14832845012)) (lf 3522875)) (node (node (lf 3959660571) (lf 7379481348182792060968) (lf 3959660571) (lf 3959660571)) (node (lf 44535120437257) (lf 127558314950664) (lf 44535120437257) (lf 44535120437257)) (node (lf 1117020816129196200) (lf 801731997163995174) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3506557)) (node (node (lf 96218610196615) (lf 819750798014988334) (lf 96218610196615) (lf 96218610196615)) (node (lf 44535388905489) (lf 1044957721042681906) (lf 44535388905489) (lf 44535388905489)) (node (lf 16712130791) (lf 936859778536783932) (lf 16712130791) (lf 16712130791)) (lf 963877535526600768)) (node (node (lf 11363464596172608782356) (lf 116556554731572) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 134704470204565) (lf 1044916484389896200) (lf 134704470204565) (lf 134704470204565)) (lf 2023647) (lf 1116988373152940048)))) (node (node (node (node (lf 873778601320824964) (lf 1116992771199516688) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 31339772813353) (lf 7600923351756606799930) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076798001593970114710) (lf 101159096745992) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3195139)) (node (node (lf 5570224147) (lf 783712105391308828) (lf 5570224147) (lf 5570224147)) (node (lf 46734412161093) (lf 9150666034429723279432) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 990902974870536204) (lf 1925351) (lf 1925351)) (lf 3342667)) (node (node (lf 121506572230805) (lf 837761894768394280) (lf 121506572230805) (lf 121506572230805)) (node (lf 50033081294923) (lf 134153237331980) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911055) (lf 134148203708458) (lf 16040911055) (lf 16040911055)) (lf 900827138327379996)) (node (node (lf 15637749927) (lf 927837185985052718) (lf 15637749927) (lf 15637749927)) (node (lf 102158438002440724053245970) (lf 1004418178778546244) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 136905775554793) (lf 8560181070686570725444) (lf 136905775554793) (lf 136905775554793)) (lf 963883583041880142))) (node (node (node (lf 11208417415) (lf 1080969471201902608) (lf 11208417415) (lf 11208417415)) (node (lf 136902151184553) (lf 1116994970491748410) (lf 136902151184553) (lf 136902151184553)) (node (lf 121510733439179) (lf 936856480001851400) (lf 121510733439179) (lf 121510733439179)) (lf 3457297)) (node (node (lf 10537312403) (lf 7822284264148849655836) (lf 10537312403) (lf 10537312403)) (node (lf 98531217785703672605851654) (lf 119855089664076) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577798375) (lf 7674647256766074994708) (lf 16577798375) (lf 16577798375)) (lf 3375457)) (node (node (lf 1269911) (lf 963862685006004264) (lf 1269911) (lf 1269911)) (node (lf 12249052440094493458500) (lf 882810541465698342) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16577896691) (lf 882806686598266936) (lf 16577896691) (lf 16577896691)) (lf 878307492130979886)) (node (node (lf 4362461201) (lf 1080959576402952238) (lf 4362461201) (lf 4362461201)) (node (lf 64327403610195) (lf 1044957722653294666) (lf 64327403610195) (lf 64327403610195)) (node (lf 8389615675) (lf 936857580050448454) (lf 8389615675) (lf 8389615675)) (lf 783712100156669968))) (node (node (node (lf 13624369291) (lf 136347495530512) (lf 13624369291) (lf 13624369291)) (node (lf 33539064504349) (lf 8855365002464456196160) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725718605909) (lf 120952453791752) (lf 68725718605909) (lf 68725718605909)) (lf 3326251)) (node (node (lf 14429642887) (lf 9150512887853136592924) (lf 14429642887) (lf 14429642887)) (node (lf 44535120453701) (lf 122608700391487) (lf 44535120453701) (lf 44535120453701)) (node (lf 108807751488355205487591464) (lf 9002893894868871446548) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3441009)) (node (node (lf 1319069) (lf 900815587817979950) (lf 1319069) (lf 1319069)) (node (lf 8781650092566125265038) (lf 12818513962) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 112434676557187077582389332) (lf 1044936275599753272) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 954870335600754742)) (node (node (lf 102266796662930) (lf 1080969471201902644) (lf 102266796662930) (lf 102266796662930)) (node (lf 64327672045589) (lf 1099005867393450088) (lf 64327672045589) (lf 64327672045589)) (lf 1007735) (lf 1080956277062172688))) (node (node (node (lf 11745222795) (lf 1117024657037197328) (lf 11745222795) (lf 11745222795)) (node (lf 4362575929) (lf 927851479636213832) (lf 4362575929) (lf 4362575929)) (node (lf 1827031) (lf 1098979471933243404) (lf 1827031) (lf 1827031)) (lf 3440961)) (node (node (lf 10537361547) (lf 9150368779262130241576) (lf 10537361547) (lf 10537361547)) (node (lf 57730333810761) (lf 105014500835340) (lf 57730333810761) (lf 57730333810761)) (node (lf 1958123) (lf 8560118003799113007142) (lf 1958123) (lf 1958123)) (lf 3408255)) (node (node (lf 127004935774343) (lf 9150422825756193669166) (lf 127004935774343) (lf 127004935774343)) (node (lf 7583965257) (lf 936853738202202168) (lf 7583965257) (lf 7583965257)) (node (lf 16577880247) (lf 1098989367538040892) (lf 16577880247) (lf 16577880247)) (lf 107215269625920)) (node (node (lf 93696104730989123407855638) (lf 7084387493895012302902) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098995421161226388) (lf 91263491948552) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 2105473) (lf 105557411659792))))))
set_option maxRecDepth 524288 in
private def p19062 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc8a101c271040507f613881fc849709bc125468584da377a140c26d05010a8e14682a2854f0a34153439f85260e7a15fc28f057d1a0e34286828cef1a1433b466b8d0a19aa099c6c90265192636486488cf31b24356400b8cf2002a31ec6790c7918ce33c86328c4b1af431246ab8dc21aaa34cc6e10d311ace37486b28ccb1ba433246b58dd21ad234bc6e90d2d1b8e37a86f28d771bd435d46a38dea1a8a338c6f50ce11b3e37e86ce8c4f1bf431346b98dfa1ae2353c6fd0d4d19be37e866e8ccf1bf433346dd8dba1b8a336c6dd0cd9198e37286628c731b9431c46cd8dda1b3230dc6ed0c351abe37686ae8bc31c142f046fb8dfe1782369c7030bc11b4638085e08d9f1bec2f0449d8d9e1272366c6cd0939193e369849c8c9b1b4424e41338c9e04ca313c64d0265002e313800a8c4b1894005461f8c3e002a30dc61b0015191e0ab848f0d821bd432380f702321bcc2df85d50d7e1bf433781f104993a6601783f305610936137824c864b0a4419243a185260e8273dc15d1cf5397e14a8e5e9c8711fc7214e3382b638ca71fc4fd1c7d38ae2a78e2a8c570a3c3154e11852a384270dc47d1c35382613d8e08814b09dc05241b384f606ca1b0c48106c10abe14a82ae889711f422542ad852a0ab2158c29505610aae14a82aa86630a64198432b85320caa194c29906510d6e240835a86b312041ac435f89020d7a109c2790425085e13c8216843309e410c4e9784ee094a128c27704a10ede14d83b687630a6c1d842d9852e0b6220fc47f083d107623f841c883711fc20d421584f2085263ec07f18f90b6e14b82da85af0a5c16b42d3852e0b4a16ac29705a90cb614c832c865f0a6419743b585360ed220bc47f082d106623f8418850b09d4142428384ea0a0a229c47d08a5113e23e844e889b11f4226445188fa11426f9c2991be53a0e14b8e829cfb08ec73e43af85360eba320c47f0c81383613c8e0c8daf00bc36b41b58a3214da0c2c1850312131c0da4e9589e63a4e25085669d23035c07446698dd219a2747c15f01d13a3608081229d170614006816c9d1305841434e8782c60a1a742c043062d3a0e02184cd05b53a06041807f003d0a9614682a49cff128c00c81869cfb09e42bd80d5042939ee308848c9c470de47114e799cf20efc1ec83d519ad39e673c83cd0792336273ccce907c236aa1d9c29b0765399606b8e649cef0f346d64e7582ae1b2c08c864b8d0a192a739c5150a2612aa108c27901aa0842738c6c30dcf1ba43734e6f986e2fbc0888bf69cdb130c2794e6b99be36d41e08dae9cd333cc6dc83cb1bad0ece2a783b29ccf0a6c14a83fe9ccb11fc2c082c908390ece05983b284ab09dc12a4e63827e039a32fc6790cbd39865ff8bf102222f8272fc03105610ebe23e847f075d39760e1898c9cb70a6c05483b29cb30a6c1d946d989ba0144318c6d90d7a18c272bc0d5042d095e13b82569cab04040934e538c02155c2ea41b784f606da728c27502c20a0a727c4af09b9069e0b38057034d39360d98e4b8a4214742554431880a10c2150c28d054106ae0b3805703550d5618d831706aa0b6a6e1cdc31b660bc46ce4dc385fa0b946e14e4985fa12bc1524e47933629340df885097c702440498be29c8b17b42f185b498e3066c0c88c709c87035c20d4e41826a04fc0744e3f82ce016c0d5468d8d7a1a3271ec135027e03ba71dc03102d9190e33c86429bfb13346fe4e398172046271bc42b091938d630282809c6718341c2848e9c630a5c240847f05b516ae2d185ab0bf938be02d81a89c5b00b40b640f1837a071c3f440ed81da04dc0784e2b81660eda0ffc27103fd38a62db86889c4f009c1514e25852e00f404382da83b7007c06c81db0429388e1c2836f10a9045e24781171c431b0470fc6f50c8d387606b80ee851309d41444e1b8b860e9c2274e198d021b1e36486c69c2f03540b1823301dd385613b85c90a2617f2709c47d04ee172c2fe4e11805e0aba377c16d006200b420045698a9e02cc0f1412b8a7e12ac2bb8568825304a409a812a8c5712ec01c82c08b6f1bbc31545b38b6e17942d94e0f82be03aa706c58501c20852705c5310a5a17f2320c58501c2106a2d2c6dd0c81167e2cf85a50bf9382628c81b68417082c01fc03f0311381e0728e0581c6053a052c5c904a5028e05280a3029d380613d81b48d371204291836086bb12041ae46918dda1a6a30ec61d0d211a9637086a48daf0a5470046598dda1962358c0d7029d188e31186b08c43188436b46538dde194a701c29506220aba700c3f7056106c613d81b08ca31bb4328465d8dca197231fc6c50dc218fa06fc0db01be007a06cc0dd01b2007a6ffc0d301a2007a143c275050d37f602181889bf7029c0f14c7d8bd6179c0da491998fa08ac10e8229123131f663e8a0b043e24b263ec221045a2452435c86f084a21aa613cc7d0116309a6fcc0a71bef15140f14df582be03540774df381fe040c1974df1827205040934def85c60bf417c8c4a8e8b12840ec818a8e171c2c3bd87178e1e070c39f470b8e161d140df87169bdb029c00f84a903c937ae0e081cb0fcd379e6f3837906fe37a61c288449bcf379c42e83811505379e1ba8de586f6213a385c1c103961c2a01dc03b007e053a6f1c1c103961fda6f0c23701aa03b26efc15d0501) (ReplayFast.packedGroup 6 0x3d5e13185608743028429e83a09eab070c0b846eb8d061baa51eca3d08ba22e27a8c18f1ea13d4e13b82791e093d460d6827f0399014601a8050864b10d41924631809e18c426d4f4f804e0a94714804e89f713ec7a7819d1e89389e27e8e271c7d3d3e13c827b1d153d3624f85089e9712942844f418396070c4c34b4f806e1a3c31980509697072c0e18984968f067471649a1934206fc5294b3f906a1fb40e0885c967710d446b463784ee09e431b46938c461a4a59cc4cd0086062a57fc4e90b59079e13b82790166153c0f34ae58a06142227dc4fb15fe008c57244fb89f63d0a59bc9df037e25a231bc54503c117ae12d89d089f713ec5a7827904ee3c1459c827b04ea2cdc59d81ef0492271c4ad81bf0ff913ee7a08aff09f62cfc5a383f50ada15ac252850909d617ac2fc82430b6913ee57f8b3700ae13ec038808b15c913ee13c82771e0a2ce431a86370cb2188459d8b3715fe09240d58495092e13ec5a5827704ea28e44e5826714392d2e57f8f41031a2cfc5a383f50ada14242c4852709d613645a54b3f867a1b5c59f4f498a8615aa457c8a31142097445742c185e212d401b82c09c9f0b8c25a8e4e9e8f14f4050839e9e8b052409d80ee9e87052409d80e89e83052409d8e2d01d13cfe13386c89e7b09bc2df86ce93933cf44e9825d13913cf6130826714353cee12e80cf0ae6074c10e81ff0d923ce6333867a9dbb153476e4f378456155c6ac4f359d023802770c07d1dc13cc64e38f31116628ae1358a2a9e67182408b4f3182be0fd47734eff88b616f430181571d9609ac77f4f2f82b601ec35584908507058c1414f2d85f2393a795c035004e014471482a09e0304342e5844e81eb180c780406780ce03d408d4f2981ee16fc1264f278c06116c2474dc788b20c7c1b28dc69e4b38bc2ec46f984c61be2791c0e1083d3c862de8ea8816315bc2cb40ad816202b40a74f1f875211e278ec46b08da11644754f1b8746105a78cc46b08da11944714f1786f60d944334f1584ee04040a74911810a145c4884f138202095a788c5c50b9212aa774c0cf1dd1211e1b2837b06ea211a71cc21d103d118607c84611c7106060418181036d3c3e06080c9003d3c361d1841a9df3148c77c46758cea0462785c46f08d62362784c5bd14e91aae1a780fd8d561b12061c0fd01860492783c1d304993bf60678efc9e0b029c0ef4f0381c21072780c48d1dff38bc2ea4efd84de15cc0e981ff0cd6178277dc07b00f226b2754c6031d51113614d829908993be604381b69dd315cc0ff4edf81de03b40648dfe9d7f3afc35446758c9219d237cc0f70b7e1be408d464788de191a76bc0d70e0932160ba81b3036217d40a3821698630e8c32049fd80e227e631e868e901b188434447038e0620324f0c2771dbd273e6c98ccf07c235a23acce2f09191c0e381875892d737fc0774911858e0d7a456c15f024d1aee35d86c08eb324444f0880d115a27e40df896b13fa1d6477489cf04ba27ee642808b186127c60af8122915b24444f0880d115a27e44fe826913e201b46424911901a244476d89fb1ca2072476b491192223b3c4fd4911901a24444564ef79d920a1c09a81391d8d3a862f78e009223072448881c312d63bdc4e780f713e201b42368ef91d413bde7648ef702720a1a77cc26313f93bde7648285033a06c277ac6bf09213bce07e80ff003d3bc606b841c9ddf031c0754eeb82be031c773ce41024527e64fe89f91dd63b6c4f08611101a056c0df896b13e23b9c24786c10dc627c47738edb13c21d647748eef139d3ba676881391dd13bbe3088eed8b7e09742eb4eeb901a27e44fd81cb03922784488823d1ca13ba608082511da2048c053802d1d013b9e23589fc9dcb15f42fe4ee3863e3b86288834e9dbf171412a8edd8a9217f276dc1611db3185c1434ed7847a244276ac5e7036d3b4e34086c709213b460808ec69d9b172412b49f9901a27e44888ecd038a2782766cecd1d9f185c7434e3584c638d24fcc9f1115a11b4406806d02a63b3475b89e10c22123c4fe86c11c3e054c1348e350236273c07980f913f2172c12b4ecd901a27ec1c681c312d639360438e4c9d9711bc301848e9d93178c2f3825702823802763ce010bde095a358c47f0d613b1630b85369d871b8c33e46998d321b12760c0c5017e007a75fc6b508213af603a863d0c9d3aee1d18e429d7301f41a84eb78c2e3aba75ac5cb08a53abe0b18eae81cf04e40a380e69d6715cc06784109c6b16fc23786031c693ac606a821483bb171408281dd04a93abe11e82889d5b043422846f98bae192e32586f89d5704e40a380e89d5338d42474ea7899a0b62750c1571d413a960af8ea3818e0492750ce331c42046a74fce19091d3a7606a80ea9d37046c710848e9cd7186c3434e578a323802726c5231c0139262df85d69c6f031c0744e358bae38be37186c09c4f197c3274ddf8d9e1afa099c1330da51c16161841c8e070dec4f847018a3206ca37fc0b30a9e079237ec00d002e032a37ac6e30bb1076e13c81da8de709e472b46ed84f6393208bc157022d1ba673c8e6a8dcb182471b46e1804e3922129c27b04a503c60e480f08d9309b471a46bd851a389a356c4fd1c5d06a60b381a8864f0a4419342c1851e0b02100c271040105ce0b2817282e305940b843238522)) (q (ReplayFast.packedGroup 6 0x17dc46a8bcb0b5a2f4c2c6839b060a2bca1cdc14b08fe12041cd840517623a0c5a48af3073b00d40ca86d8873711fc23e848115b22b2c18f8aba85430a8415ec02315e50a865ee8f81179614ec03184ad177a016415e832317460f2419a847f08fa12045578ab1154a0a9c1ce832105421a1a191c02f05610af60b38b60829711fc24084b7096a2d247418bb08227044c0a586d709ae0fbc15e8ba285431a4414882a106450af619a802900c612bc1d78bcb00b20a4423f847d0902188c5578ab1154a1e34153839b073a0c8434382a18c361b3401982bd0541188e1d78bcb077a2f4a1f7c4d70be2188c32f83ef075e0f3c5e443ef866e0fba32fc3c31ecd188e19b83af0be211f45cf84351ece119c55f44d7875e2ee45de8b9b067a0f0c1f7c47d07432ac422d8ab482970ebc09e814508fa2cc45948125165610d40a588e107762cba0a5cb2916620ebc59585f108d23d9a089c0630772044c5988b29066e01640a583eb164e12bc014809f0d1e18f403a81151645052e598813d028a049459584350be217a409e814508fa2c8c12b8287022a22d446182591155045e31084d68227018c1dc83f707de045c02b816702262f4c5e58bbd17460a4c27e84af00520cd415386870d1e1964357814b03562dcc050853d073e002c366840500660a862598e311761044e03183b907ee0fbc08b805702ce05140a680610be20a845dc8bbb173612bc014833d054e1a1c34786af0742126c311811316d9188e1f78bb905262eec1dc80a1073e002c2028033175a0a5c78743a18d5e1964149805702ce052c0d58b6d014214f41cf800b0d9a101401984b31c622eb2150c4fd05422e7c21a83250d3e1a7432f862307422dac0a581aa854313f419b84af00520a9c34386590d220c940a581ab16de2e341248e3e8357151405381e48297091c0d541178be205145ac8b5b16ba2d842578029086a28f434386af07422d4c089c545014e095c0f2409b9ce2166a031cb1d1efa2efc23e811711ca2f6c19b88eb174e018c1d78bcd086a0f0c558406391d62e9c0148f7d177e23945ed833708fe11f41dc8063179a0a6c71583ef16ee2ccc5ea809b022602ec2d2868b0f260a82031c8e5077223ac5d380291efa2efc5ed833700c6052c23f85f7090210d45538bd5080a2ecc741879305421a1c35783a116ee37e42a28217158f08ec2b34aa787260fea475c14b027a23ac1fb80e891d723947be8bbf17b60cdc23f813d028a11f415886d700222ccc09283b102262cec5e648e595c6237623e83f508ed045e7be8bbf00b22f7c08b8bdb15c623747c08bcd11d63a645d383c9005212c451e868711ca2f5251ec335054d23ae7c08bcd00c60e641ce847d0bd217dc5ea85ad084a2b4a46ecae317be3df45df805900c617a42fb847d07720fcc1f48ba7179a2f542d68335005212c4153868711ca0e7446e48e5890211fc031840517663a0c5a681651efa2efc148861b006a2bda08bc11716c923762128abc91ab0fb47c041179efa2efc22a8bdf0be204f40a2847d172e095c09381150b9e28f44758249086a2ddc08b8bcc90e715140f2479385f62bda2eec5dd091d1e4636e855e822f11fc23e8f7e813f0cf41534069829604f40774063829604f403180e908fe1204553847d159211645ed887316022f540348f81158e2f341df83bd16062f7a034c0b708fa120423f8ac908b217a42fb80c707ea23742d680f900da3ccc565406390e6056c2408b01178e0e2416e8ae10bd211fc2fb847d00f623943c98ab70f222bdc57180b7161e2abc06388d508ba03e45ed83f507e60fa42d68ba7062e2f3455d8e830c122d3424781170d7e018c313809f00d20a8401a8e6a961f2f542f4847f0bee0ee42158f8115762f342d683bd16071b5c5d34ae3829604f407448e5829604f40748ae317b611644724ae39d322e9c7be8bbf066a2c72439c48108fe11f442c886315c621ca580c47f09022c0442c836510c52c0623f848106e20dec55348e588fe11f4232846d159a031c4724ae3863e3df45df412d825a1242321c15d0c2216f422d82671e7e3b0c2ea4051885e0b7423f848117aa2bc417e82f117422ebc16a800d055d00ae23f8481163a12bc7bd8b17005602f43218b03054a1a3c3198ae3169e2c3c741805116013e0e0d681709607009c571464387720ef47c08b1289bb02a41db40bd831a38b2015cb17163a17a42fb8afd00562c842d6858d0e0607d4584402b95fa2c7458b83d7017a16240158f7b095e0a94344862109ba066c57140bd95fa00ac7bd84af162e0f5c152868f0c862bf47c180bd16122bf40f68b031f0b15142b34f8388fe11f404b809d01362c4c581854f076d3e0623f847d1f010ebe2a183ae9f0302a41d84f7f853638aa7aac4db1eaa013a7bec47d0902393e281832889bb12bc23f84811c9e2c3c7418b01096e13747bdc2fd15c53de630185d89eef172c08682569eeb058c12082889d4f010c753435f870e0d7a372c4670aaa1b947b9ce710b2d3dc630985b49edf08dc10b4f6d901a136a7b5c10f08f10c9602c833706493da626082d68c77169431d4f67872611542258435066e2ac27b2c50306593d8e23b810308f53d860818452857f12d41788037057d3d7e329861e9ebb035c20c4f5b80be095a791c5851e453d660848250839f05c40e786630ca9) (ReplayFast.packedGroup 6 0x3db4151455f806a1a1c34786890ca218cc3108f548a73392c70041db8952076a23ec60108f9146e22d8f2089fb0dc479744bd84c2191a243c3d5090d0fbe25e83ee854f1174153436f80fa3b8a06ec0dd06dd137606a8f6e86bf145c1af44db84c63ca226bc1571d9512d614686e0893b1844342402b816e00aa24dc387122112661b8893a890f12c417d82a4890b028c06544818b0a3c0a23ec42b0dc910de23a8436888b15c40ff4439891e03f41a84437874610d6081844e8813057c71b44078bea17bc2a88e7285d7128c27842df85be0bdc1758d9c85bf312c16f8c4087df13fc25543e9898a0b5a1d7c03d029d0e761ba838106d221521cdc38106fe0dd442e436f82f6085a1a6c07b06e20d321a5c34b012602445f5434b98ae022c65142e9873a0ba41cd82f106dd0ba61ce834b187e0ba4622439d875e0e6c1ce836e875f0d2c61d439d87360c0c6cd436f86de36a21cdc2f705fa0b946e0436f86060bac6cf434b8696316c1718c4886970bd416f8c4c869324142148908868f3b740f2413d884a04f2192c51b09550afe02f8445065d0af630a8f74854f03e408d42a182ae04620a6c15b06e23c9a08dc157023504f630480b082670dbc77f4125833a38ea031c6510c5100ce31986948057018c0198afd00563a64586409f83c60952031c03315fa0494031809e824b00ac09240639632018c23e802b161a2c2459088d50b9e2c4c21a8abe80c72c6404f833300c6049636b8b0c80c7027c19980630bd217dc23e8b0d16122c8446a85cf16262c5c2d684350b1a2b7204fcf7d162101d622c8adc80673df40194051835a073a019c03315c6014401480231d322bb2028c03315c63a6403182bd095a04942f8814d028a027c03a8b9b173e0144148853b005a2e14030825716b2059c27e8e27093a092432e8b6b0d5a029c6f681df035a05b40bd8b4080eb120403a833b066a0e345db407580c612b42fd85f1029a17a409e8145050e380412b82a1057e0a9c03a868f0c7a04cc038809117150afe09283c907aa2f2203ac063095a0494153868f0d1618f436e807100ea024429d813317850a8602c805716b501d6038807505420afc1348321944e070c4bc42bf854215841328a1c8543097c7ab409f8066149c15e8ae300c60a8415f8335005a04945dc83c9013e12b45dd816d0b1a0be40c684d9101a0a9215fc5271d32018c256812517362e7c02882910a7600b45ac816709fa1b345d0816d0daa16340c684d8854300cc5718e9900c60af4256812505422e6c5cf80510a760164148847d16b211e40b384fd021e3af2150c03300c60af425682bf16b6015c15042bf8066018c15e84ad00b20a8215ecae30066018c74c88dd17822eac02c84af066a0a8623e847708f20ee40878169854e27e403a4117822e1a220a5c4b7006a06540b8413389020e32092c3e91f01044e4fc82a2806704f40a2811300662cc45948125066e2cd403185e90bee2cbc2d6858d057e0af2019c113029600cc0998169066e23542f485f708fa16b41508321064a10d41dd8ad2864b2f3c1e88ab286430af406382bf88ba236215ec47d15790a8619b847d179210d455e41698296044c0198133066e23540318169054216345e4843508fa031c46b811517210a865ec8bcf086a11fc23e8425156d05a623f847d02d22f645e783bb073505a603185f10b1a2f241e28f668267018c5e08169026616345dd41698bd217dc2d64133978223545dc83c500c62eec46a8bb9026605a4150830515dd0a8623e8a9d1522117406388ce82d311fc23e830d175a101456c8459157504ce5dd8483176d027e23f8481096e12d45a18e831759014623f8481096e12d45a08e83173100ce0a5811300662e6c0318bab1742163456f85f70bd216b423f847d09022bb4011830500a22d047418b99062e2a2c54e8a9706960d242438485087210dc2048407026501465d083051756163425684b7073900ce2fb81130bd216b40a58063090212bc0148321013e1a1c344861d0c4200cc0b4858d054212dc5788195006a0af40288f4f011a0e245e242bd80c612bc16e83af06350a86031847f09022d14741831705422eec57882bf068e2f14240838882d300a42578321013e1a2431082bd02d10a8623f8481168a3a0c5d7403380c600cc25b84b5054100ce0318bd905f200a42578321013e1a1c5e086890c421a3c319861d0bee17a42d681690b262e041f78325094200cc24c8b4716a11266212862a8067194403182a1176a38c40198afb032a3d521f7cbd908fe11f41fc8bcf073710d42128acc86430f6c1e78bd8857b00a4257847d093212dc25a82a1057a0f6c1fc809f15a61a2c22d8790857b00a423f84811f020ee404f868b0dba157c2e78b3d1d062e1a150c47f09022d447418bb482d30cf401484af051a11fc23e82a117822f641e7809f0d0e1a4415e839b053638ac7c08b7902d21b3455e84810642117406388de873711f41fc8bcf086a2b4a192c47f08fa137215ec47f08fa126c29c832509ba2f3a150c029095e11f41ed809f0d161b7415083f915a6116c56b42a187b612bc23f847d01520edc29c855f0b9e00b40b6818d1e5a2e420a5c11300c62ef45ee84ad02960a841dc82bd07362e8c19a82a70d1218845e9858d1e5a063437743af8902136c293838c8737018c5ee84ad0bd2))) (q (q (ReplayFast.packedGroup 6 0x27064e081bf14f92e3627f850880ef18242b7842500ed2e2e212842b13123aec4d747bf83821efa1b4c0b3076904b642088330fd220dc41d807d06d21824096435190a21fdc43388770c220d425c3c7030ffe20043f18805101218241a84b85837e08ac1128958941306fc10e897492e325c450446e5970a1b944204b85970a08ac11287fa970b38e438145f1900217c44294b81908e0e744224b79918a225e0e1889696e729ec0e1898e903b20445b9881c92e3070c4b84b778aae156443847cf93c61a744ec477d8efa099c13487c08efb1f3c132880e8e8f1df40df874692e706fc4b94b7383821f925b6cb6d0fc52cde59b81cb038625725b6c80b03821ffa5aec7fb101e1ff42b88f3c969f0dec1c28b1d934e06fc52c48818ff207044404a6d969e2d724dac83316da213a43ac9890fe321d43f849899312070c0df8a6c931326240e589b490eb20ec0e0887493631094217842b10962c74424499b96de2dcc4d88a4d037e266a4d8c429084626c40df8a69163a29ba5b9c5f510a21c642118e73085221dc2ce886e96df2dac5b78b73085e2d725b9c1cb038610bc4c14b6f96de10bc4274b6f885e20cc5b6c1c10fd52dae5b58b6d14f206fc4de4b6d9bc639725b5cb6b10fd2b7e0ae8ade96d7378c4204b4f8396070c4c141db8bea076c10a8b4f1ce52d965b2808b181e06b46034b6598de06b46394b61984a022c63d4b5d933206fc5254b5b910611bc3e6468586660cf4650460f8c1e0a02184c68506112d66305828080eb3c2c5628f0b00e92d4e6448d7b16a30cd46b44b4f803a07925a6c4c505b52d265a482f9060a30b25a4cd6d05f630da45acd911ad20bf461942df85be22d462b4a5f98ae369c17e8dcc8823297c4c5807d08212d166a48cc703e2348a1f4c04307d1076e06e81da91730964132826711712d0e4eb8eb912b91e263c4842f084a1e1250ac22b14292d06305860f153d0d561aa84c5062d1e263d884230f112c862178425148d23b65048a5913be23b4533411d82ae04722f8c2670be123b62b88aa48d531aa40e088df84ca099c44f46a984ca099c476441194be29b450488df149504b62b7812c86a30574590412d856a0d4435486a70d6a1afc0968410807b00f416b4b3d83a63ba249dc15712752cee1d5841e966b034c16d8318954b10ac5524b198a2e0e224d8c9b7163a26c2244c5ef0a1610bc1b48b1909122a7441d4b3387f610042a1856696631dc41b28772965f0bf45f5462385360a643bc86230ec92cae159841e965316fc6ef8490891b155c304848c960711d45814b278bea037470680e107d22bcc20f4b238bce17d457f4b2186d20ad424880fd1d712c762fa859d15ee39ca58cc07d06d2237a58bc15504ca0a02589c3ab0aa12c460ad83710921230e11588c28c971284252852488e311c43254b0f8c02055c2cbc26b0b2d19d637f86408b2f11bc2ab848d8b2e123228fc4db04c603dc33a43258a3e0c92586c55307fd2c260ae8611044a176e21284910bb61b0a581c3a70869176e37385db0aa602c2580c1770089233e10e88ce8b6b090c2da4afd95ee12aa57dce8306312bde14d8297082d2bce14d854f095516d62f385f509de16d22edc573019e17bc2fa86b50cd2103c774839303a215422cec3a51c8516662ce85db0b312bc625583a50c812bbe11b818a95db090c7b84427884e237a570c0c71d21203606b880c8913155c304848895bf055c3e14aa58c1215642328aa495bb11ac1338e9f0d912b6606b840891ab057413288d495a715642ab894e891312242cbc6c30d821b9c37185970bbe394a08dc11b09152b361c9845295972a8c549855913d52b26562855913e5237e06788de957b16f407c864b8baa0466325811895770c7c6bb4ab78aba1c0a558c5570aaa2592557c3650871239637386e30aae239246fc2b50ae6237a0ffc66903fd2a9e2c78dcc954b3dcc2444343853e0d0a54ec46f08ce116c3e18839086e20f2545c83706ca20d2413c365104d28f678b885e93f31824248424b835a092a49dc26b02391d663ac8f78922318242ab84d291d7033c20744d388de135c1358f2486ff0dfc21784d2858339d4247411b9c42046a019c037058200cc02748e58ba6177c2cb452b8dc63de2269c4d30a55238630184670919237e75f83508c3f11bc13486508b6f013c2db861e91ab11b446a48dd8c22235674f849c919f099434346999b861a6237ac6f50cf9230e1328650916b36fc1728da68c7f043408283b4842f038410b40958c7e0252455c15510cb09a4364480d856610723c9c6f10ba5047623784d71c4204723c8c60309791e367418e2503611bbe36f80430a460fa2372c81104421ffa370c6e11852064c5fe46e18336064467f46df8086061a36ece2900a91b66432836510b91ab62ab86ac8d9b1564356cf7309211a762b8847c8d3331846f78c408d2b313c63482e3188d1a462f385f50b691a2e30085570b2d1a1e0ae86468d0b1a64248452b8c0e14aa32fccb7011631a2208c2b50821194673d8e190939191e3088ed30939166e05683b68137179c2fa85ac80ef026c24840738ae2166a001c077000601ca30ec0270c39188e08684528c3b013c71486bc8bf739c424845f79a2e0644634452b8ae214ac2cd86e70dbd17c62ab822b1a9117a601382fd006a052c031804e8ac3) (ReplayFast.packedGroup 6 0x2d3c40e8b6b166e08840ad857104e2182428585f516de29b45cd849106fe0c8436186bf11da074c33486cf088a3ba42e080cd13123c3453943ef884a1b444c484c51dae1492061c5e71d5e04cc06188808267179c757870b09fe17d4099823709ba3ac40ec817d095504ce2f38eaf16d61c2c27f881d02662cdc41e865f0c9614941f784c5169e0e3418c82210bea1b442858a6d06fe233c77884108da3109477889888cbf179c757883d103a2dac0998b370bea1b4432f45db8c12176a368c2210cea056c3f98b99084a3b5c4c4465f8bce3abc40e8b6b02662cdc110815b0ae22dbc53683810d5a19d2099c5e71d5e17d45b6883d02662202323c9a910bd109e40287fb0fc62024400807d084d162e56f86091376191a137c60902b6145c28a85130bce3abc28585f5177a271c4e189d712ba103c739826f0ae20dc406b85e113b210ac24886bf0d4e1b3c75c85c105662cec4ee43ab8756283227ec5170bde142c0ad86090da21d2427e85570cbe21ec2c9858b09221afc3538f3d12f2287c1398ee1144a0c743bb44fd8c12056c28b85ef0a1629c44c78a63084a124427e86bf063a1a9c53b87778216114a3a4c60913b62d0c2128ef48da3056c13681bf0d9a08ac368855710f51b4611589811372096421286868d9b18244b3896d0da2256a25ec9c10e06180c36681bf145212f46fa88c68d9b180c381897f097a37d444e45e18b3a2bf207ac5570bc227fc50282610b7e03d22f0c6090d3a178451041738c12056c28b85e71d5e17d44bb817317621dfc2b88e73175e10ac36646fb8bea26043a482591ce61a1c2158baa8c472e140df815b0bea2ef44ac896d1ce61a742ce89648407288c2f08a06829b080c4ba8a6f019e282a058c5ef0a16182405887770ee6188c3bf873f0ade16f40a682731bbd02c60df87490e861094058443982b6182428585f513ae01ec21c86fb114510e62f7850b0bea057c72a810104aa11542b48b2b08711ab630486ac881f056c30485170bde142c4ed89c313ae25c4212856f019e09c403d831d1622275436186bf063e1ad431389dd081e03cc566424b8a2e2ef41258e728df711bc40684388d57179c757898d1382180c28b8b970bde142c44e86ab09ae0c7435f84531e122e42368c4250ade2ca22f0c2610bc119e640d8267106119c624e86810cf21b1c0ae860b0a2e142c2fa848f083a0acc5e487f91d7221a22fdc5f5101e1fec386869d100e1674739413d8c1210942fd813c849706fc4b3896312b20dc4584420393821c0c5dc89750c0628a44c68a6f141609bc2df81d30ae61b4437d86690ce2092c101481b8c162d7421288791056206c2f0c5bf0bc126ee2128ba292e3275c4ed842509f91aae5cb889d1382219c77d86ab09ad230e38187ff10122c243fd487b98fe022c61546a9827e051c0308dfe8cef19d4354826b16f119ae7a08a668bc309bc2b8822103a617843358677025f1114097824c907b17bc78947f38aae06fc0e5822b0c86226c5878b8b137519d64df81cb16e5030e2f38eaf12e22db45b585f5026609842df80c30cea1bc4729845508ce116c41c883d0fe3040c75246758bce3abc5b689710fe6182428585f51e7a15bc2b887f1103a19d475847f38b7e098430485e71d5e17bc285821b046e20742b88efd1e7a1fc43788a9d1ca5030e0af85e71d5e25c42df8b6d04c2155c304850b0bea08ac0ae8f3f178e19fc33d867d176a1b9c79e86e3027a15c472987f1103a11542ce82371d62030c0f2413396d6155c3048adf177611bc135875916d61fcc41f8557084a10ac5b787f11072035c76b8f0d106e04cc41e47f388de155c11586431186109421587f1176a035c78687f310f52eee5dd87ca977f056c5df4bc988de11ac3e34bc78aaa03d6215846701e925c64b8882c978b098450e4bc38dc6392256ecadd0e052f062ab8642977f01b42368e9a977b1cf40df874c8deb11cc37a45998dd61662345c6eb0d152ab65f18c790116308a4d6c84304d61ffa433c867135a06fc53049c19382220a506c5f5083505ce1bd8371155900e601c817292ef28340df89768fe720f40e087f297771efc3e149719bd6208240ec971103926de12f8261119125d60df81590e0627044ba897f1e7626da5dcc26704c228a245acb49116902c62ab860102b208ac79f86eb01611c163828524935f3d0453381bf135d2ed65da8838976f355c2c68d58954f35545538dce976b21b40e087ee976721a41b288609763278c1108a0c944b1b3c79e85bd1449267e1bd8371133e06fc5284baf94d616745384bad88d622625d5c9b90b3a26ca5d3c15b037e191c46f88930c3e25b253bca5d14c60dbc53b4b438d4e2d0c4f189c705663cf4791856f13b52e860ae8ed302ba191c5d0880f04ba1ff240bc81706ca20525d1c7c91076216446a880896bb18240ae84910d961a0c35f8ba116b92e7e41988011746214a2cbcadf0c122e7c42187c30b2e1ffa5d1c15d04ce191a5d0c6471e7e20c612c8830973f1df432349bf96e606fc4df48cf837e233c44d48819102210a5cdc1cb037e191c12c897c92e71b8c2e8497192e2072c4b94b998c122de42cb8b7295bb2104441885f147a05743088adc8e8f1d1c38c4b9786f60dc455549a994b606fc4d4489d918e06fc44e4b9184e606fc3678a0b0ae629ba04ac095091d)) (q (ReplayFast.packedGroup 6 0x48c0fa81111125052e58584fb04ee04ec0a1827904f609240d3896f0cb607ec3298b7d029638b45928123022222520a5c4fb03462bac0a58ba4907b13ec0d68b568f27234c2378ab4806300c4157475982ce015c30d46bd93fa1af2364c60504561b2433f88e50cf9199e3018758892f125c32c81a8825f08840e985bf0c02155c3c986670cde04ba418c579082d209e2b184aa85a739cc29b410b89820b4a083c10b020d206e1b18314902f12942b5481181ae3a3a086c10d0b960952083c107003d203621c84aa900b140c19745c7821a3ad22e1c5c30b8e12aa3fdc51706b91ade02f832e8afb12fc2be84aa8013002403746af8d5e1ada3f9c5791c851fa613087f8834f09240d681a68fa3008c02747cf82ba23723bbcf4b0acd1d265c0884706e229fa3a3c50709551c3628c850a8e0b010c382470b89c612aa01dc03b03151c1626682d68df7160420e46f59dba0782378cacb0dbe279c2ab8a908ddf306460b82e118291b7e2aa8ab68a8f152c2a385fc8dbb15f42fe854b083d1b4655a89ed0aae2aca01ecf69098200f40218e088d9b150429f85fc88bf16f422f85d08d5715dc2ba84aa8cf728d40e488248cf308ec379467196fe2c1419d8b7c80ab105402082d880a715e420e400180aa000402945e98bd223f43ef81bf125519ae4d78bb48cbf13242fe45db95a6176a325c2211039165e4e485968c4729b44da45fb966e2db22f4c5e9039607043e845e991ea070c3eb45e1818a02fc13d8e81029e03fc76045db8e0625342ae89568bb324b43f081cb12a9174e11b8df48b3b09841338a208b2f293c12c8a328b17128401e454f805e0ab2292c5e30bda16b210cc0d50431142e27584fd8c2614da26ec49f0a0216ac27944db911224bc131891a898f18343018a7a890f009c24344bd8b862c0a21cc57d0b39085e2c28216884f133436f435583b20d52206c4270872108454b4223881a088c25e8a5a8447088c1178a18897b089c5014491898e1bba244cdb1195a0cd46e444398856109e54884251519104649a83791261103e3748e7907ae0ef4676440d928a249c112891687df355461283031abd0fa60ae815711110f0617e82e51b890eae1e083d31bad0dfe1ec83d1077e33aa1b4c1ad064306542f4426f877a0f5462e426d8d7a009c36e425b8a9e0da207ec0fd1dc1092e54f82251425080e67583c919b507f62b881fc83b715bc20641d9852e0a5418b4173852e0a5418a41198b7e03dc08c85d6829b02a42a841338d461b02096cf0d08f103d607a825d04d222da07ac8ef04b628fa061c9d3037e257a058c0c30a5a03d411b816b026617d428b80d509fe14547588af30c8204b42f38eaf133e3e140a680b109fa076a058c24703b202c4255414d82b6145c2858bbd1ce607643a4826d037e1b32099c0c30a2e03d42fa82371d6204b42f38eaf0e8e2e5c73981d9097903d609680c30266179c75780f5170a2ec4300851702b6267c0a682211222280c458846b107a123c4ff86c104c22f0a0a6c5170bce3abc207826f01ae10e207ac5170a2a13fc2f38eaf0a1617d4304815b133e053412581730aae244409e832102be20f407a8ae104050c8645888c10d3a178445f417382b6179c75789770efe39cc2ed81728497145c2f38eaf133e056c30481bf04961094190883d0df6155c1338f3f0d0219f436386e3091e174c23585bf12f50c8630488df093a1a04363848f064224445d64321913e23544d5424b837e145c2f38eaf133e1a1c5d3826704b220f44c0414d82b614542f38eaf0bea053420789c30bc21f3a0a6c5e71d5e188c1254133818604b428b85e71d5e1c0c4d489c1172e056c2358603091e1b2c341813314123cfa099c0c30a2e179c7578867025a26a477d850b172e2704301846b02b6123c35f86a7069e0c7c18e87471ce617bc53a8133029a20f40868ead0d5609c61d3847a8267035c1d5412d818614bc29685170a2a13fc2fa812d026608dc26e8eb115e6190457d4133826604b406185e71d5e1b94190827086a3099c37a8b16864314bc29685170a2a13fc2f38eaf0bea0c84408883510862a2c2b88aa5122220e43e184090bc22cd2190c6090a5e14b428b85e71d5e142c0ae8321107a0d445d988171e7e15c433d8f3d104e20921a8c15f0cf2035c748840906460c6a190c6090a2e1df424e867d0dc60c845d9855717921762190c77d0b16035c33842718bce3abc37281330186145c3ff88050e1a200c0ae83651ce617ec46141338186145c2f38eaf0bea1d1c3818a3d10be270456e88411ce60574235826704361b947548eb10b7e0764417412d818614bc28b851509fe179c757850b0bea2e0409989b104e208dc26e8eb1164e0fa47c2812d170e08ac79b8d4f10a621e415a886884e304cc06185e71d5e1b944d885171702179c75786090b2e2e7c138883d17421fa44108811108620dc130848884e3145c2f38eaf0a161ffc213815d0bf504ce06185170a2a13fc2f38eaf0a162b74420899b04361b9459383508187179c75785f5026609c411b80d51d62030c59b815b03a22dac30486750aae3e1443d822b064216fc1308bc70ba619ac37884090cde136c5bc42718266179c7578b6b09fe17d440e80c3166e2d3c13883ef0442056c30485f51736124419086c303a619a42228ee9019a2624732870484e3) (q (ReplayFast.packedGroup 6 0x7043ab41f9895207e400e81e3052e0a5434c801302da00640d1829706b60b946998d5103f634321adc295052e1bbc61281fb180d006600c84a3069b067c0c44073869a01ca1a7cb51191101ce14b8295062e01cc27684a6851317b42f185b080e70a5c14a831702e601cc14484f3057a01ec1a7872f043a1cb21a7c297052a0c5c27981730cf20e3434d8e7e851305cc14b8295062e01cc2748739069e0a2403d822b0e590d3e39c872f04421cb2039c4d106c60a5c14d834f09d21c2439c815b0c12227c03b86c30e6a1b9c79180730e5d0d3e2798737057a01ec0e58708807312ec01c42a799e20f2c6ea40fb866a1e0203dc77f069e1dec03d836308662cc203dc771069e1dec153871d00f61cfc07d85c10ef210ec21e86bf0d4e0dbc3b983870eea1dbc0a081391d460d6a21dc2990866371c3b94433852e0a6438940fb81f610cc23b8771054e1c7421e80c7087510f62358603087a123a21dc46b0c0610ec14a829b0d821b8c58685d081f71dc4235843b05320a6c3bc85c70eca10f407d8ea8887b056c387443b85320a6c2df8720854f1dc423982990536180c0ab870f00da0dec37c848f0eca1b042e38e1f054d0d3e38b807b869e01ea1a6c18d06990d3e43d834d802605b218fc6151d110a1e304860d0f71054e2f18286823701b40a98295052e0a6414d846d10ce327c6548c931936046c3048603063e10141de87bd0f6e1ecc3d585791e350ade71a84d6851732d40458c6680f722b422a870f0d361dcc3b8836702b61dfc301848f0d821b8c14d829900f61de42e387650b7e175c07dc2610e9901ee45684550e1e056c34d87730ee20d9c03d8707051610cc18f85dd06820cfc032806b0efe11dc3018f270b7a0ee435f86c1087a1a9c35c86e301f60d341a7843b0ba212e4287853b096219343468625056e0a922eec6a10d4a1a9c36285dd069d22b63878771094e1a6c3b98299115a1de422c831f193e01b438e8df11cad22b622681411cad11c605c855d08e10a9e3bc874d04d60a9a3cec4ef03b11a6e291869a8e431d942de85c70ef11a6e14b8299010e0d821adc35b0d3610a4390879d052a0a6c3a0479d895215aa3cbc57915ed1dd614b82990a2e0d823a0cdd31b620f246ed4723852e0a6c7ae47218b82119422b87968e27145c1ac469b86b61a6c23287208d3710a414a8db1053e1c822e0c10308990d6e39188ad02061e940808767028203cc1ad87750e2618440ae85c10d361e741b8843d0f1d1a6e14b829906c2148c28b874103861e9a1adcedb115a050408187a5052e0a6434d835b0f3a371c3c7469b8f4e22b40a08713052e0a641c681c30d361d0211ac235050925fe11d8e9c92ef057c78a48b984d2173a2f5c5cf117217aa4bac37b148125c652e81c510c1185e42b81c514a50a260b1861704660a224b7c25d178d259e217842914d1237646e894288230e6c2084965866a35f2096c12d08f5258e0de87ea92bf0d4c7b247f58fea26140dd883492b70cec42243b58a8e0ed24acc925037e23da472c8e50fb5253e446861f128d252e08480609257222c3c8891c861310bc26a830891fb11bc0ab8ea891eb11042e648ed88d611944a7486588de2194134852b8a5619f2288c4ff0a0217f203ec07d0a222aba472c927037e23e246fc9030fa606fc47848dd8a4e20fc0e587da91ab26dc79848c391aa277c461880a91ab23543ff81c9120523560e381cb0fa520e60e3883891a7217c21588569137071c0e2885c907f20d441f89268f971f2c0df889a816702cc32048c3838a243a2ecc8c30bb103ae0af85e101d5230e46181c9038e2102461c87f038a29e2436c86d1186252a467c9cf119e332c1ea8cd2919f0f5c1ec8d6e9187071453348c18392072c49448b791fe070c3f048b399be0f4466d48b1963a2172457c83d194e0f2465847ef8fde06ec0dc88388fdf261c0e287ee80e33c7c23d405980b201c231ac4a50dd9158614b82c915e103c607886350ac1203614b82c9101920fe0e48a588feb07140dc87ec8cb310ac529463d884a295231ac1bb037220fa2b0c7f5038a262a1d6ccfd035a346a06dc2970592036c20d83ad0955125601484af096e1582058c5190161000e257809100050a8e2f285f50a6d06a6014805700e218d431e86590d1e06a424a82a29143145c5a64227844e270a44fc15b13f114160b18e9c88871414221832e913b0d4c3824895835a05c233cc57b0cf121ee11e82828c6f2d2434c41a7971e069c59682770276050c13a8b15024604442e7c8af117226dc45941e784c6271a0d3c1a702963a6413b82791e0a2dc40f38bd703de2f442e789d104922d7a0f3c1a70dae052a0d3c87b165a2c5414e813b02862e3c09181a702222dc431b81e717ae0ffc73c81f51151069e5c78b5f049221ec5968b1504ee04ec0a18b8f0246069a43dcb5f09f609dc13d82751ea62e3c5b88249035a256c4bc8267130111fe23f8ee48d770de428d443d88b20c7c24786bb087921a630b828490cf0dec5df4847895e0bf47a746df894215aa097c261025d1b4636886df1591000e17a833b000520f61de83d51955044e25784b11bb9000e089800289e7128c27944a7894e142232dc49f09e1194e779812282e33d7c0b841a783da0444450414b970604ec0a1827b16ae20f4585814b16d218dc7a98ba9164a) (ReplayFast.packedGroup 6 0x9a429588aa8913152c22083b688c7157423385d4889b17bc29b4145828605120e0c6050381054e134815285370f4414d40fb84fa03ea1cec39d0e9110f60418b00864f041419342358c2a08d221dc2330a0910ce30884c68863004c740411984c604621a8c60506a10eee30184d280670bc401943ab87b20eaa1cfc259136d0dbe2758aec86b739343c642138472084a199c10308ea3a92029c0d700a5091e21588e082a7118c123413584a204d40a98e96864f075c12a42df806e12ec0c88050856b14bc29a86cc854f39e4374840f054d0a8616f82b505420bcc1708c4885d729041c0883485cf099c46d42c1802617142e4870a856b0a8461d82e7187d0a86177830105f6366a14dc3d5077e36b214cc3d1079e0eec6d742979e62235414ac26313c502560ab846d06f601b404a40f181e217a2143c28704ce0994471428793ee09a4454428590da230441c87dc849b20fc44d88dc846312c4152421f8c262bfa0ffc4ef034907666db8c95066e36920e0ceed1c5e39ea0b9c5bf02ba25ba08dc5f5083d01ee16e839080e7099c115849c803308bc30f40138026006200ec9730d81004e39181d9003a12a414a829b0842109400987a90ace0fe2009c1d9084605cc00980730a761c7a039c073094e0af4193807a80e70764211801d052a0a6c03981c107f20fec2a980b703fe1e2c039801d05360a540e083f90aa60fec05b81ff08ba03e41508e1f0d820a5c10f87bb09d20c4c38d8363070e1e6c08d87a0843f38cc38d41ff88ba055c3018abc838301cc0ab81d9084610843c1835b06661e9c35d878e80e7055c0ff81c10c2201ca0ffc1d90842007414a829905360fe43d285c708961d9c1ad8289048208ec03d87511e761d7a0e0c55303b2108c00e84a9052a0a6414d856b07f607042e3844d089608c40d580f30b7211bc73e878b0eb61db43b1879d03a6033c2b9873b049a087c0ff86728383076421187870f6e1d540e084d2846302dc2a982990536171c226844b035603cc2dc8e7d05421914324866f0dee17543ad876d1e0e1d8a0ecc173003a0a5414c829b0e4a128c3d183f907f6154c05b875302ae07643d9846f0c0609ac55e87ad0b8e1da40d5851f1cfa074c3b041d989461e8c14d801d052a0fe4254856683830a5414b881a82e707040b981d90aca15ea0ecc42102e6108c2b28782838305cc21985c102e7007414a829b03810076391801d084a05cc39287b306de12220b9c01d0b120a1415a40a182be398c091401d803a0284009816d0e460af43ce807b02e608c4392417388461d3c3c0878b04ce0baa050c01d056a12a414a829b0e4e159c21d401d802605b439184a9003a02840f181730f121c640ec8e1709da01ec0e587b882e712a400e81e3002605b415a82390cf2067c07683f50b650286009816d0e4602840b982bd1cfa01ec3ce8287084610f43a942878e9e08743ae41738142086c0ab801302da1c8c22a829905361e2438185d10b8e1ed407c817303b203b41b184ed016e0a1c3de826b05810286009816d0e460ad41dc839f0f121c0c0ec81a3014221ec25c439f802605b4391839f0f66108c3ce878a873f0ad41dc84a7002605b412180a1852a0a5c14d8d3f1a4635046a1850f08621014050853d0d5e0e7a2e8c7230f621c0c3b5825f05d61e6215ac2b50b821c8c21945c1884210943d442b58f2e15942bd8421056915ee3d184290f091596009853b8f3a05b2287c2e105f630ba279c24301d912e6132807a894f09a403944a3885610a43d8878500e6076427484ef0f5e071c39a44898f66180414c829b1ed6171c3b4879501ee219c38a443d843a1d821a7c3351afd0a16254828484630d3c14a829b046210ee06383fe84631ecc1fa85530ea611d43d6815f057a25fc03d82310ec10d3e1a784330f660af403d82670ea510ce3d1842b0f610d3e3d187b309520a5414d834f0f6215942aa83cb9b1a0ef46b7434f857a01ec3ca87b308aa0a6414d847702ba0d3c7b0879f0b720d94754435b88421eaa142c0c705090cce14a829709d20c5a175c2eb06660cd41ad436f84d61d4a1adc295052e0a6c6b384051ac10d3e38a869b037e1d0a199c2970536320c2028c86864f09943ad42eb852e0a6414d8d71080a35e215ac4230f050a162b38e66848f16f430285d4846308743214145828a17f2109c57b042507e6080825083d3002c34f83268383031c1fd40fb917217aa039c2bd00f5013e244804f1b460cdc6484019852a0a5c00c82df0d3214cc14b829500320b7c0398390803301cc388829500320166620808b1921013e199833d1939006600c8073002605b4027887b0e9e01ec133878a809f004c0b6818d01f6006414a8299186635ec01380370382013c316863919120d3c02c41c19866022c64440fb852e0a646de801900e603ec64c4019852a0a5c16f86990a660064172829700e60a5434c82eb094613d40d18d511ae609fc03d80398c2a0a1200cc297052a1a6416f8073094600640c6823080330a5c62582950d320a6c01c819f003239fc791869b0e6a0ad43994039852e07e414a869905be14cc14b8c4b180e00e432a865d0cae19b414a869900e6128c27a82eb034630940e082470dde07a4619424785323144254801d03ca091c71f8c0e83831d2c0e08c850e7908c629984f483831cb42c484eb0462))))) (q (q (q (ReplayFast.packedGroup 6 0xf7c66c4787920e03ac49f47858c7a296a39ac3d50e690a5e07d82970b9d1e063f7878088eb0ffc2008475076d1e063c089288f07361c6b283e119991e063ee81bf11f51a9635281bb038a260a3bfc1c514811c764a2871d128d1dee52e846f1179036606c821488a7134c4f8445188a611441f3847a82670cfc099848e8ef31de43bd822b045225123bdc927045a296a3bcc907045227523bac721149222ec77f8a4e8d5b0f1c3568dae8e8f184c29687468ee729ac13588be8ee334846318ddd1b6a0da4689469f88a60f9c34f46ed8dda087450a476f8a8e106a3b6c687124d1dae057814e8ed3063c27d476789f606445734765983e064467d476394b6155c52e46db86763532084c6db02d9027e00d8109013d1d8630985ae8ebf141c366475d920e099c4a3475b81ae3bba318c0d71de217e4318475793ca2a145168a87025e283a326c3370c99165630085570b291d562e085508ea7259c526842b1489111e2238478852b0a544e3439f873e28aa328c0fb0ca11d4646c8ac50f2228da16fcd75186a341416f8d1c8bbf39a42ef8e77040511a678c84688c6b09d41224429885210bc31a4489891210020f3c26b03cd1d3e45289d304d227aa26dc0fb09b51d3623d844107fd11a63c9846708d2236a3a5c46b08da232200ec603003a123a098c1310bf916662ab842f0b3201ca364c15d085e099c364432b80be0caa2e6c1030b9908a6114822f0e0517360a18145020217323a4c4c50e35010618c804101d11a2e12b81050d423a5a318c68b0df6129a1d7c94f124d089e13b814e815b246411340418082035c16d40a3814602b41ff4195832a18c2113c3af0e0608bc113448989120ffa3a3c6730a711d0e2c182148e7f160c758473d8e2a3822255c07f09551cee404855710f11ce670880ec84e309c423c47378972095239ac3d319e51cce33c854707fd179e2fa85e70b6102ce0598e0c8cbb130437d447f84ee17f432e847e8e5f1cbc61082f318451cbe17d83011a951cb66a68d5505ee3092393c53d0b59173628885cc843f14f410f4725856a15aa391c6790acd144e28985c316451c86527871f93a6155c526471d8aae241a226c5e308991c6e01582d88113006c04447198b0617f2041c083098e03a2356c3dd0405177e10183e11cd111fe2e284a6826311fc2c084a6812b04c404a42218ae2088435645d586e2294223ec15b0baa177c23e471790e2201c4378819025e20a238ac147027203ba389c5c1162514ee29d80e88e2302b472c470f87c20f7c6d843d387ae0f641e98db885c70b8c66e8bf705ca3382171c70f05fa0b8c5fa470f97e60bc466a45838b0615fc25346d99c461b6204dc5210a3a170c04d46d986f61b62385c5a10b4e17f2384c5691eb91c1e5bb88068ddb28041108a4c8b1f1bb42c78d990b2236422c7c58f0b26364a37bcae916aa0da45ca46f580620ba2377ccaf165e3242376cd491a8e16346a2420f82de13ec339820f0a22129a374ce83062d0bae419837b05d51a2618d87048927029c3504487890e163424986888dbb024c5f246db80221a82318c035096e18c2366c53d1ee11b16053801e87d70fac7a446bb820e113a35cc061003d1abe2e0844a8d5706ec0e2895c8d53212c0df8a468d4f0af407846a58fd620cc0dc87d88d4319cc0f1469f8b821142160c277058217f2310c109020a007a249c621092503f607e84d6861309e406a814e847308e4642404b8c12056c02583088d370424763455f833612dc2af420384061a6c67683db19ad1a6e1e183c519bd080e1018cf286bf021c1af43af923224043818225120500ae01583ae898b00ac26242b580560ad2349c02b0de914460158510876b00ac1da468d805625da009c02b00251a2e01586dc868f00ac1a3453b805614ea2a3c02b0a8d19e601586cc807700ac01d44dd80561372242c02b090919ce0158edc8cdf00ac78a40ad805602b2336c02b13c116ae01585aa8b3f00ac2cf465f8056382a32ec02b1c29195e0158e068ca700ac70240a38056028a2fec02b0bf9053e015814e8c9b314c61e833d17d1166e01585470b35117678e845c8c8b3c5c555837110bd18d62118ace8c5710944fa405b8522059402d889480d3064c17e855f096900ae034802b15c5187e27080e8880b0bb4202434d89860d32202c4050c3e1a4c7a34625898613d2015c4e10055187e202862a8adf10bc2128a9881d70574212856f01d518562128ad68aef218422d885a88af251c22d894087430e842338457157d117622e88db08b6235a22ec45d08de2afa2bac5770aea14aa169c2d309ce14aa2b9c57311d5184612e86508c1b11ac3e745eb8102021426345e987da0c8a2f0c3a308310ebe02083ae8baf021400f45d582b62f1a270c1a31c59137e022801e800314a404980010c661b6c249c4e10926137a262c4c50cbd03ae115868b1e7d004e00980ea8ba3004c31a45c38026209a2e0c0130b8515f6009857c820f004c083457b8026194a169c01305a515960098ef28a7b004c355453b8026178229cc0130e1514ae00987468a3f004c4b5450f80261aa2192c0130649101e00984068a0b004c79a44e9802614e2269c0131d81131e0098f0e8973004c78844ab80263b7a254c0130dd904ae009812a81b3004c06c40df8026037a00fc013003d129e00984aa8947) (ReplayFast.packedGroup 6 0x6742b681b1016a03ec143825b054d02d6467866a80ff3aac7208f4302da003417a8185047608142b6825101f6233c1424071828e083411b816b0486067403f862316662b9428782c31c8227c41038071016908360a38eab1e8605b4006820d030a0ef2106cf430476186410683bd80fe03c2106c20d0f1d0bd60d880f085873e142b483fe80e30c6c18b8071071907966828c351ad634741b48d94828f051c0168e2d033a08dc121856d029a15b430c8f4b0a1237ec0528209017e0794311420988f603ec1e7866a829b06cc25481b10bea17bc21880a70299051e0a382431c59051e06080c91c5a08dc0a38623040f18640f2c31b062e3d2c5c68509071a140416183d10286105a0a3c19d00fd020e72185f90779017602e8f6480ff06c409c814700fe020a090c2f50242079417c8305187d07960908da905f6316a0a7c207041207940a2814e8b4f169c2b345cf84ea09dc07d439f84d6175a14ac79d054103ee14a85cf01f60e7a14ac0fb052a173a2ebc261110d15866fe85611d0501c603883d08b3b1094473891115b5020604085d6888f102423c84470e9a03940a7439b873637a4541434f94822a0c0e588448433086412243018296069c17d82f915e90bfe7ad880485e70d3c647412186020bcc17f8c44823f048408f814e885310a4320454d8a9623d21e8c2c706ae0d4c35c43cf879e1bfa127cf051bf6153478941e5829e093c0f2429b8a8e396a14cc29905350cde19b833d1ac50f0e2ce8a6b04b228ea14cc29907860f6c30a43c385320f0c6da43cf8c7e0f3c1e88d6e8c7f364c1ed8d68877b035c20d85e50dc9096e7bb825b0c7d0a6e3a0829b1b720ef46eb46ff9b1e365c1ea8d6a8c7f3a5c128854b0c7d1bbe6db8cb3066a372a372c5ed0bea04c2269c12701fe134a074cdfb03c6034407444298dca096a206c42908191b967bb86fe8dbb1e6c48344dd89ba142235bc5ed0bea17e409846958a061ada057c0af03c518561e28daa8be3185456845b1818e383a271c0d500250f062698e0e81eb138c3af80f485e31a541e08da105e236ea271c0f50c26138c29685070a5614f42f885b08d170a7c3c545f19e8a19e22bfc15b0f85139e444806d0fad03d607a81a5097f38b40764495986e2ffc24a8c2c887b2c7c0458af8882b2ba40458b0681fb278c45189d701fa2572085cc1f011631da07ac53301e90426616808b190103d6434810909da12fc07a815f021608947a28e3d05423874116410b955a042407680f5018e15b42768869021620cc2f8885081eb042405884bf09ce13b443484d1082a1b940f380f504ee12e4298868a882b21a4556810b0e9e1f14409883310a2200442981550ae2182c20a828083cf27ec04886dc81eb09fc2e780f503ce2ec2084c869021212fc056410990d22ab425f852d0a6210f471681090e4602843a78765168a1f4a25fc6f30afe12fc29546718b061bca112c6ed0e06271411289d2899719b42654347814e0d1a1aec6ef06ba2fbc17c8be686bb0bec1828c9482171cbc396408582160b6400a8085100a0d7221ecaad087a19c43ed475d908a29040df89908e9f1df44d687c28d5b1ab43a746eb8eba249a352c5ed099d1976481891b04c224ba20ac6eb0b2901160a08044825b0ffc20a812c8bab1a942ea457d8cba129c2be876e8843108443547a38a3214121e4cd931ad20f246c447a1920e247c4468791128d17564ac87d88b0f24b40df88fe86570cac2ea43a5874a0ffa114c229124a24141158936884310ac21088768a2b1c0c215858689bf018428784de81eb03d428a479f8dae03b23cbc6d7062d1da63ec8925039624d238dc30518751bee06b84810df60622315c7970ed108b6260871a845308a4526822d13a5161e315870285eb297c2c38c6105ea31022c3c30305ee36ca265cecd094d04b61ff8401082604b220bc5fd098a161a01fc6411bfa105c20c84cb007d1e7626084f483cb177c0f243598d4215a405383fc864b0c941ac4773978a29723b5c25904ce28e228ac5151452098c53e4287850e1dcc4ec46ad8d5a293c13588ba8e6b1cd41e946ad84ce0994468445b949e116c52443659392165c4f5432b86f60d9441b4107820e0caa173c2e713aa229c13489f28cc70f541df8d6685cf0b9c52e826b11790b9e13282e68a2b03d4463413f827e14522efc0ab0ed5080e2ef820307be1ab20e6c663039910fe55c81bd1345089e41587c90f2221e2057c0af0156089c0f043b1887e0ec23cdc961037a27ba3ccce2310ba0dc4554479786f60de43ef4795902e142234dc69b121e1f4c0e188f08d371a6c0dd81c912d11a6e40581bd0fc5169e2d3869a8f2711b4468478f8a22142238cc2790e310f0e1e18dd48f1b1e343c781bd03921fda3c7c9bd037621fa3c6c8b712a91da64a183850fb51d9e0dd81c9134d0a9621384cd06b5045e257811705491c3e45388fd13e51a6e2d085110b85145609b8122890f0be424342c18c260b02000c19b0001118e301846287b30f6438745138a2a144a025c3810095000e0148002887b1da43b3429180fe1a6a0f4c0d3087905c614881e882cb05940b846bd804e1af2238c26b08e113fe0ab886489bb13fc26e41a9812206a22eac5d510691e2e3fa88e4830738340c18af28f13041412b4735879e1cd21e9c78907a622ca3c4cdb11b6a)) (q (ReplayFast.packedGroup 6 0x86424a808b044d07be07d81ef066e08620d9c70305e61c3a0a3c0b7016a086c1b1845508f23ddc07d8147036606e40f787cf0f0907be07d82f306f21f3c4638a7d00da04720dccc331ad2340c5a98f2a83671c0c17987cf13a9051e15f805d0cad049e030852f0a6a00ac063833302be20441ff8f431d56166a089c9111355042635588de814b1f4c3ff81b90fc501a603489d4811f023c0f380fb1e021172048c47904e21d52047c09109590226235845910f901a60df896080b3134c61a402b9cbe0184767802b02da38b4006800f1c823aac22983bd1cae051c467878080570184276802b1cbe0c6a015ce5f00c214bc1c380a50056390475b84ed031a149c4f8847b033a051c2348d971b2a30d46b5848700d100ae030852f070e029427680e5005605ac0a680b5011100ae06280610a5e0e1c05280e301ca13b418b8237043614d41b18eb70a0e087c0ce814d049e00ac732817b059614ac3898230805707e4047829b00560a6409387171be6040c0848059078617c41d0815b0a361f3c53241098a2a1192047c1a70296108428a8415087a0f541e1402b88ee3d8c22a81f90536047c015805d05b63d8425985b9022601642108109078617c410c808f1d5104260d98109073607bc1df8d2e836720f4045826e80b30f4436881b316a62ee41e180591105044e28a846503820f4402c86d0814b141c0b585590149036e4b681bf13c501a66d88c5f1bb2376c6778d0f02260f8403440a589da03d418b81611d0a13340bd842901b60292030c21f00c1134e0458c8a843f087c26984ef0a1e159401780ec8acb13bc716450f84ea137401c44d38b660af4017421f8a0e087a232c46509a50e8628783a088cb11944f6846713e51196232846b13ed157e7bb82510282166a2acc32301d901ee2c7807b0e9e0dec173454d9aba31ec19e8d4c8a1f11642358ad483831ffc40781c10ff9134e4fb89cd03822762034c02700d100061818000842f14042a64069896e01a2108c22b0b31060e0c1821682c31ba40d24091812602445f640ef846e3a72050c13f1d1d018603080a1005e134c0b08ee681430184572815f014203bc716420983862082102c9f313aa09744e5417b8bca1ada030c17b00c238ec038828282f721ec030c02f00c212fa03dcaa7176e16442c98dd080c301ec0178e3d0e2a3784642816b040a09e47a68619171a2b94265834700c208440bd84c6840b397c06580a704a2082203dc02f0e2a081403d802f0e2a08142fd864b16d508167a584e880f701ec1028d4881df05ac28780ee885310a470644d3805e08f4716402f80e200bc1218e3a879b072c44b43259b0236142c68d86861f38ec038418588da1f02017c02f030a3904755807115ca14247a68f4b0a021a7c274807b13e2081423c845d1b2d081e2d38d92830b397c038405b99de376c1e68dd2805f38b402d81a100e200bc701821b055e0ac42f484ef061e031c7ae84d10a1206142e88b6b10ea01dc0c5c157040d0296282818a80b701c401782b1031a2b942848f4b0182090c11b80c703c6029407d819d0ba217ec03d881d1872347c6cc8c8f1a1234b402d8d7e830b3d2c5728325030908361068244873f080c59c42958ff21f9c09787e480f72dac2fd8557095101c6038839f00f60a54121839f00e20b74258c65b0a110a5616e8294895319d444041dd895207740ea447581f622d203dc07b00e106ce2ac81b2887f31940c88d14873f01c416e8391024101c621f827500e20e7c26e4227844e10941bc443f80e20e7c078827b09b90e7e0d180708737311c0458c96871b24ac49c43798f9a220c3c8882e83e3169c6c98cf103da34e20eac431036106ce383855716ca26ca0c4c1930336303209ac95708de223a038c07104ea07541c88379046621ec7a68f4b05ea0e34716813502da07840068021036606240f8438d900227a40e4890483e335946c3878303e233321bcc39b06f23792163c203084d075603882331e9a3d2c09a807104663d2c74385e30bca09d417a816310f60c5c18d8dfd06c60e3477c835306ae0b1c76b81d5073e031c23a439f9e961c447b0847709a604a20eac07104ea0af4119887b1e96078417a8e2d03aa1b743d085cf0f1a109421f41d589621a6c3c681d50abe10942ce81c9073e25422afc425044d12c62e7869a8463159423b812683e307c411884b119ee34ac2af8c128b9f0f442d3c5a703ea07c469345a7998207bc667458b8b160a2c66881ef198504d625c81350f12078a2c5c28b03ea15fe0f88d2888eb028c23a44ad994a022c62c43cb8cc60f2a179cb5303ab0bcc2c68c8d12ca35b202dc1d5006a008c25b805a87a332c4631808b0ee1022637e84850112032a179c2f31add08162fd86770e9d071e3b48205109e071c41943cf948a2a3c0e58848877b3d8c229847a80b301644578335011631421adc9e913a6072c40042f59e963d342d38794854b0a941ad8aee85873a9c3208b38850b1d2c3bd425b8eea274a10ccc8f17ca32346408c6d095a009c034420d8b060862103c15d0afd08160e481c51495080e72687050952162c0d8414d805a2d1c0a641b3836632fc0fa8d36836707b40f78ce6830b1b643cc4147850e03ec12d8202816b173c27d814b082a1bda04dc1410272048a03fc09b036501c60a38e411d5627c4038807f0486) (q (ReplayFast.packedGroup 6 0xdcc53f4125824a1752096c8990f8e06fc45e412b859e1072089cdef05f6044a093c6a9132904963458780822f100410b83fe82270b84626410b8c9a310a03ac0750336064c5ff41099f0606b40e68654820f0a3c01b85b681fb15ac2d940fb898a0b6206dc7790ed902d6569855512250296377868503b1027e0bd841e813b18ec05d409582120292048c76b0ee5023e21f819b03263022044c4810e1101fe28183291eca172c04f406980d2200a03dc09510cd01860dd898c804b0c9c3d14021804a0082022c42510b100962d48e94804300bc13a84dc800300040108025008a01843bb85b50e2a3802030c0ed0eee13bc0ff8e451c7a095c0d58e7d16721e5a02cc26704b2248a022c4bf004b008400080710f2a0fac57283f107ee3d3417a86af04ea050c09d827702460112010c025000200843cf40258042000407a816f09f60094295853f0a820ad432f831a804b13942668316804300841218001004a1b5c01084ed0636159c2a0853f0ada0fd474985350a5e0ad423f814504ea386c063804581f611745c940258042090c012856d000100960108059004a144c2854025804213b402c82a30002159c2a18e430a0e00842768059089a00042b38ecf00c20fc42a182a9008a01ec012812908b9009600083f10ace150c7c2818d1c82095477580fb1b1634146688d95186a34746458293013a12dc01a802500ae06b40b2407b9d260c6402182a480c313b418d40598042000429a852f04863d0c3914041837e2692010ce2d0a0e000402c802100f615b436f861300c214dc28b815f008101ee000850700b2008476d807b0b42184c2b185130b9a27c203dce931f0a0834105840880b316a42b385310a5a150402c872280430084000856d0c26141c0958f4900c214dc18c831b0562003472188a080c33d0c39240598e3218d2010ce3b063601ec000816d0042004471d80b50772141c29382dd0a6a14bc1c382b50e4614ac2c484b3062e0fec2b082c9076e01fc7bb824101f61e2c030805900fb11ac236889080b301640f2407b800205b40108e3b016a0ee410d85070a4e0b7422a84791eee0c6c18b83630a6a14bc1c382b50ac21c8c29585890e1612cc2dc8241052e01841f48ea90f9e24ba030c06100eb30dc0c88d0680c3045c0c98d0080bf06fc4794045889e1aec225805f09360cb2015c0890aed00060308ecf00c20114000802b0a0e087c03a80ed1e8609142c1807b09ca14c4296852b0ce6151c04883fc80f7000410f807501da091406a8061008a00ac283816d1c76003418b831b025a0d5403d85350e3101ee7558f4301da111c5994075800238b2022ceeb00550006000812700c213b40158507043e01146f08e4100f6113418c880d00fa0f9c2b4825501f6079c03a808f040e120c668857f1b2d023e083808e80fb0004022802b07fa11e47bb802b00020ff422a80610a0e13b403d8319101a03b410d8eab1e863784022821f01f6079c04780db00fa077c2ef815101fa042c21287c9107621e442c873b06a1042e07d8651091a210a07ec81f10ee21044418f3b105d01f6159806109da1134151821f080e154410385370a5613a42ff82c50656191414a842502ba218c03e885881b70c941bc408f8e060704212880880f700040768e411bc2018402281270056149c186808f07ce15a403d812504a203ec22e805905bd01ee03080011d5614d47a1852f011e151c2748de10ad2049c01583e70a0e0c34318838706c603b410d8e41008a0aa410f83a9021a03ec09284df063a01ec10382270b16036c07e863d037e044c44c40fd81b603ec2368285084a183447440db9e1605843a8407b81f603f403d810701b618340344107830a200a047c0610a0e14bc29a8127061a18c41c38363000203b410d8f431c823784022829d09da00ac10f83fd08aa11e409287011eee03ec349805d0bda114418e807b040e089c0478609020e1f3c31e410782b604ca047c0fb1df61d443e7815b067e1774530407b81f61f3c07e405d8bfa133c2e04045800200ac09f84088003049c01583f300c20114276844d07da02dc10f805d011e1d3c000821b024a053403a807b1e023a5c12b82ff03a205043fd832b020e07dc332867f0939041e3a7845d0fc634740d68d0480f7087c03084ed0056049c1f683f3008a113402e82a9011e1d3c0008319024a08dc151818d0a4e3c142a8852b09660b3435d845d1a3a341461a81ad006a073a03acd83064a2d6a000ce3d00f6113c03a8d83186a00046ca405d818e00aa022c061005613b40938387061a14bc29a83f307da017413b8f011c9e041c11b80e306b23d642638125008a0942083ce3d0e2a0694265894b02fe131a02ec02b043e0184276812705520e1c18680c70a5e14d41b183f307da0ee428380fb021608dc07281251e0a0174083845d0d5e1a942254107820e363a02ec32d002a0172083cd291b1635d46ca84051a090176083805d0652194c2f9844e821703ec7a2858f068e1c0c1bc810b0ea2051c785816188da23ba0a3c28b03d634a2093c06109da0c6c03084ed031a00ac283821f05ba14d42978387024e0c5c4068161046e02d40a38b3307fe1ccc23c8441082d051e74180b5043614bc29a83630772141c29380b701820394350814707f2151c2af852b076e105c07d84b30b7211240dc81b303de) (ReplayFast.packedGroup 6 0x7600e807280f300f429b407383720bac2ea883301861d745278073020222ec036893b016e3782039c01d106625d400e81b901861bb4419815b1c8e280434e8a4500e6033c0938439019a04bc50d85710c06188c3ae846b091e1b0c373859509a201e4204825a80f30e8c2f08f0d0b8e0a8c1a9807e80e700740dc8e47018628040978a1b0dda20cc0ad85710c06260c139807905d61d74235848f0d861afc3348627088a080407981d1035e1b3c2dc8254803b030c0ae81b91c8e08ac09e885304ce155c03980eb0c861a0433e8127109a1b1c371824710923de41d18e47018611542378f010f8a208c21b812f0bc60074409413d837e2674133855700e619f4371813d1ef106e62ea8623036715d41b741a7843a204a061c0c31001040638f8101003a0d942f18f128203175472381011066056c333813d88d61d72080cb2103721d4a00ec2791c8e188c2ea80b1034e274c419872102b606ec0d98597020219b41698363027a049c2c28e130bfa116c2dc801c8377069c419815b0e42274c7238601043603542d88a450ea6119c12386c10dc6117c52486671eee165a0d9c83302b6391c2ea847d148a06cc22d848d164206e60af82370eb506ce419815b1c8e175431184bd05a60d8c09e8c31024d069e723815d034e200411585571e7e03ac3218681024e21343638247186221220d3c1bf018608ac2ab826701d6190c23e8127132e30c44c941a386f620020d0c2430b6504c6098892f12260994448417d8e8a129c0be81e2833f106c20c84c905ad065e1c28a4a8213213c4cc81bb126900e61d5805a806b00d40bf807117f200d466481970342068c635808b033e32f4669805704fe042465d8e6d0072249a0d1cc6b02fe337c01a833515ca33920d0cbf91992065c0bf8cdf004e33d417e8c6b197a022c0b3805706d206840288cbb066a0cf46728cf30346338c01b8033020e211c201809707320ee41d88cec8347000444e405185fa12bc02841a1806a339c18185290002213a028c61d000a1af201ac03517f2066c0d1403598d62fe4293808b034232ec01a803d19ea12dc0288cbc83432fe4045800103421f6401882c719be0b9467141a3807a33d20d0cbf9011600f467a800117f200c40ce8cd310d2337c664827f05fa20ca0b4c16910c1067e0cf8c6b197a32ec669808b00ae04220cac46b0f25062601e80310241061601e812082d326ac0df8a5c829b06941cf8636828b23141e687c282472cfc5a588b081e305f433840e9805205a205ac45908ad02be057815f1d19002e0058904815f02d405780e3018a02fc080868d0862031c07482550b8a15ac29240e984760904121815f01d237e42a485ad0c2603c205ac0af048216a401e802e815f37d4080824f04a101ae33980ae80cb1884336400b9dd6241c3e98377028a056c0a6848b0d861acc35a815f12120a7c05a870300d60e4c3f9890b072a0e5c48681031226048c032800b0aa63acc1f28901016e25fa091c29f0ab60f9405b812280d702d4381890712120a7c3e98377028a056c0a6848b0d861acc35a815f07c602dc03581851d22242a0c2c4030ae60ecc73e890080d7241c484829f0fa60ddc0a2815b029a122c36186b307c602dc05a87030d6a057c3f9890b0ae625fc4804065816a1c0c4838909053e1f4c1bb814502b6053424586c30d6a1a5c1c987f31216002c75983071202134411d85b28017242405a870307261fcc485839905ba0aac4898603120e0a7c3e98377028a056c0a6848b0d821a8c36186970d8e1cac39482bb0572102c0c28065031201ac30d800b06161b5432784d90b76149c2868391173a1b4a0c4c08b0fa5061648389090fa60ddc1a140b5816a16244838909053e051416e82ab0ada36d205ac0b5121105362358912828b0b741a4842315b2242a092cea104a5045e424837b150100f601e805589da00c40a1403d800238b4296803d1d563b3c70085d4807b00c429982a1006200f402a40859c223d0a01ec4c10a6614c4296814309ee0b1c07a803d1c5a16a42958507024a045c13a8ed90b5604dc2e0857d0109049626083ff074a0e9c0424117824a1e040a58547081d015629982a105ba0154270814501e9015629982a105ba14cc0a1834b098213dc0d385310a5a015407a85a90b4616ac1608511029a045c3a3854703e2061202ac2030a6214b426082c705863a9c1cf81a100aa104c1078214830b0a9c403417b833e18920b0c0e1073d051e0008390822b00dc17287d0821f000427a402398ea307469681611a4a3464045819700ae06140b5810919f2067c69e817b004600dc69a81471c1a00041cf402380ae008c3e886290c5a18cc31c868f00de043c08a81111a76331474c8d31051a12d43ac83b9012e032a0bdc2dd02f5042613f8197006a3d440d68109092e19820c2c1611a4a38b466281f30fa505860b0817f800200c20b0cc1d02fe34f40cd8c750046022c69882fd095e06140ce8cf902c206520c2c0010fb105fe63a8c1d0116068c71d8d3100e214cc0008d3705ee256a0bdc2fd006234c20b2c311006105862938070826304c41358269120504c64428267111103ee09880fa82a306242fb414f8702215a0a1c1a30285053629c8524815f053c057403d9df200f209fc0e3027d051e0008ea6828b067c1634143833e03d2099ca83108a)))) (q (q (ReplayFast.packedGroup 6 0x1c6c6cf407981161c9a02dc0b100f100e602d803906fe00d202dc03900b600d41e28ce8809b013407d406b809a01aa051c04d023d0276026841681230134116408f809a028a045c04d0e4901de026874880eb01343994069809a1c8a032c04d076900ee026803a80bf01342424045809a1ac2020c04d0cad00661ee8124801f003c0204009808a00a400c8009048600ba014c009005200640ce870080ab141c28c8e010e0205040bc84a708fe152439b404b809a15d427586130a3216bc33c852b02f20692022c009047a0066000804d008a0024014801900aa06940bc804b0aea14ac15a8760809701140048029003201540d281771d6e14640b58505003603441e082e7001205ac02a80290a3200c40d2817902ea05dc29a852b00ca05343ab4045801200a400c8055034a05d43868001040605ac04e86f50ead010600d81d48033010400c80010715006600c800100520d3c101803105410106726802880570e0c1b58854803300a40048eaf18fa058c0b5851e801300a40048019049a394477b802b0c561e82015c009049a00a477b80410cf6012c022812f005638b421d40198012093400c8009008200a41198ef700560114025812f0cf5012e43081c9158501164f781c9100500ae50b81c9102900660048041005209341198ef7128e245c48f812f120d002676780410b120024122806880130064000802900120e24008c03d036900260148ef90a320604020802b0002002426a8069043625c4008883502b6012c1c0807705661bec52a401189aa0714008402b800201042c487db126210bc1c086eb01b5006601480410b12179400c802b0446022c212893f1de237f4122873c805700a428c81810032251c49387db00821624015807509c62234076846f019211ec3bc8c268057251c49385890436022c483871d08561094321893d127e30c44a0401980821624015822f038a218402f8019008a234c618885b1782200a02fc04100d21624122402b8082162403482450bca29740208589005610bc3c28659001230c40708ed714ae275419584090ec63bfc45e402b94ba00ac020805f117a2c3c4ea405f805214640c080d502be14ea015c21b00d100662f1822f038a218400c87c71e26017c0b986110c2e11543f8802a81171f6c0ad8947124e178c1d78f13123e09740b986110eda2d6449e845508ae0e0424c867f086a10dc498835f0d6a0e4c49f82b303b501d601480410f4602cc3c3406980521c5472b405f82022872020c04100be00f4126405f857a251442f81c9038a2b047678a5a808300a40208945158a217c0e481c51582296c28c8ec51dee3b6c1b18a37056e2362020c0290082017628c84fd000239341c44041857a0932014c0291d9e00a4020885d0ece21ec4a1404180ba1fb40e4804111f101760e181bd0fb6010643d8029824605a40348075005208ac02e855700be04b432183330081017e03a8557005208ac27f4029906a01a4014838100bd00a60b4883500ba022c096815b018e057c03a80290f16204407787850442280a045c07502d2000400e89d5106a0e0448840418082216a02ec05f00521b440b4805d011601a403a878b08ce141c364883502b60e0411086671406024411b85831d621bcc06e8104811701d4216805e80eb00a4323405d9342215a014c12303661e2a008c2111005001e0c6800680131dfc4224007821207244b1400582be15ea001c04d000e06643708193027a12bc002814302760a740c68e2d00e205b4730850717f6003c0018057180a03a429a852f066a0cf4601808f12be2014221805d0e3214f47678244800f001409d813d053a0634605818f0dc201d4716807117ee39bc3808c11035a001c0fa81ed02a2002460d4007800e224a004c16d0022003c14e80710a0e37dc0048f851eee08d4197878b066a3152002c13d0276066c0c8808b017a32e40148075022200146884143827a06340a1819b032205247168cb882930f5c6884143827a050c05e8bf707ae31820a1c13d031a064c0a18e2d17e1050e1eb8c06827b063409e819b032238ec685413d831a04f40c98e3b180104f60c68e3b188904ee638813b03262f8209dcc7117dd027604e81dd02f212e2095c04d007a14240008b8d1e9a14042cf84f0824b0f6c01a41158a660e42082c1d702f902ee1288141024902761488257020a05ac00f817703a900be3bb802e810b0ba400e406f96320e42026c04d0002021202fc0010039013602684d104f609d400083010039013627d827704f6017c0268b1b16c606b457a808b0fc61fa43f3404d809a3d1202fcb9500be052c583833b171214cc0388f4480bf017c0378b6280bf3d0c7a9809d172a2d9c026805f16f5027627d81ad1ea609dc13d806f16ea09244bd406f84f609d401e812280bf13ec13c827b04ea063c0fd881d0286245402f87d4809b052409d861e801305b40088872800f026c00388c30d363b5474440079db6382404a400585f60f5c004804d000a001c04e806e801318bc31685a50c72002405d4063811606440958063022904ae01b84bb03223e0a093ca4512660714424403980720eac1ef83c71ba904661e983d90e6a0f746ed4101838a2092079c63705e207d417140eb807a1b32067cf530925033613e801c8187160409540918122081203fc37d06ce2a22039c46f0231) (ReplayFast.packedGroup 6 0x204c4288801104604bc429401f8006069200cc03b12f2082401d8a26801f23343e281cb1175002e00180ec800b292c1b988328007000c00c800b001e05ac00240198016034c00f400b80420004011800a80230e2402d400b82fe002c0018021007a0484000821b007a00a405886ad003a004438685ff00c6065400c81570056274c05687ce805700ac5268a4f06f62442015c2810d021b1c1bd848e803322ec1bd87ce8017002c12180028017002c00c817f166500660008031004214d42978069001601d400c8003047a0004010803d1d56390474884e9011e122403b80da803300842958003046e08f42978535000200f409b813909d20e2423c80db01861d3404e400b804200ac045800b08f60004155801880170084015852f0a0e00f403c8021001200ac29a80010436002c01780371526232c52286f106a100de010800b050e0004155803d116900be01080090006086c38189d913ee201c454860b01fa11cc03681bf09461be45588055139900ae00082ab0006090c11e856d08f60064234847b000203541438d828043000c121800b005d003603f802a801708f4001c30f004200e400580030002008c7678389000200c40b68e4d058e003404a8187003a3a2c07984a1158d002e000803900463b3c1c4806f008e002402780370262002c09f809b0d1900e601c8021807a0082023c0011bce00f46f38363007300040188047000200e428b8ecf0242013a023c0010e723b3c00080470e2a0484700801c808f03d428c84910109002e26d800b00b2197201bc345006e086c3e7892f002a180c01b87d702b6123c36086a31c3e3aa42dd851b0e622224273886700f6019c08e8341013201240238170809f00740438e0080730e240c480231d563b3c72b801c80473b3c028852f009e0074016805d0a6a384400786ad00d2008c2828057015200e409340239d9e007402e8069001e1ab401682370a0a015406780c1015200e4011404f81ca038c00780511c2200f4059802d00be14bc29a8ecf001201c4035804f08f2043423a404f81660d741c48353009d01c62f5838880bf1bf402f80cb01520342028c03d00a2003c767821b1c5a090c0464065884e37f475381830c81011602280fb1c01011628e85e70a42170a020c14501c21f2a01dcdeb12fa06fc416403987960f2201bc8ed00fa0ccc05a401f801e3a3a00ac0a1001f38b400f80c5017e005407180c7001e08f4051843101020ac400083890242007200fc015047a038c12180bf018e03140af80dd000200bc2b680370a6a14bc1c48081008219bc07f81030d2a019400f8039001210340528b52802b394400a800f0076031405f86910a0900ee00a80af001e031c0af81a1017a06ac73e81a51c7a00ea00ac045018e003c0af8e1d002a0c8c18b404582be387400785d3034a02fc0628e831672148c2824015802a031c20685d3044a009a00ac2dd018e003c0af81a505560b7470e80de801f000400780c5007a031c15680710e29003e08a80b9018a01040af851f0506031c00a82ad008a0c2400e834d001d01160228091054102e607f80c7018a0ab401e815f00e2147a01cc2990a9e00e203fc37700fd02b61ba81a280c308dc0784035894a151439f4025806a223c012892101ee255c1318603015a1f82012c02511fe1f840e189551d9e0182012c0351dee00943f040ad90ce251201ac0350bb21e3438180b912ae3bdc49085bf04c21f840ad8945012711ac75440358172255c01a8edb0fc224b44a280610a32024c30680ad0302138a049c92d0126255a05cc7e106f6251201acedb0fc2056c4ab8603128a0dec235848f0d961a0c10d892d1e7e1c0a012c5d90a32255c496888f04d2395c7268949026a0dc43e7870309ae086c05686c10dc603ac4a685db0ada118c05c80350b7200b401240eb80ae039a058c5071d8a02c411f80ea820320040d3883281fb05540ac87c081bf3a9c05940c98bce040205ec4a101f900ae099802b15520db442e40978c1a0022049c2670e05015e06480c10a09007e06f801f01020b4408d8360806f00dc01e8001043611347678e2d031a090c02b808d018e153c378856d01263c4c1b240939b0e366461c8d6f1b2e12bc049833904d9023635681e700c7214c3e28801106621442ab84fe80af00f4028ce11024100de0008e1100e100ce4288a9f03962932013cc2518f6009c6af803d006635540bf8d4d06760bdc0008d1b02f60eb40d44033804e357c0b280271abe00f463d8d4d0002346c0bd8cfd00c635440048d4d18f60cd405e8d52804f31ec0138d55011a134400083ef108a00c436d4027821633f40bf8d4d004e0bf40008d1b18f62d840cd816700ae014419a854d1aa622746a880370066041c4238403012e0e641dc83b11ab5042e0b78001006235341d68b61064104260b08ea681a30d5c06840b5816a25042358952820b00f427841018e2a06da02ec03d00b903ee09c84aa80f313f4309807881e3127c07840ef95e61d0a074c8670011008e3788a1113ce28bc0e9802281c30f343df40618b0e071403040dd864604a200ac00d002a147a06cc6c501b1036e05983170039006639a83d30232006467740d5822e0dd40a740d1833e0b5205ec353071102961e189d9139a09744fb404f809e029417c8305021502ce34c811301660bbc1768c448167)) (q (ReplayFast.packedGroup 5 0x2401e801e80130004283800300ca00c407a400785d20c4c002c0051d9e000c002801d0e020074002801100ba001c00d801701da131c0548229007e008a003c01d000a14643d1802d01ce3802002c00b000e00140198003001a08940138b2101ae1d4c4198197038e007410181e90bc2004c12d4005800e002c0028a1b1066293c0cb815b0b7e00244e48092800b000c0058007003a39345218005015e01141ad800f079e293c2ae83ba801b001c0e3802f0039001e006887b000e1f640e188f70042009430381c311ee3bdc00a8905123a222c07b825f01d1008677b831f120a10441c64007801a0af400381c900523bdc0104029805600340e480071ca21f144298ef71046379c3c88800801b002c525887b126a0af40038ef714622a840068e511bce0adc466400d953e27a409782331425002e13e81c7019a0d6c006800b02ba00a410182391026040442982671e7e19fc34086690c9202bc121804500a6003c1e7884b08c23ba442681d1021900a6005815d109e003413e835b038e03344118259040608e440981010c1e19fc3348b3d00a6212a005c00d039600e4005400d80520034005402984fa071c066802b1909003601680cd001a00dc0e585ef0a0a029c0144037968209f4019802d019a0d6c112800d0396204c01b81d1014e3c142188f130362003c0b78b171e7207f201bc0cd005302ec010400d84fa0d6c01980cd109e284c01b803b001a00a40978aa0806f213c01680cd006e029c78288cd08623b4201cc02d04fa0d6c42781c7019a00e4053843104723c140068ed104ca003a01cc27d038e033401c8175042500e613e884f019a0d6c01d800d0052284c0e980388077096405d8a30807309f40e3824304fa0d6c509821d1a4500de0e5824b14262d0413e80cd06b615a41328b17001a19fc01481e103be19a459e84a1094a005c0558e4d152a0b5c04f402f846e3212006c27d038e072c0ac80cd04060034007802f0472284c01b8a9b021a0d6c2b481d11542087430282810cfe19a47748831152900de13e800d001e00bc0e381cb02b2033407c835b154218142de8471079e090c022400d839603347268a891e263ddc14885c906622a6c004838b001a2aea017c1cb13d22d0413e8033019a080c0e381cb04562c5c33f867d0cd21b8c0018c8514262a84115855702a62a6c08681d101123ba454a402b846608dc0e340299436072c518401190f60074001804b190a00bc01580290bca3934008402f803a3b2402a402b9c9a0e72014c87b044a00741b2802b005e025c0148a1a805f293c551856f0d0d00ae1018ef08053274c500812f1499008e20680268043) (q (ReplayFast.packedGroup 3 0x13e2007c2bd03160024219800309e638f405b82570032010403984a8801b00240a3400780121a9c0018007010e004c006803509d1003600880071df237f400b817f0019001e38a8009000e0e3c0088691036e003c00bc17f062d003e7418dfd008603b42bc800e800f004434880070e2a05fc34481b6800f00440bf8006802716cc008c12b01920024261810e801f00b4282801b01b10036059800480170a8418a800480130004002800100061ce400481850a6602ca004c03d000600240d2803d00160a8c283800100063a9c2668109073e03bc20d400b8a6a14bc2838001001613340218ea70a5601342a580828017) (ReplayFast.packedGroup 2 0xd0012001c0008005000600540bf8121001604ac1018289001d00260008009002213e4004839100260012008c0010006004400b81a48023004400080090722001400b816b055e0e7c1744017801212c2008c001000a004400080090722004e0bf812080230004004810500c2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19062 : (runProg 6 (evenMask 217) (s19062,get4 s19062 0) p19062).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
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
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h24 h48 h68 h72 h76 h82 h86 h88 h90 h102 h108 h118 h126
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u118 (R u86 (R u82 Z1109 82) 86) 118)
  have u94 := (R u118 (R u86 (R u82 Z1120 82) 86) 118)
  have u70 := (R u118 (R u86 (R u82 Z1121 82) 86) 118)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u118 (R u113 (R u82 Z2574 82) 113) 118)
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s19062 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4816 u72 72) u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1366,Z5598,Z1366,Z1366⟩,⟨(R Z2188 u108 108),(R Z6769 u68 68),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z341 79),(R (R Z4902 u72 72) u126 126),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1629,(R Z5754 u102 102),Z1629,Z1629⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6982 u70 70) u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3618⟩,⟨⟨(R u79 Z647 79),(R Z5222 u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1836,(R Z6040 u70 70),Z1836,Z1836⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z7343 u94 94),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3883⟩,⟨⟨Z960,(R Z5453 u126 126),Z960,Z960⟩,⟨(R u48 Z2048 48),Z6492,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u127 Z3061 127),(R (R Z7713 u94 94) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4556 u102 102)⟩⟩,⟨⟨⟨Z35,(R Z4838 u72 72),Z35,Z35⟩,⟨Z1398,Z5656,Z1398,Z1398⟩,⟨(R u48 Z2243 48),(R Z6819 u68 68),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3320⟩,⟨⟨(R u1 Z426 1),(R Z5103 u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1734,(R Z5787 u126 126),Z1734,Z1734⟩,⟨(R u113 Z2531 113),(R Z7013 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3671⟩,⟨⟨Z710,Z5256,Z710,Z710⟩,⟨Z1885,(R Z6100 u70 70),Z1885,Z1885⟩,⟨(R u127 Z2850 127),(R (R Z7482 u85 85) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩,(R Z4156 u102 102)⟩,⟨⟨Z1005,(R Z5474 u102 102),Z1005,Z1005⟩,⟨Z2108,(R Z6552 u108 108),Z2108,Z2108⟩,⟨Z3101,Z7740,Z3101,Z3101⟩,(R Z4648 u126 126)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4857 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u76 Z1439 76),(R Z5708 u102 102),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2327,(R (R Z6843 u68 68) u108 108),Z2327,Z2327⟩,Z3417⟩,⟨⟨(R u76 Z489 76),Z5142,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1789,(R Z5814 u102 102),Z1789,Z1789⟩,⟨(R u113 Z2623 113),(R Z7102 u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3759⟩,⟨⟨(R u79 Z748 79),(R Z5280 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1948 u54 54),Z6256,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u113 Z2943 113),(R Z7634 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z4344⟩,⟨⟨(R u24 Z1191 24),(R Z5508 u126 126),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2140,Z6628,Z2140,Z2140⟩,⟨(R u63 Z3140 63),Z7779,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R (R Z4754 u72 72) u90 90)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),(R (R (R Z4875 u72 72) u102 102) u126 126),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1507,Z5730,Z1507,Z1507⟩,⟨Z2355,(R (R Z6875 u68 68) u108 108),Z2355,Z2355⟩,Z3545⟩,⟨⟨(R u79 Z557 79),Z5173,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1820,Z5942,Z1820,Z1820⟩,⟨Z2673,Z7142,Z2673,Z2673⟩,Z3830⟩,⟨⟨(R u79 Z787 79),(R (R Z5422 u90 90) u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2029,(R Z6336 u85 85),Z2029,Z2029⟩,⟨Z2990,(R Z7688 u94 94),Z2990,Z2990⟩,Z4448⟩,⟨⟨(R (R Z1283 u81 81) u90 90),(R Z5540 u90 90),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2156,(R (R Z6715 u68 68) u70 70),Z2156,Z2156⟩,(R u63 (R Z3247 u47 47) 63),(R Z4782 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4820 u72 72) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1371,Z5605,Z1371,Z1371⟩,⟨Z2198,(R Z6775 u68 68),Z2198,Z2198⟩,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨(R Z349 u72 72),Z5062,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R Z1657 u88 88),Z5765,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u48 (R Z2475 u47 47) 48),(R (R (R Z6987 u70 70) u94 94) u108 108),(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩,Z3633⟩,⟨⟨(R u79 Z658 79),(R Z5228 u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1843,(R (R Z6060 u70 70) u94 94),Z1843,Z1843⟩,⟨(R (R u118 (R (R Z2800 u102 102) u114 114) 118) u126 126),(R Z7352 u94 94),(R (R u118 (R (R Z2800 u102 102) u114 114) 118) u126 126),(R (R u118 (R (R Z2800 u102 102) u114 114) 118) u126 126)⟩,(R Z3984 u72 72)⟩,⟨⟨(R Z967 u81 81),Z5458,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R (R (R Z2078 u72 72) u102 102) u112 112),(R Z6506 u94 94),(R (R (R Z2078 u72 72) u102 102) u112 112),(R (R (R Z2078 u72 72) u102 102) u112 112)⟩,⟨Z3071,(R (R Z7718 u94 94) u108 108),Z3071,Z3071⟩,Z4584⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4842 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1405,Z5661,Z1405,Z1405⟩,⟨(R u48 Z2253 48),(R Z6826 u68 68),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3351⟩,⟨⟨(R u65 Z441 65),(R Z5108 u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1753,(R Z5793 u102 102),Z1753,Z1753⟩,⟨(R u113 Z2537 113),(R Z7023 u70 70),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3683⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z5261,(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R Z1918 u102 102),Z6140,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u24 Z2878 24),(R Z7584 u94 94),(R u24 Z2878 24),(R u24 Z2878 24)⟩,(R Z4197 u90 90)⟩,⟨⟨(R Z1046 u22 22),(R Z5479 u102 102),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2116,Z6566,Z2116,Z2116⟩,⟨Z3112,Z7751,Z3112,Z3112⟩,Z4668⟩⟩,⟨⟨⟨Z154,(R Z4861 u72 72),Z154,Z154⟩,⟨Z1452,Z5712,Z1452,Z1452⟩,⟨Z2338,(R Z6849 u68 68),Z2338,Z2338⟩,Z3456⟩,⟨⟨(R u76 Z500 76),(R Z5147 u126 126),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1799,Z5823,Z1799,Z1799⟩,⟨(R u113 Z2634 113),Z7117,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3763⟩,⟨⟨(R u79 Z752 79),Z5290,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1989,Z6280,Z1989,Z1989⟩,⟨(R u113 Z2953 113),(R Z7642 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4368 u126 126)⟩,⟨⟨(R u24 Z1201 24),(R Z5522 u90 90),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2144,(R Z6656 u108 108),Z2144,Z2144⟩,⟨(R u127 Z3165 127),(R Z7808 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4762 u72 72)⟩⟩,⟨⟨⟨Z258,(R (R Z4882 u72 72) u126 126),Z258,Z258⟩,⟨Z1516,Z5736,Z1516,Z1516⟩,⟨(R u48 Z2361 48),(R Z6882 u68 68),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3575⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),(R Z5182 u126 126),(R (R u76 (R Z613 u68 68) 76) u108 108),(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨Z1824,(R (R Z5986 u68 68) u94 94),Z1824,Z1824⟩,⟨Z2690,(R Z7158 u108 108),Z2690,Z2690⟩,Z3861⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5428 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u48 Z2035 48),Z6410,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z3015 u90 90) u114 114),(R (R Z7692 u94 94) u108 108),(R (R Z3015 u90 90) u114 114),(R (R Z3015 u90 90) u114 114)⟩,Z4492⟩,⟨⟨Z1289,(R Z5548 u90 90),Z1289,Z1289⟩,⟨Z2169,(R (R Z6723 u68 68) u70 70),Z2169,Z2169⟩,(R u127 Z3251 127),(R Z4802 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4827 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1388,Z5610,Z1388,Z1388⟩,⟨(R Z2214 u47 47),(R (R Z6790 u68 68) u85 85),(R Z2214 u47 47),(R Z2214 u47 47)⟩,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨(R u24 Z369 24),(R Z5072 u126 126),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5772,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u48 (R Z2479 u47 47) 48),(R (R Z6996 u70 70) u108 108),(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,Z3642⟩,⟨⟨Z688,(R Z5233 u90 90),Z688,Z688⟩,⟨Z1856,(R Z6072 u70 70),Z1856,Z1856⟩,⟨(R u63 Z2826 63),(R Z7389 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,(R Z4012 u72 72)⟩,⟨⟨(R u24 Z976 24),(R Z5464 u102 102),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R (R (R Z2082 u72 72) u102 102) u112 112),(R (R Z6516 u94 94) u108 108),(R (R (R Z2082 u72 72) u102 102) u112 112),(R (R (R Z2082 u72 72) u102 102) u112 112)⟩,⟨Z3087,(R (R Z7724 u94 94) u108 108),Z3087,Z3087⟩,(R Z4597 u102 102)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z4848 u72 72) u126 126),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1416,Z5669,Z1416,Z1416⟩,⟨(R Z2266 u12 12),(R (R Z6832 u68 68) u94 94),(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3357⟩,⟨⟨(R u65 Z450 65),Z5116,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z5797 u102 102),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R u49 Z2549 49),(R (R Z7030 u70 70) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3703⟩,⟨⟨(R u15 Z732 15),(R Z5268 u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1923,Z6156,Z1923,Z1923⟩,⟨(R u118 Z2896 118),Z7596,(R u118 Z2896 118),(R u118 Z2896 118)⟩,Z4209⟩,⟨⟨(R (R Z1176 u85 85) u88 88),Z5492,(R (R Z1176 u85 85) u88 88),(R (R Z1176 u85 85) u88 88)⟩,⟨Z2131,Z6588,Z2131,Z2131⟩,⟨(R Z3120 u108 108),(R Z7759 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩,Z4688⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4866 u72 72),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z5717 u102 102),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2345,(R (R Z6858 u68 68) u108 108),Z2345,Z2345⟩,Z3498⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z5156 u126 126),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1809,(R Z5842 u126 126),Z1809,Z1809⟩,⟨Z2647,(R Z7124 u94 94),Z2647,Z2647⟩,Z3773⟩,⟨⟨Z758,(R Z5302 u126 126),Z758,Z758⟩,⟨(R Z2002 u47 47),Z6292,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2961,(R Z7655 u108 108),Z2961,Z2961⟩,(R Z4396 u90 90)⟩,⟨⟨Z1235,(R (R Z5531 u90 90) u126 126),Z1235,Z1235⟩,⟨Z2148,(R Z6674 u108 108),Z2148,Z2148⟩,⟨(R Z3198 u54 54),Z7831,(R Z3198 u54 54),(R Z3198 u54 54)⟩,(R Z4769 u72 72)⟩⟩,⟨⟨⟨(R Z270 u22 22),(R (R Z4888 u72 72) u126 126),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5742 u126 126),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2367,(R Z6929 u70 70),Z2367,Z2367⟩,Z3591⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),(R Z5208 u90 90),(R (R u76 (R Z617 u68 68) 76) u108 108),(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨Z1828,(R (R Z6012 u68 68) u108 108),Z1828,Z1828⟩,⟨(R Z2694 u114 114),(R Z7166 u108 108),(R Z2694 u114 114),(R Z2694 u114 114)⟩,Z3873⟩,⟨⟨Z940,Z5432,Z940,Z940⟩,⟨(R u48 Z2039 48),(R Z6430 u108 108),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u63 Z3025 63),(R Z7697 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4520 u102 102)⟩,⟨⟨Z1298,(R (R Z5557 u90 90) u102 102),Z1298,Z1298⟩,⟨Z2179,(R Z6732 u68 68),Z2179,Z2179⟩,(R u127 Z3255 127),(R Z4807 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4831 u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1393,(R Z5623 u102 102),Z1393,Z1393⟩,⟨(R Z2237 u108 108),(R (R Z6813 u68 68) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R (R Z3316 u112 112) u126 126)⟩,⟨⟨(R u1 Z411 1),(R Z5093 u102 102),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5778 u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2515 49),(R (R Z7004 u70 70) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3656⟩,⟨⟨Z694,Z5245,Z694,Z694⟩,⟨(R (R Z1869 u68 68) u108 108),(R Z6088 u70 70),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u127 Z2841 127),(R Z7422 u85 85),(R u127 Z2841 127),(R u127 Z2841 127)⟩,(R Z4044 u72 72)⟩,⟨⟨(R u24 Z988 24),Z5470,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2087,Z6536,Z2087,Z2087⟩,⟨Z3095,(R Z7731 u94 94),Z3095,Z3095⟩,(R Z4616 u102 102)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4852 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1429,(R (R Z5679 u102 102) u126 126),Z1429,Z1429⟩,⟨Z2304,(R (R Z6838 u68 68) u94 94),Z2304,Z2304⟩,Z3375⟩,⟨⟨Z478,(R Z5137 u126 126),Z478,Z478⟩,⟨Z1773,(R Z5804 u102 102),Z1773,Z1773⟩,⟨(R u49 Z2606 49),Z7065,(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3733⟩,⟨⟨(R u79 Z744 79),(R Z5276 u126 126),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1935,Z6242,Z1935,Z1935⟩,⟨Z2912,(R Z7626 u108 108),Z2912,Z2912⟩,Z4248⟩,⟨⟨(R u24 Z1187 24),(R Z5498 u126 126),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2136,Z6608,Z2136,Z2136⟩,⟨Z3124,Z7765,Z3124,Z3124⟩,Z4724⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4870 u72 72) u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1501,(R Z5722 u102 102),Z1501,Z1501⟩,⟨(R u48 Z2350 48),(R Z6865 u68 68),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3517⟩,⟨⟨(R u79 Z550 79),(R Z5163 u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1815,Z5855,Z1815,Z1815⟩,⟨Z2669,(R Z7132 u108 108),Z2669,Z2669⟩,Z3799⟩,⟨⟨(R u15 Z766 15),(R Z5418 u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2024,(R Z6312 u85 85),Z2024,Z2024⟩,⟨Z2981,Z7672,Z2981,Z2981⟩,(R Z4416 u90 90)⟩,⟨⟨Z1274,(R Z5535 u90 90),Z1274,Z1274⟩,⟨Z2152,(R Z6688 u108 108),Z2152,Z2152⟩,⟨(R Z3203 u54 54),(R Z7843 u108 108),(R Z3203 u54 54),(R Z3203 u54 54)⟩,(R Z4774 u72 72)⟩⟩,⟨⟨⟨(R u15 Z308 15),(R (R Z4893 u72 72) u126 126),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5750,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R (R Z2398 u102 102) u112 112) u126 126),(R Z6975 u70 70),(R (R (R Z2398 u102 102) u112 112) u126 126),(R (R (R Z2398 u102 102) u112 112) u126 126)⟩,Z3613⟩,⟨⟨(R u15 Z622 15),(R Z5213 u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1832,(R Z6026 u68 68),Z1832,Z1832⟩,⟨(R Z2699 u114 114),Z7331,(R Z2699 u114 114),(R Z2699 u114 114)⟩,Z3879⟩,⟨⟨Z950,Z5443,Z950,Z950⟩,⟨(R u48 Z2044 48),Z6448,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u127 Z3050 127),(R Z7706 u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4536⟩,⟨⟨Z1341,(R Z5579 u90 90),Z1341,Z1341⟩,⟨(R Z2183 u108 108),(R Z6747 u68 68),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u127 Z3259 127),(R (R Z4812 u72 72) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4817 u72 72) u90 90) u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1367,(R Z5599 u102 102),Z1367,Z1367⟩,⟨Z2189,(R Z6771 u68 68),Z2189,Z2189⟩,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨(R u79 Z343 79),(R (R Z4903 u72 72) u126 126),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z5758 u102 102),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u48 Z2465 48),(R (R Z6983 u70 70) u94 94),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3619⟩,⟨⟨(R u79 Z648 79),(R Z5224 u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1837,(R Z6052 u70 70),Z1837,Z1837⟩,⟨(R u118 (R u113 Z2732 113) 118),(R (R Z7348 u94 94) u108 108),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3885⟩,⟨⟨Z961,Z5454,Z961,Z961⟩,⟨Z2049,(R Z6494 u94 94),Z2049,Z2049⟩,⟨(R u127 Z3062 127),(R Z7714 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4564⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4839 u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1399,Z5657,Z1399,Z1399⟩,⟨(R u48 Z2247 48),(R Z6822 u68 68),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3324⟩,⟨⟨(R u65 Z434 65),(R Z5104 u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1735,(R Z5788 u126 126),Z1735,Z1735⟩,⟨(R u113 Z2532 113),(R (R Z7017 u70 70) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3672⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z5257 u126 126),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z1894,(R Z6128 u94 94),Z1894,Z1894⟩,⟨(R u127 Z2852 127),(R Z7567 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z4164⟩,⟨⟨(R u82 Z1011 82),(R Z5475 u102 102),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2110,Z6556,Z2110,Z2110⟩,⟨Z3106,(R Z7743 u108 108),Z3106,Z3106⟩,Z4652⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4858 u72 72) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u76 Z1440 76),Z5709,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2329,(R Z6844 u68 68),Z2329,Z2329⟩,Z3420⟩,⟨⟨Z492,Z5143,Z492,Z492⟩,⟨Z1796,(R (R Z5815 u102 102) u126 126),Z1796,Z1796⟩,⟨(R u113 Z2624 113),Z7103,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3760⟩,⟨⟨(R u79 Z749 79),(R Z5282 u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1950 u54 54),Z6264,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u113 Z2946 113),(R Z7637 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z4348⟩,⟨⟨(R u24 Z1192 24),(R Z5510 u90 90),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2141,Z6632,Z2141,Z2141⟩,⟨(R u127 Z3162 127),(R Z7788 u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4757 u72 72)⟩⟩,⟨⟨⟨Z249,(R Z4877 u72 72),Z249,Z249⟩,⟨Z1510,(R Z5731 u126 126),Z1510,Z1510⟩,⟨Z2358,(R (R Z6877 u68 68) u108 108),Z2358,Z2358⟩,Z3547⟩,⟨⟨(R u76 Z594 76),(R Z5177 u126 126),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1821,(R (R Z5956 u68 68) u70 70),Z1821,Z1821⟩,⟨Z2678,Z7144,Z2678,Z2678⟩,Z3847⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5423 u90 90),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z2030,(R Z6338 u85 85),Z2030,Z2030⟩,⟨Z2994,(R Z7689 u94 94),Z2994,Z2994⟩,(R Z4468 u126 126)⟩,⟨⟨(R (R Z1285 u81 81) u90 90),(R (R Z5541 u90 90) u126 126),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2158,(R (R Z6719 u68 68) u70 70),Z2158,Z2158⟩,(R u127 Z3248 127),(R (R Z4799 u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4823 u72 72) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1375,Z5606,Z1375,Z1375⟩,⟨Z2203,(R Z6776 u68 68),Z2203,Z2203⟩,(R u63 Z3271 63)⟩,⟨⟨(R u24 Z365 24),Z5063,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1659,Z5766,Z1659,Z1659⟩,⟨(R u48 (R Z2476 u47 47) 48),(R (R Z6988 u70 70) u94 94),(R u48 (R Z2476 u47 47) 48),(R u48 (R Z2476 u47 47) 48)⟩,Z3637⟩,⟨⟨(R u79 Z659 79),(R Z5229 u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1844,(R Z6062 u70 70),Z1844,Z1844⟩,⟨Z2806,Z7359,Z2806,Z2806⟩,(R Z3992 u72 72)⟩,⟨⟨(R Z969 u81 81),Z5461,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R (R Z2079 u72 72) u102 102),(R Z6508 u94 94),(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨Z3080,(R Z7719 u94 94),Z3080,Z3080⟩,(R Z4588 u126 126)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4843 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1407,(R Z5662 u126 126),Z1407,Z1407⟩,⟨(R u48 Z2254 48),(R Z6828 u68 68),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3352⟩,⟨⟨(R u65 Z446 65),(R Z5110 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1759 u102 102) u114 114),(R Z5794 u102 102),(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),(R Z7026 u70 70),(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,Z3684⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z5265,(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R Z1919 u102 102),Z6148,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2880 u54 54),(R Z7585 u94 94),(R Z2880 u54 54),(R Z2880 u54 54)⟩,(R Z4199 u90 90)⟩,⟨⟨(R Z1048 u22 22),(R (R Z5480 u102 102) u126 126),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2121,Z6568,Z2121,Z2121⟩,⟨Z3115,(R Z7754 u108 108),Z3115,Z3115⟩,(R Z4672 u126 126)⟩⟩,⟨⟨⟨Z160,(R Z4862 u72 72),Z160,Z160⟩,⟨Z1469,Z5714,Z1469,Z1469⟩,⟨Z2342,(R (R Z6851 u68 68) u108 108),Z2342,Z2342⟩,Z3458⟩,⟨⟨(R Z510 u90 90),Z5150,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1800,Z5826,Z1800,Z1800⟩,⟨(R u113 Z2635 113),(R Z7118 u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3764⟩,⟨⟨(R u79 Z753 79),Z5295,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1990,Z6282,Z1990,Z1990⟩,⟨(R u113 Z2955 113),Z7645,(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4372 u90 90)⟩,⟨⟨(R u24 Z1202 24),(R (R Z5523 u90 90) u102 102),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2145,Z6660,Z2145,Z2145⟩,⟨(R u127 Z3166 127),Z7812,(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4765 u72 72)⟩⟩,⟨⟨⟨Z260,(R Z4883 u72 72),Z260,Z260⟩,⟨Z1519,(R Z5737 u126 126),Z1519,Z1519⟩,⟨(R u48 Z2362 48),(R Z6900 u70 70),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3579⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z5186 u126 126),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1825,(R Z5990 u68 68),Z1825,Z1825⟩,⟨Z2691,Z7159,Z2691,Z2691⟩,Z3864⟩,⟨⟨(R u86 (R u82 Z902 82) 86),(R Z5429 u90 90),(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨Z2036,Z6412,Z2036,Z2036⟩,⟨(R (R (R Z3016 u90 90) u114 114) u126 126),(R Z7693 u94 94),(R (R (R Z3016 u90 90) u114 114) u126 126),(R (R (R Z3016 u90 90) u114 114) u126 126)⟩,Z4508⟩,⟨⟨Z1292,(R (R Z5550 u90 90) u126 126),Z1292,Z1292⟩,⟨Z2170,(R (R (R Z6726 u68 68) u70 70) u108 108),Z2170,Z2170⟩,(R u127 Z3252 127),(R Z4803 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4828 u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1389,Z5614,Z1389,Z1389⟩,⟨Z2229,(R (R Z6807 u68 68) u94 94),Z2229,Z2229⟩,(R u127 Z3295 127)⟩,⟨⟨(R u24 Z372 24),(R Z5088 u90 90),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5773 u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2509 49),(R Z6997 u70 70),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3647⟩,⟨⟨Z689,(R (R Z5234 u90 90) u126 126),Z689,Z689⟩,⟨(R Z1865 u108 108),(R Z6080 u70 70),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u127 Z2834 127),(R Z7391 u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩,(R Z4024 u72 72)⟩,⟨⟨(R u24 Z977 24),Z5466,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2083,(R Z6518 u94 94),Z2083,Z2083⟩,⟨Z3091,(R (R Z7726 u94 94) u108 108),Z3091,Z3091⟩,(R Z4599 u102 102)⟩⟩,⟨⟨⟨Z88,(R Z4849 u72 72),Z88,Z88⟩,⟨(R u76 Z1426 76),(R Z5671 u126 126),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2295,(R (R (R Z6834 u68 68) u94 94) u108 108),Z2295,Z2295⟩,Z3359⟩,⟨⟨(R u65 Z452 65),Z5127,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1765,(R Z5800 u102 102),Z1765,Z1765⟩,⟨Z2594,(R Z7031 u70 70),Z2594,Z2594⟩,Z3710⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z5270,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1929,Z6160,Z1929,Z1929⟩,⟨(R u118 Z2897 118),(R Z7600 u108 108),(R u118 Z2897 118),(R u118 Z2897 118)⟩,Z4224⟩,⟨⟨(R (R Z1177 u85 85) u88 88),(R Z5493 u126 126),(R (R Z1177 u85 85) u88 88),(R (R Z1177 u85 85) u88 88)⟩,⟨Z2133,Z6592,Z2133,Z2133⟩,⟨(R Z3121 u108 108),(R Z7760 u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩,(R Z4692 u126 126)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4867 u72 72) u126 126),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5718 u102 102),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2347,(R Z6859 u68 68),Z2347,Z2347⟩,Z3500⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z5158 u102 102),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1812,Z5845,Z1812,Z1812⟩,⟨Z2664,(R Z7127 u94 94),Z2664,Z2664⟩,Z3774⟩,⟨⟨(R u15 Z760 15),(R Z5306 u126 126),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2004,(R Z6300 u85 85),Z2004,Z2004⟩,⟨Z2965,(R Z7662 u108 108),Z2965,Z2965⟩,(R Z4400 u90 90)⟩,⟨⟨Z1236,(R Z5532 u90 90),Z1236,Z1236⟩,⟨Z2149,(R Z6676 u108 108),Z2149,Z2149⟩,⟨(R Z3199 u54 54),(R Z7833 u108 108),(R Z3199 u54 54),(R Z3199 u54 54)⟩,(R (R Z4770 u72 72) u90 90)⟩⟩,⟨⟨⟨(R Z271 u22 22),(R Z4889 u72 72),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5744,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2368,(R (R (R Z6941 u70 70) u85 85) u108 108),Z2368,Z2368⟩,Z3593⟩,⟨⟨Z618,Z5209,Z618,Z618⟩,⟨Z1829,(R Z6016 u68 68),Z1829,Z1829⟩,⟨(R Z2695 u114 114),Z7169,(R Z2695 u114 114),(R Z2695 u114 114)⟩,Z3874⟩,⟨⟨Z941,Z5440,Z941,Z941⟩,⟨Z2040,Z6436,Z2040,Z2040⟩,⟨(R u63 Z3037 63),(R (R Z7700 u94 94) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4524⟩,⟨⟨Z1300,(R (R (R Z5558 u90 90) u102 102) u126 126),Z1300,Z1300⟩,⟨Z2180,(R Z6738 u68 68),Z2180,Z2180⟩,(R u127 Z3256 127),(R Z4808 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4832 u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1394,Z5653,Z1394,Z1394⟩,⟨(R Z2238 u108 108),(R Z6815 u68 68),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3317⟩,⟨⟨(R u1 Z414 1),Z5099,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5780,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2518 49),(R Z7005 u70 70),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3661⟩,⟨⟨Z695,Z5247,Z695,Z695⟩,⟨(R (R Z1870 u68 68) u108 108),(R Z6090 u70 70),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u127 Z2846 127),(R (R Z7429 u85 85) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,(R (R Z4048 u72 72) u126 126)⟩,⟨⟨(R u24 Z989 24),Z5471,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2095,Z6540,Z2095,Z2095⟩,⟨Z3096,Z7734,Z3096,Z3096⟩,(R (R Z4620 u102 102) u126 126)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4853 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u76 Z1430 76),(R Z5692 u126 126),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2316 u47 47),(R Z6839 u68 68),(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3376⟩,⟨⟨(R Z481 u12 12),Z5138,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1774,(R Z5805 u102 102),Z1774,Z1774⟩,⟨(R u49 Z2610 49),Z7067,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3735⟩,⟨⟨(R u79 Z745 79),(R Z5277 u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1937,(R Z6250 u94 94),Z1937,Z1937⟩,⟨(R u49 Z2920 49),Z7629,(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R Z4252 u126 126)⟩,⟨⟨(R u24 Z1188 24),Z5500,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2137,(R Z6612 u108 108),Z2137,Z2137⟩,⟨(R u63 Z3126 63),Z7767,(R u63 Z3126 63),(R u63 Z3126 63)⟩,(R Z4728 u126 126)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4871 u72 72) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1503,(R Z5723 u102 102),Z1503,Z1503⟩,⟨(R u48 Z2351 48),(R Z6866 u68 68),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3519⟩,⟨⟨(R u79 Z551 79),(R (R Z5164 u102 102) u126 126),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1817,(R Z5861 u126 126),Z1817,Z1817⟩,⟨Z2670,Z7133,Z2670,Z2670⟩,Z3800⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z5419 u90 90),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z2025,(R Z6320 u85 85),Z2025,Z2025⟩,⟨Z2982,(R Z7673 u108 108),Z2982,Z2982⟩,(R (R Z4420 u90 90) u126 126)⟩,⟨⟨Z1277,(R Z5536 u90 90),Z1277,Z1277⟩,⟨Z2153,Z6692,Z2153,Z2153⟩,⟨(R u63 Z3233 63),(R Z7845 u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩,(R (R Z4775 u72 72) u102 102)⟩⟩,⟨⟨⟨(R u15 Z309 15),(R Z4895 u72 72),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5751 u126 126),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R (R Z2400 u102 102) u112 112) u126 126),(R (R Z6977 u70 70) u108 108),(R (R (R Z2400 u102 102) u112 112) u126 126),(R (R (R Z2400 u102 102) u112 112) u126 126)⟩,Z3614⟩,⟨⟨(R u15 Z631 15),Z5215,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1833,(R Z6028 u68 68),Z1833,Z1833⟩,⟨Z2700,(R Z7332 u94 94),Z2700,Z2700⟩,Z3880⟩,⟨⟨Z951,(R Z5445 u102 102),Z951,Z951⟩,⟨(R u48 Z2045 48),(R Z6450 u94 94),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u127 Z3051 127),(R (R Z7707 u94 94) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4544⟩,⟨⟨Z1343,(R Z5584 u90 90),Z1343,Z1343⟩,⟨(R Z2184 u108 108),(R (R Z6764 u68 68) u85 85),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u127 Z3260 127),(R (R Z4813 u72 72) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4818 u72 72) u90 90),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1369,Z5601,Z1369,Z1369⟩,⟨Z2191,(R Z6772 u68 68),Z2191,Z2191⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z344 79),(R Z5059 u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z5759 u102 102),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u48 Z2466 48),(R (R Z6985 u70 70) u94 94),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3620⟩,⟨⟨(R u79 Z656 79),(R Z5225 u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1838,(R Z6054 u70 70),Z1838,Z1838⟩,⟨(R u113 Z2743 113),(R Z7349 u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3886⟩,⟨⟨(R Z964 u81 81),(R Z5455 u102 102),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u48 Z2050 48),(R Z6496 u94 94),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u127 Z3063 127),(R Z7715 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4568⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4840 u72 72) u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1401,Z5658,Z1401,Z1401⟩,⟨(R u48 Z2248 48),(R (R Z6824 u68 68) u108 108),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3325⟩,⟨⟨(R u65 Z437 65),(R Z5105 u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1736,(R Z5789 u102 102),Z1736,Z1736⟩,⟨(R u113 Z2534 113),(R Z7018 u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3675⟩,⟨⟨(R Z719 u70 70),Z5258,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1896,Z6130,Z1896,Z1896⟩,⟨Z2855,Z7577,Z2855,Z2855⟩,Z4168⟩,⟨⟨(R (R Z1021 u68 68) u88 88),(R Z5476 u102 102),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z2112,Z6558,Z2112,Z2112⟩,⟨Z3108,Z7745,Z3108,Z3108⟩,Z4656⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R Z4859 u72 72) u102 102),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R Z1442 u90 90),Z5710,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2330,(R Z6845 u68 68),Z2330,Z2330⟩,Z3451⟩,⟨⟨(R u76 Z496 76),Z5145,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1797,(R (R Z5816 u102 102) u126 126),Z1797,Z1797⟩,⟨(R u113 Z2632 113),Z7106,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3761⟩,⟨⟨(R u79 Z750 79),(R Z5283 u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1977,(R Z6276 u108 108),Z1977,Z1977⟩,⟨(R u113 Z2947 113),(R (R Z7638 u94 94) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4360⟩,⟨⟨(R u24 Z1199 24),(R Z5511 u90 90),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2142,(R Z6636 u108 108),Z2142,Z2142⟩,⟨(R u127 Z3163 127),Z7795,(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4758 u72 72)⟩⟩,⟨⟨⟨Z251,(R Z4880 u72 72),Z251,Z251⟩,⟨Z1512,Z5733,Z1512,Z1512⟩,⟨(R u48 Z2359 48),(R Z6878 u68 68),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3566⟩,⟨⟨(R u76 Z603 76),Z5178,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1822,(R Z5966 u68 68),Z1822,Z1822⟩,⟨Z2679,Z7151,Z2679,Z2679⟩,Z3854⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5424 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u48 Z2032 48),(R Z6340 u85 85),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z3012 u114 114) u126 126),(R Z7690 u94 94),(R (R Z3012 u114 114) u126 126),(R (R Z3012 u114 114) u126 126)⟩,Z4472⟩,⟨⟨(R (R Z1286 u81 81) u90 90),(R (R Z5542 u90 90) u102 102),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2162,(R (R (R Z6720 u68 68) u70 70) u94 94),Z2162,Z2162⟩,(R u127 Z3249 127),(R Z4800 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4824 u72 72) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1376,(R Z5607 u126 126),Z1376,Z1376⟩,⟨(R Z2210 u47 47),(R Z6778 u68 68),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨Z366,(R Z5064 u102 102),Z366,Z366⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5768,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 (R Z2477 u47 47) 48),(R (R Z6989 u70 70) u94 94),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,Z3639⟩,⟨⟨(R u79 Z660 79),(R Z5230 u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1845,(R Z6064 u70 70),Z1845,Z1845⟩,⟨(R u63 Z2808 63),(R Z7365 u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩,(R (R Z3996 u72 72) u90 90)⟩,⟨⟨Z970,Z5462,Z970,Z970⟩,⟨(R (R (R Z2080 u72 72) u102 102) u112 112),(R Z6512 u94 94),(R (R (R Z2080 u72 72) u102 102) u112 112),(R (R (R Z2080 u72 72) u102 102) u112 112)⟩,⟨Z3085,(R Z7722 u94 94),Z3085,Z3085⟩,(R Z4593 u102 102)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4846 u72 72),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1409,(R Z5663 u102 102),Z1409,Z1409⟩,⟨Z2256,(R (R Z6829 u68 68) u94 94),Z2256,Z2256⟩,Z3353⟩,⟨⟨(R u65 Z447 65),(R Z5113 u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1760 u102 102),(R (R Z5795 u102 102) u126 126),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2543 49),(R (R Z7027 u70 70) u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3686⟩,⟨⟨(R u15 Z727 15),Z5266,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1920 u102 102),(R Z6150 u108 108),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u118 Z2886 118),(R Z7587 u94 94),(R u118 Z2886 118),(R u118 Z2886 118)⟩,(R Z4200 u90 90)⟩,⟨⟨(R u24 Z1130 24),Z5486,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2125,Z6572,Z2125,Z2125⟩,⟨(R Z3118 u108 108),Z7755,(R Z3118 u108 108),(R Z3118 u108 108)⟩,Z4676⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4863 u72 72),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1470,Z5715,Z1470,Z1470⟩,⟨Z2343,(R Z6853 u68 68),Z2343,Z2343⟩,Z3460⟩,⟨⟨Z512,Z5154,Z512,Z512⟩,⟨Z1801,Z5838,Z1801,Z1801⟩,⟨(R u113 Z2636 113),(R Z7121 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3765⟩,⟨⟨(R u79 Z755 79),Z5296,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1999 u47 47),Z6284,(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u113 Z2956 113),(R Z7647 u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4380 u90 90)⟩,⟨⟨(R u24 (R Z1203 u22 22) 24),(R Z5525 u90 90),(R u24 (R Z1203 u22 22) 24),(R u24 (R Z1203 u22 22) 24)⟩,⟨Z2146,Z6664,Z2146,Z2146⟩,⟨(R Z3175 u126 126),(R Z7824 u108 108),(R Z3175 u126 126),(R Z3175 u126 126)⟩,(R Z4766 u72 72)⟩⟩,⟨⟨⟨Z262,(R Z4886 u72 72),Z262,Z262⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5740,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u48 Z2363 48),(R (R Z6921 u70 70) u94 94),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3585⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),(R Z5191 u126 126),(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨Z1826,(R Z5992 u68 68),Z1826,Z1826⟩,⟨Z2692,Z7162,Z2692,Z2692⟩,Z3866⟩,⟨⟨(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114),(R (R Z5430 u90 90) u126 126),(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114),(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114)⟩,⟨Z2037,Z6420,Z2037,Z2037⟩,⟨(R (R (R Z3017 u90 90) u114 114) u126 126),(R Z7694 u94 94),(R (R (R Z3017 u90 90) u114 114) u126 126),(R (R (R Z3017 u90 90) u114 114) u126 126)⟩,(R Z4512 u126 126)⟩,⟨⟨Z1294,(R (R Z5552 u90 90) u102 102),Z1294,Z1294⟩,⟨Z2171,(R (R Z6727 u68 68) u70 70),Z2171,Z2171⟩,(R u127 Z3253 127),(R (R Z4804 u72 72) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4829 u72 72) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1390,Z5615,Z1390,Z1390⟩,⟨Z2230,(R Z6808 u68 68),Z2230,Z2230⟩,(R u127 Z3297 127)⟩,⟨⟨Z375,Z5090,Z375,Z375⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5776,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2510 49),(R Z6998 u70 70),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3651⟩,⟨⟨Z691,Z5236,Z691,Z691⟩,⟨(R (R Z1866 u68 68) u108 108),(R (R Z6082 u70 70) u108 108),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u127 Z2837 127),Z7392,(R u127 Z2837 127),(R u127 Z2837 127)⟩,(R Z4028 u72 72)⟩,⟨⟨Z980,Z5467,Z980,Z980⟩,⟨Z2084,(R Z6522 u94 94),Z2084,Z2084⟩,⟨Z3093,(R Z7727 u94 94),Z3093,Z3093⟩,(R Z4600 u102 102)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4850 u72 72) u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1427,(R Z5677 u102 102),Z1427,Z1427⟩,⟨Z2300,(R (R Z6835 u68 68) u94 94),Z2300,Z2300⟩,Z3372⟩,⟨⟨Z455,Z5133,Z455,Z455⟩,⟨Z1770,(R (R Z5801 u102 102) u126 126),Z1770,Z1770⟩,⟨(R u49 Z2597 49),(R Z7033 u70 70),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3719⟩,⟨⟨(R u79 Z742 79),Z5274,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1931,Z6168,Z1931,Z1931⟩,⟨(R u118 Z2899 118),Z7604,(R u118 Z2899 118),(R u118 Z2899 118)⟩,Z4232⟩,⟨⟨(R (R Z1179 u85 85) u88 88),Z5496,(R (R Z1179 u85 85) u88 88),(R (R Z1179 u85 85) u88 88)⟩,⟨Z2134,Z6600,Z2134,Z2134⟩,⟨(R Z3122 u108 108),(R Z7762 u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩,Z4704⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R Z4868 u72 72) u102 102),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R Z1496 u94 94),(R Z5719 u102 102),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2348,(R Z6860 u68 68),Z2348,Z2348⟩,Z3501⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z5159 u102 102),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1813,(R Z5846 u126 126),Z1813,Z1813⟩,⟨Z2667,Z7128,Z2667,Z2667⟩,Z3793⟩,⟨⟨(R u15 Z761 15),Z5310,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2009,(R (R Z6306 u85 85) u94 94),Z2009,Z2009⟩,⟨Z2977,(R Z7668 u108 108),Z2977,Z2977⟩,(R Z4404 u90 90)⟩,⟨⟨Z1238,(R (R Z5533 u90 90) u102 102),Z1238,Z1238⟩,⟨Z2150,(R Z6680 u108 108),Z2150,Z2150⟩,⟨Z3200,(R Z7836 u108 108),Z3200,Z3200⟩,(R Z4771 u72 72)⟩⟩,⟨⟨⟨(R Z272 u22 22),(R Z4891 u72 72),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5745,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2381,(R Z6970 u70 70),Z2381,Z2381⟩,Z3595⟩,⟨⟨(R u15 Z620 15),Z5211,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1830,(R Z6018 u68 68),Z1830,Z1830⟩,⟨(R Z2696 u114 114),Z7171,(R Z2696 u114 114),(R Z2696 u114 114)⟩,Z3875⟩,⟨⟨Z948,Z5441,Z948,Z948⟩,⟨(R u48 Z2041 48),Z6438,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u127 Z3045 127),(R Z7701 u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4528⟩,⟨⟨Z1307,(R Z5566 u90 90),Z1307,Z1307⟩,⟨Z2181,(R Z6739 u68 68),Z2181,Z2181⟩,(R u127 Z3257 127),(R Z4810 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4835 u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1395,(R Z5654 u102 102),Z1395,Z1395⟩,⟨(R Z2240 u108 108),(R Z6817 u68 68),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3318⟩,⟨⟨(R u1 Z415 1),Z5100,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1712,Z5781,Z1712,Z1712⟩,⟨(R u49 Z2524 49),(R (R Z7011 u70 70) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3666⟩,⟨⟨Z697,Z5248,Z697,Z697⟩,⟨Z1871,(R Z6092 u70 70),Z1871,Z1871⟩,⟨(R u127 Z2847 127),(R (R Z7440 u85 85) u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z4148⟩,⟨⟨(R u82 Z998 82),(R Z5472 u126 126),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2096,Z6541,Z2096,Z2096⟩,⟨Z3097,(R Z7736 u108 108),Z3097,Z3097⟩,Z4624⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4854 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u76 Z1437 76),(R Z5701 u126 126),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R Z2319 u47 47),(R Z6840 u68 68),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3380⟩,⟨⟨(R Z483 u12 12),(R Z5139 u102 102),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1783,(R Z5809 u102 102),Z1783,Z1783⟩,⟨(R u113 Z2621 113),(R Z7081 u85 85),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3756⟩,⟨⟨(R u79 Z746 79),(R Z5278 u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1942,(R Z6252 u94 94),Z1942,Z1942⟩,⟨(R u49 Z2932 49),Z7631,(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4316 u90 90)⟩,⟨⟨(R u24 Z1189 24),Z5506,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2138,Z6616,Z2138,Z2138⟩,⟨(R u63 Z3127 63),(R Z7771 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4732 u126 126)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4873 u72 72) u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1504,(R (R Z5724 u102 102) u126 126),Z1504,Z1504⟩,⟨(R u48 Z2352 48),(R Z6873 u68 68),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3521⟩,⟨⟨(R u79 Z555 79),Z5166,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1818,(R Z5868 u126 126),Z1818,Z1818⟩,⟨Z2671,Z7134,Z2671,Z2671⟩,Z3823⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z5420 u90 90),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z2027,(R Z6328 u85 85),Z2027,Z2027⟩,⟨Z2984,(R Z7678 u108 108),Z2984,Z2984⟩,Z4432⟩,⟨⟨Z1280,(R Z5537 u90 90),Z1280,Z1280⟩,⟨Z2154,Z6700,Z2154,Z2154⟩,⟨(R u63 Z3234 63),(R Z7847 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩,(R Z4777 u72 72)⟩⟩,⟨⟨⟨(R u15 Z320 15),(R (R Z4897 u72 72) u126 126),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1606,(R Z5752 u126 126),Z1606,Z1606⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6978 u70 70),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3615⟩,⟨⟨(R u79 Z645 79),Z5219,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1834,(R Z6032 u70 70),Z1834,Z1834⟩,⟨(R u49 Z2719 49),(R Z7338 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3881⟩,⟨⟨Z952,Z5451,Z952,Z952⟩,⟨Z2046,Z6454,Z2046,Z2046⟩,⟨(R u127 Z3056 127),(R Z7709 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4548⟩,⟨⟨Z1363,(R (R Z5586 u90 90) u126 126),Z1363,Z1363⟩,⟨(R Z2185 u108 108),(R Z6767 u68 68),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u127 Z3263 127),(R (R Z4814 u72 72) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4819 u72 72) u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1370,Z5602,Z1370,Z1370⟩,⟨Z2197,(R (R Z6774 u68 68) u108 108),Z2197,Z2197⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z346 79),Z5061,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1656 u88 88) u94 94),(R (R Z5760 u102 102) u126 126),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u48 Z2467 48),(R (R Z6986 u70 70) u94 94),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3632⟩,⟨⟨(R u79 Z657 79),(R (R Z5226 u90 90) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1839,(R (R Z6058 u70 70) u94 94),Z1839,Z1839⟩,⟨(R u118 (R u86 Z2783 86) 118),(R Z7350 u94 94),(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩,Z3930⟩,⟨⟨(R Z966 u81 81),Z5457,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2062,(R Z6500 u94 94),Z2062,Z2062⟩,⟨Z3068,(R Z7717 u94 94),Z3068,Z3068⟩,Z4572⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4841 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1403,Z5660,Z1403,Z1403⟩,⟨Z2250,(R Z6825 u68 68),Z2250,Z2250⟩,Z3327⟩,⟨⟨(R u65 Z440 65),(R (R Z5106 u90 90) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1737,(R Z5790 u102 102),Z1737,Z1737⟩,⟨(R u113 Z2535 113),(R (R Z7022 u70 70) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3680⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z5259 u102 102),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z1897,Z6132,Z1897,Z1897⟩,⟨Z2859,(R (R Z7583 u94 94) u108 108),Z2859,Z2859⟩,Z4184⟩,⟨⟨(R Z1044 u22 22),(R Z5478 u102 102),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2115,Z6560,Z2115,Z2115⟩,⟨Z3110,(R Z7749 u108 108),Z3110,Z3110⟩,Z4664⟩⟩,⟨⟨⟨Z148,(R Z4860 u72 72),Z148,Z148⟩,⟨Z1447,Z5711,Z1447,Z1447⟩,⟨Z2331,(R Z6847 u68 68),Z2331,Z2331⟩,Z3452⟩,⟨⟨(R u76 Z498 76),Z5146,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1798,Z5817,Z1798,Z1798⟩,⟨(R u113 Z2633 113),(R Z7107 u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3762⟩,⟨⟨(R u79 Z751 79),(R (R Z5284 u102 102) u126 126),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1978,Z6278,Z1978,Z1978⟩,⟨(R u113 Z2952 113),(R Z7640 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4364⟩,⟨⟨(R u24 Z1200 24),(R Z5521 u90 90),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2143,Z6644,Z2143,Z2143⟩,⟨(R u127 Z3164 127),Z7799,(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R (R Z4759 u72 72) u102 102)⟩⟩,⟨⟨⟨Z256,(R Z4881 u72 72),Z256,Z256⟩,⟨Z1513,Z5735,Z1513,Z1513⟩,⟨(R u48 Z2360 48),(R Z6880 u68 68),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3572⟩,⟨⟨(R u76 (R Z612 u68 68) 76),Z5180,(R u76 (R Z612 u68 68) 76),(R u76 (R Z612 u68 68) 76)⟩,⟨Z1823,(R Z5982 u68 68),Z1823,Z1823⟩,⟨Z2680,Z7157,Z2680,Z2680⟩,Z3860⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5425 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2034,(R Z6406 u94 94),Z2034,Z2034⟩,⟨(R (R (R Z3013 u90 90) u114 114) u126 126),(R Z7691 u94 94),(R (R (R Z3013 u90 90) u114 114) u126 126),(R (R (R Z3013 u90 90) u114 114) u126 126)⟩,Z4488⟩,⟨⟨(R Z1287 u81 81),(R Z5544 u90 90),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2167,(R (R Z6721 u68 68) u70 70),Z2167,Z2167⟩,(R u127 Z3250 127),(R Z4801 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4825 u72 72) u90 90) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1382,(R Z5608 u102 102),Z1382,Z1382⟩,⟨(R Z2212 u47 47),(R (R (R Z6788 u68 68) u85 85) u108 108),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u24 Z367 24),Z5071,(R u24 Z367 24),(R u24 Z367 24)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5771,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 (R Z2478 u47 47) 48),(R (R Z6991 u70 70) u94 94),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,Z3641⟩,⟨⟨Z671,(R Z5232 u90 90),Z671,Z671⟩,⟨Z1847,(R Z6068 u70 70),Z1847,Z1847⟩,⟨(R u63 Z2820 63),(R Z7388 u108 108),(R u63 Z2820 63),(R u63 Z2820 63)⟩,(R Z4008 u72 72)⟩,⟨⟨(R u24 Z975 24),(R Z5463 u126 126),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R (R Z2081 u72 72) u112 112),(R (R Z6514 u94 94) u108 108),(R (R Z2081 u72 72) u112 112),(R (R Z2081 u72 72) u112 112)⟩,⟨Z3086,(R (R Z7723 u94 94) u108 108),Z3086,Z3086⟩,(R Z4596 u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4847 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1412,Z5665,Z1412,Z1412⟩,⟨(R u48 Z2259 48),(R (R Z6830 u68 68) u94 94),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3355⟩,⟨⟨(R u65 Z449 65),(R (R Z5114 u90 90) u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1761 u102 102) u114 114),(R Z5796 u102 102),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨(R u49 Z2544 49),(R (R Z7028 u70 70) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3697⟩,⟨⟨(R u15 Z731 15),(R Z5267 u126 126),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1922 u102 102),(R Z6152 u108 108),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u118 Z2888 118),Z7591,(R u118 Z2888 118),(R u118 Z2888 118)⟩,Z4204⟩,⟨⟨(R u24 Z1136 24),Z5491,(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2130,(R Z6584 u108 108),Z2130,Z2130⟩,⟨Z3119,Z7758,Z3119,Z3119⟩,Z4684⟩⟩,⟨⟨⟨Z164,(R Z4865 u72 72),Z164,Z164⟩,⟨Z1492,(R Z5716 u126 126),Z1492,Z1492⟩,⟨Z2344,(R Z6855 u68 68),Z2344,Z2344⟩,Z3465⟩,⟨⟨(R u15 Z531 15),Z5155,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1808,Z5841,Z1808,Z1808⟩,⟨Z2645,(R (R Z7123 u94 94) u108 108),Z2645,Z2645⟩,Z3769⟩,⟨⟨(R u79 Z757 79),(R Z5297 u126 126),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z2001 u47 47),Z6290,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u113 Z2958 113),Z7653,(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4384 u90 90)⟩,⟨⟨(R u24 (R Z1205 u22 22) 24),(R Z5530 u90 90),(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨Z2147,Z6672,Z2147,Z2147⟩,⟨Z3196,(R Z7826 u108 108),Z3196,Z3196⟩,(R (R Z4767 u72 72) u126 126)⟩⟩,⟨⟨⟨(R Z268 u22 22),(R Z4887 u72 72),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5741,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u48 Z2364 48),(R (R Z6927 u70 70) u108 108),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3589⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),(R Z5192 u126 126),(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨Z1827,(R Z6000 u68 68),Z1827,Z1827⟩,⟨Z2693,(R Z7163 u108 108),Z2693,Z2693⟩,Z3868⟩,⟨⟨Z917,Z5431,Z917,Z917⟩,⟨(R u48 Z2038 48),Z6428,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u63 Z3024 63),(R Z7696 u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4516⟩,⟨⟨Z1295,(R (R Z5556 u90 90) u102 102),Z1295,Z1295⟩,⟨Z2172,(R (R Z6728 u68 68) u70 70),Z2172,Z2172⟩,(R u127 Z3254 127),(R Z4806 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4830 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1392,(R Z5622 u102 102),Z1392,Z1392⟩,⟨(R Z2236 u108 108),(R Z6809 u68 68),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u127 Z3299 127)⟩,⟨⟨Z406,Z5091,Z406,Z406⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5777,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2514 49),(R Z7000 u70 70),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3654⟩,⟨⟨Z693,(R Z5238 u102 102),Z693,Z693⟩,⟨(R (R Z1868 u68 68) u108 108),(R (R Z6084 u70 70) u108 108),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u127 Z2840 127),Z7396,(R u127 Z2840 127),(R u127 Z2840 127)⟩,(R Z4040 u72 72)⟩,⟨⟨(R u24 Z987 24),Z5468,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2086,(R Z6524 u94 94),Z2086,Z2086⟩,⟨Z3094,(R Z7729 u94 94),Z3094,Z3094⟩,(R Z4604 u102 102)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4851 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u76 Z1428 76),(R Z5678 u102 102),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2303,(R (R Z6836 u68 68) u94 94),Z2303,Z2303⟩,Z3373⟩,⟨⟨Z459,Z5136,Z459,Z459⟩,⟨Z1772,(R Z5802 u102 102),Z1772,Z1772⟩,⟨(R u49 Z2598 49),(R Z7035 u70 70),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3725⟩,⟨⟨(R u79 Z743 79),Z5275,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1933,(R Z6234 u85 85),Z1933,Z1933⟩,⟨(R Z2910 u88 88),Z7617,(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z4244⟩,⟨⟨(R Z1180 u88 88),Z5497,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2135,Z6604,Z2135,Z2135⟩,⟨(R Z3123 u108 108),Z7763,(R Z3123 u108 108),(R Z3123 u108 108)⟩,(R Z4708 u126 126)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4869 u72 72) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z5720 u102 102),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u48 Z2349 48),(R (R Z6864 u68 68) u108 108),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3503⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z5160 u102 102),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1814,(R Z5852 u126 126),Z1814,Z1814⟩,⟨Z2668,Z7131,Z2668,Z2668⟩,Z3794⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z5312 u126 126),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z2010,(R Z6310 u85 85),Z2010,Z2010⟩,⟨Z2978,Z7670,Z2978,Z2978⟩,(R Z4412 u90 90)⟩,⟨⟨Z1273,(R Z5534 u90 90),Z1273,Z1273⟩,⟨Z2151,(R Z6686 u108 108),Z2151,Z2151⟩,⟨(R Z3201 u54 54),Z7839,(R Z3201 u54 54),(R Z3201 u54 54)⟩,(R Z4773 u72 72)⟩⟩,⟨⟨⟨(R Z273 u22 22),(R Z4892 u72 72),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5746 u126 126),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R (R Z2395 u102 102) u112 112) u126 126),(R (R Z6971 u70 70) u94 94),(R (R (R Z2395 u102 102) u112 112) u126 126),(R (R (R Z2395 u102 102) u112 112) u126 126)⟩,Z3596⟩,⟨⟨(R u15 Z621 15),Z5212,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1831,(R Z6020 u68 68),Z1831,Z1831⟩,⟨(R Z2697 u114 114),(R Z7321 u94 94),(R Z2697 u114 114),(R Z2697 u114 114)⟩,Z3878⟩,⟨⟨Z949,(R Z5442 u126 126),Z949,Z949⟩,⟨Z2043,Z6440,Z2043,Z2043⟩,⟨(R u127 Z3049 127),(R Z7705 u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4532⟩,⟨⟨(R Z1309 u18 18),(R (R Z5571 u90 90) u126 126),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2182,(R Z6745 u68 68),Z2182,Z2182⟩,(R u127 Z3258 127),(R Z4811 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z4836 u72 72),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1396,Z5655,Z1396,Z1396⟩,⟨Z2241,(R (R Z6818 u68 68) u94 94),Z2241,Z2241⟩,Z3319⟩,⟨⟨(R u1 Z421 1),(R Z5101 u126 126),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1723,Z5786,Z1723,Z1723⟩,⟨(R u113 Z2530 113),(R Z7012 u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3670⟩,⟨⟨Z704,(R Z5249 u102 102),Z704,Z704⟩,⟨Z1873,(R Z6098 u70 70),Z1873,Z1873⟩,⟨(R u127 Z2849 127),(R (R Z7443 u85 85) u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z4152⟩,⟨⟨(R u82 Z1000 82),(R Z5473 u102 102),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2107,Z6548,Z2107,Z2107⟩,⟨Z3099,Z7738,Z3099,Z3099⟩,Z4628⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4856 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1438,(R Z5707 u126 126),Z1438,Z1438⟩,⟨Z2326,(R Z6841 u68 68),Z2326,Z2326⟩,Z3395⟩,⟨⟨(R u76 Z486 76),Z5141,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1788,(R (R Z5810 u102 102) u126 126),Z1788,Z1788⟩,⟨(R u113 Z2622 113),Z7100,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3758⟩,⟨⟨(R u79 Z747 79),(R Z5279 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1945 u54 54),Z6254,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u113 Z2940 113),(R Z7633 u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z4328⟩,⟨⟨(R u24 Z1190 24),(R Z5507 u126 126),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2139,Z6620,Z2139,Z2139⟩,⟨(R u63 Z3128 63),(R Z7777 u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4753 u72 72)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4874 u72 72) u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1506,Z5729,Z1506,Z1506⟩,⟨Z2354,(R (R Z6874 u68 68) u108 108),Z2354,Z2354⟩,Z3525⟩,⟨⟨(R u79 Z556 79),Z5170,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1819,Z5914,Z1819,Z1819⟩,⟨Z2672,Z7136,Z2672,Z2672⟩,Z3828⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5421 u90 90),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z2028,(R (R Z6330 u85 85) u108 108),Z2028,Z2028⟩,⟨Z2986,(R Z7679 u108 108),Z2986,Z2986⟩,Z4444⟩,⟨⟨(R (R Z1282 u81 81) u90 90),(R Z5539 u90 90),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2155,Z6708,Z2155,Z2155⟩,(R u63 Z3237 63),(R Z4781 u72 72)⟩⟩,⟨⟨⟨(R u79 Z340 79),(R Z4901 u72 72),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u24 Z1617 24),(R Z5753 u102 102),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6981 u70 70),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3616⟩,⟨⟨(R u79 Z646 79),Z5220,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1835,(R Z6038 u70 70),Z1835,Z1835⟩,⟨(R u118 (R u113 Z2727 113) 118),Z7340,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3882⟩,⟨⟨Z953,Z5452,Z953,Z953⟩,⟨(R u48 Z2047 48),Z6466,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u127 Z3057 127),(R Z7711 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4552 u126 126)⟩,⟨⟨Z1364,Z5587,Z1364,Z1364⟩,⟨(R Z2186 u108 108),(R (R Z6768 u68 68) u94 94),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3264,(R (R Z4815 u72 72) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19062 ok19062)
