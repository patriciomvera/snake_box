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
private def s33367 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408249) (lf 13556596804) (lf 90117)) (node (lf 10773096719422698307588) (lf 819734300642869264) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12249124504285601103884) (lf 7084369475098456277038) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 13724936103172250681444) (lf 1098989372571549770) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 756683911430455428) (lf 107214597963800) (lf 1099005860212703300) (lf 756683911430455428)) (node (lf 129205167022219) (lf 864786790262095896) (lf 129205167022219) (lf 129205167022219)) (node (lf 2040021) (lf 7822347334334842257472) (lf 2040021) (lf 2040021)) (node (lf 68727732084845) (lf 891787497708224520) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10035172900632860393480) (lf 119857706909740) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 93696104730989123407855638) (lf 1080949679992438812) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7852564549) (lf 945860934235734024) (lf 7852564549) (lf 7852564549)) (node (lf 3391773) (lf 76971988516876) (lf 3391773) (lf 3391773))) (node (node (lf 1946378251) (lf 117660831105100) (lf 1946378251) (lf 1946378251)) (node (lf 1564859) (lf 1134999473396219944) (lf 1564859) (lf 1564859)) (node (lf 68727060930661) (lf 860285396771553322) (lf 68727060930661) (lf 68727060930661)) (node (lf 3490121) (lf 127554355527716) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1335435) (lf 3383707) (lf 129756465823826) (lf 1335435)) (node (lf 100617059377319) (lf 8855301925681393827856) (lf 100617059377319) (lf 100617059377319)) (node (lf 16107815056) (lf 1116988373153185838) (lf 16107815056) (lf 16107815056)) (node (lf 2023543) (lf 76974940848136) (lf 2023543) (lf 2023543))) (node (node (lf 11476787339) (lf 878301993364799516) (lf 8707908148962381332554) (lf 11476787339)) (node (lf 11142328850567594852366) (lf 102259682131992) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51133398294605) (lf 963883575726948428) (lf 51133398294605) (lf 51133398294605)) (node (lf 1007711) (lf 8707809033486695284744) (lf 1007711) (lf 1007711))) (node (node (lf 10403094675) (lf 963877534318641198) (lf 10403094675) (lf 10403094675)) (node (lf 35737953558553) (lf 8043645193033766928412) (lf 35737953558553) (lf 35737953558553)) (node (lf 16040927463) (lf 76972189843468) (lf 16040927463) (lf 16040927463)) (node (lf 3326245) (lf 90169885884436) (lf 3326245) (lf 3326245))) (node (node (lf 51129237069845) (lf 1080980471888609364) (lf 51129237069845) (lf 51129237069845)) (node (lf 1728707) (lf 8855419032465845207080) (lf 1728707) (lf 1728707)) (node (lf 138554573168874) (lf 14093639762) (lf 138554573168874) (lf 138554573168874)) (node (lf 3162451) (lf 1044925280483508260) (lf 3162451) (lf 3162451)))) (node (node (node (lf 9463472261) (lf 734172510832263184) (lf 8707809056576439468082) (lf 9463472261)) (node (lf 31338833174537) (lf 819740897712504856) (lf 31338833174537) (lf 31338833174537)) (node (lf 8929206034056095482002) (lf 7822284278442500816950) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 70926621122617) (lf 6272631650169745866760) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 81000834017446539126980612) (lf 92369915838504) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11289920815357025861650) (lf 138546787221528) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 778327) (lf 8855392031758801862734) (lf 778327) (lf 778327)) (node (lf 8658034753) (lf 6789140486433576091660) (lf 8658034753) (lf 8658034753))) (node (node (lf 10182981046451145187346) (lf 981891933365026870) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 16711688377) (lf 864783491727196200) (lf 16711688377) (lf 16711688377)) (node (lf 136905372803303) (lf 9932890132) (lf 136905372803303) (lf 136905372803303)) (node (lf 3195187) (lf 129752305074196) (lf 3195187) (lf 3195187))) (node (node (lf 270351) (lf 1135043456478969976) (lf 270351) (lf 270351)) (node (lf 7047012361) (lf 1080963973643681836) (lf 7047012361) (lf 7047012361)) (node (lf 16040714415) (lf 1044940128856637490) (lf 16040714415) (lf 16040714415)) (node (lf 3490139) (lf 97867943788586) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11208351879) (lf 954870333050617872) (lf 1098979471933538360) (lf 11208351879)) (node (lf 128105521160329) (lf 981877083783626776) (lf 128105521160329) (lf 128105521160329)) (node (lf 16443416725) (lf 9298276005921082507318) (lf 16443416725) (lf 16443416725)) (node (lf 1121531563521933496) (lf 101164197019656) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5301739535) (lf 1080971124227833896) (lf 5301739535) (lf 5301739535)) (node (lf 1515669) (lf 756690504405811228) (lf 1515669) (lf 1515669)) (node (lf 1892547) (lf 860264503768612872) (lf 1892547) (lf 1892547)) (node (lf 3408145) (lf 108861046964236) (lf 3408145) (lf 3408145))) (node (node (lf 14429642899) (lf 1135009371618508858) (lf 14429642899) (lf 14429642899)) (node (lf 1581243) (lf 9150404808059149271080) (lf 1581243) (lf 1581243)) (node (lf 7315742795) (lf 11006369828) (lf 7315742795) (lf 7315742795)) (node (lf 3440961) (lf 8707773011286746021908) (lf 3440961) (lf 3440961))) (node (node (lf 4362346525) (lf 702640711807500304) (lf 4362346525) (lf 4362346525)) (node (lf 1053962173398212802) (lf 131948912148524) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7852679251) (lf 127550328922180) (lf 7852679251) (lf 7852679251)) (node (lf 3244397) (lf 11945934898) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 155659) (lf 3506553) (lf 15838576708) (lf 155659)) (node (lf 10773348923200854310916) (lf 1080943082922672144) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12322920488879339945998) (lf 9297978763947629002798) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13724936103172250566740) (lf 1062964968028889170) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 92368641532038) (lf 13086851096) (lf 945864779573641286) (lf 92368641532038)) (node (lf 1053944578863022218) (lf 1080959575597105176) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 67626206978123) (lf 7896161332227578953792) (lf 67626206978123) (lf 67626206978123)) (node (lf 14020102025499227619420) (lf 1044909887320522760) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1224996691971784712) (lf 138549404860460) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 135802102669479) (lf 783712102170083356) (lf 135802102669479) (lf 135802102669479)) (node (lf 16443580645) (lf 1044909887320743944) (lf 16443580645) (lf 16443580645)) (node (lf 3522845) (lf 7453376395475658784780) (lf 3522845) (lf 3522845))) (node (node (lf 10537361555) (lf 136352529055820) (lf 10537361555) (lf 10537361555)) (node (lf 1441187619047669792) (lf 8855364989270316662824) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 68726792233005) (lf 945860936517435434) (lf 68726792233005) (lf 68726792233005)) (node (lf 3244363) (lf 8707691955289546227748) (lf 3244363) (lf 3244363)))) (node (node (node (lf 7158066364012550996100) (lf 3539327) (lf 16375513180) (lf 7158066364012550996100)) (node (lf 127005875314855) (lf 954842291477512208) (lf 127005875314855) (lf 127005875314855)) (node (lf 50033618214931) (lf 7896161322331974303790) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130803) (lf 8559919828922833928200) (lf 16712130803) (lf 16712130803))) (node (node (lf 13624500363) (lf 89620667269148) (lf 1098993765584699474) (lf 13624500363)) (node (lf 131403384971407) (lf 105558217064472) (lf 131403384971407) (lf 131403384971407)) (node (lf 51133398229021) (lf 963886874261880908) (lf 51133398229021) (lf 51133398229021)) (node (lf 115457138689183988937637950) (lf 1098953083654471688) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14161207443) (lf 1080971124630487086) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136281) (lf 927827290380402716) (lf 66524279136281) (lf 66524279136281)) (node (lf 16040911047) (lf 909804096918732812) (lf 16040911047) (lf 16040911047)) (node (lf 3424553) (lf 738671708923527188) (lf 3424553) (lf 3424553))) (node (node (lf 85837127537679366701088780) (lf 1080981571400237142) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1630279) (lf 9298275998224501112872) (lf 1630279) (lf 1630279)) (node (lf 7584211047) (lf 15570821224) (lf 7584211047) (lf 7584211047)) (node (lf 3342675) (lf 93469628776486) (lf 3342675) (lf 3342675)))) (node (node (node (lf 11074117765) (lf 89619861700624) (lf 945857082321043512) (lf 11074117765)) (node (lf 57728185999397) (lf 954848888546885656) (lf 57728185999397) (lf 57728185999397)) (node (lf 51132995624981) (lf 927841584031563830) (lf 51132995624981) (lf 51132995624981)) (node (lf 13872528070710259515448) (lf 738665111853760520) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 86321394720907) (lf 837761900606865448) (lf 86321394720907) (lf 86321394720907)) (node (lf 133603213598867) (lf 1135020364117164056) (lf 133603213598867) (lf 133603213598867)) (node (lf 942181) (lf 9150666037728258162766) (lf 942181) (lf 942181)) (node (lf 3219847) (lf 6272640659568023879692) (lf 3219847) (lf 3219847))) (node (node (lf 10537312403) (lf 1135014320695902262) (lf 10537312403) (lf 10537312403)) (node (lf 1531963) (lf 963862685005742120) (lf 1531963) (lf 1531963)) (node (lf 132506789388457) (lf 891817739512496148) (lf 132506789388457) (lf 132506789388457)) (node (lf 3359031) (lf 828743701471100948) (lf 3359031) (lf 3359031))) (node (node (lf 188431) (lf 79167790186512) (lf 188431) (lf 188431)) (node (lf 180326886850568) (lf 1080966172666970156) (lf 180326886850568) (lf 180326886850568)) (node (lf 13577380161132323242088) (lf 101161445654584) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3277149) (lf 111062083518506) (lf 3277149) (lf 3277149)))) (node (node (node (lf 13356032135) (lf 981891930814890000) (lf 1062958370958917700) (lf 13356032135)) (node (lf 8560118005452542083208) (lf 95660598984728) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12618104422856248672278) (lf 9150449853951027707962) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8255135803) (lf 115457848393736) (lf 8255135803) (lf 8255135803))) (node (node (lf 5301723143) (lf 95668450738220) (lf 5301723143) (lf 5301723143)) (node (lf 1351829) (lf 8043537106642709839900) (lf 1351829) (lf 1351829)) (node (lf 1925283) (lf 738665112055087112) (lf 1925283) (lf 1925283)) (node (lf 3522833) (lf 127552744914956) (lf 3522833) (lf 3522833))) (node (node (lf 963870385950048390) (lf 927848738507571264) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16980074653) (lf 7600923341861002149928) (lf 16980074653) (lf 16980074653)) (node (lf 16846266603) (lf 891802892548751396) (lf 16846266603) (lf 16846266603)) (node (lf 3547567) (lf 9003056024455457079316) (lf 3547567) (lf 3547567))) (node (node (lf 1335331) (lf 6715371526736136437776) (lf 1335331) (lf 1335331)) (node (lf 8634058124478159274122) (lf 1080977167783411756) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846332147) (lf 909835982755938374) (lf 16846332147) (lf 16846332147)) (node (lf 3441009) (lf 127555295051826) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 13288308806) (lf 1204357)) (node (lf 1368103) (lf 7822203192758487072784) (lf 1368103) (lf 1368103)) (node (lf 13893197967) (lf 7822284274044454305838) (lf 13893197967) (lf 13893197967)) (node (lf 16443662549) (lf 129749620613212) (lf 16443662549) (lf 16443662549))) (node (node (lf 5033271307) (lf 117660831105048) (lf 1098987168514932806) (lf 5033271307)) (node (lf 59926403964941) (lf 864791188308672536) (lf 59926403964941) (lf 59926403964941)) (node (lf 120410684874907) (lf 8855401031261475225664) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599021) (lf 7748524298456525225992) (lf 16980599021) (lf 16980599021))) (node (node (lf 9731940489) (lf 878304193596047406) (lf 9731940489) (lf 9731940489)) (node (lf 135801968320663) (lf 819740899189112860) (lf 135801968320663) (lf 135801968320663)) (node (lf 16443547813) (lf 666609717040283660) (lf 16443547813) (lf 16443547813)) (node (lf 3473695) (lf 8560199054298754662412) (lf 3473695) (lf 3473695))) (node (node (lf 12550627475) (lf 963883583041880142) (lf 12550627475) (lf 12550627475)) (node (lf 12953567416) (lf 8043735271623384268840) (lf 12953567416) (lf 12953567416)) (node (lf 110016824881924623630434348) (lf 557119) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3490125) (lf 1044925280483311652) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2483101701) (lf 95668450910254) (lf 945853783786160178) (lf 2483101701)) (node (lf 8486322024707362447522) (lf 1134986279256686608) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 102158438020455122562727954) (lf 8855401021365870575662) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880279) (lf 6789068426640514777096) (lf 16577880279) (lf 16577880279))) (node (node (lf 42333143932939) (lf 963877533110681628) (lf 1099008059235991644) (lf 42333143932939)) (node (lf 1071961176664260750) (lf 1116998268757737496) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 68725718556701) (lf 1135023662652096588) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023663) (lf 6051198665889813790732) (lf 2023663) (lf 2023663))) (node (node (lf 7748434236364146507923) (lf 837769597188259894) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279021593) (lf 1080949679992700956) (lf 66524279021593) (lf 66524279021593)) (node (lf 15503777959) (lf 1044912086343999500) (lf 15503777959) (lf 15503777959)) (node (lf 3391789) (lf 97866467393556) (lf 3391789) (lf 3391789))) (node (node (lf 10478164982626875768844) (lf 1080983770423492698) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 98531217821735768159698950) (lf 954858784151683116) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175194347) (lf 16376127604) (lf 16175194347) (lf 16175194347)) (node (lf 3424599) (lf 97867675353126) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1006706695) (lf 878301992559493136) (lf 1098979471933341752) (lf 1006706695)) (node (lf 92919941079177) (lf 783718697226534936) (lf 92919941079177) (lf 92919941079177)) (node (lf 64327672045637) (lf 1116992771199696950) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905775554793) (lf 91268592222216) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 79174300680324) (lf 927833893154439208) (lf 79174300680324) (lf 79174300680324)) (node (lf 16443187379) (lf 1135023662652096536) (lf 16443187379) (lf 16443187379)) (node (lf 106994141370981130044981282) (lf 9150666041026793046100) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3318163) (lf 6567806579146423091212) (lf 3318163) (lf 3318163))) (node (node (lf 954848892909928580) (lf 107214866579514) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11585104751532957843482) (lf 783718699239850024) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9150666052579048063144) (lf 945837291984273428) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3391803) (lf 81370035027988) (lf 3391803) (lf 3391803))) (node (node (lf 1269911) (lf 954842291477086224) (lf 1269911) (lf 1269911)) (node (lf 58829979623499) (lf 963875879145439276) (lf 58829979623499) (lf 58829979623499)) (node (lf 1657395039200706664) (lf 101161445851192) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3514795) (lf 129753781469226) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1677795333) (lf 1116999919636250640) (lf 1062960569982206020) (lf 1677795333)) (node (lf 32438747504683) (lf 5100634136) (lf 32438747504683) (lf 32438747504683)) (node (lf 14430134423) (lf 9150566947541339553850) (lf 14430134423) (lf 14430134423)) (node (lf 16980598971) (lf 134149546344456) (lf 16980598971) (lf 16980598971))) (node (node (lf 11745239183) (lf 105564055535660) (lf 11745239183) (lf 11745239183)) (node (lf 1098979476094877844) (lf 783712100156801052) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1876069) (lf 12818907144) (lf 1876069) (lf 1876069)) (node (lf 3326229) (lf 7305739392490930634764) (lf 3326229) (lf 3326229))) (node (node (lf 31338296188949) (lf 1080969474624847936) (lf 31338296188949) (lf 31338296188949)) (node (lf 2072733) (lf 8855301938875533361192) (lf 2072733) (lf 2072733)) (node (lf 16040943787) (lf 765703202493775910) (lf 16040943787) (lf 16040943787)) (node (lf 3293509) (lf 6789167521225479897124) (lf 3293509) (lf 3293509))) (node (node (lf 417827) (lf 7600815242275805528080) (lf 417827) (lf 417827)) (node (lf 59929625469003) (lf 1117009263874179116) (lf 59929625469003) (lf 59929625469003)) (node (lf 16577880243) (lf 1044943972181205062) (lf 16577880243) (lf 16577880243)) (node (lf 3539313) (lf 108863999754296) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1204359) (lf 3473789) (lf 13556744266) (lf 1204359)) (node (lf 56628540153895) (lf 819734302119346192) (lf 56628540153895) (lf 56628540153895)) (node (lf 1071970524325265550) (lf 927837185985052718) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16980549861) (lf 5460866824533992112136) (lf 16980549861) (lf 16980549861))) (node (node (lf 9597722763) (lf 138549404860440) (lf 945866978596896842) (lf 9597722763)) (node (lf 1433647) (lf 1080963973643681816) (lf 1433647) (lf 1433647)) (node (lf 120410617757850) (lf 9150666030031676768320) (lf 120410617757850) (lf 120410617757850)) (node (lf 1056887) (lf 909801897694150664) (lf 1056887) (lf 1056887))) (node (node (lf 3422724115) (lf 107214061273134) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651826838) (lf 837755297698627612) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7047274535) (lf 12818939916) (lf 7047274535) (lf 7047274535)) (node (lf 3195173) (lf 1062926485121892364) (lf 3195173) (lf 3195173))) (node (node (lf 14698373275) (lf 1117005965339246659) (lf 14698373275) (lf 14698373275)) (node (lf 614467) (lf 8043744278822639026216) (lf 614467) (lf 614467)) (node (lf 139104396091621) (lf 13289119814) (lf 139104396091621) (lf 139104396091621)) (node (lf 3440975) (lf 8560181053094384680996) (lf 3440975) (lf 3440975)))) (node (node (node (lf 4630618117) (lf 119857706909763) (lf 8560181060790966075442) (lf 4630618117)) (node (lf 1384489) (lf 9298275985030361579536) (lf 1384489) (lf 1384489)) (node (lf 8929206034056162730178) (lf 7822257256844736544822) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577650871) (lf 666607517815701512) (lf 16577650871) (lf 16577650871))) (node (node (lf 42334217707533) (lf 1116982328255512604) (lf 42334217707533) (lf 42334217707533)) (node (lf 32439284424723) (lf 117653516156952) (lf 32439284424723) (lf 32439284424723)) (node (lf 12839492372788973043740) (lf 1117024657037197388) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8658067577) (lf 8707529812508821061644) (lf 8658067577) (lf 8658067577))) (node (node (lf 15944596496389) (lf 107214598144054) (lf 15944596496389) (lf 15944596496389)) (node (lf 106115288719529) (lf 8855392004271011168284) (lf 106115288719529) (lf 106115288719529)) (node (lf 66528037642281) (lf 747678908379611156) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457327) (lf 111060607123476) (lf 3457327) (lf 3457327))) (node (node (lf 10537312397) (lf 1117024657037197379) (lf 10537312397) (lf 10537312397)) (node (lf 1035945575395639430) (lf 100060658843692) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943823) (lf 891817741525762098) (lf 16040943823) (lf 16040943823)) (node (lf 3359067) (lf 11140825126) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9597689991) (lf 878307490117713936) (lf 8707773031077955321912) (lf 9597689991)) (node (lf 128104447402121) (lf 92364077334552) (lf 128104447402121) (lf 128104447402121)) (node (lf 12544200348022960848916) (lf 9150539923744552026166) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16712130745) (lf 7305676339897124077576) (lf 16712130745) (lf 16712130745))) (node (node (lf 1171471) (lf 981891932425502760) (lf 1171471) (lf 1171471)) (node (lf 12013838485) (lf 1135043453861691416) (lf 12013838485) (lf 12013838485)) (node (lf 1876163) (lf 9298276023513268551766) (lf 1876163) (lf 1876163)) (node (lf 3244301) (lf 9002776796880513089548) (lf 3244301) (lf 3244301))) (node (node (lf 3691192343) (lf 981891933633462330) (lf 3691192343) (lf 3691192343)) (node (lf 16845856939) (lf 7084369471799921393704) (lf 16845856939) (lf 16845856939)) (node (lf 1117024664621449384) (lf 1062954525352886292) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3522875) (lf 891794096254402580) (lf 3522875) (lf 3522875))) (node (node (lf 1564815) (lf 6198808649475800924176) (lf 1564815) (lf 1564815)) (node (lf 99740291179273090748661770) (lf 113254932774956) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177961) (lf 108858027065412) (lf 16175177961) (lf 16175177961)) (node (lf 3342691) (lf 891806189405896746) (lf 3342691) (lf 3342691)))) (node (node (node (lf 2751668233) (lf 92369915805720) (lf 127550328897604) (lf 2751668233)) (node (lf 90068884478223274941366282) (lf 131948911886360) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1108003719927611542) (lf 981890277923455040) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16846250171) (lf 828737102790721544) (lf 16846250171) (lf 16846250171))) (node (node (lf 11745222791) (lf 113260637044780) (lf 11745222791) (lf 11745222791)) (node (lf 31339772698647) (lf 85767007600668) (lf 31339772698647) (lf 31339772698647)) (node (lf 7047258149) (lf 860288693024784392) (lf 7047258149) (lf 7047258149)) (node (lf 3473689) (lf 8707691942095406694412) (lf 3473689) (lf 3473689))) (node (node (lf 10330428896601853558792) (lf 1135014321366990912) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 516155) (lf 954855485617045544) (lf 516155) (lf 516155)) (node (lf 9224444023324234301610) (lf 91265841201190) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3227975) (lf 108862657576996) (lf 3227975) (lf 3227975))) (node (node (lf 1466531) (lf 8855193839290336739344) (lf 1466531) (lf 1466531)) (node (lf 51132458639373) (lf 1080983764853276716) (lf 51132458639373) (lf 51132458639373)) (node (lf 9224480056519836713138) (lf 111057050501194) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3309941) (lf 127555697705016) (lf 3309941) (lf 3309941)))))) (node (node (node (node (node (lf 155653) (lf 3424633) (lf 14093533252) (lf 155653)) (node (lf 10773348923201055662114) (lf 864770297587662864) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1695823) (lf 819750794793762862) (lf 1695823) (lf 1695823)) (node (lf 13724936103172250681428) (lf 115461539463250) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 79174032212100) (lf 102265520603160) (lf 1099008059235991620) (lf 79174032212100)) (node (lf 837765199679471754) (lf 95662612267032) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16644751572) (lf 8855365002464456196160) (lf 16644751572) (lf 16644751572)) (node (lf 70926889558125) (lf 909801896486141960) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10035172900632860393480) (lf 119859854393388) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 93696104730989123407757334) (lf 1116978477548273692) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7852564517) (lf 945830694914506760) (lf 7852564517) (lf 7852564517)) (node (lf 3440925) (lf 1044912086343778316) (lf 3440925) (lf 3440925))) (node (node (lf 3959660571) (lf 119857706909772) (lf 3959660571) (lf 3959660571)) (node (lf 1564855) (lf 7822347321140702724136) (lf 1564855) (lf 1564855)) (node (lf 68727060930637) (lf 801734198536060970) (lf 68727060930637) (lf 68727060930637)) (node (lf 3539273) (lf 129753378816036) (lf 3539273) (lf 3539273)))) (node (node (node (lf 1597579) (lf 3408255) (lf 134154512400466) (lf 1597579)) (node (lf 96218610196615) (lf 9150449830861283524624) (lf 96218610196615) (lf 96218610196615)) (node (lf 1728595) (lf 1135002771931103278) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 630578719186059272) (lf 8121147479) (lf 8121147479))) (node (node (lf 13624270987) (lf 837759151358033948) (lf 9003074068540780544074) (lf 13624270987)) (node (lf 11142328850567594819598) (lf 954865381221548056) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 68725718605909) (lf 981897974504865868) (lf 68725718605909) (lf 68725718605909)) (node (lf 974959) (lf 9002956938666584981512) (lf 974959) (lf 974959))) (node (node (lf 12013707411) (lf 981880387217866798) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023607) (lf 8855301932278463594524) (lf 66524816023607) (lf 66524816023607)) (node (lf 16577798375) (lf 891817738975625228) (lf 16577798375) (lf 16577798375)) (node (lf 3162407) (lf 6789140490831622602772) (lf 3162407) (lf 3162407))) (node (node (lf 51129505521685) (lf 1117009268907638868) (lf 51129505521685) (lf 51129505521685)) (node (lf 5704884293) (lf 9298140890235679752232) (lf 5704884293) (lf 5704884293)) (node (lf 138554371817700) (lf 1564764) (lf 138554371817700) (lf 138554371817700)) (node (lf 3195219) (lf 1098968476817260580) (lf 3195219) (lf 3195219)))) (node (node (node (lf 10000343173) (lf 878287698908119056) (lf 1062947375842820146) (lf 10000343173)) (node (lf 57728185999399) (lf 837755296490422296) (lf 57728185999399) (lf 57728185999399)) (node (lf 1744981) (lf 8855301946572114755638) (lf 1744981) (lf 1744981)) (node (lf 66528306077753) (lf 90169080578056) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 81000834017453136398098442) (lf 107213658357800) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12550856883) (lf 954876376337989656) (lf 12550856883) (lf 12550856883)) (node (lf 778319) (lf 8043744299713359953998) (lf 778319) (lf 778319)) (node (lf 8657969217) (lf 738667309266403340) (lf 8657969217) (lf 8657969217))) (node (node (lf 10182981044251920580612) (lf 1080971125167358006) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16711622825) (lf 92364077367336) (lf 16711622825) (lf 16711622825)) (node (lf 132506789404841) (lf 860285395295158292) (lf 132506789404841) (lf 132506789404841)) (node (lf 3277107) (lf 134150351650836) (lf 3277107) (lf 3277107))) (node (node (lf 778273) (lf 1135043458626453624) (lf 778273) (lf 778273)) (node (lf 7046995977) (lf 1116992771199516716) (lf 7046995977) (lf 7046995977)) (node (lf 8855513644349823500462) (lf 1044932977064927282) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3539291) (lf 101166478721066) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13355835527) (lf 963859940119330832) (lf 909835981346619460) (lf 13355835527)) (node (lf 828755251310133384) (lf 1080956277062172696) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 134154714497172) (lf 7600923351756606799930) (lf 134154714497172) (lf 134154714497172)) (node (lf 2056315) (lf 9127362568) (lf 2056315) (lf 2056315))) (node (node (lf 3154239499) (lf 1116999921246863400) (lf 3154239499) (lf 3154239499)) (node (lf 2007225) (lf 7600815248872875294748) (lf 2007225) (lf 2007225)) (node (lf 1892515) (lf 630578720997998600) (lf 1892515) (lf 1892515)) (node (lf 3440913) (lf 111060070252556) (lf 3440913) (lf 3440913))) (node (node (lf 12282159239) (lf 1135014320964337722) (lf 12282159239) (lf 12282159239)) (node (lf 16980123835) (lf 9297978760649094119464) (lf 16980123835) (lf 16980123835)) (node (lf 7315742763) (lf 12819136548) (lf 7315742763) (lf 7315742763)) (node (lf 3473729) (lf 1044916484390486036) (lf 3473729) (lf 3473729))) (node (node (lf 2214797329) (lf 7822122127965194256400) (lf 2214797329) (lf 2214797329)) (node (lf 981897982089117834) (lf 136347495530540) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7852679219) (lf 129749620613188) (lf 7852679219) (lf 7852679219)) (node (lf 3285391) (lf 108863597101106) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539321) (lf 16375513156) (lf 77978150488493595035746308)) (node (lf 11342749829) (lf 1116971880478507024) (lf 11342749829) (lf 11342749829)) (node (lf 12322920488879339913230) (lf 7822257252446690033710) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104933028083) (lf 1098993770618060882) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 92368641532036) (lf 113262784528408) (lf 8707809067571555745862) (lf 92368641532036)) (node (lf 8633913991695749628042) (lf 1116988373152940056) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 104576584825608357357961242) (lf 8855392024062220468288) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14020102025499227553884) (lf 1062924286098440200) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1224996691971768328) (lf 138551552344108) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 135802102669463) (lf 7822203199355556839452) (lf 135802102669463) (lf 135802102669463)) (node (lf 15638241445) (lf 1062924286098661384) (lf 15638241445) (lf 15638241445)) (node (lf 3359007) (lf 891789698207891468) (lf 3359007) (lf 3359007))) (node (node (lf 10537361547) (lf 138549404860492) (lf 10537361547) (lf 10537361547)) (node (lf 1441222253865320504) (lf 9150512894450206359592) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 110016824881924623630630988) (lf 1098983323848310826) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3260747) (lf 891802890871013412) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1089541) (lf 89619861889040) (lf 129757942218856) (lf 1089541)) (node (lf 100617059360903) (lf 963849490866470928) (lf 100617059360903) (lf 100617059360903)) (node (lf 102158438020456222141603906) (lf 8855392014166615818286) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130791) (lf 8707493781512778776584) (lf 16712130791) (lf 16712130791))) (node (node (lf 7453250302387237781643) (lf 107212853313564) (lf 9003056058540317540434) (lf 7453250302387237781643)) (node (lf 131403384938639) (lf 927847081589604376) (lf 131403384938639) (lf 131403384938639)) (node (lf 68725718605853) (lf 981901273039798348) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056439) (lf 8707908112678497615880) (lf 2056439) (lf 2056439))) (node (node (lf 12013756563) (lf 1116999921649516590) (lf 12013756563) (lf 12013756563)) (node (lf 35737953443865) (lf 954848888547278876) (lf 35737953443865) (lf 35737953443865)) (node (lf 16040911015) (lf 945860934504169484) (lf 16040911015) (lf 16040911015)) (node (lf 3522857) (lf 9002749779680795328532) (lf 3522857) (lf 3522857))) (node (node (lf 10478164982626875818004) (lf 1117010368419266646) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 5839118407) (lf 819750793317302316) (lf 5839118407) (lf 5839118407)) (node (lf 7584211023) (lf 15570108511) (lf 7584211023) (lf 7584211023)) (node (lf 3424597) (lf 6567806593440074252326) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11074183301) (lf 107212047745040) (lf 101161244327992) (lf 11074183301)) (node (lf 57727112224777) (lf 1080949679992307736) (lf 57727112224777) (lf 57727112224777)) (node (lf 64327135158341) (lf 954863182198439990) (lf 64327135158341) (lf 64327135158341)) (node (lf 13872496543863466164280) (lf 8560027915313891016712) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 86321394720901) (lf 878304193193394216) (lf 86321394720901) (lf 86321394720901)) (node (lf 8929061901273685835922) (lf 963886874261880856) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 876647) (lf 9298276019115222040654) (lf 876647) (lf 876647)) (node (lf 3260675) (lf 91268860657676) (lf 3260675) (lf 3260675))) (node (node (lf 14295408787) (lf 864793393975787578) (lf 14295408787) (lf 14295408787)) (node (lf 32439015923739) (lf 1080956277062205480) (lf 32439015923739) (lf 32439015923739)) (node (lf 136904835899561) (lf 891794096455729172) (lf 136904835899561) (lf 136904835899561)) (node (lf 3424567) (lf 9002839851673342902292) (lf 3424567) (lf 3424567))) (node (node (lf 778263) (lf 819734300642705424) (lf 778263) (lf 778263)) (node (lf 180326886834184) (lf 105558217064492) (lf 180326886834184) (lf 180326886834184)) (node (lf 1657386792662171752) (lf 909832140437930040) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3293533) (lf 115460130095146) (lf 3293533) (lf 3293533)))) (node (node (node (lf 7305658333200028598407) (lf 1080953530431176720) (lf 1098987168514752580) (lf 7305658333200028598407)) (node (lf 1044936279962468488) (lf 100059182366744) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12618104422856248573974) (lf 954865381221695546) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980599027) (lf 9127559176) (lf 16980599027) (lf 16980599027))) (node (node (lf 5301985295) (lf 107214061027372) (lf 5301985295) (lf 5301985295)) (node (lf 2007205) (lf 8855193845887406506012) (lf 2007205) (lf 2007205)) (node (lf 1990851) (lf 747672311309844488) (lf 1990851) (lf 1990851)) (node (lf 3178773) (lf 129751768203276) (lf 3178773) (lf 3178773))) (node (node (lf 13745439023113) (lf 954870336271843392) (lf 13745439023113) (lf 13745439023113)) (node (lf 1581213) (lf 7822284270745919422504) (lf 1581213) (lf 1581213)) (node (lf 15906726091) (lf 90166329573412) (lf 15906726091) (lf 15906726091)) (node (lf 3178821) (lf 6272640672762163413028) (lf 3178821) (lf 3178821))) (node (node (lf 303139) (lf 6862945479326081286160) (lf 303139) (lf 303139)) (node (lf 51132458688581) (lf 1117005965339246636) (lf 51132458688581) (lf 51132458688581)) (node (lf 16443662547) (lf 945864786217418822) (lf 16443662547) (lf 16443662547)) (node (lf 3457393) (lf 129754318340146) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 127556637229126) (lf 1335429)) (node (lf 30239724216359) (lf 8855220860888101011472) (lf 30239724216359) (lf 30239724216359)) (node (lf 16040714439) (lf 7896071250339426730030) (lf 16040714439) (lf 16040714439)) (node (lf 16980582645) (lf 134148203970623) (lf 16980582645) (lf 16980582645))) (node (node (lf 2885804043) (lf 119859854393368) (lf 8707908146763358076998) (lf 2885804043)) (node (lf 59926403915789) (lf 100060658843672) (lf 59926403915789) (lf 59926403915789)) (node (lf 138003407855771) (lf 9150548936441364922432) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980549869) (lf 891787499184635912) (lf 16980549869) (lf 16980549869))) (node (node (lf 79724123619464) (lf 95662612267043) (lf 79724123619464) (lf 79724123619464)) (node (lf 7010591510958326464662) (lf 7822239228152575868956) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1099008067021611172) (lf 738667311078342668) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3490079) (lf 8707773006888699510796) (lf 3490079) (lf 3490079))) (node (node (lf 14698111123) (lf 981897981551394894) (lf 14698111123) (lf 14698111123)) (node (lf 1597507) (lf 8855392010868080934952) (lf 1597507) (lf 1597507)) (node (lf 110016824868412175078228012) (lf 1564740) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3539277) (lf 1062939679261229092) (lf 3539277) (lf 3539277)))) (node (node (node (lf 4630585349) (lf 102265520676922) (lf 1044932977064706098) (lf 4630585349)) (node (lf 8486285992611741450374) (lf 8855391997673941401616) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 102158438020456222074355730) (lf 9298239972726016966702) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880247) (lf 666607516205088776) (lf 16577880247) (lf 16577880247))) (node (node (lf 15944059559941) (lf 981891931620196380) (lf 9003074085033454960744) (lf 15944059559941)) (node (lf 1071961176664227982) (lf 1135012667535654936) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 68725718491165) (lf 1080981565829988428) (lf 68725718491165) (lf 68725718491165)) (node (lf 2023615) (lf 81373255860236) (lf 2023615) (lf 2023615))) (node (node (lf 1220629) (lf 878304194132918326) (lf 1220629) (lf 1220629)) (node (lf 12953526455) (lf 1116978477548535836) (lf 12953526455) (lf 12953526455)) (node (lf 9076870068535266164902) (lf 1062926485121916940) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359023) (lf 101165002326036) (lf 3359023) (lf 3359023))) (node (node (lf 86322065875085) (lf 1117012567442522202) (lf 86322065875085) (lf 86322065875085)) (node (lf 1035945575865442498) (lf 1080959575597105196) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16175194343) (lf 16375513183) (lf 16175194343) (lf 16175194343)) (node (lf 3473751) (lf 101166210285606) (lf 3473751) (lf 3473751)))) (node (node (node (lf 2617319431) (lf 837759150552727568) (lf 891813887463702584) (lf 2617319431)) (node (lf 128104447402149) (lf 819747494782369816) (lf 128104447402149) (lf 128104447402149)) (node (lf 51132995510293) (lf 7822347328837284118582) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130805) (lf 6789149491433807593480) (lf 16712130805) (lf 16712130805))) (node (node (lf 85771571798154) (lf 927848736896958504) (lf 85771571798154) (lf 85771571798154)) (node (lf 1466533) (lf 1080981565829988376) (lf 1466533) (lf 1466533)) (node (lf 1892581) (lf 9298239993616737894484) (lf 1892581) (lf 1892581)) (node (lf 3178761) (lf 7305676342096147333132) (lf 3178761) (lf 3178761))) (node (node (lf 1237015) (lf 927848738104918074) (lf 1237015) (lf 1237015)) (node (lf 12550824107) (lf 7822203205952626606120) (lf 12550824107) (lf 12550824107)) (node (lf 1080992019110461608) (lf 105013293318164) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3440955) (lf 1044916484390289428) (lf 3440955) (lf 3440955))) (node (node (lf 1269903) (lf 1080943082922508304) (lf 1269903) (lf 1269903)) (node (lf 50032947060747) (lf 1080969471201902636) (lf 50032947060747) (lf 50032947060747)) (node (lf 132507192107241) (lf 1062954527768805432) (lf 132507192107241) (lf 132507192107241)) (node (lf 3162467) (lf 134151828045866) (lf 3162467) (lf 3162467)))) (node (node (node (lf 22541666230281) (lf 1134996725959720976) (lf 115454895603780) (lf 22541666230281)) (node (lf 58827026571307) (lf 113254932512792) (lf 58827026571307) (lf 58827026571307)) (node (lf 16577650887) (lf 927847081589702720) (lf 16577650887) (lf 16577650887)) (node (lf 16846315739) (lf 801715506637062152) (lf 16846315739) (lf 16846315739))) (node (node (lf 13892722831) (lf 107215269134380) (lf 13892722831) (lf 13892722831)) (node (lf 1499191) (lf 819740897712635932) (lf 1499191) (lf 1499191)) (node (lf 7315726437) (lf 9127583752) (lf 7315726437) (lf 7315726437)) (node (lf 3375385) (lf 7453313345080875483148) (lf 3375385) (lf 3375385))) (node (node (lf 31337759285257) (lf 1080971125838446656) (lf 31337759285257) (lf 31337759285257)) (node (lf 138551351525532) (lf 9150449844055423057960) (lf 138551351525532) (lf 138551351525532)) (node (lf 16846250187) (lf 12819152934) (lf 16846250187) (lf 16846250187)) (node (lf 3342661) (lf 97867541135396) (lf 3342661) (lf 3342661))) (node (node (lf 1351843) (lf 7822176171160722800656) (lf 1351843) (lf 1351843)) (node (lf 51132458688525) (lf 1135023662652096556) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846315731) (lf 1062958370959122502) (lf 16846315731) (lf 16846315731)) (node (lf 3178869) (lf 111063023042616) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 1335431) (lf 3506557) (lf 129755928952906) (lf 1335431)) (node (lf 56628540137479) (lf 9150404794865009737744) (lf 56628540137479) (lf 56628540137479)) (node (lf 1974479) (lf 954858784151928878) (lf 1974479) (lf 1974479)) (node (lf 16980549845) (lf 6051162634893771505672) (lf 16980549845) (lf 16980549845))) (node (node (lf 10403029131) (lf 138551552344088) (lf 1044946171204436042) (lf 10403029131)) (node (lf 61026049810471) (lf 1116992771199516696) (lf 61026049810471) (lf 61026049810471)) (node (lf 137453652033690) (lf 9298239982621621616704) (lf 137453652033690) (lf 137453652033690)) (node (lf 1056879) (lf 8560199052099731406856) (lf 1056879) (lf 1056879))) (node (node (lf 5570207763) (lf 927848737299611694) (lf 5570207763) (lf 5570207763)) (node (lf 9076653868811560468630) (lf 864776895462899740) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7449927719) (lf 9396019212) (lf 7449927719) (lf 7449927719)) (node (lf 3227941) (lf 1098955282677727244) (lf 3227941) (lf 3227941))) (node (node (lf 8043618171440365453450) (lf 1117005970372755534) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 680003) (lf 8855401018067335692328) (lf 680003) (lf 680003)) (node (lf 1135039063399416036) (lf 13288333382) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3457359) (lf 9002902910864219226148) (lf 3457359) (lf 3457359)))) (node (node (node (lf 2483200005) (lf 138549404860483) (lf 8707755013380910923826) (lf 2483200005)) (node (lf 31338833174565) (lf 756690501989793816) (lf 31338833174565) (lf 31338833174565)) (node (lf 8043744303020015894674) (lf 9150422830154240180278) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9150697582724241866934) (lf 8559955857719852957704) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 24740957888517) (lf 1116999920441557020) (lf 24740957888517) (lf 24740957888517)) (node (lf 63225878470707) (lf 119852807847960) (lf 63225878470707) (lf 63225878470707)) (node (lf 105181121517887267174711324) (lf 1135039055815114828) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 8658067569) (lf 6125057699778824273932) (lf 8658067569) (lf 8658067569))) (node (node (lf 46731190542357) (lf 927848737836482614) (lf 46731190542357) (lf 46731190542357)) (node (lf 136902151184567) (lf 9150666010240467468316) (lf 136902151184567) (lf 136902151184567)) (node (lf 7584161833) (lf 860280997248581652) (lf 7584161833) (lf 7584161833)) (node (lf 3506479) (lf 115458653700116) (lf 3506479) (lf 3506479))) (node (node (lf 86321998758028) (lf 1117024662070427760) (lf 86321998758028) (lf 86321998758028)) (node (lf 8486466157489704943750) (lf 954863182198259756) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943791) (lf 909832140035276850) (lf 16040943791) (lf 16040943791)) (node (lf 3391835) (lf 127554489745446) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10134560903) (lf 89619861962768) (lf 945857082992246840) (lf 10134560903)) (node (lf 101716168319113) (lf 927833887449874456) (lf 101716168319113) (lf 101716168319113)) (node (lf 16443416787) (lf 9298113876334496874550) (lf 16443416787) (lf 16443416787)) (node (lf 16712114409) (lf 8560054936911655288840) (lf 16712114409) (lf 16712114409))) (node (node (lf 1140973579) (lf 1080956277062172707) (lf 1140973579) (lf 1140973579)) (node (lf 16443138213) (lf 756690502258327580) (lf 16443138213) (lf 16443138213)) (node (lf 1876131) (lf 9298276037806919712880) (lf 1876131) (lf 1876131)) (node (lf 3293453) (lf 97865930522636) (lf 3293453) (lf 3293453))) (node (node (lf 5838675991) (lf 1080966176089964602) (lf 5838675991) (lf 5838675991)) (node (lf 102816351084699) (lf 819747496258879528) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925227) (lf 1062930883168428052) (lf 1925227) (lf 1925227)) (node (lf 3350935) (lf 8560181044298291658772) (lf 3350935) (lf 3350935))) (node (node (lf 104463940632718) (lf 702640709660016656) (lf 104463940632718) (lf 104463940632718)) (node (lf 99740291233316286277107722) (lf 116553870311468) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 132507124990184) (lf 111057050353732) (lf 132507124990184) (lf 132507124990184)) (node (lf 3178857) (lf 1044928579018194986) (lf 3178857) (lf 3178857)))) (node (node (node (lf 79790579942186610048679940) (lf 107213658325016) (lf 129749620588612) (lf 79790579942186610048679940)) (node (lf 90068884532266470469812234) (lf 136347495268376) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1761493) (lf 1080969471202000960) (lf 1761493) (lf 1761493)) (node (lf 16846119099) (lf 7305739390291907379208) (lf 16846119099) (lf 16846119099))) (node (node (lf 13892968591) (lf 113262784528428) (lf 13892968591) (lf 13892968591)) (node (lf 30239992635415) (lf 927827290380140572) (lf 30239992635415) (lf 30239992635415)) (node (lf 7852630117) (lf 74773166587912) (lf 7852630117) (lf 7852630117)) (node (lf 3490073) (lf 891789696731480076) (lf 3490073) (lf 3490073))) (node (node (lf 10330428900450345598984) (lf 113260637044812) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 516151) (lf 963862685006004264) (lf 516151) (lf 516151)) (node (lf 1941613) (lf 1044926379995160614) (lf 1941613) (lf 1941613)) (node (lf 3342663) (lf 111061680865316) (lf 3342663) (lf 3342663))) (node (node (lf 1351717) (lf 9150341744470226436112) (lf 1351717) (lf 1351717)) (node (lf 59928551661581) (lf 1117024657037197356) (lf 59928551661581) (lf 59928551661581)) (node (lf 2007157) (lf 1044946171204460618) (lf 2007157) (lf 2007157)) (node (lf 3342709) (lf 129754720993336) (lf 3342709) (lf 3342709)))))) (node (node (node (node (node (lf 90119) (lf 3449251) (lf 753732) (lf 90119)) (node (lf 88255274378863047984037892) (lf 79169937834000) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 61028197556295) (lf 7822239238048180518958) (lf 61028197556295) (lf 61028197556295)) (node (lf 13724918087124272316500) (lf 115455097012306) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 756683911430455428) (lf 107215269134360) (lf 909835982554611782) (lf 756683911430455428)) (node (lf 1053944579064422562) (lf 927837185984806936) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1794139) (lf 9150512907644345892928) (lf 1794139) (lf 1794139)) (node (lf 68727329366109) (lf 945830694041976840) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1224988445433233416) (lf 131952334995500) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 135802102669491) (lf 1134992876326191132) (lf 135802102669491) (lf 135802102669491)) (node (lf 6778560549) (lf 74773166784520) (lf 6778560549) (lf 6778560549)) (node (lf 3473693) (lf 1062926485121695756) (lf 3473693) (lf 3473693))) (node (node (lf 6107144219) (lf 119859854393420) (lf 6107144219) (lf 6107144219)) (node (lf 1564847) (lf 7896134297435675148328) (lf 1564847) (lf 1564847)) (node (lf 68727060930605) (lf 828755796300333098) (lf 68727060930605) (lf 68727060930605)) (node (lf 3162443) (lf 134151425392676) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1335443) (lf 3441023) (lf 15570108508) (lf 1335443)) (node (lf 127005338443943) (lf 9298023783451228373008) (lf 127005338443943) (lf 127005338443943)) (node (lf 50033618231379) (lf 7822347324439237607470) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121147447) (lf 7305541231908302716936) (lf 8121147447) (lf 8121147447))) (node (node (lf 11476885643) (lf 864780749122306076) (lf 1044950569250947154) (lf 11476885643)) (node (lf 96218744414351) (lf 1080966172666970136) (lf 96218744414351) (lf 96218744414351)) (node (lf 51133398294557) (lf 1080977167783411788) (lf 51133398294557) (lf 51133398294557)) (node (lf 974943) (lf 1044909887320719368) (lf 974943) (lf 974943))) (node (node (lf 14161191059) (lf 981891932828155950) (lf 14161191059) (lf 14161191059)) (node (lf 31339772715033) (lf 9150449837458353291292) (lf 31339772715033) (lf 31339772715033)) (node (lf 15638257863) (lf 891789698409218060) (lf 15638257863) (lf 15638257863)) (node (lf 3211559) (lf 738671707312914452) (lf 3211559) (lf 3211559))) (node (node (lf 51129237020685) (lf 1135023667417153620) (lf 51129237020685) (lf 51129237020685)) (node (lf 6778626117) (lf 9150666016837537234984) (lf 6778626117) (lf 6778626117)) (node (lf 138554573168868) (lf 778332) (lf 138554573168868) (lf 138554573168868)) (node (lf 3227987) (lf 8707908128071660404772) (lf 3227987) (lf 3227987)))) (node (node (node (lf 11074084997) (lf 756694357259911184) (lf 891813885987291192) (lf 11074084997)) (node (lf 57727112241161) (lf 864776894657298456) (lf 57727112241161) (lf 57727112241161)) (node (lf 51132995625029) (lf 9150449851752004452406) (lf 51132995625029) (lf 51132995625029)) (node (lf 13872528070710259515496) (lf 738665110243147784) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 81000834017453136196747268) (lf 878297596123529256) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12282388627) (lf 1080977167783411736) (lf 12282388627) (lf 12282388627)) (node (lf 843877) (lf 9150548944137946316878) (lf 843877) (lf 843877)) (node (lf 3162371) (lf 8560027917512914272268) (lf 3162371) (lf 3162371))) (node (node (lf 10182981046450943836164) (lf 1116999922186387510) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 136902151184553) (lf 927833887449907240) (lf 136902151184553) (lf 136902151184553)) (node (lf 136904835915945) (lf 860288693830090772) (lf 136904835915945) (lf 136904835915945)) (node (lf 3309875) (lf 828743699860488212) (lf 3309875) (lf 3309875))) (node (node (lf 221207) (lf 702640708586242064) (lf 221207) (lf 221207)) (node (lf 180326886850628) (lf 1135007169977434156) (lf 180326886850628) (lf 180326886850628)) (node (lf 1974385) (lf 1062954527366152242) (lf 1974385) (lf 1974385)) (node (lf 3178845) (lf 11409063978) (lf 3178845) (lf 3178845)))) (node (node (node (lf 11208417415) (lf 963877532305375248) (lf 945864778902454340) (lf 11208417415)) (node (lf 1044936279962468516) (lf 1116985074618007576) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1761367) (lf 7822284280641524072506) (lf 1761367) (lf 1761367)) (node (lf 8389615707) (lf 108860778528776) (lf 8389615707) (lf 8389615707))) (node (node (lf 5301723147) (lf 1134999476013858856) (lf 5301723147) (lf 5301723147)) (node (lf 16443187365) (lf 7822176177757792567324) (lf 16443187365) (lf 16443187365)) (node (lf 1990891) (lf 860268901815189512) (lf 1990891) (lf 1990891)) (node (lf 3457297) (lf 115458116829196) (lf 3457297) (lf 3457297))) (node (node (lf 14429642887) (lf 105564055633984) (lf 14429642887) (lf 14429642887)) (node (lf 1532061) (lf 8855274917277769089064) (lf 1532061) (lf 1532061)) (node (lf 7181262891) (lf 801730900001177636) (lf 7181262891) (lf 7181262891)) (node (lf 3506497) (lf 1062930883168403476) (lf 3506497) (lf 3506497))) (node (node (lf 4362346521) (lf 756683905188560912) (lf 4362346521) (lf 4362346521)) (node (lf 1053955576127045770) (lf 138546787221548) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7718199347) (lf 134153237332036) (lf 7718199347) (lf 7718199347)) (node (lf 3375473) (lf 115460666966066) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 111063962566726) (lf 1106053)) (node (lf 15369314469) (lf 1134986279256424464) (lf 15369314469) (lf 15369314469)) (node (lf 13893198023) (lf 864786791067549742) (lf 13893198023) (lf 13893198023)) (node (lf 16712114419) (lf 127550328922204) (lf 16712114419) (lf 16712114419))) (node (node (lf 1006739467) (lf 116561319460888) (lf 1044943972181180486) (lf 1006739467)) (node (lf 24741897609229) (lf 1135002771930857496) (lf 24741897609229) (lf 24741897609229)) (node (lf 104576584825608357357895706) (lf 9150539929242110165056) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245805) (lf 1098953083654275080) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 9731956877) (lf 878301994572759086) (lf 9731956877) (lf 9731956877)) (node (lf 100617327796375) (lf 9297942725255005323292) (lf 100617327796375) (lf 100617327796375)) (node (lf 16443613413) (lf 1098983321566609416) (lf 16443613413) (lf 16443613413)) (node (lf 3408159) (lf 8560181039900245147660) (lf 3408159) (lf 3408159))) (node (node (lf 12550643867) (lf 138551552344140) (lf 12550643867) (lf 12550643867)) (node (lf 11806492703664705568800) (lf 9298086847040151207976) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 110016824881924623630630956) (lf 12819251250) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3293515) (lf 945846087204765732) (lf 3293515) (lf 3293515)))) (node (node (node (lf 872488965) (lf 89620667195420) (lf 134155988795496) (lf 872488965)) (node (lf 127005875364007) (lf 981863889644388368) (lf 127005875364007) (lf 127005875364007)) (node (lf 102157552558725185994768402) (lf 9150539919346505515054) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130775) (lf 6051198663690790535176) (lf 16712130775) (lf 16712130775))) (node (node (lf 1155085) (lf 927848736091652124) (lf 1062977062656868444) (lf 1155085)) (node (lf 855780147877691534) (lf 954868679756480536) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 68725718556749) (lf 1080980466318344268) (lf 68725718556749) (lf 68725718556749)) (node (lf 2056431) (lf 9003056017858387312648) (lf 2056431) (lf 2056431))) (node (node (lf 14161240211) (lf 1135002774548742190) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023593) (lf 963856087936237596) (lf 66524816023593) (lf 66524816023593)) (node (lf 16577781959) (lf 945832893937762316) (lf 16577781959) (lf 16577781959)) (node (lf 3162411) (lf 91269397528596) (lf 3162411) (lf 3162411))) (node (node (lf 10478164982626875817996) (lf 1135024766928781398) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 6912925767) (lf 864786790262095916) (lf 6912925767) (lf 6912925767)) (node (lf 7584210991) (lf 15839256684) (lf 7584210991) (lf 7584210991)) (node (lf 3359063) (lf 6789167522324991524902) (lf 3359063) (lf 3359063)))) (node (node (node (lf 738671712145571973) (lf 878297594512916496) (lf 1044936275599589432) (lf 738671712145571973)) (node (lf 57728185999369) (lf 1116978477548142616) (lf 57728185999369) (lf 57728185999369)) (node (lf 46734814781461) (lf 963870381587398710) (lf 46734814781461) (lf 46734814781461)) (node (lf 13872528070710259417144) (lf 8707601867903835865096) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 702640716170477700) (lf 878307491728326696) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1515699) (lf 1080980466318344216) (lf 1515699) (lf 1515699)) (node (lf 942183) (lf 8855401042256591503444) (lf 942183) (lf 942183)) (node (lf 3285391) (lf 8560036924712169029644) (lf 3285391) (lf 3285391))) (node (node (lf 10537312389) (lf 878307492936286266) (lf 10537312389) (lf 10537312389)) (node (lf 11585104751532957909034) (lf 1116985074618040360) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 136905372803241) (lf 909832138022010900) (lf 136905372803241) (lf 136905372803241)) (node (lf 3506487) (lf 891794094777991188) (lf 3506487) (lf 3506487))) (node (node (lf 778255) (lf 864770297587499024) (lf 778255) (lf 778255)) (node (lf 1663051) (lf 927847081589604396) (lf 1663051) (lf 1663051)) (node (lf 1657395039200723052) (lf 945860937456959544) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3342685) (lf 11409260586) (lf 3342685) (lf 3342685)))) (node (node (node (lf 1122313) (lf 1080971122617221136) (lf 111056849027140) (lf 1122313)) (node (lf 1044936279962452104) (lf 102258474057752) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 14430134471) (lf 1116994970222952506) (lf 14430134471) (lf 14430134471)) (node (lf 16980599019) (lf 127552476479496) (lf 16980599019) (lf 16980599019))) (node (node (lf 9731956875) (lf 100066497314860) (lf 9731956875) (lf 9731956875)) (node (lf 2007189) (lf 9150341751067296202780) (lf 2007189) (lf 2007189)) (node (lf 1990819) (lf 860280996443275272) (lf 1990819) (lf 1990819)) (node (lf 3277077) (lf 134149814779916) (lf 3277077) (lf 3277077))) (node (node (lf 31337759301653) (lf 963877535526600768) (lf 31337759301653) (lf 31337759301653)) (node (lf 2072769) (lf 7896071247040891846696) (lf 2072769) (lf 2072769)) (node (lf 15906726059) (lf 1044925280483532836) (lf 15906726059) (lf 15906726059)) (node (lf 3227973) (lf 91270471270436) (lf 3227973) (lf 3227973))) (node (node (lf 319523) (lf 7084306408210998558736) (lf 319523) (lf 319523)) (node (lf 59928551710789) (lf 981901273039798316) (lf 59928551710789) (lf 59928551710789)) (node (lf 16443662515) (lf 108864469696582) (lf 16443662515) (lf 16443662515)) (node (lf 3482023) (lf 134152364916786) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 129755660517446) (lf 1597573)) (node (lf 56628003282983) (lf 9297942718657935556624) (lf 56628003282983) (lf 56628003282983)) (node (lf 13893165199) (lf 9150449847353957941294) (lf 13893165199) (lf 13893165199)) (node (lf 16712114405) (lf 1062977062656868447) (lf 16712114405) (lf 16712114405))) (node (node (lf 2885902347) (lf 131954482479128) (lf 9003056051943247773766) (lf 2885902347)) (node (lf 1351139264859291660) (lf 927841584031383576) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 138003407790235) (lf 9298122889031309770816) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105000128748) (lf 8707754990291166740488) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 1204243) (lf 95668450983982) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925158) (lf 8855256896282189807644) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1892455) (lf 747674510333100044) (lf 1892455) (lf 1892455)) (node (lf 3522847) (lf 8707809035685718540300) (lf 3522847) (lf 3522847))) (node (node (lf 12550627467) (lf 1080977171206242382) (lf 12550627467) (lf 12550627467)) (node (lf 565315) (lf 9150539916047970631720) (lf 565315) (lf 565315)) (node (lf 110016824881924623227781164) (lf 778308) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3359055) (lf 1098968476817063972) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1409392645) (lf 105564055560256) (lf 1062947375842623538) (lf 1409392645)) (node (lf 8486322021408760414342) (lf 9298113855443775946768) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 120410953392339) (lf 9298276001523035996206) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577781975) (lf 7305577260705321746440) (lf 16577781975) (lf 16577781975))) (node (node (lf 24740957921293) (lf 1080953531236483100) (lf 24740957921293) (lf 24740957921293)) (node (lf 8781505959233624260750) (lf 113254932774936) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12839492372788973043788) (lf 1117010363385823308) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 1958079) (lf 666609715228344332) (lf 1958079) (lf 1958079))) (node (node (lf 15944596496403) (lf 864791194952532022) (lf 15944596496403) (lf 15944596496403)) (node (lf 12416639145) (lf 1134992876326453276) (lf 12416639145) (lf 12416639145)) (node (lf 1908841) (lf 1098983321835044876) (lf 1908841) (lf 1908841)) (node (lf 3408175) (lf 9932668948) (lf 3408175) (lf 3408175))) (node (node (lf 10537361557) (lf 1135026963804553306) (lf 10537361557) (lf 10537361557)) (node (lf 963883583311200390) (lf 1116988373152940076) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175194319) (lf 860288695843356722) (lf 16175194319) (lf 16175194319)) (node (lf 3490135) (lf 11140628518) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4764803079) (lf 878304191582781456) (lf 8560181064089500958776) (lf 4764803079)) (node (lf 101716168335497) (lf 837761893560287256) (lf 101716168335497) (lf 101716168335497)) (node (lf 64327672045589) (lf 9150512902146787754038) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130793) (lf 93467615510536) (lf 16712130793) (lf 16712130793))) (node (node (lf 85771370446980) (lf 954870334661230632) (lf 85771370446980) (lf 85771370446980)) (node (lf 1466517) (lf 1117024657037197336) (lf 1466517) (lf 1466517)) (node (lf 1925349) (lf 9298276022413756923988) (lf 1925349) (lf 1925349)) (node (lf 3211529) (lf 8560054939110678544396) (lf 3211529) (lf 3211529))) (node (node (lf 1677910035) (lf 954870335869190202) (lf 1677910035) (lf 1677910035)) (node (lf 12550824091) (lf 9150368779262130241576) (lf 12550824091) (lf 12550824091)) (node (lf 1117020816129425576) (lf 81370236551188) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3473723) (lf 1062930883168206868) (lf 3473723) (lf 3473723))) (node (node (lf 1564827) (lf 1116971880478343184) (lf 1564827) (lf 1564827)) (node (lf 99740291233317385855918146) (lf 1116998268757737516) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16175194349) (lf 1062950674377728056) (lf 16175194349) (lf 16175194349)) (node (lf 3195235) (lf 6789203553321033809962) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1677860873) (lf 1135014318145765392) (lf 1044950569250865220) (lf 1677860873)) (node (lf 32438613270539) (lf 116553870049304) (lf 32438613270539) (lf 32438613270539)) (node (lf 14430036119) (lf 954868679756578880) (lf 14430036119) (lf 14430036119)) (node (lf 16846315707) (lf 8560090965708674318344) (lf 16846315707) (lf 16846315707))) (node (node (lf 11745222795) (lf 10939367468) (lf 11745222795) (lf 11745222795)) (node (lf 31339772796967) (lf 837755296490553372) (lf 31339772796967) (lf 31339772796967)) (node (lf 7852597349) (lf 860285394489851912) (lf 7852597349) (lf 7852597349)) (node (lf 3408153) (lf 828739303424589836) (lf 3408153) (lf 3408153))) (node (node (lf 10330320810210796666888) (lf 1116999922857476160) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1564735) (lf 9298023796645367906344) (lf 1564735) (lf 1564735)) (node (lf 16846250155) (lf 91265841004582) (lf 16846250155) (lf 16846250155)) (node (lf 3162439) (lf 101166076067876) (lf 3162439) (lf 3162439))) (node (node (lf 1368227) (lf 7895963147455695224848) (lf 1368227) (lf 1368227)) (node (lf 59928551710733) (lf 1080981565829988396) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846315699) (lf 945866978798223434) (lf 16846315699) (lf 16846315699)) (node (lf 3195253) (lf 115461069619256) (lf 3195253) (lf 3195253))))) (node (node (node (node (lf 1597575) (lf 3539325) (lf 14093615186) (lf 1597575)) (node (lf 88859811120685952419553314) (lf 864770298393133072) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1695889) (lf 963865983540887598) (lf 1695889) (lf 1695889)) (node (lf 16443547861) (lf 6124949611188743929864) (lf 16443547861) (lf 16443547861))) (node (node (lf 11476770955) (lf 756694358065217564) (lf 1062960569982353482) (lf 11476770955)) (node (lf 11142112669538808283150) (lf 1135007169977434136) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 137453651968154) (lf 9298276011418640646208) (lf 137453651968154) (lf 137453651968154)) (node (lf 1007735) (lf 945830694713180168) (lf 1007735) (lf 1007735))) (node (node (lf 5570453523) (lf 954858789453594670) (lf 5570453523) (lf 5570453523)) (node (lf 1515577) (lf 7822284264148849655836) (lf 1515577) (lf 1515577)) (node (lf 7986798631) (lf 860285394758287372) (lf 7986798631) (lf 7986798631)) (node (lf 3260709) (lf 8707908114877520871436) (lf 3260709) (lf 3260709))) (node (node (lf 1286173) (lf 1135020368882270286) (lf 1286173) (lf 1286173)) (node (lf 1630403) (lf 9150548923247225389096) (lf 1630403) (lf 1630403)) (node (lf 1135039063399416036) (lf 13556768842) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3490127) (lf 945846087875969060) (lf 3490127) (lf 3490127)))) (node (node (node (lf 4630683653) (lf 89619861536784) (lf 8707773027779420438578) (lf 4630683653)) (node (lf 22542605918217) (lf 85764859985944) (lf 22542605918217) (lf 22542605918217)) (node (lf 8929188018558074372242) (lf 864791189114060854) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2039929) (lf 8707529810309797806088) (lf 2039929) (lf 2039929))) (node (node (lf 42334217805837) (lf 1134996726765027356) (lf 42334217805837) (lf 42334217805837)) (node (lf 11289668611578869858322) (lf 131948912148504) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 12839492372788570325020) (lf 1135043453861691468) (lf 12839492372788570325020) (lf 12839492372788570325020)) (node (lf 8658067521) (lf 6272631652368769122316) (lf 8658067521) (lf 8658067521))) (node (node (lf 10182728842672787832836) (lf 954870335600754742) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 136901614297257) (lf 783718697226567720) (lf 136901614297257) (lf 136901614297257)) (node (lf 8121032745) (lf 765693306889125908) (lf 8121032745) (lf 8121032745)) (node (lf 3522863) (lf 9932865556) (lf 3522863) (lf 3522863))) (node (node (lf 270363) (lf 1135039058432458864) (lf 270363) (lf 270363)) (node (lf 7047012421) (lf 963870381587218476) (lf 7047012421) (lf 7047012421)) (node (lf 16040911055) (lf 945860937054306354) (lf 16040911055) (lf 16040911055)) (node (lf 3440987) (lf 129753513033766) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11208302727) (lf 107212048007184) (lf 9002956965054864048184) (lf 11208302727)) (node (lf 128105521160357) (lf 954855485616750616) (lf 128105521160357) (lf 128105521160357)) (node (lf 14295916693) (lf 8855401025763917086774) (lf 14295916693) (lf 14295916693)) (node (lf 16712114361) (lf 8707628889501600137224) (lf 16712114361) (lf 16712114361))) (node (node (lf 1140973575) (lf 1080956280485314600) (lf 1140973575) (lf 1140973575)) (node (lf 16443138197) (lf 6715371533333206204444) (lf 16443138197) (lf 16443138197)) (node (lf 1925351) (lf 105013293342740) (lf 1925351) (lf 1925351)) (node (lf 3326221) (lf 101164465455116) (lf 3326221) (lf 3326221))) (node (node (lf 5838921751) (lf 1080971125435793466) (lf 5838921751) (lf 5838921751)) (node (lf 138001260109995) (lf 7822239234749645635624) (lf 138001260109995) (lf 138001260109995)) (node (lf 7449976939) (lf 1098983322371915796) (lf 7449976939) (lf 7449976939)) (node (lf 3375425) (lf 8707754996888236507156) (lf 3375425) (lf 3375425))) (node (node (lf 2214830105) (lf 6420169578360718196752) (lf 2214830105) (lf 2214830105)) (node (lf 99740291233317385788735498) (lf 117653516156972) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1990771) (lf 115455096930372) (lf 1990771) (lf 1990771)) (node (lf 3211625) (lf 8560181056392919564330) (lf 3211625) (lf 3211625)))) (node (node (node (lf 92918464454791) (lf 10939105304) (lf 134148203970628) (lf 92918464454791)) (node (lf 129205167055019) (lf 138546786959384) (lf 129205167055019) (lf 129205167055019)) (node (lf 16711868629) (lf 1116998268757835840) (lf 16711868629) (lf 16711868629)) (node (lf 9298289549712696230074) (lf 828737104401334280) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 7600842263877932630150) (lf 116561319460908) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 65424633258023) (lf 954848888547016732) (lf 65424633258023) (lf 65424633258023)) (node (lf 7315693637) (lf 909832137216704520) (lf 7315693637) (lf 7315693637)) (node (lf 3522841) (lf 909804095509397516) (lf 3522841) (lf 3522841))) (node (node (lf 10330428900450345582600) (lf 113262784528460) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 516143) (lf 1080956277062467624) (lf 516143) (lf 516143)) (node (lf 68727060930667) (lf 1062940778773078054) (lf 68727060930667) (lf 68727060930667)) (node (lf 3375433) (lf 115459727441956) (lf 3375433) (lf 3375433))) (node (node (lf 24741763391493) (lf 9297915697060171284496) (lf 24741763391493) (lf 24741763391493)) (node (lf 59929625468941) (lf 1135039055815114796) (lf 59929625468941) (lf 59929625468941)) (node (lf 68727329415253) (lf 1062960575552520266) (lf 68727329415253) (lf 68727329415253)) (node (lf 3252619) (lf 134152767569976) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 155655) (lf 3473785) (lf 15570108484) (lf 155655)) (node (lf 10773348921001831055364) (lf 954842291477250064) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12322920488879339946054) (lf 9150404811357684154414) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 13724936101522781798484) (lf 1044950569250971730) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 92368171745412) (lf 10939367448) (lf 8560199086184591867974) (lf 92368171745412)) (node (lf 1053937981793255562) (lf 954858784151683096) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 51133398278219) (lf 9298086860234290741312) (lf 51133398278219) (lf 51133398278219)) (node (lf 14020102025499227619436) (lf 74772965261320) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1224996691971784716) (lf 131954482479148) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 101717107859607) (lf 6715398554930970476572) (lf 101717107859607) (lf 101717107859607)) (node (lf 15906709733) (lf 1044940126038065160) (lf 15906709733) (lf 15906709733)) (node (lf 3490077) (lf 1098955282677530636) (lf 3490077) (lf 3490077))) (node (node (lf 6107389979) (lf 131954482479180) (lf 6107389979) (lf 6107389979)) (node (lf 1581121) (lf 8043708250025619996712) (lf 1581121) (lf 1581121)) (node (lf 62129722466349) (lf 93464864260138) (lf 62129722466349) (lf 62129722466349)) (node (lf 3195211) (lf 828752497564123172) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597587) (lf 3506559) (lf 15838576732) (lf 1597587)) (node (lf 100616656707719) (lf 927820693310636048) (lf 100616656707719) (lf 100616656707719)) (node (lf 63228026216531) (lf 9150512897748741242926) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986667575) (lf 630578720796672008) (lf 7986667575) (lf 7986667575))) (node (node (lf 13624369291) (lf 878307490923020316) (lf 1062964968028864594) (lf 13624369291)) (node (lf 131403384971431) (lf 1116994970222805016) (lf 131403384971431) (lf 131403384971431)) (node (lf 68725718605901) (lf 1117005965339246668) (lf 68725718605901) (lf 68725718605901)) (node (lf 909407) (lf 1062924286098636808) (lf 909407) (lf 909407))) (node (node (lf 12013723795) (lf 1080959579020197934) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136297) (lf 9298023790048298139676) (lf 66524279136297) (lf 66524279136297)) (node (lf 15638257831) (lf 909832137485139980) (lf 15638257831) (lf 15638257831)) (node (lf 3309863) (lf 7748371182666264117268) (lf 3309863) (lf 3309863))) (node (node (lf 10477894764999764770828) (lf 981902379597906006) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 97926681115943859833552900) (lf 9298239969427482083368) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1957999) (lf 15570108479) (lf 1957999) (lf 1957999)) (node (lf 3277139) (lf 9003074047650059616292) (lf 3277139) (lf 3277139)))) (node (node (node (lf 10000375941) (lf 878294295977984016) (lf 909828284765208632) (lf 10000375941)) (node (lf 31338833158153) (lf 85767007469592) (lf 31338833158153) (lf 31338833158153)) (node (lf 64327672045651) (lf 9298023804341949300790) (lf 64327672045651) (lf 64327672045651)) (node (lf 113643749955258445950943288) (lf 7305649318299359805448) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 81000834017453136398098436) (lf 878301994170105896) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 16308953267) (lf 1117005965339246616) (lf 16308953267) (lf 16308953267)) (node (lf 876645) (lf 9298122896727891165262) (lf 876645) (lf 876645)) (node (lf 3187075) (lf 8707601870102859120652) (lf 3187075) (lf 3187075))) (node (node (lf 10182981046451145187332) (lf 1135007172595253302) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1116998273120780456) (lf 954855485616783400) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 136905372803301) (lf 81370236354580) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326259) (lf 7748461254658811691028) (lf 3326259) (lf 3326259))) (node (node (lf 221199) (lf 756683904919994384) (lf 221199) (lf 221199)) (node (lf 180324605132808) (lf 864793387331960876) (lf 180324605132808) (lf 180324605132808)) (node (lf 13577380161132323242088) (lf 1098983324385181746) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3244381) (lf 108863060230186) (lf 3244381) (lf 3244381)))) (node (node (node (lf 13355901063) (lf 981874338628845584) (lf 108857825738820) (lf 13355901063)) (node (lf 1044928033423917192) (lf 1134999473395925016) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12617996332616565440534) (lf 7896071256936496496698) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8389615675) (lf 111059801817096) (lf 8389615675) (lf 8389615675))) (node (node (lf 3154239495) (lf 1135014319756378152) (lf 3154239495) (lf 3154239495)) (node (lf 16443187349) (lf 7895963154052764991516) (lf 16443187349) (lf 16443187349)) (node (lf 1925315) (lf 666607518017028104) (lf 1925315) (lf 1925315)) (node (lf 3490065) (lf 9395994636) (lf 3490065) (lf 3490065))) (node (node (lf 14429905047) (lf 107215269232704) (lf 14429905047) (lf 14429905047)) (node (lf 2072763) (lf 864783492532666408) (lf 2072763) (lf 2072763)) (node (lf 16040960235) (lf 90166329376804) (lf 16040960235) (lf 16040960235)) (node (lf 3522881) (lf 1098959680724238356) (lf 3522881) (lf 3522881))) (node (node (lf 4362346513) (lf 6420223621556246741008) (lf 4362346513) (lf 4362346513)) (node (lf 1053962173196812426) (lf 954876376337989676) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577896691) (lf 909835989198389318) (lf 16577896691) (lf 16577896691)) (node (lf 3408241) (lf 11946131506) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 115462009143366) (lf 1138821)) (node (lf 1026913085091496068) (lf 783705505100316688) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 16040714443) (lf 7600923345159537033262) (lf 16040714443) (lf 16040714443)) (node (lf 16980549875) (lf 129749620588607) (lf 16980549875) (lf 16980549875))) (node (node (lf 2885787659) (lf 117658683621400) (lf 1062958370959097926) (lf 2885787659)) (node (lf 59926403964965) (lf 837769590141796376) (lf 59926403964965) (lf 59926403964965)) (node (lf 138003407855819) (lf 9298113881832055013440) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599029) (lf 7453376393276635529224) (lf 16980599029) (lf 16980599029))) (node (node (lf 9731956873) (lf 837765199141748782) (lf 9731956873) (lf 9731956873)) (node (lf 135801968418983) (lf 7084369465202851627036) (lf 135801968418983) (lf 135801968418983)) (node (lf 15906676901) (lf 860268902083624972) (lf 15906676901) (lf 15906676901)) (node (lf 3440927) (lf 909804096717406220) (lf 3440927) (lf 3440927))) (node (node (lf 14698127515) (lf 954876383787122766) (lf 14698127515) (lf 14698127515)) (node (lf 1441222253865320480) (lf 7896161319033439420456) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 110016382146554406048989228) (lf 12819300408) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3457357) (lf 90166128050212) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1409359877) (lf 10939293740) (lf 134156257230956) (lf 1409359877)) (node (lf 6715398561535624495238) (lf 1116971880478769168) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 102158438002440724053245970) (lf 9298113871936450363438) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130743) (lf 81372987424776) (lf 16712130743) (lf 16712130743))) (node (node (lf 15944059559947) (lf 954870333855924252) (lf 1099005860212703324) (lf 15944059559947)) (node (lf 1071961176664260774) (lf 1080969471201902616) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 51132995575837) (lf 1117009263874179148) (lf 51132995575837) (lf 51132995575837)) (node (lf 2056383) (lf 9003074032256896827400) (lf 2056383) (lf 2056383))) (node (node (lf 14161436819) (lf 1135014320159031342) (lf 14161436819) (lf 14161436819)) (node (lf 66524816023577) (lf 981870486714155036) (lf 66524816023577) (lf 66524816023577)) (node (lf 16577781927) (lf 76972190040076) (lf 16577781927) (lf 16577781927)) (node (lf 3309867) (lf 93468420816916) (lf 3309867) (lf 3309867))) (node (node (lf 10478164980977407000588) (lf 1080983768276009050) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 5839052807) (lf 95662612267052) (lf 5839052807) (lf 5839052807)) (node (lf 7449731119) (lf 15838576735) (lf 7449731119) (lf 7449731119)) (node (lf 3408215) (lf 8707628905994274553894) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1105927) (lf 819744752043212816) (lf 1062950674377506872) (lf 1105927)) (node (lf 10920940896786378440712) (lf 92361929850904) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 64327135158293) (lf 1080963973643862070) (lf 64327135158293) (lf 64327135158293)) (node (lf 13872528070710125199416) (lf 9002749773083725561864) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 702640716170477700) (lf 107213658619944) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12416606357) (lf 1117009263874179096) (lf 12416606357) (lf 12416606357)) (node (lf 942187) (lf 8855419056655101018196) (lf 942187) (lf 942187)) (node (lf 3293443) (lf 93467883945996) (lf 3293443) (lf 3293443))) (node (node (lf 14295474325) (lf 102265520750650) (lf 14295474325) (lf 14295474325)) (node (lf 11585104751532957909018) (lf 1134999473395957800) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1117024664621465828) (lf 909808494965243924) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3359035) (lf 909808493555908628) (lf 3359035) (lf 3359035))) (node (node (lf 86441664369572614215221262) (lf 79169937670160) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 50033081294923) (lf 954868679756480556) (lf 50033081294923) (lf 50033081294923)) (node (lf 1657395039200723048) (lf 105015709237304) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3318163) (lf 127554758180906) (lf 3318163) (lf 3318163)))) (node (node (node (lf 22541129293831) (lf 1116982327450206224) (lf 1044946171204288580) (lf 22541129293831)) (node (lf 1400875) (lf 105557411594264) (lf 1400875) (lf 1400875)) (node (lf 16577650899) (lf 8855392020763685584954) (lf 16577650899) (lf 16577650899)) (node (lf 16980599003) (lf 129751499767816) (lf 16980599003) (lf 16980599003))) (node (node (lf 9731956871) (lf 102265520603180) (lf 9731956871) (lf 9731956871)) (node (lf 16443023509) (lf 9297915703657241051164) (lf 16443023509) (lf 16443023509)) (node (lf 8929278100447367282850) (lf 9127321608) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293461) (lf 828739301813977100) (lf 3293461) (lf 3293461))) (node (node (lf 31337759301641) (lf 981891934036115520) (lf 31337759301641) (lf 31337759301641)) (node (lf 16980123805) (lf 8043645199630836695080) (lf 16980123805) (lf 16980123805)) (node (lf 16040943819) (lf 1062939679261450276) (lf 16040943819) (lf 16040943819)) (node (lf 3260741) (lf 93469494558756) (lf 3260741) (lf 3260741))) (node (node (lf 352291) (lf 756683907336044560) (lf 352291) (lf 352291)) (node (lf 42336231399437) (lf 1080980466318344236) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577880275) (lf 108858027245638) (lf 16577880275) (lf 16577880275)) (node (lf 3506545) (lf 12348588088) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1138823) (lf 3441021) (lf 134153707094086) (lf 1138823)) (node (lf 30239321546759) (lf 7084369458605781860368) (lf 30239321546759) (lf 30239321546759)) (node (lf 131405532717255) (lf 9298023799943902789678) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712114389) (lf 1099008064269221996) (lf 16712114389) (lf 16712114389))) (node (node (lf 5033517067) (lf 136352529055768) (lf 9003074066341757288518) (lf 5033517067)) (node (lf 1351139264859242508) (lf 954863182198259736) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 137453652033738) (lf 9298140903429819285568) (lf 137453652033738) (lf 137453652033738)) (node (lf 1056891) (lf 9002902895471056437256) (lf 1056891) (lf 1056891))) (node (node (lf 1543675923) (lf 95662612439086) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 9150404801462079504412) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7047274567) (lf 765688908842614796) (lf 7047274567) (lf 7047274567)) (node (lf 3178789) (lf 1044912086343974924) (lf 3178789) (lf 3178789))) (node (node (lf 14698111115) (lf 1080977173353726030) (lf 14698111115) (lf 14698111115)) (node (lf 581699) (lf 9298113868637915480104) (lf 581699) (lf 581699)) (node (lf 139104396091627) (lf 13288128575) (lf 139104396091627) (lf 139104396091627)) (node (lf 3408207) (lf 891802892347424804) (lf 3408207) (lf 3408207)))) (node (node (node (lf 2483134469) (lf 113262784528419) (lf 891810588928819250) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 9298239956233342550032) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410819158163) (lf 7084387493895012302902) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577781943) (lf 7748299118475156291592) (lf 16577781943) (lf 16577781943))) (node (node (lf 42333143965709) (lf 1080971123422527516) (lf 42333143965709) (lf 42333143965709)) (node (lf 1466419) (lf 116553870311448) (lf 1466419) (lf 1466419)) (node (lf 12839352759550854397980) (lf 1117012562409111628) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 137455464202430) (lf 666609716838957068) (lf 137455464202430) (lf 137455464202430))) (node (node (lf 46731190509587) (lf 878307492667850806) (lf 46731190509587) (lf 46731190509587)) (node (lf 16711622839) (lf 7822347314543632957468) (lf 16711622839) (lf 16711622839)) (node (lf 8121098345) (lf 738671709124853780) (lf 8121098345) (lf 8121098345)) (node (lf 3440943) (lf 108861583835156) (lf 3440943) (lf 3440943))) (node (node (lf 10537361549) (lf 1135026965952036954) (lf 10537361549) (lf 10537361549)) (node (lf 1035941177349128326) (lf 864791188308672556) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175194287) (lf 97862910771250) (lf 16175194287) (lf 16175194287)) (node (lf 3539287) (lf 108862791794726) (lf 3539287) (lf 3539287)))) (node (node (node (lf 4765048839) (lf 864780748316999696) (lf 909828285973217336) (lf 4765048839)) (node (lf 128105521160359) (lf 864783491727163416) (lf 128105521160359) (lf 128105521160359)) (node (lf 64327135043605) (lf 8855392018564662329398) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775456441) (lf 765686708007419912) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 85771571798148) (lf 963877533915988008) (lf 85771571798148) (lf 85771571798148)) (node (lf 2007219) (lf 1135039055815114776) (lf 2007219) (lf 2007219)) (node (lf 1990885) (lf 9150666042126304673878) (lf 1990885) (lf 1990885)) (node (lf 3293449) (lf 8707628891700623392780) (lf 3293449) (lf 3293449))) (node (node (lf 1677910023) (lf 963877535123947578) (lf 1677910023) (lf 1677910023)) (node (lf 12550758555) (lf 9297942731852075089960) (lf 12550758555) (lf 12550758555)) (node (lf 1117024664621465768) (lf 1044916484390510612) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3506491) (lf 7748524305053594992660) (lf 3506491) (lf 3506491))) (node (node (lf 1237135) (lf 1134986279256260624) (lf 1237135) (lf 1237135)) (node (lf 99739700883462732043010058) (lf 1135012667535654956) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194345) (lf 1098983324787834936) (lf 16175194345) (lf 16175194345)) (node (lf 3309923) (lf 8707691958588081111082) (lf 3309923) (lf 3309923)))) (node (node (node (lf 2751602697) (lf 107212852920344) (lf 1062964968028782660) (lf 2751602697)) (node (lf 58827831877675) (lf 117653515894808) (lf 58827831877675) (lf 58827831877675)) (node (lf 16577650839) (lf 963875879145537600) (lf 16577650839) (lf 16577650839)) (node (lf 16846250203) (lf 8707664918298619166728) (lf 16846250203) (lf 16846250203))) (node (node (lf 13892706443) (lf 13086851116) (lf 13892706443) (lf 13892706443)) (node (lf 31339772796951) (lf 864776894657429532) (lf 31339772796951) (lf 31339772796951)) (node (lf 7047258181) (lf 801715506838388744) (lf 7047258181) (lf 7047258181)) (node (lf 3424537) (lf 8560117989505461846028) (lf 3424537) (lf 3424537))) (node (node (lf 10330428900450345598996) (lf 1135012670153392192) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 532543) (lf 927833887450169384) (lf 532543) (lf 532543)) (node (lf 15772246187) (lf 945847187588923430) (lf 15772246187) (lf 15772246187)) (node (lf 3211591) (lf 11006410788) (lf 3211591) (lf 3211591))) (node (node (lf 1400995) (lf 8043537100045640073232) (lf 1400995) (lf 1400995)) (node (lf 59929625468997) (lf 1117010363385823276) (lf 59929625468997) (lf 59929625468997)) (node (lf 16309182643) (lf 111063492952138) (lf 16309182643) (lf 16309182643)) (node (lf 3277173) (lf 12348784696) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1204363) (lf 3359103) (lf 127557442535506) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 7822284257551779889168) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1974417) (lf 1080959575597350958) (lf 1974417) (lf 1974417)) (node (lf 9298276040563618513108) (lf 6272523563778688778248) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 13624254603) (lf 89620667007004) (lf 1098989367538188362) (lf 13624254603)) (node (lf 11142328850567594852390) (lf 864793387331960856) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1126020317460381850) (lf 954876376337989708) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1007727) (lf 8560235080896750436360) (lf 1007727) (lf 1007727))) (node (node (lf 10134659219) (lf 954870335063883822) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558569) (lf 7896071240443822080028) (lf 35737953558569) (lf 35737953558569)) (node (lf 6912794663) (lf 860288693293219852) (lf 6912794663) (lf 6912794663)) (node (lf 3309861) (lf 9003074034455920082956) (lf 3309861) (lf 3309861))) (node (node (lf 15944730714125) (lf 981901280086278228) (lf 15944730714125) (lf 15944730714125)) (node (lf 1663171) (lf 9298122875837170237480) (lf 1663171) (lf 1663171)) (node (lf 131957302051044) (lf 14094426194) (lf 131957302051044) (lf 131957302051044)) (node (lf 3539279) (lf 9002956954059747770404) (lf 3539279) (lf 3539279)))) (node (node (node (lf 4630814725) (lf 107212047581200) (lf 945853784457363506) (lf 4630814725)) (node (lf 57727112241189) (lf 783712100156669976) (lf 57727112241189) (lf 57727112241189)) (node (lf 8929206032956583854226) (lf 7600923349557583544374) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 66528440393785) (lf 9002677715489687502856) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 80999653353768227677749252) (lf 1135014318951071772) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11289920813158002606098) (lf 136347495530520) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 778331) (lf 8043735292514105196622) (lf 778331) (lf 778331)) (node (lf 8658034801) (lf 90169349013516) (lf 8658034801) (lf 8658034801))) (node (node (lf 83418980732527781374738436) (lf 963877534855512118) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953526441) (lf 819747494782402600) (lf 12953526441) (lf 12953526441)) (node (lf 108807751488355205487820840) (lf 12819005460) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3162419) (lf 127553281785876) (lf 3162419) (lf 3162419))) (node (node (lf 270359) (lf 1135039060579942512) (lf 270359) (lf 270359)) (node (lf 4765294601) (lf 981884780365135916) (lf 4765294601) (lf 4765294601)) (node (lf 16040911023) (lf 105015306584114) (lf 16040911023) (lf 16040911023)) (node (lf 3473755) (lf 134151559610406) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13355786375) (lf 927848735286345744) (lf 1044936275599786040) (lf 13355786375)) (node (lf 128104447385737) (lf 963862685005709336) (lf 128104447385737) (lf 128104447385737)) (node (lf 134704470319253) (lf 9150666024534118629430) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712016057) (lf 97865662087176) (lf 16712016057) (lf 16712016057))) (node (node (lf 3154255887) (lf 1080956277062393896) (lf 3154255887) (lf 3154255887)) (node (lf 1515685) (lf 7084306414808068325404) (lf 1515685) (lf 1515685)) (node (lf 1990887) (lf 134153237332063) (lf 1990887) (lf 1990887)) (node (lf 3375377) (lf 9395798028) (lf 3375377) (lf 3375377))) (node (node (lf 12282159251) (lf 1116994973108994106) (lf 12282159251) (lf 12282159251)) (node (lf 9224227823600260169882) (lf 8855256902879259574312) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8255283307) (lf 747687704472633380) (lf 8255283307) (lf 8255283307)) (node (lf 3408193) (lf 909808494763917332) (lf 3408193) (lf 3408193))) (node (node (lf 2214830097) (lf 7084252365015470014480) (lf 2214830097) (lf 2214830097)) (node (lf 129207314800843) (lf 119852807847980) (lf 129207314800843) (lf 129207314800843)) (node (lf 8255348851) (lf 6376095812) (lf 8255348851) (lf 8255348851)) (node (lf 3178861) (lf 101167015591986) (lf 3178861) (lf 3178861)))) (node (node (node (lf 92918464454789) (lf 13086588952) (lf 1062977062656868420) (lf 92918464454789)) (node (lf 129204361715851) (lf 819750793317302296) (lf 129204361715851) (lf 129204361715851)) (node (lf 2040023) (lf 1135012667535753280) (lf 2040023) (lf 2040023)) (node (lf 2072701) (lf 8560117987306438590472) (lf 2072701) (lf 2072701))) (node (node (lf 1187857) (lf 117660831105068) (lf 1187857) (lf 1187857)) (node (lf 93694038668630720082395158) (lf 963856087935975452) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7315693605) (lf 909801897895477256) (lf 7315693605) (lf 7315693605)) (node (lf 3375389) (lf 945832893065232396) (lf 3375389) (lf 3375389))) (node (node (lf 1269787) (lf 116561319460940) (lf 1269787) (lf 1269787)) (node (lf 1581247) (lf 1116985074618302504) (lf 1581247) (lf 1581247)) (node (lf 68726792478797) (lf 12819185706) (lf 68726792478797) (lf 68726792478797)) (node (lf 3424585) (lf 11006607396) (lf 3424585) (lf 3424585))) (node (node (lf 55528357437477) (lf 783705503087034384) (lf 55528357437477) (lf 55528357437477)) (node (lf 12249124504285601153036) (lf 1135043453861691436) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 68727597867093) (lf 1062960569982378058) (lf 68727597867093) (lf 68727597867093)) (node (lf 3375481) (lf 13288128580) (lf 3375481) (lf 3375481)))))))
set_option maxRecDepth 524288 in
private def p33367 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd3e1bc834e86a30de41a8448b897e122a234c4c108d1119e260846688d7130423544078986101a205c4c308150f5e1cc83d687b70e641ed43d587320f52218c39b086145f6128917ca2eb07d48ba517f83ee45fa8bdc3a122f544be1cf912ea26f17dc89b511d873e4472877c39521dd43fe27f90fea207017c8815127873e449a86cc38521b10abe1c282ae856b0e1415a428383ee0a0a143c1f7050d0a160fb828487d30e7c1f443e3873e0f8a1f0c39f07c10c561c1831486330e0c18c431b87060c6a21cc3a108710d7e1c0835e846b07d411a423183ea08c211bc1f5046d0a260fb828888830e84220443b874210ea117c1f5045d0ee61ce83b886270e0c189431787060c5a165c1f905950a2e0fb828a87770e741dd43b7873a0eda1d9c39d07650ed61ce83b487cb0e7c1f243e7873e0f9a21fc3a1087d44c62879130a2bf07dc8af50f3870643ca2c8c1f50b2146be22b8f768def201437b51ad84e23dba158c22f046a14ac15851ab9f0a1a147bf470d8e1a073a394c8050e5146a63a687b58fa21ed23a5c8050e95469e8d18604a34b16dc2ed51a38ee21fe28d0c6ef0ff1467e03091950465467629785270cc1466e2cb859909dd46660cb90d4a32f1adc15581daa32b03e407a8028a327138400e8232887b0e8421e519183c2463e0c181aaa31b065c07681daa317141c2aa47098ed21c228c4c1870cd2109424551879e523e3479284491f1d46162938554a30716cc2d884ee900720144014b59a3062d6452b832314a52d66197832916b1460e1988327065a2a42466d18310f60cbc466518386620cb44424f679ece41f422690a896c31aac34a443d8bee10f254dcb61153546068058f43089a408a21ec12f0879238e47189750656225a8bfc39f0aee13ba8bec04500ba02025b0d17d06560c845b0517d96e60c946224a9b9536299418f8ab0a2f7049421f5179802a00740405177a2e645d602e8234a2e714bc29586b6857f07c415f51718742049421e4f29a2e23c9c2228f28a2e3114c2268f9ca2df0e8421e46d78f9e1b5a8b6c8d311160cac4b4516b91120cac4b351698086021a8b3c39d0a4a0eda3eec1f50a4e08c2399c7dd0e65459606f82a2a2bf15dc054828885670e141594f13855e3c3e2df85bb09dd09ee0f7808f04f53c167878f051e020fb478c4f059e1e3c4c1f58f049e270fc4787cf131e1e0fdc77e46d187321594368915ea2c70fcc1f7907aa2c300e48ae515f83de025c13d515d89fa0e9a3b8c7cf0ee1456e08d803b089e43ac8acd0e502851bbe3e786eea2af0cc43025155872a0fe40d290ef221a454e3b986f18eb61bc2754ce9d1d52112c743515187ee0fe4715514f89ba137c33e514d89aa135c33e50c18a6243028a5c5ad06fa037c15047e7902620543f351498b5a16142e651478d7a0e328a2c72d0e2d450e39f86eaa28344a435b46578cae1ada89fc09704f11cfe406873ea27b44f428184ff210544f67c984fb1f2944ee7bb823d1f6944e6277860b0b3544de097844086030dec18051358a16035a899c50b2263012406b512f831e062c1f1512d82c200a40c481daa25720843994701902a1c02894c66d0cd613ba107c56f0b85035e0f9820e81a7034c00780d6846707d41195127813e0f92860c1f5218144962b983e507c2008433984eea2470dfc1c85121838e041a88fc1850919447604f83e6a237141c2b5859ea2330dec10985ad054607241815117808e047c0145115870219e4889c5b10d6d44461c0867b0d6d443e0788112a21b115c08c8144901f0cac1928c3c8e3313e410346d58e32203c36a510b82220212884c7e10e35441e3378694a20b1eb441086f2a207136426983b6a2031a1422a8606a1ff07ac01b8293041143f60ce8144a1f7158c148858ea1f306cc0ed50f786ae076a87ac76d0fc31ff43f046cd8d9a1fdc30350f38c72059c18b47858f0a20343b550f18f0a203438b50ef8a0200f422b83a6a1db113c08d8144a1d7140c10450e98736178408d8430a1cf0514872c71d0ddb1f8c37650e38ca21ada870c15b0c46437e0bd90dd8c9a436e37d87d1101143662db82b2a1af0dec0ac8625060619343a488210ffd4356337849a8117027406640898116003404450d38a9e165632a86b682430e7c09045918a4e095c18380650469131e2ca84c70b2143462b083f10b2504862bb80a907c9047e090811f03b5433e39f880d0fe543361c282b0a197170420c50c98d52173c40f87dd90421f923bac80d0f091b1e36387748f1f1fb43c7472d901a1cb23d3c3f120091dde36687a68d931b243ee47438d9a1d0a397c6c90eed1c96392880f0e811b461ec86d10e5d1f7e3c2880d0fbd1e364078724855b0e141564723806600c40168ec28da31b443c646e5901a1c8a2d2c7ed0dc9059606581ba82c305840b280288b43169426a85a0a18f058c0af8028886f03cc0778029086e126c24c857307c943160c7849aa187037c08450c180d208d285fc74f104220421c7c377071d42f603e807f005142ee05a8100a1733b3c1498fd0a0b33afc7c182911edd415e1498eeca08f411c82583ef20ad411e1f983f9208d413e827905907f6411a827c3f507de413a85bc451088a4172102c1eb040942d6030806503b5386685a8e19005a00c47584e19a16a38b401b8e18a16b00bc01a803b1c35) (ReplayFast.packedGroup 6 0x443c954912306c20ccc95682b300ba45d426e8289001e021a956c0f1054e48b4955c00f002e021a954d0cd055a16fc891833f066645d2953c33305624a96006801701a906361c0818d03b54a8e03a925ca543088415a529f851a358a93fc15d24fd47f613891fca5370d4494d838ea53b0d4494dc7510ebd4a662b68286a52f44ac3ae838c8e8702d475f455983be1aec05b87428aaf155c2698558a243077c373870722411c463888106a33f467c0d3529580a6087a949c42124eb170493a529180ea05ea947c57505114a360e28350a5171bec3a652898086020a943c0e101be309a942c44108c5496e3ca87ad24b6102a941d19505654a061d0839f093149d607d82b2a29709c48a5927506a149fe3138300a38f471c0d3527d8d76077c2c280b522a948c69188798a4f71c3c3cf5279a376042293bc339224549d63a88734903b060c333881d035949ce37b870a8117011c045527184420abc15686b103ae0c628dbc0fb236d49be06086dd8dba1dca936c06d042214d4135526b8d7a4882934c04322c200a2933c6f70ec20e32932c13b0351498e1c79261835a44b638387648e87160c92346cb8312062c85e4157819644b20aac15702aa0afc3a186caa4bf06240c58028a4bb05640bd47938dd21e4a92dc6a308d51c462d287108f2f1eec3cb52598a7601dc8d85257a456042292ac6bd246d494e7738edf07d63b8a928c50b04a64612318c6310d6d493e1e7924d8b5e10222f8c5f10d6d492e2d782a0a49349241fc83f32001492680283ef2031491e06f85ad22a9491635e838ea4871dfc1e4524181be041a91fc1830cce0d4291ec56d050948ee35e838f0d1648e63fb875ea46f079c05c920aa46b088418c81d721b148ce1388350a4631ec4235522f80ea04222e8c0d9038e1742903c6c3240d48b615682b30b760a22915c6f70dc548a60e3920aa44f1c843b95225a2561b7a911c669079e1232910c38d243f470c0bd521da18e0c6290dc0eb0815486633d849ea42f04ec0bb52158756484e313815d08d54846070840b0782173a907c0df2415483602380cea4170e3c8ed8106859319d40c882c906bd48262d69207a3be48168e485cca407160c35d84b3030a19941e7868b23d61232900c7b90dfd47fe380870c903b1a2c384881ca3fb061c3348350820308f408051fb850e0d7a890d121035947e62938232a3ef476c1c751f582b605ea8f9c18f093947c603b8108a3df14c41dc51ed830a12ac332848ca3d71e0440d51e989fe0a4c87f91e7a212164a8dfc667217616b413887e522561d3c8df82a0a3cb066433d849ca3c704ec0d551e18dfa1f0a2e8c35104de43322e5c5d10d36172a8efc1e123bb1b0c1c751db8dce1d928ecc0f12199475e07891b8a3ab14242aa51d38fd6173a8e8c66f0939473e2d583ab081547361fa81aca3971a5c1c751c98ece1fc28e3c7010de947161958388a3871bec3b251c187560f228dfc1c706a1122e212848aa37b452408451bb8f2a1b7a8dcc5b7219946de2e090cca36b16bc15151b38a4a1552395c72b0fe146c608491490b9d467e08585a50e09465e3bb876ea3131f8c36551778cca122a8b2c2451f01458602c805b03b51c4e0058712a2bb141c2a8515b839e1f628aac1070b9a452637487f0a28f19943e7513f81c2042289ccf770a023e12892c44b1e69447e774902b05223f3a889c0f5055944362db82ae886f03b421b510b870a465a880c50d22710ac60fa82b09e270e1478950eb83ea45da86bc1f5233d42ee35d9148953713ec88048e38652435a466c1df217520a625f9188904f0fd48b1482587f64582411c66d22251b4604b86d090432334471481586fa4592409cb59153520361bb9146900b07ac8ad47fd872a45723f6c03d22a91f462b2913e8f9f12fc88f47c1807643aa38cc1eb0e311da61cf9124885f00f488643dd8082442a15ec1f1057908060f5820085430df4150427983de09e21ccc39907b90f660f390c286070dec181421f83da087a10ec1ed04390a8e1be82a2853b0df414e43b187320f6217fc37b05fd0d361bc834c853f0df414f420783d6081a101c1eb040508260f58208858307c4160438d86ee0e321c5c37707150e261bb8388874f0e541d3439b873610ba1cbc397076110ae1cd842a88670e6c219442d873610b2246c4bf0919102626184088e1f1da438747678ed21d9a3acc7690eb11cf63b4873c8e571da439546fd8ed21bf2374c7690dd1073e3e881ce8e0f1f4438347918fa21e423cec7d10f391e063e887c08dcf1f44373475b8fa21e0237dc7d10df51c863ad87208dbb1d6c36e47478eb61d1a005c7cf00151f2e3e787ca8db71f3c36d47eb8fda1faa3cdc7ed0f351ce63f687388f5720143d547b1900a1ec23bfc8050efd1fde40a88128f7720543dd4751902a1d42398c8150e611f5641087d48d9f208436747b990421ee23d6c8210f591e5641087948e9f20843a7474990421d223f1c7e30fed1f263f187c88f8f1ff43e347898ffa1e2236cc7fd0db11f4e40687d28d8b203436247a1901a1e82354c8290d51207e41186a88fb3209c35447d7904a1aa23eac81f0d5113463ea84d08fa71f4c26847158fb21342389c7d709a1073e38981ce8e231c440e7470f8e2a073a385c70f039d1b3e38581ce80171b3c00546cb8d96002a362c6c50015)) (q (ReplayFast.packedGroup 6 0x4c3e9948457007e034c6cf819d0bc24c3c876537d807e34d41034e0b889a196c70547cf8f9e113422b937d1a03007c00880d08f9f00fc99482cd1a6a1f3c103871f0dde034c0ce90ed028e37340b98d01272b01049c9c08326ff005c06847cf9a6a00fc0fd8d7304220e041c190fd040e1c7c3778145033a380416584df09ae1f3c99ec04126793806008801f019d34d669a8d729bd70e9c87a858e99cb067406946d785aa34fc6b98e01047603fc6c9803f05aa0b3c99482070e3e1c7437786d70fc637ac68c939319ca11346cf4ce59ae600fc07f823b040e1c7c36b8deb0dde339287ec11526fd339601f81fb07020e0c672939705964e5408a90fca72f17b46d8539580820e041c182cb1a0f007c06a4ce5863a35cc108838306fe341c686865b19c94e4e99484570222340408d85e1028618142fd932907060dfc194832f08c631029b9c2d11b614d96130838306fe197c1a351e18a0e4dca700c2cd1b1d37ae029817300f534d611d8d8e94ff0c8c1978a7e99f336c42258d9e99cb098c40947cf84c61552167c1fb265235cc11f8d93007e1f3c16e93650bba0b3c38c871d0fc634d467283c31a02343467c8d498896181269acd2b1a6a352468f4ce58a6a35cc108826519c935262258ced8c861812672c11101111f3e6c987cf1a1e338667083c319c9338602083bd1c0235223e7cd93007e0e546b98519047e4ca40f687190e2e1c7c38e86ef0ee21f8c676845721de0f0c1de8ce10f9e34046f5911d808238060888d2780be020a691c5dd0c091f3e3d0811b0bc243b40a187d3073610c4302860703ba056c1e8866509521f3c32191e102f533863d08d7303da34ac6708d230236178402f87d3073610c423283d1076a10346934ced9ae614d40fd821107020e0c6768d350bda0f0c1658ce1002200641688265010d33b601f8d73047e1c6438f86ef1c024c5c9948381070636246c5811b089a17b40a283c3059606746768011003e04440674e01807e35cc11f871903f64ca4700937d1c16004400c82d1223a0f0c680511d8a6a35cc108811104ca0212700c71f0dde35cc28c853507020e0c08d844d028a0f0c0ce8e010596004400f80cf27220b4488e53918222343288ec019002235cc1088265010e33c2700c5dd0bda0e546b981ed0e2e1e843e984310ac615942428e17223a38029c7c40d08414e361498204a717121c1ed5389a212163a9c3c28f1afd4d5e98f8204a68301749444d998bd645ba6b9cd7326ae364c1c183850fba09649a08d99270b0efc6785383837203529c0c65b0a9d4dfe08d937d87020e0c99482cb0bda382a9bdc63d0c094de62b593778a0e17642cf5375877e36629b9c5d90a9d4dc622d916ea6df0ca41978bb6a6db13742cd536b8f361eca9abd3571ae54da6269936789ba167a9b2c3810706048c165536382224a229b0d0db02ed4d7e2b59126a6bb1f8c302535b89ba168a67ccd0d0c8633e29acc5eb024a117c8b75357a6ae36a2060c08f01814d5e6c9934126ab0ef46cc53538ee61c8438c5351a5f62a6a9a7cabf26974d2c628534d89ba0f929a5c321065231f29a4c11b0bc20e6a9a3c503040d4d1626180eb039d4d0e4e583231399439608c90e4a6830e0c1c2933f8a6201a411b511d8ad64472868c4ff04124424868533d81064cee00b80cea67344b40d5533781221c7c36d80c4a66b1034090533388da4cc602f83b8a65f025c2b283daa64b06749924c018e3a1f8c3004a8198020ca4540531982e64c62996c37115ed4cae2f5861ea6530e041c19327825e17dc16553258cfe0dca991c7e10b194c86100931f8db2030298ecc990652310a98dc7e50b9d4c661c0838506fe2a7c540827114dd4c5e1c0838526154c565ea832117854c4e1c0838524794c462f1811926220afc3a2873f0dde1fcc0a1832f0c094c4619183212621455e2f1811926260afc3a2873f0dde1fcc8ab8142a6270c94193931182864c3e8d08604a61b023c06246d98db21c6a8d4d1a925514c2e04e8282a1cb050c8728718a61300ec0a19307a1ca081a982c46d22e14c0e23693018a4a0ee297fc20925fb181497dc7e30e394be62f18604a5ef17ac8bd52f587060e14979c05d045d4bc62d685cca5df0de433387d4a5db1d243ae52eb8d86482e0f3920aa5d3489c10252e783ee07d415745f58a9a176a2f8c5f50be11a2e333868aa5cb00ec10052e3816e077c0d652e18b5a173a96fc56d0b354936075924ca5bb1ac42ed52db8c46056c23546d58daa081a96cc1990cf6126a0c0d1db071902c6058818103594b5e0c192d58cce0d3a969c63706354aa6313815d06050d161a29122a54f09c491f439186fe03c49548391055a448c1b5833f254d4b0e0ad862308d14b063a58752872303c4954809d25864af41bf839106d60d8419992c0a5a3160c52c52cfa0260efc80352cd848e3e02965c34122454b267308ff904963dd2963c64d0d46171a962d0c700520b1418b52c386c248b2960c28909ba08d400680d48e0b1fac3825117813a07dc88b52bf813a035295ec33f22454aa61bf92a9067e0e4295dc32902b24ae63128302a56f3ba41498f80a56b3b741498f74a56714f447152b18a6e2ea2957c16708f1415e7c29057205d2ef60ac815b17794276782882720da0fec84e4129825a04a40ed52ad8b0e160c5ff52a981e2) (ReplayFast.packedGroup 6 0x142432d9184a74b148429186b6a7471894180539f84c6142c1355399813a0264866539789c213642a7539180ce0ed29c5c1d103754e1e2b3850709dd4df629483b6a6e7018c0ed5371844e0c62966c24d25994d9622884571ec54d6e12d8088a60f097c89a52e99ae608f467852af81e6076a448c1e502ed223e447889109dd27160f081e703ca271293dc7c70f4948462d580e10eca1d8c373879d0fd6484408452638b7213ba929c5850d761732925c0e10b56102a6e5c03f1b95492604e8288a28b1ab434a50e78bc60afa045c1b901151f3e01d90e7040d1abe24386af0f9d1f460f587c1228a1f428d4d1a908cd48a60dc920ca3ff433411b51efa5f6081a8e9c03b0285450e27284d70b4544de04e82868a3b11141f5851ca1cb053c0694e5d8eea0bf270bc56d0511380e93d84089bfb01740434deb89f200dc1044dd78c8a1f5e40187d69ba7178c3034dcf8662438209fc6f1027d1b36366876e9b9b134c9ad4dc78232050a13bc3ef074d03a613b877281cb039407486c49b8b200c3264dc18fee1a1a6dfc03f25d20e9a6dec3f9074d36ee0a18db9a342181a6dac2e30d29362e11484ee9b1303ac9254d819ab20e326aec6c3071535668e987629aa7049421d4d4d874244da6a2c56b07c1350e02f83b49a7712cc05b81df0d7648a49314d2b8c46056c360832f071a1d8437b87b1100605ec68fc46b1a3b0f043264d0f8ac233d627e8dea99c349249294cdf83ea07cc1324cdd80d247ba655c1190bc6050c8a182c0977f04a49b847cf81220fcc9c546ed851a3972357c4cf086118161a9915e8aff19bc24b451d890e32aa28dc56d0b45127e2b6859e876315ac1f2439b8aee0f9a1bac18f093d0bf6048856105f909ee2b1829104f50d2e20e83b685fb0fd41d8421d8c0a08741cd42bd8f5209de3788142843b119431e8482843318e4957421789aa134c20683b702d7005c1f240939b26085c6b182cf01260bc4282803f02d6141401f8443043a1c7c3b883a70432354c6a283eb2736353210cc03f043a1c7c377931707020dfc10c8277033a1f3a13bc443028a046c22d8dbc843b14149be42198232141401f84431ae61c5c38f873f0f421bbc3b88145074e087417a823b04320afa10ec44308b637346e784a9273908662f281191ae6087415e86af03aa0e0c22d849b1c0636242548271177d05ae6b98d1d1a1e347c08c82f50476081c38b873f057e179422d8d2a812734646b18d930a0a00fc10b8443059e35cc0498d3f02d636fc13b8dc126ca33d411e82070e3e1dc41d383eb26f236ea0b5c2e31b6204646b985e30dda08fc11e8da926ca33c2049d317063a141401f8395088635cc0f6837505c6024c6a18cdd1a7635646ae828f0ac6178c1048ce10e2e1c743e987e30a3a146c30386050d021a0c058c7d5012b1ffc326409385c64c5c282803f072a110c6b981ed06ea360408c82fd1b16337c70b828f04121c5c38f86ef0ee205140a183a7033a07741fb821900a605ac3628093012a47fc05842fd9b5a4c5c282803f1ae60bf49c3820885fb178c08c839503da1c5c38f871d0e7e1bbc3b887e3085e0e9c303857f0fa614641a582fc9b03141401f84431ae607b46c08dc51b8e0a3c3e0871f0ee20e9c1fb8dbe9a8b354c1fb8d58842f085c6c947258a06178c10382bf0e7e1c5a10ecd450e2e081c26484c5057e1c9410e4d458dca1cfc6eb46ed8076140c3768206842f358c16782171a31343692286cf0eb933f68f38206842f085c69f84531b4530e60f09262842f085c9cc46ed87020dfc38f871d0dde1f8c0a293250c0d0bf62f182bf0582181c30282f505fa48fc341864d10061d4a10bc2171b1909de1e183bd19ea44746dc42178dda141401f83951ae607b469f8119042e08fc28c90e5040e1c5c38f871d0e7e1bbc3b887e3028a0e9c1e1819d03ba08642f186070c0a1f4c16084b30d72158c40e42199a1a4e4499e42179a7e085c3768db0842f0464282803f072a35cc0f68381070a178c1a587c1040e30e410b82190426302c13a82770e250d2e2f181190e2e1c7c38e873f0dde1dc43f182bf058210bc0a183a70c0e181417a82fd0696077425986b9035a193440187028ddb33f43768d431ae630e417a82e31a891bb6282803f1ae60e041bf8dfd1b6a046461c82f505c6374c3498373033a05146e786ed07d61dbc1d34c3987020e0c1c28c39180a09c45dd4db58a0a00fc6b982e31b6a36fc11d83eb26e6081a6fec505007e0a3c9cb4dcb874e1dcc390820899fb4e7c282803f1b76353408c93071bfa0a3c104871f0dde0b8c0a281431b9606740b98cfd02224cf2983c505007e35cc1c0837f0d260dcc171819d260e372a9cfd39f273636b2983c14504764c1a9cdc69327354e7608e939ca743141401f8208a73f0a3c282803f04121c7c3b883a707ee368a9cec5e508614d169a287d8a73714342b585a2a7334c5c6bf539784120fb49b9c71f0ee20e9a987c6c10c920e343b3880aa1fb1b041c64e0b87ee1ff26f2c4d509ca187a6ebc21d1a6b133415f47cf8c360dca167c2cf05a6358a300c7f30c011b5e2ec85a0859f0b3c282850305ae3792167cd9305aa0b3c36b8d191a7e36a43e7863d261e375c9b98d349baf4ca470590fd007e0e041c182070e3e1bbc0a18145033a380499e82cb0bda34340b9865f1bad))) (q (q (ReplayFast.packedGroup 6 0xcfc2aa480d865e2032a69c32f297542fe85f868aa9a3005c1db54cf827612bca1154cd8b6e528a63cc4ab18f1532e02d8168a993315ca258c4ea6c31ae40ee813b0bfe4d82a63c3332245485e0ee9216926f22141948936a98b1ac498390f302ce4df4a488478878f0eac0ad921b0f321bdc3bf87b102ea0f1c2268466a98714842a954c180360edaa5fc6ad0baa1a52a5ec1f503e6098a910c0b728b9347e26f84e50b8520360ad862303ca1b0440692210ec21ec44018d1ea94f130c9118669294d508e0ee9423071952ee09d81e509622034a11c7610eca1bdc3839422a6c305643129360a9730eac23354b7862e0c540b18232a937526c023807f022552d627385c2a96714dc32654b18ace1672a57d36b239d52b630d9144a95707d40fc8314a95315c489b5423a84605daa53c7bb103d5296290854ea947159c2cf52638b7a498aa50c48117f551ee0f1947aa93f1ae42ff8648a7f30c7419793f8a93b005401180d4a9371ad4a4cc11f02a1525e0cc8372812b0254a2c5487866a0884a435495808e0542a49c221067a09aaa43c2c706294dbe3588343290d4c569b79314a92307e41d085f709dd523e43e887f09dd52361638316a9171e748e7548989022fbaa43c60d0cc13e667cc83bf1f21025631187ad01294f5e29b93d68c9f07dc0fa93c88c97193c34c864aa10f3a3c84383c320c5521633394838bfe1a22927c0a1050d1e5e9118797249d48c6075815d246152060ad9220a7e71d44386434d8cce0d32061c62527e6030a918c3ab0c4e48c2a3fd3eb276a099a200c4ad07461002a3ec05d010506be09d81aea7c70d0c9f1547b80ea44129b0d3610c9151e605c80b5161151de3738756a8eb007c00c80fca8e70b0c879547182ce0c6aa37c15d08d14f6e9ed922ca8db01b4133546b8b8e4f2c327546986da1682a33cc51162e512c62c546597e22f8ca258b02a46348c4205546389420f3c83654618d324f62a2fc32f0642317a882c15b28b244140bd50db874611ec5a3475b8d7e14dc2e3875b23811ece0ac832921b6030a3cdc1590756189c23587b30f6e1e6c37e91cf038205eaa2ec3a3095e3c02a2dc221066a0992a2cc15b28a14e8e0ac93a2a8af04ec4485455893a125c0c9916ea8a70e8c2578400a8a30eac311846aa89f05640bb51c783ba471c0bb544d875646a2a25c3a3095e04ec7a853cd8d7e4f32a16d42d0de551260e4840a91c714dc4714f8b87860f047c554479d5a076a36ac6d500f5511601f83a6a887047c0b4435b86b6076aa20c62506521932a1fc12b03b5437e312815921bd436e86d817aa09f413c77c8eef07da3bcaa1ecbad065e29a2a1dc51f072d50e61f687fca86f0efc837543582f6436c3244ed582ce0c62769ce1f1da60f0476a48e38d7e238aa19c03f040d50c600c80828eb71d6c3f7542f8bfe193a9e6c5372799424e755907f077e424a991d3230e3550b63a48302a857078440654298f761d7aa13c129087d43c601b80c10db208120d8d0f107b506be0d781bd0361509630a865f0a2505f632788090df605e60be81bf02f1508e0e281aaa84302dc5a1541f88ae372aa0ec3b701f20ab2a0dd40100d217049be541999720cbc55e5417832242f2a0ac35305e1504e3609220a8230cc4557406580ca08d2a07ca6316e20c845af540d82a20bc2562cad307562b12910c1e52441502626a84d328114fd604d93f4a817027c0685409883a170aa03ccad0b0a32c2a02c58518fd500e0cc835ea80301a411953ed80ca4fb29ffc5850b0e2e0286ec62521ba4a8a9edc0f527b54aee36081e525754f7e19f85569d5b074c9ef82ac9d2f3a5c75683bd1d194ff6033847507714fee03a8ea89ed33d4c9b28f68a7f3448c5e953f78b22076a99dc00d26754fd60db80cca7e74bbc3ff53f1801a4fa29f7c68517c94fb61838234a7d7104c03483b6a7d3026c0db80d4a77f11ec1d95243801e4efa727d2430f31031e0638e4ea5db0eac8e0846b0f5a1df295dd2bb25da0e329f3cbf1065e2f3a9f2c32314d54f8e35886150a9619829f0c02f1c894f7e1ab80a524594f761ab82889b8b0e346e28760a7b7027415653d9875611aa889c40f0242444a9ebc53d16953e6e7cd93d583ae044a834c3c1078641a29e9c12908814abe11083189f37135426986b5277a044c95780f10b85031e1df8f9a818718943264001818e000406153d180be459a9e7cb4f0b062d0a058c62501614f3631285c70c9a4f2e40187e8a79303c415653c78cbe155a9e2cb4b0a6e2d329e1c2a70b854f0604e80d0a72704449c953bf802e020a9dec1d30225444e2e1911307c94eee088804101a14ee65a58b7d0b122e9a9dbc40f224d4ed602f83b6818b178c08c82c08013051400480c4a767046487353b1854e0a1221bc1d3086d33b627a8ceca35305748d44d0f87da343a95bd2b720554a8e0f192a2a4131b0c904520f83ce483a875d2f521d54e1e29093869b9714146e5538d806e4e329d7c03b040d09de01c82769b7b00e46de532d86da4cb2927c0eb249d488e0c39222a753079c92051c583c647129d3c29127514dc612c93a6a60f058c9b8530588ba4c12412c1e124891f061ca882483d707ac3e05119864e189488c52f7808a4c1a22fc45f25ed4eb628284531b954eae1de8e7ea753023c13cc56304f145a602f9168a74f) (ReplayFast.packedGroup 6 0x91c7284fa589fa13dc7d2546b89f213fc282907ea8cf14ac1195465a05e115c7a0545f88ba53ea89cd1390a061414805505da8be115c226905ca8bf414422790489c7f517c7198e37089638faa2fd45f08ae1134751545f9d1a113c7425453889a3e7aa25d1651cda512c7215165a8a645947b65453849608f47dd544d9cda09247214f39a89a460228ecf391e7a3cd428e8f3aa89b113c22b90029a0f0044683544b849608fc72854278bc2181a9f2cf8d1e4a113c7ca53cd9cde4c86721828f1ca94b3e30985548b87170c2eb92ce99af3944721823b1cc1170e2e192cf00e2335c2ab52cfa3ce104c9be83712549170e2ea807123fa159c1b39249083a170c8f351fd8a42141c2a951e7a38e39b473283bd1cc5471e96783c107863ffa2e1c52927d64f242e150718c32183c8c15039868e0b34a384e4d8a7a14ec65c4e1f9c3e0a3c70d4a9586462a52376ce2b0dda3932819c2a729c5105e20b820e9e0b0a4c8f34e758bee542236cc08f051a4c82100c6d9040136d601d8e3298bf13fc1034c5d89fa44f2038c41f00e1310e7f78ff1077e398261fd009202a0efc737407180e21ab4621837100e252b462f85c10b7e193c2dd92bd00e2120c62e86190c1e531478780e5073e52745628c3f19c23fec95a88f69ab33e047e7828f2055317e0388c5f19af184c8a24cc99f8a0a3c7bb4c839ef20a3c7e34c5f98ba53dc03894ad09062b1461f82d721e6537a62ec6ad00e21a52621c6130d2930fe35694dc962f4c545374ac58d5a36d2552c6c31ab2477a548c1f3041600a2547c329187d290698a93e514f5251609d8aba8eab251458b4739a3fa09c43aa87391b1126e6094843a928b0cbc54749378026008406a48818a6e173a352c6b5284d0396072894480e3159ca8e85b7052e0dc40384297841a167a0a5c6c3071901c6a8e85b70b8201c4078811300fa01b42b3859f0a0e516c30c93e309b2135c278864f257a15ec11c80ff0d6a169c1b3829720e20a9c12a82f12936052c23d90bd02d246347828ce10d4a4d3c3c88c7b18e61d6c63b479186460cbc54947259dd2190c77646a59dba3f0c8788f74852f16dc2e080f1022601b42d393c904ca048418e944719c2054ca8b8c7d18f64f3461e40e591020cbc49b4071aa3a16dc2b3859f022254742db85c10ace449c07885bf257a15ec11c86b50d5a169c27884d7041a4f8c30c850728fe516c1368267063a084403882cd05c211ec23184230252110424e93e90056039414b86a520723112352c537279a51ac73a8f3f1f020bfe08c8724852f320c621944d192103960728c3b07121d843b1874b0fd6293466b92a918bd039652086c121fa1d843b187b10fd6173456292bb25863172038c567224e02b42bd86ad0b4e535c1b386a502a6074424e89b901ca01c417f8b25156204e48e340718f2230ec1c487610dee0a5c038817a937326e417f8c71164926e60de83890ec61fac4dc8c711676293636185cc937306f41c487630fd61b042e689b9154a060c52549b9a576532458a46a5a9ae02b435a85a729d2076c06a817f0056039607282ff164a2ac4a7a8c7c85ff0bfc5488aae85ff512c29b945f11c6401c79f8457188103961bb879118760e243b087650ebe1d8c37b874b0e621fac072829795aa481c52640e5a8ca519c14a829702b20bfc18181ef040e05dc08c86990d4a1c5c2e681cf199226e4072479194821b0487e87650ec61e443f585cd20662af45259453159940ce95d9033162944968928f3aaa3b1754a04551b8a0e167aa8cc1e502e9545ea8b8b33240e32e2a8bc6c114820e343b087630dee1fac0bd85cd157950262b394090b3d3c361df8f0ca4cb07749324a91a79a2a42a25cc7b1646512c64555158fd61722a89c6c30b91544635894ff8c261982a46d1c923b9362e19a94ab02ce3b54a468d8aa1e30a348784a4183ca078452593cd14812c5e58b8321149941c6a7f82ca987707940f08a4c954f2a9c1908c3a928b251444b4f058ade103c1f048279e0a427441383fd07f241c28f5c6bd244647ac345550f8106099aa86c057043d478e25891e2a17f42fc91f550b80ea38e263ccc7918fd277e0f281dd13bd2a161978a84a9bf09b4132805d29bd51f61368265008251f2a84c12f087d50ee31283231b894d0e02b943a943701040414a1794364d0c1978329142d286e51189d50642286aa83c0130042033aa82c2c70bf1531619a94c4951f29141918a4092eb2a7c1918a8e910324dc1918880928b25d41908944aa070fe478855018a1a166aa7fc6b5287f049ca1f5417832a505aa7ec25b04a20c62a7dc12502a151ae29b945f8d7e51aa6e2c6c11b892a6654c8323155d4c76a2f931ca9f34c1c96254f78a125292a78c529076546a626994f0a073324ca268c8495a742841f5907e958b2b4c56291a9153140cea6481592576471c09d8c8a9ceb14dc81c9033077e39d2a7ad44b191953ce35a86ad274a5294a78c4d50b8531c60c2818318e152d627094b4a9bf1ad435694dea9df15bc1f254eda0fa42bc1de9090a9d714dc752908da11a0efc83c54e98d6a539e04d809903b5511e35a82a70552511aa72c063076d512631183ab289211aaa71c571050d538605281daa9bf45cc11b54dd85d61a52a6dc1b301a953662b79126a9af011c06a801f02a14d861949360a9ab)) (q (ReplayFast.packedGroup 6 0x694ac6927b096d563e0d284b6ab1b12fc260811b0859562e1eb95898eea1f12ac3c5e5057d0f6e2b083daab070e0c31786b69b9f078c0398dce9fb71b0c92c439b81520e6a723c0691c8d3f662a3854109dd3e6631686609f17004c01080d09e1742d411b4e579fb23f6c1e08e569c973c5c78583bd1e0139167228f8b1f31391e29883b69c8b392c72283bd1c8d3d962db8f65234a448c199833f06da0d846e6957f1c2e561a86cc5b721b25356ac182aea7ef137426a8554a403488c90092e2a5ff140c97f4f65a9aa134c26a85492b113d869fb90d89eab3d947aa83eb1ec1562689185b706660d84abf82892b0f0abc86680f9046955fe00b80f5046a43622f7c5f30bde1adaa6ad1230cbe0dfcabf93a529a93e362238f8c9f3b112c7ce557f8b6e448cabf865f2af2436407a958586b24a3aac1c0f5051156068b3852529ca01a486c557f855e433403082570a4e55e419d8234a367197c8d9557d8bd2179c35b557b84aa0222abcc257230955de338835ea3e3079c8f85575829205348ca51b581d646d2a59c623296555ce44086a30c9955c6283854eaadf18ac31484eeaadb1b0c1ec914925c1499e1c681c90ec21bdc948519b83ce0c8493392a28c17466c314860b0cc106060f38180a363079c07086c30b5646c20c0c181021155ae0ad86230d820e343b086f70f62200c44892c3089e1922948c1e32521514e8e1814aa4b316b406f9258a837514ca0d824904863db2ab4c56b07d1559e2d59204aacb0ecca7895638a5a1adaab0d3a50a9d557eaa48556aabb0efc805555b9fee3fec3428ffcaab3337415985c129e142ae22284512155555e9738029232a017415955558026006c042555383ce5492aa8c1e7071d1cce0f386c324220e3a151c5ad05461ccc440554f8b5a173439982a291031afc44050a989461094854554d8b561afc29b85cf0fd21fbc3d8954c9eaf3d5c844845320c955363ce9448aa9717ac21c554984c6149c2a7554789be153aa60c4e329811d6e2d5875aa3ef47dc085554589be5392aa1d529200a40a422b8f3caa83114c801536d89a64db2a29cff928a63dd27b3c4a30bfe3d9aa9fd005078639aaa9ecb950a6e2e4aa9dcd9326ab4d546d45539a00a40742268f3caa6f15cc1f055358b56173aa99c6ad0bb554c67f78ff707ee3fea94dc5470a8244a20dec2710d8616b40de82a10382071c94d41bd8e6a44ac3a8875d06a206f48ee524d9b124934a97c79d0e75549e2a185492251481636192050715051e282844d02364c220a0c14700060502246c257278d10261e785ab0d76160c25386650b8e1fbc3c0879d091a071c20450318236046481854ad8a424e023e8c2a70fa1521e29d85caa8033ba41468fce9f3715c47cd4fa58a0a3e9262ec57b18b9277e0f189dea76f18cca4353a386524e8a90dc5af24354e3627f938ca3fb19bc8f94ed58c723b52701c531280118662b793b68b87130c701415582b20552278c32b179501c68fe80710d5a13c429086190d2913c627895110b860db40388111083a4724a9392cf9ff23fc41de8fee8c331864967541b9f7608ec7c0452b8a56506a8fec07123fa52b427895110b860db4088841d2a4d54b67268b78aa4f4aac7a394ef19c1544e209937ca9bf1a4c17851fd8ba647f2a56c5c309e23fe47f7841d23920ef47f85453847e3ecaa23c32b065a2b3a85ccffb1fde0fec76e4f479e8e511c85c8c7ca88f0cb41988aa8a1730cac55f44f1883e13c282cc0110032021a562d0591c8242e41468eea89e313c45625409849e1ca43b053ed935226c421289a0a763004c00d8086a393017c9be518183ca4722278c4f10c32528a278c5c300e213c4892c0452a55442e10988e29e5705ec8e183888fa30174a3344f189e25022352cfc7077a3f3a278c6a501e20b84166837106ce01c42e192ab2a26159c33f859f09e252b491685c10b7e0a642b386ad0d624fb402e93b12216021c00780110056066c1d8848519c21f44a9383a70f8f12d435ac7c70ed91a96078829905c20b34a89856708861ad42cf84d729be1a94a56952908e2511ca934491814e12440cd46b585c23ce2352c6b508e21a9424881da9e4f3c9ca298f2a9e4f112c22b8f269e733ce48929180aa57143c06b47d19f8a400476f8f350fa2402aa94d5291e86114479a552988aa114c80555279dce40a47e68f3d20321f4614687d0aa2704442e154e9a04a40441de90049ee33dc477c45c3883e170aa11c52b046147268e4814aa78753a40a54f9b8a564f0a122ce611ff209147d945c38b8601c420e8f9b022603bc9be94c323cd3dc67b882911d812d6e52c8b6706422d6a7ebc13b28453e265a08a4f065e2d3277ccf891df20a347eb4e41a0b20a3c85c4e1f9c3e0a441498e40a7d714ac9f591e6a3934724a895525a9d24772a91cff92a433fbc1e18e60aa3f46a4a51551d80f205eaa8bc451074d38a67118e259c4a0ef4714509587860efc84a55098a7a14ec6684d2b83ca34aaa7ac52b2836479aa74d1c9149946668cc83b09d4711442228ea2a9bf1ad4a6ec12922dd532675f8f21034a3dfaa62cf3f1fd21fb481254ad9d7e3ddc7b98f211f0a1fb47bf549ba00e0fe48124ecd9d8a08f47664f4b80ae1c4a70ece1d047e38a275dcec5048a3aea7a3ca5916fe0cbc5b34f459e8a3d2c2258f46a8ff) (q (ReplayFast.packedGroup 6 0x26b2479c57b1c8123ae47d80eb11d5229e453841f11e61364273859f23ad23ce453896709b2139c1ce841f022225cc479859f0b0e30fa4a6c3a32009229e013801d004600544b29625073e3382442d08f077a41ea42cd63910b222144b5839112d2229c4bc964f12e61aecb26894d12ce12cc2c19203217e25bc13795bcac9b25ac42c8885072225e4b2789732c7225a44538027003a008c00a839f07424864b26896eac9f107c42c564da40625924b5c85907222214453963912d20e741cf8efd12ce25bc1e784a912d5221601184e7110a0d9414451d7873e209c4b3488590b20e441cf83a123b21ab41ba896f23ae25cc47984d909ce01c44bc859d1109592e84783bd21593b360668ac49d773aec1258eccac93086449c5647873e209ab22c2df1589590e428821910c9590618486b6ac7b160c2c288f6910b161480d9021090e409a42cc88510b156f61cf83a12502125c0e986ad21993c4635f85391b9d3bf61cf83a10afd38a626c84e70b452216b1c95bc90b32164b1c896912ce58f444288a72c6e25bc1e796252c8225b61ce839f104e3c2477e85d9077a3c42442c96710b200740118015073a0e7c0ce80b7019e209c2ec8885010601d4714496ba0da42141d183ab12d611ec4b65641817223cab1fc14f08c558f6b1c8420ac77121c74f56398b820e741cf80fb083141ce1d0904b20b6112c8304f6387423d8c839844f1ea13d8e1ce83a11ec60ef4844844d1eb13d8e852844d1ec5518e1ce839f0b6a106271bc877003a0054421808300ea38dca318e87089a38e2a31c449088a38ca71bc3a11c6e3a742298e849eaf0e847ab83a32c72518c4c9899109421094839546387460e7c1d59463134d58e61ce83a120ce41942248f4c9eaf0e741d0898512fa260421283ab1ead58de0c79280ac670e8cb195635895a12844db5633873a58c683c8e872c5f0f04833562d873a479ab15c4d909ce0e7cb08897eac53008c00a9627883e0342865c0fb21955896011801501a1588e16195c8ac4352fc2ed561f89a6137c2a095c4ac3b18bc18a919d296d17ce2f98438ac370cc41968ab2a8e70cdca39537da4ea4df415956198d6e123cb0a5617881a0ec2b0ac5ef087d584e161831aac23167c413560f8d223732727ce4f243537de1fc83ef1bed159e2b385690d6d58362b3856d23b151aeac286b69f4b09fc2dd91d89f2717ac21f4f91a8d63e947c984f31f2149be93a8120955b1f0401c926e814315b405040ed81e603b41f24aa395462ab2050ce17050a0284159560ba2a60502b04c0f10565581e041804504c91f9e2b692488b931f9c2e45605ac0a279403c89c8ac0b01dc03a8a4ea8e318e4a385603a05e3bb41488fd2ac03144406b55ff881a391aafec39b236e0f8aafdc4df09ae153aafcc2350fba018486655f7881a0edaafac221056547de0f380b523ed476e8ed8104a48f077c05b9246abe70c849e1525d86424972af8c5070bb2166a3e9c4511b79086e39f81ed0bc604643e986c50436439aaf7c4df09ae1552165c5f1059530e605e8c38abdb161c80d55eb8a1e09b21aac35505952b562c38a4c82174c7456a4105820a070408555e98d7e1d843b188030fd655ca960c37b02b21c3a93cc6bd030a12ac61c524b83ce038493c924a8f4f0fb43d3529da3be060c94e47358e621cd21a7c69d069d2a8e55192bd14b92a8e55189d106d6292453a80b501a608e44e88089251b01dc7104aa3a98e2a8c1b68ad095474af453a9123063a2a5c52e92cb06c20e445678aa3150e1894109866704e24a340e381c906a24b0418155e78506579605094e0a51b09c4333829d0e6e1cd43a58751251a0c0aa3fc3331da9417611d823d1cc13ecea3f8fb29e8b41747a252b384264acaaf1ce75043125964b389650051222644488870051578629c824eabbf43cc24155ddab9e209aac3c11d2b0d576e2b583e6aad70794ab555d98a8a152c2775443a886076aaebc4e909b6168a58bc4e309b6153a520ca41162d57560fb8ac511e950461969410aba72b541958c98aba3161c2c48cd2a55b4ab45fd858919b5154626e84d50aa1573e27384d90b35573626e84d50a9d572e1c285b70d6d57263178316ab8f0b1418955c5a306176aae1c4ff27124e32ae0c32114f129061c38a40a3ab196c8ea52318b5e48c22c9c5630b25012e025913483df07bc04786c49e9707b47a551ef8a0647bca1355bf813a4e0e02393828863046c22785e1086156f67b28420ab77380c07d8e46ab731a1c34f85c8ab6f128c41455b581be1c423d7c7bb0f5d4b9616b90f2832f14941d94193832e064a91cc689247243f28acd2e5007604648ac55b38a1a168aad8c525266156be95e8ae0ab5b142430f55a3873e1434ad14193832600a286ec32921b953ee02194faa433066490c55ab8ce619dc27755a9814e0f9a65fc4c3097e11ec65f55a78f9212daad2c5690ad6125aad1c56b09dd5676696959d1a4a338c26f9332ab43130c25f80970aca0e623efc5612b2a1f7c2c55589ab2a5624acb559f80320542ac9c4c3097e564aacecd2d1a224c14692559b88ae0502acbc4bf2b2d566625f84c10bc210aa93dc4bf09821784223959924f610aaaccc4bf0d0a111c25a5197897e130422585e1232e1ff2acbc6850969465e8cb842aab2b130c25f856107a9564e04883d6ab23) (ReplayFast.packedGroup 6 0x61c4c7920110c10dbe43483d1035226ac25088af06de23f44dd88a7131e1b041e789c3083e21840709236938723f426c84e7073e26842cf95ec935726ac0d48371115d26ee0118015083a106c068962a93570dc44d549b381064e5cb1949ab90d206a4013801502a2269c1e788ad083a38da4d3c39f074241b484c844d1ebd268e360832f1fad039645381e107a21b040c3839d07420864072838d0eca1c1c3c081ab244604ec445499b8d7e0e741d0896f0fb224ae31186252c922602481c5ab294d21a64348985120624ac4d881a9133e0f441cf9397074614dc837898987e241e2495c9b10352267c1e89397074614dc83f490390d21364273859e90d306a44cf8023002a240c20f886901a2261405c83a31dbd22ee212946e90e316ac2d7892887a326241e8841f07a2106c4cd81a9134621c4b1b8897136521c60d489a310e2008c00a88bb019e48821e8c1a9134613ac26c9397134e187c4e183d1136658dc45d84b1004e00541ce94ed02a23d8a1e8c1a913460f44495899a934f3bf44d983d113363bf44d981a9134624ae4c48897873e12841e783a320d921967438e93077a3a921e8d3970352268c00e8015083a262425083a5810658ca0d4c3a51dfa06a44d984bf112e219443881e307a22164453892b06fa037c23d89ab00ea056c08486df0d9e06141b788ba87a306a444b886510e2078c1e8899b2c7224ac20d89bb23ba01d44b6c7650dce0f621e8c1a910ca21c444b83a51dfa26cc00e8015073a0e7c23d89ab010601d41d583d11d1d2246038960890cb06a41d28efd13660e741cf841f083a11ec9cb8989133626ac1e783ab20c60eb4842811107f23c221d7c07510a106a60d483a51dfa13ac00e84d909ce138400a839f08f6269c44783af083e106c4328083132201d44c083cf1d323a0c1fc962912d90ebe27384e103520e9426c84eb08f6223c77e89a713524e5c29b83af003a00541cf8083083a04444c08991079e426ca81906e875f0e9423d93971dfa269c1cf83af083a26044c883cf075a50dc74d43af873e21941d780751d3521de1e0846a81e70e741cf80f2835322446eb887703521eb43ca83a51dfa224c013801d0046138400a839d073e22242548ad3107e033c05b882723c2392a569c41f083a225444585ab289106a61d28efd1126061430d8027003a008c00a83a10dfe118c0998889095206a40f08e38835313ac26c84e709c206a4569948e91230e940ad88911c72347619794129123188c1d288910de61bec3d6880925b6421c85086c11a3922461d2861b02b60e8484390a1112204cc23150a19c720e92843c32f1c7124461bc837d122138e61b688a69baf0e941d0861b2c7d2b4e013801d0046005405e888892cb0ef479a48b7873a0e843118964910b3f0c7ba828f1ff5210e7e18f75051a3b72406c0f12be9121e10891b4874b20349a283a5272e11ec24388bb116e14dc45b839f2b9e22ac2c18ad32159121e9cb884309ce0e84b1b814f08c6121c1b285fb2a02593c44284271bae160c71c907f20f614dc25389b29c730e7471c964a9baf26244c0896f0a6e188c6eb4e39873e129c1f589b30a6e4282442d637073a26c44c384a7120e162444290ac90871aec35c89ba906f1b7c081448786ee10a61b588a6884f130425f89a687a714dc86e43d1873a0e8474984871d210ebe27584d909ce13841ce83a1111e26ac43289a9134e01d429b963b29d50eb61ce839f210d0e961ce839f08360e9420f884310be58dc23d886910ba0eb443243a5883613ac013801d09b2008c27384e1002a0e741cf83a510ee222c23d9637111e224c44483ad87560f3c2539084874b03fc20d801d072600541ce839f0742020c23d9105115a264441b9637029e01d44be8993094e3a6474e8e931c723a1c1e983d10852109c1d683af007a0e943895105873a0e7c03a95dd075644147408e8f1d260fac4c455dd88f60e7c4589637134e26041e784a71d31441603a81e3220a0c7419792fca68b203400e8015073a0e7c1d0889b138622fcb1b814f136e118c2fd847b135a4d144df841b083e267443a8083131a0eac03a83cf1d1d4d1631186bf0a6e191440488070f6a1faca2c899d2c724b84497480d833a2034b2d898ca54f0e7caee480dacba11ec013801d004600544c48889130223dc35c81dd0982056c311880d10b2229c48c837d06c225443338183254e4d143a8897d103e106c4b78986acbb0674b2dc4d909ce0e7c2d1949da93a209ab2cc39d074224ec10c8990ac870e741d0964292cb18944b24921873a0e8448682191241595e1ce83a111ae086446353458b5e4d12b2ac5ab2a49594e2a682689fe73fbc7f983ed1ff503ce0798418aca31af40c0564f8cce19944ac564d8756486ab12c6c30b9d4ce699c9550ab7b009c00e8023002a2222ac3c5ad132d451e1e79146aa1b08f472f543392ae48644d353898cca1af434452fda246229a410c31d23ae20826a4c50528651fee28085e32b0e1d1c3fd8d48a40750cc22592fca3af18bc18a474185ea1d04ac349698dca25a23a0c7410f1a25a217ec78505f910ce26084bf086536fe2828dbea2d700c427f93890409390603891d892f3235c1d588d28b1f15841f6858e92e71414102496f8b5a16ac48c963912f925ae8b588ce92d3147ca864967817204124b2c9490432))))) (q (q (q (ReplayFast.packedGroup 6 0xd9c1d0839f24320e7410c842703ca264c4ce83d106ca22b21e8c377030a3432079c0cf2c720f4206cc0e506560794190831d019e03ccb1c80d901c224ec1e8c8d304420b0c8eb40d987a2039419081e501e658e449d83a1073e48644a080d9019e009c00e839d08fe05a449f818d0756228449c83cf095242121ffc481084a24f21e8c0e50642079419580f32c720e1c18e80cf0586475c110916d108e107c1ce83a10432033c16191d704420e7c90c88d906ce239cb1c801507a237f44bc83ad079e233a1e8c8e10a6a102446740f3863a0d8c1e8836701e50f4606c80cf0046139c1ce839f01be038448d962305861012079c363063a03cc1b180d9063a033c01184e7073a0e7c1ff884d2c460b0c1e8840583a2106435691fa87ff033c1d0839f24320e7420e83d1123624944908481123e0eac251842521110f4635e80cf038e0e841cf921901d6264cb2c8481131e128c21291770f861d9c1c740f3819e008c497887501d6588c161899d03a2475c079836f8d5a40cc1af4363921a037c0758851083a24ea0d4c62f063103961b088a6819f033c013801d00460054444839d07420dbc10c8363019e03941e881a912a225fc3dc893906d2056419488ab03ba04ec252818502ee1bd438081aa86c7033c4c683ff06c6128c3dc43ff900213ac26c81a90c3e0d8c1e885ff1c260ffc3cb8821080a1ae426180cf073a0e8434488110faa188c3129649019e2602414c39f074250ca410c39d2121200633287b88faf464c46582c310411ee606780e5073e0e844a8921913091e5e1b184eb09b206a430f80cf01ca0f441ce839f074225444c6897d243217fc20d8985272e128ca764363819e06a44bf40cf819e1ee41cf906d07460d8a1ffc39f213d033e1ff836301ca0f440d484eb09b2008c00a839f07421ee43eb92191dfa58dc30f89630bfe1e5c20f80ce8faf1ee41ff841b06c60f440d484eb09b21f5c30f88010bfe38a485883ed20f920064db83cf13391f5e07283ff08360d9c4ac83cf12a51ee61b180e50352128425784291dfa25641b488b28f2f41f41f78f1a8c931894191864887ff1ee43cb899707fe0d8c1d0839f01ca257490c89b10942007400a89b28f2f1ee41d0839f01ca257490c89b1112e0d8a1ffc40306c61ee41d0839f01ca257490c89b109420ffa214c797095a10a445f47bfa08e3bd23dcc36301ca136427387d70f723bf44ac84a10f7d1ee63eb836301ca0f440d484eb09b2187cae787b912c51f5e1d0839f24320d8c0d484eb09b20d9c30f96350fad1efe2cf87be8faf0e84814901d089640123dfc39f0f7b409c3d390188f7317fc2c1902e874b0e741d08957043224ca1b1c3d106c61b040d483a1073e03944aa9219133e23f41d2878f115d0e960d483a5134a03941b489548f1f06142548c3886c706a41d289a501ca25541b188a6874b0e9433f965c874b06a4072895506eb0d9445740e583520dd43c787b90f7a1e3c1ba87b903520e9407288af2c6e267c25384d90046139c00a839f06d6168c453882723d6034420e898e8f7b162447e47b98f1e0dd425683d10bfe13ac26c81a901ca187c1d1907c8f1f0f441ba84eb09b206a4072861f073a0e843c7963712fe26142ff87b9043242a44c047b9835225fc1ba878f07a258dc4c289390c4a128c35c95bd0652527c40087f729091ebe18e91228f1f0e94455475990e2561c48d46a991761ebcadb437581ca2634072839d07420dd410c89ad074a22fc1e881a9134a10a435489b7105210943de87b12586226a354c0e5074a58dc45f4429ac6e58d21bac0e5074a22fcb1b80e512920e9445f81a9134a0f444db8375094226321bac9b706ea1b0421443758f7224bc1ba85af0b5a267420d89be86eb061c25f8375116e0de435487590f1e0d423dcc8b706f258e442c899d06461ee43ae838d03ce21d420f89bf120626323dcc7b9244626323c7c27112150dd61cf83a10cc619a41ba89b6874b067427584d90352039430f83d1004e00541d083a50f7e1e3c4c2897f02a23d9a3dfc0e50f1e26323cbc797096612bc4d24797931a12c44bf43a5873e0e841d286ab092d0e961d292808f1f0674072965a874b0e741d081d108f20dbe0d4848281cb3bf41bc83d110d212fc33480e506de1e3c1d281a912fe129442e897f033a009c00e8023002a020c44481510276542a3c7c027003a008c00a839d0742107c4c386bf12de266c29b87b50f3a51244c082191272222431287d728810e9607283a487a71afc1e9470982b20ca493992a2874b0dc4455436f81ca21a433484bf06f20f441ce83a112fa58e420d8919130e16b435f85371256432207ec41d12f90396434836f0952039407e83ff084258e49cb8023002a067406784a907a206a41cf88270af60e94430891f0e1226821d2c01d002a0e92384c6bf248d0ffe1e881a9083a4e5c4cb898f0a6e0e8c83c40fd81ca21a41b784a9033a0e7c1e792230f7e1e3c07e83ff0af6527207ec4d909ce0e7c056961081cb008c1a4802706de06740cd88690952061c25f8379003a106c20f80e506fe3d9407e81db02a6269c91187970f86213438492e2934f217c48d81df016e56d2072c023002a067420f80cf083612a40d483a1114e26ac07289a710be264405b83a3084a3bfa4d3c4a9079e488c3e18709232204cc4d349ab8952) (ReplayFast.packedGroup 6 0x77c42b43639dc640041fd901a85b327141c440d98d863602067c5070b35008e908814a802b008c00a85c501b1008e011839d073e0d8c96780231fde0e847fa8239019e18f432d825f1ffa44e416c8f74873f0d0c06740278782411200ecef7077a3bc200ac0cf003a0d0c011839d259e033c00e854d073e033c00e834300460e841d290490cb615342218f45019e009c00a815108fe58dc9f643a5819e007432d834300460e841d290b720e50e96067801d0a9a0e7e24089a086df084c729401d81b20dbc00e80cf002a0e7420f8085073e008c730439f8cbe479a1b7c36f083e225403c88e086df0e7c1b7887a873f01e403a884686eb1d8c1c4436f80ee20fa1b1c023073a310a145d3ab1cf506f61df83c320a9040e948807524ad03f62ec91e6812f3a2474f84451d49008e07e8103012e009c00e8023002a06f4145841b107e21fc44d888b01c24954444428b837a03f426c84e70b3a025c00e8015073a020c43f889b112a161461f41bd819e11fc07e8103012e13ac26c84e709c2107443f888b111e226c20f88950b56161492995250fde0704a4540fd81fa3bf4067847f01fe025c275801d09b2139c27080150902020c449888f111a10941ce83a11cd2403c1df900281fb025c41f8efd019e025c013801d0046005420e84811126222c44488971119036600e84d909c200541ce8553010e479a04bc0d901fa033c240831d09b2138404b8553037a18bc89183af29fe25ac19588d5085258ca0dec0d9063a0e7c97e4097883e025a06cc0cf012e036418e8345114e0c840de83750046139c1b7828b083e257449480cf083a265c23f89a907560e7448382711f8d06f604b80cf068a229c1908481083a11fc06c831d073a06f41b7893f127a24e41d1893b07563ffa0dec5c5012e033c1a288a70642107423f94b5037a1a743319583127e24ec1b1815b295e4f620dec097019e0d14453841d01b2102404b841d01b2033c1a288a703ca0c8423f81bd03ca23ac23388fe837b109c07581bd074a119e8e7879f0ece4772213c41d0b8a1d64a928587123110264a9891b037a23ea202c54d0cc10ebe067862f09c2216445383450cc20b5ca5b40fd812e0c7489188a70642036420f80cf08fe139c26c839d07420ebc0888efd0902167cb23898501fa26044bf84250756403a1d7c41d019e11fc01184e70512005400e80872246229c0f284d90b3a0444b23848111ee24e44be897f158a18bc938840529f90e7e190832b118d0e4e05a80f384e23b3a072d05d1f65025e06c809701ca03cc19581038f5e229a079c02309ce0a2c00e80150106232c42388c5118601d41388e5481cb025c00e8015010658e442c838706420cac8b69657108e0eac03a839d1cc9025e06c831d019e008c04b88590642039407983ae81cb007400a8083019e0394b21847f10b258e4067893f132218bc91a89a9236214d4a4940e590b258e406780e510aa24cc4a9862f246a0eac925895c81cb21640f283772c72007400a8083073a0e7c1b7893b10a203841d580e51d023a3c08183ef12710dbe067802301e708840d481d72459025e1b780f3003a0054041840900460364273828b063a033c32d8239012e033c31e83a11cd2398c7388e4322720b662f09202812f033c32d8393073a0e7c1d0825323ae0b6472a8e651cd2398c7338e711ca238bc2f08501007a025c2b2851f02363d2a204c01d002a020cb1643ff9c3e1bb21d6c3d9244a20521b7c36f00ea21321b7c07500460364273828b10aa0dbc138884a86df0e747e383bf1f89061e1e18fdc81e70c7497e80d912220c8449983af10a224341b183d901cb079406786df08fe24fc260815b0d9e061c0c189412c6e228206cc0e5064203cc067847f127e03641d783a1073e48644a0801d002a020c240893d084a39a206cc3a1073e4864072832101e6250406c836f06eb107c4a1436f883a24ec067847f127e056c1d591cf0f321ec41ff846681e70dbc06c80e5065603cc1ba80cf063a0b0c8eb8221075a033c16191d70422588c0eb836710ea213442f86bd28c621b4b1e954e875b033c18e82c323ae08841088367083a267448d86bd083a107c4cb897d0b06553a1bac31d019e0d9cb1180e501b212041ce83a104320eb41ba840307420e7c90c8027002a0d940a88f56880b100c20f93d50eb24a9c0368919078e26021d6c15307420e7c90c842703ca0ddc1d681850e161ec420484ab080910264d689a5084a52e2202c1e506ee054c0c2870d0f761b3c37f914723c625fa1d6c027002a06740a883a1073e48641a4839d136e20a44cf84b102760eac7ac40f3819e0c7416191d7073a0e8410c8387073e48641a487d711b2211c079963909b2138400a841f1bfa154c4bc83ad079e25aa1b7c0cf073a0e8410c80e506560e7c90c831d01fe0dbc20184050586475c11088d911ae45e424088d512f201d42128e90880b0dbc1d0839f24320e7410c8427019e036407281e506920c74b11836702a6101441489ad07a20d94458440581fe033c1d0839f2432007400a839d09021014492891f084a020c03a83ab1d21101606784810586475c108962302a60d9c1d0839f243246d439b912b0f621d74aa886990d7a11a44db842513490dbe06c80e5063a033c011839d073e588c16181d103ae475c202836f08311016067962302a6)) (q (ReplayFast.packedGroup 6 0x1564484875909b613a41e78961073e0d941b087d7136a22f40c28909016a25dc02b80df0dc2233403687010eca1c1c350470183e607d4aa883890d820c74b2989c08dc326d445e8185121202d437087010d4320c40d643cf8ab2242402b80df0eb2041c13886a1030622f41b58977079e1b7c2d2912b0ec61bb6150869b2aa10f3e02b83cf24811a8602b80df0e161bb4350914b083626f2376c05706fa07e40fa81cf02a61bb43e189468e17015c138873b0eae0a8434f92328ddb056444c45c3915a23c22acc1070dda106c385855910fa0dac02b85ad0e1a23c42e188f490fb21141b0887c8ab3156402b487d80ae227c8df88a2908b1c3447888f510fa227a376c67f03e607dc4248f8b0dd91d6600d801311822114040875907fd2116460884500ae00840fb801306ce0dc446480cd072622723acc759108a01d443c489587fa402243ec6c300ae02dc90747d78b3a1f5a435c1591155200643e807311811ce632e82648e171c3448246ffabae22522e1c5832aa5041e08385c508410f361e681590b8515662d680df0ab249f447a43e991de0e7c48043cf8172262a1b4c7650f3a5932083c369020e0f3c4de886b116a077c02b83e9135e0e7c4ad86670306241405a923328ee49021f4c86b116a015c06f81850cca12ac1f489710d7a24dc48243e980ae0d84482895b016a48cc8908756879f041c4358369116a077c4ca8057120a02d492086df22563624138836712b5041e1b483cf020e0fa40098021019a13a401083e50dfd0fa600d81f303ea004c2ec950e820f015c1f480df2aaa008400980cd0e16227446888c103be02d408386df22563624138836711911c2e0f981f503ee512c2ec8ac5112a227c05b928c87d355540f981f503ee2114a2585d90e150f3e1b481f309d207d40fb83e9079e5554422944b2be21c2ea838ac510910f3e1b492bd079d0fa61b4870b079f07cc01084e903ee004c0668373073e0fa4aeb8895158a0d8c1e789008e170d8496592bd0036138c1db80210026033402b81f72aaa226c40088c9113a230413880b51da50da60f981f71f1624fc38686ed09d200841f2805706d247f4385897b129e1ce44c1493f9f16241438588f48dff1bfc41388f4927b16b406c493b80ce4dca49cc0b7224124de05a920a9267234c0dd4931921e06ea497c0a90aee0a1a496c5ab0b0e5492495d2a5022524a627185270a4a01ac014409b808e026a493c73d1015026e04d94da924b176c491c6b10cc1208e27788230a9d20de070815b00ea139c41b492183c601d48de8880923f14a4ab14015802a587a48ec0152505246e00a95d892330054ad54915802a57120c9c0150325244600a955682af00540ab490f802a497a486c0152a4d242e00a929a8c1700543054907802a55ba481c0152ae923fe00a921c91fb00547ec48fb802a41c247cc0151b1523de00a8a9091d70054a0b46cb802a1b2a474c01529f1239e00a926291c300549c348d9802a4b1246bc015222d235600a8f0e91a7005493448cf802a435a465c0152305231e00a8f12918b00548a048c3802a440245fc015225122ee00a90c6886f005421b4161802a058245bc015217900a600a802889df005427743018ec21d743a5874f060122ce34284c6916300ec457c5e325fd22b61b6890889db13b426d84e909c6523a41cc1f903ea0cdc8eb48358756393a416c82d106a49e441c48ab83ca3caa453c1f303ee3dc2450c1d50d6d226e26d84e30aa9225e2d69624912b07ccaea48938d7e52ca447c1e71fb5223607091f091171424a564889807e25ca1aad2e91ac504ae09583548fa714043e9487f83ce052a0afc15f2b8d21ee04e9584878f005414c8057232907c62d783c682ab07c40aa46d9806e1b623aac3870ea921d60ee91e290e31ae4a17486d8bd62efa434c3292545218619092ba81cb03947b68f750482390a42fc36b11e1162e27e858a90bb3dbc7d4823d010b021472a485983e607dc7b7485584263942428c0b90b0e4552426c94b03062292425c0b711e920fe498883f12bd211e35e9551104a210241fc1f903ea0cf48eb43cf879e23e2418c4a9131520a601c930c9043078491d4811914602d442943ff9f16575c1ff480183e607d4a2547d783e600840fb80131d991f0e19a83128f771af4aa847b983ca0cac06c402383ce1b0c01143ff83e607dc1ff4797a8e2120a3acc07700f220f239bcebb1c3a386a37ac1e72ca91aa60f984db03ea138c2a9865f04c5193e31386a8886b136c274859e80af015c13ac64f03ea49d40fb910d0841015e0fc801b03e6136c27481e903ea138c0fb883111d2245437a89270b3e161c3ac893703721cdc0ce892d204e3e0c7e88fbd1fd63d0425384ad00760464491891d028a0e7c375890f0f4209d49ce86c52042015c21a83b920291d6647486f509d2136c2cf86fe8e6f0dc449b470d89d2136c2cf81f303ee3e2c56246f5922a1bd4385c02109d2106c1f28ce08dff07cc0fb8ac48deb107c7c5417980e605e21a7c4ab27110c061a783008ddb575c562439f83320e7a2b2c6c1030113ae35e838a89cf0eac92d44e1a4de4f2226cc46d19b911a601e850122ad119e32986b68853027c90644278baa55f2204c453089a416a1d7c50509ee3e021d2c62b0a650e8600a86750cf23f621cfc1f903ee19ec1af439d83c2) (ReplayFast.packedGroup 6 0x126a1f4d02b20120f0c1de8e6f239240521e8cee91dbe0f0c1de8e2123923b821e7c61f073e179c2f485d70d6d0e7eaa3861e840713fc101439da59a51321c9c6b929050d3e2f793d2869324ec1db430186a60b0c8ff42fb8b8a18f42ab42f98dba43ba17bd31f1bd50b0626f84d70aa50afe2f182f52766433c67642bb8eea1e8435742b98062091c8f74273a1de1dac39f81190bc64ecc28090ef01d21dbc194935c842b0a3c2c941ff8a4e154a0fec5031ba507a62f18012835b14dc29d8aec834f13dc01e83a681d343bc01e80e882ab352428292272889041e28091a7288904061bc80eb27e648ca079c4e509ae167a073c00d26fd038e0f18836819b0794430943b02b2084429a946d1a3902ee17192e4810b516c11093b7041608340af88d51239020630a860d09dd00860f286c121bd006eb0380888027140422883f70d0a1b343fe400b810a0404071800b06c2220a005c0f301ce02ec00580ad01721bfa005c0f30016015c1398101010a02ec08381a702aa0082005c00b047207e400d81f303ea004c7d88f7301025432010c10101e6021400581f3004207d40fb8013035a03341b28882835b3afc7658eb304760b8442141a7820203cc042800b03e600840fa81f70026220c1b280cd1d7e3b2c776823b05c6210a0aac1190016015c0f9802103d207d400985e305821d143a386ef02aa03340ce813d028207f48d741559d7e3b2c0ff82150e29041e419883b073e0d94416410181e6002c07380bb0472006c009807301020ffa079c08500ae039c06f80bb020e100c0fc81f7105e242447783e906ca0d8425f889f09b623c493c84ab030a1af442383d1016e02bc05993390eca1d7c3c087f723da45dc1a786d1089e17847e0815519550216005805701ce08e401081f7002602140ce80cd0726200402b800b002608e400d81f501e6084c08040f383ee015c00580e7010a0084009819d019a0e4c05d834906e608e400d81f303ea23b4199808119ad0216005805701ce08e400d81f70026069c07981ad04e202120d6c85f113d03ce00580e701e6069e02b81f303ee01cc0d3823d235a13b20d3c05703ea07dc7d4827109d903ce0058239003607d400980f30203020472840f3801608e400d81f3002603cc0408e4281e7002c07381e704760e24079876481cf038c05d887300ae07cc01081f7002621241388853073e0d941b088671082033442b8665095623cc41040e3801608e400d81f303ea07dc009885c817702ec005823900ae006c0f981f503ee004c1b38371113e039c45140bb801607cc01081f5002606741b68367019a0e7405d8183109a214c477881101c61d0c76585a504760dd205dc00b0472015c00d81f303ea07dc00983670176212442980e784e2217205dc67f06da0d9c05d86e70042067400980cd0016015c0f981f503ee037c07183931096039a079c05701be1b9c11e810881cf3afc0808eca81c7015c06f8021033a004c066800b03e607d447788110e86233411e8eca817700840ce8013019a002c02b81f303ea1d9405d80df01c61d0c05a870b1d96252c11d838881c7170c8e284ec81771d943ab80571092215c05d88528017015c2ac80f310e60db41b3837110ae214c420884903c2060c00587570eca02ee8e59232801703cc2ac887306ce214c0fc81f50e0e1ed405d800b0572047442794711072218c41e92c310dd02ee079855910e6212402b836710a609c40fc81f71f81002e0f480f30ab221cc4248371108207dc0f981f91056008400980cd06da215c0f0805706ce214c138818305ee039c07181ad034e02ec00587450e4e1b1438b81f505760be49a3820709920afc17d8ef905ea3eba17dc0f30ab221cc424805706ce214c13881f70d263f4a17cc0f30ab221cc424805706ce214c1388858857707cc0fa81f70af60a4c7b588a705ea34d410f41a79d7a3b440d3813300760464a6f86c51dae1c5c62f41ad80ae0bdc07180e7039203cc2ac887306da21241b8884106ce214c0c1827110ae07840108013019a20ac3ac81f303d207dc18e82e3066a0e24427875f06021cc415c82bb05f23af40d681a71db20a5401d918915350be6079855910e621241b88841017a216a17bc0f30ab221cc1b6884906e221041b388530306015c138885703c21d641be870b05ee0c7419a8389107a213c3ae81592256073c35382a085ef03cc2ac887306e221041b3885303060db4424870b00ae09c442b81e106fa07e40fa81f7079e213c17b8fab1b063f5417c81ce85ef015c1be81f503ee13a40e782fb05ee3eb2274c1f503ee35c417a8d84879f03cc2ac887306e221041b3885303060db4424870b10ae078402b837d03f207d4a38831310c6054c26081ce81e7156402b80df0eb2008400983cf06da0d9c1b880cd09d203cc44f86e1246e22a2370c37103f200940f980130d8222e41a1861309025032350c27101be1cec3b286ec81e70f3c079836d06e2041c20d8845120903ce3ac8559079e0db41b383710042004c06684e909b6015c05a80f30d421d9437393a88d4355441c486c1107e0c8444140f3816a0f3c1b880210026033402b81f701e513a626d805701be0df40fc81f503ee170c42688a5129602d4138870b1a2e3b4476481cf05f6054c3e1893489b7079c0ef88a4879f15641e781e703be25dc1b588bc879f))) (q (q (ReplayFast.packedGroup 6 0x30f46068c77246231ca747c1292c293a2695593b112320f9a741c3bd20bd3a0608781da8c6318c435b4bc397862ed45f5923117ed39f62db94229cf742d41194e77a55643ac3388e1694d70cac18f8a6a9ccf1b0435e8bfe9cb7056c0bd84e70de50e2e360838a9cb31a342d14e579cae2f541958a7a9caf0cb41988a6e9b0b243c6c24e55808641640a84e539682293c1908b3e8c17182c31594fe906f16c42d988369c9f08441188e4b9ae645ca71ed3911c79258648f89609c7b380c96983b2977b2ef44554e3b94e22f740ad8a7111562f2a71ccfc5078639520c9c193093138de0e880ab117538d6286861e9c67007c1d84e2996ea0c946234e259cfa417c1258f869c3f2dac1908b5c906745844194213842646d270ec3b723cd386e1ce92c89c270cbcab54dedaafa187a6f5c03d1d61379e5c08b6716fe29645bd86b9290134760ad8d1c9baf00e41d3876b0eea0a349978f7a9b7344ec7314d8b9dbe3ddc1468fc48dab00c436a48ad88a622b21afc37305860d7a6c2c70b06e5360e26984df0c3d36061b982cd032935c62ba82849a2f15d435b4d0da2ce4fc41a44ceda62e0e842ca85752491335e00a92dd0bb619842d880809993005c117483d927620f40ed4cab908e3e64ab24c839a3236b41498d62830f24d40c3829110c525ce169819492e325c41c1896f06ae25ca4b8c383050a579c2ba897086b70e0c0b3835b21e52a664b78a990702247c54c8357069131761e18e6e98ab33248044c399c8e301e4008c3f19920efc99045238a4618ea5dfc3bf1ccd2d8eabf828495a7364c67883c31b512a66142828309ba5342548cee91dbe2a2e1de8ee09387390c7bc83bf1eed27064d78266937f3e047bc83bd1eed0aee15d8f20936f4c4c4db49bd8c5a05a24b2cf3f12ca3cda4ddccf126ea364a4dbcd7f253e34624dacfc51dbe0a4480445178a2a146428b83b71f6d26ce7e18ffb05223b724d8c03d1e4126be72391e68e034d3c380879115511c06380934a935b539c91449ab8c6e0c5a4d4c1d70b220aca052c0a527b9269e03a89d8934b01d44fd40e988ae03a2180c2f106020dca2bcc57909dd26864cb82628b3b141c2ce499f8d7e19324cece7720760efc81a499b8a02141462e8fa69203142434795608ceb0d7c33a8900932f149c78549958ace167a4c9c5072ae24db43489560828f05cc0a349918372535a4c7c2c306e52636153826293173d741df8e3c930f19d433c891a930b4514462484ba22a212a4c1c67506bd260618a867b8d5619ea4bfd0f72bcd25f66f683eb1bcd06460c8837292bb257434a459d8ace16724bdd19d0cc218bc11b41578192055a4bcc361050525be2ba896e8cf715e431b41958cf6500a0c8c2d306be06540c888f692ef539c06a41278322076c093835e913b005c44e497383b625c618586b692df0d64142496b8bde45ba4b1c8e92c1e0eda4b0c93b0771257e85a822e83372564a73819a92bb19bca9b882692b70ffc4134959821a076a4abd455087125562cb85990d2218dc35b42af870a0abc8668061127d254e030823492a313748ba4635802e18d249ac9351c4a0f0c786494f80ea27e24a5c319059a0c6a4a4c62f066e53fa4a3c9c7064227a24a1c30910fa0d1a4a0c32116c524fe8b98234926b3bec78183c11c4522b645690b0909719d42774635801a212a318c6310c6a13ba488c47b0c7524261e183c120ca41ac2239066913711ec44d4907890611dc0ed49018cf213ba47ac049278123be2f794dc8e031c0447748f1826223da477c329187923b66458acd0642315a474c91f076d23464688f531c760efc7ad48d191a20f0c1de8e3491a338cc1e08f4c8c6f18dc31984ee917b246424ec193093922e62b986b6916b0d9492448ad88ae115483d48a7810215a423348a581420aba451c56d09dd227600f81689137076c241944302d204a4231489986ae029470b48838d221ada43ec6590d6d21ce6038321151521be6dc814490cf05849c84863a12641a474583bd1d29061e72b8863030e3962431c3bd077e396a42fc5a30cd613ba42ec08110b7241c33045338a6622fa42cc62f0cc1215e28792de90a708446b985f1061e159c277484f842235cc0ed88bb1e1520fe287883e909b1074723484b80322442424c4730d6d211e3558660908b017c723937c906705a40ed44278a1a168c2cc84270d1a20ca420c907118920feb06859e907b11d41da483b8ad2434a41cc50726ce153a41bc081124520ce8b984ee8247048c0144831917e1a52417ca6b14d229cc9188a7685773dec7bf8f7d05763afa416d02720363bac15d9020801300d437786db001120ae093816882174c7454c810a904332141908c54902306a418c85230a9d200664190148faf3dfc7e6828f204d1f0e32f841f0aad1e0628193ae8eb34ad47fd474785261584ae141b18ac206c23a2cf791f8e0a347704493892622823a1d40907191c5648c849c87430e041d086b68577046c0d2803505761bac0a2470d9d823e1c0d28f228e1706540c880288e030c841978c508dff08342d146ed8a9a4692370c52527f91b76273931a8da301cc0f1832b243e21fa366c6b71276544a353c5052889192e22e917a8b870114b00455986fe0c2418394e128d513b629c83310c9513a67c2902d049639c226dc33511d10ffe1f283e30ae6) (ReplayFast.packedGroup 6 0x3064ca8b70810f3da49b28453215d000600092ab05620e949658a6b01820d8c4bf898f008a021c02285c301ae44d442384d52a760f9c8b08199031e1a541b9498f94d600040608363056242e41d292cb161615bc2b98577158a560c4c74b0ba5562c2c0444951a82a457a1f1c69f24750e9600083a507c603041b1804501124aac58943e3a24a0e961588089000229ac06090b906c6448c20e8e5702422b12158ca6b000203041b180892556379c535800101820d8c9558089083a53bc1f1865914d6509432f8337000203041b1895125560224a9d86b70ae6561474482b107490f8e535800101820d8c04492ab07c6379e0228b1381ae1354585c41d07c90f8e17182e114d6000406083632556022477a83e3068e0dfc1c8892f158a1074a7783e52a86137427285730d6e18ec23d8bf117622eec53a8bef22162d1a1f1cb0b083a441c1f14b0b86660e0c20e94ef07c60f9409085730d6e0c2c740912f1da529ae04492ab14d610741d84a6b99c200024a8d2ab00022544060836312ff10349a693b492a34aac000961719c10c7e195831f1539030606091631dd525063b486b681830fb406041a996262c745248b391de22c2a060c3f51dbd00060609123000102864a08e288003379c0608001014201140438dfd03511f4669f8d8d02d3115c13940a18002416495593b11bce03040508ef502d2196c2a987d1131e2b146418289014a234ca0a47d19bce05a432a8ef50aa6196c00092ab01820284535804305e20b0c1448ac509e105a6000905925564ec40448de701421f444c78ac519063b2c95b83bd12a2074402d816911a611f423884751d920be4226900e92a3043c740897f014a254475647d18182379c317838300024aac050866109e22b14ac282d708ce1f4418a44f194e213c45a14e1fa36e457c8654001818202840008045010e017c0229135259d00067f78edd00723fec27e808901fe1d6475d8f750886082438f86db0002067472a8f33034a3fda6f5c62f11b1263e4c78e52913300fc44c4de7818202847a38ef50aae3fbc967805f22d2021c79980451eea1d649d68ff68623379c531831116e1379ea0895d288d33ec47da8f2d08d23efa2a9c4dd09aa154a535d2ab1bfa23fa4c7ca6b176e0c945374979931e0bc24b8c0391bd5041e01b803b1d6903064b8865f011203fc95593b112e2028416f82e3059a0b847c8851312f2550c31e810701823b04ac28dcb077a358c7bc887d1a47017ca8949798c7a2b14764905719063b2cac2845721de21f43b794e30fc6348c46a4971811203fc9558ef50aae379c17082e305be02844b8833312f2550c0604971811203fc9558ef50aae0d1c08795430182538c4b8497992f20d1a060cac50181379e17082e305be0c74044839101423bd42ab92ab00da550c70f847b1c762b1495b95851c9a1a546f34e1faa5a4adc5ed42f99c3e3a4c620832515450bde7fe8f3308ae3fba060cef901823b7c7e2808f05ed03066e58ebf1f0a3dbc790803905f203025adcfef08123cca0d4c05b0352203e4078b5a81433bd477f80a08db326dc44140a1a24a02840449059021e1b647848613129253fc7cc86b30c5220cc74a83710902395236ccef526d2028489280891e120cdc73b92ab00e2582494c80ff0db215ec77a8f0f0cb24d544414f0f8c264b2c02f83b9010e11f402193331e723c3660d8cad18ea312c7788ab69cef022473b82b09dff141c2a984dd2a351b6676f8f771f8a1b6477f9006820f3e04803902d1fd2178c0834b3f968e2d3c5278b4d167e4d8456d41ad835a2cec29e8aea814302841b68f089e1723541594dd79dbe00d479a489980723afa050d12501410c461978ba486130c3417840a18612022477a806d1e8e03cc9b485a122ba19fc03883670d221a4c6c78edd1eea3fdc35b8ffd006e375c71d863b1086226405083111d01375e7ba863908de45d47fa941b088e47ba4cac53b0a6e2dca3add08108aa41e2352c50d13290c2677a936922ba0b341a3830928e20b841718383063a02242bd806d0b4238ec038836701424aac24193312272550c6c5841d08c61a943ad83b1021e0d3c72684851bae3ba2184c089068e0e0c1848ef71e133bd42d042f79dbe3cd47bb803505ed25a64b4876a9dff3ed411f8f769dfb3e1475f87ed1ee50ac697a805d25e603c41584efb8c6e23fa3adcb7d16fe2ddc3ad8b7a9df3401c6e58f809def01c44414ef5883e022241fc41f107d00861978020810b0cd40424ef183ca3bc2433d4c110cd085627f82148c931b04324446988ae11a248ed2e712393b863618ee091f318e447c48c784ea231a74cce991b1d392e1088e4a9de316b4af94b17870a3d82354c6a9162d3b8629d953491b352ac46c4ed988b64caa76bc1191ee53b4ea4b835e9da33c84797828d1d653b3e63e8c7f0bfe31d2511c33114453b36879822d29213b2e7bb900905263b7a764cf211e820a4c7594e579cae3e222bcc41f001615e2760d00b1fc23ddc4588f349d2b04ac178480f901e3a5275ec5d7114126ae4d581f506253aee7f78dcb1ee93ac600b82329d3f2e545b5832f14b93a6e35c923891ff52ac47f4e999ae609046784e1f9c3e297274acaa9063e2a4a6d6cdad07f63462749c32b063e2a5a714ce29156525064a08a668af3232c2bc423d9cd63ee411e8f7e9d23)) (q (ReplayFast.packedGroup 6 0x46dc72388c72a8a0ab2248c46319c212447b44fcd878e43327e3c5370b964f2c4cf4fc38a0e07fa762ce03045e508c03084188e6f1cdc76281551e053efea1f82ca9a8b46646a24e33887245bc71994549f7316b49024fb38fc607f2600c503180208223cbc797068d17ce33785f29f5b57a477a4f8d9666291c59889e107a62c42751cea31f5a3e327d1d2b1174d3e3e8558f8e9f3b3e7425884af17013e7657784ad15c13e367c68f949f1f41d422390809d473e8c7ce8f8e9d1b42bc83c844b21493a167518e85088e3a327d8c1e50b5a4f0a24cc18f09313ebe006959e892304b42484fad88a211147cf4fab816e04127d4c56b2b513e9e2b991269d17454474583fd1c453e86123824d1f413e661b1840d19553a5e74b909520d60f048404f8ba722479a70bc0171c2d3e2656f80b713d93e1e20680269eb349d4ac04349882a0d22744ce8923a93cb68028e6b077e4042305c50b05e1131e20d83b2851724ec0ed834901ee00a2101c4c72212080a0dec195125e486204cc28b013206f430580990516106c0de847f1b9a30de1d991e6837b026413581bc93ab2f2c5388af917ca2f6ca698be2928f0ca461b41bd837a02648918813083623d247ec80f11eb14b48f3464f90c624d41fe83fb2c6105ae1d983b509ba05aa145c09904d60a2a17cc47f07690a2e20d81bd0132448c2ed91e729e214b423f8812837b0264a914027804e06f414540a188a21a1475940998bb2107c0059123013215342a0854708fe120432a88f50836175c0cb83a101420e0c8eb95830be22464a9b88fd0aea0be441384f105a6301a17cc197226622d460384f0814319548ea800b05f2203c1d18d931eb216544628947123217cc050864f095a4fea47ac09908fe106c47a40e593aa3cb204ccf87112a3e1c20f80990092034400b809f0836459c45a409984c6039404c912318b2204a7c3c0e50132448c3808c599daa120a424cc59064232320afc329065e3102072c0e502be42e420f804901a2027c7f9415f84c6057c85c40e58132448c29a841f01ca106c2eb84831daa3e1c6c78c432b0221227c3cbcb140a29c45f18bb900ea00827b8c0211771039620f80e5226601242a180d1002e106c74cc3b718850396131841f01ca3984732c9ef00ea29625dfc90d0d2926062379618916b30fc3d39001177e40320afc41b27ee449c7f940998132225404c91231d3222d4131841b0886107c4c0870104160bcc76a815f0a5a24747b88f8915722ad47c383ab029e0bac7328fff05a609ca7c4c0751ccb399461f4f879f0e29c2732ce631c42394473289690f813e1e55f8a831552291c36080df126d3dc65178a1d065e273a4c0c47b11eb065c6214099a2463a6445a82630a8615242eb841b083e002c069804911ea11ec0a780d1032e005c04c809f117a0bac169846313020d3c6c98f71270a25f27b8c7011b1d22d620d841f08f6065c7b8889527ee034c89991271fe6395c45a8c069ee32dfc5b38a591a562dea74cc2391ee2053c1b280e51d32142c2aa93a51f0e06ec1b8818f229d3e1e072823922653dc611c93f708f6448c20d819701ca142c79d80d7001e0f944138f6b9e8e310a327ca6714a62954530864f14bd182e20f800b0c153da620881da8cfb28f41908af286bb0d7433e4f459e8a2b8405a89ee928f251c4f64f5d87f63a1a797cee907863882759cf5d0ff909ce1df8f37202e09cc7f14e799e762b1271bcf411e5e0a447594d179cc605cc79a4b25a62e345c9244849936625bc4248c42961f02d43aac755161e29141948b24804f41340138e7899eb158c67a4637862a0c4c31b81d70ad638da7b3ca0314160cbc4e44f638146076a7b0d3e714e93d7687a858a9eb72ad490d8a8280d7074c0354e9f9d3e511c55183311919288e2f7843893ab27541958a2293ab273419689d49eb3398c1208fb4923b16dc48e4f57a6460812714c53b17f50c7e9e78b4a814338a418f80a093c73d5c05e80b913c53d5e59580b514513d4e1f5901a9e9b16245334f4b864e2a4a33ec5750cf914b6723852c9c7738ec0ed452d9daa0ecc9c8852d06313d1605e80b913b10ad62e082b49e77107c06942b581f60ad2796c9c713f60cbc4f64f2b864a3142793c5272bf13c8e7bf82471cd53c4e1b0839126153c3ea5b87dc9e1339bc72182931c4138c6019803d1c611826a028c7a8c07505492444c98c1213243014ef98ec61fac7774ef583ca052a6e0c69f1b813bce03c8e609ddf16142e54ed380ee2752766d3ff27713b060f281f09d771b0494b8d889d6b3c9c9f24533a28a14ca458c45511613a4e2c38e929d2b041c1044e93817a0a52000c08902220002744c68f274939de0db81da8cf71ac433d4e55883e1682461c68d1c96230a3dfcca91836327c9188c4a86c71acc3304199a08e1efc1b183eb1de503060cc80c087c322e41f04e539e6a111479d4e4d83ca036271dc4931d1d37f67268b7d0a6e2dfa6f3d4c52059375e45c83e6912b375c76f88952009375e6eb83f707f23baa6ebd02707f63b9a589c121104d1d6e1a98ac4810f3da4043875a917315bc45c4941a9de2502585c56f0ae621f2535cdd7007a00e475949959d9a08624c7d583127d15462a8951a8b870e0c3178566874b0ff41f88ee286c7411c7774107807e041a158c553019d066629e89951931) (q (ReplayFast.packedGroup 6 0xc2e170831d0af60c2c35885a70d5a550c16f82cd289651a418d848116d62e4c4e893c286370d1c81c831b03a225848f3430b85c22c9c16f82cd066e51c4a25848311ca110c2d0837106ce220c18584211e8a12446fe87369d9b3bb48f78ee4964f0b7ca2582e128d20d1c2408b2699933a5c468845708aa58c21f3cfdb19920f9a593d54316ba29745b589f300ea21aa590cb21164d38f679f824b1c5d2f1656d8a4f13ca2d145a480b701c52a3e9968af3147a2c047788af092133afc710824b1dd12396b028e291cd923761e98bc491830edc46083b29193325c4848a8e918311ec7d7489b883626ba426d0b5113511e68608ec5130211e2304c6090b1244021ddd3d5022603c4af3431f9d9a0c7a1abc35707160dac16f837106ca0d1c85080cb021a032473b83071176512c02b88c911ca23748df88c086af0d5c1b682cd083a0e2c1a3892b1f1621341dd91e695335194804435785be0b341c5841d06ae0ccc1c8954323ce4304a25892b153242ac71e492b81de24aa855c41d215538f620f8b3f212635621abc41d07160d1c1b9910b06ae3e2c0ed80f11c7a479a7c5c1671f15442e20e91e71ed238f2874d2750b82590285ecd2b173538f67018e3ca10b402c73883c32059317662e900893273bb41fd900a92bb2fbc29b8bf087170b8485e825d210a0c7412b8343067e0e2c038960906ce107cae68993050a2b1486e841d12b9437686e8be2a10b42f412e825706860e2c038960906ce4c2c1b88335083e264c08692a51a0e1074aa1869522ce19bc0cd81d11136301c7968bdb15fa12a45f6438ba17a0d0c19f825d063a0e2c20e841f2b9a033c08980f1249e03b456290e9104e43721c5d0bd083e0d0cae680cf2bf60cfc19a825704ba14d418e841d19560e2c20e9127210a44dcaa18c071e2e2fca842c10d015a107c9ed836523ca550c8859085221b574461f438b883a449c086847b08c604a422091e527b64924603838aa21732c45958c75195a32bcaf488249787308460180cd150514a6310846a87270e4c34e949e882f14a420b438b883e20bc1c58bc2a20b5744a0351018b0e326a87bc36700e21f9c8ec50e997aa2f8c5fd8beb255a559a86ec41f179629c45f081e521af3e841c44cbda55a32f42c28cb8a19f2ed45ea8be317f62c0c95692088717433c1c58d2b1f422fd2251cbdb17be128c5f250cf97a6431e5e6954d17a142f616f8267109b21348f3480187822002857c685284d42b6356887b23b142ae23d83b486bb17c41ae86b6a0eb41d479a44f389f613cc81645338d2a2d8429950a98a32087a852c8b901d942869de81baa12f1a743234f0589fe3c149c6491f923e0ee21ddd47125a60eea751cc97048e3a8a3e8cd8f0fa236c23fdc2f50ff542562078495814e1254450508381d61b721edc09107b53abe8418eaf077e425a849d5092a794246af190f293432684136508984d6421e66e91e6a10b2fcc5e78bed24f22bf24cdc99b22790af615e90e891cf4dbc9f188e69e9346a4a614409a09610247a450818b0e3c6283fc50f0b3d38962d59206849309247124495892a0f9a83ec66f28a941e607c8fdaa0eb3cfc1e18e2ea053544c8f3502387ee36fa78bcc3f1e5a1a148264e29a78a4f5c7144f03a0463c0c78e83f71e2d408e811907f07f242b2811c3fd07f641e233bd23117a1125e96c915f051219dc24b495f86fe4ef4887895e9f4314dcaf444bd834a12f27c7cbdd17c62f84aa68bd89e170d3ca3a844096272c4c56244f987ee0fb47af43af875e3ddc27c90069da350047c04ea5844249d24e8c1e503ce2742746d1b5102a289a555c451088a408a17fc2ff20152916768901a85ff3cd47f082ff1eed01ae026938b037601ac49849c5938a291254aca95155537ae72582369a1b08446b985d5059608a44294c83a03a112c8144a8f9f1e3a32124cfa11d4a09247244821951e20824dbc3371bd515c613a8f0a810b09d404244e3936e320a00ac4e300290aa62b882a883f30cd4000412383f2048a451c1f711452416005841f12092376005841f11b9226e240889a9957149468646dd8b561b72213c1f5084d0406261810086c70d8c655484f83ea213a429c1f910a50f3e28483ce90d70c8443550738fc613227eacfd509ae45c2547c32f151d21ce4398c1482f30cc40bc4a85950a309a838d2af03ae4a82828d0b720a141b605b8a069ec73d8c44e95da9f5349bc49742a98552493a7b1cfa91ec6576a835c2211da941a66708f469d53137c31994b6878f0f1c46a90cc9d0b103c4c04c979d0a3aa263cc6bf0b8d2c9e63c8b1a9643325c5908b268157062c0554ec5a182432c7624c97895212cc64b50658bc2178c7f24b21894e2c827eacd53031e3f524c1c2610001231e46382ad03a6260a831c1b522c1417e00894309c7711c42378e3aa0bb32bc55b8c75019a312a82cc62502b250d282ac3430001413680b955d1ce13cbe7978edea08f3da499f504588a2055280dcf211b963cd271ed4711c793da68db8f6881f3556407c80fb07690b2646382c9203540eea9f90249ed33da472384d3283940d623d9284a067074c20c501b878e0ab2806cf691c053fd6801900b088e40127eed2752c1210827edd1b70736432a7ecd53908925502716c033007a38b27ebcf77200e092c7314fd5a2e2354c26f87149ed3) (ReplayFast.packedGroup 6 0xcee1c2912310fa0d1489180f106760acc00090ad12bd1cae395847f16051cae395896113b616ec57b896916023d9457885af12e3106c57d496993b601d431e85c50a6e0f4c579927715b602242ab8331066639fa4b0c41f160216ac4a14955865e3eb2395c72b13b6107c58088810a6e1fa4394880312aa107c58086bf0a6e5104579927715b601e4198891d2bc11cae03a81e30b762bdc3958af307a621a458086f91eca16948618af08e5716ec57b872b123b0844a3f472b8b762bdc03a863d123a037c5788f6524ee2c0456d8e2911020cc4395824e923b16ec57b81e300ea24840848b010dbe3d94895891c8b77078c03a86c1065e16e693381808acb169c2dc8b030b762c0420f85b50b6e276c57d8af101c228f403a81e3227e1b8c36f86f70f6244ac4349459102a2bcc57f82111daa0c742b2947f15ed16ee2dc8b030a6e169c51e85bb12ab2bdc0f2832f01b116ee2dc8b030b4e22043f488030a6e1afc51e944115e61ca493b8adb00f20cc4af08893042251fc57f45b98b7616e44a1c41d15f516e651e847f15fe056c2dc853512aa2c042d3889f128601e456d854b068a2bdc36181e501b219f436e80eb15e24edc46a494382b64704976877f0d321fa42e745bb947a11fc57f815b13b601d40f185bb15f616fe070913f09ce1b7a2ddca3d13b601d42dc865f0a6a255458085c115e255b48918af68b7328f42df85bb15e216e457d80eb12aa2c042d389428b7f28f44aa8b010b4e25a42df85bd15e22bec075894392c211fca888aff160a056c27386bb0fca250c2e64969913e020451e86b10cc2258618e89551602169c1a1834115b62bdc29d8e4c92ab107c2da85b713b62bec5788a3d00ea078c89f86df0f2a593423f8afe9287160c57c491d902a2bc245ec36115e919a603e8000820319a408047698ed2209a41dc10712e120b6a468896819f52c441d80ce8cef107c5e9841f2b822f02318c45702a916667f78dbf1ee9083e20f820f2b9a546c2cc451d9fde3dd47fb8ffd08a236fa107c00104c210742a2854b041e11fc09081f7021e044412c807d04be01fc20f849f0c62138c20e8b132246107c32d84810caa22f44c289b91b0a19dcaa1851d280e20b233bc2d523ae510a318c20f083e00042a5849f083a4f442a2847f024207dc088807d00fe196c2408827117a2f645ed8bdd17be0eacaa184251aa6403a100cbcd175a19dc5db40bf806e080405f420f800209649e4854b0a8a107408882612246097c036841f090211fc107911b00da000412f82612246044420e85450a9609649e4848108fe083c32a841f27a22474318951b0b42547c2b385c30db2364c7488bcd17a20eac4be491d88fe107400082592792044429a806d19c22ae45418835156918c6036800104be09848918111083a15142a582592792120423f820f0caa4f2420f951b0b42547c2e186d919c218c2107cac5041e209c5388bcb175e2f645ed8ec117b9083e20f8769041e434cac18d931b5a20bc5e5863190d62ee21cfc509073d166620f855704c2448c12f823904b2044420e93d10c621664765875911321c041798ed50906110c0aa8f791f063db44b487fc8e6f402c6df8f848c631074088841f0aae097c5898599883e155c130912304b214d40368111083a225420f8f8f17c629c45e58ed51ee1165e1e092da89231494afb443f88a60fdc0aa42ff84a6097c04c42d9806e08120eac65b079d033603585d9019a3bfa035c06b03aa02b416c913105c2024a16cc1d501ce01ac6b9821114360c6a0eac06b03aa000456941d580d6075412d8ad283ab01ac1a182e305c2024c1c1837f09c60bfc11c8d93070207541c2857b03760dcc16c8a8f1ac6550c05b8dbe85b3024c6b9821104ce490c6c9838306fe106c1d88df72a76350c236847b1e724172035c06b0bb23bfc03580cd8bb20d0c41c406b80d64e54066837105c60b6420d85a085b30334005806b20be490c499818f2ad2022419f834326b607e41709143087d0336171806b248655ec044859924ea4a6419f80cd26d20b6433f834304724d6c82f81f9063a15ec1708a6b2a860b341b3849109063c34670840f1d0a220c310859713c63b3475f459797e23f1c5f74491aa86022411c905f08f6532c99884911f1a29142cb94e9034a3b7a2ccc0cd0841165e0aa8efd1efd0b662d080cd80d6175420d87370b32165cabd80cd06ce2292066d2430762022419f834326b607e4036831d00161a443188ce11d222f0c066896d05b11cde171841b00d602242ea914324860ec419f834326b6417cabd81f90e6e2474452804323ca10fe81a843f1e72338482e4737883601ac044914324860ec419f834326b6417c0fc929919c20b84aa1905d1b0240d2185c86925164e8a066ca19139e0334517406b85c601ac06980e706e216846e6841b1c390bfe5018a01141603344e4406b80d6226c03582ff066a0d0c2d080f326d21a4418593eb0d6d0c2e31d847323cd092e7f48e5f04963dca17fd46900d61684a7a86911286220a035c31b06161754170841b12c20b7c166944b00d6550c5bc8b4713e602e4797406ba8963864005848108f60d1c17989551b9a0ecc03587371e8a0bfc5458ee892c30c2c20d833306820dac16f836d289637344b08b3f1e8a3cba4b0c47b186d1cde5e28b4286170c2c18dc2df04cd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x487b8112854f3d4c4488f53107e127c1c2856d2a362c1403e807f01e22aac0fb82a71402088405288831d02213423b94990e16537a7a9cf530b413d56aa4826c9ea70d9c91e449f8a1a127a2a8c65f0aa13d467a38949101d3d3e137929c9e7f08e40004f19867e0002786cf0d0d861af465d4f0d98f61aec63f401b803609aa57bc50b15ed3c1605e8a4085b312042ab41b187ea02449c681b10ac20fd414982d909563c1206bc0490a160bfc06b449181ce124277ec25100013bc6020940a945f176477f47459b163b441de8744945728bc4e78a1d1a5628aa766c41f01993b0667087009d0b107c73fc37101a5393680281551efd38fe0eb831712a537de83d8ea7077e423a6d6c163062536061fb8f529907320c82890609907320c82d844b2095320e85b8447209130de8df8c1a984f011c9c949bb8372535c06992a508f6107408883b513750d5611c800106a92f7e073936297bb3dfc7738293204d2f662298bc5807a05148a983a69787286c02e8942977b417c50d949500b6016487c40cf8a0e4db40674bb7a9ee14242f588ca967f12cc78c4b278282468497c459d8caa1672582c38b04d91c2ea1f82cb0e1620ca581c1dd03c229ba42dc2c71d51166e42d859a935715d49fe88c512320d744d54b01913a579257fc07903ca1b0c29d940906492bf693a8c7295f70db41a3485f8ad2217a57cd0ef20e61dba57bc25303fd051e123814695eb14249c04af38aae461404c46738a0600c41238206847708ec9d7443b8a4a0494982846d0876135c33981970826434a578c04328bd2b6e0698aab86e21682034c06909212a3e12c8000948b33748799046947b083c0444a198a1609748d94a0184aa000212dc25b07150d261a48e76803f375c00f961490ff476c43f48c38002548a42dc8c310b50bfe12e82fe9253074c0c4892893b7107c8c2882f81120262100c82f177a08024e8ce47013126f627f8f5693732adc6578a290b7631d24c2ca1d181a31f463d895f155125b6924896c89f33d5427c8f5107e23d3a463c61b118d25f634a890d0cda19ac48d496d814a06ea22fc45f22f619ac34a49698d6a0e9a4b0cff51556320a4a1c265000124364238694918f184c24142198a5a086245ec5bb17950b6601b933705b1229611c80011c35227e8368bda90fb077c05a919e90df16ac2d68c2690af0b840dd448b8a121adc4868dec830b061424542c98a1e0b24a6688a48fdb3fdc7998edd1fde3f7c3f68ffc8593143c164804505be0b4c1b3809910ae231a164c50f059215b4a9583670dfd1e6e437879b06ce1f9a437c0490a1e21bc9cc96270b4121be2db94b08f3701242878e411a0253347e6472bab0626f2081c103147919f67d0887e8a530844b0444ed8bc60464437433bab0619ac336891b12910c96195838c8207040c1b685288207040c4ed841f16022c1435d852906762bc43958aff02b619f457d80eb064a0d1456d853b0db90c963958aff0206276c20f8b01160a1aec19d8af10b5a14a419285fb09822c0c31192bd15b613b43ff92ef117919f6081841d13b5040e29487af06762bc406f81e30e562bfc0ad81028a5314a457b455982b64a42294c72b15fe0c942fd8559160614a44ed81e506762bc43098b050acb01d44b692448ab30794311832f261d14a620f8b010e562bfc19d8af1083a2bec1c1c15b0d8603ac0f284e706df1d741c743258e561564241887d13b6107c580872b15fe15944b08529064a211cac18af312d21e6c4a143258caa21f44ed820f0a5225842ac8afd06761cac1c183252c3a10f416a8e3e864b2b6c5788af30fba0c941b74383883e2c0457f834515ee07941c1867d1dea470c8fa43838a8a152c2b2889f0706560c4628971930e0dca294c96110fa276c20f8b0106762bc403c8adb068a2bdc0f285290cfa18bc3308535105914a643e89db00f22b6c1a28af703ca258419d8af1083e2c042d6872b15fe056c77a87610f62036429a83c10a5219824b0c96100f20d0c56d496192c207941a08af692c321f44ed872b15fe156457e833b15e207c44a1487d90fa0d0c43e831d06762bc406f81e30e562bfc56d807324ae47d243ec33b15e2037c0f1872b15fe056c03a89610ab20cec578807501be078c2b281090dc61dfc43e83cb0a6a211cac1896995e619f41928af7068a2b6a43ecafd07462be22acc55906762bc443e89db00ea037c0f1872b15fe056c6958af70f5e258692b929092bf037c2d6892090fb0cec578872b15fe056c2408b0312861ed6a2886d1a6d659322acc48116050cee368855906762bdc1c28565113e1ed418e832f0cfa2c0c110862f276e475c35b9071058615d4144891b2486198416d82688f6b0cec57b855913b61cac57f815b25221bdc3b0887f160201d40f2841b15f6038472d46d18ab2276c19d8af70e562bfc0ad8adb06564a4436886f91602169444689708ab30cec57b81e50e562bfc20f8b010ab22b6c1958ef50ec21bdc3a6c15b2a39156619d8af70e562bfc0ad85652c1208841088af30cfa189c954874d0f6a4f644a1433b8aca3d94580833b160621f44ed80f10566433489182110ab2238c579487d9eca2c0419d8b030e562bfc7888adb24ee0f4c579433b9eca2c041c38565068a2b6c19d89db00e6120457c853b15fa0e8c1e5877f0fd2521c2c1932d1609) (ReplayFast.packedGroup 6 0xeac86680f9054e40521e4c3ab083e322c55185cb0fd21dfc3d883c9242a01e429ccc411ee22daa061caa311220e4495e8b530662107c61585390d7e0db46179123083a0ccc1b08c25180a302c26185ab0185224631e8aa3083e304464586bf0a6e3db47b88c412882238c40382110fd6582444885a706fe31e27b8c0f104424edc19a80852c120ab42b8820f0a1626327b6caa316d601e420f85571ec700047364c8d991a0e446164cfd89fe33f2587ca41161e285a1a7c10303c2077c501409381260d3a24fc093093d1a2e049868a9357024c4d5459d812616727abc09329312c060498b00977b024c5de40cf8126033a21dc09308753d1604990628693024c1a44f0f8126579212dc09304b5229e04988a68917024c245401f8126007a1c5c0930715075604981d4923f024c48f4479812611e2785c09321d10eee04983ba86af024c1ab435d81260d724d0c093134139ee0498e7a9def024c7854ecf81263d8a71dc0931c753aa60498fbe9303024c4c04a238126288a744c0931d110a2e049828a92d7024c4b54dd78126375a747c093287d055e04981569617024c5854e818126537273bc0931ced250604989409173024c45c43e181260f824c7c093131d1a9604986a49cbb024c74748838126220a728c0931ded392e0498e809bdb024c6f64833812620ca655c093195520f6049883c9203024c480419b8126066a4bbc09312ed265e049899692c7024c4b1495981262562474c09311d124fe049893e884f024c213484181262102366c0930d990f3e04983ce9277024c49d4933812624ca411c0931045119e04984668acf024c2b34db181265852165c093059536a604995609b47024ca7345ef812617ba6cfc0932af9364e04995649b1f024c9d245f1812617c2094c0930251234e04988d29b1b024c8c64d7f8126458232bc0930cad231604988c49ae7024c8714d638126434a08fc093023d1ade04986b683b7024c0ed48ef812623ba69fc65b08b60e7a68cc0930cde4e9267cc1f7050e08940404cf1999e334c645927916712f66af795ac969354e47264b4596922d2c5a2954d1699113e229844e8f33024c68f85ee8b9b16ac8e784e70f321f943d894610b992b4e0f1922e959f53542b842c984a20b2254bc1e524b92a5646a91d893c739bc0b98f408b2b024c2ca484b8d56212a4e2caa900e62d9a4ddc1dd289d238604988a70cc1228619790fc869b09bc1a6489f883e17047cd898d041e0992436c47b1d9d21260f08aa888fb11f4848470983c61c22417c093274a392c135482982322f6222fc6950cde117a410c3f71b95207e71793591cd118660498619081a05ac7d3883d08e622820b5c40d02d51f46049846d10d91d5eaff91e6848b08e4000944b0eae091412682411f751d5ea258e511cda090c122c2df048914ae049850b143214941298af70a563374add91852182380c23991b91356165236dce5d0e2d113e2288f42843b1784227811b04391a5e34b868689c7078ca299290870b2384491438193c6227c081437f98ea323c2c18c8a86ab094c899415f86aa057c54b832315450d564248ace859f208454a8ac6847f0e144ef89c481270b3c17482eb1a7e0b3c11f8d8f0126364c6b982d31b62207c6c642cf812635cc11f85350422250c049853515a508fe6c982df01260b3c68c8d731ac608fc01f87190e3e1dc417186da859f02b43ab409386aa36a46c98d3f007a0dfc4148d19059e024c98b8d8d05d60b7c6bf8db125ee363c280845726224c64678437f86aa34fc41780ad09c6364c1c0837f26520b5c6cf8cf91b62046c28090ef0ede1f8c5e29325284d138e69f8d930fa2358c27193ad1b451f463e88d92905f364c16780930fa30bac16f87d09053364c1fc8da286ab26ec68c8d9305d2358c28283550072138c102871f0ee226ec68c8d9305da1b6e6d887d31b4509ee2828039040a1c7c3b887c107f61c6c3f086db0e2e1cb4878827b1051207e22b82be903b417c0a847579376024a382c41f105d164e08c813c84f7077c1fd90fb274e09ec414859309621aec8c7870525c11d4e2f593048ea311b40cb434f83a6063c1a746838a4e3c3a340c1f5119616dc7548e7c860711b46cc4025804a00640a48930843701dc03c89ce81630dec058419f883e298a046c457007a0e542f1811907f63d143e080e9178a1a0c340876b0ede07740cf873f0fc64ecc06292f902b248fc31287530eae1d443a581cf103e0c0c046855d04351a2e20f855706ad07be02492be80a3060c345881d217e206c0f78051039d13b601784ec857b046c15e4e23806a00bc01e8e229ea7078487e4f4589f6181c8d187c0986f31ac6588cad186e2f6a39acd890e6a0a52368c6d128b11a5e34b90969b770e5c2668a9a960b0db418f49e5848e4c224d6d309000e1b524c4c9ad07da26224e6c1190bc636ea4d6d06f07ee426a0d8c4ff0361163e27e858e864b07941924185894a0612093c381024d07660ec90a48c6718cca8248d79376235a153c41f054d241e4dd90f88d671acc483456f8ade444a4c0c98112d51b6636c8ac4878f09d41e349a9937626b2050c3f7014126564ca8ed490f73b2c43d8c54909b03342ed483f8bea1c2e2a68343106d127e14282891352579223bcf45020650844f2438583ba077c0f089cc854f16847a980f1054e)) (q (ReplayFast.packedGroup 6 0x38243d68dff04ee11447084777800a1ddc6d947c79b6600143e38e090eef112cacc87770ede1f4c70847c7800a0efc6858e11000a36cc25f87d307f211443b787c9096e06740d28af11ab51b5e1fe9596896b361cad08dda800b00146ca43d785c237221eacde107330f0467d40058f8e36cc280800504ee0d2e2288da4800b0d2c6d987c70732344400284511a5d001669784c3097e13041f588450ed61dbc36387750f421f241eb83d52b3212d400284cb1a5a19fc1cb86d71a4921161f586a705d2344a417c5d529451f1e4178db3069634a46ed83991a9e37e425f87d307f211443b5876f0f421f24acc84b71bea06743e38de9077e2bc467f47c78f8e11443e9876b0f4256646fa867f0daf450c9824399905e0d2c6d984bf1a360e646ed84571bf21f4c1fc86d6873336cc1a5882f1a360e6427a88451b29215e25f83f32b1d0e661cc88611a610e6642b839910c237ea36bc6d70edd21862ec850726ee4da4a5185691ac5215e22b84551bbd0e661cc850104ed0e6604883991bc11b5e0d295a68733176426184bf0dae4ddc33f855b2b9a0e6431e90730f15211622b8276905f15ac9bb8845042e20ba3e3c4bf0fa60fe422887c6905f36ac4178d94908b15ac9bb859f1b5621146798d950ad64ddc0534845883e490c6ca897f105f0ef46cd427787de564c3c282768f5b11b40b5434b905e0d2c20e935e869736546ce882f022236cc3d6834b26d2130c260841d08f61204650957107d640ea1a5c1110b424da4261884506e24a9420e834b193e0fac79648458b4220ac1b894d6905f1eb456d482b88a2115c6aa47ad883e034c07383710836286c6e68cf3076e36541df8d9a814f0f0c6d540a3ac2e103405180a710791b761f695948d970444778469980ea2b4c91581748cc7106c63946578aea16522e6c5cd06623d2a2e6cf2b157d13ae04780911f91031e0638f9489c30fdc45944058cae4fda12bc93b0769052e0618a11150e052c02b825709c23044190832b180a2d4c317840518561b0c27585350a8a152c2e68c2f118a169c2e787f10ece55422e6c4eb0a6a101461580c3142213846088bb10a733be43dd44eb89c230442028c2b0d86095c5438321180a030c50881e3029625246178bb10f761614275875f2a4a17ec6e044eb8296095c54384e118220c84602862f063a1982202cbb109c230440a58a8704ae0c84602832b16a615344a48c2f0d7a015c38595830cc60c7431784050bf6030c50887bb0ebe1fdc3438589183513863d782568673056c2e6425798362a1c0618a11029601d423f8c290ab21be42d28256849f380c122414b985a2a1c0618a1100ea052c61280e106722b4c37186f70f621ca44349459180a30a493b8b530a7a0cc448e824e867330b40618a11150e16ec60842e59276459a12bc9671761052e0a5841b1855052e0618a110296304412b8b5300ee17142ab8c2d0a6e3cfc7364257985a448c0618a11067230141e98a868297030c5088c2d0b762a1a061c0c304ae052c1728a5d03ca107c5c98b79125a10745c141bf8b0e501a0a5c2e50186095c20f814b06562b340df84e10ec61fac20e869889c349148ef8ad106e229220dfc41f06562b3429d86c3288e07040df841d08fe2b0c36e8aca82971074270814b03ca078434c8a490fe20dc43b384eb15a1052e0a587630fd63b8429d8539193d1a667708ac289c3107c56681e507121d8437b84e10e9a3332270c41f159a07941c487610e521bdc03c8a9702f6315c0a9847f0c72424c235c24f0422252a18dc1e502b61d3437986f70f5a1d84235869907190b9620f80c304ae2fbc5a38a750d860c943b187eb1dc210745f342578186015c551815705ca138420f82570636089457a95228637107cb04888b04d5095e20f865d04ae5824a7b831a84af089411182570ae3107470e42e59ee215c40788a01055a0a9c1c382e50cba044444a905c8ae301f427082eb113e0894107834b259d138607883871ee2057c306847f0c2a2a54580857111aa33e40f7c57508cd055e55180c300ae055c1c3841f083a138436581ef11da09442c3882b03ca0c844968c52905729247128ac283df0c749388221054e048444f81ef104d1b2e55b83211ee2312a270c41d02ae03c420f86cb04b60e2c1078a0102222114b0482ad09c20a9c413851307d22f6c29994068d97107420f8ff70d9620ac59c8cad095202f42598ccf1dba334c33792a5022220bc74c482b883e35743af8fa10e6220ac2d385ab23b22cdc64f826f1d2520ae6ae87630fd61b0c56a92050b9e32bc2bd94070a6a2432365cbef02062f6c5f384a90966559c5f68bf30af6441a128cbbb064229d20abc36501e2055c9ed8ead0376215c174889e82af088c11080f104a2044c1c58e770372055c41580f905e20d548f34251844208440788a010d9609440888861116e047c74782f090c303c40ed841f113a218415390cd0d6239442d04861870e218423f815e90c31d645dd8a7510c211fc5f8489f81e2582444f82ac95472ec460d80c3150e079420f8c2b125a107461248918d6e19bc1f045398b0e172a1e4c41f041e0e2c2ab40c3818632349658c11179e107c6458891191e161420e8c810b56494c3f487b1079211fc64443c9883e322c1e492150a7614e2448c41f191631d42c3841d00e203c4640847f1912) (ReplayFast.packedGroup 6 0x2a3c0488d7d1c1609ea048c4f7000900e60e180911a36365400284bf1b4a0fe401c8145034a12dc3e287c90f421dbc1eb87c1034e072c051823b1be1072e0488df30f5a38220a2c091086636540028d4b081a53040e58ce70786355c284865b0a4a065c2a7855508f611cc2eb848a8073346c6ca80910866001421480391aae08ec6ad87c104ee1daa01ccd1b1b2a0fe401c84c3097e13040d284b70f8a1f343e486c70de21dbc6de84c5072e001c0a241cb81220014206805f2a26350c88182f911d2367c23d8cbf0cde187a0e1cd950386114c2268e05039637bc0e684291c1907366ca81c308a6113470281cb1bde001422180911a36196c0ea8693039a09ec3bd872121fe35ac1df81f31a0a2edc107905f130109ee00283bf0f8e34149b88d78838710cc6ca8d55088a35440e58d4b0852070c6ab42778d8e0efc3e38ce726e234e20e5c7ad0121070e00284331b2a346c22180910a6a075434981cd05d63a241b38d370472457c149827b1a7902460e584331a36365400284bf012237e46a781a508a60fcc25b87c90ede069c3e08dfb1bfe17643498d3e8123072c2198d1b1b2a00e400295930f161f240e186d7012209dc27bc5d90d26033a13bcd951a3609dc27b84331c1a215c6ab41c38866365400284430f0a35542228d510386355c1e18ce7077a17946a541c38396001429581c28f0b110c0e58d95000a12fc229844d1c0a1e1470681d50a560dc44a28b2e8f0b365400283c31a0a0ef46f785e588da350c20a87d08a5717ac28481d50cb64744337907d1b5211bc75e43ef8dce2b4a0e6c4331b2a356c2298e108397365468d83ef07f237e20e1c4c3097e070c0e581cd19462aec20e8699145912e626184bf0982106c661443385da0012214c3bd1b2902460488d5a87e712fc6fc8d4f2b2237d2048ce11012237fa1ebc4492b190d2e2848d731b1e155215ec18f037504762f2811d086508ee2b586932be100161f980051b660af411d834b097234846f18ddf08aa351c1748d6708521c5c33983d688531dd42148ddb07e2565225cc34b047600146d98451089620ac7088e0505d235ac25c87170eea0efc36e8966897319cc1708dd0869708ec15e80051b660d2c2808033123a12e417487c30f0a227c2148dff07d60e9c29587730e4219ca3c2c34b047600cc48e82bd0972011c0028e110dae502c6fc452b9b66001444f82e11ba912e61a5823b006636cc25c852b077e1e843e59599000a36cc3c2889f1b5d1e160028e111c0a1b5c3d68df88a570d2c11d8033123a36cc280806d057a002c00286eb0e2e1dac1e183a7077e1e143e187cb120e384470686d70a5628644698df8920f08ec1a5803300da0af400580051b66227c1f58e1505be37fc29588d381324e3a3e5c0051b6637bc44f8df28f8700146d98d6b113e35ba3c2c78100f233940a044b9800a36cc6aa889f1ab50d2e15e83f3000a36cc25f8d211bc6377c342834b0f8a12e21a5c3f31a4236cc0028de31bbe1a1415e84bf069612e667284b8869736cc0028de31bbe1e146ed83f31a420af43e587f9069610a60dc8428869736cc3d095991bba1b1c0028de31bbe1e146ed823b1a8e0d2c3d68dd88697130c26080551b7508ee15e83f3000a36cc11d8d211bc6377c67d834b0f0a3bc46ed478587e256221a5c23b19f6377c1f98d21057a36cc22a84471a8e1e146ee423b857a36cc1a5823b08a2112c4158d051c0a1e169448af100b60164483423b86960af400580050476384468287851aaa0ba46b5803f0dae37e404f8429036605244694785800a384415e803d0dae3bc46fc423b869600146d98785007a227c68580051b6600f444f82bd0f8638545478d7d008214044c18dd5127637cc3e3877b0e4208ec97b8d6e92770af469347c3808236cc01e889f000a0ef46938df28f0b0af41a587850f860ba46a047c3800a36cc6b78d3719d2252c94493410f8a017c6af86c70f8e35a23c2c0051b6600fc44f8d5b184e342a1a5cdb3057a0fcc0028d331a5e338c1fb845124f6565c48e87c5007a00fc3638d1322fa34543e3959c857b0af41a587850f8624ec1f980051a66338c1078d311b660fdc93d83bd2b391f0e1f98d2f022234121a5cd951b661f0c1a580331b66247436b810d113e37e430c83bf1bdd227e280889e92970fdcacb47c3800a36ba15ec0051b6612fc099894b005e1f0c0b98d9510560efc48e82bd021a36bc48e86d7149225a23e1c94b0f863652508c65f07911f0e01781331b6620ac48e810d0f860efc50886d714930fdc6fc86191bdd28460028e111be60fac30c8dfe8f8700bc6d98133105614040368005097e0e9c3b587a1077e10c44b48dd507161f0c1e18e1492d336cc28083a70ede1f2436b95971c0a259e6fc87ad1bdd252e0998db30f0a20ac01e891d12770444679491d9b6614041f980051a6634bc44fc3f712d2565a422cd0507ee342a3c2c3f31a42044467d44b5813e027425a47778e5e1f1a36bc6dd0f0a50e21f9cdb307e6365401c83fb232e36843bb8d951b660fcc01c84fb07f60e9c3b787c90dae1dcc390876b0d8e09dc6fc90ff0f5a37bc6b583bd077e1f1c7068d051af2083c8be449b9d7a126a3e3c4c309824d0a3bbcda51b6611446ca43f3800a1ddc6f140918122130c25f83f32b16215a3bbcdb30a0200143e38df30eee))) (q (q (ReplayFast.packedGroup 6 0x3ddc27f819d1cc6401409980991f5240041f882c91db20b5c13b90310a5d0b267bb84ff033a401480595430d0a0b3416445e584c23cd4091c1230bc9183e09284928bcb0b8404c4599806236d2297c7cf178a3dda295c41b277d147617883650595140e7378f83202a140c02a86d48a2b05cc0a14431807610c2249c98112d636c438a846f092512ae7638eb91e3e386478a84318f021c7c37787170f4247bc21884ab21d911867f78f751ffa18c4799426184c2448c20f939504b209842308ed50432097c2a685d9047214543ac90b90a3914563808a41158a3ea44134461883e0964130825f0a9a176411c84832246106c2219395099a14ac2308b130a2914ae7b3889514e222f45f145158e024a2416a8dac88c3096417f85d9047217142308399158a3b247658fa9104e086482b845702aa3dec7c1856101422f7227bd60b0f81118620f93948247094c2a685492af2096420f8461008e439424185d70246026c68093c11f9a2682230c5d90a9a118420d8e470a9255e4891848304b2150c20f800b1886175c44a87010c72424448c86b688c3094c2a685492af209642ec8239083e002c2e2844308c22efc23d8cdd099a225461f8f2d209a4fbc276c89513363c247658bdd20ae1c8c1d387730e4219cc7c189c3014257fc2b08f7a898b270c61f8f2d209a208434290030572398a091c047044e059c8798da3024513068728e0129290c4e1fd8dbe843313042ec825f047208642218983083e196c9ca912308361334189870116262902189c9830432110c260823904be176420f845b08c24e5426693710a8611ec20d924326620b5c18981d107fe256c15d81550989133685c87590b31130632d85091306276a10cc9830cb614244ed83cf0bb2260c26688c708de086426044cd8a86107c005865b0a12183c41144c189823fea10cc65b13060db41b8841f0836034c4638219161e057c380945d0ea90f3e2a683ce898b3f848018fb50e823ffa260c41f001623ec2ec84c0898708e40aa44c1883e196c2848ded05da0dc406990b90cfe0bfc11c85c50eb21304101870c89830dc408144bf8a02545a200cad30f26100225cd0f504290c16182830f04c508d6187852f046a006416544b7883e002c46540578532015c46a44b584ca09b402e8dea8007000c38440b1800602c2028c00300a10236001808c8917000c8ad44498006432221cc003258110ce0018710839f000c0e7442d80061b3a215c0030e1d10a600187d887e7000c3ea43d78d1e1ada1eac1b915890ee67a08453204d0e661cc89b11eed0e6601f803b1e690d2602f826a860709949a0826c85933cd480584ed1fc10abe1a491e68517393c29782351c2e0aba13dcf0f051109de7ec8e532a7108ee9b485072ae2217c2ca41f5882a076a0f9c2c92249075622d8d98839b159c2d141cb8baa072c28684670ad239620e5c41f01ce17642ea81cb272a0334423826d131e02620e5c41f0f3644c416f82ff0cc2211c31781b781ce37ac00d412da13e42649a48f5e814f11b426340398a12367c2774005836e0d22001c0a70006001428485250cb6153c20f800b007204b40e58919218a034a0e5c0a70006001428485250cb6153c8ea85d7083e002c25c847308f6122a0e1c45b060505160b9811b08924c22096c0050bd6116c23683030f5a10e400c812d23a2360c1dc40038006366a053cd95014e000c01c8d9b223a33ca048c0670032011c0d9828a80070014001845b0386073404881d50cfe36541df81450396211467f84fd0dba07cc3c3877719d507ce002865b0a124dc42938cff0a9e17143ef41cd807204740f941c38006070c0e681f387aa0ef41df8d08839b001422d865b03aa073420f8900839b001422d81d51cfe00e20e5c1cb1bc633ec04883c11bc1072e1de83bf1a12024468541c38d9600e2001c003007200146ee83bd077e381c681809126e201040888e091aee1f1c3bc87890dba502c6fa41458072047608893948007000c00281451a8e118408e4145828a000c01c811b2b1a1e8c39787c71aea072c0e18de102220e620e1c7c71aea070c0e5c0050a12196c9b880912af2461467d8de31b92094c0b98d6709fe27920e1c7c71aea00e46f083c119f645f4abd8bc2828b000c221811d1a8e11246ef411d800600e40a2811d0f461e9439787890f8e12d46ba81c3039633ea0e1c7c71aea07d401c8047000a130c260805507820e5c6f085150a12196c2a78483083e05844d44145800a0b746db4003800611142268443028a04743d487a30e421cbc0e14145877e0ef400281f31aaa00140a282dd1b85051601c820f1779000e001876b0ee61b1c3d087212b1a070a001c005098612fc26081452b1a0474216842b0006001c2668397077a0efc3bd8721039a07ce67382dd19ed07360e68d570122356c7058d54839b001400082ef05ba08e46a48d64828b1ea43d187210e5e05140e1c3bd0f8e00e400281c3039a4dc41078d3908c22ef20e6c0391aae35ec0e5c1112681070e3e383bf19d6339c0e183bd1a11070e00285090cb6024417791851a1633a411c803f18bd05163d1872f0f8e0efc3d48721000a0ef40a28d0919d6142432d80910a4e4614685854f04720bfc27e93af19d1051601e83bd0f461cbc3e387a90e4200e408881451af645f46b680010a0a08e49d741458f8e) (ReplayFast.packedGroup 6 0x1eec399875d16521d3c1a682b4872b18bc58d88a9129214d42a2854b0e6655b44628b290b822c221bcc47f16590d268dd964c860b161491d42ff8d760aa440186970c8e2064351951485531aec3f488172b710a661a28ae1148e448c000853b00f2197c7364261a98e2c4210ed0090f4e40020fec379030610ca0fac2a723b106fe32b891a83230efc79b415781924fa442740ef883e222c0fe841f03ea10741078a1101de155ca5294f30a164e7c4c68c3881df284489181fd083e07d420e86ad041e1aa4240847f228a065c10e815703a6043415480ef158a0ba40dd819082af08e48a29123083a1ab420f80ff022602b4a6c826102ae0a6468f94a928aa264417f8365125633c40df8191205e3fec4f1850285ff443461b4261aa8625847ea94d6843b107c1608f49053203c40618e8112c107f620f81f5083a083c445821d0a4207f210ed1451e2e30fc7968be50f4e0fdc44a94d9200107f610794e51956044a0fac6b10ace546a0d9c56f104d00560e58015083e002c41f4015802a072c20f800b03fa12040738d0103ea15042a385d722660f742ca80990cb624640d991f91b623f340238f39180e080e2628c4283fb197c0fac001002a479a0d9c41f00161aac4258b24826308ac4db4091883e002c2db91a519da433200ac41f002a2f7c0488f3b03661b34356813101323374723847503e904c60e5865f0bb50246005862b03fa024499d40158902072c20f82030032380488e95130bea00640fe86b7083e002c008890f002a0dc42ed93fd0a8e197c9818919013204c41ae900c8407080c20f800b2a2607f435b911d043a01442a0854722ce197c98093fd013211e44d5900c843b080ca8981cb0bb5080e20f806700c639dc99d41fd8d5618b448f414596c60a22091c051083e0d2400d40c58d6e24646eb40518472176413082ff028a048c062805103fa3b245ee8f090eb22254229815502e63e0c75f81a509ed01461718050818b014417180c503fb098404c812300a2051417f85490a9a17642a18239083e002c2e2839903fa1414444871b0fc2080c73590271e7a3fdc0a3901d1db22edc33f80390ab61632101c14504c2176410183f71b0257fc61f4203824601440a285d9047217146df844307720f3c33f820283fb3dfc7218f831e423dd427e83f708a605cc1d38d0f19ea1dcc7bd8f6f0de245fc0a185ed1dad0316028814505fe09842a4854d0bb2150c11c841f001617142eb82ed00720e642ad80c503fa390c7c18f2109fa0fdc22983a71d661dcc33f86f11db23df4171811b0a2a3dd20fec5c5047217642a6854905fe051402882ed0a86107c00585d7007203142ad8d9f04c23524182871b08860ee43f095ad07ee19fc2c540c58ab61f5c7bf90270aee352480c871b07da1f845a4858b0cfe3b62028c14505fe09842ec8239083e01440628bdd0fae409c04595431c9a0fb4796933520310316028814505fe09842a485d90a8608e420f81fd0bae08741829543018a2582182cd490e3e1dc401f81551c1636042488c3e843b08e482b8895208907f62ec841f0016051417f82610a92150c2e28e431f063e1401980a10ab615842b184ef1ef63dbc49785b7015217bc24b95fc80a317142ec826105fe051402881fd1c863e0c7c2803307ee138487a84be83fb014417f8f7e825b0efc7244051828a08e40fe888900a2048c05385c50e361f842c787170f4209842a4854d0a8608742318483083611940968f2d08e6459c00b8940843b051411c80510246029c1308543043a14ac79642c9877e40da10ec2610a9a120c2368f2c83fb048caa140a7889e408a028c5d9204e014411c814511121c7c3b8803f014e12fc3e98123028a09842a485d90a863ae427c849b1315048e1308122818b107c005845d0c1d029e2ec902e80a308e40a288890e3a1f8c38f86ef04c217642a188ad1b7e029c02883f907d603147578f1f2146103418240c587d610c4062903d20821eb44ce40c5885e12cc0fe405191121c743f1871f0dde1c5c39f803f072a3a9c70790b1208610bc45781fd2766031408c915903ba1ae40ac8050814f08e40a288890e3a1f8c38b87a10bb20bfc4cd85490a860b2409780a721620874853412f883e002c09794910b62124a053c145047217644568dbf07d60fe416480a7083604cc17f82610a86107c255830508623a8403a8a06860b3abc85194e50c31029e1648145047217644568dbf0266222438f86ef05fe266c13085490a86029c1fc83eb060a12ac1db8eaf2146126e263840d013e11cc4a043b7883e10c4acd8ea1033a0efc99d841b076e422a182d4910b6213fa053cdf72162201405390a6859304cc2a4854308c652442d885f7025e0bfc130854d083e002c23d903512321adc1828522828b0bfc13085490bb2150c11c841f001617142f282c9028a187c8028f771cc6225476f852f22d606c42ad8563200213bc7e285e70bd217ac24d839a8c3f176480444ff883e002c98481150925051616485e505fe09842a4854d0bb208e42e290051eee402473184ff0a5e3a1476c82e3200605147f7452f9eee13fc0998399040a1c743f1900b0d0a2a6c26789bc8593179409982ff04c215242a685d90472107c7658c5501a640147bb90091cc606741b884ff059255e47f78173275e051438f90030dde3b64aa181408593)) (q (ReplayFast.packedGroup 6 0x243c20d808304ae479a0a6d3fd000905267e786431fa504c64ba832f128d024e5538c68805700ac18e912300ca290420f8a17002a0dc420d8dcd0e0202e40498ee91e5e3b7c9da8a8a8127039c50d8e1c80570c7489180651482107c50b8061002a4b74a9985db0836572c38080b9036e0f42004c0150126176c1b8850d2286019471a800900ca0dc46e691430b4624442b340098012053c18e82dd00ca577a004c0150126176c09880bb06ca018400a831d05d609941138229010a019420f800b06e2143491e914310be38d4ad18443002a01840498239083e002c0ce91f3083624c477b802b19c20aec1d7820702aa1c7c79a8d8b00123b7a098c015083e0c74175947d00c1024e0328131090602ec09885b70d5a018400a831d096a0bbc0494131883e002c308861d1195024e2db806100ca1ab418e9123002a0dc425a815f0a224cac13b406580ca107c005831d002a135c27284df10b90196049806506e23732049c481002a019420f800b063a17544708061012618bc32981310a1e228c1b886ff0ad6082c31681cb029209ac0a68189037505361e3933f23cd052620f81f320be45bc20d8f3919c21efa098c26d20be1472049c31d002a018420f82e90605019600a841f00160c7466b4061863a005420f800b00c2335c0308015083e002c18e8093106e01942e185670ad20d94145406580c2005420f800b063a20dc04981310cc2211c8ce862f12a601940c6828a8263109c049c001063a0262030c001063a026400a80610002024670191e680c30c2c000822d0b6e107c00a800b00c243340e981d712060abc0dd4061802a16dc2ed831d22460d948af87e720d10056028831d2246005418580010132149c20f800b1cae02442db85b10ba6519c1b2885b09de0a140b180610a160522048c01500a20c748918e570616000404c8527012608cc006801702c6018489a809105860a0c09881499cee2b12048c05100020c7404c8527012608cc00a830b02c6024418b86ab0291024e0288001063a005418580910132024c355830f029301441a5860b2309024e02880150616000418e80990456448c72b80910a4e024c86691b701ea38fc8b388d9029a44cc60385270263141c429412fac36299c1978b7481271adc0288001063a024404c8527083e002c1b8857500720d945928289001e44d417882bd06b900560288001063a0264293841f001619540978547063a01440008099083e002c0988051063a107c32a865b0a8e024400080990a4e002cac183a1123200541198e030d0639ec6b8800d02c6018423e8853012644d479c8e77158a080a00ac41f00160144000831d0132149c2a39583123219540488371029217c41ae82c5078e00540a6c2d300990526028831d083e195400583a12b06024400080990a4e572471f90cd0aea49249c5413191960b1c340412f846239f4793957f0b2a0e84947409180a2000418e80990122461428593f70a4e462c185836b029e05240a688cf1cae120c1ea816706b609ea048c05100020c7404c8527012208c473e8f272afe56142ca4091829a0144000831d0132149c0a488cf029e448c2a3841f001617141b8862f0096196c09785b702623f3435b80a904fe26ac48c89951aa6146c048800119c2258427684f0825f014418e841f00020264317865b0096149c0a78547001608cc701868310b6005c16188cb025e2584141885307aa1312185c36b10250ad602887048567089c6d6426190e629fc54040f182b6078c03a85be81b303640788b1b148e098420f85bb13c109860788b1b01b2291c19786c103ca0e347d08b3083e3155c03c8f6281e3098452380d90c4a0ca40f88b310a6e238c1e9899f0422278440387eb056a2c2407882b30b4e220215ac0d9065207c459886250a6e267c40587671dea2c6c3ff874922564464ad741f181b205641bd841f13c221a40f1830b0de60adc89581f10d361b0435c8b1b166a3d94584810301be0a84216826f04e205fcabb8b1883e3036420f89e110d21be42d2919b16363d9458480df15a5007e247801e81b32ccc06c8a47083e278403a81e308fe2cb40ad81f08533242c2ca41f1883e278420d85bf165103665998b3101b20a6458d86c3148e0c943b086f7065607943a6837881b32ccc5238b3105322c6c57082b501b20c7419e8ef516221d843d8847f165a48541a640d986f207c415b8b3105322c6c52380d9072a2c448eb821104422c2420e8b29236a54bcb26439582b6079419086271dea1d8437b87b110ee05ea06cc1f1056e291c5988299163607941ca8b1106423bd43b080d90e96169c2d692a90a522c221caca4702b60a6458d86c323ae08841ca8b08869b107459441f196620a6458d86c3148e0d341908b111ee211fc5848b2d02b607c429a8395883a420c59441f1948e2cc414c8b1b069a0c84588847f165a12045958f7116120e540f2841d165207c40369088869b2cc452382991636079477a87610eca1d8c37b879d0fd60d34588847f165a056c0bd806d076e14d4a49841d1612593459443b781b2225c2d3880d16110d36523829916360d3477a4395948e0a6458d831d067a3bd4588834d8ec21d2c93f8378856b2ccc5708b3113c2291c03a829916360794361919b16220e5459a82b516120f642d2876323b90ad619e8b1b0442475c15b82c31632) (q (ReplayFast.packedGroup 6 0xdb45548015157a0dc406c835b094a2aec883857b1c4a2ad420e8015157a29c41b68aa901b2389455a91df0ec61fac3af87310d86273c14a92f104de46dc541435b94e20db45548015157a0dc406c91df0eca0d6c4e780b522410d6e1ad836d1552005455e837101b2477c3b187eb083a2ad42d5888108fe2afa1adc36d1552005455e837101b2477c3b187eb0eca1e743b087b11572107455a8ee1242a0eac52c8a931ee23d6a1a6c37101b20db45548015157a477c3b187eb0ec2200c3098abf0bf61b0c29b86450d4622020c2c47b15710606752870082bb1d8c3f5875d22561d9437386c30b5a2054970926d07b1005600a92cb002a4af420f821b14b22afc29e8f63002a4af40ae8ab7083e086c0448181224639ac731834d05c6113a0c0c015257a0574241841f0436022452c8f65150647e4a3f88551525057652c8abf0a7a107c10d80151eca2a0c23d8ab9106a131200ac4c5083e273c0708aa902ba2afc360801503ce06041d483ab157229c449b80d906e211ec5608ab70f7617fc3b0876510061b9c3248109152601b405d8e96830329c420f89cf01c2100c554815d157e1b0400a81e7126e03641b88ac10f761d94373879d02123d6c03685b700122134a91415d883e106c55a815d155206141a189cf01c2296410d888d03021b7c34d879508160eac1a4c47f1571061620d815d002a11fc0c28d43259d06164e8802682bb005423f8ab9083e273c55481e708362ad40c286ab0c5e364c549815d238e16fa0c2c015030a106c18e847f15722aa433083490b6e1bb41ad85672b650d2655a83ab15063d6c1a4879f00da1cf424380988693107c4e7841b07b20d2455a4185802a0c7423f841f0112421c04c40159552221c26385470a82005455d89190bae165200ac051083e086c0448a590a6a273c0f3888708fe120432f8ab9156e026410884db15821af43328743002a03640c294291049136e2a08061297e0a62263caa900a23d1c20f89cf03ce2afc87e87650dce296420f89cf111a131620d8ab4852b02d414a44ab86e200242d0449b883e2aaa249c1e703c62aba248c38f23ba0a0a23ecb3b065e292a23cce631b7e390a232c52d102510c67bb8e4307863e02183c307054a076a217c50715e5103e317854b118907ae5068a7d17fa23745ff40c5881e03120b1c163203607ac7c18dcb201107ae17e8dcb03d6400436d8ede85fb3afc7bd8f7705fa1f02216c3030001041e2f58956806b041c76180351e4910a62db85b30b6a3ac4a7744278c5e23fa1f9c00d0cd24fd46bf43ed90860bac42182e905a61fb21f5c3d52245072e0e5865516490f9e0e5837287bf047c46b88b702250f7636086bf17a50f5616f822e877711ec5cf422f86823c641ea83bb0472512c199836b072224ac11743d5883e4f7a1ddc41d0776107c19f8e291686401c86d8b4487770f54789833f00020f541b083ba87ab0cfc78c83d5083e0d042ab83dd160a31746ac43dd87aa107c1a085571ab23c649e691650722380c40043d5883e51a21e7c07913ad0f1e82a81f90c75090e5fb8a7b141603c45f540078e7e1b9417a824321ce001c85443b78a1204c21d7c03f1c150e9613680510cb61424aaf43a18cb601845ec8d191f250c4e149831286f711b46a69491264e0ecc1ef91e486f3142c292813086bb110caa1917b12c10d6e34686b6869b0dac7d7434b816e02e4081433d8b9645247d5429d883e141ca51829c81ab035444e8976864b18bc3528858862b2a3c2c8852727fa310a0dac1b503b50c2e01f8e2c858f00f401d93e08437086c73242bb89ba135409842afa2922b4a14ec5951b1e04c214dc65501890a2ea1e8bb485071b0435e8cda84ff188c224427ba6a21e02119c2931ef508c60d280d8845b032445d8e76845700648b74227874a4272105cae315be559c57542078a0e57aa098c55500a2153a049c1310125080e33d831483e72b246438ccb1a56331a0e5c9870b2906de66e8262831b1b9439f8d352529058e7c28dcb201505261a889ea81ef3d3452740ab94ce4b4453140658a4a018657a805123a900e632888b9007100ae1f38ec480372fac539832f1799002618e912302c6107c0328f6700c20054015837100120d94042801b0af648f40558149287a037c07b8a6f178e072c40d8bd70cce1ae41be86870c7e10a42d7841b179903de1be841f1ece0c74733832f14da29f407b87bb0cce084414d875d1daa0fcc3118a7681570c74891806502c6018400a802b06e202140db401b80c20054015831d00120d94042801b26164b749839533083e063200dc01502c601840158371063a448c0328009010a006c1358211015629bc5348e6701ef29bc20f8f672aa21d74895841b236a29ca055c371063a448c0328061002a00ac004808502c6006c1358211036e107c00592dd04da082c26d8f67065e2eb406f81cb0e760a748da826f179a03dc3ab80aa8397107c1f78f66836f107c7b38a7b17fe2f545da81e30ac9006e18e92dd260e107c0059289003645f41788513058e24520c6ca1b04d609b4114820b041a502c2bc863309b2479a0c4d02f0c8640aa0b1c061002a00ac1b8831d00120d94042841f02c6099413682272512286c921905f05e20a0c1878ac51a1a175435b82bd2299058e030802b063a0b4c87982b3083e002c03080150416) (ReplayFast.packedGroup 6 0x105620a842087930cdc44e418d9c4e3d7475340d782320bd40c640d1883e034c20f804901a20b7c06b80092486548a0b1d0071e6a402c7da82bf1fc1029628582df15e50016170865f0116155c19a82e3079208e441c848d05be260c210840324ea550c0528495093e07ac78b86e10a4a10340028ce102c5127e32f82bb05be022c41c855704720b8c1e482e1091a108493a9543092a0d944b68983098e591224ac0d3112a005406c84952992055476540a58116197c17183c9091a108493a883905be0dc48a28b61014a034c36c82a5912a08f624a8014814b197c045883905c6451415d849f06b21a52045c2e300a2107c4c1808b014a581473140a5930601442ec808b083e197c15d823d112a02946c0841b224d08f64c182df0b8a1764028808b09c6107c11e96051ce108f605284bf0eda1f8427096051cdd0296b028e6a81430feca0f408b8cbe0aec4c184ab09b6029415282df083e17640509005130612ac26d8f5917ba022c7d495431efe08f445a81548143197c15d89830956136c05285d9083e0b7c15290d906a602847bb8fe11d96402c8048db90bc6022c13d8f348143260c25584db0cbe0aec05282a51eb217642e282df09c630fc82684c501410a961528b1689c700cc01f8e4289b7176416f8f69180d1316267801289570b7c25585d9158a260c26284c7980e1b842928004898b176473c44ab80a2176420f82df0cbe0aec4c1892f226e209c10d8f08892b2f845028baf12be2f8a13acf451f5d009613a8a9480230044012444f86562bfa0c5c1d10315111e45c8494806b20ec01a42838d860a0a200c03f0b310f8e0ee8848870b0794450435b85d20bac7a1434d800223921a4c72b0d6d0c1e22b8af88317062c49442ff917242520d7ce3b11dd033e0678f452511033e06780431039033e22e82d505da0ba4066800b000206bc944805d1286014406786550d22220c2fc8384835f0ba40668001251201744a18051107106168078fb7202e1fec7f141498e4a3b7209cccbd17c503de23b814914ce28ec07b8a5901a604e459f40f781ee06120a4c08901a604e47758e212c0a086c03a858913f904e609c81490baa17644269122829302242d0831f055238aa09cc0890b8a155c2d0831f1c563c7410d8fa3167e06b205cc1af169a02e4576841f029102e65bf8b4d02720dc45328ba90b120bfc5d2841f1eca27ec5aa80b901be10045ca847b08362e740788b8a85ff17140d7c06b02730bfc5b98ba502722e540d78ba914ca07945bf8583095a0c161f19524835f2dcc17f8ba506e22bb48ef87650e0e2dfc2578a65035e02f45a6413982722dfc5b982ff174a0dc457691df0eca1b9c532830513f626947d5430596e60bfc5d2837115da477c3b2879d0e0e30ec20e847b17162e742d591cf075638940e3840707e2473209ccb7305fe2e943618ba9027229940f2838f0ec61fac5bf85832a4a172c2d58135171610744fd42ff85fe2bb41b88ba914ca2dfc5b9841f13f6079c5a680b9248a1d9437389a502090bfe5a6841f033a052606989fb016a299404489a51c4104e65d48b7315da2e945328139104a1d8c3f585cb0b062dfa09ccaed16e62ea409c89fb083a2e946fe81e5171624b45a64139974a34ec6fe41358a6e01ac06082af06e23e8c07f808900ea02c45a68585095639ba058c0752ca20724271406ba246000e0358ba502920dac001406b81620abc1ea808906d6000c1708e2f0a6e2692001c0b1055e155c1ea8089035a0ccc16f836d06c23e8c4728139026a000c4d28ba50b0a01ac737400387aa022429b88db11be27e41548b5f16ca33bc72181830e32000c38b80dd01b61b12157ca630a6e29920a4c3d5016214dc15483d501120b8471740b18002155c736836d01620f5418e9605066601e4769814900ee274a0a4c07713ae05244e540b187aa0c7415480b114ca0ccc1b68a5314ce58140a4c6250b0a3f1a058c3d5134a01d40a483d505521afc18e833315f627a41b089fd0162199c4f5414987aa0aa435f831d0d461a7c2d585ad0c9a1ffc3a7807513ce27c48db927504de084447189e91e160c1c1ac817f02910aa64a78a62852b052c06f82af25e102ee412912d10e900560c28ab7052a2b0400a8abd14e216842c282a914b214ec17f8abf0aae17fc8598483060a1fa4401887101761732182c015157a296429d82951dde2b0217fc30525962aa2154c2a9068a005455e8abf0a6e0a545608185156e17fc1548a710b0a1ebc17f42a9852a2b0400a8abd14e216140c28ab70d762aa41828abf0bfe14dc15488030c8a1a7435185c90d0d0c165388305139e107455a82951582005455e85850b56494ca9287ef03821e748e78348860b0a545608a71002a2af42c285a1030a2adc35d81e70f761bd4aa9875f156a1a7c2d385ad0fee0c143438a8308a2111c07d847f11de41da0c2c185139e0d3455481e7002a2af41ad8481157e3d1c3808537089e20b4541444f9d4a10821adc481030a273c00a8abd069a2aa433e8abe869b0a545608015157a448c18e848108f62afc55c86231f8e16145384185802a2af420e8ab509022afcaa68184852b0db45548015157a0dc406c91df0ec61fac3b0880310920a54240847b157e2ae429b88932a9a22043c8882d1e8e2ad434f85a715060d9c07d92a11e9e2a8214acab7069a))))) (q (q (q (ReplayFast.packedGroup 6 0x12bc1a180bb0cee412a05dcbe103c205dc1d189051ee202ec5fe8071067502ee0ee8bd317c205e40f084af14f204ec09c8bf5104a02ec3b0875d03061eac3a78bc908b2063c0b241dd82ee2f840bc81e1095e29e409d813917ea07740ad83611792463c38186f702ea0d1403c8b4a82ef2fec53c81e102722fd47098bd30c4605e409d81dd02b6082c0bb86fb1012527c1b68bfc83c307845f794a104174fe453c41e197de05e45f08a7902722fd40f08a0900ea156437c85a51f5507862408bfb14f204e45fa8d2b07d62f4a0bcc17917f6040c5f0837117fa0784256948883c305e45fd9489129a2f820dec3ab083a2fa20bcc13917ea29e40bc8d2b17a505e61b58102827329e409c817908f60dc423f81bd07d628220decbef17fa2fec2ff86b903c601d40d694c7178106b6194905882f311ec5e98bef02f204e41b88bfd0d7a07941c7875f0fee1d84401847f17f60cbc1c9417982720dc40de8bfc8273040c09c8bfd02f22f4c0d68bc1064211eca5d8bee835b06b45fd813902f251cc1b941ad82722ff4081817917a6534c0d64179a24604e45fe810306660d045e08bfb26c206b209cc47f035a2fec081813b02722f04194820b0dee1d847a9836d17a504e65fd810303ba0db45e983dd13460e3c252876117f21bdc0b38bfb020604ec0f0866f06ce1adc5e485a700e228240bc8b4b066a41ac18c8bb30422205439d8707027212bc5f041398206060c09c926484170ca44dd41e1820618e43168bc117f60564194836d17a63d4c3b086f7242e06b20dec4ad17c106b623d8bee831f0adc16192d7179105962118425037a2fe209cc34b016a2f8207bd10501ed04d6956813881ef2fbc072d10517e6160c5ed406b80d60dc40b280e5095a299c4fe8089074604d2072c18f01ee01ac072816514ba2dac4f981ad172e11fc5c78b6b0d7a27cc52e80f123362e0c5ae841b0c5e2e4c2c182950b8203ec88881af093205ac70f418f86d601aa09ac0751cc503de07280f7172e12845d140f7895a129c5c840e580d60dac0c784a702ca01ac24080b903c2039407b8b7108f6160c5b686231f8d03de072848101721ae40a78365026a03dc23d8b9b0552347207bc48101721ae4072814f06ca04d4105847b13ea14dc07b420b890202e435c80e5029e0d941058135938e29840558a5514c6079c15e838d0cce02b43ae93c31f724bac3a785a70ba22942072c4810622160c18880e5017204d40448557045a295c03a85a11d5508b61978539149d0786035818f02ca002420d847b090202e435c81e1138e27b44f889f503ca51643db87670719078620d81e114ae296c0709255149d078620d847b090202e403a81e116d234745c241e188f6120405c947b0b762db20c7c16513fa063c5ba8481017216ec533418f890202e453389fd08f62e7c891831d0ab251ec37d8b8d1012106c2174165883e05940f0818f045a12b4849422d883e3e8a0c7c1e10a6a0594035841f045a000423f8b97083a12845d1818f04ae0abc2d08862855f107c18f41e182ca0fac20f81e1017211fc20e822d172e2e9c5ba8b9f171a1b0c1d183ab0b560f143be877f0f2a1fa420383f10b8d08b620e847f02ca107c25680c3172629745c78b830b0602520f0c16507d6107c31e81e1095a030c5c98a5d16d63a7c2d68583230107861f5841f174e299c4aa8b7482cb0fac20f8481017205945d38a6716ea3e8c4aa416580d6120405c83eb083e129c0b282af018211ec1c287610f6214dc5cd85971a39059624080b907d6107c0b28ba114c225545b74165890202e41f5841f08f6063c0f0833910f2297c055862307762d640a781bb02ca10dc11643bb9f8e067a19cc6b9070a0cbc07b87610ec62e6c40187eb0b064b1a0f0c41f0aae02e45b885a109522d0207bc62303ca0cbc6e2406b80d603dc1f5841f093e0ce45ba8aef174e299c0f091df07761d8424087b101724b6c311812f1a3a0f046e2433981ee0fac24f84b308ed03de24f806b067211dc24080f68673127c03584b30776120405c89fd01ee2dd419c8a66893f01ac7ce8ae509662e5a23bcadf1476120424f8d2b017110be4498ba6867301d468e409581d60ce2035c06b07d6107420f8095095e11dc23d8481168a02e42ab84ab085e12a2255c41f033e42f45b844a98b0e14dc815447796d62e4c5a38b8303c224b2217c41f26d20004495857080d701ac0699123019a2252035c095095e11dc03589f316d62e4c3618a5d00ea47dc5a3406b812a12bc254806b0902022430d842e88ef11dc5b589ed1f1211ec52b8b6d01c6106c5b4447788ee27cc05b8a5d0b7602e423f8b8f01c6106c5c1447788ee271c24080b90d82106c52d80e1126e293a23bc47b090202e41058d2b13e906b62dd80b880d72e444fb80b713ee06b420d847716de1204035447794c2082e2dd8481017106b64fb8a61170e038c23d8b98812b025457284a115d206b451d8613220e15ec1b68adf145e252456e832110d6269c20f841d041506b60d68a3a885f441c06680d3085e11dc79741ad835a276405c85bb095506b605c841f15d606b41f5895515bd025651d84810172131c20f847b098a2bac0d6841d15ce1afc04a8ae2898f0db405c89d9147616ec56f44c5865e12ae1b68ade893f11ec5734495a9fa0002246c4b324c250aa0c6ce8b0319) (ReplayFast.packedGroup 6 0x8be20e8cc083eb082c66983eb19161af456681e5045a030c0cf838d00f21d843ae86f710061d3c3a68ccd03ea334484992b302f61d0c3268c5702a6071410886212c2651c463782b725a907d61058cd3045a0fac645819f159a079435e838d0ec21bdc3a681f4845b0c741169123191508b6566832f19a22b340f2820b19a6030c23f8ccd083a056c66080eb09ce1d74922420b86da322c1b88b39159a0794061837d083a3304075822d199a056cb26879f041610aa116c0c301d616bc0388acd03ca0df423f8cd10d8208b4667866f0d6e11bc31c90d50afe315c0bf83cc845b03943c78bee845708b41158b39146601cc19581e706e249ac669422d84562ce45198073065607241b8965119a508ae0728a33016e0cac51981e7045616941ba422b946601cc082421d816e1232105c18306ce31ba0fac47f199907c69f18056819b550c07240919d9a03340fa850d0b42135c26980910716107472882e1078e0444237847b1e7235140f841f58b3e159c2b582e326d203cc04880cd0716044417083c708f611bc79c81f199c20392048c0cd083e02420e0c00123cd02460f8809103e228bc00082df045e0a9c18e857b279209140cf81c103e907c624d81f083eb293c5a08fb1167902467e18001221e02420f8c551254a16840008691083a23a48f340e583e203944dc801503e231d40728a2900ea04f465686c303ea03648fb8bda83eb03945148075027a32b40f88c750d86008c1b88cb103ea466c625862f06ca31ac3dd86670e661d943ae8c9f0dce1d3c56983d9038e052c1a885c104de41c20fac3711962039451481f118ea04f4656831d0161039609e8cad018616b400a81f118ea03941b880d9154a14d429b8caf08fe32a41ca8949189503960f88c75002a079409e8cad018616b4072952483e307c41f58a2883e304f4656802324ee0d146258caf03370f4c00a413d883e28a40cd8c75002a16ec09e8cae8337107c514801503c601d4011912324ee106c18e8c4b193e4a8c915913e811714ec49e402381162de400a92cb18ea008c514841f018632b42d6853b0f71008e9658c75004632b409ec41b193e03c423f8ca880470cac447844f0046052c1089275193d022e09e8b79195e107c51480770a7a000400a8f630662022c730413daa5a2de40f88014825b07748938894822b25cc1b94065825a1bc40a08457007a164c0328fed027a045422681f51ce640fc0e182c880cb00f4378813d022a066c0998721028207d4226812d0886019416d82d1043a070c11583a1041508ae22183a10491087674e8f290812091c6a4420b9a9239120cdc6f1028204ccaa1412d8002019601e86f10282115c2c9813300ca04b47f68f3908ae110c21e846d202e0ef4816412d807a1bc40fa8593025a0b6c7f3412d8de21c8411c8d4903ea3dfa063c4670c2a015c25a40658de207d439082391a92019412f8f7e80cb00f4378859303ea05042218457089a1c8411c8d4900a2031c129825d025a0efc22b813300ca3fb480b850b0dc21494408837b1e71019603282db206d04b673882db1ce5031e0968fed1f3e17dc0cd80c6825b01940968f9683eb114c0a041b7ab6206da0eec1dd0f79031651e820f0842096493a81f5045603120fac20f2486097c10e81f508fe082a115c20f2486097c10e81f509ba151411540c584b249d4107924304be08740fa80c50902082e15d822a818b018412c9275041e490c12f89832246031410e81f5001601b429a84830a962254418820b07cd031610e898303ea083c29a8089151e097c891822d0a96151423f86552b62108493a924320be002c03680c5112a24cc1059032845b083c044825f24862a3c10e81f505764a4c115c287158a0a9210ec20f2729082ea718ac502722f2c5d7956d140907d6107800b03c3141ca51823a83bb360410e41c19da23cbc218828d1c71067e0f0819f05520004735419f833e0fac5b8419f833e2e4c1c381c103b9067e0fa819f06ca2d920cfc1c1017207d41b88ba70bfe067c1c3831103ca199c0f08e9a83eb067c0e080b90d820e1c1888aeb299e2df20e0c3870382120423f8b9b172610745c48b7d075601ac1d1904b281e14b483341dd817211ec25541c1838211fc5cd41c1863a067c0ad81c10f6e0774909833716bd07860358b7c83bb0eac20e8b888383067c0f287670dfa0e3435e8ba709020dc45c9945715d506f631c81672122363446c419b88da08ac981413f8ee602d409f412791d6049c419418f9a0e066a0bcc3b3076a137c11540958d560254239841d1b2502563558179012a0a7420e847b054e107c013811107da3fdc7f78edd07f23e3a0bcc61b16c1025630d847b16c20fac355841d1b260a741b88367012a107c1f5818f164605e463d418f883e11f4a0c8179883e110c0f080bd23ce047454840958d560a742bd86b1012a05e40fa828b02ca2a144968e2503ca28fa0bcc18f02f2303a0c7c6b103e905e660a954d182502562bd8179054e15ec04a41798b5a293490481770fca040c0e081e522560a841388a42812b02540bc85371f9e09c48634179953e319c3688c62812b2ac46498095190905de2d6952482cb307400a8c0d1a56308209ccbe102f206740f080bb1412034c91040bb82722fd453c81dd17a602ec5a5832b037a0c6a05dcbe103c205dc1d181dd02f2)) (q (ReplayFast.packedGroup 6 0x3bf417482d31f7a3d0454c82bf1fd50406048964480530084107841f027200a4080902b0a6e0dc4081841f0272031c72081328203008401483710206107c09c80c71c820094088820f01220404099d209176904060a4853712aa401c81283f9002900a620f813906da04441078bd5179614dca4d8ee88043031c012800100fe0444087806d0af600a41b8836d1c82040418e81f92c8a10740998f570042550c5e7413388f60802010c57b0222031c080964503f200a41b88025000201fc087806d083e3d5caa18bf112ba2eec0108a748203031c0148e41000215ec012807d0472044410783670266580c1f6911f11e613cc77e82e91c6e190c1b8867f0af6441c20e95430a2e13243fa86c90a7e161c00a8ca701b231b46108cb702da05c46388100826700a4038857b004a044420f841d220e2d8434a88910cd604cc7c7835d08f60392099c57b044d00a62bd80c7022204ccb22841f027204a4088820f00523ba2099c41f026a15ec06380250222083c0a480292c060fb4321911e8053107c09a80c7004a083c07f813902523f3c8169007011e0fec01485ff17c904a629b8134818f0094000807d021e07dc094819507be0a9c20e81210222209c063896101ca11ec24080151e1e054c099807f03260fac036841f1f1e053c06c83e302ea1bdc3b0841f05d212445908bdc8253043c000807f083a04840fb807d083e04a445b8f0f08e2532c0cc8441276e1e620ccc1f723ca12743568575101a0a120cac111083a0484153802508c6047e79c882701c9031e1538025018e25bc34a40c7804a0a9c03881f70002083c20f8fdd044a3bf4289883080530fec556402585c60bb401280c7005206646f2811f04160bac0ca420b87220d841424195832a083c0008265023e00a40638199004a337c03e807f021e107c1b98d850d660d6420e8f9b0d6d065608f8025018e00a40cc8de506ca25b208fc029018e06640128001041e337c03e807f02220bac4988111158a448c10589d4818f0094000820f0c360b5c0638e41090643cc175868f0969031e0148001022201fc087820f19be01f41b8861b1eae01c41b3868f22be12744138e5d006b09dc07240298d263952012c0250c263952012c613259600041078cdf0222107c012802905d60994176803508ce15d41ac896d06e500d64738f9a80530bac56240258c26185c9658001041e337c03e807f02220094175826505ae0bb46c28a451c964e2c1b9819529d22254251402585d6184c9658001041e337c0888265042200a41108225004a3e940404029883e04e413792cb125e209c00a8f0d175e2f2c2d681e5053e44ac1b74025818e04440878001041e337c03f807d0052047c01a82651f2208e407f8025267e08dc26e8287158a225411640258002083c30686150049031e000820f0c1a18541178025804a5614063422f8002083c66f8265021e01fc03e80290252044499f823709ba0a1c6c28a9109d610741ff422d95224d5c4df420b822222520ccc00100fa01fc088820f05c60bb466f89310002083c1718cdf0c3a18441758943041608a427782d722460662105c2eb05c6185c22180010472044489184cd112a1c020ccc001041e337c03e807f06e6361433a86791c9609f414088bb0969007685c81990ad64ddc00e820a8457066485c856b01da044c00ec22b2172066410780a3003908ae85c819904320664206841b018a00767f7821d07f2007210ece8320a5086692183b08417066410c820b013257fc0134219a17206642b580ed0225082e7c38420841301cc5a14183858e3c92030c65b05c601841758509018a557a030c0610a4e060a0fac41f1482161c08541dfaa6211820e7c62f0fb9060e10c8098828b4424104413d827a001415a413d883e0dc406980510a4e018420f800b0bae060c2ec8367028a3c9c0e78235058a1adc337889506ba0b5481a813c839f01442ec8145000a149c03085d703be2d8434141458bb2149c1b3800506da01440e782bb0512457c0a281f52556209c8798cdd1ed507d602881cf0a4e0aec1448145061a3c3a0efd0cd16c238fa0e7c5d7083e002c14c418389be139426b88412bdd038e56680e3033e07d45198073030633441058327039e334c35c822d1672077c84990de8417038c0cf81f518ae2b3411594c71915073e071819f03ea2b34115836d1915060e071819f03ea2b3411592cb1915038e0718c6f043a322c566822d167207d4519813900ea0d9c66986bd23ed038e1168b39027208746458377159a082c0fa8a33016a077c0c1847f199a056c03a80e3198222ac4768ea50296037c0e786a0843b0d14105cacd0272082c66892bd19160cbc11781f51466322c3dd87650dce08b459c81df119a071c10e422f959a07d403a8a328417334c1b6820b1915087610e80e4845b2b340fa836b191608ac0cf8a3300ea0dc4669822d199a08bc3dd80f10eca33043738ea507b2052a117c1f506d6322c519837119a61af48cd8c56845b11fc0fa836b191628cc2dd8cd0841707d45198cd10b762b320fac22d041608bc0fa8343027216848828ffa845f120c5668cd10416334c1f58c8b0d7a079411680c3071a1d843b286f710061e7411d8c5728822a5c1e0921b045d08ee11d81f5066a3b5211dc20b19a608b41f58c8b0d7a2b340f2838d0eba44ac0618211236a) (q (ReplayFast.packedGroup 6 0x1c403f802708fe013404d802307d61074008841f01161684a8f83710456025449a80bd0c7201f205ec8830b41025620f85a108f60dc49b4852d08e611b4460815f0d4a3ce2045c027009a01fc04d80230022107c327882708ea11cc20b81d9088e076a013c04d00fe008c00880270c9e05ac413402780e2026c20e841f0b42547c01380950905009e011801100fe107420f9369076624d403885a106e2026ca8f80f3086a15ec013804d07d6120419288a7108e38cc46488ed018606a405e9209179d01f67828754804f01340388023083a107c013816b07664da48274027802201c403f8026809b01fc038841d0022013423f848101ca02fc03e808b004e391c1b1817904d20bbc5ad40bf809a004420e807100fe11fc04d83eb11ea3a4203ec41d07d6026c03f804d08fe02fc00a86c303ca0c840638c4d180601f462440c7883a01fc038801111e902fe00a841f18f6307c6528cb303ca0c84075815b189e139c4a4875d248a32ea026c0bf083a0fac011804c817f005403f80710136008c1f5841d0022107c86e83ed04de031c05f852d004d031e63d8c1f194a32e40f28eba817f02fc77a8c0d18e631f461e8d890d7e14dc4939440817f1d747d0912b1842362465340bb8d860f745ea407f80fe0aec9bb807100460fac20e801102264ef407682e5104e013405f407f80e2008c20e8011083e032477f80bb0aa6310c03f80c68193032c2a2854b01de01c4008847f297a0322065c5450a9603bc011841d10c21da42ca40c980c21654240891901ca288c4b040c780e20fac7a3841d101e11fc00a809b0022107c29a806109025874072843d192e01e40b7819f16ce2ddc5a88b7b0d86420a04fc5370a7602e2045c07101360fac20e8011083e00540458ef316cd022e0f2808b033e307c652807901d6396c659809f22561d7487e847f1971027e8da821304223b54627408b83ca3bd43b287630f3a1fac0458b7716a2593444b8b7b08fe37f2045c08b1dc2306203fc11301da209a038c01100e201fc32c865d090211fc04d8023083a107c170809f0f323a040ec8ce10199027e20e802305c2196432e848108fe024408f8b0b07c20f941e48d8c80ff0b84171807e8137008c008910e811f3a8c641407f802202443454023804601fc20f93c70022023c8f340938b060c12047c41d021a023c06580c910ce39da047c41d1c8e008c048807f021a0fac00892a5076a20f417c847b01361e5c1688356804701fc1f5841d0022008c24d8093011e479c95282f88127008c03f8a2e8047024c011853500fe0fac20e80112a42479c23f852d0766203c26e812c8047024c03f83eb083a004404f80231ff240ac4c488fc8047024c04f807f021a107c160847f00c212040ee8e8112c2008a05fc011188502ee23f8196813f01fc20e8011083e027c1f288b90aa618b40b591e68127107c03f855707d61074008808fa3ce1194a91407f821a004420f807f011e03bc05d80931fba47641aa85270446235c05f82bb076e180a05fd4bd039502ee047801100fe52f420f81e08127024c23d807f002202ec1318049297a023c9cf80c70262024c06a897703a2341c15d88f90a4a1074893913701de0434a6b80ff23a2397403080be81ff107c07783eb00220e7c08a8db11e72057c62140d5802203240c5816112b1024e047807f002202ec9cf80c7083a0aec893913704c60124a5e83eb012603541698202812704c429282bb015a032477d8365188629041308093059e1c040fa82710e69031e03f80110176098c024808f01de043420e847f05d64fa417482d312b2475c44e848111de0ffc05fcf3903ba039205dc08f01de004403f94bd07d6149c05d800d019608dc05f840f12e2560a05fc08f0a4e0edc05d800d046e032c023835501de01fc08683eb0602441c1848367031d02ee047852706aa1074723853500220fac05f84d50a9644dc06392a512ee08dc0a98167062a301c20f80bb02060a2c581882d17aa2f443da8bcc818f023c293810d02ad02fe047852706aa03bc008807f297a04341f5841f2abe055c2938d07254a25dc1a488bf12e1023e008807f083a26bc135407f802201c61c5841d00c20b7c4e0404d863a00443808f470a5a443c038847b21e618e416a82d3260e01340de4071802a107c0388165196a31f465c8383194d01f61b4838e80e30cbc63d8c772a9a31ca014c63f0c82190c22440258bc6001c30040219b464e0a008c10f018e0094107802100020d0c49190cd108e337c088801129fe2524314862b0c5a12d410682e909de1204aa181af12fa56940728ecf19c100460128021041e00041a1884719be0d14063807d00fe043c6c2801106e60d7c23f81268023000403f820f00420d0c66f834500fa36147258025108e248c08880110691008601080c7004a000411c8111021e083c20f80ff005216847e8902b1dd6023c038825b07aa2804b228f83055a04e405f819d0a6e433a038c41f0052168401080c7004a0004088820f1ff604cc0c4813914f6448c98a8bd524e207940bb8bb4805300840638025000201fc088810f041e0dc4038802902020fb409981491eae025604a8882829300040638e4100e20db410788830d22052413294df061e12d20a4c20f0002337c063807f0222107c77e850f052e0b4c2b586371d8104ce817902b158a) (ReplayFast.packedGroup 6 0x11fc08f8371032a2b4c2d2876306ce04f409d80e3043e3224632814d02b607f209ec075045207140ad887d17a1047e09e8613023d08c64138014844f0f5c113403f87ee00fa05dc5c50175029600380a4845f026c2ce422d813641fa045c6b10115081e04882068187026c061422b813654ca114c1e30d31023627d808c83a3155c0e8402ba18200aa113c88303c1015e02b8ace84432714095420f88ba10ea021c043041d07be07c8e1e810307bc040421fa5962f3a0c8c43d1d69063e71781911e69017e02f818e84370244891420984ea063a0ead1391eee402c731860725f619ca0a6d1df016a05320c1c265000e09aa089c06105e1044600a8209024d039e2c380e6819b0c2c2008182809f0dc40644023800a008c0648091023a04442d985da8047001408e802323ce10340694023812203240ee81b90046197424080cc8047024406481dd000a06e4171954301ca11ec1b582cd05be0e64aa1801520ea42140ea8075207610c4011804f1cc50046008811284330044260421580221052067c011019d084e008823c841f004440e420d80223a32105c0110485080e00883ce83d700440f5420180222612005c00b053500e6005803883ef004418141bf801606fa0fac011069d07b60088b0e83c3002c4be41df80220e020edc011047d076600890e483ab004451541d180220d320e7c01120bd072e0088f66837b004410d41bb8022502a0d9c01126810206005808083530044b024199801624620cbc00b11f5065600889de83270044921418f80224a220c5c01113a5062600889ee830b0044503417f802228320bcc011139105c60088a0282df00444ee416d802227fa0b2c011142905860088a0e82af00444eb4153802227ca0a7c011146905360088a1e8293004451041458022289a09ac011147104ce0088a36825b0044509412b80222872093c011140903fe0088a2481cf004451840d380221082064c01101a5002e008800a804702447c18023201102fe14781450429020e0418fee8113138c25f40839eee091c731404d809a039202dc58701c901060548040809f055411c80010d4e1db43f0876f0fc6004c34284cf0bc6162c26482fb0495008e35387730de2055411c8091059a3fac08c91d30002008a022c007002210b2020c497073500d60088089000e002c030865d0ca6011407680350a1a159c2cd40358022022423f865d01da417c0ea86530902013c0208043068a490c210803505fe375c86a92d903760dca01ac8270069016604d85da809f001c008808901060174022c0610e71001e17580450022020c003808904be40949ad805f20263bf47dd851f1ff240b40278239200e016410f87270ee21f4c9ca8ee880b30bd4012c2d31fd1001e008935b008a020c02f808904be417c9218efd004a3fc480b8643000e109c4918fff08fe1204330896b1afe18a40958184800f0044044820d008a0044041805f26b600947f89123202203b4044825f1dfa001c02c870101ce0fe454840599dfa0114008808300be4d6c0128ff1224603fc80b808901da190c064825f0c6a35fc0bf805b00b2106400580bf0ad614cc09a901480b70044022808300be3bf47db851903da13d49ad8ff10c86365c076805b009e022411c806d250e049c1798ed5092a02fc85486210ab61b943c687db0a7e21bc09686c32496079c5638999198a13440ad85df091504b65588c8501e2324a093d28702160984167921b24961e7c6228ab103c610e207fc0450022020c02f935b004a3fc480b864301da016c77e806d0d62169c18c81270192042c07f82cf01c2492c2058ab10f3e1ba456940ff802202249ad80450106016c77e86b10632083407685bd0e02039c41781b2804b00449ad80450106022477e83bd1fde017c12f83f305d20b4c07f400784be017ca74900b09ea3fbc3218fb500220b4c6d68fe10216290400380250fe6161497c9009019e54a2064c01101124d6c82f92430192285a093c01126b6448a07fd54302c62a446f383bd1f6e3cdc80b82bf1fc500fe01f868508a203fa091c1cf0d05047e04d9620822b026c96e4113a8160772088c14d23cd043e0b48e5e821b026c0088ada81ff12e43fe40fd9fd63b6c1488fc081e70bb476440ef883e002c04d8cd681db107c044805101da026c2ed8d23259d03b607780ed083e022402892430836026c2ed83031786002469194ef104e005406c80f3096e1874072813b12c903ce2f582770c220392077c41f01120144921841b2246002c04d80451dfa4b742ed812311fe53bc9678009267a209c385870081db026c20f808900a2490c20d912301da011477e92dd0bb6048c49288ff0b6204b438092ce81db107c04480510472026c076830303bd03b620f808901da026c06180512a6612d2076c41f01120144181841f0112014404d85132246002c0768229001220c44bc40ed80a2099206ac4570f02055438e85891f65032e04d85a0819323dc16982b2818701448d2409b8836030c20f811d0432338408e841f019e176404d8091259e259454894e9001208c2063c865211a0f0cb1740c3813603f205fc00b24863bea04dc0910836026a05ec05104d5026e723809900be258a04acf231fed022e237896a80ff3b5421e91d680fb2254072407186ba0392026c01502760362013d48d0b95008e03c8e6e8023)))) (q (q (ReplayFast.packedGroup 6 0x1f8c04d8f8326f60de204dc03300c240bc28083a70ee61c8433980051ff502260048061205e002c1079021089601b41748f83204e026404487730e4219cc7fd84c3278d026600b81dc80170024028800b20120264815806105be2a647c18c3f0a4a197c9e381310472055410b81dc8133014462e400b80123fec0288e6f1e82402461f8c5d2056002c7c18147204213643a8846d042a098c20982d911dd002e0048f411ff6014462e902b00c240bc61f86e10a4a402473781730016142c57b80e902d2204408d8feb06f64082028c009018a000411c8f412056001c7c1803b26a6064c815900900a207741de897f2029025e062902a80b300240624051a0123d04877902f00c240ac1dc81a6802f011c0dd400b912a01240084009817a002400280168013002444d8244801308ac08a809b00a2002c00488270b8a2d0c20d80592b960f445bb8b5107d20a4404b4017817a005c028841b224602640de8e608133007c00a8f47065611fc5bb818901e22dea00bc00b0012026c413400b8836002c0028099002e02f481480588133002c02894ef07ca15cc45c84050229003e72b800e8017002c05e8098801702f4028800b0012026caff912318862254278400f83523982005c0090136034456280bd00a2029406e8099085203bc29391350a16003c00540a581a2014407580a501ba02f406880992bfe002404d818681d7002404d8ac481bb034404d80092c89034620d81208187037408440bd80a20002004c0510002008c06480091cc2026c0048ffb1fde01440de83f71fed014605e80d100a2030c44d82668187047405ec0c30179025e0758097249a0ea43a380ec817b014402c841b013603ec1f483d1112a02f40a2812701d60a441498097075203b68f38007137d02f6028841b00b2026c1f485a701be04ac05e829105421cec1f78014817b047c05e92bd003d02f606f805100b2169cb2883ad063a084407680bc825701d400a411f80a2016404d8be5032e451207dc0fb00a2016420d809b07a222545d78c1902c251e40708015001201d456996510dc6007c37b92772546300a07dc05100b2106c04d83d1112a2ebc611816106e251e204bc5af243654bc150408f9e660bdc5ad84530386087203ec0ed01a501061fa83da8073258403e401f802a04ac0208b6703c6047c0b58c7d0086056463d8f0d24b2303407c812b023e31dc0788c7303c6056463d804116ce05ac63e80431e1a496460685c101f614ec0008073003e12040d7809701c9007e095811f18ee03c463981e302b231ec0208b6702d631f40218f0d24b23034865804102b204ac08f8c7701e231cc0f18c7b16ce05ac63e80431e1a496460685c124ea08442938af703fe00e400f808f0c5e444483c408f823e31dc0ad8041025630f44078627011d007e020812b16ce01cc000811f18ee03c4639815903c631ec0b58c7d00863c3492c8c0d24ea08442e0815b02ea007c61e880f011f50b42ac401f8c5e560c240833701ca007c04741758c421adc8a68481091e325c072416b8256047c63b80f118e601045b38f11083631ea020c015008231f40b58c7b025608040698181027905ae00a8159823e31dc095841b01e231ca020c12b008631fc08f8c77002a03c4639841b18f601040ac8c0c808304ac08f8c77002a03c463985c102d6337486581750d56120400f8041236d05d6095811f18ee00540788c7302d633742e080fb083631ec0218c7f17961614065848108ce165407281af10c606cc79c416b8256047c63b801501e22bf20acc0df15a61b9c3f790bb1795047e23f816b023e03641f1815902ce18e4095801500ea05ec20d80c318e605d4606417b832a05ae00a817b18f611fc63e8f4702d505ee23f812b02b218e40b38b6718fa198c29e80151e8e01dc0708ad30dc61ca4235411f88fe047c0bd819598f631f400a81590256080409e831d20d505ee08f812b002a078c0ac81670c72030c20d8c0d18e601d40bac5af227e1b7c895820d04220cd418c411f9e8e2d9c00a8c7d08f603941b88c7f025614f408f880b10e105ae09e812a82b311fc0958159002a01d40f1837118fe30f463e86b910da06b20acc47b01ca0364095816b181a037c61e801502b204ec114416b82d6030c63d8c3d025611fc0cd8c7c82d730f4407816b08fe0d1a0b5c01502b204ac0f1822102f61bcc3a4847f000231f41e992b918f6084404c413d8a6e1afc08f87f1101655ca08fc6e90dfa2b4c0e49290818f193c468893501b206940634043890204f44a48367023e0dc430980c9002a0d2c0b58ce10136034c048892301923e64208856b126a3aa4116804305e105ae1b880c908fe184c413890d02d6415449a413d823e0dc40648861112a005208fc11f00ea0dc40ca861308fe120409e81c5163a2c7c0ad80d9074603241a581050dc61bdc7838f0108aa05d20e2c07510d60dc430980d9069604142d28763071247148ee831d033e2c5442c886103c104f6240811f00ea0dc40ca813d029a04ec0ef86e30b4a1bdc3b1951923ba071443e813883bf047c069813d00ea21ac56981051f560f640e480b517722ebc455862f066e170411384f0829b038c8ef87650dce077c082413d827a037c07081c9038e120423f807506e206541b3814d02ea21f437c85a51f562f2a0a6c13b190207bc0a5413d8902) (ReplayFast.packedGroup 6 0x49c079813502c61fe477e86ef0a2a398a093c2e91e6a0b7c7f78edf09f618f497b8e6302e6034405a9543164d043631e805f024e225497b815708a20434aa1415789f604d43fc87710f820e9c0198e20826b13ec09a412789f618f407981270ede1f8c09ad2f909921a147f341278f8203da07ed057158a049c30282d500be3b2431e8ecb104e03f418385850902038a093d05700be03142f18ecb1132004c5ee40f7800e3cba054c57b1dbe3b9c17482d505da226482b81e91db5028e2bd8895006e049c17482ed01462f740548497026a117407b413585d23b2c2289056824f15ec17482ed20ae3b2c44c8bdd0026049c2ee864a824f0ba416a889920ca004a086c57b05d22f72079c0f32a860ba42bd81019d9611445ee40fd9d92115c76540f3932615ec82b801505be3ff41ad817301e3001c73840ed806e032a068c1570b0a049a062cf7305263b6a027c2331dc500de062803700be013c0688bdd1d96016c228845301e6415a068c2e9006e031402f805b05d6550a062c47b0189033e0b98014818b00dc30d86950cda0d9c1b880c9112a028c14281ef01a5028e0808ac505d20b4c051405b80b6038a051c9b31c6e580c07e8169136900de06280cf01220dc40648ce126f215ac051822d006e01144a88744819f0dc4064939b19c10316349810d012219fc0629543019e3ccc7f78ffd1fee3b7425e86b521dd033e062954306e2024489181db0af6005400f80d301ca0cac190832f0902314405c80d11d4a05dc61040c5821a024406780c507da15b49bb9522818b033c048912310c23d44174826c81370dc41b580e7018a03b409a809b193a1b0c03a814f013604d403a831d06560c8405c8c6101e2332c7528c350b5a55b41d6812f8a6a08440c140f1826a01d40f180f1227e336436f906b1daa44ac2438c3481db0314073836b06e203b405f80ff12be0f4c60b8c47027a0c74097906b1d4a07cc0788c9481db0dc4062832f01ce05d40f2838d1f4203b20a7c1e50b7103b61b880c50b7603b2062c0d306e203140ab836b1566079c0738ad90d8600540a7812f06462a747528a8d0b5a037c4288a7c829f0dc4062815706d62acc073867d15b1039e1b880e70196017a073c14f01ce0dc40628a7d0b0e0052073c37100ea03b4073817e829f06940d3814f036239840d9847f1cd6398c0d68453088a207a0d9c48106d60dc4647832118b618bc0d9805f040e07320d9c371090203da0d8c343034906b67388e6308a239aa0a7c1a5068612041b58371006a06b40718c8f029e1b0c8cd8c5b00b221620d3c48106e22b440d381ad806a12041049542834f0dc42408ad1002a0e8c73141a5834a12041b880010196017c07b8149034e39ac0d68e6308a6114471782ef1ce106b670d8e4300c239c400b9542834f01dc10141a586e2024402f8149000211fc00290870489067e23d81b7032d066e7388e2f21de398a0a6c58300bd027e04f8194801300240a6419780120b62094c0090251038e00480e2832b00240cf418b80123d5207bc00901ed061e00482128273002409c41818012124a001c009000505ee00481ea82eb0024141416b801232f2055c0090155056e004837e82b30024107414980120c7a0a3c00903a1030600480c0828b0024304413380120ac2098c009062104b6004890082170024085412b8012155a093c009031504860048a88823f002461841158012052207dc009193103be0048c7a81db002409940eb801204b2074c009155d03760048c9081a7002406940db8012307a068c009197103160048ad6817f002464d40bd801232ea052c0091865026e0048cda813339c43428e6a812f00240278cbc80ab00249e34047800e38ba01fc0df01b609e201bce1b04da01ac81d4031802e00c402f8037007e42144c980091ce2011c11c8247278e3ff2023c00903f61cdc826820f12c100fe17381fb00c2386c0188895007e398c23c91e70ea639a42228e6a807f017c0fd80611c3600fc18983c323ce1d4c80f8445204900fe02f938d0e2e00fc80081b1200900fe03090071fde1b941e08fff2bfe3ed416e805321520bd47f040379dda0184797403180be0a4c79781fb00c2415c00bc1fb00be13ec01b8e6300624014342801703ba400405f90d11f8a56fc7654017807e005c44a403f80be00dc80286851cc600c40fd84fb017e3f14adf8edf1d9643fc8f487170e36132c267855f0aba1b1c3f08c0111661afc6c88121266a100c7ff83c100aa09fc1cb4037806e00fc44a80e5001217ec22889612076083c796403f8bf600fc4b080470372517a01fc00903f6138c01b805f01c600fc04b80992b7e1f5a04bc3af00261a141fb876f0bba1f248bd8219090a067425d403f83f6138c02f8097002600fc2f095bf1f95025e02f901d1cd60264170858505723fda01bc1fb0886117401b809709c6076404d40998132372a04dc1fb00be13ec44a83a71b961dbc1498bdd0fc642bc772409783f6017c2fd900520061a142f081d505c23fba01bc45d0886017c0008239012e4014801868523de00dc0ec8ede812f0554613889480170224737800b00c2026c00082e703ed017e00480891cde025c0448e6f0016017c80a83bd2011026e04480071cdd0226804800900da002c01983c3187e40ac030820f205e4084280844b0bc2022444a83a70ede)) (q (ReplayFast.packedGroup 6 0x8401c401780c2413400b89c2808f094410f404385c2120417680431f5e019c03181b480874c04423891e80830cb4af0403b80ee01e400e403782fe29f40398b4e80673dfca0f9004806304dc389401f8062004400f807702e1007e01880330a7600ec01b801f074600247b181330902056c02f403d8b060cf201dc001018204ac7364037800200cc018801f1d0e14ec1e587830efe1ba43f480370066002401880ff020a0ff4a4340378b06521a019c0090062045405f807701de00cc07183a3095a00047434033890203a408a8181006201dc00480bf01f604c406086b921c211ec06e403180222d02015d36f03e100a600480ca803b00440bc40198b5a1cec3f78815025e173a006c06f0185002600c81d703a60044006809122460024018869306e22584aa194fb024a0ba416a81ad011606a4441831704da098c15589968033004409c800d0122448c1b881f500621a4c2bd800912c2550ca7d81af05d206b42d381a92a4a05c40218207031500261b8810300622f3c53a818500ea0022006c00d05c60b841668019063a00440189543027229d45f8813d0309006600882df0c7a0d0c82a81a91cbe39ac7178e711162390a006c01d001a00c41b8836d0052316400c402986e20324018861308fe1a542f98038803b00c41b8802901920072014c0e5009a3ccc176845f19050066064815f0eaa042c3808a4103da12bc840400d801a441c34a866b00620dc4064889500e1003600682ed003208e41758032803300dc89186130051003601b802b0c261a3c0968031127e003400c90eb21820dc49528151018d00ae34a866d220e00dc01580d2806f00c401b8167061a120c66e86130d2a24340f081230ce2387c0694037806e0c5c16b8031220e39d40188371019200e201bc62f0c7200c424140339e66017c7fb8f75087e3fba018c61b06e203240189107090211ec0698011112a41e40c340318902004409c809106da02ec1b881030af6032423d80d30062061c00e828b248e072a018c36703dd00b60088146805300445204025802204e2009c685007609ec2678cfc802300dc06580250026110c4c8954300c209dc008811d207641d48f3845309b211b462a887b1f52041a012c025002600a402f80370192016c1b58145013612042c4955b012e0cbc00a40298046004a012c013004600a403088c300260044442809d004900a6030831d00520044009811d04d900a60308011063a229402f8037029100969dd826c802700447658ac504de017c00980010472009482b8029063a0b3417080c51d92035475f8d61011900a6008875900521dbc3f1802d0022017c01290570d0a2f72014c02900223b2c44c805f112a1ff2016c0290022009482b84c90052004401290570026017c76584fd00ae2b1432192b71ba603140c982bb0eb60a22014c011004a040482b40258026004476582ed1d9200942298bdc804b004403092b7006e015c000823900be009407185850a6e3352012c01105da3b24765889900be13f4562845b17ba225470581550ed63afca648f7d0eea1e84414811b0d5e0314302804e80270044009802520ae0b8c008805f002600dc012905705da3b240308f090eb2386c1368173015500960088100802700440098ec900620b843ac80111d96017c05487c10ed61dd41fd8d61006e015c176905717ba028c342804f05fa02f4020816b0b561224014401380223c2402f801302e64ad40088f091d960f0c00292b6802700447658ac500be004c06286050461004e01b80d10022226427e811900263afc03b9308802704fc3e0401185d200dc065800705d6004401280490376004c16f8c4305ee3fcc1bc863d1fde3ff402f84fd1c620e9c3b787e32ab61322012c05f000e0bac0088057005a033c0198f2f210a0a4401283c319de0b4c0468e5e804b017c1488da7011a0092019c00700220014017c379188500b60088013000a3fba009c00700220b7ca91401181da001c0178d17005e00b402482eb00220b4c02f8013008e38ba009c173002500be016804905d60044169805f0066550c01784fd007a0e9c3b986f100ca371c0a1819d1cbe046c952827307863f949818fe8805f402c7f08e63200a13ec01786851399011e0878e7080670bac02f8e2f1e6a004e7a18f310066178c0098f3c805b015c016925100c2001c0238a6b00da014c12082d308d101b602f82d300d9014e44a805724a201ec169805280f7018416983bf06f23f8c0b4904c80a705cc76f8fe11f6a035c02986d30dd601ec05a8592805b001c023805700be0c74175802d010e3ce4169806d01e209ac1e183c109b23ffa078c24d013d01b60788e62805b00b402f806d05a603c2036c06d005a017c71182d301ee1f043b986f11b8e0f0c7f440f19c42397c73883fb02d100b602f84f31d96398c8038edf201600b416986431fc24be43fc82e90dde3cd40b98dc680db05cc02f80071cc638841fd82d31cbe05a41758e70808f011c02b806d019f41d41bc818e80af017c067806101e219743ac861305da3b2402b8f09073a09b40b981950b0a299a02bc0cf0c1a185402f8061158a03cc691808108ce1374298835900ae25ba079c9bf05262a42078c2eb019f00dc07e82d301fa0b7c02f80f31ffa0d6c0788993019d03ce07e82df0c7a017c0868fef1fc20ba479a8a6b0232) (q (ReplayFast.packedGroup 6 0x18402580070012007c008822f00be000c00681a92a860cac04c8ad0801f0014013400ba0aa008401b858302210006000800b05be00840028028801700040028011001e0054000847f210d0006000800580160cd41a1809100be0b7c008800902f60b8c002400b8026002c00b801d000e00ba00bc00b00260184006c0170022007417b8007090200e4730400b8022002c0098a410396018400b81392a863d8423d800d007e006c105954d0b5603844908a76801b002c00880130a6a04e40e580bb25c2006406f87f10dce1d9c569955114dd002e0098061002e0044240800b001a0092005c4810026018423f8009002e14d4008800b04a6008c012d543008d008e008813900fe3ce45f98bcf030a05743dd400b802204e40058023179e061453a81732ad9004e021818300820094018803d002e0044520802b090211fc023803b008a185423380810332004caa581d303ae00cc01a826d05b623c2022ccc9000e002a020c0410087007400395228083060c108804308fe33748f380070081010e00881390176072c00c80df0dce0a8c5698a7a8073061403a8a74801b00e400640358022001c01a8046804f00a40008020802b060c00a400d804e0032015c02b0019001600291aa808300144df403f9d4a003201ec085001900ee07c800c80734edc0064035800a461a019c0f5001900c6111800c804b08940064023800a3c82010c0051c8500760028f7480274334006400b800a06441784005800a002c0048133001600140fd8091003a386c001400b8046009400281fb0046007470d80130062002a009c1fb00460084009402380be00cc002802305c20b8c02a8011003a07ec2748909006a02847eb4035803a38f2019c00500be00c60048148805300ec0014025804207ec00b81128027005c1784005802e00140fd801d00420e9417840058122017c00b802305c6004c0148031002208e4053802500220b8c0488033000a3c0a019d41f1e3500c60088239014e3adc012c3fb004900a6002900700270b8c11c81fb003a033462f871f0ee20244009818d003a066a009c3c300263b7c1fe9004802714d4171801d210a08e40088f3500264012013c1f10c5e06fc8384021802e0b5c0108023005207ec00e80cd002200c4013805f27421c7caa187711c160252018c031006600d400881fb003a03344cd82050e3e1dc402f9543014e1ff4796806903b900d601080ad002207ec4cd805f1e6a402caa19005006a004ca0a915f03b900d600881fb003a0334102871f0dde1c5c396805f1e6a3f147f78e631b2240140b98143028226b40d181a1022e00fc2194033803a07ec1368002806307ec00e8263000500861668020804f00740fd8082804300a40fd899b0022007474a871f0ee2008404188951b96066c12382f68043008444a80258022550c6e54021912a00440fd80210112402c79a801300650086731801d802e007479f8003002204e412a905503f2024402880d3001249d40bd8583030d007679f805903f60024065811d0006073c0089123003a00840428a4121720092010c0110272032c02f81870252008200ec94300ba073c01a82f1003a25ec1a991b700f900963808f3f1fde023c0aa401d85e2248c42c82ca802b0914001c0152596000a00ac01f003a06543618015004e00240128195000200e400884f0804b026c012402780ea053a012c01d002a007c0f28009032a47743b2802715de00945c04027803e00540f2802700222d0a013c19500d6024a012c06b1271007600e848102a60624035894c803b005400f80b9065e079486b8194802b004452740038006448a006c015003a4b2c0088139001a2ed200ec01d002a00240138165004a16ec61a4025804e002401281651846079c8ee8765151a1b9c03a8fab01ce2c32013c025002200a40a68bae801b05b4006804307a649dc5d5401d80222eb200ac01114d1003611c800d259600540088bb4802b009c11c8015001a007400481650b06086c02f401d80ee0072013c01d00ee03aa00ec009047200348918333003a02940b28c0907a62a3200ec239008214f40138121003a28fc01e8014804f08e400691230666010429e831d001200c402285ff02fa04ec013404584720034891853d0122052c0228239029a0052022c009006203ac6e7847b023d010611c836b001900c635f86b90149009e583816f03c61eca00ac00d00864b2c610801501b60584198813c801b010c00f8045001a026c01380db002a0cac05840278002010c0228077001200c4731805f07ee39aa006c0110272010c0228009003e079c29d80491226308c48b80d9104a1d840138729001a052c2408043008a01dc00f812b00823082024c043008a01dc004801f0062017c2c18b0d016e21fc1958a8c808b05840758043001205942c1805f006304cc12781c0801b14ec03b81e70d8620942c0857d09621d943af8aa522421c1c37387f70d3e16a405780b3001a042434481c70bfa00c40d54041848a08440204043800200245ab819516a200e6035858300be04cc81d401785d2005c1708045002e0b8470d826d0072479c04f847f008500e600b803905c2011201cc017204a00441748f8105c209b470d806b0072401c6df91e7088a1d4c80f4039a05a41148034021a00e0fec774401790c20ba402c801705c201840ac86e1033e) (ReplayFast.packedGroup 1 0x8003000a0cfc0164005a2460002001d2cb00030014000812b00060b7c002809100be0024008800b0271000e000800502560014000800f032e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33367 : (runProg 6 (evenMask 217) (s33367,get4 s33367 0) p33367).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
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
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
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
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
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
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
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
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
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
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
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
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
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
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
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
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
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
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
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
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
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
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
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
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6365 := (m.poolC false [23, 34] [30] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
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
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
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
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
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
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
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
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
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
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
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
  have u30 := (R u94 Z1500 94)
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
  have good : Claims4 f s33367 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3859,(R (R (R Z7523 u24 24) u88 88) u98 98),(R u1 Z4 1)⟩,⟨(R Z885 u26 26),(R Z4786 u86 86),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1950 u40 40),Z5432,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2987 u26 26),Z6626,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R Z188 u76 76),(R Z4072 u76 76),(R Z7767 u98 98),(R Z188 u76 76)⟩,⟨Z1069,(R Z4955 u76 76),Z1069,Z1069⟩,⟨(R u112 (R u108 Z2280 108) 112),Z5725,(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,⟨Z3182,(R Z6839 u98 98),Z3182,Z3182⟩⟩,⟨⟨(R Z374 u24 24),(R Z4294 u86 86),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1364,(R Z5085 u86 86),Z1364,Z1364⟩,⟨(R u49 Z2549 49),Z6006,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3452,(R (R Z6997 u98 98) u110 110),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z620 15),(R Z4600 u102 102),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5284 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2764,Z6298,Z2764,Z2764⟩,⟨Z3658,(R (R Z7212 u24 24) u88 88),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3881,(R (R Z7555 u24 24) u88 88),(R u65 Z29 65)⟩,⟨Z948,Z4856,Z948,Z948⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),(R Z5479 u102 102),(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨Z3018,(R (R Z6717 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z232 65),Z4140,Z7815,(R u65 Z232 65)⟩,⟨(R Z1153 u24 24),(R (R Z4993 u76 76) u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2353,(R Z5790 u102 102),Z2353,Z2353⟩,⟨(R u63 Z3239 63),Z6872,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4348,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1400,Z5143,Z1400,Z1400⟩,⟨(R u113 Z2621 113),(R Z6063 u98 98),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3496,(R (R Z7039 u24 24) u88 88),Z3496,Z3496⟩⟩,⟨⟨Z678,Z4664,Z678,Z678⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5304,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2803 u86 86) u102 102),(R (R Z6379 u24 24) u88 88),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3697,(R Z7287 u110 110),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3978,Z7621,(R u65 Z62 65)⟩,⟨Z978,(R Z4908 u76 76),Z978,Z978⟩,⟨Z2135,Z5601,Z2135,Z2135⟩,⟨Z3084,Z6749,Z3084,Z3084⟩⟩,⟨⟨Z270,(R Z4190 u86 86),Z270,Z270⟩,⟨(R Z1260 u26 26),(R (R Z5028 u76 76) u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5820,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3271 63),Z6905,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z482 u26 26),Z4452,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u90 Z1433 90),(R Z5197 u86 86),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2678,(R (R Z6115 u24 24) u88 88),Z2678,Z2678⟩,⟨Z3555,(R (R Z7093 u24 24) u88 88),Z3555,Z3555⟩⟩,⟨⟨(R u15 Z728 15),Z4730,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u36 Z1828 36),(R Z5349 u86 86),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u127 Z2852 127),Z6438,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3739,(R (R Z7398 u24 24) u88 88),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4024,(R Z7684 u110 110),(R u65 Z126 65)⟩,⟨Z1016,(R Z4932 u76 76),Z1016,Z1016⟩,⟨(R u108 Z2178 108),Z5652,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z3119 u128 128),(R (R Z6794 u24 24) u88 88),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u15 Z309 15),Z4244,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R Z5064 u102 102),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u113 Z2532 113),Z5954,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3393,(R (R Z6950 u24 24) u88 88),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z551 79),Z4510,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u94 (R u90 Z1527 90) 94),Z5245,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u49 Z2706 49),(R (R Z6177 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3616,Z7150,Z3616,Z3616⟩⟩,⟨⟨(R u15 Z761 15),(R Z4759 u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1918 u102 102),(R (R Z5387 u86 86) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2920 49),(R Z6559 u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3813,(R (R (R Z7491 u24 24) u88 88) u98 98),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3863,(R (R (R Z7529 u24 24) u88 88) u98 98),(R u1 Z12 1)⟩,⟨(R Z889 u26 26),(R Z4796 u86 86),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R Z2001 u40 40),Z5442,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2991 u26 26),Z6667,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4088 u76 76) u102 102),(R Z7783 u110 110),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1074 u86 86),(R Z4963 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2303,Z5732,Z2303,Z2303⟩,⟨(R Z3200 u30 30),(R Z6845 u98 98),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4310 u86 86),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1376,(R Z5093 u102 102),Z1376,Z1376⟩,⟨(R u113 Z2569 113),Z6019,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3458,Z7001,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z645 79),(R Z4616 u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1627 u24 24) u30 30),Z5289,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨Z2773,Z6326,Z2773,Z2773⟩,⟨Z3665,Z7236,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3886,(R (R (R Z7563 u24 24) u88 88) u110 110),(R u65 Z34 65)⟩,⟨Z952,(R Z4869 u102 102),Z952,Z952⟩,⟨Z2096,Z5488,Z2096,Z2096⟩,⟨(R u127 Z3045 127),Z6728,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4154 u102 102),(R Z7839 u110 110),(R u65 Z239 65)⟩,⟨Z1171,(R (R Z5003 u76 76) u102 102),Z1171,Z1171⟩,⟨Z2357,(R Z5796 u102 102),Z2357,Z2357⟩,⟨(R u63 Z3247 63),(R Z6880 u110 110),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4360,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1404,(R Z5157 u102 102),Z1404,Z1404⟩,⟨(R u113 Z2632 113),Z6071,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3510,(R Z7049 u110 110),Z3510,Z3510⟩⟩,⟨⟨Z693,Z4684,Z693,Z693⟩,⟨Z1765,Z5312,Z1765,Z1765⟩,⟨(R u63 Z2811 63),(R (R Z6390 u24 24) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3706,(R (R Z7293 u24 24) u88 88),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3986 u86 86),(R Z7646 u98 98),(R u65 Z67 65)⟩,⟨Z985,(R Z4914 u76 76),Z985,Z985⟩,⟨Z2143,(R Z5617 u102 102),Z2143,Z2143⟩,⟨(R Z3094 u44 44),(R Z6760 u110 110),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z275,Z4206,Z275,Z275⟩,⟨Z1280,(R Z5035 u76 76),Z1280,Z1280⟩,⟨(R u49 Z2511 49),Z5835,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3320,Z6917,Z3320,Z3320⟩⟩,⟨⟨(R u90 Z491 90),Z4468,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1447,(R Z5202 u86 86),Z1447,Z1447⟩,⟨Z2686,Z6134,Z2686,Z2686⟩,⟨Z3572,(R Z7114 u110 110),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4735 u76 76) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),(R Z5360 u86 86),(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨(R Z2881 u24 24),(R Z6455 u98 98),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3746,(R (R Z7403 u24 24) u88 88),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4032,(R Z7739 u98 98),(R u65 Z130 65)⟩,⟨Z1020,(R (R Z4937 u76 76) u86 86),Z1020,Z1020⟩,⟨(R Z2212 u44 44),Z5661,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3140 63),(R (R Z6800 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4254 u86 86),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u94 (R u90 Z1331 90) 94),Z5068,(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R u113 Z2536 113),Z5963,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3399,(R (R Z6956 u24 24) u88 88),Z3399,Z3399⟩⟩,⟨⟨(R Z562 u76 76),Z4524,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u94 Z1536 94),Z5260,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2731 113),Z6199,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3620,Z7171,Z3620,Z3620⟩⟩,⟨⟨Z811,Z4771,Z811,Z811⟩,⟨Z1923,(R Z5394 u86 86),Z1923,Z1923⟩,⟨(R u113 Z2943 113),Z6571,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3828,(R (R Z7498 u24 24) u88 88),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,(R (R (R Z7535 u24 24) u88 88) u110 110),(R u65 Z21 65)⟩,⟨Z917,Z4806,Z917,Z917⟩,⟨(R u104 Z2007 104),Z5457,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u90 Z3001 90),(R Z6695 u110 110),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4100 u76 76),(R Z7793 u110 110),(R u1 Z201 1)⟩,⟨Z1086,(R Z4980 u76 76),Z1086,Z1086⟩,⟨Z2339,Z5740,Z2339,Z2339⟩,⟨(R u94 Z3212 94),Z6850,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u104 Z392 104),Z4324,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1387,(R Z5118 u102 102),Z1387,Z1387⟩,⟨(R u113 Z2576 113),Z6031,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3464,Z7013,Z3464,Z3464⟩⟩,⟨⟨(R u79 Z656 79),Z4628,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5293,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨Z2777,(R (R (R Z6361 u24 24) u88 88) u98 98),Z2777,Z2777⟩,⟨Z3677,(R Z7254 u98 98),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3915,(R Z7591 u98 98),(R u1 Z38 1)⟩,⟨Z965,(R Z4875 u102 102),Z965,Z965⟩,⟨Z2108,Z5496,Z2108,Z2108⟩,⟨(R u127 Z3056 127),Z6736,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z256,Z4168,(R Z7851 u110 110),Z256⟩,⟨(R Z1179 u88 88),(R Z5010 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2367,(R Z5801 u102 102),Z2367,Z2367⟩,⟨(R u127 Z3257 127),Z6884,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z455,Z4422,Z455,Z455⟩,⟨Z1414,(R Z5162 u102 102),Z1414,Z1414⟩,⟨(R u113 Z2636 113),Z6091,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3528,(R (R Z7082 u24 24) u88 88),Z3528,Z3528⟩⟩,⟨⟨(R Z697 u30 30),Z4700,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1791,(R Z5320 u86 86),Z1791,Z1791⟩,⟨(R u127 Z2834 127),(R (R Z6398 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3719,(R (R Z7307 u24 24) u88 88),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4000,(R Z7651 u98 98),(R u1 Z89 1)⟩,⟨Z999,(R Z4922 u76 76),Z999,Z999⟩,⟨Z2153,(R Z5623 u102 102),Z2153,Z2153⟩,⟨Z3099,(R (R Z6765 u24 24) u88 88),Z3099,Z3099⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4222,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u90 Z1318 90),(R Z5041 u76 76),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u49 Z2524 49),Z5850,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3326,Z6933,Z3326,Z3326⟩⟩,⟨⟨(R Z507 u76 76),(R Z4480 u102 102),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R Z1471 u30 30),(R Z5213 u102 102),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2695,Z6147,Z2695,Z2695⟩,⟨Z3591,(R (R Z7133 u98 98) u110 110),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z747 79),(R Z4744 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1879,(R Z5367 u86 86),Z1879,Z1879⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6479 u110 110),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3763,(R (R Z7409 u24 24) u88 88),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4044,(R Z7746 u98 98),(R u36 Z156 36)⟩,⟨Z1025,(R (R (R Z4943 u76 76) u86 86) u102 102),Z1025,Z1025⟩,⟨(R u108 Z2219 108),Z5700,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3154 127),(R (R Z6805 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4270 u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1338 90),(R Z5073 u86 86),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2541,(R (R Z5974 u24 24) u88 88),Z2541,Z2541⟩,⟨Z3420,Z6973,Z3420,Z3420⟩⟩,⟨⟨Z577,Z4542,Z577,Z577⟩,⟨(R u94 (R u90 Z1545 90) 94),Z5265,(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u113 Z2739 113),Z6235,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3639,Z7190,Z3639,Z3639⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4776,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1932,(R Z5401 u86 86),Z1932,Z1932⟩,⟨(R u113 Z2953 113),Z6591,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3832,(R (R Z7503 u24 24) u88 88),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3877,(R (R (R Z7542 u24 24) u88 88) u110 110),(R u65 Z25 65)⟩,⟨Z926,(R Z4829 u102 102),Z926,Z926⟩,⟨(R Z2029 u111 111),(R Z5473 u102 102),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u90 Z3009 90),Z6713,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4118 u76 76),(R Z7804 u110 110),(R u65 Z221 65)⟩,⟨Z1129,(R Z4988 u76 76),Z1129,Z1129⟩,⟨(R (R Z2343 u110 110) u111 111),Z5750,(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨(R u63 Z3233 63),(R Z6859 u110 110),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4336 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1392,(R Z5129 u102 102),Z1392,Z1392⟩,⟨(R u49 Z2598 49),(R (R Z6046 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3489,(R Z7032 u110 110),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z660 79),Z4643,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5298,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2790,(R (R Z6366 u24 24) u88 88),Z2790,Z2790⟩,⟨Z3683,Z7262,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3955,Z7602,(R u1 Z42 1)⟩,⟨Z970,Z4903,Z970,Z970⟩,⟨Z2130,Z5591,Z2130,Z2130⟩,⟨(R u127 Z3063 127),(R Z6744 u110 110),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z263,Z4182,Z263,Z263⟩,⟨Z1247,(R (R Z5023 u76 76) u102 102),Z1247,Z1247⟩,⟨(R Z2371 u48 48),(R Z5814 u102 102),(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨(R u63 Z3265 63),Z6899,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z470,(R Z4436 u102 102),Z470,Z470⟩,⟨Z1425,Z5175,Z1425,Z1425⟩,⟨Z2665,Z6107,Z2665,Z2665⟩,⟨Z3540,(R (R Z7087 u24 24) u88 88),Z3540,Z3540⟩⟩,⟨⟨(R u94 Z714 94),Z4723,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R Z1815 u100 100),(R (R Z5343 u86 86) u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2846 127),Z6414,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3733,(R (R (R Z7316 u24 24) u88 88) u110 110),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4008,Z7665,(R u65 Z115 65)⟩,⟨Z1006,(R (R Z4928 u76 76) u102 102),Z1006,Z1006⟩,⟨(R Z2158 u44 44),Z5636,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u108 Z3107 108),Z6784,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z300,Z4236,Z300,Z300⟩,⟨(R u90 Z1322 90),(R Z5056 u76 76),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u113 Z2528 113),Z5862,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3375,Z6945,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z518 15),Z4496,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u94 Z1482 94),Z5236,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R Z2699 u100 100),Z6162,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3596,(R Z7141 u110 110),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z754 79),Z4751,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1894,(R (R Z5382 u86 86) u102 102),Z1894,Z1894⟩,⟨(R u104 Z2897 104),(R Z6535 u98 98),(R u104 Z2897 104),(R u104 Z2897 104)⟩,⟨Z3774,(R Z7444 u98 98),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4054 u76 76),(R (R Z7763 u98 98) u110 110),(R u36 Z161 36)⟩,⟨Z1046,(R (R Z4949 u76 76) u86 86),Z1046,Z1046⟩,⟨(R Z2241 u111 111),(R Z5720 u102 102),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u127 Z3165 127),(R Z6819 u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4282 u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1349,(R (R Z5079 u86 86) u102 102),Z1349,Z1349⟩,⟨(R u49 Z2545 49),Z5982,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3436,Z6980,Z3436,Z3436⟩⟩,⟨⟨(R Z589 u44 44),Z4552,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5278 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2750,(R Z6279 u110 110),Z2750,Z2750⟩,⟨Z3645,(R (R Z7206 u24 24) u88 88),Z3645,Z3645⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4781,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1942,(R Z5409 u86 86),Z1942,Z1942⟩,⟨Z2961,(R Z6615 u110 110),Z2961,Z2961⟩,⟨Z3848,(R (R Z7509 u24 24) u88 88),Z3848,Z3848⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3860,(R (R (R Z7525 u24 24) u88 88) u98 98),(R u1 Z5 1)⟩,⟨(R Z886 u26 26),(R Z4788 u86 86),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1977,(R Z5434 u102 102),Z1977,Z1977⟩,⟨(R Z2988 u26 26),(R Z6658 u110 110),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R Z4074 u76 76),(R Z7768 u98 98),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1070 u86 86),(R (R Z4957 u76 76) u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z5729,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3188,(R Z6840 u98 98),Z3188,Z3188⟩⟩,⟨⟨(R Z375 u40 40),(R Z4296 u86 86),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1366,(R Z5086 u86 86),Z1366,Z1366⟩,⟨(R u49 Z2550 49),Z6007,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3454,(R Z6998 u98 98),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z621 15),(R Z4602 u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5285,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2767,Z6299,Z2767,Z2767⟩,⟨Z3660,(R (R Z7213 u24 24) u88 88),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3882,(R (R Z7556 u24 24) u88 88),(R u65 Z30 65)⟩,⟨Z949,Z4857,Z949,Z949⟩,⟨Z2083,(R Z5480 u102 102),Z2083,Z2083⟩,⟨(R u63 Z3024 63),(R Z6721 u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z233 65),Z4142,Z7817,(R u65 Z233 65)⟩,⟨(R Z1154 u24 24),(R Z4995 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2354,(R Z5791 u102 102),Z2354,Z2354⟩,⟨(R u63 Z3241 63),Z6873,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4350,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1401,Z5145,Z1401,Z1401⟩,⟨(R u113 Z2622 113),Z6066,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3498,Z7041,Z3498,Z3498⟩⟩,⟨⟨Z684,Z4668,Z684,Z684⟩,⟨(R u36 Z1723 36),Z5306,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R (R Z6386 u24 24) u88 88) u110 110),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3699,(R Z7289 u110 110),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3980,(R Z7628 u110 110),(R u65 Z63 65)⟩,⟨Z979,(R Z4909 u76 76),Z979,Z979⟩,⟨Z2136,Z5605,Z2136,Z2136⟩,⟨Z3086,(R (R Z6750 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨Z271,(R Z4192 u86 86),Z271,Z271⟩,⟨(R u90 Z1262 90),(R Z5029 u76 76),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5823,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3273 63),(R Z6907 u98 98),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z483 u26 26),Z4460,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1435 90),(R (R Z5199 u86 86) u102 102),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2680,Z6118,Z2680,Z2680⟩,⟨Z3559,(R (R Z7094 u24 24) u88 88),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z730 15),Z4732,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u36 Z1834 36),(R Z5350 u86 86),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2855,Z6439,Z2855,Z2855⟩,⟨Z3741,(R (R Z7399 u24 24) u88 88),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4026,(R Z7733 u98 98),(R u65 Z127 65)⟩,⟨(R Z1017 u88 88),(R Z4934 u76 76),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R (R Z2187 u98 98) u110 110),Z5655,(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,⟨Z3124,(R (R (R Z6796 u24 24) u88 88) u98 98),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z314 15),Z4248,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u94 (R u90 Z1327 90) 94),Z5065,(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨(R u113 Z2533 113),Z5955,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3394,(R (R Z6951 u24 24) u88 88),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z555 79),Z4512,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u94 Z1530 94),Z5246,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 Z2707 49),(R (R Z6178 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3617,(R Z7167 u110 110),Z3617,Z3617⟩⟩,⟨⟨(R u15 Z763 15),Z4761,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1919 u102 102),(R (R Z5388 u86 86) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2921 49),(R Z6563 u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3823,(R (R Z7492 u24 24) u88 88),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3864,(R (R (R Z7530 u24 24) u88 88) u98 98),(R u1 Z18 1)⟩,⟨(R u90 Z904 90),(R Z4797 u86 86),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R Z2002 u40 40),Z5447,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2992,Z6670,Z2992,Z2992⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R Z4092 u76 76),Z7785,(R (R Z193 u76 76) u100 100)⟩,⟨Z1075,(R Z4964 u76 76),Z1075,Z1075⟩,⟨Z2318,Z5735,Z2318,Z2318⟩,⟨(R Z3201 u30 30),(R Z6846 u98 98),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4312 u86 86),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1377,Z5095,Z1377,Z1377⟩,⟨(R u113 Z2571 113),Z6023,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3460,(R Z7005 u110 110),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z646 79),(R Z4618 u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1628 u24 24) u30 30),Z5290,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨Z2774,Z6346,Z2774,Z2774⟩,⟨Z3666,(R Z7248 u98 98),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z35,Z3895,(R (R Z7564 u24 24) u88 88),Z35⟩,⟨Z960,(R Z4870 u102 102),Z960,Z960⟩,⟨Z2104,Z5491,Z2104,Z2104⟩,⟨(R u127 Z3049 127),Z6729,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z244,(R Z4156 u102 102),Z7841,Z244⟩,⟨Z1174,(R Z5004 u76 76),Z1174,Z1174⟩,⟨Z2358,(R Z5797 u102 102),Z2358,Z2358⟩,⟨(R u127 Z3253 127),Z6881,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4364,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1411,(R Z5158 u102 102),Z1411,Z1411⟩,⟨(R u113 Z2633 113),Z6078,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3515,Z7052,Z3515,Z3515⟩⟩,⟨⟨(R Z694 u30 30),Z4688,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u36 Z1770 36),(R Z5314 u86 86),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u63 Z2814 63),(R (R Z6391 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3710,Z7294,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3988 u86 86),(R (R Z7648 u98 98) u110 110),(R u65 Z69 65)⟩,⟨Z986,(R Z4918 u76 76),Z986,Z986⟩,⟨Z2144,(R Z5618 u102 102),Z2144,Z2144⟩,⟨(R Z3095 u44 44),Z6761,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z284,Z4208,Z284,Z284⟩,⟨Z1287,(R Z5036 u76 76),Z1287,Z1287⟩,⟨(R u49 Z2514 49),Z5837,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3323,(R (R Z6918 u24 24) u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u90 Z495 90),Z4470,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1464,(R Z5205 u86 86),Z1464,Z1464⟩,⟨Z2688,Z6135,Z2688,Z2688⟩,⟨Z3575,Z7117,Z3575,Z3575⟩⟩,⟨⟨(R u15 Z737 15),(R Z4738 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R Z5364 u86 86) u102 102),(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6462,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3747,(R (R Z7405 u24 24) u88 88),Z3747,Z3747⟩⟩⟩,⟨⟨⟨Z139,Z4038,(R Z7740 u98 98),Z139⟩,⟨(R Z1021 u88 88),(R (R Z4939 u76 76) u86 86),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R Z2214 u44 44),(R Z5673 u102 102),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3151 127),(R (R (R Z6802 u24 24) u88 88) u110 110),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4256 u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u94 (R u90 Z1332 90) 94),Z5070,(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨(R u113 Z2537 113),Z5967,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3412,(R (R Z6957 u24 24) u88 88),Z3412,Z3412⟩⟩,⟨⟨Z567,Z4528,Z567,Z567⟩,⟨(R u94 (R u90 Z1538 90) 94),Z5261,(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u113 Z2732 113),(R Z6219 u110 110),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3632,Z7173,Z3632,Z3632⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4772,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1929,(R Z5395 u86 86),Z1929,Z1929⟩,⟨(R u113 Z2946 113),Z6578,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3829,(R (R Z7499 u24 24) u88 88),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,(R (R Z7536 u24 24) u88 88),(R u65 Z22 65)⟩,⟨Z922,Z4810,Z922,Z922⟩,⟨(R u104 Z2009 104),Z5458,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u90 Z3004 90),(R Z6697 u110 110),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4104 u76 76),Z7794,(R u1 Z206 1)⟩,⟨Z1095,(R (R Z4982 u76 76) u102 102),Z1095,Z1095⟩,⟨Z2340,Z5741,Z2340,Z2340⟩,⟨(R u94 Z3221 94),(R Z6852 u110 110),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4333 u102 102),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1388,Z5120,Z1388,Z1388⟩,⟨(R Z2593 u98 98),Z6035,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3465,Z7014,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z657 79),Z4632,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1659,Z5295,Z1659,Z1659⟩,⟨Z2778,(R (R (R Z6362 u24 24) u88 88) u98 98),Z2778,Z2778⟩,⟨Z3679,(R Z7255 u98 98),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3927,(R Z7594 u98 98),(R u1 Z39 1)⟩,⟨Z966,Z4886,Z966,Z966⟩,⟨Z2109,Z5507,Z2109,Z2109⟩,⟨(R u127 Z3057 127),(R Z6738 u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z258,Z4172,Z7852,Z258⟩,⟨(R Z1180 u88 88),(R Z5011 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2368,(R Z5804 u102 102),Z2368,Z2368⟩,⟨(R u127 Z3259 127),(R (R Z6887 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z459,Z4424,Z459,Z459⟩,⟨(R u90 Z1421 90),(R Z5163 u102 102),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2645,Z6095,Z2645,Z2645⟩,⟨Z3536,(R (R Z7083 u24 24) u88 88),Z3536,Z3536⟩⟩,⟨⟨Z702,Z4704,Z702,Z702⟩,⟨(R Z1812 u100 100),(R Z5324 u86 86),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u127 Z2837 127),(R (R Z6399 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3721,(R (R Z7308 u24 24) u88 88),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4002,(R Z7656 u110 110),(R u1 Z91 1)⟩,⟨Z1000,(R Z4924 u76 76),Z1000,Z1000⟩,⟨Z2154,Z5625,Z2154,Z2154⟩,⟨(R u108 Z3100 108),Z6767,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4224,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R Z5044 u76 76),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R u113 Z2525 113),Z5851,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3351,Z6937,Z3351,Z3351⟩⟩,⟨⟨Z512,Z4484,Z512,Z512⟩,⟨(R u94 Z1478 94),Z5215,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R Z2696 u100 100),(R Z6154 u110 110),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3593,(R Z7134 u98 98),Z3593,Z3593⟩⟩,⟨⟨(R u79 Z748 79),(R Z4748 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1880,(R Z5370 u86 86),Z1880,Z1880⟩,⟨Z2886,Z6486,Z2886,Z2886⟩,⟨Z3765,(R (R Z7410 u24 24) u88 88),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z158,Z4046,(R (R Z7755 u98 98) u110 110),Z158⟩,⟨Z1027,(R (R Z4944 u76 76) u86 86),Z1027,Z1027⟩,⟨(R u108 Z2223 108),(R Z5717 u102 102),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3162 127),(R Z6814 u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4272 u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1341,(R Z5075 u86 86),Z1341,Z1341⟩,⟨(R u49 Z2542 49),(R (R Z5975 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3432,Z6974,Z3432,Z3432⟩⟩,⟨⟨Z579,Z4544,Z579,Z579⟩,⟨(R u94 (R Z1550 u86 86) 94),Z5266,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u113 Z2743 113),(R (R Z6238 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3641,(R (R Z7202 u24 24) u88 88),Z3641,Z3641⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4777,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1933,(R Z5402 u86 86),Z1933,Z1933⟩,⟨(R u113 Z2955 113),Z6595,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3842,(R (R Z7504 u24 24) u88 88),Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3878,(R (R Z7544 u24 24) u88 88),(R u65 Z26 65)⟩,⟨Z937,Z4836,Z937,Z937⟩,⟨(R u112 (R u104 Z2064 104) 112),(R Z5474 u102 102),(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,⟨(R u90 Z3010 90),Z6714,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4120 u76 76),(R Z7812 u110 110),(R u65 Z225 65)⟩,⟨Z1142,(R Z4989 u76 76),Z1142,Z1142⟩,⟨(R (R Z2344 u110 110) u111 111),Z5751,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨(R u63 Z3234 63),Z6860,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4340,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1393,(R Z5139 u102 102),Z1393,Z1393⟩,⟨(R u49 Z2607 49),(R (R Z6047 u24 24) u88 88),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3491,(R Z7033 u110 110),Z3491,Z3491⟩⟩,⟨⟨Z669,Z4644,Z669,Z669⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5300,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2800 u102 102),(R (R Z6367 u24 24) u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3684,Z7264,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3971,Z7603,(R u1 Z43 1)⟩,⟨Z972,(R Z4904 u76 76),Z972,Z972⟩,⟨Z2131,Z5596,Z2131,Z2131⟩,⟨Z3068,Z6745,Z3068,Z3068⟩⟩,⟨⟨Z264,Z4184,Z264,Z264⟩,⟨Z1248,(R (R Z5024 u76 76) u102 102),Z1248,Z1248⟩,⟨Z2373,(R Z5815 u102 102),Z2373,Z2373⟩,⟨(R u63 Z3266 63),Z6901,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z472,Z4440,Z472,Z472⟩,⟨Z1427,Z5190,Z1427,Z1427⟩,⟨(R u36 Z2666 36),Z6110,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3542,(R (R Z7089 u24 24) u88 88),Z3542,Z3542⟩⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z4724,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨Z1817,(R Z5345 u86 86),Z1817,Z1817⟩,⟨(R u127 Z2847 127),Z6418,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3735,(R (R Z7317 u24 24) u88 88),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4014 u102 102),(R Z7674 u110 110),(R u65 Z116 65)⟩,⟨Z1010,(R Z4929 u76 76),Z1010,Z1010⟩,⟨(R u108 Z2165 108),Z5637,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u108 Z3111 108),Z6790,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u15 Z302 15),Z4241,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u90 Z1323 90),(R Z5057 u86 86),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u113 Z2529 113),Z5872,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3378,(R (R Z6946 u24 24) u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z519 15),Z4502,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1490,(R Z5238 u102 102),Z1490,Z1490⟩,⟨Z2700,Z6163,Z2700,Z2700⟩,⟨Z3613,Z7142,Z3613,Z3613⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u111 111),(R Z4752 u86 86),(R (R (R u79 Z757 79) u80 80) u111 111),(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨Z1896,(R (R Z5383 u86 86) u102 102),Z1896,Z1896⟩,⟨(R (R Z2907 u88 88) u128 128),(R Z6539 u98 98),(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩,⟨Z3793,(R Z7450 u98 98),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z162,(R Z4056 u76 76),(R (R Z7764 u98 98) u110 110),Z162⟩,⟨Z1048,(R (R Z4950 u76 76) u86 86),Z1048,Z1048⟩,⟨(R u112 (R u108 Z2269 108) 112),(R Z5722 u102 102),(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨(R u127 Z3166 127),Z6820,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4284 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1355,(R Z5080 u86 86),Z1355,Z1355⟩,⟨(R u49 Z2546 49),(R Z5991 u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3437,(R Z6992 u98 98),Z3437,Z3437⟩⟩,⟨⟨(R Z590 u44 44),(R Z4590 u102 102),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5279 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2753,Z6283,Z2753,Z2753⟩,⟨Z3651,(R (R Z7207 u24 24) u88 88),Z3651,Z3651⟩⟩,⟨⟨Z864,Z4782,Z864,Z864⟩,⟨Z1943,(R Z5415 u86 86),Z1943,Z1943⟩,⟨Z2965,Z6619,Z2965,Z2965⟩,⟨Z3849,(R (R Z7510 u24 24) u88 88),Z3849,Z3849⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3861,(R (R (R (R Z7527 u24 24) u88 88) u98 98) u110 110),(R u1 Z8 1)⟩,⟨Z887,(R (R Z4790 u86 86) u102 102),Z887,Z887⟩,⟨Z1989,Z5436,Z1989,Z1989⟩,⟨(R Z2989 u26 26),(R Z6659 u110 110),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z190 u100 100),(R Z4080 u76 76),(R Z7772 u110 110),(R Z190 u100 100)⟩,⟨(R Z1071 u86 86),(R Z4958 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2295,Z5730,Z2295,Z2295⟩,⟨Z3194,(R Z6842 u98 98),Z3194,Z3194⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4302 u86 86),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1371,(R Z5087 u86 86),Z1371,Z1371⟩,⟨(R u49 Z2551 49),(R Z6015 u110 110),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3455,(R Z6999 u98 98),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z622 15),(R Z4604 u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5286,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2768,Z6303,Z2768,Z2768⟩,⟨Z3661,(R (R Z7214 u24 24) u88 88),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3883,(R (R (R Z7561 u24 24) u88 88) u110 110),(R u65 Z31 65)⟩,⟨Z950,Z4858,Z950,Z950⟩,⟨Z2084,Z5481,Z2084,Z2084⟩,⟨(R u63 Z3025 63),Z6722,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z237 65),Z4146,(R Z7837 u110 110),(R u65 Z237 65)⟩,⟨Z1167,(R Z4999 u76 76),Z1167,Z1167⟩,⟨Z2355,(R Z5793 u102 102),Z2355,Z2355⟩,⟨(R u63 Z3242 63),(R Z6878 u110 110),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4352,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1402,Z5146,Z1402,Z1402⟩,⟨(R u113 Z2623 113),Z6067,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3500,(R Z7043 u98 98),Z3500,Z3500⟩⟩,⟨⟨Z689,Z4672,Z689,Z689⟩,⟨(R u36 Z1724 36),Z5310,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R (R Z2805 u86 86) u102 102),(R (R (R Z6387 u24 24) u88 88) u110 110),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3701,Z7290,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3982,(R Z7643 u98 98),(R u65 Z64 65)⟩,⟨Z980,(R Z4910 u76 76),Z980,Z980⟩,⟨Z2141,Z5606,Z2141,Z2141⟩,⟨(R Z3092 u44 44),(R Z6754 u98 98),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z272,Z4196,Z272,Z272⟩,⟨(R u90 Z1264 90),(R Z5033 u76 76),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u49 Z2509 49),Z5826,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3317,Z6914,Z3317,Z3317⟩⟩,⟨⟨(R Z484 u26 26),Z4464,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1438,(R Z5200 u86 86),Z1438,Z1438⟩,⟨Z2682,Z6122,Z2682,Z2682⟩,⟨Z3560,(R Z7108 u98 98),Z3560,Z3560⟩⟩,⟨⟨(R u15 Z731 15),(R Z4733 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R (R u36 Z1839 36) u40 40) u44 44),(R Z5351 u86 86),(R (R (R u36 Z1839 36) u40 40) u44 44),(R (R (R u36 Z1839 36) u40 40) u44 44)⟩,⟨Z2859,Z6442,Z2859,Z2859⟩,⟨Z3742,(R (R (R Z7401 u24 24) u88 88) u98 98),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4028,(R Z7735 u98 98),(R u65 Z128 65)⟩,⟨(R Z1018 u88 88),(R Z4935 u76 76),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2189,Z5656,Z2189,Z2189⟩,⟨(R u63 Z3127 63),(R (R Z6797 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z315 15),Z4250,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u90 Z1329 90),Z5066,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u113 Z2534 113),Z5958,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3395,(R (R Z6953 u24 24) u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z556 79),(R Z4518 u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u94 (R u90 Z1532 90) 94),Z5255,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u49 Z2719 49),Z6183,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3618,(R Z7168 u110 110),Z3618,Z3618⟩⟩,⟨⟨(R u15 Z764 15),(R Z4768 u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1920 u102 102),(R (R Z5389 u86 86) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2932 49),(R Z6566 u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3826,(R (R Z7495 u24 24) u88 88),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R (R Z7531 u24 24) u88 88),(R u65 Z19 65)⟩,⟨(R u90 Z905 90),(R Z4798 u86 86),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u104 Z2004 104),(R Z5455 u102 102),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u90 Z2995 90),(R Z6691 u110 110),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4096 u76 76),(R Z7791 u110 110),(R u1 Z195 1)⟩,⟨Z1082,(R Z4965 u76 76),Z1082,Z1082⟩,⟨Z2319,Z5736,Z2319,Z2319⟩,⟨Z3208,(R Z6847 u98 98),Z3208,Z3208⟩⟩,⟨⟨(R u104 Z383 104),Z4320,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1381,Z5101,Z1381,Z1381⟩,⟨(R u113 Z2572 113),Z6026,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3462,Z7006,Z3462,Z3462⟩⟩,⟨⟨(R u79 Z647 79),(R Z4620 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1629 u30 30),Z5291,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2775,(R (R Z6350 u24 24) u88 88),Z2775,Z2775⟩,⟨Z3668,(R Z7251 u98 98),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3903,(R (R Z7565 u24 24) u88 88),(R u1 Z36 1)⟩,⟨Z961,(R Z4871 u102 102),Z961,Z961⟩,⟨Z2105,Z5492,Z2105,Z2105⟩,⟨(R u127 Z3050 127),Z6731,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z247,Z4160,(R Z7849 u110 110),Z247⟩,⟨(R Z1176 u88 88),(R Z5005 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2365,(R Z5799 u102 102),Z2365,Z2365⟩,⟨(R u127 Z3254 127),Z6882,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4366,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1412,(R Z5159 u102 102),Z1412,Z1412⟩,⟨(R u113 Z2634 113),Z6079,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3517,(R (R Z7054 u24 24) u88 88),Z3517,Z3517⟩⟩,⟨⟨(R Z695 u30 30),Z4692,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u36 Z1773 36),(R Z5316 u86 86),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u63 Z2815 63),(R (R Z6394 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3716,Z7295,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3992,(R Z7649 u98 98),(R Z87 u98 98)⟩,⟨Z990,(R Z4919 u76 76),Z990,Z990⟩,⟨Z2145,(R Z5619 u102 102),Z2145,Z2145⟩,⟨(R Z3096 u44 44),Z6762,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z294 u86 86),Z4212,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R Z5039 u76 76),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u49 Z2515 49),Z5840,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3324,Z6929,Z3324,Z3324⟩⟩,⟨⟨(R u90 Z502 90),Z4472,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R Z1469 u30 30),(R Z5206 u86 86),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2691,Z6138,Z2691,Z2691⟩,⟨Z3578,(R Z7128 u98 98),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z739 15),(R Z4740 u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1871,(R Z5365 u86 86),Z1871,Z1871⟩,⟨(R (R Z2883 u24 24) u40 40),Z6470,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3749,(R (R (R Z7407 u24 24) u88 88) u110 110),Z3749,Z3749⟩⟩⟩,⟨⟨⟨Z141,Z4040,(R (R Z7744 u98 98) u110 110),Z141⟩,⟨(R Z1022 u88 88),(R (R Z4940 u76 76) u86 86),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R u108 Z2217 108),(R Z5678 u102 102),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3152 127),(R (R Z6803 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4262 u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u94 (R u90 Z1333 90) 94),Z5071,(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R u113 Z2538 113),Z5970,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3417,(R (R Z6958 u24 24) u88 88),Z3417,Z3417⟩⟩,⟨⟨Z568,Z4532,Z568,Z568⟩,⟨(R u94 (R u90 Z1539 90) 94),Z5262,(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u113 Z2733 113),Z6223,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3635,(R (R Z7174 u24 24) u88 88),Z3635,Z3635⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4773,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1930,(R Z5398 u86 86),Z1930,Z1930⟩,⟨(R u113 Z2947 113),(R Z6586 u110 110),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3830,(R (R Z7500 u24 24) u88 88),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R (R Z7537 u24 24) u88 88),(R u65 Z23 65)⟩,⟨Z924,Z4812,Z924,Z924⟩,⟨(R u104 Z2010 104),Z5462,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u90 Z3006 90),Z6703,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4112 u76 76),Z7795,(R u1 Z211 1)⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z4983 u76 76),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2341,Z5742,Z2341,Z2341⟩,⟨(R (R Z3224 u110 110) u128 128),Z6854,(R (R Z3224 u110 110) u128 128),(R (R Z3224 u110 110) u128 128)⟩⟩,⟨⟨Z406,(R Z4334 u102 102),Z406,Z406⟩,⟨Z1389,Z5124,Z1389,Z1389⟩,⟨Z2594,Z6039,Z2594,Z2594⟩,⟨Z3467,Z7025,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z658 79),Z4638,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5296,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2779,(R (R (R Z6363 u24 24) u88 88) u98 98),Z2779,Z2779⟩,⟨Z3680,(R Z7256 u98 98),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3931,(R Z7595 u98 98),(R u1 Z40 1)⟩,⟨Z967,Z4888,Z967,Z967⟩,⟨Z2110,Z5508,Z2110,Z2110⟩,⟨(R u127 Z3061 127),Z6739,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z261,Z4178,Z261,Z261⟩,⟨Z1181,(R (R Z5021 u76 76) u102 102),Z1181,Z1181⟩,⟨(R Z2369 u48 48),(R Z5805 u102 102),(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u127 Z3261 127),(R Z6891 u98 98),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z460,Z4426,Z460,Z460⟩,⟨(R u90 Z1422 90),(R Z5164 u102 102),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2647,Z6098,Z2647,Z2647⟩,⟨Z3538,(R (R (R Z7085 u24 24) u88 88) u98 98),Z3538,Z3538⟩⟩,⟨⟨(R u94 Z703 94),Z4706,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R Z1813 u100 100),(R Z5325 u86 86),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2840 127),Z6402,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3722,(R (R (R Z7310 u24 24) u88 88) u98 98),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4004,Z7657,(R u1 Z92 1)⟩,⟨Z1004,(R Z4925 u76 76),Z1004,Z1004⟩,⟨Z2155,Z5630,Z2155,Z2155⟩,⟨(R u108 Z3105 108),(R (R Z6779 u24 24) u88 88),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4228,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z5054 u76 76),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u113 Z2526 113),Z5852,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3352,Z6943,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z513 15),Z4488,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u94 Z1479 94),Z5220,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R Z2697 u100 100),(R Z6155 u110 110),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3594,(R Z7135 u98 98),Z3594,Z3594⟩⟩,⟨⟨(R u79 Z749 79),(R Z4749 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1892,(R Z5371 u86 86),Z1892,Z1892⟩,⟨(R u104 Z2888 104),Z6487,(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3767,Z7411,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4048,(R Z7756 u98 98),(R u36 Z159 36)⟩,⟨Z1031,(R (R Z4945 u76 76) u86 86),Z1031,Z1031⟩,⟨(R u108 Z2224 108),(R Z5718 u102 102),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3163 127),Z6815,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4278 u86 86) u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1343,(R Z5076 u86 86),Z1343,Z1343⟩,⟨(R u49 Z2543 49),Z5978,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3433,(R Z6978 u110 110),Z3433,Z3433⟩⟩,⟨⟨(R Z587 u44 44),Z4548,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1553,Z5267,Z1553,Z1553⟩,⟨(R u113 Z2744 113),(R Z6255 u98 98),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3642,(R (R Z7203 u24 24) u88 88),Z3642,Z3642⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4778,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1934,(R Z5405 u86 86),Z1934,Z1934⟩,⟨(R u113 Z2956 113),Z6607,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3843,(R (R Z7506 u24 24) u88 88),Z3843,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3879,(R (R (R Z7553 u24 24) u88 88) u110 110),(R u65 Z27 65)⟩,⟨Z939,(R Z4850 u102 102),Z939,Z939⟩,⟨(R u112 (R u104 Z2065 104) 112),(R Z5475 u102 102),(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,⟨(R u90 Z3011 90),Z6715,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u65 Z226 65),Z4122,(R Z7813 u110 110),(R u65 Z226 65)⟩,⟨(R Z1150 u24 24),(R Z4990 u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R (R Z2345 u110 110) u111 111),Z5752,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨(R u63 Z3237 63),(R Z6870 u110 110),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4342,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1394,Z5141,Z1394,Z1394⟩,⟨(R u49 Z2609 49),Z6050,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3493,Z7034,Z3493,Z3493⟩⟩,⟨⟨Z671,Z4648,Z671,Z671⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5301,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2801 u86 86),(R (R Z6371 u24 24) u88 88),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3686,(R Z7279 u110 110),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3974 u76 76),Z7610,(R u1 Z44 1)⟩,⟨Z973,(R (R Z4905 u76 76) u86 86),Z973,Z973⟩,⟨Z2133,(R Z5599 u102 102),Z2133,Z2133⟩,⟨Z3071,Z6746,Z3071,Z3071⟩⟩,⟨⟨Z267,Z4186,Z267,Z267⟩,⟨(R Z1256 u26 26),(R (R Z5026 u76 76) u102 102),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2374 u48 48),(R Z5816 u102 102),(R Z2374 u48 48),(R Z2374 u48 48)⟩,⟨(R u63 Z3268 63),Z6902,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z480 u26 26),Z4444,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1429,(R Z5193 u86 86),Z1429,Z1429⟩,⟨(R u36 Z2667 36),Z6111,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3543,(R (R (R Z7091 u24 24) u88 88) u110 110),Z3543,Z3543⟩⟩,⟨⟨(R u15 Z726 15),Z4726,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u36 Z1821 36),(R Z5346 u86 86),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u127 Z2849 127),Z6426,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3737,(R (R Z7318 u24 24) u88 88),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4016 u102 102),Z7677,(R u65 Z117 65)⟩,⟨Z1011,(R Z4930 u76 76),Z1011,Z1011⟩,⟨(R u108 Z2166 108),Z5640,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u108 Z3113 108),Z6791,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u15 Z305 15),Z4242,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u90 Z1324 90),Z5060,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u113 Z2530 113),Z5883,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3380,(R (R Z6947 u24 24) u88 88),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z531 15),Z4504,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1491,Z5240,Z1491,Z1491⟩,⟨(R u49 Z2701 49),Z6166,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3614,Z7143,Z3614,Z3614⟩⟩,⟨⟨(R u15 Z759 15),Z4753,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1897,(R (R Z5384 u86 86) u102 102),Z1897,Z1897⟩,⟨Z2912,(R Z6547 u98 98),Z2912,Z2912⟩,⟨Z3794,Z7458,Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z173,(R (R Z4058 u76 76) u86 86),(R (R Z7765 u98 98) u110 110),Z173⟩,⟨Z1064,(R (R Z4951 u76 76) u86 86),Z1064,Z1064⟩,⟨(R u108 Z2271 108),(R Z5723 u102 102),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3175,(R Z6825 u110 110),Z3175,Z3175⟩⟩,⟨⟨Z349,(R Z4288 u86 86),Z349,Z349⟩,⟨Z1356,(R Z5081 u86 86),Z1356,Z1356⟩,⟨(R u49 Z2547 49),Z5998,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3439,(R Z6993 u98 98),Z3439,Z3439⟩⟩,⟨⟨(R Z591 u44 44),(R Z4592 u102 102),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5282 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2755,Z6287,Z2755,Z2755⟩,⟨Z3652,(R (R Z7209 u24 24) u88 88),Z3652,Z3652⟩⟩,⟨⟨Z876,Z4783,Z876,Z876⟩,⟨Z1944,(R Z5416 u86 86),Z1944,Z1944⟩,⟨Z2971,Z6622,Z2971,Z2971⟩,⟨Z3854,(R (R Z7511 u24 24) u88 88),Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3862,(R (R (R Z7528 u24 24) u88 88) u98 98),(R u1 Z9 1)⟩,⟨(R Z888 u26 26),(R Z4792 u86 86),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1998 u40 40),Z5441,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z2990 u26 26),Z6663,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4086 u76 76) u102 102),Z7773,(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1072 u86 86),(R Z4959 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2300,Z5731,Z2300,Z2300⟩,⟨(R Z3199 u30 30),(R (R Z6844 u98 98) u110 110),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4304 u86 86),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1375,Z5089,Z1375,Z1375⟩,⟨(R u113 Z2568 113),Z6018,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3456,(R Z7000 u98 98),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z634 15),(R Z4612 u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1606,Z5287,Z1606,Z1606⟩,⟨Z2769,(R Z6311 u98 98),Z2769,Z2769⟩,⟨Z3663,(R Z7234 u110 110),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3885,(R (R (R Z7562 u24 24) u88 88) u110 110),(R u65 Z32 65)⟩,⟨Z951,(R Z4868 u102 102),Z951,Z951⟩,⟨Z2095,Z5486,Z2095,Z2095⟩,⟨(R u63 Z3037 63),(R Z6727 u110 110),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4148,(R Z7838 u110 110),(R u65 Z238 65)⟩,⟨Z1168,(R Z5000 u76 76),Z1168,Z1168⟩,⟨Z2356,(R Z5794 u102 102),Z2356,Z2356⟩,⟨(R u63 Z3244 63),(R Z6879 u110 110),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4358,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1403,Z5147,Z1403,Z1403⟩,⟨(R u113 Z2624 113),Z6070,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3505,Z7047,Z3505,Z3505⟩⟩,⟨⟨(R Z692 u30 30),Z4676,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1737,Z5311,Z1737,Z1737⟩,⟨Z2806,(R (R Z6389 u24 24) u88 88),Z2806,Z2806⟩,⟨Z3703,Z7292,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3984,(R Z7644 u98 98),(R u65 Z66 65)⟩,⟨Z984,(R (R Z4912 u76 76) u102 102),Z984,Z984⟩,⟨Z2142,Z5607,Z2142,Z2142⟩,⟨Z3093,Z6755,Z3093,Z3093⟩⟩,⟨⟨Z273,Z4204,Z273,Z273⟩,⟨(R u90 Z1265 90),(R Z5034 u76 76),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u49 Z2510 49),Z5827,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3318,Z6915,Z3318,Z3318⟩⟩,⟨⟨(R Z485 u26 26),Z4466,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R Z1445 u76 76),(R Z5201 u86 86),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2684,(R Z6131 u98 98),Z2684,Z2684⟩,⟨Z3561,Z7112,Z3561,Z3561⟩⟩,⟨⟨(R u15 Z732 15),(R Z4734 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R (R u36 Z1840 36) u40 40) u44 44),(R Z5352 u86 86),(R (R (R u36 Z1840 36) u40 40) u44 44),(R (R (R u36 Z1840 36) u40 40) u44 44)⟩,⟨(R Z2880 u40 40),Z6446,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3745,(R (R Z7402 u24 24) u88 88),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4030,(R (R Z7737 u98 98) u110 110),(R u65 Z129 65)⟩,⟨(R Z1019 u88 88),(R Z4936 u76 76),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R Z2211 u44 44),Z5657,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3128 63),(R (R Z6798 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z317 15),Z4252,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u90 Z1330 90),Z5067,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u113 Z2535 113),Z5959,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3397,(R (R (R Z6955 u24 24) u88 88) u110 110),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z557 79),(R Z4520 u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u94 (R u90 Z1533 90) 94),(R Z5259 u102 102),(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u113 Z2727 113),(R Z6195 u98 98),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3619,(R Z7169 u110 110),Z3619,Z3619⟩⟩,⟨⟨(R u15 Z766 15),Z4769,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1922 u102 102),(R Z5390 u86 86),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2940 113),Z6570,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3827,(R (R (R Z7497 u24 24) u88 88) u110 110),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,(R (R Z7533 u24 24) u88 88),(R u65 Z20 65)⟩,⟨(R Z913 u86 86),(R Z4804 u102 102),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u104 Z2006 104),Z5456,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u90 Z2998 90),(R Z6693 u110 110),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4098 u76 76),(R Z7792 u110 110),(R u1 Z200 1)⟩,⟨Z1083,(R Z4979 u76 76),Z1083,Z1083⟩,⟨Z2338,Z5737,Z2338,Z2338⟩,⟨(R u94 Z3210 94),Z6848,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u104 Z386 104),Z4322,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1382,Z5116,Z1382,Z1382⟩,⟨(R u113 Z2574 113),Z6030,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3463,(R Z7012 u110 110),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z648 79),Z4624,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5292,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2776,(R (R Z6354 u24 24) u88 88),Z2776,Z2776⟩,⟨Z3675,(R (R Z7253 u98 98) u110 110),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3911 u86 86),(R (R Z7566 u24 24) u88 88),(R u1 Z37 1)⟩,⟨Z964,(R Z4874 u102 102),Z964,Z964⟩,⟨Z2107,Z5493,Z2107,Z2107⟩,⟨(R u127 Z3051 127),(R (R Z6734 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z249,Z4164,(R Z7850 u110 110),Z249⟩,⟨(R Z1177 u88 88),(R Z5009 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2366,(R Z5800 u102 102),Z2366,Z2366⟩,⟨(R u127 Z3256 127),Z6883,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4368,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1413,(R Z5160 u102 102),Z1413,Z1413⟩,⟨(R u113 Z2635 113),(R Z6087 u110 110),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3524,(R (R Z7068 u24 24) u88 88),Z3524,Z3524⟩⟩,⟨⟨(R Z696 u30 30),Z4698,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u36 Z1774 36),(R (R Z5318 u86 86) u102 102),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u63 Z2826 63),(R (R Z6395 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3718,Z7305,Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z88,Z3998,(R Z7650 u98 98),Z88⟩,⟨(R Z995 u24 24),(R (R Z4921 u76 76) u86 86),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2146,(R Z5622 u102 102),Z2146,Z2146⟩,⟨(R Z3097 u44 44),Z6763,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4220 u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u90 Z1317 90),(R Z5040 u76 76),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u49 Z2518 49),Z5844,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3325,(R (R Z6932 u24 24) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u90 Z504 90),(R Z4478 u102 102),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R Z1470 u30 30),(R Z5207 u86 86),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2694 u100 100),Z6139,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3589,(R Z7129 u98 98),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4742 u76 76) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1873,(R Z5366 u86 86),Z1873,Z1873⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6478 u110 110),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3756,(R (R Z7408 u24 24) u88 88),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z147,Z4042,(R Z7745 u98 98),Z147⟩,⟨Z1023,(R (R Z4941 u76 76) u86 86),Z1023,Z1023⟩,⟨(R u108 Z2218 108),Z5690,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3153 127),(R (R Z6804 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4266 u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1334 90),Z5072,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u113 Z2540 113),(R (R Z5973 u24 24) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3418,(R Z6972 u98 98),Z3418,Z3418⟩⟩,⟨⟨Z573,Z4536,Z573,Z573⟩,⟨(R u94 Z1542 94),Z5263,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2738 113),Z6227,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3637,(R (R Z7188 u24 24) u88 88),Z3637,Z3637⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4775 u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1931,(R Z5400 u86 86),Z1931,Z1931⟩,⟨(R u113 Z2952 113),(R Z6587 u110 110),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3831,(R (R (R Z7502 u24 24) u88 88) u98 98),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3876,(R (R Z7538 u24 24) u88 88),(R u65 Z24 65)⟩,⟨Z925,Z4827,Z925,Z925⟩,⟨Z2015,Z5463,Z2015,Z2015⟩,⟨(R u90 Z3007 90),Z6710,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4116 u76 76),Z7796,(R u1 Z213 1)⟩,⟨(R (R Z1102 u24 24) u30 30),(R Z4984 u76 76),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R (R Z2342 u110 110) u111 111),Z5746,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨(R u63 Z3232 63),Z6855,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4335 u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1390,Z5125,Z1390,Z1390⟩,⟨(R u49 Z2597 49),Z6043,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3488,(R Z7031 u110 110),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z659 79),Z4640,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5297,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2781,(R (R Z6365 u24 24) u88 88),Z2781,Z2781⟩,⟨Z3682,(R Z7261 u110 110),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3942,(R Z7601 u110 110),(R u1 Z41 1)⟩,⟨Z969,Z4902,Z969,Z969⟩,⟨Z2116,Z5587,Z2116,Z2116⟩,⟨(R u127 Z3062 127),Z6742,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z262,Z4180,Z262,Z262⟩,⟨Z1235,(R (R Z5022 u76 76) u102 102),Z1235,Z1235⟩,⟨(R Z2370 u48 48),(R Z5809 u102 102),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R (R u127 (R Z3263 u111 111) 127) u128 128),(R Z6897 u110 110),(R (R u127 (R Z3263 u111 111) 127) u128 128),(R (R u127 (R Z3263 u111 111) 127) u128 128)⟩⟩,⟨⟨Z466,Z4428,Z466,Z466⟩,⟨(R u90 Z1424 90),Z5165,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u36 Z2664 36),Z6103,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3539,(R (R Z7086 u24 24) u88 88),Z3539,Z3539⟩⟩,⟨⟨(R u94 Z705 94),Z4708,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R Z1814 u100 100),(R Z5341 u86 86),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2841 127),(R Z6411 u98 98),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3724,(R (R Z7311 u24 24) u88 88),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4006,(R Z7663 u110 110),(R u1 Z104 1)⟩,⟨Z1005,(R Z4926 u76 76),Z1005,Z1005⟩,⟨Z2156,Z5635,Z2156,Z2156⟩,⟨Z3106,(R Z6783 u98 98),Z3106,Z3106⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4232,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u94 (R u90 Z1321 90) 94),(R Z5055 u76 76),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u113 Z2527 113),Z5860,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3357,Z6944,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z517 15),Z4492,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u94 Z1481 94),Z5221,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R Z2698 u100 100),Z6159,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3595,Z7139,Z3595,Z3595⟩⟩,⟨⟨(R u79 Z751 79),(R Z4750 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1893,(R Z5372 u86 86),Z1893,Z1893⟩,⟨(R u104 Z2891 104),Z6490,(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3773,Z7432,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4052 u76 76),(R Z7757 u98 98),(R u36 Z160 36)⟩,⟨Z1032,(R (R Z4946 u76 76) u86 86),Z1032,Z1032⟩,⟨(R u108 Z2225 108),(R Z5719 u102 102),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3164 127),Z6816,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4280 u86 86) u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1344,(R Z5077 u86 86),Z1344,Z1344⟩,⟨(R u49 Z2544 49),Z5979,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3434,Z6979,Z3434,Z3434⟩⟩,⟨⟨(R Z588 u44 44),Z4550,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5277 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2745 113),Z6271,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3644,(R (R (R Z7205 u24 24) u88 88) u98 98),Z3644,Z3644⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4779,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1941,(R Z5406 u86 86),Z1941,Z1941⟩,⟨(R u113 Z2958 113),(R Z6614 u110 110),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3847,(R (R (R Z7508 u24 24) u88 88) u110 110),Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3880,(R (R Z7554 u24 24) u88 88),(R u65 Z28 65)⟩,⟨Z941,Z4852,Z941,Z941⟩,⟨(R u112 (R u104 Z2076 104) 112),(R Z5478 u102 102),(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,⟨Z3012,Z6716,Z3012,Z3012⟩⟩,⟨⟨(R u65 Z227 65),(R Z4126 u86 86),(R Z7814 u110 110),(R u65 Z227 65)⟩,⟨(R Z1151 u24 24),(R Z4991 u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2347 u111 111),(R Z5789 u102 102),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u63 Z3238 63),Z6871,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4344,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1399,Z5142,Z1399,Z1399⟩,⟨(R u49 Z2610 49),Z6054,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3495,Z7036,Z3495,Z3495⟩⟩,⟨⟨Z676,Z4656,Z676,Z676⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5302,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2802 u86 86) u102 102),(R (R Z6378 u24 24) u88 88),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3688,Z7282,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3976 u76 76),(R Z7619 u110 110),(R u1 Z45 1)⟩,⟨Z974,(R Z4906 u76 76),Z974,Z974⟩,⟨Z2134,Z5600,Z2134,Z2134⟩,⟨Z3075,Z6747,Z3075,Z3075⟩⟩,⟨⟨Z268,Z4188,Z268,Z268⟩,⟨(R Z1259 u26 26),(R (R Z5027 u76 76) u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5818,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3269 63),(R (R Z6903 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z481,Z4448,Z481,Z481⟩,⟨(R u90 Z1431 90),(R Z5195 u86 86),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2669,(R (R Z6114 u24 24) u88 88),Z2669,Z2669⟩,⟨Z3553,(R (R Z7092 u24 24) u88 88),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z727 15),Z4728,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u36 Z1822 36),(R Z5347 u86 86),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u127 Z2850 127),(R Z6434 u110 110),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3738,(R (R Z7319 u24 24) u88 88),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4020,(R Z7682 u110 110),(R u65 Z118 65)⟩,⟨Z1012,(R Z4931 u76 76),Z1012,Z1012⟩,⟨Z2172,Z5650,Z2172,Z2172⟩,⟨(R u108 Z3117 108),(R (R Z6793 u24 24) u88 88),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u15 Z308 15),Z4243,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u94 (R u90 Z1325 90) 94),Z5062,(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R u113 Z2531 113),Z5951,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3392,(R (R (R Z6949 u24 24) u88 88) u98 98),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z550 79),Z4506,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1499,Z5244,Z1499,Z1499⟩,⟨(R u49 Z2705 49),Z6171,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3615,(R Z7148 u110 110),Z3615,Z3615⟩⟩,⟨⟨(R u15 Z760 15),Z4757,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1911,(R (R Z5385 u86 86) u102 102),Z1911,Z1911⟩,⟨(R u49 Z2917 49),(R (R Z6555 u98 98) u110 110),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3810,(R (R Z7489 u24 24) u88 88),Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z179,(R (R Z4060 u76 76) u86 86),(R Z7766 u98 98),Z179⟩,⟨Z1065,(R Z4953 u76 76),Z1065,Z1065⟩,⟨(R u112 (R u108 Z2274 108) 112),(R Z5724 u102 102),(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨Z3177,Z6826,Z3177,Z3177⟩⟩,⟨⟨Z353,(R Z4292 u86 86),Z353,Z353⟩,⟨Z1362,(R Z5082 u86 86),Z1362,Z1362⟩,⟨(R u49 Z2548 49),Z5999,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3451,(R Z6995 u98 98),Z3451,Z3451⟩⟩,⟨⟨Z618,(R Z4596 u102 102),Z618,Z618⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5283 u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2761,(R (R Z6294 u24 24) u88 88),Z2761,Z2761⟩,⟨Z3654,(R (R (R Z7211 u24 24) u88 88) u110 110),Z3654,Z3654⟩⟩,⟨⟨Z877,(R Z4784 u86 86),Z877,Z877⟩,⟨(R Z1948 u40 40),(R Z5417 u86 86),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2977,Z6623,Z2977,Z2977⟩,⟨Z3858,(R (R (R Z7522 u24 24) u88 88) u98 98),Z3858,Z3858⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33367 ok33367)
