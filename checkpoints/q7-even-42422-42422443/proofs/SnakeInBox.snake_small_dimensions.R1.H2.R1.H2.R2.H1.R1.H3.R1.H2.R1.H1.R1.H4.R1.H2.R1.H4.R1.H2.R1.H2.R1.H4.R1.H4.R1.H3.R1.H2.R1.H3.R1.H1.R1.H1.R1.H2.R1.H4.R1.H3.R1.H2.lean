import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s18634 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1117002666804314156) (lf 90117) (lf 90117)) (node (lf 16443187365) (lf 7748515306650433257508) (lf 16443187365) (lf 16443187365)) (lf 16846250187) (lf 3383707)) (node (node (lf 109960827576452) (lf 9150666034429723279432) (lf 109960827576452) (lf 109960827576452)) (node (lf 15369576645) (lf 107764488110136) (lf 15369576645) (lf 15369576645)) (lf 16712130803) (lf 107214598045750)) (node (node (lf 1220629) (lf 81372987424776) (lf 1220629) (lf 1220629)) (lf 61028197556239) (lf 3162371) (lf 79167790219280)) (node (node (lf 1466531) (lf 115458116829196) (lf 1466531) (lf 1466531)) (lf 66526426865689) (lf 3342661) (lf 8322187288))) (node (node (node (lf 7158066364012550996100) (lf 1116992771199598646) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 135801968418983) (lf 8707836070477622345764) (lf 135801968418983) (lf 135801968418983)) (lf 7449731119) (lf 95668450738200)) (node (node (lf 1155085) (lf 1117024657037197396) (lf 1155085) (lf 1155085)) (node (lf 8486430125394151096454) (lf 134152767569976) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 13872528070710125068344) (lf 131952334995520)) (node (node (lf 31337759285257) (lf 9002893888271801679880) (lf 31337759285257) (lf 31337759285257)) (lf 12396716465226540187664) (lf 3375385) (lf 79173159436304)) (node (node (lf 3825508361) (lf 7231952420594004721684) (lf 3825508361) (lf 3825508361)) (lf 876645) (lf 3162451) (lf 117653515894812))) (node (node (node (lf 10000375941) (lf 963880277192015936) (lf 10000375941) (lf 10000375941)) (node (lf 8120639513) (lf 129753513033766) (lf 8120639513) (lf 8120639513)) (lf 16175194349) (lf 95668450738204)) (node (node (lf 11745239183) (lf 945837291984273428) (lf 11745239183) (lf 11745239183)) (node (lf 110514274869385) (lf 118760409858116) (lf 110514274869385) (lf 110514274869385)) (lf 2056435) (lf 963883580894396494)) (node (node (lf 1279038238836817932) (lf 7231862344203410636812) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 64327135158293) (lf 3227941) (lf 6040158232)) (node (node (lf 11142328850567594852366) (lf 9002920916466635718676) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1597603) (lf 3539291) (lf 109959484866588))) (node (node (node (lf 13355901063) (lf 1117010363385823296) (lf 13355901063) (lf 13355901063)) (node (lf 11806492703664705568800) (lf 1062942977796210730) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 9224480056519836713138) (lf 13086752812)) (node (node (lf 10805715085) (lf 134148203872319) (lf 10805715085) (lf 10805715085)) (node (lf 1053955576127045770) (lf 1098993765584617552) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 2105595) (lf 117658683932758)) (node (node (lf 1237135) (lf 101164465455116) (lf 1237135) (lf 1237135)) (lf 118211661586583) (lf 3424567) (lf 136347495432216)) (node (node (lf 1378164161762451490) (lf 6789167521225479897124) (lf 1378164161762451490) (lf 1378164161762451490)) (lf 6912794663) (lf 3252619) (lf 963870381587218476)))) (node (node (node (node (lf 1204357) (lf 131948912214060) (lf 1204357) (lf 1204357)) (node (lf 2007189) (lf 9002893903664964468772) (lf 2007189) (lf 2007189)) (lf 62129722712109) (lf 3539327)) (node (node (lf 2885787659) (lf 113255738146894) (lf 2885787659) (lf 2885787659)) (node (lf 56630151028807) (lf 108863999754296) (lf 56630151028807) (lf 56630151028807)) (lf 16577880279) (lf 963870386754863158)) (node (node (lf 10000416900) (lf 738665111048454152) (lf 10000416900) (lf 10000416900)) (lf 131405532717199) (lf 3318163) (lf 900799095143497744)) (node (node (lf 1368103) (lf 9002983962463372509196) (lf 1368103) (lf 1368103)) (lf 136903762043081) (lf 3375433) (lf 131948912263192))) (node (node (node (lf 2483101701) (lf 900819987072614454) (lf 2483101701) (lf 2483101701)) (node (lf 1107986675685179542) (lf 93469628776486) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 16175194287) (lf 113262784528408)) (node (node (lf 9887652997286160605194) (lf 1117010363385856086) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 44535120453701) (lf 9002902928456405270596) (lf 44535120453701) (lf 44535120453701)) (lf 141303956283609) (lf 10939760704)) (node (node (lf 84628054252200188107210772) (lf 1062924286098538504) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 102158438020456222141603906) (lf 3490073) (lf 109955994845208)) (node (node (lf 10994736874783114616866) (lf 9002839851673342902292) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1990885) (lf 3375445) (lf 8321859612))) (node (node (node (lf 13221666949) (lf 109959484866624) (lf 13221666949) (lf 13221666949)) (node (lf 1466523) (lf 7969822195638356869162) (lf 1466523) (lf 1466523)) (lf 7852679251) (lf 109962102112284)) (node (node (lf 11745222791) (lf 90166329475108) (lf 11745222791) (lf 11745222791)) (node (lf 972888033719779464) (lf 134153572876356) (lf 972888033719779464) (lf 972888033719779464)) (lf 1711438235534573684) (lf 113262784905294)) (node (node (lf 270351) (lf 90169349013516) (lf 270351) (lf 270351)) (lf 64327135043605) (lf 3424553) (lf 100059853537304)) (node (node (lf 16040452267) (lf 1098959680724140052) (lf 16040452267) (lf 16040452267)) (lf 7315693605) (lf 3228003) (lf 6040485916))) (node (node (node (lf 1677860873) (lf 136347764326464) (lf 1677860873) (lf 1677860873)) (node (lf 581699) (lf 8707836073776157229098) (lf 581699) (lf 581699)) (lf 68727597867093) (lf 10939482156)) (node (node (lf 3422724115) (lf 14496292952) (lf 3422724115) (lf 3422724115)) (node (lf 1941707) (lf 16375513168) (lf 1941707) (lf 1941707)) (lf 2056431) (lf 136352529055834)) (node (node (lf 4362346525) (lf 882782498147827724) (lf 4362346525) (lf 4362346525)) (lf 1108004270019068054) (lf 3375425) (lf 109957203165208)) (node (node (lf 12282388627) (lf 7748398213060121411620) (lf 12282388627) (lf 12282388627)) (lf 16577781927) (lf 3449251) (lf 100063880069164)))) (node (node (node (node (lf 1204359) (lf 1117024657037197356) (lf 1204359) (lf 1204359)) (node (lf 65424767508531) (lf 972867685371740196) (lf 65424767508531) (lf 65424767508531)) (lf 13429734148749317144620) (lf 900809545336029200)) (node (node (lf 10403029131) (lf 1117005965339344974) (lf 10403029131) (lf 10403029131)) (node (lf 127007486189767) (lf 12348686392) (lf 127007486189767) (lf 127007486189767)) (lf 16577650871) (lf 109964249595968)) (node (node (lf 5838921751) (lf 6789167505832317108232) (lf 5838921751) (lf 5838921751)) (lf 130855776895118) (lf 3293453) (lf 900799096351686672)) (node (node (lf 127005338427527) (lf 738671708118220820) (lf 127005338427527) (lf 127005338427527)) (lf 12765696389844703002650) (lf 3244363) (lf 131949717749784))) (node (node (node (lf 4630618117) (lf 7896134305132256542774) (lf 4630618117) (lf 4630618117)) (node (lf 35737953558553) (lf 8707691956389057855526) (lf 35737953558553) (lf 35737953558553)) (lf 16040911023) (lf 10939482136)) (node (node (lf 79174300680324) (lf 136347764326490) (lf 79174300680324) (lf 79174300680324)) (node (lf 44535120453641) (lf 945863679390908484) (lf 44535120453641) (lf 44535120453641)) (lf 1153058410315284696) (lf 109956800512067)) (node (node (lf 1269787) (lf 129751499767816) (lf 1269787) (lf 1269787)) (lf 117661905731730) (lf 3473693) (lf 136347495137304)) (node (node (lf 1053937981793255562) (lf 7748515297854340235284) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 1990887) (lf 3424599) (lf 109955995140124))) (node (node (node (lf 4765048839) (lf 1080977167783411776) (lf 4765048839) (lf 4765048839)) (node (lf 2056347) (lf 7305793452179133595690) (lf 2056347) (lf 2056347)) (lf 16846332147) (lf 13086965788)) (node (node (lf 44531361882121) (lf 101161445752888) (lf 44531361882121) (lf 44531361882121)) (node (lf 1663051) (lf 9002956972751445442630) (lf 1663051) (lf 1663051)) (lf 1056887) (lf 131954482479188)) (node (node (lf 778267) (lf 7305676342096147333132) (lf 778267) (lf 778267)) (lf 103366625961301253300994070) (lf 3522861) (lf 1080963973643681816)) (node (node (lf 131403384971407) (lf 9002956945263654748180) (lf 131403384971407) (lf 131403384971407)) (lf 16443613413) (lf 3285391) (lf 117653784674332))) (node (node (node (lf 79791760533807327459983364) (lf 1080973869248577608) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1630403) (lf 8707691962986127622194) (lf 1630403) (lf 1630403)) (lf 16712114405) (lf 95668450885678)) (node (node (lf 10403094675) (lf 6051162634893771505672) (lf 10403094675) (lf 10403094675)) (node (lf 1613965) (lf 9003074072938827055186) (lf 1613965) (lf 1613965)) (lf 8658067569) (lf 131952335093872)) (node (node (lf 1319057) (lf 8707745985290935238668) (lf 1319057) (lf 1319057)) (lf 48934106603593) (lf 3506497) (lf 113255335444504)) (node (node (lf 1515699) (lf 7231952429390097743908) (lf 1515699) (lf 1515699)) (lf 7315742763) (lf 3219847) (lf 117653516058668)))) (node (node (node (node (lf 1335435) (lf 900819985864589366) (lf 1335435) (lf 1335435)) (node (lf 101717107859607) (lf 7969939285930133831716) (lf 101717107859607) (lf 101717107859607)) (lf 1957999) (lf 10938974232)) (node (node (lf 13624270987) (lf 1117010363385823316) (lf 13624270987) (lf 13624270987)) (node (lf 127008023109831) (lf 9002956965054864048184) (lf 127008023109831) (lf 127008023109831)) (lf 13872528070710259515448) (lf 117658683621440)) (node (node (lf 14429642887) (lf 7969822176946659196936) (lf 14429642887) (lf 14429642887)) (lf 44535523123217) (lf 3457297) (lf 79170877685776)) (node (node (lf 1035927981061849222) (lf 91269397528596) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 778319) (lf 3457359) (lf 4295327772))) (node (node (node (lf 9463472261) (lf 8855401025763917086774) (lf 9463472261) (lf 9463472261)) (node (lf 66524279136281) (lf 108862791794726) (lf 66524279136281) (lf 66524279136281)) (lf 1657395039200723052) (lf 13087244312)) (node (node (lf 3154239499) (lf 972852292678778888) (lf 3154239499) (lf 3154239499)) (node (lf 48933703852041) (lf 7969939303522319876164) (lf 48933703852041) (lf 48933703852041)) (lf 1153058410315055288) (lf 109964249743432)) (node (node (lf 10477894764999764770828) (lf 7748299120674179547148) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 64327403610195) (lf 3408159) (lf 109955994976280)) (node (node (lf 59926403915789) (lf 9002893894868871446548) (lf 59926403915789) (lf 59926403915789)) (lf 1925315) (lf 3359067) (lf 8322023452))) (node (node (node (lf 13355786375) (lf 136347495596096) (lf 13355786375) (lf 13355786375)) (node (lf 516151) (lf 108863060230186) (lf 516151) (lf 516151)) (lf 16577880243) (lf 13087244316)) (node (node (lf 9731956877) (lf 1062957271447494724) (lf 9731956877) (lf 9731956877)) (node (lf 12175328513094792527882) (lf 13556645962) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 1007711) (lf 117658683654230)) (node (node (lf 1319063) (lf 7231925394598193938444) (lf 1319063) (lf 1319063)) (lf 119311441748119) (lf 3277107) (lf 5637668888)) (node (node (lf 1966254) (lf 129752305074196) (lf 1966254) (lf 1966254)) (lf 16443547813) (lf 3482023) (lf 95663149137964))) (node (node (node (lf 900799099506311300) (lf 9150548940839411433544) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11953940565910847266882) (lf 945853783786258482) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 8121147495) (lf 95668451098670)) (node (node (lf 12013756563) (lf 8707493781512778776584) (lf 12013756563) (lf 12013756563)) (node (lf 1695823) (lf 134156257230956) (lf 1695823) (lf 1695823)) (lf 8657969217) (lf 79167790186512)) (node (node (lf 417827) (lf 111060070252556) (lf 417827) (lf 417827)) (lf 48934106505241) (lf 3195205) (lf 117653516222488)) (node (node (lf 1515685) (lf 7748461263454904713252) (lf 1515685) (lf 1515685)) (lf 15906726091) (lf 3473789) (lf 8322023468))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 109959484866604) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16443187349) (lf 7969876235535350530084) (lf 16443187349) (lf 16443187349)) (lf 15772246187) (lf 3408255)) (node (node (lf 1138699) (lf 1080973870054113352) (lf 1138699) (lf 1138699)) (node (lf 1026930679425286276) (lf 8707746009480191049784) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16712130791) (lf 900827140072210486)) (node (node (lf 15944596496403) (lf 9002677715489687502856) (lf 15944596496403) (lf 15944596496403)) (lf 100949364644900102929432590) (lf 3187075) (lf 79169132396560)) (node (node (lf 1351717) (lf 9002956940865608237068) (lf 1351717) (lf 1351717)) (lf 66526426767385) (lf 3162439) (lf 117653784674328))) (node (node (node (lf 1089541) (lf 100063880151094) (lf 1089541) (lf 1089541)) (node (lf 828762948696850582) (lf 9002983975657512042532) (lf 828762948696850582) (lf 828762948696850582)) (lf 16175194347) (lf 10939269144)) (node (node (lf 24740957921293) (lf 131949717749844) (lf 24740957921293) (lf 24740957921293)) (node (lf 8486466154191170060422) (lf 9003074058645175894072) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 136905775554777) (lf 131954482479168)) (node (node (lf 48929945329673) (lf 108860778528776) (lf 48929945329673) (lf 48929945329673)) (lf 1513271052884049936) (lf 3408153) (lf 2953019416)) (node (node (lf 162731479318536) (lf 7748461254658811691028) (lf 162731479318536) (lf 162731479318536)) (lf 106994141370981130044981282) (lf 3227987) (lf 6040158236))) (node (node (node (lf 11074117765) (lf 109957203165248) (lf 11074117765) (lf 11074117765)) (node (lf 16711622839) (lf 134151559610406) (lf 16711622839) (lf 16711622839)) (lf 17248952557) (lf 107214597963804)) (node (node (lf 13892722831) (lf 972858889748545556) (lf 13892722831) (lf 13892722831)) (node (lf 119310502125705) (lf 8707836088069808390212) (lf 119310502125705) (lf 119310502125705)) (lf 2056427) (lf 963883583041880142)) (node (node (lf 1279039888305586188) (lf 7305649320498383061004) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 64327403610181) (lf 3260709) (lf 131948911886360)) (node (node (lf 11142328850567594819598) (lf 945837291111841812) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 8929278100447367282850) (lf 3318163) (lf 113255335444508))) (node (node (node (lf 13356032135) (lf 131948912263232) (lf 13356032135) (lf 13356032135)) (node (lf 1441222253865320480) (lf 115460130095146) (lf 1441222253865320480) (lf 1441222253865320480)) (lf 2007157) (lf 109962102112300)) (node (node (lf 10805715081) (lf 14093639762) (lf 10805715081) (lf 10805715081)) (node (lf 1663173) (lf 14496235600) (lf 1663173) (lf 1663173)) (lf 2105591) (lf 117660831416406)) (node (node (lf 87971266216078) (lf 8707691942095406694412) (lf 87971266216078) (lf 87971266216078)) (lf 135804116066455) (lf 3473719) (lf 8322023448)) (node (node (lf 11289920813158002606098) (lf 7231889378995314442276) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 16040911047) (lf 3375481) (lf 100061598367788)))) (node (node (node (node (lf 1335429) (lf 136347495596076) (lf 1335429) (lf 1335429)) (node (lf 16443023509) (lf 108862657576996) (lf 16443023509) (lf 16443023509)) (lf 68727060930661) (lf 13086916643)) (node (node (lf 5033271307) (lf 1117005965339295822) (lf 5033271307) (lf 5033271307)) (node (lf 98531217785703672605851654) (lf 7969903268128231079992) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16577880247) (lf 107214598258742)) (node (node (lf 1237015) (lf 90169080578056) (lf 1237015) (lf 1237015)) (lf 131405532684431) (lf 3211529) (lf 900799095143661584)) (node (node (lf 3691372583) (lf 129751768203276) (lf 3691372583) (lf 3691372583)) (lf 16711885001) (lf 3424585) (lf 136347495645208))) (node (node (node (lf 4630585349) (lf 8855337975369133785142) (lf 4630585349) (lf 4630585349)) (node (lf 1107986125593821334) (lf 7231952430489609371686) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 16040943823) (lf 13086916632)) (node (node (lf 9887652997286160605188) (lf 117656066408534) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 48933166964805) (lf 909834882237677636) (lf 48933166964805) (lf 48933166964805)) (lf 141303956283577) (lf 13087244352)) (node (node (lf 84628054252196339615170568) (lf 115457848393736) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 102158438002440724053245970) (lf 3522841) (lf 5637373976)) (node (node (lf 90068884478223274941366282) (lf 7305793440084505690132) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1876163) (lf 3539285) (lf 100059853537308))) (node (node (node (lf 13221798021) (lf 113255335444544) (lf 13221798021) (lf 13221798021)) (node (lf 2056371) (lf 101166478721066) (lf 2056371) (lf 2056371)) (lf 7852679219) (lf 113262784528412)) (node (node (lf 13892706439) (lf 11006631972) (lf 13892706439) (lf 13892706439)) (node (lf 110514207752328) (lf 9003074065242245660740) (lf 110514207752328) (lf 110514207752328)) (lf 1711438235534573676) (lf 117660831105108)) (node (node (lf 778273) (lf 6272640659568023879692) (lf 778273) (lf 778273)) (lf 12544308436063486623764) (lf 3162411) (lf 900819985864507416)) (node (node (lf 11745419407) (lf 7969939277134040809492) (lf 11745419407) (lf 11745419407)) (lf 7852564549) (lf 3309923) (lf 131948912214044))) (node (node (node (lf 40133852274697) (lf 927851480038883400) (lf 40133852274697) (lf 40133852274697)) (node (lf 614467) (lf 129753781469226) (lf 614467) (lf 614467)) (lf 13724918087124272316500) (lf 136350381572140)) (node (node (lf 5570207763) (lf 1062968266563772504) (lf 5570207763) (lf 5570207763)) (node (lf 1663117) (lf 8707836095766389784658) (lf 1663117) (lf 1663117)) (lf 2023663) (lf 10939760730)) (node (node (lf 2214797329) (lf 7748515293456293724172) (lf 2214797329) (lf 2214797329)) (lf 1108004270018969750) (lf 3408193) (lf 1080973869248479256)) (node (node (lf 16308953267) (lf 7969759141945038684196) (lf 16308953267) (lf 16308953267)) (lf 15503777959) (lf 3506553) (lf 109955995140140)))) (node (node (node (node (lf 1335431) (lf 131949717749804) (lf 1335431) (lf 1335431)) (node (lf 93696104730989123407855638) (lf 11006509092) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 16175177963) (lf 900827137522073616)) (node (node (lf 11476770955) (lf 113258019897422) (lf 11476770955) (lf 11476770955)) (node (lf 113812943986823) (lf 1062950674377605176) (lf 113812943986823) (lf 113812943986823)) (lf 9150697582724241866934) (lf 113260637044800)) (node (node (lf 12282159251) (lf 93467615510536) (lf 12282159251) (lf 12282159251)) (lf 130855776862350) (lf 3326221) (lf 8855337954478412857360)) (node (node (lf 819750800901554310) (lf 90169885884436) (lf 819750800901554310) (lf 819750800901554310)) (lf 12765696389844702937114) (lf 3293515) (lf 136347764326424))) (node (node (node (lf 2483200005) (lf 963870381587464246) (lf 2483200005) (lf 2483200005)) (node (lf 66524816023607) (lf 7748515307749944885286) (lf 66524816023607) (lf 66524816023607)) (lf 16040714415) (lf 13086965784)) (node (node (lf 1171471) (lf 882780300131205128) (lf 1171471) (lf 1171471)) (node (lf 48933703852101) (lf 972885277557784644) (lf 48933703852101) (lf 48933703852101)) (lf 1153058410315284664) (lf 109964249694280)) (node (node (lf 6107144219) (lf 134149546344456) (lf 6107144219) (lf 6107144219)) (lf 1089988771729391762) (lf 3490077) (lf 8321728536)) (node (node (lf 24741897609229) (lf 7969876226739257507860) (lf 24741897609229) (lf 24741897609229)) (lf 1892547) (lf 3473751) (lf 5637668892))) (node (node (node (lf 9597689991) (lf 117653516222528) (lf 9597689991) (lf 9597689991)) (node (lf 16845791403) (lf 882798990822244394) (lf 16845791403) (lf 16845791403)) (lf 16443662547) (lf 131952334995484)) (node (node (lf 44532435656717) (lf 891820484734795844) (lf 44532435656717) (lf 44532435656717)) (node (lf 58829979639883) (lf 118760544075846) (lf 58829979639883) (lf 58829979639883)) (lf 1056879) (lf 136352529055828)) (node (node (lf 778263) (lf 765688907835981836) (lf 778263) (lf 778263)) (lf 103367511432038939215151126) (lf 3359023) (lf 1116992771199516696)) (node (node (lf 1071952929991475342) (lf 118757188632596) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 15906676933) (lf 3375473) (lf 136347495645212))) (node (node (node (lf 110510650499207) (lf 1117002666804412488) (lf 110510650499207) (lf 110510650499207)) (node (lf 1663171) (lf 882803388868755506) (lf 1663171) (lf 1663171)) (lf 136355885498596) (lf 107214061174830)) (node (node (lf 14161191059) (lf 6272523563778688778248) (lf 14161191059) (lf 14161191059)) (node (lf 15906414733) (lf 129756868477016) (lf 15906414733) (lf 15906414733)) (lf 8658067521) (lf 131954482577520)) (node (node (lf 303139) (lf 9002893890470824935436) (lf 303139) (lf 303139)) (lf 66526426882133) (lf 3522881) (lf 113255738097688)) (node (node (lf 12416606373) (lf 7305739405685070168100) (lf 12416606373) (lf 12416606373)) (lf 7181262891) (lf 3375485) (lf 6040322092)))) (node (node (node (node (lf 1597579) (lf 100061195796534) (lf 1597579) (lf 1597579)) (node (lf 135802102669479) (lf 115459727441956) (lf 135802102669479) (lf 135802102669479)) (lf 7584211023) (lf 13086457880)) (node (node (lf 13624369291) (lf 117656066375764) (lf 13624369291) (lf 13624369291)) (node (lf 118211393151111) (lf 118759604551736) (lf 118211393151111) (lf 118211393151111)) (lf 113643749955258445950812216) (lf 117660831105088)) (node (node (lf 14429905047) (lf 101164197019656) (lf 14429905047) (lf 14429905047)) (lf 62127843434513) (lf 3490065) (lf 963849491134988304)) (node (node (lf 3825524773) (lf 9002758786880050085908) (lf 3825524773) (lf 3825524773)) (lf 2105561) (lf 3490127) (lf 109955994976284))) (node (node (node (lf 10000343173) (lf 1080963973643976758) (lf 10000343173) (lf 10000343173)) (node (lf 4362543129) (lf 11140726822) (lf 4362543129) (lf 4362543129)) (lf 1657386792662171728) (lf 2953076764)) (node (node (lf 5301985295) (lf 9127583752) (lf 5301985295) (lf 5301985295)) (node (lf 12101460469257547055112) (lf 115461874925636) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 1153058410180837560) (lf 1117002671837872200)) (node (node (lf 10477894764999764770828) (lf 81373255860236) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 48933972369429) (lf 3490079) (lf 113254932512792)) (node (node (lf 1351104630041640972) (lf 7748524305053594992660) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 1925283) (lf 3391835) (lf 109956800512028))) (node (node (node (lf 11208351879) (lf 8322187328) (lf 11208351879) (lf 11208351879)) (node (lf 516143) (lf 8707755008982864412714) (lf 516143) (lf 516143)) (lf 16846315731) (lf 95668450738220)) (node (node (lf 9731956873) (lf 13288333382) (lf 9731956873) (lf 9731956873)) (node (lf 99740291233317385788735498) (lf 1098989367538090058) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 974959) (lf 117660831137878)) (node (node (lf 1319055) (lf 97865930522636) (lf 1319055) (lf 1319055)) (lf 135804250415303) (lf 3309875) (lf 117653516058648)) (node (node (lf 16107552912) (lf 134150351650836) (lf 16107552912) (lf 16107552912)) (lf 15369543845) (lf 3539313) (lf 100059853537324))) (node (node (node (lf 900799099506311300) (lf 1080973869248626760) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11953940559313576148996) (lf 11946033202) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 8121147479) (lf 95668451377198)) (node (node (lf 14161240211) (lf 7231790284410349322248) (lf 14161240211) (lf 14161240211)) (lf 44535523139655) (lf 17249018097) (lf 79169132363792)) (node (node (lf 1351843) (lf 9395896332) (lf 1351843) (lf 1351843)) (lf 66526426882073) (lf 3227973) (lf 6040485912)) (node (node (lf 1515669) (lf 7969822192339821985828) (lf 1515669) (lf 1515669)) (lf 15906726059) (lf 3506557) (lf 927851479636181036))))) (node (node (node (node (node (lf 1106053) (lf 113255335444524) (lf 1106053) (lf 1106053)) (node (lf 1351829) (lf 107763145932836) (lf 1351829) (lf 1351829)) (lf 1941613) (lf 3441023)) (node (node (lf 1006739467) (lf 1117002667073142856) (lf 1006739467) (lf 1006739467)) (node (lf 1630279) (lf 9002893914660080746552) (lf 1630279) (lf 1630279)) (lf 16712130775) (lf 927848737836482614)) (node (node (lf 46731190542357) (lf 6272631650169745866760) (lf 46731190542357) (lf 46731190542357)) (lf 131405532717255) (lf 3219847) (lf 900799095143366672)) (node (node (lf 10773348923200854310916) (lf 118756651761676) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 14564384969) (lf 3211591) (lf 1080981565829988376))) (node (node (node (lf 872488965) (lf 900819986669961270) (lf 872488965) (lf 872488965)) (node (lf 1107986675685277862) (lf 129753378816036) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 16175194343) (lf 13086752792)) (node (node (lf 9887580933094851559428) (lf 136347764326484) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8486466157489704943750) (lf 891820483728162884) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 136905775554745) (lf 136350381572160)) (node (node (lf 84626873552489231146975240) (lf 8707773004689676255240) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 1728595) (lf 3424537) (lf 100059182235672)) (node (node (lf 162731479302152) (lf 101165002326036) (lf 162731479302152) (lf 162731479302152)) (lf 1892581) (lf 3277139) (lf 131948911886364))) (node (node (node (lf 13221601413) (lf 1080973869248479296) (lf 13221601413) (lf 13221601413)) (node (lf 16644513974) (lf 7231952432688632627242) (lf 16644513974) (lf 16644513974)) (lf 140753663541484) (lf 10939269148)) (node (node (lf 11745222795) (lf 9932890132) (lf 11745222795) (lf 11745222795)) (node (lf 119310502109321) (lf 9002983993249698086980) (lf 119310502109321) (lf 119310502109321)) (lf 68727732084845) (lf 113262784626766)) (node (node (lf 270363) (lf 738667310071709708) (lf 270363) (lf 270363)) (lf 48933972254741) (lf 3309861) (lf 136347495268376)) (node (node (lf 11745452199) (lf 972858889278717972) (lf 11745452199) (lf 11745452199)) (lf 1876069) (lf 3514795) (lf 113255738097692))) (node (node (node (lf 7305658333200028598407) (lf 136347495645248) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1597507) (lf 9002956957358282653738) (lf 1597507) (lf 1597507)) (lf 68727597867123) (lf 109964249595948)) (node (node (lf 720655664502898824) (lf 1062964968028889170) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 15906463941) (lf 1098997064119550032) (lf 15906463941) (lf 15906463941)) (lf 2105583) (lf 131952334995546)) (node (node (lf 2214830105) (lf 9002839847275296391180) (lf 2214830105) (lf 2214830105)) (lf 1108004270019068102) (lf 3506487) (lf 109956800512024)) (node (node (lf 1378164161560985618) (lf 7305676355290286866468) (lf 1378164161560985618) (lf 1378164161560985618)) (lf 16040911015) (lf 3408249) (lf 1080963973643681836)))) (node (node (node (node (lf 1597573) (lf 1080981565829988396) (lf 1597573) (lf 1597573)) (node (lf 1098979476094877844) (lf 8707755005684329529380) (lf 1098979476094877844) (lf 1098979476094877844)) (lf 62129722662957) (lf 107212047613968)) (node (node (lf 5033517067) (lf 113258019848270) (lf 5033517067) (lf 5033517067)) (node (lf 98531217821732469624815622) (lf 111063023042616) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16577781975) (lf 107214598537270)) (node (node (lf 3691192343) (lf 8707601867903835865096) (lf 3691192343) (lf 3691192343)) (lf 130855776895174) (lf 3178765) (lf 79170877521936)) (node (node (lf 100617059360903) (lf 134149814779916) (lf 100617059360903) (lf 100617059360903)) (lf 136354006221000) (lf 3162443) (lf 8322236440))) (node (node (node (lf 1409392645) (lf 9150485880549023481910) (lf 1409392645) (lf 1409392645)) (node (lf 1515577) (lf 7969822193439333613606) (lf 1515577) (lf 1515577)) (lf 16040943791) (lf 117658683621400)) (node (node (lf 9731940491) (lf 1117024657037197402) (lf 9731940491) (lf 9731940491)) (node (lf 40136939708425) (lf 7748542345840383574084) (lf 40136939708425) (lf 40136939708425)) (lf 136905641107641) (lf 927851487487967304)) (node (node (lf 84628054252200188107210760) (lf 9002956938666584981512) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 102158438020456222074355730) (lf 3375389) (lf 6040027160)) (node (node (lf 10994736873683535806474) (lf 7453367392674450538516) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 1876131) (lf 3359063) (lf 1080963973643681820))) (node (node (node (lf 7231862348606289805445) (lf 963883575726948416) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1400987) (lf 8707691958588081111082) (lf 1400987) (lf 1400987)) (lf 7718199347) (lf 13086916636)) (node (node (lf 13892968591) (lf 11409285162) (lf 13892968591) (lf 13892968591)) (node (lf 118760746303624) (lf 13288210502) (lf 118760746303624) (lf 118760746303624)) (lf 1711436586065756268) (lf 10939482196)) (node (node (lf 221207) (lf 91268860657676) (lf 221207) (lf 221207)) (lf 1761367) (lf 3391789) (lf 100061195714584)) (node (node (lf 16040452263) (lf 115458653700116) (lf 16040452263) (lf 16040452263)) (lf 7852564517) (lf 3342691) (lf 136347495596060))) (node (node (node (lf 4899086345) (lf 963880277192114248) (lf 4899086345) (lf 4899086345)) (node (lf 680003) (lf 828760193340211250) (lf 680003) (lf 680003)) (lf 13724936101522781798484) (lf 136352529055788)) (node (node (lf 5570453523) (lf 15838576735) (lf 5570453523) (lf 5570453523)) (node (lf 15906463885) (lf 9002984000946279481426) (lf 15906463885) (lf 15906463885)) (lf 140754267586798) (lf 13087244378)) (node (node (lf 4362346521) (lf 7969876222341210996748) (lf 4362346521) (lf 4362346521)) (lf 1108003719927611542) (lf 3440961) (lf 1117002666804314136)) (node (node (lf 1466515) (lf 93469494558756) (lf 1466515) (lf 1466515)) (lf 1108016365720617126) (lf 3539321) (lf 113254932676652)))) (node (node (node (node (lf 1597575) (lf 95663149285422) (lf 1597575) (lf 1597575)) (node (lf 93696104730989123407757334) (lf 1062939679261327396) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 16175177957) (lf 107212048072720)) (node (node (lf 13624254603) (lf 117653784674388) (lf 13624254603) (lf 13624254603)) (node (lf 127008023060679) (lf 1098979471933440056) (lf 127008023060679) (lf 127008023060679)) (lf 2039929) (lf 113262784528448)) (node (node (lf 14429642899) (lf 8707628889501600137224) (lf 14429642899) (lf 14429642899)) (lf 1071970524325265550) (lf 3375377) (lf 900799098633388048)) (node (node (lf 1035927981531652258) (lf 7231871355800711905300) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 778331) (lf 3359055) (lf 95660598984732))) (node (node (node (lf 4630683653) (lf 1080963973643927606) (lf 4630683653) (lf 4630683653)) (node (lf 3825655833) (lf 107763280150566) (lf 3825655833) (lf 3825655833)) (lf 1974385) (lf 136352529055768)) (node (node (lf 3154255887) (lf 891787499385962504) (lf 3154255887) (lf 3154255887)) (node (lf 44535120437257) (lf 13153992772) (lf 44535120437257) (lf 44535120437257)) (lf 9445854497302812229816) (lf 963880284506996808)) (node (node (lf 1269907) (lf 6789068428839538032652) (lf 1269907) (lf 1269907)) (lf 133055068520594) (lf 3522845) (lf 100059182366744)) (node (node (lf 59926403964965) (lf 107762072190996) (lf 59926403964965) (lf 59926403964965)) (lf 1892515) (lf 3490135) (lf 131948912050204))) (node (node (node (lf 10134560903) (lf 6040485952) (lf 10134560903) (lf 10134560903)) (node (lf 137450900242586) (lf 107763548586026) (lf 137450900242586) (lf 137450900242586)) (lf 16443662515) (lf 136352529055772)) (node (node (lf 82209907356971112272592904) (lf 972885278027612228) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12175328519692063694914) (lf 129755660517446) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 1056863) (lf 10939760724)) (node (node (lf 86441664369572614215221262) (lf 7969759128750899150860) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 103367511432038939215052822) (lf 3457327) (lf 100063880069144)) (node (node (lf 16174669969) (lf 8707836061681529323540) (lf 16174669969) (lf 16174669969)) (lf 15906676901) (lf 3441009) (lf 95661806960684))) (node (node (node (lf 110510650499205) (lf 109959484964936) (lf 110510650499205) (lf 110510650499205)) (node (lf 1728707) (lf 107764085456946) (lf 1728707) (lf 1728707)) (lf 2023543) (lf 95668451049518)) (node (node (lf 12013723795) (lf 6789032397843495747592) (lf 12013723795) (lf 12013723795)) (node (lf 1941645) (lf 134154915053656) (lf 1941645) (lf 1941645)) (lf 8658034801) (lf 136352529088632)) (node (node (lf 319523) (lf 108861046964236) (lf 319523) (lf 319523)) (lf 48934106603545) (lf 3547567) (lf 1080977167783411736)) (node (node (lf 1466533) (lf 7453313358275015016484) (lf 1466533) (lf 1466533)) (lf 16040960235) (lf 3391869) (lf 131948912050220)))) (node (node (node (node (lf 1335443) (lf 100061598449718) (lf 1335443) (lf 1335443)) (node (lf 135802102669463) (lf 9002956954059747770404) (lf 135802102669463) (lf 135802102669463)) (lf 7584210991) (lf 10939105304)) (node (node (lf 13624500363) (lf 131948912263252) (lf 13624500363) (lf 13624500363)) (node (lf 8486466157489772093634) (lf 8707836081472738623544) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 13872496543863466033208) (lf 10939482176)) (node (node (lf 963870385950048390) (lf 7748515291257270468616) (lf 963870385950048390) (lf 963870385950048390)) (lf 62127843385361) (lf 3522833) (lf 1080943082923048976)) (node (node (lf 2617548809) (lf 6789167512429386874900) (lf 2617548809) (lf 2617548809)) (lf 1777825) (lf 3211601) (lf 113254932512796))) (node (node (node (lf 11074084997) (lf 9150666024534118629430) (lf 11074084997) (lf 11074084997)) (node (lf 8120705081) (lf 9002956955159259398182) (lf 8120705081) (lf 8120705081)) (lf 1657395039200723024) (lf 10939105308)) (node (node (lf 9731956875) (lf 76972189941772) (lf 9731956875) (lf 9731956875)) (node (lf 12101460473106039095304) (lf 8707809066472044118084) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 2056315) (lf 109962102538312)) (node (node (lf 1279039888305635348) (lf 9002677717688710758412) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 64327135158341) (lf 3522847) (lf 5637505048)) (node (node (lf 1351139264859242508) (lf 9002902902068126203924) (lf 1351139264859242508) (lf 1351139264859242508)) (lf 1990851) (lf 3473755) (lf 109957203165212))) (node (node (node (lf 13355835527) (lf 117653784674368) (lf 13355835527) (lf 13355835527)) (node (lf 1441187619047669792) (lf 111062083518506) (lf 1441187619047669792) (lf 1441187619047669792)) (lf 16846315699) (lf 100066497314860)) (node (node (lf 88520417976457) (lf 13556768842) (lf 88520417976457) (lf 88520417976457)) (node (lf 15772278987) (lf 9002956974950468698186) (lf 15772278987) (lf 15772278987)) (lf 974943) (lf 1117010366271782998)) (node (node (lf 1269911) (lf 7231952416195958210572) (lf 1269911) (lf 1269911)) (lf 119311441649815) (lf 3326259) (lf 6040322072)) (node (node (lf 1966224) (lf 6789149506826970382372) (lf 1966224) (lf 1966224)) (lf 1099008066820014244) (lf 3277173) (lf 900819985864507436))) (node (node (node (lf 109960357789828) (lf 1117002666804461640) (lf 109960357789828) (lf 109960357789828)) (node (lf 97926681115941660810297348) (lf 8707836078174203740210) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 8121147447) (lf 107214061666350)) (node (node (lf 14161436819) (lf 666607517010395144) (lf 14161436819) (lf 14161436819)) (lf 44535523139599) (lf 2105593) (lf 79170474541072)) (node (node (lf 1368227) (lf 1062926485121794060) (lf 1368227) (lf 1368227)) (lf 66526426865737) (lf 3260741) (lf 131948912214040)) (node (node (lf 2007225) (lf 101166076067876) (lf 2007225) (lf 2007225)) (lf 16040943819) (lf 3539325) (lf 109956800512044))))) (node (node (node (node (node (lf 1138821) (lf 117653516222508) (lf 1138821) (lf 1138821)) (node (lf 2007205) (lf 8707745998485074772004) (lf 2007205) (lf 2007205)) (lf 68727060930667) (lf 3506559)) (node (node (lf 1812045835) (lf 963883575726997582) (lf 1812045835) (lf 1812045835)) (node (lf 47834058006599) (lf 7969885253729721565240) (lf 47834058006599) (lf 47834058006599)) (lf 16712130743) (lf 107214598209590)) (node (node (lf 10182981044251920580612) (lf 6789140484234552836104) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 113813078204559) (lf 3285391) (lf 79170877227024)) (node (node (lf 125355399856260) (lf 8707836057283482812428) (lf 125355399856260) (lf 125355399856260)) (lf 16711885015) (lf 3227975) (lf 1117010363385823256))) (node (node (node (lf 1409359877) (lf 7896107283534492270646) (lf 1409359877) (lf 1409359877)) (node (lf 1107986675685277846) (lf 134151425392676) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 16175194319) (lf 109964249595928)) (node (node (lf 9887652990688889487364) (lf 1080981565830021206) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1646665) (lf 108864805060676) (lf 1646665) (lf 1646665)) (lf 136905775325369) (lf 136352529055808)) (node (node (lf 84628054144109948558278664) (lf 9127460872) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 50033618231379) (lf 3473689) (lf 4295196696)) (node (node (lf 1400875) (lf 8707691946493453205524) (lf 1400875) (lf 1400875)) (lf 1925349) (lf 3293523) (lf 136347495268380))) (node (node (node (lf 11074183301) (lf 1117002666804314176) (lf 11074183301) (lf 11074183301)) (node (lf 1466539) (lf 828755795293700138) (lf 1466539) (lf 1466539)) (lf 1990771) (lf 13086752796)) (node (node (lf 13892706443) (lf 1062930883168428052) (lf 13892706443) (lf 13892706443)) (node (lf 118760746303684) (lf 129755526299716) (lf 118760746303684) (lf 118760746303684)) (lf 14020102025499227619436) (lf 1117005970372755534)) (node (node (lf 270359) (lf 7969732107153134878732) (lf 270359) (lf 270359)) (lf 64327403610133) (lf 3326245) (lf 8321859608)) (node (node (lf 11745452175) (lf 9932767252) (lf 11745452175) (lf 11745452175)) (lf 7315693637) (lf 3162467) (lf 117653516222492))) (node (node (node (lf 1122313) (lf 1117024657037197376) (lf 1122313) (lf 1122313)) (node (lf 565315) (lf 118758665027626) (lf 565315) (lf 565315)) (lf 68727597867109) (lf 117658683621420)) (node (node (lf 1204243) (lf 1098993765584617535) (lf 1204243) (lf 1204243)) (node (lf 13624713357) (lf 15838576720) (lf 13624713357) (lf 13624713357)) (lf 2056439) (lf 136350381572186)) (node (node (lf 2214830097) (lf 7305793435686459179020) (lf 2214830097) (lf 2214830097)) (lf 972895731106496662) (lf 3350935) (lf 963880277192015896)) (node (node (lf 1499315) (lf 765702101975515172) (lf 1499315) (lf 1499315)) (lf 16577781959) (lf 3424633) (lf 1116992771199516716)))) (node (node (node (node (lf 1138823) (lf 136347495645228) (lf 1138823) (lf 1138823)) (node (lf 1499191) (lf 111061680865316) (lf 1499191) (lf 1499191)) (lf 68727060930605) (lf 107212047908880)) (node (node (lf 9597722763) (lf 963883575995449422) (lf 9597722763) (lf 9597722763)) (node (lf 118211393167559) (lf 972878680488017976) (lf 118211393167559) (lf 118211393167559)) (lf 16577781943) (lf 109962102112320)) (node (node (lf 5838675991) (lf 91268592222216) (lf 5838675991) (lf 5838675991)) (lf 113813011087502) (lf 3244301) (lf 900799095949033488)) (node (node (lf 127005875364007) (lf 6789140490831622602772) (lf 127005875364007) (lf 127005875364007)) (lf 12765696389844703002698) (lf 3195211) (lf 1117024657037197336))) (node (node (node (lf 2483134469) (lf 900819989354315830) (lf 2483134469) (lf 2483134469)) (node (lf 4362543159) (lf 101166210285606) (lf 4362543159) (lf 4362543159)) (lf 16040911055) (lf 117660831105048)) (node (node (lf 9731940485) (lf 131949717749850) (lf 9731940485) (lf 9731940485)) (node (lf 48933703852103) (lf 9002920942854914785348) (lf 48933703852103) (lf 48933703852103)) (lf 141303956054201) (lf 109956800512035)) (node (node (lf 84628054252200188107194376) (lf 118756383326216) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 133055269986498) (lf 3391773) (lf 131948911755288)) (node (node (lf 11745452171) (lf 882786896194338836) (lf 11745452171) (lf 11745452171)) (lf 1925351) (lf 3408215) (lf 100063880069148))) (node (node (node (lf 4764803079) (lf 113255738097728) (lf 4764803079) (lf 4764803079)) (node (lf 2056363) (lf 9002839863767970807850) (lf 2056363) (lf 2056363)) (lf 16577896691) (lf 117660831105052)) (node (node (lf 1187857) (lf 11946156082) (lf 1187857) (lf 1187857)) (node (lf 118760746287240) (lf 1098987168514834502) (lf 118760746287240) (lf 118760746287240)) (lf 1056891) (lf 13086965844)) (node (node (lf 516123) (lf 7231889365801174908940) (lf 516123) (lf 516123)) (lf 48934106587207) (lf 3457325) (lf 100061598367768)) (node (node (lf 96218744414351) (lf 8707809040083765051412) (lf 96218744414351) (lf 96218744414351)) (lf 6778560549) (lf 3244397) (lf 8322187292))) (node (node (node (lf 4899151881) (lf 109957203263560) (lf 4899151881) (lf 4899151881)) (node (lf 1614019) (lf 101167015591986) (lf 1614019) (lf 1614019)) (lf 16712114419) (lf 10939760684)) (node (node (lf 10134659219) (lf 16375513183) (lf 10134659219) (lf 10134659219)) (node (lf 1941701) (lf 134154512400466) (lf 1941701) (lf 1941701)) (lf 8658067577) (lf 1117024662070427760)) (node (node (lf 4362346513) (lf 107761535320076) (lf 4362346513) (lf 4362346513)) (lf 1777753) (lf 3473729) (lf 109959484866584)) (node (node (lf 16308920467) (lf 801730898994544676) (lf 16308920467) (lf 16308920467)) (lf 7315742795) (lf 3187075) (lf 5637668908)))) (node (node (node (node (lf 1204363) (lf 1080959575597416494) (lf 1204363) (lf 1204363)) (node (lf 101717107957927) (lf 1098968476817162276) (lf 101717107957927) (lf 101717107957927)) (lf 131957302051044) (lf 107212048400400)) (node (node (lf 11476787339) (lf 1080981565829988436) (lf 11476787339) (lf 11476787339)) (node (lf 118210990497927) (lf 115461069619256) (lf 118210990497927) (lf 118210990497927)) (lf 13872528070710259515480) (lf 13086916672)) (node (node (lf 12282159239) (lf 97865662087176) (lf 12282159239) (lf 12282159239)) (lf 62127843434569) (lf 3440913) (lf 927820694115958800)) (node (node (lf 1035923583015338118) (lf 7748380189865518874644) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 778327) (lf 3440975) (lf 100059182366748))) (node (node (node (lf 4630814725) (lf 100063880314934) (lf 4630814725) (lf 4630814725)) (node (lf 8120639543) (lf 9002893904764476096550) (lf 8120639543) (lf 8120639543)) (lf 62129856946257) (lf 10939760664)) (node (node (lf 5301739535) (lf 945830694914506760) (lf 5301739535) (lf 5301739535)) (node (lf 48933166948361) (lf 1098986069003206724) (lf 48933166948361) (lf 48933166948361)) (lf 1121531563521802424) (lf 109962102259784)) (node (node (lf 1269899) (lf 7231790286609372577804) (lf 1269899) (lf 1269899)) (lf 48933972369477) (lf 3359007) (lf 4295327768)) (node (node (lf 59926403964941) (lf 8707745989688981749780) (lf 59926403964941) (lf 59926403964941)) (lf 1990891) (lf 3539287) (lf 136347495432220))) (node (node (node (lf 11208302727) (lf 131948912214080) (lf 11208302727) (lf 11208302727)) (node (lf 532543) (lf 8707746001783609655338) (lf 532543) (lf 532543)) (lf 16577880275) (lf 10939760668)) (node (node (lf 10035389081661512728584) (lf 13154115652) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 12175256455500754599946) (lf 134153707094086) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1007727) (lf 13087244372)) (node (node (lf 1319067) (lf 93467883945996) (lf 1319067) (lf 1319067)) (lf 119311441748167) (lf 3162419) (lf 109955995140120)) (node (node (lf 1425552) (lf 9002983966861419020308) (lf 1425552) (lf 1425552)) (lf 16443547845) (lf 3457393) (lf 900815587817930796))) (node (node (node (lf 79174032212100) (lf 963880277460566088) (lf 79174032212100) (lf 79174032212100)) (node (lf 1613893) (lf 108863597101106) (lf 1613893) (lf 1613893)) (lf 8121147507) (lf 107214061338670)) (node (node (lf 14161207443) (lf 76974940848136) (lf 14161207443) (lf 14161207443)) (node (lf 129755929673868) (lf 9003074076237361938520) (lf 129755929673868) (lf 129755929673868)) (lf 8658034753) (lf 79166716444688)) (node (node (lf 352291) (lf 8707754992490189996044) (lf 352291) (lf 352291)) (lf 66526426882121) (lf 3178821) (lf 113258019799064)) (node (node (lf 2007219) (lf 828752496758816804) (lf 2007219) (lf 2007219)) (lf 16846266603) (lf 3416479) (lf 136347495432236)))) (node (node (node (node (lf 1597587) (lf 1080963973643763766) (lf 1597587) (lf 1597587)) (node (lf 100617327796375) (lf 118758262374436) (lf 100617327796375) (lf 100617327796375)) (lf 7449927759) (lf 13086588952)) (node (node (lf 7453250302387237781643) (lf 136347495645268) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7896134315035445444742) (lf 129754720993336) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 13872528070710259286072) (lf 13086965824)) (node (node (lf 31338296188949) (lf 107761266884616) (lf 31338296188949) (lf 31338296188949)) (lf 1513254010252492816) (lf 3326229) (lf 1116971880478883856)) (node (node (lf 3825524745) (lf 97866467393556) (lf 3825524745) (lf 3825524745)) (lf 17181638816) (lf 3244369) (lf 5637505052))) (node (node (node (lf 13221568645) (lf 109956800512064) (lf 13221568645) (lf 13221568645)) (node (lf 66524816023577) (lf 118758396592166) (lf 66524816023577) (lf 66524816023577)) (lf 1657395039200706640) (lf 4496654364)) (node (node (lf 9731956871) (lf 9396019212) (lf 9731956871) (lf 9731956871)) (node (lf 119310502125765) (lf 9002956971651933814852) (lf 119310502125765) (lf 119310502125765)) (lf 8389615707) (lf 113262784577614)) (node (node (lf 1279039888305635340) (lf 6789140486433576091660) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 46734814781461) (lf 3178789) (lf 117653515894808)) (node (node (lf 1433647) (lf 7748542319452104507412) (lf 1433647) (lf 1433647)) (lf 1990819) (lf 3490139) (lf 1080973869248479260))) (node (node (node (lf 11208417415) (lf 1080981565829988416) (lf 11208417415) (lf 11208417415)) (node (lf 1441222253865320504) (lf 11409162282) (lf 1441222253865320504) (lf 1441222253865320504)) (lf 16309182643) (lf 10939269164)) (node (node (lf 9731940489) (lf 778320) (lf 9731940489) (lf 9731940489)) (node (lf 13893197963) (lf 129755928952906) (lf 13893197963) (lf 13893197963)) (lf 115457138689183988937637950) (lf 1117010368419266646)) (node (node (lf 1269903) (lf 828739302619283468) (lf 1269903) (lf 1269903)) (lf 135804116164807) (lf 3359031) (lf 131948912050200)) (node (node (lf 1466419) (lf 91270471270436) (lf 1466419) (lf 1466419)) (lf 1892455) (lf 3309941) (lf 100061195714604))) (node (node (node (lf 109960827576454) (lf 109959485014088) (lf 109960827576454) (lf 109960827576454)) (node (lf 11953940565910645915652) (lf 7748515317645549535288) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 7986667575) (lf 100066497396790)) (node (node (lf 7748434236364146507923) (lf 7748299118475156291592) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 61028197556295) (lf 2105585) (lf 79170877194256)) (node (node (lf 1400995) (lf 7969939272735994298380) (lf 1400995) (lf 1400995)) (lf 48933972287513) (lf 3293509) (lf 136347495596056)) (node (node (lf 12416491669) (lf 8707691955289546227748) (lf 12416491669) (lf 12416491669)) (lf 16040943787) (lf 3359103) (lf 109957203165228))))))
set_option maxRecDepth 524288 in
private def p18634 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16025c0c26116ff14a40964b7d95fa08a25bdc0bb06052de61438b7788fe2dd6088835483df130409a81ef04a917f629a85fc92a706e44a9495592aa06e45344b7380ae065a5b8c23b04bd2dbe087812c96db13cc1314b6b80da035a5b4c3eb05452d9e0af80e4872712fc1c94b658ace17ea269c105027910fe147831309d60daa21dc43f09a610ea5b1c16909f2098a5b0c4290889070620c81c08a37146c2b84b5f84c606f42a7856e96a715ac1314b4f8bae10f259bc41b050e0c0a594c5730bb52c960018576964704f429785228a5314a42b84b21826612fc1938390963f165428a41c38842070a28ec0d70a3a10f2586c5190a612c2625f8390960715fc29d4a3d812e0274188475380a601540b14551899615442fe474982aa173228ec51d0bb5182621383128c0f109c2224605851e0daa301c4bf0b7d180605b80d68bef05f45a7407184ce01c22fac37b161117c64d98a3c8bdf096c59b45e98e921d4a2f0c257165117660dc8b248b8b099c59045c387e62c8a2dfc395163d15d60198b0c85b705fc58141c184b607020d4c177035106ae0bb81aa84d709ac16d421584b208520e1c25b03850b6613582d8830b05cc0c241e582f207920f0c17903c1098612b826084bf095c12f425d84ae097213dc26704f509e6133827884ff099c13f432b84da0caa145c26905150ca61368328865b09b41964393872a0e4a1c7c395071d14de2ba85368ae715d42b945518aea1542295c5750a5514762ba851c82ab17140aa45338b8a14ca2cdc5c50b35159e2e285be8a37171428d45298b8a14a22a3c5670a8d144e2b385128abb159c2ae45118b8614422d3c5c30b4d175e2ec85d68b3317642cc45558bb215522a7c5d90a9d16c62f485b08b1717a42c545dd8bee17d22ddc5f70b7515362fb854c8b9318042e445018c0214022dcc6010b7116b630085ac8b2b18042ca455f8c02157a2e8c5d10bb9167e2f0859e8b2317842c8450f8bc2143a2cec5f10b39171e2f785c6800717bc00145a18bde168226fc60909bd17fe30184de8b9b181c26f45cb8c0a137a2e4c5ff09bd0e8e2e483a28b8f171c1d1453d8b9a0e8a29dc5cb0745055629d81548a6f14f40aa45018a6e0552001c50100050e461ca839086a70e5c1a94351872e0d421aac39706a90c0e1cc830285af09ac16b42d584d60b525a2c17f16890a0e1378282832309d45a940c981920642587c267161d2c5e1e48b16851b09a414641b182fe06c2170c27305c10cbe13a832e833305f40cc419582fa0652198c2750661064e0be8192854709c415142a584e20a92150c27105410a76138829c853f09c414f433584ea0cd255cc27115712d5e1ea8b1c87830f045ab4b5d80b6065a292c5e90a4914e629c8154933700d413e45498bd215222dac5c50b6915862f485608bbf11ac2bf85de904303a44104995932a266a5a2c1c7012e06c255cc06307d60a92062c0c9018a008213ec26704f928ce00683ab030d272e1d98015032d26ce4d98339068e0d0c4d849b393960d0419e89b29397272c1a48ab8932f265c11d8b448e4b08ec1178724932f1d5c11a8818932b26544cb8349146526561a0833d13292d260bd803d16920e940c34abb86920d0455d4b5b817a058a29ac5750a690a0e01f828296b3109421183c28bcf17a42f34749848208dc11e8748966300ec03b404b87b6012a51ec9b9158a0cec55f482184ce00d40838b3104f91d4e4108752946f123414a836a9337266c51e833f146d2d5e1d9801503312d5601e805700ed208611d823510411d4e3a9822f0ec12d4e079833496a3003400a8076969f2d1c5a44b4d807604245a5c01100ed2d2602b8198968f0fa41f284ec83c705e40f1433384ea0cca5a2c74b045e1d5a5a1c3d5030d2d0601d807c967f08a408b807c95532aa455782fb156d2cde05a81c2835b2cdc0bb808903592cf627f839e96772cec560454b836e152a59dc2ad15a52ce640787d301461c7a59bc5850a192cd627384e109712cce01883c704fd152e1e383f104ce05dc0448031035a152c13f457f8b8615fa598c5810a3f159c28f4b2f89d213841ea84448097012c0c34afb87d62bea596c4e909ce063c115816103a50646274819103a52cae0618310965313cc1304b2784ce0f1c13d4b2587920fc40bb8089162e06ac2c2853e964702340d545578bde155a285c0c301c9084e12c821280e300ac13d80710a1615e2590c02b04f5154e30085528a5f17dc297419782fa065a57dc17d15f52c7e09983928ba703342e94b1d8086061a58dc4c3084613b2146c3e100a20a32285c5f10a152a3e06f807689770bec54744b78976138c25b4b198b5a18042904b1782e600bc0dc8184962b09340b145cf8bc2173a588c3ad074e06c22a5cb110a952c4e248811b044d2c462f78576961f0f2c01a834904fd2c361e681849617124408d83688b1b16342f7850c9613043c23d8b07825a127c582c5290b8a17aa040c093016101fe040800500fd2c0e04981c503612c0607880ef02c5174e21983108b4b137c21e85ff0c02174a2c1c5ef0b19140e28185828b0b17bc2a545058a0a163a283c5070b49156628385588a0b14142c2459384de0a0a284c5090b25061e0bd81868a33176428c4aff822a04640104afd822e044c0104afb80c60662131c25704c5017e02d805f02c5) (ReplayFast.packedGroup 6 0x2f8c24f4cc189de05941c0810508d232e265fc327137519965fe82c68cc7199433183c2997b004c1504cbb82d20982094c165025209822f0c10502da1784094c56d0ae2149429981289973043423e8c9e996f069c12a4cb582b20da2659c227044a045c0cb4cad995a08aa658c387175532be1c58bc2995b057412a4cab87ea105a654c17d030208920a6c3ff187d04a60a681288bff0e5c59084bf0b7617fa59bc0bb166d313e2178c4e939f13bc234849a936f273c19b89b68fd308c43f44ca7960204221bec37d10021d141bf880a86fb0df41c183810ff90df639c837d0e7932961b4836502320a825f3c27504e20d923f3cbe70fcd187e30e861f0785328e0f58226815708cc05542ad94160ab450244a195fe0daa24ec4a109a21272295c36b0a560d9204bc0970361328625f81330bfb13242fe813c95af2b5c5644c9f97c6126a64ec3851679326e0f38b129933046c115411182220d4a64bc2a914092c6658c888106fe228258cc383070221c241ec23f046220f22dbcb19025916ce1c28baa8a57045419a4149821a0a1c23f83550b6616dc2cc852b166e05240964c938706043c6494c95848a05741154213821a084a649c287192311ec1aa4c8f821a04a259dcb3b125d323601b827e970313cc5c040f981f2058a645c2a9158d322623e810d160d2c160968b050935321e08d8228990b0e1c25c4c83856a24c2640c01100f131fe1be8469094131f60ac836a98f705641cf4ba982d217820a3c0f70669050e0998ba909950506123820c825f05040a28142825704bc0a3812a829b053409e4c79869230a263bc4f7170131d6120875e8f0b0ddc1be87788eeb1e141438774970305b45c04c73812202c222ec4bf08b931c603181968abf13dc0b6855e9073043c086883898df01841ae82a298db06c4611c007001e01f25dec005184516262d685888abf2ef42af826098d708cc39a4c69802e02c2055c47d093d02a6055800101512c0e5818b0e98cf179c2ea4c6580b20a8262ac44b01d2079261bc0e918952d3e18e8b4e84db09b461b45ab86f616aa5ddc16b1775248e62a892298530f3c6144c6387a2105a630c03104fd2cde18b8b3698bf0f3c62f4b3382d22db22e1c267166515d60bb85c282e705cc2ba46098186182262fc03704f52d0602c82c316812eae2488baa842711f4109446189d613a42308b5898bb018414f4c5b87fa0b8262cc3e30541315e02e816298a7314c491891e98a731546298ab498ab0ad462a4ad795ae0aa45744c55855a2b32629c2b1154d248e49382a91245314606181628c5f05b4094462d8c5a18bc1e146f782d205bc0b686f6969f106c5a74c4f88560f0a626c0b70636106c1814c29806e30a2625c44b03c531261e88bfa988f16b42f14c4585de1112621c03d030d310601f8c2a987f024c0d84c3d87f60b6a547c05700722a3a61dc0450b2530e60218bd2986f03b4226853c986b005c0038108986716042898bde986303b40f24c2f85f60a2a616c03b1857015c03e4bfb87f6105a24bc3cf17f50f8624b85e70b950a2e02883e1051517d612085f4985309fc2a38bfa984f0edc1994107820e1602612c09d08060b82611c00f016130865a78260983f13e412f4b4f969e15ba60ec2c700f9306e01e8b429833016414f4c17847e3056130856d0bce127a5b4c06316d1304e27d84b8982303dc199491583662452208c08b07de10422d3c5a70ab5303e27d8c0d8962302e275844498130e2c59e4b6782e22d9a603c3b10331301627f84449807022c0534c01800e06c25ffc39b09d9147e04583ef05b1041e28f81068fc312443f04bfd853a0a9402c82ce97f700dc0c24bf98aae14fa5fbc16904c5173e2e785cc8abb15cc2f6453d83ca157429e4bf5893617b45f9c57304c12fc627b826081e703cc0844bef876e11ca5f6c5370b6e2f02282c50505b12fae229833297d3114c1e14be7847208fc3ed4be5800a061a2d5c10f0b562f8e582812897c30f44239446b8ba211aa410c34910412f7e04480a697bb16d42e64bdb87e60b622e7c399017605522a0c05900f9104629f85450a82160c28885cf05b2029c18d841097b301641514bd788a611ca287c50f014d2f564338239103d2f4e1ec818697a31fdc11b87da8fcf1fdc11887e68a1f143c2a04bcf87ae2f3616282829797015c0c94bc186f62f022afc55f0ad111762b984de88b3117422c4bc982e22cf225ac4fd09692f1e05e80bf0041146e28d8260978b123c1154bc382e20e7a10ac47f022208525e0c10f08f60d4a5dfcafd004207a41134bbd8472043423e82148fc3046c1b645ab88f6126a2d4c10d021e1f8207bc0fb01ee058a1a5c34b0b5216ac2dc852b072205340934b8789e612fc5c34bbb80d62e425cec1b108562e725dcc433019a0c4a5dbc11d02c52ed60498bb387f606c25d8c06b0259132e25f84ca975f00ec03c4bad8226088a5d5c11b06d52c7e58f80d6975317f409f4ba7897e16fc5b284ca974b17f42644ba3808202c25d0c0a70a2616025cfc03b0ea600825cec40306212e6e1f382a297330c9c1c74b9782d601a406b426384c604fc5cac5330ae109f62a3827c9727019c1654b91821a04b210fc163043e074a5c7c48909d9116622c84ec971b13ac0e94b8b87ae164a5c4c4f3170f098c5c2c4cb170717742b545478a8e)) (q (ReplayFast.packedGroup 6 0x11a44494d5d867a238a5ffc40107fa2ffa6adc1c50a7935661ca83971129161e2cf85869aaf1104276426b87320e5404683f304d535562138b2a9aa700f42a0458f8b3a163a6a8c4fb0889353e27d8d4d890a12c2160c05905811046008810881bb03746a683db11960f4c1e288bf005e23b40dc82e311ba104458b4d4d85e2037606e88d69a97001c03b4d47807603ca045c399072a022a06ec8ef01ba0ea46a38349067a23140c888e29a8f0e641ca839710de222444a828f070a0b1a194cd4704f50b5e1ca839708920ca206ec3ad07560f141d28395072e0a9c46b82b505660aa445d88e911b63194637805917b20d5c471833d08920ca4283857d1a96030c13f8b0f004600c446288bf01ba0b5a6a5c079004609fa1f7c9e30211037604780dd19b10b5e01080dd16010b561cc839507de0b52160c2c100f9022e04582d69a9300f403e4b0d84de0a045864d478af60c7a0f1c44d03c528f62138a3d1765351624384ec8beb05ac03485f49a87018c6a142ad855a242a6a1c3eb05413506246836a88af116c22b84ec9a7f1224276845b06d934f6191857b8b3e15ea69dc451089e13b2625c167014604fa2d3c44b01da312c2d3832a9a7312fc2634b6b82de0c645b541c38176070a69bc13d0a5e15ac12e4d35890612041e14d33850a0d5206bc16f01ad34c623d837b093d34be147860518070584189458d9806163428f451b82de01a406bc51b01ad18be087847b09ee09842b685250b62179c3178bc10682126a648c10f06f632425d8c16b176134b626882609a570a3c5dc4d2989b610f2693c48506d532961d283a9194a14ac19a801105410fe61fc82e09a4b0f9c2764d2387a6164a690c17d03a5347e5c6822a80bb017414f4bef87a22fbc20b4cbd876a32f203dc3a5075e105a029c07b00a601641894899847a226268ec41b062e10f268dc4e909c2111268cc4fd073d34461388d10995f2a4454082a9151129fe1e78a7e8e0705ac3814ca38916328a109c23904252dee2108b7a990f13f46574c718922321a29ec3eb18e105e60bc853c9a2f345c548482d98b62066219842703b108de4168237047a206268bc2b3150120b6416822f108d345650f819b147d344e11d823d0efd34461f183c2986706dc5234955959a25525dbcc3304f529864af8a47036627da51dca3b0336284a50ac753176d278e004801100f925f650581b514b1245648a8a6112fa06cc50a494f8fbe062c3ec4941928206e40db89e29283253c0da89409a1f068c2a4856c959b2b340db81b913d92b364a481b512ad2436512890d13150aae55a82ab15993436005801300f9342e02c8c589a130aac1598acc9a0f0a3c5d54d058be226cc1a2833713a1340e01d8ca68a5304b4294825c99ff0f8c1828c6497e7015c4904aef868225aa55dcaef067e276a4e6c33d069227324c3c9b515762b224a3c947130d29a60b880e494c3245453041f383e608aa285c1710a150f961f2819492a733fc6694945903e08d43af45db89f205b45f985da922b24540da8952922b25140db89e6920b23c448a8905159527fe49889eb833e29024aac9ff12c606cc526491583722452482c1b7129123c648288f0922b067448a494792aa27ac0db8946920b06dc0dc8904930f29a44c381b3144134065208a25033a24c267fcb2919d533f606080e499f701bc0964cf998ce0e325edc08d17b533de4a4819d12992a16122890e892f26540ce8cf684fb125c1e7803704f9287619b8a1c93530f2c51349a3934226a419e89a28a8f125c2a38c5e921f2a14485891b0336243a542ca85033e06844ef4a8593fa06745174a7f878e2892496c3c9079e2b1a490c3e5032d24761f281cd032d11b61a4846c9207240c1a4833f1531240e542834114fd23fe0208ca691f7247447d88ff067a240a48ec91d06920cfc496491d92420d0448e4cf7944e2aec4c94cf5864e04144e14a2d923227ec0ce8a2c99e717a454d4c6b9522067c51d4c67848a07c464c4af19296249a480c9b5056a2402565c9ed033a28a24a5ca13033a28ea479c91318ce297a478c8f3036a23c248ac1b5129524360d98a6a91f323e448a890c92ab06d44aa445f88be2b0c56583391579117e22f833706862bc222fcaf7067a2baa07ec45f01f91e1e4ef81b514511e163c287868fcf1f9c635874499bf2a7c0dc89fc913313dc66f826090f303dc19847878f0e2264439837510f133c60b681690e51319e15a8a548873319c21c4cef8bae10e2676c2f501c933ae27c843899d302b40578afc99cf05640b080e499cb1ce408287fc859309c413782c899c713a4670c13501f20952398c16d02d21cc266fc55d09392eee1c18bba99bb00ec078c0f102112c3651b83c28e0705b40b2870281ab2c3406a40fd81fa0cd263ecc7d073d336e23e82331829336601c80789863112c6184cd7871a2f2266ac11b071903e607a80f899a713e41304cd187c60a92667c0c3061d305627b8c14999b02fc0324bd58ea208cc3af483d907a2f5244cc38106f621b23c3c7650ece0dcc3b647858f0a0de41c1837f11311e163c2877f06e21e1a413c3e305391286087810d104d02465f384a0811f024404781629997025c58a4cc987fe06c2663c1f504a9331600f801d03de2d62660c239198104a627b823f0251330e11f83810bc104a6082812897c7) (ReplayFast.packedGroup 6 0x1e46ac405380f2141c1cf815902b610fc0298079072a21ba029c30b073e0a9c0ac80cf00f201241ca888f084e34ec16e805308e50c2e03c839506162f0c38c430b80f2141a184cb0500ce0c220c8c395072e217411f878280f30e5403c83970f06012423184d902a2052c26a8190860f0ba418841918fa2022c455407980920e5403c815b018606441cf8385070e21f438f831d115a109c04ccd3b17c21112029c307090a01241b4833500122e2c213805301310c1e24283890c090b761e884448323125402482dd03220f5c1718bd7024d064616e807902b60e7c1b7838501860644183830b055201fc45a430b80fe22ca183c2b50562234a0c8c04908c613741ca814b02a613543b48711032201a458242dd80f2056c1cf836f070a125406580c300920c2c1838d3b17c211cc1eb82dd05ee3364184cd6511ad0a6e130855d093109ae0fb8b1281172e94269407985aa01e4024839501160a6c188830f0856109c1388357051e0e1c184826b10fa1b9c3c588ad1a220c741e8871f05ee05c40578ca70fa622c44078105081e231a184c3d70b26002c1e1426b870e0dbc13582dd80920e5416e426b84d6235a14dc079070a022c16a807906de01241ca836505360d5c184838706590a6e024808b05aa0d9403c836f072a0e1c14d832d90fa0b763b482dd032307dc0c842dd872a21f4024846309ba052c0a984d5193e04143de42d5885e0a64189429b91ae01e4135c2b511c622ec19f88c500760e74653408b80f2022c1c284d5072a136426e804904d634ec18282e3061109ae22a836f08c60e1c3b4887d0322126c2f285dd099221fa045c5d3011506461168239162620a2045c04908a611542238395072e237446788e301da0cb42d1859105aa09ac04588ed119a2ed445f407980920644275807908a631ec1b4407989d62f9c21580490a560a3c14d830500f20f5c2c9800b1a2101e60248079189e0f641e882dd06bd06460248311062634ec147829906ca1bfc1ca876910861ef443f81051986231443e8191096901e61ca800b0d6e02645e1807886cb09cc1eb85930016148a1afc8d911d60d1419b88c70322239216ec8d706be0b7416a88dc86bf0acc47442dd8b0615dc62f88ca81bb13942718d2e8133026446a82b51171026615c82b3116501261ca839700920d7c455404985ba026406e88ef06ca0dac25a88a7051e012225acd19090a32d21b2c4b506c91b365c2826086cb026416e836902b20e7c2728d1902c20d94477839511820a3c1888b2305c61c3225ac09907320e5427184eb073e056c25a8311111112d604c82dd09c60e7c0ac836704e21234242848901ba23bc1ca88c10d9a148a16ec395072e0b7445582dd06bf0e5c1ca885d0fa20d7c297856b16650d7e1ca83970f0605440a584d311290b7604c82dd11de0e641ca815102960dac147835f109e222446084b50ee608b43e281051a6d0dae1cc83950e2e05640ad836b1a4e13ac1898889109e22443b987c5020a0e043e447179a320e7c27184e506d6300c460470d81321bfa16ec09911de0e5416e8bc309ca13f459188c116561c1e17186ff91d20acc46b42dd91b6026406e8399072a1e3445786ff05ba1dcc3e2871711121c1c1bf810500d6230c6a388b885bb109c16e46ff915e02643c68395111e1c1c37f87890e3a0dfc03f88b88e0f0e541cb8d4d10ed1bfe04c8395072e0c74390871b0e1a1c1c37f848506fe12d411685e0911f223c437471d90f61c740358788915f1e3446d80dd11de0e5459188c1116e0c7416e8427115d0b7613a845706260c44197833505320b7400e83c28f1b236c04c88ef072a139427e84ff1646230445b8311063a1e3444e48db813223bc1ca815b1a320e7c27f8b231182030c45b831d115f22744568469115d23061cc8395114e222245bc7190e3e11a4390478d91d20b8c1a188d68a470b741e1404991c60cf41a08048824f0c3418784eb020305841b6409981320e540a8814b09aa0e5c44a87830fa22174269852f16a502663c688ef06de02641c283870a0e0e5459188a7165604041ca81510296054c3c587d30e3e041403581270a4614bc59c813a8f1b23bc1b78385070e141c1ca839d1646229c2138101115a1e2c3e9831d020a1c7c46280c3194e340c02080e4820323bc1ca846902021e32453c399072a357a447c719063a2272283c3870a0d215621383108f9308fc26e814b02a613545f1450786de13741ca814b09aa227c3bd8c1710a90c2646d82a911ad0406037810085af030c189404991ae2314024859281330dbc4778399072a05440a58153072e026417582e9111e0e6c44a87d1115611a4454838b10ee1e0c08282d7114e0c7438d850b00ce141a16bc395072e0e64303888e8203090418440999ac623bc1ca8385070e2c8c15488db072a23bc1c28387073a026459182b506ae1f2408082d68f930d2419e88c119ba22da184c4dd0296054c26a8b06813335843e4835906120b8404c816286131f241ac88ef02c6314418480cb06ae0e541c2839b070e115c19a800900f22c8c15482b511692c8e437887f08d221f23e4c2d711de3574080c10106de0e540a8814b02a60e14437877b0f920ad4283cb23024d0b5e47788e3118a0cf416b85070afa2c3a6b2c2b51175358e17188d69ac323bc1cc839505ba0e1c4448d5f9122))) (q (q (ReplayFast.packedGroup 6 0x190c32a87c50d8e1b4c1b3801f04de00341398635021204142808661070a1aec3368673135e0bec4d64673867a0aa44e4466d84de09c44de833d1355166632186550da61f1436383270b32198408286348cc309c41398275137e270c17d89ba8c871bd437486430caa1bbc1d583b904de09cc3368417081e0bdc050814302ca18d2306c16502d61832323c07d18a5190e27884ef0ddd18be1cb83950db5189611f8ba88c1f09c413a86850fc21b0a09dc27104ea043c086813a8b9f09c413a847b08fa190a2d5c4210b9d10f61b3827104ea16ac65c86db0fc21a2a1bfc28716f50dc627c843c86cf0d9c1bf860f0c4e0dc4315460f86ea0de4359437f8c4a183c1b7862e86cf0d9c365836f077a0eac1dc83b30c5a0e041bf86df0d6a18be643880e8c4b0dec1b9862a8c1f1b4c1ba863486cf0dbc5f384e304e209d463d836684bf13cc12f45fb82d204cc09e45bd897e13cc2644599803e003408445378e0e25b2105c20b002a09bc0068271183912ee24382248783006c33b412f95c60aa456940d5825e059c06a42c984de09c4163420b84de09c459d8537059212ec1e0892f147e067c0ce820b143d12ee49782c904e209d43f086b51466166425d82430162189c35d816d0c5e1aca25dc2c90b3209c41398a8b150e28b44e5831509761ab22ccc1a1143d082e10586b28a6f09bc560450184de09d44d98ac5099b275c19f8aec82771a343f086e2817709c41398cce816302c435540b586de3412058c647103a1f4434f813301621a9c27785fb003619cc12d80bb072a137c05a853702761a6c2ff8696827709c413a87e10d02043431240bb803619cc1388273083210841868694816b006c339827104e602d405d86610c1d02c600d867304e209cc05886a30fa61a6c34b869f02762c8430785bd190e16643488ccf166e1a5209dc13302ce1f9c59040b1803619cc12d826f04e209cc13a87c50d2a18941cc80bb02ca20a430784cd0d3e0bdc34b81330142041409d852d0b721404590810d016120a631287c50d2a007c006827104ea2f2464383870d221a5c084869f0d3604141438cbe8f8b09c413987c48cc3333c34a401b8d56006c35184f10c8e0eac1dc826f04e61a7c3308417081e0bdc0508143103b0594312401b83aa006a28ec4f5016e0c6c20d851c901f2d4416446438c861f8432745f589ea17d23f3c5c10a6a134c31245fb84e209d423e847b01631a043f0869a8037183c00d826f001a09cc26680b105ed1336355869f097e191c0998697003e09bc006840505ea19840518c4b0a5a14cc2dc85fb072213340848341067a24da3e9c485070e2f9a18ac43306291f4625f869e862b09c413980cd06291f260ad81d28f8b109c186421384e209d4086810f08b5077e0ef81e704261a1a0bbc1e702ed116e34387e10d950cbe22d832e8f1f0e246a7457b8af60c823c6c9a515020cfc54b478388e212da3b9c3e709222f623a7cab315ca0d244e2472193920cfc570471f81360b8238ec4271a151c6e0b88d188e1b0f44258460584e20a545f4860487eb0fd41fb84ec8537174c14d4115822a03dc386839e8b6f11fc08785b716e91c6627584e509711c5e4968a7f14091c3627183688e1315ec37f4707866e25fc19e89888dff00c413d46f980622e82302c48506d117964da83471591082e10586050bca0804373ca9b068a2692302c3430692274a2f2c9db068a2bd2105c1ff041617922f6c03504f5179654d83431541168e1e58aa08743112c0f241ab80620224053850d0a2616142c081ab074209ea2c8cc8700ed15762138cd0898f13f41c38bc2888f111c263406d8aba01b403786f88abb1c2403487388a47124464c443f954610fc4b2429b85362ae2201c09d080606c2283c4570669114e229833486ef11ec1bb849e89bb08c45c844d98396065a26ac83d0f1d133e27a856d0ade179c2eb8d29093d126e279849982662fda22ac16f016e2c7c62641eb891607ac115444799de17e221fc1b7149d0dae24384b883c7240c4d140ed81da078a1b2c7e717a10d7e2078b8686a70f3c540433b878e0f2c57c4337866e0d0c4c1432d847a31d2184c78f0476219a16ec17f1a410a6e5858afa83d32f240ec419189fe10a42764177890e089a0a9c1e9044505464a08a57140e06cc4b8414b82962754561833f15d5052e4db834506762af2080cc1b01c9000e0bb8089000501e60078d4a80a71344267832706a60e442dd85ae8093014c024846309b20e641ca81510296135444987730f8a022c444405380a608b41968049072a064413582dc80a70cb41cb839500a60a6c42e4053865a1254080804908c613741ca814b02a61354029836f070a126c23985ed07ae15cc03c875d0612210a03cc14b09aa0982029c053065a0e5406e807910860a6e024846309ba052c26a829a80f30cb424a810100f20122196c053065a0e541cb84fd11510cb6080805300920e5427e832d01ba21f403cc07908e50cb61cd80528203014c1cd810085bb0b7411f82330e9d0b763ae82391039040602984fd02020b72185c4c917062fc216ec397072a22a442e878303220e5c1ca82dd0702225216ec04908c613740a584d517e9040602984fd0092114c27284e302020a3c1b4816106221c1c1ca886f10fa1da41c088e882030404189407980920f5c37f405380a6) (ReplayFast.packedGroup 6 0xd0625f869c862b0e5c1ca86d88603077c0df81d685bb11ec60a428b82d22e22144c3bf075a0eec1da861e84e7345454d426f99d62ca460f41df83be09bc1d6801907760a2414581710182105c16e84e5073e0b8418080e504e6028418a86a10cbe103c3544315862a194c378849b0dc90c5627c83150cae12643754315881e18f424d86688603037c5e682f685ff05b411d801a802b05bc27c801485a705bc66942c98a460e32145c1df03ba0a2613783bf075a0eec0be83b502fe002c0ea842903a6056c144828b197a164c62986630c22192435b868f0d7a028c24d428b89fe004c1da8c9d054a311416542898026002c03b427582f605f467b88f684e705ec0be8d0084e308ec28d426f819a10cc16e420b9792075a0efc67b0c82196c33886790266082c1df801d02f605fc33a83351666077c5c385710ad606dc0dc85330bba27a409e83410b79082e338816d0c41077e338849b0cf104960b580690249035e27b80d6827734c46238c90824f07140ec40bb894612a427640b589d6139425840b189060fb200fc9b30be202d4266401b89f2308200acb4f19a5003609d801b0716049c09d801b0d66003400a807d016209bc13a801f123624ac48f84ad067a24ca00fc6b3041602c4138827303be02ec356801f151a2a2417d8a90803f28cc09d801b003e005413783b3001a09d425682430332042424b427f8bb60dc2136c9fb153a06d45244265892e23ea109c4fb0961082e0068015041601f4137827118a6189a105c01b07160b220efc06f00d2184a09dc3670415044623f8110816302c41538127802a09bc00682710c8d02c609380b10c4e09bc1388b510595049e058801b190e189a06ac8f111f102c611d80b08167121c114401b8166196406a801b02760ef41d58473003e09bc0068639021204142cc86608167006c280846902760ef41d5847306ce084c25f80b3024e0e145724127803604ec1de83ab08e61ae4093801f04de003413a81de84270ef41d584730276006c280846911c21a0406a812705fe13bc1cc801f04de00341388275099217cc2e4847508fa02cc3f08be7070a1a0c0efcab715c20cfc0848672824f09c456740d58036140409380b3803604ec280801f001a09d405984690dc618e4376810919ea1962059c01b02760ef41d58473003e09bc0068275156e2b8419f81090b31006e09d850108b61b5c27786cf072a12fc109801b0d7e0c543e286770da210742d2401b8dae1b3c1ca801b0d6602cc326401b827609cc56c81df0276140436b84ef0d9e12fc109839508b6182c1de83ab08e60994169826d08ce1194144864d0036106c20f842106021b442e3828b0cee07542bb861504fe318401580d48037084c36784bf072a1404277845b0b9a17242cd856916f619dc00d86250c550a2610982750d9e0e5422d850106ce09c417f82870b921b2c2f187e1093e1a1c11c862a84db0d9c1388acf05fe0f820efc13b0a021b5c27782730d9e12fc109839508b60ef41d5847304de09c41c882d3154a0bfc2e585610c9a02cc35982890c562aa4137827502762ac436b860b0a02119c13681df14e50e46137827315550a2e23384651605084e12b825b078104ee09d86d7009209c4139864d01661acc10986bf0f8a333c368831d0c29084e02480b30d661b3c25f850109de116c18b83190da218540ea867704b610842e48569166602c2059c6cf026612fc28084ef08b60d9c13782710c56084c0b280b30d7e0a2c33b801b047e2e4c63b428b84b616aa059c165042609c41398315061e19dc059825b0c5d04ee1de83ab08e61404342860f0c2e04ec19f828b05f6049c1c884f509de19b21c8c50104e209cc1c886c50c66333c306824108790e461de83ab07720ecc1388273064e1b8c361864f0c5a333c3068ca085170cfc00f800d04e204244de413b8a0204ec30782710c2e0ef41d5847304ea2b4434282fb024e09d400f800d0212274401a850109de09c456882a905f6239c1dc826f04e6186c25f85cf072216e42f98d39080a2c9c17b85770a06160c1458bdb132a0b6c532461b8ca2041431945cf89de01241388273026612fc325861b0b9e193c1868bc108322f7209dc2710c2e0ef41d5847304ea2b4434282fb0a02196437681330275185e28084690cb21bb4099860f06920cf400f800d02760424330413b8cb201241388273024e1b243718315199e0c3c33e86170166096c0b3863902762fb2307c3bd075611cc280801f04de003413a860f157e11a432c81090c7204144d8460f84de0ef41d584730c6a09cc1388aa90a02007c00681270c520c9c32881090c1e18ca314c26f077a007c1d583b90766003432781090c5a183e08289b8824f09c41398275069a049c30786c90c96330431446358d0a0ef41d584730a02007c006827104e609d423483410dda0c9c37181270d92042431a4685877a0eac239801f04de003413982750d0a2ab45578341021226b2342c01f001a09cc13a8685067a0d2408489be8d0b0ef41d58473003e0034139827515ba0cfc08489c08d0309cc56d430b89de0c2a336c6c90f8a1bca317c27104e609d4093830d0c5e10643a44655873216aa321c16d19a5116e280827104ea116a088c3270221116e23d847d08b518d617d866c8b33272419e89ae8a030ef41d584730dd214042cc86de8a03)) (q (ReplayFast.packedGroup 6 0x6844868683929206dc4f646819302286c0d98a628bb712642ed81628cff0a7414f83a517c90876127824d043919f62918d43175519e633c890e8cf709342b04679968e065233bc1f90ceb07d4659467383ea07e411346718236124432044a18942134a337c76f0eae1ca424d87688cdb30d45d1466b8916089a334c16d19b512d625a822a8ccf13d424f40ff83e207ec07f458d881e1632331c4ed0cc32c6c316465f976609345ad465d801a12c232dc1f104a916de40f885f0f6a214414381650b6d19665098c971415195e2478cae83db02b4010813503d91876007861c843b058c10e84ec8cab126415242df85be0c42329c3a51965194624c82a28c9f017c0c9464d89ce092c115464b891613b2324c4e70496089a0e7c1e7039d191e12184c90965191624c829e8c6f18dc1654641845207c41154639899202d231bc2cf0712334231ac429037e077c27d800d09d918ce2768b470916066210dc21b09d907b60f682548c63139c386862f87ee18b6260813c8c572e3c246813c8c5325bc083895a8c4f0cfc1a489828c4b24dc49e833d1271123e21082a08917123c245813c8c47244c0da890a8803100427646218702273a30fc163171e0472252c4a5095613b230ec0170239186e0df81df03d22c5230cc24f09d912be25384af09d90d8e03083628c2f0d740b1461589f61324309c00d0965184605187b08c1f0c446a18c528c1b0b2c1ae82ce8c170f545fd422188b208841fa813c8be70f1c2bd85c48be3139c27084b28bbf284c50282b51215161e2c38320895315e417d84a88bb70d7414f45cf982612dc1e8800c8b93038406c8162835b06b45ef45c781ea047226ac83d17aa1352287c1b90a1d16ae2d585c712ee06cc52d45c7836a06e44a845bd88020b822d5c943141a06dc4f245a5826e166609a80208b130a1c5bc858905750d8e1b18b9a85570aac5714593822603fa169c06902d608ec5bf82d28b1b04cc27884cb16ca2c221e7c3cf1919031606281d287970f2c4cd449d848212722c1c485071212e22b4c4571821158624c82a08abf13f41c38d4c8a1f2c5c017850e88d70344038423987962082083cb0f0aee155c074844b186e0f2c58781070afa08e4235434f984e0b82146c34f0519041e5878035020d14a61e585df1919146e0e981d684df08f4137426b83fa09aa280c4431aad1336209841502791326238846f02790cae29e8baa81d703ac19f832a8933018462b40cb8196008224bc18d1a3d073e12a8163039e2d72233c53d0ba6350a230c4eb09ca12ca22ec0ad01c910861f18d24801b003469a43c3801a2df21dfc00d19d10eee0068c4e8773003423043b3801a2f1a18ac00d177d0c060068b9e851300345ac420b801a2bf20f4c00d15fd00860068020827b00341e1402d83be06fc0eb800b03d2033c0ef863d0cde19a432f81691666126c5c381330ae215a429985670aa604f430181c3005a16320f4c3150416077c0c5800b030205f414483010cba07a432f827502f2088c335810b19ce019c1c843418e32354218ac1df037e076213ac18102fa090c25d425f84ce1bfc0188b248417077c0df81e903ae05ec0be80df121d07a6005817d0302077c0c5865d0a46199c30e81bf045a090c0ec81d70cbe19ac0bc816d05b905e61b78bc8803b03a422581788017077c0df800b04160762005c1e908ce007413a81df037e075c0ec800b002601f41618609058a037c00c83bb062a097c1dc8405055b0b8417b427582fa05fc0bd8acb122500760ef81bf08ce075c00e80df03b207a40c0817b02fa05fc17a8d01036a09d427184e109f6325412a42758142004c222855d05e205ec16582ad0c921adc347849b0d79007623381e9003a06d40d983b904ea0ecc12f401d88ce077c0df81d703d205ec0be817f068224146808ce716ce0ee4177817d030205fc12a84e7045605ec0ef801d093219fa00ec16d03f607f4116836f077e060400e817b02fa05fc12a833309ce12f41158245092a1324269849717121b521dcc6190c4605a431b8b870c610d060bd83b904be186431b86310c4605a424d81b7170d097e0ef81bf03ae0764005801300fa0b0c3048067045a0dbc12d818102fa140424a82450682042c087822b0d821b8434c86d908ea1084279845d04bd0d060ef825b099a134c23d86a90d3a1914349834109de04cc0b286548a03002c009807d00ce08b41b784c909a6164435244d382da14a2266c6e117021a62264c10d021e1b74121868888cf004c0bd817d0016243c03b80df08ce27f4005801302fa05ec487807d076a16442f443b583be06fc0c0817d076a05fc26444998316277a0f4c17d03be06fc009817b0016133424c890f03d201da266c17d002605ec00584cd121e0e1403e44cd82fa06042918387048912660be81810a46077c0df81fd09320762264c2231966057425ac4e704a912a62ce83208933353c122446782fa05fc233819b129a06cc514446782fe2584232c1b314950c1e061830688ab0c6c22a437789ea0dda22dc0b716d510f60e483aa82ef090c0bb441f879e26a20a9c11302a510761c384b48783012446f43bd809223421dcc04911910ece02488bc818b00340df81df018905261bc8148875b059426943ab87fe332a1cbc4ef18fd0e4611f8c7686e308e45dd43678462157a055c4f70155) (q (ReplayFast.packedGroup 6 0x246c5408aa1040a07d42e289a514de03a62bb80e90896155c0f2401382060754001853d029a0014007801300c207b409183c301d60ac2091c1f3048903ae067843503aa000c29e81ed009600940a68013000a040c00783c30bd2037c17d8bd3123607d4102804b15022a444d28aa114de097c11c8123161e112c17c8a9b0aee19fc1ab85a1069a03ac54b42fb9522246c15a8a8083db000c0a680610206075429e804f0c8209120a6c045004a05340bd8b1d00862cbc0f6414d82060754001853d009e0914320804f048a0114001811b01ab157422284e10d55013e01280df03aa03540014045804a038406c8003008a018458a404583aa009406f817f0126013c61f83af01b22e7400182a5008a038458a404583d20114306404f804a075461f83af01b2024c5ce80e10cf6000a012c003009e13ec303844505f6013c27d8445084a108c012810303aa000c29e814d1a010bee27d80590e3a33442c181fd0f1d013e02781f9009e009408181d5000614f454f85e903ea0892158c5e9153d05360a6826983f212ca0a6c17b0991040e2718c0a804b0534081802516ce09a422284e1198d09a60128103029a2d9c2748cc684bf0ad42f94025829a000c0ea84031aaa097c1348025054909a6002800f1622061a12fc3a5075e30040c340a596ce02940724025829a012c0818025070a0b3a012c1d508063554081800302e200920ffc18b06cd040e0a68003007a040c2a0414d83aa000c29e814d120a05346738c05084e108c27284eb000607540bf8cc9001e3164668804f0c6e0e2425883d70c09013e0a681d5180a000c67384eb0a7a013a0a6cc0500061c74081c2c31791035629e890e814b12645a283af054901c60f38254809f1904542402596ce03942b083af1689000e0128ad50006037c012869d09fe11140ea8609086a033c052804b163a0f6406a804f03f21184038404f819e24a40278321124903560a68a6a814b000c06f80250d3a13fc22281d50c1210d40a68a6b019e2b9c6808921001e0c8462d8ade804b075427f84450006037c012817b029a13a42758cc702ba19da012c4ff088a0754001814d12fa10d40ea860909fe111400180df004a2484007814d0562188c34b80a505e20352052c0cf18b6029206ac0cf036a00a452a857b05f6316c52e40a58d22283a012c14d0f0e188c34b82b1019e00940da8321141e013e04a8c5a804b06744f6400389fe111421181d5000609a406a8ad50d3a1a6c5b380cf0d4a012c573893113162b1c5208a6b009e00940ba8089040e0cec13d846b04be16044f58513153e02940ff810313b10356001826916ce13fc22284e903aa34041f28921001e332406a8255042e1a1454f4269800613fc222842303aa163c025862903aa13fc22284230006163c0258b6709d212a41f28921001e332406a8255042e09a2254c43503aa13fc22284230006163c02584a9019e147c20189048a3f147c2c3458f8b1e2d9c35086a5924205c402f46a18d361a8447b894d033e07e44b046a1836e244c514819f03f2292a34dc09714d1163e5b384e90d6e0354482868507ca255410b82548953314c34d86a88007163c001804b121a075427f844519921a84001c58f15aa163c0ea84ff088a2fcc21284eb0952081c62183c50d6e1a94001822d09661ab2352cc8b15cd12a6254858f121919d669e86fe89531c5c2c784ff088a108c0ea8435019e19d42548ae68ceb0a9c636458f89fe11142c78675009616ac0ea8cc90d43308c345c2c5179119d62c781d50d4918a650581b912e9163e27f8445084607542c78c8718da1ad22c7cbc903aa13fc2228bf3084613ac2c7804b007e0b146368cf912aa2cfc2f4458f83aa13fc2228425084613ac21a858f0d42310c1e286b903f2081c31480cf0d1619d419187090d191a2e33a868a8d73075435bc40305ed1a8656681d509fe111427584230b1e2fcc21a80cf0806161c20180cf0a3f06e428f458f8b1e060c35045878b0e25ea35acacd040e07e423046b3836a06e44ab46a789662f3c25c458f854e163c0da81b918da255a2c7c58f0cb101c6165804f0d3a1a9c58e83c5158e01c454f46a7944a068454f469794be06d45094691864227b233bcb1d074a010c33b81950d2d0ac64be82b1036a1a9c50942b192260ac452f451f9426147c50742698d0a2552028cc2b0d21000e0fc826912c62a0c5188a4d00621bfc02881f5040a15dc0018a7101d2269a352c2f708061a92356c22d0ceb19d42f4462992de26340fc81f5040a258449d83490c511aae0ae865a8d470e941d884728b0f25342c38978895324344c58ac708061bfc2548ade8d431a8c34e82a7144a310c01e83a516e61a82351c6a318a61aa60258a1314161a9e158890a8d471a8c025858f8b1e1a0a351c65918860e945b986a28d4b25d40db8a588d4700f415386a183f22cfc34fc5e9195d1a765738ad5056224c234dc1b912f623dc15889748b1f0a9c61181b1074e0a0a2bdc57b164d0c8617d83210b1e2f6a34cc24104761eda34bcccd03d91a5610582448b0f30bc17d858680e301c4282c2410476211a046c3f3011a0bec2828c2e8d270bac6aa46919846082c320468f98e20e32346ca8312ba06dc522468b948e257c0db8a9288b304f424584591965147e17d851f0b1e0c82344c1b915051a1e0dc8a1e8d0b) (ReplayFast.packedGroup 6 0x1ce43f5879b038717843fe418b884e0c1c30340ff8a7a2f1414e40d590061fac3cd849b0ffd024e5b380e5009a164c1d9408b808e00b4611808b048a07c4049803f18561a540288bc503d613340814093808e308c06f809305ee13fc07f40938116091402380db01c600b42098415091614045e4825119aa058a045c067045a075400184fb038603d4304809306de0354222841904860e1c0f687f10fb61f543f7818b011507b60f685a909a507b612b873d0e7e1d1c39a87410e4611fc27985fe838713ec0238c2301be03540c9c0ff05ed035604984a709f6011c4f180db01c600b40ea8441082a090c3318bcb095e02c412885db05322852049c09301a903fe222860718b5035627d81fd1819024e27d802d009f104c20a81fd0cb9011e07f80d5190e011c016824503fa07c414082ab01260afc2d9802d02e213fc22283b9087a013a049cc8703e209140ea80930656148a049cc8701fe03540ea81031a36024c16640ff85de011a06ac68b008d013e6628330808f011c0fc81fd03e2013c06a81d50206346c16782cb0a7a064c049c53d048a19040b08ce7022e1aac61f8093075e2e7415240d5805a13ec3c78607088a0f7431b83b900220cc2027c02d008e07e40fe81f101c6036c0398075009e091406f81d502060bdc2018d1b01aa0864160816281ab1aac320404f89f61e3c22283dd10f20ee2023c1f1008e0b2c64380d505ea07540078bb316ce013a06ac2cf0596075429e84410886321c0c981f1005a03541f381c301c2036405680af0a02008434a856904a203fa0e1c2cb03aa14f464381f119ce2f14122404f80c2075429e804e83270d6c63340d58596075412f82a51aaa0bb40ea853d16ce339c027c4b50489011e2218441005a038c06f80db00e601d4643824501aa0874174804e801714143ab823d0ed9000e001800b18362d5c67381d516860014023819703260fa4339404783da002c0018b43000a306c5ab8ce70386110c2208047045234fc66b42298762142c15040478006002c5ab81d51686306c0038b67176611040bd84cd008e0fb42738cc6808f002c0bd800300962d5c0ea81c303f22d0c0028c1b19ce001c0f681f5044617a426683df040e2ecc023822905320fe400e42298a160a7a0f6c00b00060f540fc8207088605ec20986128387002c00183d503f2306c5ab8ce703aa012c165853d03ea088c5a18007040e2ecc221804702f6104c30985e903860f7c0f684210b7a00765408a4b154226945378a8d04ce168c1f9801c8387002c0018b43000a306c5ab83d500960b2c0bd8443059e110428582a506b6198a05fc48b0c81014e0ae809f041500661e88228801700640ea8003082a104c02981c3179205c4643838705d20bd40728d5519ce110405f817703260a7c058800b0c29085611a882283db0a4430441c380a600640018441038605c41c382ef05ea07ec0268ce716ce0394257832f01fe002c1d941c38712000a045c2150aca158c2da85550222070c427405380061054209801909f610141da83e50676343400685cf0c261a9c1b784630c2a10940b8838701760c1c06f80db097a306412881630216014c32c80eb06420aa44ba81b314b1014e0f682690f6220fc3ab8849108621040b2813300a6022a134c26904761dba1f2c003082a104c0bf824f001a14021dac01900060ed407180db0676278c22084af070e090c1288a1487871d9441f8825077f043426943b5800600641c4c415082607f427d800b0cb90cee64380188643297c0d9897a8583026c2cc42b192d206cc529422b81fe0eca00cc01900061014115841305622f240b881d505de0bd41b780e519ce2d9c5a2865b097a193429e82cb18a60b0413488470eae210c41f87b109de11a40b2813301150b0642488850ede21d409487c08563000c20a8413076a122c155866b055f092c28042ab877e339a134ccf11711097e51e8bb3001e0a9211cc64900e108ae00c800302e2075417a8b670c9e2a12114cd3b08e507ce0b88b670a161952097c2ab03e604bc56041f39a120abc553401980060ba400c41ed949625840d989fc81d729540d9896e803307540758b730006110c0be805703260ec429e80db01be038c220801901aa002403a8cd7029b0cd43f040eb80060ba407540f5807e0b02075c02d01be000c0ea84410886038c06d80191aaa105420980eb0916190408b820b023601d414f80ef87da198a075c0df00060754220844301c6036c00c8bb3082a0914075807300ea008409a816301ea03bc10681ef08e503ae001844301c6036c6aa80eb00b22f2424782510bb5048e1598a9a81d7000c5e4838d082a110c22080eb099a122433140eb891a0fb200cc003082a104c00780170032013c126824f0cbe13b4245861f0c3a123426640d58042082c09a8162812b066c521404f826e027a012ca4512ba06cc4f84013821e134a001c103004a004c27d800300862f4c1344003804a0bc400984fb088a109421184e90c0e009407080d901be040c0ea80030a7a013c0ae8249045619e400581fd0c720f741dc835710f1013e24c86370ac101160da88f28027004c122804502060754001853d18ce190403080d48027004c153802501be040c0ea80030a7a013c0bd804b163a010c5e983a5078a02542f480ea812b31c411483c300c202546aa82a481d7))))) (q (q (q (ReplayFast.packedGroup 6 0xe6c1a582d50c5a192a10bc29900fe000c03d830718c905360758245003a01fc00181d901be08b45dc814d042e2eac097878503da040c4a34217803a01fc00180df01b6038c07581d917720534122838d0236124403c8162829b01fc00181d9177209144f18405051205341c682b1025e085a158c07f0006278c144833301fe007a075c01d00fe03ac256871a853b16f417b42999032342a075c01d00fe000c0ec80e301b6037c4f18c23048603ac38d84fd070e2854128824d0bee0a7417b4191856625bc50281b9158d03ae0fd81f10486125400e807f0006038c06d80df13c608b403382890e360e1c0c8833506de2854126829915ae196410c837b01d60ac42948449089629e2075c0eb057e14a42258a76857f259c0d98a5081d70aa4075429d905a074a14cc21907850a261db829884bf2b046148a1e842f21ac4398871107e106c1374191870e0ba4160413d885200b420982690916063c1f64103984a0bda03cc2f717fe1c7a00ec1fd003900e601c8a8f0189007603c81d706720074027cd1b0206064200ec04f003a0ce42218441048a00b420a841304be122c325824f027a085c14e413d83a60fb4144401d80f2013c121838b1a3213f40ad81dd005a084c607801d057e0b1c240848307a617dc09e83fb0a350dee3ef87ef077e1cf21b9c10d10650ce603c81dc85432bdc4ea8a2114fa0a840b9429b942625ec0dc8ae680f3321c12281f101b601d403980e3000607640df81df00f216940d7869502c5095612a829b06e60dec3ac429b8ec20dd442c425590c21d6c1c088528433261c4e68aba80f306fc0ef85a504aa058c274821903a5013e14d8079067212ac02783e583ae2d840ee43df8006076219cc2c300f2013c60781dd0537321c03c40ed81da28220c9c33912d503b650183391401013e03c8c8700f20b0c01681dd09f6013a01bc0370326151c29f85450aae1444053896b01da25620c9c037030901e602c824500f207640ee80db01c601d41618bc309c206fc0ef85a50cb6058c0d7820a80f3091416180f500b2000c0168079051601dc01c8b3d09fe056c0c98441082a104c174825f0a0e192c14d83bb849e074a14ec00303ae10a42228429005a110c20a84130916192c331824f165902ce11680b305390a6e14d853c877303e401043b584d210941f6436b89fa0daa1d9cd1715350eae1e883f5082d0e260c780b086970ff4200433b8b7a316c6a2433197e60b5a0d6c3f103590cb637c86fe858330645ec842f165500de01b82c08657135c5c44323847608bc3aa41078692041a190cb1301fa1f82184c32d0611022e04587db046a1cda18ac1e704190b8656089d306922bd2160c02f006624da0a4c5a909a61f6c3fa87ed02921fc215fc4e709c212c2150cbf9186d0a760ea881b046a1d6214cc3a9082d0a461dd8312851700245a5428982c207ac1344281800632aa05ec0bd08b909ce27c8d1c84d300b4266425f8006075a115c4f1088d04a61c08128844f32a418a421d8ba614f210ac28907d907fe08284690bf907be1138ca90415075611d822f0e99065e10a8762831713cc366417981ee141a04cc62b09d9024e02f8196811708ec1178734808f0224287401d8846109431c40038006007404980471792326c1c640038116000c00e8047005a0aac1408ca3051213fc622408b8006007402381d5059614f448781f5044608946738b570205000e0498047000605e4052808b058a2a6a045c093003a038c06d802d00ea01cc2d2816302260754023818b01160b0c27f810903ce08340f78bf3013107be0f78103044907be22084430826105422c848b07d906c60528a9a8317306c62181f50206194a052c0a50fee08ec3a240a5847a090439b408b83aa0b1c0bc853d04e5007600e8bc9008e022c02581d509fe0bbc68d86788117012c0718bcf007e0b1403e80ff041a09243a9401d8126011c0c5801d03aa000c2f482fb0fd61f5c40087dd03fe1ce200ec1d503160b2c29e82a70126011c0018435019e17a40b88c9d1522243c1918207040a07d42ce8579003a346c0d880d9163a21e41e281e304f2253c515401d83aa0b2c29e890f011605c464e8b5705d207cc05283df003906c60ea8b6705ee100c663418b8362036c071806717920dbc0498047000617a40f78caf00b213fc0c58657071a094430b41ef8fd61f741df87388363036c06f80e31792024c01681d500e601d416186090b4a13fc64e821d02c628542e3861d03620b8412a8ce303de0bdc273822b099903fe01d83ee812713ec0238003005a07541148445080a2f240b88c87070e0dbc12f8d45097a17c4197824b08c6081c10482ef03160bd407f809300ce09a414587f10e6e1fbc3cc87f302ca0414193834a851708ec3a3828b0e4509a665781ec84bf2f241c38c8702e200b427d8229088a075412f846f094613340c5850104a2193c32283ec84bf13ec01684b309061204266422b97960b0c1f6422988461094264846081ff317407f421d875e0edc2498b1a81171a4c2854047808e08b40ea800301162f2427f836f03da0874122838d0922319c58d853d02e2314c17882ef16ce039468d8b450cb5087627f8171179207e40fd802d03aa0e1c0c5821d09d2209c62982f116ce339c1d5865a843b12bc2228251065e0bd41778ce701ca013411541ed9006) (ReplayFast.packedGroup 6 0x1e6c0edcc8703b50dee21387a50f5213c43d184bf05c60e5418284330f2a096c215842f09ca10641bd812f0ace0e1c2e687a108fe09d43cb437b8f3e0b8c09787a9070e1e841b6c2d10f4612fc5cc436b8f4a000c380431593e21a244ae4055849e015213ec20d062a171a0d5c27d13c206ac49f436783c626744d389350a9626821acc07f008d0d3e07b8452866f01645d74193866e064c4b9434b856a29ea08ec8450f7e21ec24d888280c3018408e42c190021f743f583670e710a861ac8c1084a7094c27640ed85820a8407641938e0e064a160c2c101d90d0621082a28673148c5e282a4866b32bc0cd8658866705f403180208437073410d409981320db215ac917056a29d2194c19b146903ee5b481d303d6209a032c0650b49026e07d809a8647139c27083aa8137026c1a742f381ca030400e42cf921a1a0c359890c832f284c57381b514bd05be45287811922226a08bc16d02de1bf2026c023032e077401181fb05ea07e402682cf048a0b2c01684ff070a104c20a82e9091602d4320811700a6157430c42df8dee1c9a16ac4fd071612e2149ca91124e0684509427584ea0a4a166c4310711032627e80c8812f0ffc04b42b989c218c2149c4870c8d08860c08220818f10cc15c8293018d015602a84ec85830d0c50e41d185820b2a04bc1d1012d0b262f481e28133138c04c42c195f62bc215fc0091901071e0e3841f1409031e06383128573008406382de856f0f8c5ec42b382b60e7a158cae915920ad4499429f89fa19720ecc1d901970a7c55a82b7124d031e06380ca8543286419e8a22853f0ae4159891e853313d421c866684530b2412241c9899e190a0e3c41f079a2b2204cc4e709d602620cfcbb915f607aa0a6c6250c4e2bbc4b940cd801231a2064c485190902c60a68197038e13fc0168415082600342e783870452185427680b1049e007406680c9053d065e1c582ce829b071c0cb84150299065e21a819705f62a444878a81033e081c2d181c90ce9065e0cb81c6829b17a40f3814c84bf0ccc0f142398c221c2a10ec7470fd21fe20b0c72304621e5a0a6c02d0bd2104c0a6405382c2014a0e4c91b01a225820d8c2950c5e02620cbcb57121d06464f989e113ee277404689f48117344c3ac824110b1011e023808b0e360772045c0470116077400e80c1036205c417980e4808f022c023802d0826173a023c0030322011c0cb4191859e012c487808b003a07340c881cb03ba05c410e80e48117022c0e3801d03ba0bc40f741c7800613fc1f2408b8116077438d81b1859e011c1be81b081170b3c001804700da071c1b5808b1235071e0238003059e065e03680a506fa2462023c047032e12dc27e84b907a21c6c016800d082607720cbc04709fa065c5e181dc832f0d0402341578646065a023c047003a071c0f781dd09fe0e7c0ab8159047217a454d825f003a011c0f781dd038e13fc1cf815702b208e4220815b03a62bec0e487851a8234fc13441c988822cf40c887c8838f007402381c5038e29a40ee84ff073e056412382230bd22a6c12f801d039207140df81df05060fec48783d5049e182c27f80990f090a0e17782ce84db337c4b0425f808e007402781dd03df05c467e404785ea087400e804f03ba2f0c272804703ea2c7402182eb16562f0c27180ad194a07bc3c28cf2808f007402781dd1786139427180d9043a06fc0ef80af05e202b417585d3008e074c6a1860f0122002c3c2826c808f007402781dd015a02bc06c8171043a186c3c28046843b0bc4167418d831a007210bc29700c90646221819083db27f42a38a8083d710cc06641d995c624bc15a8ac0808f011c54d4191805a0b3c16683d30a7a064455c82e50ba5033606681d2833f258447b819f1299075e0e2801c83230b3414a8afb04422c4a0a8c005082105362458224829300740ee80c103a504461e38a9e82131dac207876e80830104336810901b2038458040eb80d205ac28e40b5843a2ae202ac1c9199101465238a93036a27da023ca1f034224ba011c1f90025007e61182ac803b0f7c0eb4013803a01fc07189e31846343400f803f00421d4c0098245185601fc00181d901b63434028824d1719004e121801d00fe038c6118d0d13c6007c01f80210ea60a0c1eb8c2b0006076406d8013016a09340e94013803a308c68689e3003e00fc010805505060ea407a84a700260cd41b6401386de007403f89e3003e00fc14183a91856000c0ec80f51772348c13b80db01be08b403383330046072402385ab122a03ac340890d00261dd418b840f0eed004e0a48013050e04444254149829216dc18b884c8293134c1df8839062e20c2088c013050e0c9c42740eb878603ac678825d0ada16c4250874b0ece04443b440eb908a21043d88843109201e6193858c808f01fc001806703da052439f873b0b121cd2011c3bb095d007e0fe80eb048a083c00e807f0006076406f80cf13c6053402c877300fa008c01d8079003e046c1b482b105f2174c19a80fd05d207ac38b8127008e0df40a8891503220ca2023c9470542261450f804714cd007e02c807d007601fc00180df13c61e145ec83b100f60ccc00f825f130a1a1c5794079803a053414c80eb048a1dcc1c6835d042e343403f80df01b60e34071816307ba01e2158c7731a86190203cc2f700f2)) (q (ReplayFast.packedGroup 6 0xa9c0c0808d01ea029c04f8113018e05ac04183b882d725840a9ca8102220cb2063c1f512a9029e174809f80e601d406d80df0302038c07c802103021694123809e811b023401b80c500e601d415380c71522036c07180df019e07d40534113830202741dc40a78302258407c80210106027454f89fd005e06e4053850d0a0628bc54480eb985e2a32063c08d01c6036c03a8c1b07f6000c6538c630281023601b80c500e601d415380c701d62a445178a4b151202341728a8c81d72a0406d80e31836037c06780f9030200844b0808313fa00c462f85810a26119405340c783ea033c06f80c500ea060403980db01c603e40108083153e2584029c50f13f900de03a807302d600740df81d701be038c0be80c501b6000c06782a70b4a058c063820703ee08245f786a30332083c105811b00a6044c0418beb05c6255438b803713e203ac0d540c781c6036c03a807302d605f42d28163021600740eb80c501be019c15381531836061c1ed81f5040a2d241d283c507522c4c10781131822097c063866506de0d9c0c9843f0d1a09e42bb8557186e29ba0c9c80b0e7a0e443f7415381c6036c03a807302fa169400e81d7123a054c0cc821f194e08320a9c3eb00ea01cc1f483b101c6036c0be85a502c6329c13e83850a5503160b5807500e6036c07180df018a00b42f481e702a6008458080f7026a164a0a9c003061204dc0528127013e0b440c98153047a1cc43c9835f0f15054e3b087630e4e1d7427a8152832708ec120869910d221942788153881e2e9a062c16b005a17a4116807300ea054c010801d018a06bc0f384eb09d232b20b5c07500e616420b0c4a7071901ae037816d09f2343c03540c5802e001c0d780c4829f0f5c61d40fd86920f2a075c98f13e20cfc4fc40d78542058a00dc4fb003503360c9853681730e2c16a8783001902de001807e8027004c391406b84760982034c4fd1a8a321c16b8b69049612ea009c0130039006e25984450902120c134401380361c043cc816d00261e84087823b00d21e6c1bc8bb10a42149c29285ad0a3215b422d82610f3a13446998bb880d3006c38080690f3208ec0b680130f42043c03582d3025a1e9429085250b5a15b413084d109ee0d543d3828507160b1c177804e80d7004c3d083750f3d006e3cc816d00261e8400187a509f208ec321856d0a4a179c00a879b190e34c43d34015821e0de467d401380261e9405c87a7002a1e6c6438701003603f43ce831b016e1e6427c8270802b02e43d38015098e1c0200ac2a700261e9405c87a7070e121427e801b019e01ac68c841d02b61e6419284ed002a12f43ce87a306220b441c785c10ae6190c1168358802b115400a828519620582009c0b90f4e18f400d80cd0f360e1c24284fd09da346c59a84b105de07641008012819b0e1c24284fd182630243c7844502b2129451b82b88173035c3d284ff01721e6c1c28bc30e0205ac00d80fd0c7a0e7c3cc815909ee08fc130856d0ad6179c2ee80eb0f3e1ea43d1847508d20da42768d3908ae141c2618405002e033458682ac81d71e6411f80ea81fb0e1414780dd05660c4a06bc0d70f2e11f43cc823f0c8615b42f380eb8f5218843cf40d78f3208fc32185710b36159c05c879b070a16cc683811b16160a1414a82970f3a0c946268701178605c427087a90f4603f458483390262073a05cc7a90f3e1e6427b816d047e09842b685e7072d012611f81c880371064075879b029e1e9c024801b0f4a000c21384290e021e743ca80b70e4601ac0b586010a2e145429285b10aa60dc464985ef0f2e1e840c48c71045a035c3cc401b829e1e9c02484190e461e640b6823f003501260a787a701d61e6c27284190c7e18ec02481db0f3a109c21987a50f2a0c7427a825b0e0205c45e1838d06de1e7c3d487a308d212fc1f0822b08f211f423b840708161e5c29d811b0a12314409882130bd6178c2b3855307262f6c16c80b90381084e0a787a701d613943cd81db0f3a109c3d2831d0e021e7c3d4846917860dbc24e8722829f03ac3cd84e5029e1c8c0ed879d084e10bc3d2831d0e0205c45e184c701860dec1b787a10f3e1ea43d1830f021e0c9c142865106a204c42d785bb1611076e18c831706d5053e39181db085a1e54215879d01d6053c3cd41db8e4603ac3cd81db086210bc3ca879d029f053c06487190f420dbc087837f050e1e7c2cb85b106a20c9c3d1414f845a053c3d2841904fe1e620edc72301d61e6c27284eb03b612cc011806f124d076e31e84c8829f03ac3cd84190006109c21487010f3a1e5405b872300d605ac30085150b2a0dfc18187a1050a0e1c69381591a3103ae27284190e46076c3ce839904260c143d284f50f3e1ea4075870117860e143d087a308f612fc1938bc10b5e16c42dd85cb029e2c22075c72303b61e74109830501d61e92182c79f0f461c8c10987a908d212fc3cc87a900061c040b5823f0615084e275863d0f4e0c141c58423084a132410943058f4e1c8c643870103b61e743d284eb05aa02dc18d822d172e14642b786430f31076e1b68723084e1e943d081db0f4e13d42fa87010186090409d8285060a0c3a0edc4270866076a1b6c28f07010c161bd87a70f460c14391879f07021e841938bc10b5e16ec1b687a887031394275838518f90dee219842706f6) (q (ReplayFast.packedGroup 6 0x131c4508b1909ee322413088350ada124408d8549018b044c0d1406782da043c00a83790a4214942d6856d1a5a0d52024cbb9050a10cc59582d10092017404c80c50c8615b429285b100ce1e141c68af3081e05ba033c16d0e360dbc063886d16ee2dbc4128067055605da063c06f025a042c0bb80f4818b0a143b287790e562d8c2b685710b62179c2b383770efe13f438d836f16ee1d346a284bd0b7e1dea024c049015705b4035c1690e5501262638bb9069a13e42198b2b04c215b42b785490bce175c024877f0eca01ac033850b05ce032c17d81d9182a226405584cf06b60d5c26d81f903e2319c15a8ceb0bbe169c062406b834a031c0d1404989f209842b68549098e2ee414282f9009221cc037806b034a031e0c4818303d602643388245121e037c1364049819e039c063804881cf0e0c43a840f065609ba063c4f904c215bc2eb856d0bce162c29288990cce136c23b847919d6103420480c700de039c09540c7881a1ac435780c681cf01bc03582bb02ea099c581409d8006023c3ec88090e7a13e45b8823b02da15b42b785250b1615242eb80e70ffa0274139806f002a20140d28807098e2ee41be8285057631e409540e78006202427c873d16e215bc2eb85710a6615b42f3816d047603040008171190e039440580a11a62201c69581cf100a091420d811b19d617240738131027d0276001880909f21cf45b8856d0a4a05b411d87fd002a201c263837d1132202a047c08f10b2205408a87ef190e20fc001885710b6103c04e884b0276131c429413b8006215c18b813a813b321c41f8759098e2ee45b4805d013201bc5738931013a01646a481aa82770a1c00188570eb210ec2ea858b00de0af208ac36f0e35023e24a81df102a023c3ac883f00de022c04e8a910046249a04ec759107e01bc0018857062e212c5dc85d30fde216c207811501be008c6a9826d12c20274046411583de0bb4498408f8006215c27a84950eb2023c12a885308f6022c09d82851772212c3f7841b0532103c42d408f8182073c0008495048a046c0b8838514d216cc08a808f052e02bc01041cf80020e1402340dd990e03720e4ca3b1521070619a8a38810f021c54041ab944a066c5204193839a2fca0c0c70f0ffa028c3dd417f913a228c42b849b0f9505ae0b684dc82cf139c330415582ca323a0a9c343068a276a09ecbb9003900be5dc8403005d048e1ed8c4281bb000c3e587cd0e56090427a87b302da2dc42b685e701ba127c26d80e712a5044e0c4864081cf000c3e580e70f9d0376395824100061f2c27a8b710ada179c69887c702da0dbc1c18bc30f7603743e787c30836254c073c40f0025027e04f870305bd022606f89610002278c6118d0d01b6038c0678089013209b4089803b01cd044e4fe8a81134a31e4550834f0f1a30a2044c9fd06a62a445408031149602340448bdf065a144c65781230b022d041e789a506921e34550835717d5042627c8cba81fb14f419840fb80ae30b40008b3081d303a407e40f7869203a42e140f5821e0dca078c03d00b2354c03bc00100ed03ae48089c680531d4c6a4402780522644013890881cf03c418040c788120c7c2cf83a2818b06d40eb8a6280b7016c26c40bd800202f204cc003013102ce20a813c815302cc04540a7970e21ba04fc16502ce05a437d409d83ba0266305801d018231240b88ced0002008c07f8140812f000403e408d88ca27f2019c805081e2232014c029006623f2043c329140901765b481eb00ba03ea042c1e90131020e20a821504d101d664d8b69044901ce55c822480c320dc118885a80a7077400e842903a500de00181090e7100be1868097061d000601180c5006e000407a8a88800300dc0008c1b011a031406f80e301b6000c06782a712c229bc4fe8a891502317c2bb85810aae144c0178a4b189209345508163089607940f08c3101ce083c54b836100c100be01781b317bd00de01b80c5145e000460d80c5054e0ba417789fd1522014c62f8a8080a715dc28180ea8003031454f800101ea0b1401b80c501be038c06d807300ea0a9c4b0804b019e2a24041808900a5020e51780cf149627f454d817f0a1e2c5c041853f0042140c07b828d152d000606280df12c2037c062808d054e000404289550d1a081c1028111006210fc13d85770aae021c5388c55134d021e0db8a4a810b0004062808d054e02145408111006209ec2be85d1153e06e420789fd040e08145378aa1134a112c2364085818a033c1538a810222021433a8a92810b00040dc80c515020a9c08880cf010a081c33a89f6810b01d403980db01c6037c062808d15020a9c088803104f615dc2ab817f019e0bdc04e802101ce03dc04281e50742113454c40858cea29b2000c0c5011a00dc0398075019e0a9c04f80a70002020c0438085018e044413d85810a2602a4089807500e6036c07180c5011a05fc0108037175a054c06282a703d9054e07b8b0102fe0ef410385a503c6058c085815502d6054c27c84f10ff105ae0b281690e6d055612c82570fb5054e0aa857104c21fba089c09f02fe029c0418021019e0004088827b0b02144c0548bad010a021c1de80030e861f940b2810d04b2204c0aa857116661fd2063c0c51501029e0678152813f033c0a980891495023606280df01c6036c0398075019e) (ReplayFast.packedGroup 6 0x3457d8b13002e0d6c1574053801a0bbc0584017801a000c0298358802313842748d3b04d2003405883eb18a6000c25e8073052600740c7899715020bd404f800d080a0194008806d01a208e40c587148023241c0958546801313a427084e700e610540168435001a002405c86630982093c05981c7002206241f5804101f6314c149806500160074540818f0cea0b04068812a802301cc001800d01620cdc1da4009801a01cc001807f01621054059801107620fac0468c53040a002425e84050196078c0734011805a01d2004c4150012061c006807300060afc0588011002e00242738227180e003400880170012139c113807300060afc0588413082a09a405983eb18a608dc00b800909ce00b4048838d010a03cc05c4091802e00240168091017901ce1778073001a02c405b82c300a501ce17780b70886110420a800d07d6018c57d805b044201cc1748854825b09dc013412b91ea24440d989068253000c08dc00d06b103b61a4833d1385033617081530bc902a61e38ae6806300c45db4055835e015203ec07d037208240a5407d88be03340dc80ec804f009c55a81fb009602a41494027956a012c55a8027007e01f401380230391045e1e48184804f0a4c509800d004e00740df8ab515e2071452f8ae7079206d40c285d90a7e25ec2c2857505ce2b62089cc6b124d042e0068ae680530004071802881cb08c43d7406581ca258201dc03b02a201da026c74f009a2adc1a389ae801f05740af8064800f003c003807681eb00cc0ee40c3818605c447f8ca70076142a077c35b02c1039e41f8875022e062a05fcce5002501360a9874e801b042c02684ff01ea0ba420a8413005a07f40f880e708820074006839f053e056405f400d89fe0e741148635001a157c128864501dd03d617782e9009a119c05582f501ea101404f8097022a04640fd811282331fac4018b870ffd04563d887c1170e1ef2089c09f0226028c11c8715170e1c42089c66f020a24ea04bc181012d02fe05f8244809b0bbc026410f80b20d02085c1dd01eb008c17a808680df10dc262806e81cf174c00e40ab854e026c03f8c52815303ec0e4409b82160a9c6298023195e039c07180db01be04bc4f18c230152032427e80ff05ee0a7419d85f7142a026c05540a998a6008c07a409b82ba032401e80df05ee0a7404d80a918b602ec10c410b98a6006409740e798a60b5c0c980ab01ce081c23040f5995e04bc153838d064217a2073c12f18a60a9c01e868f0d3d013602680c580020bbc165800300f60bd400080c503e503964a481a111ed037606e880d0e86004c40487f506ea08ec2f0881281bb1d0c06e84c703b903764048811002604a43fa40b7858e00641654095810e037c0238bc309ca09140f882eb0f0a2cac33e408782e20bca040c043000631cc0408cc709c22d5c1f24083910a212441786690edd01d6270816680d7046410b405d840a081c4ed405783ce01d201cc1b70359006605b80950031006e2f481e70445006600c8c1b0046015c0358141183602dc00c802301060b140438349054e0374220801b0116000414582c3003a00e402e82e90321015e06e80191836008c02b8443088200b42098415017218ca06ec0b700020772065c4430882141a05bc0b703ba032c615803f00ae247407d89e3003a06fc00c839b002a141c10c40cb83ba036c0718099003a06fc01180190292118417780ff05120e346388015028e0b2205cc24b041902ce230801a812b00045a64083812a2a82035c9a51326066c4cc406797de01ac5f0401987a2019c001802d00320f44209807f088611041618d3b010609a400686a280d7113c035408d803a02cc2f4405d9502258404685468033064c0be8bcf00ba000c221841300fe013405c801880bb0a24191805c812b025451340c796662e541d640c5870a014a04bc875107e1eec24d886e806700cc00e407d80ae01de03b807c807b00f45aa8057012d02f63c28a9a80a702f401682ef05d20b1c0628415167a13fc220841302b606c442a8ab917fa10841278052818b077405ec001050501ce58982a507ce01ca055c08703920aa40e0409d80061eb439782310f69023e1e0853880df0f0426f406b88a21402033c323195602ec5f7405d81762f82024c003128a000c11d822f0ea100ce0df8015813a023c0ef8015006600040b882f30142321c04580bd01ba05a45b185710a6601741b7838500921de416e877e80932d8c2b685e702d20124452849b113d012627c8d31009101760b882f3015e02840238695027e0364098816280930dbc1c28c151136136c207826e806700540008003102e03040b880e5014205fa00ac09d011e077c00e8003002a08b40ea8d130476121c27e877d006601242b785d700de10cc2638bb916d20174129822480932db43c04033847601aa00ac04900ce02ac669856f0bae01bc00a803310d6106c43a840f19d500ce669856f0bae09cc037856d0bce13e401984c712a6222c26d80e7093d01be3b282730ee10056669856f0bae15b4292801510d6106c43a840f12a500561398015110d019e001877d10e205b412e856d0a4a019c00a889680cf000c3be80670efa05b412e856d0a921494438806f02d604b441a810b09220312033c36f0e362c62024c00317720a14024877d10e205b40378067112e)))) (q (q (ReplayFast.packedGroup 6 0xaaa00cc00f0006006400d809d0266218c118883a803700640a280a1001e0014000818309e2006c0128013003e008a012c12102660094498401b803208140078005003604cc4ec8025881e1fcc11887e28037009c0094019840a30e4050800f03f200140c1801b004a017200bc205008630e4050800f03f200140c1817b0b9204c42d280170032006c02e8157004b0094009809d004f103c4ec40258006059409c85310a5e153c2b58b33004a1f6c40f840f037900960b281390a62153c29685b90a6a14bc005800304b20434047802509aa218c230860305a20bf45958850804b13c401281bd02861fca012c4f104b201bc108899e8037006c01280e50f71009608280608037060c00d8023020a00ca011c2350f55006e08f84f30036004c04e801f881e2d7a00dc4f304c500660c68222802f000c00b875f0f221cbc24d8788802f004400b87630e6613e45fb401789e2103c0de854f0bf215bc00b84cb0eb9005e20784f116c6132c396401180261d0439b849b0e8d003e0fc804b0002021c58e83a9040a03640218c3902f600440078001003a06fc07089a5008e005c000801d037e04d42d2806b04be0052007c0050002004454f8b1d074a07d4023836f1872028417d800302f6006c0078c6f0b9209340a4811d01aa11842078082801f00740df80010022038458e83a9040a269402380d9008630e40bd800f002f005406b8902802300740e6820501b230e44d28001008e0e6c00e81bf01c200540bc8902800b000c002400b801607e400b800b001a009c13b8011000625ec00080a9019e2bc42ef8127053600c44f34011803e0064008401f801600740df8017004e007c2568203142226441a28014803f009c13b8001002e177c00581fb03e2013a00bc017003a000400f81830016009c5788277038a074452f8243036a004200bc01d0002007c0c1800b002e009c5788923038a2bec34b82430021005e00e8001003e060c005801715e2071434b87eb0e72004417f82430836067c3fd401f8216002a00cc00b001a08b4040805080170004149800b152200640908205138d00660008926801704b455a8a910032002c000820503ea081c1a580eb020e0ac2005c01902f604b455a8a910002033c1028113138e075c01a8a5f03ea002c06282cb15ce2bec0318039055625ec2e480af0b49002e00589970cde028401e401b80020aac111401980020a4a008c027003a06fc052800100062a44493800d03f2252c0158ae71426049c08b8a5f0a7e0fc42c281a8800f021c000c02301b600440b88d19000203fc00c8d0d13c6001c06f80c909fa007c012801b090e351435380690539006e00d8a14804b001c06f804b188603c41d382d70559007e06484fd09d6118415b86a708de11c417b829118b5006e124820d04a202ea008c011004a006c0088049027a00ec00080df01e2271c14d80be8023000406d81710052026c02c801f005e0a8c681801b0052004404d80030002037c4bd80db02e200fc5f782f7069e33fc02683b314262c2c1b2807d011501360b8835d07363144128806c807f006c014801101362ad4026835700a600540df803e809b0ecc026808a805f006c014801101360fac0e4401f803600a4008809b0002350c0e4401b80520004001801b005e026c63283af00f6037c00f402f8036009600e81bf0002002c00380df005200ec00a89a5017e00bc04c8c1b00321b9c012402f855a040c1d38c4312a9006e02480df00360be40148001019e0c7c061859d0af2002c00089a500ca02fc346831501e200ba00dc0df000200a404d80591a9201c400d8049059e029200dcd5b003617a41b1805680e300a404d805900023524044404990320c1a01fc0fd039100a600e80e3007e01dc3a980db00023104091824d0492074c272839f179e03fc1064017800603740248017001a065c00b80490046075c57840178092000c06e802900e2005c48a4071809201ca014c02900920a4c00c871a8093000c024800581320f5460d8b4316ae0a040a48b67000a01ec20b819907ee01c2024c20703f2000c00e80c1004e09dc01480490142038406f8b1d00860e9c2f8811305b6331c670813706660b2c055811c809325ec01381f9005208140fa803d00922a4c4d28a6d01ee2a5201ec177097600f467340298052000c06e801d06120304028800d013205c403a8b1d0201014603f805103f2065a028c051011a2c744bd407f952200740e2802303f22bc2014c00301ba0c2403f808512f60a6c03f81f9011a075c089824d005102366198a92810b000c06e8309004e09dc06f808103f20f6454a82fb0082271c0fa80e914d9020606f807f004e09dc14981fd07b901fe006809907aa01d6530807381be0a4a032c1110bd9014e0768720809f285c4c880e913dd005e0eb81c880130074004804e80230a9c6a980aa801301cc0948003005a003420a841305de00440408019016213fc5de8441187a00243194011801a0bbc00c80b1003a072c221844100a6005c0558003080a0e7404b817900fe01d40328205040e0532004c011001101fe382870b0e2a1c440b48b8680eb034c08a80a30231014e0298017025a0b1c001811b00a70064096800d01620a4c1ea8187000a110c0168441082618cc1038008802f005c00c805280db0b0c276835b021d014e039805316d2) (ReplayFast.packedGroup 4 0x5942f08119108201e44214017801e08b4207803703861faa00ac00b0002320c563400f800a05c400082f3002e006400d801f015a02bc0008047029e000c1c6804100ce1a8c01080630136003c1358237032a269454f81bf017e00dc2078015020a1f02010c1990922089a00fc0d902e202b447f80af002e05f40b8820d01f20084124805e803700040238385002e006c17882ca80370bac05a401982e2005c00c801b032a024c24382491965006e27e80170032016c0b884c7039a15a40df8015000229a417888ff190e2da404d878d132e351426182748033005c2638c8716d213f40008b47065e00740df81ef059a005417880410136265c3c640178002243a007c8451106003c3b540118022211411680f50f7e05a412e856d0a4a090c3b5882b020a04340aa812506de1c6c389401183fa07ec44080f5110611a44ed87bf020a1daa007c7bf10f604cc06380f4800b00040028a69000200140ad82f2800b07d461c80a1001e07e40018183002e057400d8019003e00146638011097a17c426a84f1081e15440de4005800a0284007818303ae004401187250e4d008e0d380a10002000c0dd854f0ade2ccc3af840f13fd007e0018763043a1e44399875516c608cc2b587930a9a17c465b81ba8033005c00d800f0032055a00dc00102f6)) (q (ReplayFast.packedGroup 3 0x7c415a8c550ab615642bf8543161e05cc48f81b5033a23cc0eb8a348007003c0008003000e005c008801905e2076200cc017001e000c0088007000a0034000839b05e2005404d85df003a03bc06e80550089005e001800f0002321c0fe824501ea07ec003800502e20bc406680d907360e1400e802d10f20aac13285c904a2086a009c00f045a004c424876f0f8204242b8853310ea21fc08285fa8027006400b87b10f7a004c678835e803305c4000836f1a32025200bc00f09e208b400b801b02ca0064263801f108620fc42384bf026607fa00fc1650bc2029a00dc7570ed233c45c3401982ca0064053883e8033) (q (ReplayFast.packedGroup 1 0x321c0f88245000e00740df81df01b2000405782ab0b921694126849680070004043800b0006004c002800f001a000417881fb03fa00542ef80eb0562) (ReplayFast.packedGroup 0 0x240ee800f0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18634 : (runProg 6 (evenMask 217) (s18634,get4 s18634 0) p18634).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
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
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h52 h76 h84 h86 h88 h94 h96 h102 h104 h106 h110 h112 h116
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u112 (R u110 (R u102 Z2376 102) 110) 112)
  have u126 := (R u112 (R u110 (R u102 Z2388 102) 110) 112)
  have u78 := (R u112 (R u110 (R u102 Z2389 102) 110) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u93 := (R (R (R u94 (R (R Z1550 u78 78) u86 86) 94) u96 96) u126 126)
  have u90 := (R (R (R u94 (R (R Z1552 u78 78) u86 86) 94) u96 96) u126 126)
  have u95 := (R u127 (R u93 (R u79 Z1595 79) 93) 127)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have good : Claims4 f s18634 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5380 u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u90 Z1329 90),Z7251,(R u90 Z1329 90),(R u90 Z1329 90)⟩,(R u113 Z2743 113),Z3881⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z5786,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u102 Z1750 102),(R (R Z7649 u52 52) u116 116),(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u127 Z3045 127),(R Z4428 u96 96)⟩,⟨⟨Z459,(R (R Z6745 u52 52) u116 116),Z459,Z459⟩,Z1993,Z3317,(R (R Z4752 u78 78) u86 86)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z7024 u52 52) u116 116),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,Z2258,Z3641,(R (R (R Z5041 u76 76) u106 106) u126 126)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5606 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1382,Z7285,Z1382,Z1382⟩,(R u63 Z2826 63),(R Z4062 u76 76)⟩,⟨⟨Z247,(R Z5850 u106 106),Z247,Z247⟩,⟨Z1814,(R (R Z7686 u52 52) u116 116),Z1814,Z1814⟩,(R Z3097 u52 52),(R Z4542 u96 96)⟩,⟨⟨Z579,Z6847,Z579,Z579⟩,(R Z2053 u38 38),Z3432,(R (R Z4897 u109 109) u126 126)⟩,⟨⟨(R u20 Z984 20),Z7108,(R u20 Z984 20),(R u20 Z984 20)⟩,(R u49 Z2510 49),Z3697,(R (R Z5082 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5711 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z1414 20),(R (R Z7395 u52 52) u116 116),(R u20 Z1414 20),(R u20 Z1414 20)⟩,(R u88 Z2889 88),(R Z4130 u78 78)⟩,⟨⟨(R u79 Z334 79),Z6147,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1848,(R (R Z7760 u52 52) u116 116),Z1848,Z1848⟩,(R u127 (R u93 Z3163 93) 127),Z4626⟩,⟨⟨(R (R Z696 u30 30) u46 46),Z6907,(R (R Z696 u30 30) u46 46),(R (R Z696 u30 30) u46 46)⟩,Z2146,Z3491,(R (R (R Z4947 u76 76) u86 86) u109 109)⟩,⟨⟨(R Z1153 u24 24),Z7151,(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u113 Z2539 113),Z3741,(R (R Z5156 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5741 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1629 u30 30),(R Z7472 u104 104),(R Z1629 u30 30),(R Z1629 u30 30)⟩,Z2961,(R (R Z4272 u86 86) u96 96)⟩,⟨⟨(R u88 Z393 88),(R Z6649 u104 104),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R Z1923 u109 109),(R Z7822 u104 104),(R Z1923 u109 109),(R Z1923 u109 109)⟩,(R u127 Z3248 127),(R Z4690 u126 126)⟩,⟨⟨(R u79 Z751 79),(R (R Z6979 u52 52) u116 116),(R u79 Z751 79),(R u79 Z751 79)⟩,Z2230,Z3575,(R (R Z5010 u76 76) u96 96)⟩,⟨⟨(R (R Z1257 u26 26) u29 29),Z7190,(R (R Z1257 u26 26) u29 29),(R (R Z1257 u26 26) u29 29)⟩,(R u49 Z2610 49),Z3854,(R Z5346 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5400 u86 86) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u94 (R u90 Z1333 90) 94),Z7256,(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,Z2757,Z3886⟩,⟨⟨(R u1 Z200 1),(R (R Z5818 u106 106) u109 109),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1771,(R (R Z7657 u52 52) u116 116),Z1771,Z1771⟩,(R u127 Z3056 127),Z4446⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R Z6757 u104 104),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,Z2019,Z3326,(R Z4789 u86 86)⟩,⟨⟨Z917,Z7030,Z917,Z917⟩,Z2276,Z3652,(R (R Z5048 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5612 u109 109),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1392 u95 95),(R (R Z7304 u52 52) u116 116),(R Z1392 u95 95),(R Z1392 u95 95)⟩,(R u127 Z2841 127),(R Z4092 u76 76)⟩,⟨⟨(R Z271 u38 38),(R Z5855 u109 109),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1819,Z7740,Z1819,Z1819⟩,Z3109,(R (R Z4550 u96 96) u126 126)⟩,⟨⟨Z588,(R Z6867 u104 104),Z588,Z588⟩,Z2104,Z3437,(R (R Z4911 u76 76) u78 78)⟩,⟨⟨(R Z1045 u29 29),Z7117,(R Z1045 u29 29),(R Z1045 u29 29)⟩,(R u113 Z2527 113),Z3707,(R (R (R Z5087 u78 78) u86 86) u126 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5716 u96 96) u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u94 (R u93 Z1479 93) 94),Z7429,(R u94 (R u93 Z1479 93) 94),(R u94 (R u93 Z1479 93) 94)⟩,(R u49 Z2920 49),(R Z4150 u78 78)⟩,⟨⟨(R u79 Z343 79),(R Z6207 u104 104),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1866 u104 104),(R (R Z7767 u52 52) u116 116),(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R (R Z3200 u30 30) u46 46),(R Z4648 u126 126)⟩,⟨⟨(R u15 Z728 15),(R (R Z6914 u52 52) u116 116),(R u15 Z728 15),(R u15 Z728 15)⟩,Z2156,Z3510,(R (R Z4980 u76 76) u96 96)⟩,⟨⟨(R u88 Z1159 88),(R Z7157 u104 104),(R u88 Z1159 88),(R u88 Z1159 88)⟩,(R u49 Z2548 49),Z3769,(R (R (R Z5173 u78 78) u106 106) u109 109)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z5752 u96 96) u126 126),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7481,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2977,(R (R Z4294 u86 86) u109 109)⟩,⟨⟨(R u1 Z414 1),(R (R Z6679 u52 52) u116 116),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u110 (R u102 Z1958 102) 110),(R (R (R Z7831 u52 52) u104 104) u116 116),(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,(R u127 Z3254 127),(R Z4704 u109 109)⟩,⟨⟨(R u15 Z761 15),(R Z6994 u104 104),(R u15 Z761 15),(R u15 Z761 15)⟩,(R Z2238 u111 111),Z3614,(R (R Z5016 u76 76) u109 109)⟩,⟨⟨(R u90 Z1264 90),Z7196,(R u90 Z1264 90),(R u90 Z1264 90)⟩,(R u113 Z2635 113),Z3861,(R (R Z5351 u86 86) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5415 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1345,(R Z7273 u104 104),Z1345,Z1345⟩,(R Z2776 u38 38),Z4010⟩,⟨⟨(R u65 Z225 65),(R Z5830 u109 109),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1797,(R (R (R Z7670 u52 52) u104 104) u116 116),Z1797,Z1797⟩,(R u127 Z3063 127),(R Z4516 u96 96)⟩,⟨⟨(R u15 Z531 15),Z6781,(R u15 Z531 15),(R u15 Z531 15)⟩,(R (R Z2027 u104 104) u111 111),Z3378,(R Z4863 u109 109)⟩,⟨⟨Z962,(R Z7046 u104 104),Z962,Z962⟩,(R Z2318 u46 46),Z3665,(R (R Z5055 u76 76) u126 126)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5626,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1400,Z7341,Z1400,Z1400⟩,(R u127 Z2850 127),(R (R Z4102 u76 76) u109 109)⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z5868 u109 109) u126 126),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1825,(R Z7748 u104 104),Z1825,Z1825⟩,(R Z3118 u116 116),(R Z4563 u106 106)⟩,⟨⟨Z618,(R (R Z6881 u52 52) u116 116),Z618,Z618⟩,(R (R Z2131 u106 106) u109 109),Z3455,(R (R Z4919 u76 76) u78 78)⟩,⟨⟨(R Z1072 u86 86),Z7131,(R Z1072 u86 86),(R Z1072 u86 86)⟩,(R u113 Z2531 113),Z3719,(R (R Z5138 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5729 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u94 (R u93 Z1483 93) 94),Z7444,(R u94 (R u93 Z1483 93) 94),(R u94 (R u93 Z1483 93) 94)⟩,(R u113 Z2943 113),(R (R Z4172 u78 78) u109 109)⟩,⟨⟨Z366,(R Z6467 u104 104),Z366,Z366⟩,⟨Z1871,Z7786,Z1871,Z1871⟩,(R u63 Z3233 63),(R Z4664 u106 106)⟩,⟨⟨(R u15 Z734 15),Z6937,(R u15 Z734 15),(R u15 Z734 15)⟩,Z2211,Z3534,(R Z4988 u76 76)⟩,⟨⟨Z1171,Z7162,Z1171,Z1171⟩,(R u113 Z2572 113),Z3823,(R (R Z5178 u78 78) u109 109)⟩⟩,⟨⟨⟨Z163,(R Z5771 u106 106),Z163,Z163⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7576,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u90 Z3006 90),(R Z4326 u96 96)⟩,⟨⟨(R u65 Z437 65),Z6714,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u110 (R u102 Z1968 102) 110),Z7842,(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,(R u63 Z3266 63),(R Z4726 u126 126)⟩,⟨⟨(R u112 (R u79 Z793 79) 112),Z6999,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,Z2244,Z3618,(R (R Z5029 u76 76) u106 106)⟩,⟨⟨(R u94 (R u90 Z1315 90) 94),Z7228,(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,(R u49 Z2707 49),Z3868,(R (R Z5367 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5598 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1375,Z7278,Z1375,Z1375⟩,Z2806,(R (R Z4050 u76 76) u78 78)⟩,⟨⟨(R u65 Z233 65),(R Z5841 u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1808,Z7677,Z1808,Z1808⟩,(R Z3093 u52 52),(R Z4530 u96 96)⟩,⟨⟨(R u79 Z556 79),Z6824,(R u79 Z556 79),(R u79 Z556 79)⟩,Z2037,Z3395,(R (R Z4884 u106 106) u109 109)⟩,⟨⟨(R Z967 u84 84),(R (R Z7065 u52 52) u116 116),(R Z967 u84 84),(R Z967 u84 84)⟩,(R u63 (R u15 Z2421 15) 63),Z3684,(R (R (R Z5077 u78 78) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5640,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1404,(R (R Z7367 u52 52) u116 116),Z1404,Z1404⟩,(R (R Z2881 u24 24) u52 52),(R (R Z4120 u76 76) u126 126)⟩,⟨⟨(R u15 Z314 15),Z6011,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1836,Z7754,Z1836,Z1836⟩,(R Z3122 u116 116),(R Z4572 u109 109)⟩,⟨⟨(R Z692 u30 30),Z6895,(R Z692 u30 30),(R Z692 u30 30)⟩,Z2139,Z3462,(R (R Z4942 u76 76) u86 86)⟩,⟨⟨Z1095,Z7136,Z1095,Z1095⟩,(R u113 Z2535 113),Z3733,(R (R (R Z5147 u78 78) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5736 u96 96) u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z7458 u52 52) u116 116),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u113 Z2953 113),(R (R Z4188 u78 78) u126 126)⟩,⟨⟨(R u88 Z382 88),Z6563,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1894 u38 38),(R (R (R Z7800 u52 52) u104 104) u116 116),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u63 Z3239 63),(R Z4674 u109 109)⟩,⟨⟨(R u79 Z743 79),Z6961,(R u79 Z743 79),(R u79 Z743 79)⟩,Z2219,Z3559,(R (R (R Z5005 u76 76) u96 96) u106 106)⟩,⟨⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R Z7170 u52 52) u116 116),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,(R u113 Z2576 113),Z3830,(R (R Z5320 u86 86) u106 106)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z5777,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1733 u38 38),(R Z7612 u104 104),(R Z1733 u38 38),(R Z1733 u38 38)⟩,(R u63 Z3023 63),(R Z4350 u109 109)⟩,⟨⟨(R u65 Z449 65),Z6729,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1977,(R (R Z7852 u52 52) u116 116),Z1977,Z1977⟩,(R u63 Z3273 63),(R (R Z4735 u76 76) u86 86)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z7013 u52 52) u116 116),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,Z2251,Z3633,(R (R Z5036 u76 76) u106 106)⟩,⟨⟨(R u94 (R u90 Z1325 90) 94),Z7232,(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,(R u113 Z2732 113),Z3877,(R (R (R Z5372 u86 86) u96 96) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5381 u86 86) u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u90 Z1330 90),Z7252,(R u90 Z1330 90),(R u90 Z1330 90)⟩,(R u113 Z2745 113),Z3882⟩,⟨⟨Z194,(R Z5787 u126 126),Z194,Z194⟩,⟨(R Z1762 u106 106),Z7650,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u127 Z3049 127),Z4432⟩,⟨⟨Z460,Z6747,Z460,Z460⟩,Z2002,Z3318,(R (R Z4757 u78 78) u96 96)⟩,⟨⟨Z864,Z7026,Z864,Z864⟩,Z2262,Z3642,(R (R Z5042 u76 76) u109 109)⟩⟩,⟨⟨⟨Z35,(R (R Z5607 u96 96) u126 126),Z35,Z35⟩,⟨(R Z1388 u95 95),Z7286,(R Z1388 u95 95),(R Z1388 u95 95)⟩,(R u127 Z2834 127),(R (R Z4078 u76 76) u96 96)⟩,⟨⟨Z261,(R (R Z5851 u106 106) u126 126),Z261,Z261⟩,⟨Z1815,Z7687,Z1815,Z1815⟩,Z3100,(R Z4544 u96 96)⟩,⟨⟨Z580,(R (R Z6853 u52 52) u116 116),Z580,Z580⟩,(R (R Z2056 u38 38) u48 48),Z3433,(R (R (R Z4905 u76 76) u78 78) u86 86)⟩,⟨⟨(R (R (R u20 Z995 20) u24 24) u52 52),Z7112,(R (R (R u20 Z995 20) u24 24) u52 52),(R (R (R u20 Z995 20) u24 24) u52 52)⟩,(R u49 Z2524 49),Z3701,(R (R (R Z5083 u78 78) u86 86) u109 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5712 u96 96) u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u90 Z1424 90),(R (R Z7396 u52 52) u116 116),(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R u88 Z2900 88),(R Z4140 u78 78)⟩,⟨⟨(R u79 Z335 79),Z6151,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1853,Z7761,Z1853,Z1853⟩,(R u127 (R u93 Z3165 93) 127),Z4628⟩,⟨⟨(R (R Z697 u30 30) u46 46),Z6908,(R (R Z697 u30 30) u46 46),(R (R Z697 u30 30) u46 46)⟩,Z2150,Z3493,(R (R Z4949 u76 76) u86 86)⟩,⟨⟨(R Z1154 u24 24),(R Z7152 u104 104),(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u113 Z2540 113),Z3756,(R (R Z5165 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5744 u96 96) u109 109),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z7476 u52 52) u116 116),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,Z2965,(R Z4274 u86 86)⟩,⟨⟨(R u88 Z396 88),(R (R Z6663 u52 52) u116 116),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u110 (R u102 Z1955 102) 110),(R (R (R Z7824 u52 52) u104 104) u116 116),(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,(R u127 Z3249 127),(R Z4692 u126 126)⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z6980,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,Z2235,Z3577,(R (R (R Z5011 u76 76) u96 96) u126 126)⟩,⟨⟨(R Z1259 u26 26),Z7192,(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R u113 Z2632 113),Z3858,(R (R Z5347 u86 86) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5401 u86 86) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u90 Z1334 90),(R (R Z7262 u52 52) u116 116),(R u90 Z1334 90),(R u90 Z1334 90)⟩,Z2764,(R Z3946 u106 106)⟩,⟨⟨(R u1 Z201 1),(R Z5821 u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1788,Z7662,Z1788,Z1788⟩,(R u127 Z3057 127),(R Z4452 u109 109)⟩,⟨⟨Z512,(R (R Z6761 u52 52) u116 116),Z512,Z512⟩,Z2022,Z3352,(R Z4849 u96 96)⟩,⟨⟨(R u20 Z922 20),(R (R Z7034 u52 52) u116 116),(R u20 Z922 20),(R u20 Z922 20)⟩,(R u112 Z2285 112),Z3654,(R (R Z5049 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5614,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1393 u95 95),Z7333,(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R u127 Z2846 127),(R (R Z4096 u76 76) u106 106)⟩,⟨⟨(R Z273 u38 38),(R (R Z5856 u109 109) u126 126),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1820,(R Z7741 u104 104),Z1820,Z1820⟩,Z3110,(R (R Z4552 u96 96) u126 126)⟩,⟨⟨Z589,(R (R Z6871 u52 52) u116 116),Z589,Z589⟩,Z2107,Z3439,(R (R (R Z4914 u76 76) u78 78) u106 106)⟩,⟨⟨Z1046,Z7128,Z1046,Z1046⟩,(R u113 Z2528 113),Z3715,(R (R Z5116 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5725 u96 96) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u94 (R u93 Z1480 93) 94),(R (R Z7431 u52 52) u116 116),(R u94 (R u93 Z1480 93) 94),(R u94 (R u93 Z1480 93) 94)⟩,(R u49 Z2921 49),(R Z4160 u78 78)⟩,⟨⟨(R u79 Z344 79),(R (R Z6223 u52 52) u116 116),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1867 u104 104) u116 116),Z7768,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R (R Z3201 u30 30) u46 46),(R Z4652 u106 106)⟩,⟨⟨(R u15 Z730 15),Z6917,(R u15 Z730 15),(R u15 Z730 15)⟩,(R Z2159 u46 46),Z3517,(R Z4981 u76 76)⟩,⟨⟨(R u88 Z1161 88),Z7158,(R u88 Z1161 88),(R u88 Z1161 88)⟩,(R u49 Z2549 49),Z3773,(R (R Z5175 u78 78) u106 106)⟩⟩,⟨⟨⟨Z159,(R Z5761 u106 106),Z159,Z159⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7486 u52 52) u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R Z2989 u26 26),(R Z4306 u86 86)⟩,⟨⟨(R u1 Z415 1),Z6683,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u110 (R u102 Z1959 102) 110),Z7835,(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,(R u127 Z3257 127),(R (R Z4706 u109 109) u126 126)⟩,⟨⟨(R u15 Z763 15),Z6995,(R u15 Z763 15),(R u15 Z763 15)⟩,(R Z2240 u111 111),Z3615,(R Z5018 u76 76)⟩,⟨⟨(R u90 Z1265 90),Z7197,(R u90 Z1265 90),(R u90 Z1265 90)⟩,(R u113 Z2636 113),Z3863,(R (R Z5363 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5416 u86 86) u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1364,(R (R (R Z7275 u52 52) u104 104) u116 116),Z1364,Z1364⟩,(R u102 Z2782 102),Z4012⟩,⟨⟨(R u65 Z226 65),(R (R Z5831 u109 109) u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1798,(R Z7671 u104 104),Z1798,Z1798⟩,Z3068,(R Z4522 u96 96)⟩,⟨⟨(R u79 Z550 79),(R (R Z6790 u52 52) u116 116),(R u79 Z550 79),(R u79 Z550 79)⟩,(R (R Z2028 u104 104) u111 111),Z3380,Z4865⟩,⟨⟨(R Z964 u84 84),(R (R Z7050 u52 52) u116 116),(R Z964 u84 84),(R Z964 u84 84)⟩,(R Z2319 u46 46),Z3668,(R (R Z5056 u76 76) u126 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5632 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1401,Z7356,Z1401,Z1401⟩,(R u127 Z2852 127),(R (R Z4104 u76 76) u109 109)⟩,⟨⟨Z300,Z5991,Z300,Z300⟩,⟨Z1829,(R Z7749 u104 104),Z1829,Z1829⟩,(R Z3119 u116 116),(R Z4564 u106 106)⟩,⟨⟨(R u15 Z622 15),(R (R Z6882 u52 52) u116 116),(R u15 Z622 15),(R u15 Z622 15)⟩,(R Z2133 u106 106),Z3456,(R (R (R Z4920 u76 76) u78 78) u126 126)⟩,⟨⟨Z1082,Z7132,Z1082,Z1082⟩,(R u113 Z2532 113),Z3721,(R (R (R Z5141 u78 78) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5732 u96 96) u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1491 93),(R Z7446 u104 104),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2946 113),(R Z4178 u78 78)⟩,⟨⟨Z368,Z6535,Z368,Z368⟩,⟨Z1885,(R (R Z7788 u52 52) u116 116),Z1885,Z1885⟩,(R u63 Z3234 63),(R Z4668 u106 106)⟩,⟨⟨(R u15 Z737 15),(R Z6939 u104 104),(R u15 Z737 15),(R u15 Z737 15)⟩,Z2212,Z3536,(R Z4989 u76 76)⟩,⟨⟨(R Z1181 u95 95),(R (R Z7164 u52 52) u116 116),(R Z1181 u95 95),(R Z1181 u95 95)⟩,(R u113 Z2573 113),Z3826,(R (R Z5185 u78 78) u109 109)⟩⟩,⟨⟨⟨Z174,(R Z5772 u106 106),Z174,Z174⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7590 u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R Z3012 u106 106) u126 126),(R Z4328 u96 96)⟩,⟨⟨(R u65 Z441 65),Z6716,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u102 Z1969 102),(R (R Z7846 u52 52) u116 116),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u63 Z3268 63),(R Z4728 u126 126)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z7000,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,Z2245,Z3619,(R (R Z5031 u76 76) u109 109)⟩,⟨⟨(R u90 Z1316 90),Z7229,(R u90 Z1316 90),(R u90 Z1316 90)⟩,(R u49 Z2719 49),Z3873,(R (R (R Z5368 u86 86) u96 96) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5601 u96 96) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1376,(R (R Z7280 u52 52) u116 116),Z1376,Z1376⟩,(R u63 Z2814 63),(R (R Z4052 u76 76) u78 78)⟩,⟨⟨(R u65 Z238 65),(R (R Z5842 u106 106) u126 126),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1809,(R (R Z7679 u52 52) u116 116),Z1809,Z1809⟩,Z3094,(R Z4532 u96 96)⟩,⟨⟨(R u79 Z557 79),(R (R Z6826 u52 52) u116 116),(R u79 Z557 79),(R u79 Z557 79)⟩,Z2040,Z3397,(R Z4889 u109 109)⟩,⟨⟨(R u20 Z972 20),Z7067,(R u20 Z972 20),(R u20 Z972 20)⟩,(R u112 (R u110 Z2492 110) 112),Z3686,(R (R Z5078 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5644 u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z1411 20),(R (R (R Z7380 u52 52) u104 104) u116 116),(R u20 Z1411 20),(R u20 Z1411 20)⟩,(R (R Z2882 u24 24) u52 52),(R (R Z4125 u78 78) u86 86)⟩,⟨⟨(R u15 Z320 15),(R (R Z6019 u52 52) u116 116),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1842 u52 52),(R (R Z7756 u52 52) u116 116),(R Z1842 u52 52),(R Z1842 u52 52)⟩,(R Z3123 u116 116),Z4584⟩,⟨⟨(R Z693 u46 46),(R (R Z6898 u52 52) u116 116),(R Z693 u46 46),(R Z693 u46 46)⟩,Z2140,Z3465,(R (R Z4944 u76 76) u86 86)⟩,⟨⟨(R (R Z1097 u24 24) u30 30),Z7139,(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,(R u113 Z2536 113),Z3735,(R (R Z5150 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5737 u96 96) u106 106) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z7459,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u113 Z2955 113),(R Z4254 u86 86)⟩,⟨⟨(R u88 Z385 88),(R (R Z6591 u52 52) u116 116),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1897,(R Z7802 u104 104),Z1897,Z1897⟩,(R u63 Z3241 63),(R Z4676 u109 109)⟩,⟨⟨(R u79 Z744 79),(R (R Z6968 u52 52) u116 116),(R u79 Z744 79),(R u79 Z744 79)⟩,Z2223,Z3560,(R (R Z5006 u76 76) u96 96)⟩,⟨⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z7171 u52 52) u116 116),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,(R u113 Z2577 113),Z3832,(R (R Z5341 u86 86) u96 96)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5780 u109 109),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1735 u38 38),(R (R (R Z7615 u52 52) u104 104) u116 116),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u63 Z3024 63),(R Z4366 u126 126)⟩,⟨⟨(R u65 Z450 65),Z6738,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1978,(R u127 Z3295 127),(R (R Z4740 u76 76) u96 96)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R (R Z7019 u52 52) u104 104) u116 116),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,Z2252,Z3635,(R (R (R Z5037 u76 76) u106 106) u109 109)⟩,⟨⟨(R u94 (R u90 Z1326 90) 94),Z7233,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,(R u113 Z2733 113),Z3878,(R Z5374 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5390 u86 86) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R (R Z7254 u52 52) u116 116),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,Z2753,Z3883⟩,⟨⟨(R u1 Z195 1),(R Z5788 u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1765,Z7651,Z1765,Z1765⟩,(R u127 Z3050 127),Z4440⟩,⟨⟨Z472,Z6749,Z472,Z472⟩,Z2015,Z3320,(R Z4758 u78 78)⟩,⟨⟨(R Z889 u26 26),(R (R Z7028 u52 52) u116 116),(R Z889 u26 26),(R Z889 u26 26)⟩,(R u112 Z2273 112),Z3644,(R Z5044 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5610 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1389 u95 95),(R (R Z7290 u52 52) u116 116),(R Z1389 u95 95),(R Z1389 u95 95)⟩,(R u127 Z2837 127),(R (R Z4080 u76 76) u96 96)⟩,⟨⟨(R Z269 u38 38),(R (R Z5852 u106 106) u126 126),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1817,(R Z7734 u104 104),Z1817,Z1817⟩,Z3101,(R Z4546 u96 96)⟩,⟨⟨Z586,Z6861,Z586,Z586⟩,Z2083,Z3434,(R (R Z4908 u76 76) u78 78)⟩,⟨⟨(R (R (R u20 Z996 20) u24 24) u52 52),(R (R Z7115 u52 52) u116 116),(R (R (R u20 Z996 20) u24 24) u52 52),(R (R (R u20 Z996 20) u24 24) u52 52)⟩,(R u113 Z2525 113),Z3703,(R (R Z5085 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5714 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z7424,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,(R (R Z2906 u104 104) u116 116),(R (R Z4146 u78 78) u96 96)⟩,⟨⟨(R u79 Z340 79),(R (R Z6159 u52 52) u116 116),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1859,Z7762,Z1859,Z1859⟩,Z3182,(R Z4632 u109 109)⟩,⟨⟨(R u15 Z726 15),(R Z6910 u104 104),(R u15 Z726 15),(R u15 Z726 15)⟩,Z2151,Z3495,(R (R Z4950 u76 76) u86 86)⟩,⟨⟨(R u88 Z1156 88),(R Z7153 u104 104),(R u88 Z1156 88),(R u88 Z1156 88)⟩,Z2541,Z3763,(R (R Z5167 u78 78) u109 109)⟩⟩,⟨⟨⟨Z139,(R (R Z5745 u96 96) u109 109),Z139,Z139⟩,⟨Z1659,Z7478,Z1659,Z1659⟩,Z2966,(R Z4276 u86 86)⟩,⟨⟨(R Z401 u104 104),Z6667,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u102 Z1956 102),(R Z7826 u104 104),(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u127 Z3250 127),(R Z4698 u109 109)⟩,⟨⟨(R u15 Z759 15),Z6981,(R u15 Z759 15),(R u15 Z759 15)⟩,(R Z2236 u111 111),Z3578,(R (R Z5014 u76 76) u106 106)⟩,⟨⟨(R (R Z1260 u26 26) u29 29),Z7193,(R (R Z1260 u26 26) u29 29),(R (R Z1260 u26 26) u29 29)⟩,(R u113 Z2633 113),Z3859,(R Z5349 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5405 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u90 Z1338 90),Z7263,(R u90 Z1338 90),(R u90 Z1338 90)⟩,Z2766,(R Z3980 u78 78)⟩,⟨⟨(R u1 Z213 1),(R (R Z5822 u106 106) u126 126),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1789,(R (R Z7664 u52 52) u116 116),Z1789,Z1789⟩,(R u127 Z3061 127),(R Z4468 u126 126)⟩,⟨⟨(R u15 Z518 15),Z6762,(R u15 Z518 15),(R u15 Z518 15)⟩,(R (R Z2024 u104 104) u111 111),Z3372,(R (R Z4854 u96 96) u109 109)⟩,⟨⟨Z960,(R (R Z7035 u52 52) u116 116),Z960,Z960⟩,(R (R Z2292 u76 76) u106 106),Z3661,(R (R (R Z5050 u76 76) u109 109) u126 126)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5615,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1394,Z7338,Z1394,Z1394⟩,(R u127 Z2847 127),(R Z4098 u76 76)⟩,⟨⟨(R u102 Z277 102),(R Z5866 u109 109),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1822,Z7742,Z1822,Z1822⟩,Z3113,Z4560⟩,⟨⟨Z590,Z6873,Z590,Z590⟩,Z2109,Z3451,(R (R (R Z4916 u76 76) u78 78) u109 109)⟩,⟨⟨(R Z1048 u29 29),Z7129,(R Z1048 u29 29),(R Z1048 u29 29)⟩,(R u113 Z2529 113),Z3716,(R Z5124 u78 78)⟩⟩,⟨⟨⟨Z87,(R Z5726 u96 96),Z87,Z87⟩,⟨(R u94 (R u93 Z1481 93) 94),Z7432,(R u94 (R u93 Z1481 93) 94),(R u94 (R u93 Z1481 93) 94)⟩,(R u49 Z2932 49),(R (R Z4164 u78 78) u106 106)⟩,⟨⟨(R u79 Z346 79),(R (R Z6339 u52 52) u116 116),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R (R Z7779 u52 52) u104 104) u116 116),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,(R (R Z3202 u30 30) u46 46),(R (R Z4654 u106 106) u109 109)⟩,⟨⟨(R u15 Z731 15),(R (R Z6929 u52 52) u116 116),(R u15 Z731 15),(R u15 Z731 15)⟩,Z2189,Z3528,(R (R Z4984 u76 76) u106 106)⟩,⟨⟨(R u88 Z1162 88),(R (R Z7160 u52 52) u116 116),(R u88 Z1162 88),(R u88 Z1162 88)⟩,(R u49 Z2550 49),Z3774,(R (R Z5176 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z5768 u106 106),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7571 u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z2990 u26 26),(R Z4308 u86 86)⟩,⟨⟨(R u1 Z426 1),(R (R Z6703 u52 52) u116 116),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u102 Z1960 102),Z7836,(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R u127 (R (R Z3263 u95 95) u111 111) 127),(R (R Z4708 u109 109) u126 126)⟩,⟨⟨(R u15 Z764 15),Z6996,(R u15 Z764 15),(R u15 Z764 15)⟩,(R Z2241 u111 111),Z3616,(R Z5019 u76 76)⟩,⟨⟨(R u93 (R u90 Z1267 90) 93),(R (R Z7199 u52 52) u116 116),(R u93 (R u90 Z1267 90) 93),(R u93 (R u90 Z1267 90) 93)⟩,(R Z2645 u116 116),Z3864,(R (R Z5365 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5457 u96 96) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1366,(R Z7276 u104 104),Z1366,Z1366⟩,(R u102 Z2791 102),(R Z4024 u106 106)⟩,⟨⟨(R u65 Z227 65),(R (R Z5838 u106 106) u109 109),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1799,(R Z7672 u104 104),Z1799,Z1799⟩,Z3071,(R Z4524 u96 96)⟩,⟨⟨(R u79 Z551 79),Z6791,(R u79 Z551 79),(R u79 Z551 79)⟩,(R Z2029 u111 111),Z3392,(R Z4867 u126 126)⟩,⟨⟨(R Z965 u84 84),Z7058,(R Z965 u84 84),(R Z965 u84 84)⟩,(R u63 (R u15 Z2417 15) 63),Z3680,(R (R Z5073 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5635 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z1402 20),(R (R Z7359 u52 52) u116 116),(R u20 Z1402 20),(R u20 Z1402 20)⟩,Z2859,(R Z4116 u76 76)⟩,⟨⟨(R u15 Z308 15),Z5995,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1831,(R (R (R Z7751 u52 52) u104 104) u116 116),Z1831,Z1831⟩,Z3120,Z4568⟩,⟨⟨(R u93 (R u79 Z656 79) 93),Z6889,(R u93 (R u79 Z656 79) 93),(R u93 (R u79 Z656 79) 93)⟩,(R (R Z2134 u106 106) u109 109),Z3458,(R (R Z4939 u76 76) u86 86)⟩,⟨⟨Z1083,(R (R Z7134 u52 52) u116 116),Z1083,Z1083⟩,(R u113 Z2533 113),Z3722,(R (R Z5145 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5733 u96 96) u106 106) u109 109),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u93 Z1499 93) u95 95),(R (R Z7450 u52 52) u116 116),(R (R u93 Z1499 93) u95 95),(R (R u93 Z1499 93) u95 95)⟩,(R u113 Z2947 113),(R Z4184 u78 78)⟩,⟨⟨Z375,Z6551,Z375,Z375⟩,⟨(R Z1892 u38 38),(R (R Z7794 u52 52) u116 116),(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u63 Z3235 63),(R (R Z4670 u106 106) u126 126)⟩,⟨⟨(R u15 Z741 15),Z6941,(R u15 Z741 15),(R u15 Z741 15)⟩,Z2214,Z3540,(R (R Z4990 u76 76) u126 126)⟩,⟨⟨(R u88 Z1218 88),Z7165,(R u88 Z1218 88),(R u88 Z1218 88)⟩,(R u113 Z2574 113),Z3828,(R (R Z5316 u86 86) u96 96)⟩⟩,⟨⟨⟨Z180,(R (R Z5773 u106 106) u126 126),Z180,Z180⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7594 u52 52) u116 116),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z3018,(R Z4342 u106 106)⟩,⟨⟨(R u65 Z446 65),Z6719,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u110 (R u102 Z1970 102) 110),(R (R Z7847 u52 52) u116 116),(R u110 (R u102 Z1970 102) 110),(R u110 (R u102 Z1970 102) 110)⟩,(R u63 Z3269 63),(R Z4732 u126 126)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z7006 u52 52) u116 116),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z2246,Z3620,(R Z5033 u76 76)⟩,⟨⟨(R u94 (R u90 Z1319 90) 94),Z7230,(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,(R u113 Z2727 113),Z3874,(R (R Z5370 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5603 u96 96) u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1377,Z7282,Z1377,Z1377⟩,(R u63 Z2815 63),(R (R Z4058 u76 76) u86 86)⟩,⟨⟨(R u65 Z239 65),(R (R Z5844 u106 106) u109 109),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1812,Z7680,Z1812,Z1812⟩,(R Z3095 u52 52),(R (R Z4534 u96 96) u109 109)⟩,⟨⟨(R Z562 u76 76),Z6842,(R Z562 u76 76),(R Z562 u76 76)⟩,Z2049,Z3399,(R Z4895 u109 109)⟩,⟨⟨(R u20 Z973 20),Z7070,(R u20 Z973 20),(R u20 Z973 20)⟩,(R u112 (R u110 Z2493 110) 112),Z3690,(R (R Z5080 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5650,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z1412 20),Z7387,(R u20 Z1412 20),(R u20 Z1412 20)⟩,(R (R Z2884 u24 24) u52 52),(R (R Z4126 u78 78) u86 86)⟩,⟨⟨(R u79 Z328 79),(R Z6075 u104 104),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1843 u52 52),Z7757,(R Z1843 u52 52),(R Z1843 u52 52)⟩,Z3124,(R Z4586 u126 126)⟩,⟨⟨(R (R Z694 u30 30) u46 46),Z6900,(R (R Z694 u30 30) u46 46),(R (R Z694 u30 30) u46 46)⟩,Z2144,Z3467,(R (R (R Z4945 u76 76) u86 86) u106 106)⟩,⟨⟨(R (R Z1102 u24 24) u30 30),Z7144,(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,(R u113 Z2537 113),Z3738,(R (R Z5152 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5738 u96 96) u109 109),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z7465 u52 52) u116 116),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,(R u113 Z2956 113),(R Z4262 u86 86)⟩,⟨⟨Z390,(R (R Z6619 u52 52) u116 116),Z390,Z390⟩,⟨(R u102 Z1900 102),Z7807,(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u63 Z3242 63),Z4686⟩,⟨⟨(R u79 Z747 79),Z6972,(R u79 Z747 79),(R u79 Z747 79)⟩,Z2224,Z3561,(R (R (R Z5007 u76 76) u96 96) u109 109)⟩,⟨⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),Z7176,(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,(R Z2593 u116 116),Z3847,(R Z5342 u86 86)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z5781 u109 109),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1736,Z7625,Z1736,Z1736⟩,(R u63 Z3025 63),(R Z4368 u126 126)⟩,⟨⟨(R u65 Z452 65),(R Z6741 u104 104),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1981,(R u127 (R u112 Z3296 112) 127),(R (R Z4744 u76 76) u106 106)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z7020 u104 104),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,Z2256,Z3637,(R (R Z5039 u76 76) u106 106)⟩,⟨⟨(R u94 (R u90 Z1327 90) 94),(R (R Z7235 u52 52) u116 116),(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,(R u113 Z2738 113),Z3879,(R (R Z5375 u86 86) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5397 u86 86) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u94 (R u90 Z1332 90) 94),Z7255,(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,Z2755,Z3885⟩,⟨⟨(R u1 Z199 1),(R Z5817 u106 106),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1770,Z7655,Z1770,Z1770⟩,(R u127 Z3051 127),(R Z4444 u106 106)⟩,⟨⟨(R Z483 u26 26),Z6752,(R Z483 u26 26),(R Z483 u26 26)⟩,Z2016,Z3324,(R (R Z4763 u78 78) u109 109)⟩,⟨⟨(R (R Z913 u84 84) u86 86),Z7029,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,(R u112 Z2274 112),Z3645,(R Z5045 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5611,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1390 u95 95),(R (R Z7291 u52 52) u116 116),(R Z1390 u95 95),(R Z1390 u95 95)⟩,(R u127 Z2840 127),(R Z4084 u76 76)⟩,⟨⟨(R Z270 u38 38),(R Z5854 u109 109),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1818,(R (R Z7738 u52 52) u116 116),Z1818,Z1818⟩,Z3107,(R Z4548 u96 96)⟩,⟨⟨Z587,(R (R (R Z6866 u52 52) u104 104) u116 116),Z587,Z587⟩,Z2084,Z3436,(R (R (R Z4910 u76 76) u78 78) u96 96)⟩,⟨⟨Z1023,Z7116,Z1023,Z1023⟩,(R u113 Z2526 113),Z3704,(R (R Z5086 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5715 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u94 (R u93 Z1478 93) 94),(R Z7427 u104 104),(R u94 (R u93 Z1478 93) 94),(R u94 (R u93 Z1478 93) 94)⟩,Z2912,(R (R Z4148 u78 78) u96 96)⟩,⟨⟨(R u79 Z341 79),Z6163,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z7766 u52 52) u116 116),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,(R Z3198 u46 46),Z4644⟩,⟨⟨(R u15 Z727 15),Z6912,(R u15 Z727 15),(R u15 Z727 15)⟩,Z2152,Z3496,(R (R (R Z4951 u76 76) u86 86) u126 126)⟩,⟨⟨(R u88 Z1158 88),(R (R (R Z7155 u52 52) u104 104) u116 116),(R u88 Z1158 88),(R u88 Z1158 88)⟩,(R u49 Z2547 49),Z3765,(R (R Z5172 u78 78) u106 106)⟩⟩,⟨⟨⟨Z141,(R Z5750 u96 96),Z141,Z141⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7480 u52 52) u116 116),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2976,(R Z4290 u86 86)⟩,⟨⟨Z406,Z6669,Z406,Z406⟩,⟨(R u102 Z1957 102),(R (R (R Z7830 u52 52) u104 104) u116 116),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u127 Z3253 127),(R Z4702 u109 109)⟩,⟨⟨(R u15 Z760 15),Z6992,(R u15 Z760 15),(R u15 Z760 15)⟩,(R Z2237 u111 111),Z3613,(R Z5015 u76 76)⟩,⟨⟨(R u93 (R u90 Z1262 90) 93),(R Z7195 u104 104),(R u93 (R u90 Z1262 90) 93),(R u93 (R u90 Z1262 90) 93)⟩,(R u113 Z2634 113),Z3860,(R Z5350 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5410 u86 86) u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1341,(R (R Z7269 u52 52) u116 116),Z1341,Z1341⟩,Z2768,(R Z4008 u96 96)⟩,⟨⟨(R u65 Z221 65),(R Z5823 u109 109),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1796,(R Z7668 u104 104),Z1796,Z1796⟩,(R u127 Z3062 127),(R Z4514 u96 96)⟩,⟨⟨(R u15 Z519 15),(R (R Z6776 u52 52) u116 116),(R u15 Z519 15),(R u15 Z519 15)⟩,(R (R Z2025 u104 104) u111 111),Z3375,(R Z4861 u106 106)⟩,⟨⟨Z961,Z7041,Z961,Z961⟩,(R Z2316 u46 46),Z3663,(R Z5054 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5616 u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z1399 20),(R (R Z7340 u52 52) u116 116),(R u20 Z1399 20),(R u20 Z1399 20)⟩,(R u127 Z2849 127),(R Z4100 u76 76)⟩,⟨⟨(R u102 Z286 102),(R (R Z5867 u109 109) u126 126),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1823,Z7747,Z1823,Z1823⟩,Z3116,(R Z4561 u106 106)⟩,⟨⟨Z591,(R (R Z6875 u52 52) u116 116),Z591,Z591⟩,(R (R Z2130 u106 106) u109 109),Z3452,(R (R Z4918 u76 76) u78 78)⟩,⟨⟨(R u93 Z1063 93),(R Z7130 u104 104),(R u93 Z1063 93),(R u93 Z1063 93)⟩,(R u113 Z2530 113),Z3718,(R (R Z5126 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5727 u96 96) u109 109),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u94 (R u93 Z1482 93) 94),Z7433,(R u94 (R u93 Z1482 93) 94),(R u94 (R u93 Z1482 93) 94)⟩,(R u113 Z2940 113),(R Z4168 u78 78)⟩,⟨⟨Z353,(R (R Z6439 u52 52) u116 116),Z353,Z353⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z7781 u104 104),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,(R u63 Z3232 63),(R (R Z4656 u106 106) u109 109)⟩,⟨⟨(R u15 Z733 15),Z6936,(R u15 Z733 15),(R u15 Z733 15)⟩,Z2191,Z3531,(R (R Z4986 u76 76) u109 109)⟩,⟨⟨Z1167,Z7161,Z1167,Z1167⟩,(R u49 Z2551 49),Z3813,(R (R (R Z5177 u78 78) u106 106) u126 126)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z5769 u106 106) u109 109),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7575 u52 52) u116 116),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u90 Z2995 90),(R (R Z4310 u86 86) u126 126)⟩,⟨⟨(R u65 Z434 65),(R (R Z6707 u52 52) u116 116),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u110 (R u102 Z1967 102) 110),(R (R Z7841 u52 52) u116 116),(R u110 (R u102 Z1967 102) 110),(R u110 (R u102 Z1967 102) 110)⟩,(R u63 Z3265 63),Z4724⟩,⟨⟨(R u15 Z766 15),(R (R Z6998 u52 52) u116 116),(R u15 Z766 15),(R u15 Z766 15)⟩,Z2242,Z3617,(R (R Z5020 u76 76) u126 126)⟩,⟨⟨(R u93 Z1280 93),(R Z7220 u104 104),(R u93 Z1280 93),(R u93 Z1280 93)⟩,(R u49 Z2706 49),Z3866,(R (R (R Z5366 u86 86) u96 96) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5491 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1369,(R Z7277 u104 104),Z1369,Z1369⟩,(R (R Z2801 u86 86) u126 126),(R Z4048 u126 126)⟩,⟨⟨(R u65 Z232 65),(R Z5840 u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1800,(R (R Z7675 u52 52) u116 116),Z1800,Z1800⟩,(R Z3092 u52 52),(R (R Z4528 u96 96) u106 106)⟩,⟨⟨(R u79 Z555 79),(R (R Z6815 u52 52) u116 116),(R u79 Z555 79),(R u79 Z555 79)⟩,Z2036,Z3394,(R Z4878 u109 109)⟩,⟨⟨(R Z966 u84 84),Z7062,(R Z966 u84 84),(R Z966 u84 84)⟩,(R u63 (R u15 Z2420 15) 63),Z3683,(R (R Z5075 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5637 u106 106) u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z1403 20),Z7361,(R u20 Z1403 20),(R u20 Z1403 20)⟩,Z2862,(R (R Z4118 u76 76) u126 126)⟩,⟨⟨(R u15 Z309 15),Z6007,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1833,(R Z7753 u104 104),Z1833,Z1833⟩,(R Z3121 u116 116),(R Z4570 u109 109)⟩,⟨⟨(R u93 (R u79 Z658 79) 93),Z6891,(R u93 (R u79 Z658 79) 93),(R u93 (R u79 Z658 79) 93)⟩,Z2138,Z3460,(R (R (R Z4941 u76 76) u86 86) u96 96)⟩,⟨⟨Z1086,Z7135,Z1086,Z1086⟩,(R u113 Z2534 113),Z3724,(R (R Z5146 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5735 u96 96) u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z7451,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u113 Z2952 113),(R (R Z4186 u78 78) u126 126)⟩,⟨⟨(R Z378 u24 24),(R (R Z6559 u52 52) u116 116),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R Z1893 u38 38),(R (R Z7795 u52 52) u116 116),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u63 Z3238 63),(R (R Z4672 u106 106) u126 126)⟩,⟨⟨(R u79 Z742 79),(R (R Z6943 u52 52) u116 116),(R u79 Z742 79),(R u79 Z742 79)⟩,Z2217,Z3553,(R (R Z5002 u76 76) u96 96)⟩,⟨⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),Z7166,(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,(R u113 Z2575 113),Z3829,(R Z5317 u86 86)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z5774 u109 109),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1712,(R (R Z7602 u52 52) u116 116),Z1712,Z1712⟩,(R u63 Z3019 63),(R Z4344 u106 106)⟩,⟨⟨(R u65 Z447 65),(R (R Z6728 u52 52) u116 116),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R u102 Z1973 102) u104 104),Z7848,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,(R u63 Z3271 63),(R (R Z4733 u76 76) u78 78)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z7007,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2250,Z3632,(R (R Z5035 u76 76) u126 126)⟩,⟨⟨(R u94 (R u90 Z1321 90) 94),(R Z7231 u104 104),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,(R u113 Z2731 113),Z3875,(R (R Z5371 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5605 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1381,(R (R Z7284 u52 52) u116 116),Z1381,Z1381⟩,(R u63 Z2823 63),(R (R Z4060 u76 76) u86 86)⟩,⟨⟨Z244,(R (R Z5845 u106 106) u109 109),Z244,Z244⟩,⟨Z1813,(R (R Z7685 u52 52) u116 116),Z1813,Z1813⟩,(R Z3096 u52 52),(R (R Z4536 u96 96) u109 109)⟩,⟨⟨Z577,(R (R Z6845 u52 52) u116 116),Z577,Z577⟩,(R (R Z2052 u38 38) u48 48),Z3420,(R Z4896 u109 109)⟩,⟨⟨(R u20 Z978 20),(R (R Z7104 u52 52) u116 116),(R u20 Z978 20),(R u20 Z978 20)⟩,(R u112 (R (R Z2505 u104 104) u111 111) 112),Z3691,(R (R (R Z5081 u78 78) u86 86) u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5710 u96 96) u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1413,(R (R Z7389 u52 52) u116 116),Z1413,Z1413⟩,(R (R Z2885 u24 24) u52 52),(R (R Z4127 u78 78) u86 86)⟩,⟨⟨(R u79 Z331 79),(R (R Z6091 u52 52) u116 116),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1846,Z7758,Z1846,Z1846⟩,(R u63 Z3127 63),(R Z4624 u106 106)⟩,⟨⟨(R (R Z695 u30 30) u46 46),Z6905,(R (R Z695 u30 30) u46 46),(R (R Z695 u30 30) u46 46)⟩,Z2145,Z3488,(R (R Z4946 u76 76) u86 86)⟩,⟨⟨Z1129,Z7146,Z1129,Z1129⟩,(R u113 Z2538 113),Z3739,(R Z5154 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5740 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R (R Z7471 u52 52) u104 104) u116 116),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,(R u113 Z2958 113),(R (R Z4270 u86 86) u96 96)⟩,⟨⟨(R u88 Z391 88),(R (R (R Z6643 u52 52) u104 104) u116 116),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u102 Z1901 102),(R (R Z7815 u52 52) u116 116),(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R u63 Z3247 63),Z4688⟩,⟨⟨(R u79 Z748 79),(R Z6975 u104 104),(R u79 Z748 79),(R u79 Z748 79)⟩,Z2229,Z3572,(R (R Z5009 u76 76) u96 96)⟩,⟨⟨Z1235,(R (R Z7185 u52 52) u116 116),Z1235,Z1235⟩,Z2594,Z3848,(R (R Z5345 u86 86) u106 106)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z5782 u109 109) u126 126),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1737 u38 38),Z7646,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u63 Z3037 63),(R Z4426 u96 96)⟩,⟨⟨Z455,Z6742,Z455,Z455⟩,Z1989,(R u127 (R u112 Z3298 112) 127),(R (R Z4746 u76 76) u109 109)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z7022,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,Z2257,Z3639,(R (R Z5040 u76 76) u106 106)⟩,⟨⟨(R u90 Z1328 90),Z7236,(R u90 Z1328 90),(R u90 Z1328 90)⟩,(R u113 Z2739 113),Z3880,(R (R Z5377 u86 86) u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18634 ok18634)
