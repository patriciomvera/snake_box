import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s34928 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309861) (lf 9003056034351061729318) (lf 57349)) (node (lf 1035927981061849222) (lf 7526974222785304559632) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13356277897) (lf 1008926176989364300) (lf 13356277897) (lf 13356277897)) (node (lf 66528037642281) (lf 990866690986311688) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5033271307) (lf 3293523) (lf 8560172056890246201400) (lf 5033271307)) (node (lf 102816619602099) (lf 837755298235498524) (lf 102816619602099) (lf 102816619602099)) (node (lf 131405532717255) (lf 74773166129160) (lf 131405532717255) (lf 131405532717255)) (node (lf 7852679219) (lf 1098959680723648524) (lf 7852679219) (lf 7852679219))) (node (node (lf 12147925139) (lf 3506557) (lf 1044942872669454404) (lf 12147925139)) (node (lf 35737953558581) (lf 15033073704) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108007568553951430) (lf 122605479329812) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141303956283577) (lf 1098989367538040844) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 990895282651873428) (lf 1135014320561684532) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 103916399665309) (lf 1008918478931460150) (lf 103916399665309) (lf 103916399665309)) (node (lf 778327) (lf 1004418178778546244) (lf 778327) (lf 778327)) (node (lf 2023663) (lf 8560199058696801173524) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1597575) (lf 3424567) (lf 990885382684540970) (lf 1597575)) (node (lf 129205167055019) (lf 9150395787665754980368) (lf 129205167055019) (lf 129205167055019)) (node (lf 113813212455051) (lf 9150548944137946316878) (lf 113813212455051) (lf 113813212455051)) (node (lf 7315742795) (lf 9002758780282980319240) (lf 7315742795) (lf 7315742795))) (node (node (lf 1171471) (lf 3539291) (lf 1044936275599753272) (lf 1171471)) (node (lf 4094074931) (lf 8043708243428550230044) (lf 4094074931) (lf 4094074931)) (node (lf 1513271052884099088) (lf 1099000913752653832) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 66528305913909) (lf 990885382684229644) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12282159239) (lf 107212853018652) (lf 909835983628353606) (lf 12282159239)) (node (lf 136902151184567) (lf 927837186387722286) (lf 136902151184567) (lf 136902151184567)) (node (lf 104576584825608357357961242) (lf 91265841168422) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599019) (lf 1044956066809085964) (lf 16980599019) (lf 16980599019))) (node (node (lf 1564833) (lf 878307492936286266) (lf 1564833) (lf 1564833)) (node (lf 516143) (lf 123157785247802) (lf 516143) (lf 516143)) (node (lf 13060808272824844976194) (lf 1099000917913403462) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 17249050849) (lf 9003056024455457079316) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4630683653) (lf 3506497) (lf 828760195219259442) (lf 4630683653)) (node (lf 7315365901) (lf 981863889644453904) (lf 7315365901) (lf 7315365901)) (node (lf 59928820162635) (lf 1135024762163740756) (lf 59928820162635) (lf 59928820162635)) (node (lf 1957999) (lf 882780299661443080) (lf 1957999) (lf 1957999))) (node (node (lf 44531361882121) (lf 3309929) (lf 891816087560699964) (lf 44531361882121)) (node (lf 134702859460787) (lf 1117015863360159772) (lf 134702859460787) (lf 134702859460787)) (node (lf 1089988771729391762) (lf 6375997452) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1135043461982863540) (lf 101160438923276) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1269787) (lf 1134996726765027356) (lf 990902975944425546) (lf 1269787)) (node (lf 138001394393243) (lf 7527136372163099492404) (lf 138001394393243) (lf 138001394393243)) (node (lf 1810525) (lf 1004406082942500914) (lf 1810525) (lf 1810525)) (node (lf 114852565098911132447113276) (lf 7231925398996240449556) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1319069) (lf 1135014321366990912) (lf 1319069) (lf 1319069)) (node (lf 9445602264933595545760) (lf 1008919579114192960) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7315726437) (lf 14966161488) (lf 7315726437) (lf 7315726437)) (node (lf 3326211) (lf 9002839861568947552294) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355835527) (lf 3195211) (lf 1098976173398556722) (lf 13355835527)) (node (lf 16174669969) (lf 810733698323644444) (lf 16174669969) (lf 16174669969)) (node (lf 59928551661581) (lf 1135030265761988694) (lf 59928551661581) (lf 59928551661581)) (node (lf 1974385) (lf 9003056017858387312648) (lf 1974385) (lf 1974385))) (node (node (lf 12013707411) (lf 3309941) (lf 103361341489212) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 1135009369000722472) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327403610181) (lf 801722103908155412) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577650871) (lf 1098981670956531724) (lf 16577650871) (lf 16577650871))) (node (node (lf 51129237020685) (lf 837765199141748782) (lf 115455969394770) (lf 51129237020685)) (node (lf 4094124061) (lf 1116991671688134708) (lf 4094124061) (lf 4094124061)) (node (lf 123709890977949) (lf 122607895412792) (lf 123709890977949) (lf 123709890977949)) (node (lf 1056863) (lf 846758099175309332) (lf 1056863) (lf 1056863))) (node (node (lf 827445) (lf 123159664943190) (lf 827445) (lf 827445)) (node (lf 13758931077) (lf 927853679062138956) (lf 13758931077) (lf 13758931077)) (node (lf 7047274535) (lf 1044956066809110620) (lf 7047274535) (lf 7047274535)) (node (lf 3277077) (lf 9002902911963730853926) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 90119) (lf 3309863) (lf 828755797172748330) (lf 90119)) (node (lf 7046766631) (lf 9297861653864642740240) (lf 7046766631) (lf 7046766631)) (node (lf 13289160840) (lf 1135030265090900044) (lf 13289160840) (lf 13289160840)) (node (lf 13282196222757368004648) (lf 7231790284410349322248) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 13624270987) (lf 3539287) (lf 891813888537444408) (lf 13624270987)) (node (lf 133603213615283) (lf 864776895999770652) (lf 133603213615283) (lf 133603213615283)) (node (lf 1071978770998051014) (lf 1004393985495842824) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16443662547) (lf 846767993437601804) (lf 16443662547) (lf 16443662547))) (node (node (lf 99516339626117) (lf 3408255) (lf 8117513256112264724548) (lf 99516339626117)) (node (lf 66524816023607) (lf 123159664312360) (lf 66524816023607) (lf 66524816023607)) (node (lf 9076798001593970114710) (lf 81371108990996) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445854497302812360888) (lf 127550328799244) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 270351) (lf 918841538581725238) (lf 270351) (lf 270351)) (node (lf 139101174472885) (lf 981884780365381686) (lf 139101174472885) (lf 139101174472885)) (node (lf 1827031) (lf 107759388057668) (lf 1827031) (lf 1827031)) (node (lf 1958079) (lf 1098959680724140052) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1335443) (lf 3309881) (lf 945849387484594218) (lf 1335443)) (node (lf 1053944579064422562) (lf 1008908580776525840) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 129207314800843) (lf 9150566958536455831630) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250187) (lf 7748434226463977652232) (lf 16846250187) (lf 16846250187))) (node (node (lf 9731956875) (lf 3514795) (lf 990893080339775544) (lf 9731956875)) (node (lf 4094107701) (lf 9298086840443081441308) (lf 4094107701) (lf 4094107701)) (node (lf 63228026216531) (lf 122606686879756) (lf 63228026216531) (lf 63228026216531)) (node (lf 112434528969722038816768052) (lf 828760191729549324) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12416376981) (lf 819744752848519196) (lf 1044943972181082182) (lf 12416376981)) (node (lf 16711622837) (lf 123156979941422) (lf 16711622837) (lf 16711622837)) (node (lf 121510733439131) (lf 1044957720237375526) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846315707) (lf 1099005860212703244) (lf 16846315707) (lf 16846315707))) (node (node (lf 1564827) (lf 1080966176089964602) (lf 1564827) (lf 1564827)) (node (lf 1564847) (lf 1008926175781404730) (lf 1564847) (lf 1564847)) (node (lf 1876163) (lf 111057050468426) (lf 1876163) (lf 1876163)) (node (lf 17249018049) (lf 8560054953404329705510) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13221666949) (lf 3195205) (lf 846774592386596914) (lf 13221666949)) (node (lf 11745452199) (lf 1134986279256752144) (lf 11745452199) (lf 11745452199)) (node (lf 42336231399437) (lf 1135026961187029076) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449927759) (lf 891787500258377736) (lf 7449927759) (lf 7449927759))) (node (node (lf 10035389081661512728584) (lf 3244397) (lf 103359999246396) (lf 10035389081661512728584)) (node (lf 134702591025301) (lf 864790088797028392) (lf 134702591025301) (lf 134702591025301)) (node (lf 48933972369477) (lf 6376062988) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023543) (lf 1044936275599491084) (lf 2023543) (lf 2023543))) (node (node (lf 10537361555) (lf 107214597963816) (lf 115454627168336) (lf 10537361555)) (node (lf 9224227824150620029098) (lf 9298023803242437673012) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725718605901) (lf 122607492530226) (lf 68725718605901) (lf 68725718605901)) (node (lf 139105067049149) (lf 801722103438393364) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1319057) (lf 123158993854540) (lf 1319057) (lf 1319057)) (node (lf 680003) (lf 981890277923520576) (lf 680003) (lf 680003)) (node (lf 7852630117) (lf 990907373118521426) (lf 7852630117) (lf 7852630117)) (node (lf 3227913) (lf 8117414160427787976742) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7305658333200028598407) (lf 3359055) (lf 9003056040948131495986) (lf 7305658333200028598407)) (node (lf 16107552912) (lf 85767544438812) (lf 16107552912) (lf 16107552912)) (node (lf 120960038027460) (lf 1080987070501879898) (lf 120960038027460) (lf 120960038027460)) (node (lf 70926084186217) (lf 801722100888010764) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 12013756563) (lf 3408249) (lf 9003002003250161090620) (lf 12013756563)) (node (lf 135802102669491) (lf 1135012667535654952) (lf 135802102669491) (lf 135802102669491)) (node (lf 51132995510293) (lf 846758100181942292) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528306077753) (lf 990899676335603724) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 85837127663781805736280076) (lf 1116988376039227438) (lf 1098993765584830546) (lf 85837127663781805736280076)) (node (lf 35738221977629) (lf 1008926175378751540) (lf 35738221977629) (lf 35738221977629)) (node (lf 139103322218701) (lf 1004411581171810364) (lf 139103322218701) (lf 139103322218701)) (node (lf 974943) (lf 9002857866071852417044) (lf 974943) (lf 974943))) (node (node (lf 30239321546759) (lf 1080983770423492698) (lf 30239321546759) (lf 30239321546759)) (node (lf 12027736550504854511682) (lf 9150512914241415659596) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16577798375) (lf 127550597431391) (lf 16577798375) (lf 16577798375)) (node (lf 3375389) (lf 945847186716491814) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1106053) (lf 3457327) (lf 8117414162626811232298) (lf 1106053)) (node (lf 7046897705) (lf 7084360451406527102992) (lf 7046897705) (lf 7046897705)) (node (lf 1663051) (lf 981897974504915022) (lf 1663051) (lf 1663051)) (node (lf 16175145191) (lf 6272640657369000624136) (lf 16175145191) (lf 16175145191))) (node (node (lf 909820593553129611) (lf 3277145) (lf 1044936275599687736) (lf 909820593553129611)) (node (lf 8929061901273753084066) (lf 918820091528314908) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8781650092016033906830) (lf 1004406080123928584) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315731) (lf 91266713174028) (lf 16846315731) (lf 16846315731))) (node (node (lf 5838921751) (lf 783715955024183312) (lf 1044942872669519940) (lf 5838921751)) (node (lf 66524279119913) (lf 136354475212840) (lf 66524279119913) (lf 66524279119913)) (node (lf 1549304248486510676) (lf 1004403883113906214) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 1153058410180968632) (lf 990907372917112844) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 778267) (lf 123157517459510) (lf 778267) (lf 778267)) (node (lf 1135012671898730676) (lf 1008926175512969270) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 123709958095008) (lf 122608834707526) (lf 123709958095008) (lf 123709958095008)) (node (lf 8658067577) (lf 945837292856688660) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 872488965) (lf 3440955) (lf 1098971775352111146) (lf 872488965)) (node (lf 352269) (lf 918813494458548240) (lf 352269) (lf 352269)) (node (lf 8634058124478226456770) (lf 1135030265225117774) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 68727060930667) (lf 828737104132898824) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11745222795) (lf 3309923) (lf 1098979471933669432) (lf 11745222795)) (node (lf 4094074901) (lf 1080949679992766492) (lf 4094074901) (lf 4094074901)) (node (lf 102158438002440724053245970) (lf 103360468844556) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 136905641320629) (lf 945853783786012684) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12416360585) (lf 864780749122306076) (lf 108858899628102) (lf 12416360585)) (node (lf 94905178124558541550665770) (lf 7084369478396991160372) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 120410684874907) (lf 1099000915765919782) (lf 120410684874907) (lf 120410684874907)) (node (lf 9298289549712696230074) (lf 747678907372978196) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1826967) (lf 918839888039215168) (lf 1826967) (lf 1826967)) (node (lf 96718788228421268288241696) (lf 918839882737614912) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892547) (lf 1044946171204460618) (lf 1892547) (lf 1892547)) (node (lf 3162371) (lf 801732000385220646) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764803079) (lf 3342661) (lf 882803389405626418) (lf 4764803079)) (node (lf 16040452263) (lf 9298122862643030704144) (lf 16040452263) (lf 16040452263)) (node (lf 51132727140421) (lf 1117024657037197396) (lf 51132727140421) (lf 51132727140421)) (node (lf 16175194319) (lf 74774039101448) (lf 16175194319) (lf 16175194319))) (node (node (lf 1543675923) (lf 3408241) (lf 1098981670956695612) (lf 1543675923)) (node (lf 9002857885867424759956) (lf 1116991671687872552) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327672045651) (lf 127550328922124) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130803) (lf 891816085010481164) (lf 16712130803) (lf 16712130803))) (node (node (lf 12550627475) (lf 119857706909736) (lf 127550328864848) (lf 12550627475)) (node (lf 1548349) (lf 9298077846437966217268) (lf 1548349) (lf 1548349)) (node (lf 51132995575837) (lf 97863783407666) (lf 51132995575837) (lf 51132995575837)) (node (lf 139104664395965) (lf 6936804515414115024916) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 15101075617) (lf 1135019269370642508) (lf 15101075617) (lf 15101075617)) (node (lf 1728707) (lf 1135012667535818816) (lf 1728707) (lf 1728707)) (node (lf 958565) (lf 122609640243282) (lf 958565) (lf 958565)) (node (lf 3326221) (lf 882796791798988838) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1188959098322862084) (lf 3244369) (lf 8117414170323392626744) (lf 1188959098322862084)) (node (lf 1466419) (lf 6862999529118679597084) (lf 1466419) (lf 1466419)) (node (lf 14765629636) (lf 1135039062526099568) (lf 14765629636) (lf 14765629636)) (node (lf 13577380161132323242064) (lf 891794094777597964) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1220629) (lf 3506553) (lf 891820484265033796) (lf 1220629)) (node (lf 135801968418983) (lf 1080976068271767592) (lf 135801968418983) (lf 135801968418983)) (node (lf 48934106587207) (lf 891794096455729172) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445950943320) (lf 108857020432396) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 103914654638229) (lf 837768497676632116) (lf 127550597431384) (lf 103914654638229)) (node (lf 68723839311901) (lf 1135030263480287284) (lf 68723839311901) (lf 68723839311901)) (node (lf 1135030266232520908) (lf 990895278490615868) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 2105591) (lf 8117450179329202356244) (lf 2105591) (lf 2105591))) (node (node (lf 10847144912192706764806) (lf 136354475827320) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 14430101703) (lf 123158993207372) (lf 14430101703) (lf 14430101703)) (node (lf 16040911015) (lf 666607512983797768) (lf 16040911015) (lf 16040911015)) (node (lf 3490077) (lf 91266713518118) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597573) (lf 3309875) (lf 882798992701292586) (lf 1597573)) (node (lf 3959808043) (lf 7896017190651223769104) (lf 3959808043) (lf 3959808043)) (node (lf 99740291179273090748661770) (lf 1135020364117213262) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16712016101) (lf 747672310840082440) (lf 16712016101) (lf 16712016101))) (node (node (lf 42333143965709) (lf 3391835) (lf 8117513249515194957880) (lf 42333143965709)) (node (lf 1482805) (lf 9150503880653881835548) (lf 1482805) (lf 1482805)) (node (lf 62127843418129) (lf 74773166751752) (lf 62127843418129) (lf 62127843418129)) (node (lf 2007157) (lf 882798990016725004) (lf 2007157) (lf 2007157))) (node (node (lf 1499287) (lf 918841536031588368) (lf 9003002007648207601732) (lf 1499287)) (node (lf 106115288719541) (lf 1008905284254859310) (lf 106115288719541) (lf 106115288719541)) (node (lf 1794139) (lf 1004411579695415334) (lf 1794139) (lf 1794139)) (node (lf 8389615707) (lf 120952453791756) (lf 8389615707) (lf 8389615707))) (node (node (lf 86441664369572614215221262) (lf 1116992774085738550) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1135012671898681500) (lf 1008911882130030650) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 843877) (lf 990900776048754758) (lf 843877) (lf 843877)) (node (lf 8658034753) (lf 81371108933652) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1409392645) (lf 3375425) (lf 9003056036550084984874) (lf 1409392645)) (node (lf 7315218445) (lf 927820693713305616) (lf 7315218445) (lf 7315218445)) (node (lf 8634058124478159274122) (lf 981902372551442516) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8389533805) (lf 846751502105542664) (lf 8389533805) (lf 8389533805))) (node (node (lf 13892968591) (lf 3178857) (lf 882808888305942588) (lf 13892968591)) (node (lf 103916265447603) (lf 1008923974744850460) (lf 103916265447603) (lf 103916265447603)) (node (lf 133605092909203) (lf 108858027065356) (lf 133605092909203) (lf 133605092909203)) (node (lf 136905641205941) (lf 846777889042399244) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 101165808402580) (lf 123156242333724) (lf 1044946171204337738) (lf 101165808402580)) (node (lf 103916399648923) (lf 7084387492795500675124) (lf 103916399648923) (lf 103916399648923)) (node (lf 8191345281055680184474) (lf 122606955888682) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658419804) (lf 765693306419363860) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1318945) (lf 123158188548160) (lf 1318945) (lf 1318945)) (node (lf 12953559201) (lf 9298077853035035983936) (lf 12953559201) (lf 12953559201)) (node (lf 1990851) (lf 122609640030288) (lf 1990851) (lf 1990851)) (node (lf 3227907) (lf 828753596807315494) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10134560903) (lf 3260743) (lf 945853783786258482) (lf 10134560903)) (node (lf 131403384971407) (lf 1080987065535823888) (lf 131403384971407) (lf 131403384971407)) (node (lf 51132727140365) (lf 9150566962934502342742) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040911055) (lf 74774039166984) (lf 16040911055) (lf 16040911055))) (node (node (lf 5570453523) (lf 3539313) (lf 945859283089244220) (lf 5570453523)) (node (lf 1499191) (lf 123157516566568) (lf 1499191) (lf 1499191)) (node (lf 64327135158293) (lf 134148203995148) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880279) (lf 103359999082508) (lf 16577880279) (lf 16577880279))) (node (node (lf 14698373275) (lf 138549404860456) (lf 127550597431376) (lf 14698373275)) (node (lf 68723839311931) (lf 963869282075836468) (lf 68723839311931) (lf 68723839311931)) (node (lf 12839352759550854397980) (lf 1004411580903374904) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 1153060609606779068) (lf 828743701202665492) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 434217) (lf 1135020368882270286) (lf 434217) (lf 434217)) (node (lf 11953940561512599404548) (lf 1008926176184057920) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16443547845) (lf 127550328922200) (lf 16443547845) (lf 16443547845)) (node (lf 3490065) (lf 7453376409769309945894) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1122439) (lf 3162451) (lf 882806687403638840) (lf 1122439)) (node (lf 11289668611578937106450) (lf 1008905283046899740) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 61028331806791) (lf 105015977697340) (lf 61028331806791) (lf 61028331806791)) (node (lf 17248952553) (lf 81369766199308) (lf 17248952553) (lf 17248952553))) (node (node (lf 10182981059645083369476) (lf 3375485) (lf 8560199085085080240196) (lf 10182981059645083369476)) (node (lf 9076653869361651925142) (lf 963883575726948392) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038389123694614) (lf 122605479264276) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136905775554793) (lf 111056580591628) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 846764701413228692) (lf 123157383241780) (lf 9003056064037875679324) (lf 846764701413228692)) (node (lf 8389107741) (lf 864791189650931766) (lf 8389107741) (lf 8389107741)) (node (lf 1135028616763637916) (lf 891820484734795844) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2056439) (lf 7748524305053594992660) (lf 2056439) (lf 2056439))) (node (node (lf 127005338427527) (lf 1135039060579942512) (lf 127005338427527) (lf 127005338427527)) (node (lf 14430036103) (lf 1008923977966075980) (lf 14430036103) (lf 14430036103)) (node (lf 9076870068535266164902) (lf 828737101985054728) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522847) (lf 91266713583654) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 90117) (lf 3326245) (lf 1098969576329019430) (lf 90117)) (node (lf 8486322024707295297670) (lf 702640712344371216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15637995657) (lf 8855419052257054507084) (lf 15637995657) (lf 15637995657)) (node (lf 13282196226605860044900) (lf 1044909887320064008) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 5033517067) (lf 3342675) (lf 882806689282687032) (lf 5033517067)) (node (lf 100617462112403) (lf 1008908581581832220) (lf 100617462112403) (lf 100617462112403)) (node (lf 113813078204559) (lf 122604673400840) (lf 113813078204559) (lf 113813078204559)) (node (lf 7718199347) (lf 765703198936973324) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537312389) (lf 3539325) (lf 107759387934788) (lf 10537312389)) (node (lf 31339772813353) (lf 136347495596072) (lf 31339772813353) (lf 31339772813353)) (node (lf 999917328870719638) (lf 990873288258060308) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905641238713) (lf 115454224498700) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 990895282853224596) (lf 837769597188259894) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 139100906021045) (lf 9150503894947532996662) (lf 139100906021045) (lf 139100906021045)) (node (lf 778319) (lf 107758515585092) (lf 778319) (lf 778319)) (node (lf 2023647) (lf 81369766690836) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1204363) (lf 3522871) (lf 93465736773674) (lf 1204363)) (node (lf 129204361715851) (lf 9297969740255699828752) (lf 129204361715851) (lf 129204361715851)) (node (lf 129207314784459) (lf 9298122896727891165262) (lf 129207314784459) (lf 129207314784459)) (node (lf 7181262891) (lf 6789167505832317108232) (lf 7181262891) (lf 7181262891))) (node (node (lf 3154255887) (lf 3244381) (lf 101162318233656) (lf 3154255887)) (node (lf 3557187605) (lf 1008919576698273820) (lf 3557187605) (lf 3557187605)) (node (lf 1728595) (lf 81370235961356) (lf 1728595) (lf 1728595)) (node (lf 68727329169461) (lf 1044928579017981964) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14429642887) (lf 783715955829489692) (lf 9002920943954426413126) (lf 14429642887)) (node (lf 16711622839) (lf 1008919577906233390) (lf 16711622839) (lf 16711622839)) (node (lf 104576584825608357357895706) (lf 122606687289382) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599003) (lf 120953527566348) (lf 16980599003) (lf 16980599003))) (node (node (lf 1826977) (lf 927848738104918074) (lf 1826977) (lf 1826977)) (node (lf 1581247) (lf 1135009369000935482) (lf 1581247) (lf 1581247)) (node (lf 1892581) (lf 122609103142986) (lf 1892581) (lf 1892581)) (node (lf 17249050817) (lf 1098959680724369428) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 565253) (lf 3522881) (lf 9002839868166017318962) (lf 565253)) (node (lf 1433647) (lf 123154966675472) (lf 1433647) (lf 1433647)) (node (lf 44535388921869) (lf 123159932780628) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584211023) (lf 9002893888271801679880) (lf 7584211023) (lf 7584211023))) (node (node (lf 10035172900632860393480) (lf 3342697) (lf 9002902924058358759484) (lf 10035172900632860393480)) (node (lf 134702322573461) (lf 1135030261869674524) (lf 134702322573461) (lf 134702322573461)) (node (lf 1089990970752647314) (lf 14965932044) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1117027414004498612) (lf 945857082320945164) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 3959660571) (lf 1135014318951071772) (lf 1044946171472969802) (lf 3959660571)) (node (lf 102816351084699) (lf 864790090139303988) (lf 102816351084699) (lf 102816351084699)) (node (lf 51133398294605) (lf 1004410480989077554) (lf 51133398294605) (lf 51133398294605)) (node (lf 114852675792886373586534460) (lf 7305712375291212873748) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10805813393) (lf 927853686511222860) (lf 10805813393) (lf 10805813393)) (node (lf 565315) (lf 9150512907644345892928) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 134155384815696) (lf 7852597349) (lf 7852597349)) (node (lf 3350935) (lf 7231970444888118886438) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208417415) (lf 3244363) (lf 945853784188928050) (lf 11208417415)) (node (lf 16174817425) (lf 837755296490520604) (lf 16174817425) (lf 16174817425)) (node (lf 59929625468941) (lf 9150666042126304673878) (lf 59929625468941) (lf 59929625468941)) (node (lf 62129856946281) (lf 1098953083654602760) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14161191059) (lf 3342709) (lf 1098981670956761148) (lf 14161191059)) (node (lf 93696104730989123407757334) (lf 918839882200645672) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48933972254741) (lf 1004400583371014164) (lf 48933972254741) (lf 48933972254741)) (node (lf 9150697582724241866934) (lf 909834881834975244) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 51131384569877) (lf 95668451049518) (lf 1098993765584666706) (lf 51131384569877)) (node (lf 8389107771) (lf 1135006070466052148) (lf 8389107771) (lf 8389107771)) (node (lf 139103053766861) (lf 1099000916973879352) (lf 139103053766861) (lf 139103053766861)) (node (lf 1007735) (lf 846758099712180244) (lf 1007735) (lf 1007735))) (node (node (lf 1315106070263562244) (lf 123159665205334) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 15369543813) (lf 8043708269816829296716) (lf 15369543813) (lf 15369543813)) (node (lf 6912794663) (lf 120953527591004) (lf 6912794663) (lf 6912794663)) (node (lf 3293461) (lf 7748542329347709157414) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 155655) (lf 3457321) (lf 9002839863767970807850) (lf 155655)) (node (lf 57728185999399) (lf 918813493921382416) (lf 57728185999399) (lf 57728185999399)) (node (lf 127556637982856) (lf 9150666036628746534988) (lf 127556637982856) (lf 127556637982856)) (node (lf 13282196226605860044840) (lf 666607517547266056) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 11476885643) (lf 3178841) (lf 909828287046959160) (lf 11476885643)) (node (lf 102816619585683) (lf 1008911880116764700) (lf 102816619585683) (lf 102816619585683)) (node (lf 999912930287337614) (lf 1004400582565707784) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16443662515) (lf 91264834125836) (lf 16443662515) (lf 16443662515))) (node (node (lf 810733704834072708) (lf 3506559) (lf 945863681135755332) (lf 810733704834072708)) (node (lf 66524279136297) (lf 1080981565829988392) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526426882133) (lf 122605479493652) (lf 66526426882133) (lf 66526426882133)) (node (lf 1153058410315284664) (lf 7248412684) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 778273) (lf 927841589735833654) (lf 778273) (lf 778273)) (node (lf 139101174472861) (lf 123157516812342) (lf 139101174472861) (lf 139101174472861)) (node (lf 1827023) (lf 122608700719172) (lf 1827023) (lf 1827023)) (node (lf 1827007) (lf 945837291514511380) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1597587) (lf 3326265) (lf 990885382684606506) (lf 1597587)) (node (lf 1053937981793255562) (lf 864770298930003984) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 120410416439435) (lf 9298140911126400680014) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846250155) (lf 801715507710803976) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731956871) (lf 3162467) (lf 9003002001051137835064) (lf 9731956871)) (node (lf 3825639445) (lf 963856087936303132) (lf 3825639445) (lf 3825639445)) (node (lf 63228026183699) (lf 122606955347980) (lf 63228026183699) (lf 63228026183699)) (node (lf 112434676543674628493180980) (lf 846774590507466764) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12416376969) (lf 878301993364799516) (lf 1098987168514834502) (lf 12416376969)) (node (lf 16711688377) (lf 1116988373153251374) (lf 16711688377) (lf 16711688377)) (node (lf 138003542139083) (lf 105014501408806) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846250203) (lf 134148204101644) (lf 16846250203) (lf 16846250203))) (node (node (lf 1826971) (lf 1080971125435793466) (lf 1826971) (lf 1826971)) (node (lf 1581121) (lf 1117015865373425722) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 122609103208522) (lf 1876131) (lf 1876131)) (node (lf 17248952545) (lf 765703203366191142) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 107762072748165) (lf 3227973) (lf 8560136024794692288562) (lf 107762072748165)) (node (lf 11745452175) (lf 1008923973939544080) (lf 11745452175) (lf 11745452175)) (node (lf 59929625469003) (lf 131956428636244) (lf 59929625469003) (lf 59929625469003)) (node (lf 7449731119) (lf 7748542312855034740744) (lf 7449731119) (lf 7449731119))) (node (node (lf 10035389081661512712200) (lf 3309933) (lf 990895278289190972) (lf 10035389081661512712200)) (node (lf 134702859460757) (lf 918833285130780712) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327403610195) (lf 14965997580) (lf 64327403610195) (lf 64327403610195)) (node (lf 8121147479) (lf 101162317971468) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537361547) (lf 102265520603176) (lf 990907372917112912) (lf 10537361547)) (node (lf 9224227824150620029082) (lf 918833285667848244) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 51133398229021) (lf 1004418177570586674) (lf 51133398229021) (lf 51133398229021)) (node (lf 141304224719069) (lf 8560090972305744085012) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1581217) (lf 123158994116684) (lf 1581217) (lf 1581217)) (node (lf 1614019) (lf 123158187900992) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 1004423677276291154) (lf 7315693637) (lf 7315693637)) (node (lf 3293449) (lf 8560136018197622521894) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1122313) (lf 3490127) (lf 1098976173398786098) (lf 1122313)) (node (lf 131954281660560) (lf 123155771621404) (lf 131954281660560) (lf 131954281660560)) (node (lf 13758972100) (lf 1117015867520909402) (lf 13758972100) (lf 13758972100)) (node (lf 62129722695761) (lf 828743699054886924) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14161240211) (lf 3424633) (lf 1044938474891575356) (lf 14161240211)) (node (lf 101717107859607) (lf 927853678659469352) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327672045589) (lf 1004406080929234964) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528305946681) (lf 1044942872669356044) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 103914386186389) (lf 1135002774548742190) (lf 1044956066809086040) (lf 103914386186389)) (node (lf 68723839311925) (lf 9150566944242804670516) (lf 68723839311925) (lf 68723839311925)) (node (lf 123709890863261) (lf 122608163618876) (lf 123709890863261) (lf 123709890863261)) (node (lf 909407) (lf 882786896194338836) (lf 909407) (lf 909407))) (node (node (lf 56628540153895) (lf 131956429054064) (lf 56628540153895) (lf 56628540153895)) (node (lf 12027664488512300269574) (lf 9298086866831360507980) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15638257863) (lf 127558314983528) (lf 15638257863) (lf 15638257863)) (node (lf 3391773) (lf 91265371340838) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138821) (lf 3162419) (lf 8560136020396645777450) (lf 1138821)) (node (lf 7046766601) (lf 7527082309176361648144) (lf 7046766601) (lf 7046766601)) (node (lf 50033081294923) (lf 123159127425102) (lf 50033081294923) (lf 50033081294923)) (node (lf 16712016103) (lf 6789149491433807593480) (lf 16712016103) (lf 16712016103))) (node (node (lf 1140957195) (lf 3293529) (lf 101162318168120) (lf 1140957195)) (node (lf 8929043885775664726162) (lf 7896125283639350624284) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62127843434573) (lf 1004411577682149384) (lf 62127843434573) (lf 62127843434573)) (node (lf 16846315699) (lf 1098969576328445964) (lf 16846315699) (lf 16846315699))) (node (node (lf 10256777044238822162438) (lf 810737552788455440) (lf 107759388000324) (lf 10256777044238822162438)) (node (lf 66524816023593) (lf 138553498501160) (lf 66524816023593) (lf 66524816023593)) (node (lf 1549304248486510676) (lf 1004406082137194534) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 2056315) (lf 1044950569250865164) (lf 2056315) (lf 2056315))) (node (node (lf 188431) (lf 123158390030390) (lf 188431) (lf 188431)) (node (lf 9298023808194401697948) (lf 1117015865104990262) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1153045214564941984) (lf 1004418178912763974) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067569) (lf 9002956945263654748180) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1409359877) (lf 3506491) (lf 990885383758381098) (lf 1409359877)) (node (lf 892971) (lf 1008918476381323280) (lf 892971) (lf 892971)) (node (lf 8043708269824413548682) (lf 9150666037728258162766) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584194667) (lf 8117396129536604045320) (lf 7584194667) (lf 7584194667))) (node (node (lf 13892706443) (lf 3424615) (lf 7748515319844572790844) (lf 13892706443)) (node (lf 7852236853) (lf 1116978477548601372) (lf 7852236853) (lf 7852236853)) (node (lf 102158438020455122562727954) (lf 122608163454988) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104664576181) (lf 97862440861708) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12416458889) (lf 878307490923020316) (lf 1098987168514900038) (lf 12416458889)) (node (lf 94905178124558541550665754) (lf 819754093865517108) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003407855771) (lf 1004403883382341674) (lf 138003407855771) (lf 138003407855771)) (node (lf 2072701) (lf 747678907909849108) (lf 2072701) (lf 2072701))) (node (node (lf 1564815) (lf 918841539252813888) (lf 1564815) (lf 1564815)) (node (lf 11806492703664705601568) (lf 7896125303430559924288) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1892515) (lf 111057922941002) (lf 1892515) (lf 1892515)) (node (lf 3187075) (lf 6936804525309719674918) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617434119) (lf 3162439) (lf 9002893911361545863218) (lf 2617434119)) (node (lf 16040452239) (lf 1008926172962832400) (lf 16040452239) (lf 16040452239)) (node (lf 59928820162629) (lf 1135039055815114836) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175194287) (lf 1098953083654373384) (lf 16175194287) (lf 16175194287))) (node (node (lf 3422724115) (lf 3457393) (lf 945859281747066940) (lf 3422724115)) (node (lf 1098979476296319124) (lf 1135006070465789992) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 51132995624981) (lf 127558314950668) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130791) (lf 909830483788398604) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698111123) (lf 15033720872) (lf 7248478288) (lf 14698111123)) (node (lf 35738222026805) (lf 1008919578308886580) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725718556701) (lf 122607492759602) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153060609606975708) (lf 7231952420594004721684) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1368227) (lf 123159128072270) (lf 1368227) (lf 1368227)) (node (lf 1613893) (lf 8043744292016778559552) (lf 1613893) (lf 1613893)) (node (lf 827461) (lf 1099000918718709842) (lf 827461) (lf 827461)) (node (lf 3375377) (lf 882796792335859750) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9740061023700435124228) (lf 3260753) (lf 8560136028093227171896) (lf 9740061023700435124228)) (node (lf 32439284441139) (lf 7084360458003596869660) (lf 32439284441139) (lf 32439284441139)) (node (lf 1695823) (lf 1135043460572610680) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323209296) (lf 909808493555515404) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 46732801187861) (lf 3539321) (lf 909834882237677636) (lf 46732801187861)) (node (lf 135801968320663) (lf 1117004865827602472) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215151174) (lf 1004411578487455764) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 113643749955258445950943288) (lf 108857557303308) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 121506840682645) (lf 918841538447507508) (lf 1099005860212703320) (lf 121506840682645)) (node (lf 4094074909) (lf 9150666023434607001652) (lf 4094074909) (lf 4094074909)) (node (lf 1008927827197264028) (lf 103361341546556) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 2105583) (lf 8560172037099036901396) (lf 2105583) (lf 2105583))) (node (node (lf 10847144912193109417990) (lf 138553498820732) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15503843527) (lf 1080976068271833164) (lf 15503843527) (lf 15503843527)) (node (lf 16577781959) (lf 747672307484426248) (lf 16577781959) (lf 16577781959)) (node (lf 3522845) (lf 1098969576328790054) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138823) (lf 3375413) (lf 9002893906963499352106) (lf 1138823)) (node (lf 3959775243) (lf 8043591143241168617488) (lf 3959775243) (lf 3959775243)) (node (lf 99740291233316286277107722) (lf 8043744299713359953998) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16712081641) (lf 8117315064743311228936) (lf 16712081641) (lf 16712081641))) (node (node (lf 5167521805) (lf 3440987) (lf 945857084065988664) (lf 5167521805)) (node (lf 3825639475) (lf 9298077833243826683932) (lf 3825639475) (lf 3825639475)) (node (lf 1513271052884099148) (lf 990866691188293640) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 66528306159701) (lf 891806189405683724) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1761431) (lf 123156242235408) (lf 1044942872938086468) (lf 1761431)) (node (lf 12416639157) (lf 9150395804158429397038) (lf 12416639157) (lf 12416639157)) (node (lf 51133398278219) (lf 1004413778718703654) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615675) (lf 127550328864780) (lf 8389615675) (lf 8389615675))) (node (node (lf 1319067) (lf 1135007172595253302) (lf 1319067) (lf 1319067)) (node (lf 532543) (lf 9298023806540972556346) (lf 532543) (lf 532543)) (node (lf 876647) (lf 1044943972181205062) (lf 876647) (lf 876647)) (node (lf 8657969217) (lf 1098959680724205588) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 106501) (lf 3408193) (lf 1098971775352274986) (lf 106501)) (node (lf 499725) (lf 1008919575892967440) (lf 499725) (lf 499725)) (node (lf 1679437) (lf 123159664312404) (lf 1679437) (lf 1679437)) (node (lf 7584194637) (lf 8560136001704948105224) (lf 7584194637) (lf 7584194637))) (node (node (lf 7600842263877932630150) (lf 3211625) (lf 9002893916859104002108) (lf 7600842263877932630150)) (node (lf 101716973740181) (lf 8855401011470265925660) (lf 101716973740181) (lf 101716973740181)) (node (lf 133605361344659) (lf 122608834625548) (lf 133605361344659) (lf 133605361344659)) (node (lf 139104664461493) (lf 882806686598234124) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 101165137297544) (lf 123158389817372) (lf 111057922818122) (lf 101165137297544)) (node (lf 138001394393267) (lf 1008908583192444980) (lf 138001394393267) (lf 138001394393267)) (node (lf 9224371956933029675162) (lf 1099000916034355242) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658419772) (lf 765693307761541140) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 2214830097) (lf 123158390112320) (lf 2214830097) (lf 2214830097)) (node (lf 17248559293) (lf 927847081992372288) (lf 17248559293) (lf 17248559293)) (node (lf 1990819) (lf 14965997648) (lf 1990819) (lf 1990819)) (node (lf 3285391) (lf 8117396146029278461990) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208302727) (lf 3293511) (lf 97862441107506) (lf 11208302727)) (node (lf 8781505959233624260750) (lf 1117015862554853392) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928820162573) (lf 9298140915524447191126) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911023) (lf 1098953083654438920) (lf 16040911023) (lf 16040911023))) (node (node (lf 82814444134824463330082835) (lf 3178869) (lf 9002956967253887303740) (lf 82814444134824463330082835)) (node (lf 31339772796967) (lf 1116992771199516712) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133264076869) (lf 134155384815628) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577880247) (lf 990895278289027084) (lf 16577880247) (lf 16577880247))) (node (node (lf 8043618171440365453450) (lf 138551552344104) (lf 1099005860212703312) (lf 8043618171440365453450)) (node (lf 4094124085) (lf 981883680853753908) (lf 4094124085) (lf 4094124085)) (node (lf 12839492372788972978204) (lf 1004418177973239864) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 1139548161054572732) (lf 828743702544842772) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 335877) (lf 119857706909780) (lf 335877) (lf 335877)) (node (lf 11953940565910645915652) (lf 1080987068757049408) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 134155989721284) (lf 7248535640) (lf 134155989721284) (lf 134155989721284)) (node (lf 3522833) (lf 891803991053746214) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1122437) (lf 3195219) (lf 7748515317645549535288) (lf 1122437)) (node (lf 11289920815357227335731) (lf 9150395794262824747036) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 100949364644900102929465358) (lf 107764958093380) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140753663541480) (lf 990873288056143884) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 83418980840616371454885892) (lf 3391869) (lf 909834884116725828) (lf 83418980840616371454885892)) (node (lf 9076653869361651826838) (lf 123159127375912) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164807) (lf 945837291984273428) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775554745) (lf 990902974870536204) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 990879889489084564) (lf 123158390014004) (lf 1098999263142969436) (lf 990879889489084564)) (node (lf 106115557187765) (lf 1008911881861595190) (lf 106115557187765) (lf 106115557187765)) (node (lf 1135030266232406172) (lf 1004411581708681284) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 2056431) (lf 891794095985967124) (lf 2056431) (lf 2056431))) (node (node (lf 819750800901554310) (lf 702640709391581200) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 127008023109831) (lf 8855401037858544992332) (lf 127008023109831) (lf 127008023109831)) (node (lf 1908841) (lf 846751500762972168) (lf 1908841) (lf 1908841)) (node (lf 3178789) (lf 1098969576328855590) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 155653) (lf 3162407) (lf 6936804527508742930474) (lf 155653)) (node (lf 3825541159) (lf 8043483056850111528976) (lf 3825541159) (lf 3825541159)) (node (lf 15637979273) (lf 1080987069562355788) (lf 15637979273) (lf 15637979273)) (node (lf 108807751488355205487820840) (lf 74774038544392) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 80396297311661228071944203) (lf 3424599) (lf 9002893914660080746552) (lf 80396297311661228071944203)) (node (lf 133602945179827) (lf 9297996768450533867548) (lf 133602945179827) (lf 133602945179827)) (node (lf 131405532717199) (lf 666607518017028104) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577896691) (lf 801731996492808204) (lf 16577896691) (lf 16577896691))) (node (node (lf 12147990677) (lf 3359103) (lf 1098986069003206724) (lf 12147990677)) (node (lf 66524279136309) (lf 138546787287080) (lf 66524279136309) (lf 66524279136309)) (node (lf 1108007568553951382) (lf 1004423673115541524) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141303956185273) (lf 5906235404) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 270363) (lf 878304194132918326) (lf 270363) (lf 270363)) (node (lf 139100906021021) (lf 7896134305132256542774) (lf 139100906021021) (lf 139100906021021)) (node (lf 1843423) (lf 990899676537126980) (lf 1843423) (lf 1843423)) (node (lf 2023615) (lf 1044916484390387732) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1335435) (lf 3211577) (lf 1098971775352045610) (lf 1335435)) (node (lf 129205167022219) (lf 7527109330774125920272) (lf 129205167022219) (lf 129205167022219)) (node (lf 120410282221707) (lf 1008926177123582030) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040943819) (lf 765686710691774472) (lf 16040943819) (lf 16040943819))) (node (node (lf 5301739535) (lf 3277149) (lf 1098979471933505592) (lf 5301739535)) (node (lf 7852171315) (lf 8855364982673246896156) (lf 7852171315) (lf 7852171315)) (node (lf 50033618231379) (lf 122605478772748) (lf 50033618231379) (lf 50033618231379)) (node (lf 112434676557187077582389332) (lf 93465736462348) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14429905047) (lf 810737553593761820) (lf 108857557385286) (lf 14429905047)) (node (lf 12953526453) (lf 963865983540953134) (lf 12953526453) (lf 12953526453)) (node (lf 121510733439179) (lf 1004423674323501094) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980598971) (lf 1098999263142838284) (lf 16980598971) (lf 16980598971))) (node (node (lf 1269911) (lf 123157785894970) (lf 1269911) (lf 1269911)) (node (lf 1564859) (lf 8043744288718243676218) (lf 1564859) (lf 1564859)) (node (lf 1925349) (lf 945866978798223434) (lf 1925349) (lf 1925349)) (node (lf 17249018097) (lf 6789167522324991524902) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 10000343173) (lf 3547567) (lf 7231970451485188653106) (lf 10000343173)) (node (lf 11142328850567594852366) (lf 1080943082922999824) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51132458688581) (lf 1080983764853276756) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584210991) (lf 7453376393276635529224) (lf 7584210991) (lf 7584210991))) (node (node (lf 10035389073414974177288) (lf 3178861) (lf 909830486070214716) (lf 10035389073414974177288)) (node (lf 103916265447573) (lf 819754091852234792) (lf 103916265447573) (lf 103916265447573)) (node (lf 8929206034056095482002) (lf 115455096930316) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135041812513980596) (lf 101160975794188) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 6107144219) (lf 95668450738216) (lf 9003056054142271029322) (lf 6107144219)) (node (lf 138001260109995) (lf 1008911881727377460) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725718605909) (lf 1004411580500721714) (lf 68725718605909) (lf 68725718605909)) (node (lf 139105067245789) (lf 801722102901522452) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12953329821) (lf 112163272949836) (lf 12953329821) (lf 12953329821)) (node (lf 581699) (lf 9298086860234290741312) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 115455096979538) (lf 7047258181) (lf 7047258181)) (node (lf 3178761) (lf 7305757421183091310630) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355901063) (lf 3293515) (lf 97863783350322) (lf 13355901063)) (node (lf 12886327440) (lf 864776894657396764) (lf 12886327440) (lf 12886327440)) (node (lf 121509793849541) (lf 9298239994716249522262) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129856946257) (lf 747678904554258444) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12013723795) (lf 3252619) (lf 8560280145480326545468) (lf 12013723795)) (node (lf 101717107957927) (lf 123158187737128) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327403610133) (lf 828743701672427540) (lf 64327403610133) (lf 64327403610133)) (node (lf 2039929) (lf 107757508788236) (lf 2039929) (lf 2039929))) (node (node (lf 85835946946058649289785356) (lf 123156980588590) (lf 9003002015344788996178) (lf 85835946946058649289785356)) (node (lf 68723570860061) (lf 1008923976355463220) (lf 68723570860061) (lf 68723570860061)) (node (lf 121510733389981) (lf 882808887433527356) (lf 121510733389981) (lf 121510733389981)) (node (lf 1007727) (lf 8560136008302017871892) (lf 1007727) (lf 1007727))) (node (node (lf 1368103) (lf 123159933378650) (lf 1368103) (lf 1368103)) (node (lf 1026932878448541828) (lf 1008919579919499340) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 108203214782563847118569510) (lf 122610311331932) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3326229) (lf 909818391442309158) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 155659) (lf 3359023) (lf 846770193803214890) (lf 155659)) (node (lf 57727112241161) (lf 123154966315024) (lf 57727112241161) (lf 57727112241161)) (node (lf 15570878600) (lf 9298276018015710412876) (lf 15570878600) (lf 15570878600)) (node (lf 13282196226605860028456) (lf 8559955857719852957704) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 13624369291) (lf 3211609) (lf 945857082321141816) (lf 13624369291)) (node (lf 133603213598867) (lf 9298023790048298139676) (lf 133603213598867) (lf 133603213598867)) (node (lf 1071978770998050958) (lf 1004403881100640264) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577880275) (lf 91265370996748) (lf 16577880275) (lf 16577880275))) (node (node (lf 1237015) (lf 3539327) (lf 9002956971651933814852) (lf 1237015)) (node (lf 35737953542185) (lf 123159932780584) (lf 35737953542185) (lf 35737953542185)) (node (lf 1549304248486510676) (lf 1099000914557960212) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 1121531563521933496) (lf 134148203872268) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 221207) (lf 927848737836482614) (lf 221207) (lf 221207)) (node (lf 139100905971869) (lf 8043744286519220420662) (lf 139100905971869) (lf 139100905971869)) (node (lf 141302345474209) (lf 1099000917779185732) (lf 141302345474209) (lf 141302345474209)) (node (lf 9445859000902036996286) (lf 8117513229723985657876) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 7158066364012550996100) (lf 3359035) (lf 1044928579018358826) (lf 7158066364012550996100)) (node (lf 1053944578863022218) (lf 1008911879311458320) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 129206509461643) (lf 1080987069696573518) (lf 129206509461643) (lf 129206509461643)) (node (lf 15772246187) (lf 9002812823478508863496) (lf 15772246187) (lf 15772246187))) (node (node (lf 11745239183) (lf 3195235) (lf 1044936275868319800) (lf 11745239183)) (node (lf 7852204085) (lf 981870486714220572) (lf 7852204085) (lf 7852204085)) (node (lf 102158438020456222141603906) (lf 97862910623756) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 112434676557187076642734132) (lf 891810587452260364) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10805747849) (lf 837759151358033948) (lf 945864779305205830) (lf 10805747849)) (node (lf 1116998273120780468) (lf 1008923975952810030) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 121510733373595) (lf 91266713640998) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846250171) (lf 6567788569145960087572) (lf 16846250171) (lf 16846250171))) (node (node (lf 1237135) (lf 1135009371618508858) (lf 1237135) (lf 1237135)) (node (lf 11806208975238779568160) (lf 1135030263882940474) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925351) (lf 990902975072010314) (lf 1925351) (lf 1925351)) (node (lf 17248952513) (lf 6936777503711955402790) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1105927) (lf 3260741) (lf 846774593728774194) (lf 1105927)) (node (lf 16040452267) (lf 8855401004873196158992) (lf 16040452267) (lf 16040452267)) (node (lf 51132458688525) (lf 136354475212884) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175194347) (lf 909801898767892488) (lf 16175194347) (lf 16175194347))) (node (node (lf 87970662170760) (lf 3285391) (lf 1044938474622943292) (lf 87970662170760)) (node (lf 846777897163571348) (lf 98961684070440) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 48933972369429) (lf 120952655151116) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147447) (lf 1098979471933243404) (lf 8121147447) (lf 8121147447))) (node (node (lf 12550643867) (lf 112163272884264) (lf 1044950569250865232) (lf 12550643867)) (node (lf 9224227824150619963546) (lf 1008918478797242420) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725718605853) (lf 122607492595762) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224719037) (lf 801722104780570644) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1843361) (lf 1080976073842098252) (lf 1843361) (lf 1843361)) (node (lf 1630403) (lf 1080969471202066496) (lf 1630403) (lf 1630403)) (node (lf 893029) (lf 1044950569250971730) (lf 893029) (lf 893029)) (node (lf 3326217) (lf 846767996659007526) (lf 3326217) (lf 3326217)))) (node (node (node (lf 22541129293831) (lf 3178833) (lf 846777890384609336) (lf 22541129293831)) (node (lf 131954281660560) (lf 1134992876326158364) (lf 131954281660560) (lf 131954281660560)) (node (lf 14765629642) (lf 1135030266030424154) (lf 14765629642) (lf 14765629642)) (node (lf 13577380161132323242088) (lf 846758097832804364) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 14161436819) (lf 3449251) (lf 9003056046445689634876) (lf 14161436819)) (node (lf 135802102669479) (lf 963882476215304232) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327135043605) (lf 882786897200971796) (lf 64327135043605) (lf 64327135043605)) (node (lf 70926621024345) (lf 107759387836428) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 121506572230805) (lf 819754099167117364) (lf 120953527566424) (lf 121506572230805)) (node (lf 4362575901) (lf 1080987067951743028) (lf 4362575901) (lf 4362575901)) (node (lf 139103322218653) (lf 1004418178241675324) (lf 139103322218653) (lf 139103322218653)) (node (lf 115457138689183988937637950) (lf 7748515297854340235284) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10847144912193109426215) (lf 131956429316208) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 12027736546106338197510) (lf 963882476215369804) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15638257831) (lf 134148204101727) (lf 15638257831) (lf 15638257831)) (node (lf 3440925) (lf 990883183661285414) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1204357) (lf 3195187) (lf 846770195682263082) (lf 1204357)) (node (lf 10920940896786378440712) (lf 7600869285471334072336) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 99740291233317385855918146) (lf 1080977167783460942) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 136905372803301) (lf 6936723444023752441864) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 15944059559941) (lf 3342681) (lf 1098979471933440056) (lf 15944059559941)) (node (lf 8929061900174174208146) (lf 1008918477186629660) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 44535523155985) (lf 945830694914506760) (lf 44535523155985) (lf 44535523155985)) (node (lf 16309182643) (lf 828755793682972684) (lf 16309182643) (lf 16309182643))) (node (node (lf 1237139) (lf 819744752043212816) (lf 1098986069003272260) (lf 1237139)) (node (lf 11511308769138242404404) (lf 1135039055815114792) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 189124053770326) (lf 882796792805621798) (lf 189124053770326) (lf 189124053770326)) (node (lf 8389615731) (lf 115455969345548) (lf 8389615731) (lf 8389615731))) (node (node (lf 778263) (lf 1080963977066709046) (lf 778263) (lf 778263)) (node (lf 1135012671898730652) (lf 864793388674187322) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1153045214564941984) (lf 108858027212870) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067521) (lf 990873288056700948) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 73733) (lf 3522875) (lf 9003001993354556440618) (lf 73733)) (node (lf 4093992973) (lf 9150503874056812068880) (lf 4093992973) (lf 4093992973)) (node (lf 8634004080183119200394) (lf 9298239990318203011150) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315742797) (lf 8560117987306438590472) (lf 7315742797) (lf 7315742797))) (node (node (lf 11745222791) (lf 3506535) (lf 882808886963765308) (lf 11745222791)) (node (lf 7852171285) (lf 1134992876326518812) (lf 7852171285) (lf 7852171285)) (node (lf 133605361377491) (lf 107758515421196) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104933028069) (lf 1044932977064558604) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 828750302433935496) (lf 918841536836894748) (lf 1098987168515063878) (lf 828750302433935496)) (node (lf 94905178124558541550600218) (lf 7896026217641687826484) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138003407790235) (lf 122606955724842) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727329366109) (lf 9002758786880050085908) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1826959) (lf 927848738507571264) (lf 1826959) (lf 1826959)) (node (lf 11806492703664705568800) (lf 1008918479602548800) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990891) (lf 122609103372362) (lf 1990891) (lf 1990891)) (node (lf 3195139) (lf 7231952430489609371686) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4765048839) (lf 3211591) (lf 891810588123512882) (lf 4765048839)) (node (lf 96218744414351) (lf 8855419019271705673744) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535388872717) (lf 1008926177660452950) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943823) (lf 9002956938666584981512) (lf 16040943823) (lf 16040943823))) (node (node (lf 5570207763) (lf 3482023) (lf 8117513251714218213436) (lf 5570207763)) (node (lf 1098981675319574676) (lf 864791188308672552) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 64327135158341) (lf 7248535564) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130775) (lf 103359462211596) (lf 16712130775) (lf 16712130775))) (node (node (lf 12550627467) (lf 15033983016) (lf 134148203937872) (lf 12550627467)) (node (lf 4362575931) (lf 8855364995867386429492) (lf 4362575931) (lf 4362575931)) (node (lf 68725718491165) (lf 1099000916571226162) (lf 68725718491165) (lf 68725718491165)) (node (lf 1153060609606975676) (lf 828743700665794580) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1400995) (lf 123159128334414) (lf 1400995) (lf 1400995)) (node (lf 11953940565911115702338) (lf 1008923977160769600) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16443580645) (lf 120952655151192) (lf 16443580645) (lf 16443580645)) (node (lf 3408145) (lf 8560172046994641551398) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1188972292462395396) (lf 3293521) (lf 846777892263657528) (lf 1188972292462395396)) (node (lf 32439284424723) (lf 7527082315773431414812) (lf 32439284424723) (lf 32439284424723)) (node (lf 44535523139655) (lf 105013293342740) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577380161132188991568) (lf 81369229328396) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 10182836931262867980292) (lf 3187075) (lf 909834882774548548) (lf 10182836931262867980292)) (node (lf 7010591510958326464662) (lf 1135019264605519912) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215151126) (lf 909808494965243924) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643749955258445950812216) (lf 108858899480588) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 121508719763613) (lf 927848737702264884) (lf 134148204101720) (lf 121508719763613)) (node (lf 8389107765) (lf 9298276004821570879540) (lf 8389107765) (lf 8389107765)) (node (lf 1135030266232520860) (lf 122608163848252) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105567) (lf 882786898073387028) (lf 2105567) (lf 2105567))) (node (node (lf 100617059360903) (lf 138553499082876) (lf 100617059360903) (lf 100617059360903)) (node (lf 13893165191) (lf 1117004865827668044) (lf 13893165191) (lf 13893165191)) (node (lf 16577781927) (lf 765686706262343688) (lf 16577781927) (lf 16577781927)) (node (lf 3359007) (lf 945847188461338662) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204359) (lf 3359031) (lf 891806191956049962) (lf 1204359)) (node (lf 7181131819) (lf 1008905282241593360) (lf 7181131819) (lf 7181131819)) (node (lf 120410416455883) (lf 1008923978100293710) (lf 120410416455883) (lf 120410416455883)) (node (lf 1117024664621465828) (lf 8560036922513145774088) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 5167620109) (lf 3473755) (lf 9002956965054864048184) (lf 5167620109)) (node (lf 31339638579221) (lf 927827290783072284) (lf 31339638579221) (lf 31339638579221)) (node (lf 1513254010252525584) (lf 74774039224328) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 68727597867093) (lf 93463857414156) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12282159251) (lf 123158389719056) (lf 9003056050843736145988) (lf 12282159251)) (node (lf 136901614297269) (lf 864786791604420654) (lf 136901614297269) (lf 136901614297269)) (node (lf 104576584825608357357961290) (lf 122606687223846) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8255135803) (lf 7248478220) (lf 8255135803) (lf 8255135803))) (node (node (lf 1319063) (lf 1135014320695902262) (lf 1319063) (lf 1319063)) (node (lf 516155) (lf 1008919578711539770) (lf 516155) (lf 516155)) (node (lf 942183) (lf 108858899685446) (lf 942183) (lf 942183)) (node (lf 17249050873) (lf 990873289130475540) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4630618117) (lf 3440961) (lf 6936804531906789441586) (lf 4630618117)) (node (lf 892989) (lf 9150512881256066826256) (lf 892989) (lf 892989)) (node (lf 44535388921925) (lf 1080981565829988436) (lf 44535388921925) (lf 44535388921925)) (node (lf 8389501005) (lf 846751503984590856) (lf 8389501005) (lf 8389501005))) (node (node (lf 1187857) (lf 3228009) (lf 891816085681651772) (lf 1187857)) (node (lf 134702591025331) (lf 1008926173768138780) (lf 134702591025331) (lf 134702591025331)) (node (lf 1089990970954113218) (lf 111057050353676) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1135043461982863588) (lf 891813885987192844) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 101165808402568) (lf 1080953531236483100) (lf 9002956974950468698186) (lf 101165808402568)) (node (lf 103916399583387) (lf 9150422829054728552500) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956933029609626) (lf 1004403883919212594) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672658288700) (lf 6789203541226405904404) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 4362346525) (lf 1080971125838446656) (lf 4362346525) (lf 4362346525)) (node (lf 12953526433) (lf 7896134310629814681664) (lf 12953526433) (lf 12953526433)) (node (lf 8929278100447367282850) (lf 122610311200848) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293443) (lf 8560118003799113007142) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355786375) (lf 3342663) (lf 1044932977064804402) (lf 13355786375)) (node (lf 12953444497) (lf 1135030261064368144) (lf 12953444497) (lf 12953444497)) (node (lf 59929625468997) (lf 1080987070233444438) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040714415) (lf 8560280116893024223240) (lf 16040714415) (lf 16040714415))) (node (node (lf 10134659219) (lf 3195253) (lf 990895278289256508) (lf 10134659219)) (node (lf 65424633258023) (lf 864793387331960872) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327672078421) (lf 747678908379611156) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577781975) (lf 1044938474622779404) (lf 16577781975) (lf 16577781975))) (node (node (lf 1286173) (lf 810743601377476654) (lf 134148204101712) (lf 1286173)) (node (lf 33539064504349) (lf 123157382594612) (lf 33539064504349) (lf 33539064504349)) (node (lf 123709890977997) (lf 990893079467360312) (lf 123709890977997) (lf 123709890977997)) (node (lf 1153060609204125884) (lf 9002839851673342902292) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 827433) (lf 15033720916) (lf 827433) (lf 827433)) (node (lf 97926681115943859833552900) (lf 1117015865776078912) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892455) (lf 14966161496) (lf 1892455) (lf 1892455)) (node (lf 3490067) (lf 891803991590617126) (lf 3490067) (lf 3490067)))) (node (node (node (lf 1187977) (lf 3227987) (lf 882806687940509752) (lf 1187977)) (node (lf 11289920813158069854226) (lf 9297969746852769595420) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 100949364644900102929432590) (lf 120959097626716) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1990771) (lf 1044916484389896204) (lf 1990771) (lf 1990771))) (node (node (lf 10182981059645553156100) (lf 3416479) (lf 107758045757508) (lf 10182981059645553156100)) (node (lf 9076653868811560468630) (lf 1135020364117164072) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 118211661586583) (lf 1004418175557320724) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775456441) (lf 1044946171204288524) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 8117414157133615939732) (lf 1080971125033140276) (lf 1099005860212736104) (lf 8117414157133615939732)) (node (lf 106115557187741) (lf 9150449851752004452406) (lf 106115557187741) (lf 106115557187741)) (node (lf 1826911) (lf 909834883244310596) (lf 1826911) (lf 1826911)) (node (lf 2056415) (lf 8560181044298291658772) (lf 2056415) (lf 2056415))) (node (node (lf 1035927981531652258) (lf 6641530507245635469328) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8486466157489704943750) (lf 9150548943038434689100) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129454243881) (lf 74772159496200) (lf 62129454243881) (lf 62129454243881)) (node (lf 3195173) (lf 8560280133385698639910) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 548869) (lf 3211559) (lf 8560118005998136262698) (lf 548869)) (node (lf 2751782921) (lf 1008892088101863440) (lf 2751782921) (lf 2751782921)) (node (lf 15570878660) (lf 1117015866581385292) (lf 15570878660) (lf 15570878660)) (node (lf 13282160193960349040680) (lf 1098953083653816328) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 11476787339) (lf 3490135) (lf 891813886658396216) (lf 11476787339)) (node (lf 102816485367955) (lf 7527136358968959959068) (lf 102816485367955) (lf 102816485367955)) (node (lf 131405532684431) (lf 1004384089891045384) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846332147) (lf 828753594659684364) (lf 16846332147) (lf 16846332147))) (node (node (lf 12147925125) (lf 3383707) (lf 945863679793578052) (lf 12147925125)) (node (lf 35737953558569) (lf 981902372551442472) (lf 35737953558569) (lf 35737953558569)) (node (lf 1108007568553853078) (lf 1044916484390510612) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153058410315284712) (lf 120952453726220) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 270359) (lf 864791194952532022) (lf 270359) (lf 270359)) (node (lf 106115557138589) (lf 1008919578443104310) (lf 106115557138589) (lf 106115557138589)) (node (lf 1827035) (lf 1044942872669577284) (lf 1827035) (lf 1827035)) (node (lf 1958111) (lf 81371108868116) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1597579) (lf 3277113) (lf 8117513241818613563434) (lf 1597579)) (node (lf 837765199679471754) (lf 837748701165731856) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 129206375243915) (lf 8855419053356566134862) (lf 129206375243915) (lf 129206375243915)) (node (lf 16040943787) (lf 801715505831755784) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301985295) (lf 3318163) (lf 8560280143281303289912) (lf 5301985295)) (node (lf 64324987412501) (lf 9150512887853136592924) (lf 64324987412501) (lf 64324987412501)) (node (lf 63227623530515) (lf 105014500835340) (lf 63227623530515) (lf 63227623530515)) (node (lf 112434676557187077582389300) (lf 1098971775351734284) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10134659209) (lf 878300893853155356) (lf 990900775847329862) (lf 10134659209)) (node (lf 136902151184565) (lf 981880382318870574) (lf 136902151184565) (lf 136902151184565)) (node (lf 138003542139091) (lf 1044926379995160614) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846315739) (lf 127550597431308) (lf 16846315739) (lf 16846315739))) (node (node (lf 1269903) (lf 123158390063162) (lf 1269903) (lf 1269903)) (node (lf 1564855) (lf 1008923976758116410) (lf 1564855) (lf 1564855)) (node (lf 1990885) (lf 1004418179181199434) (lf 1990885) (lf 1990885)) (node (lf 17249018081) (lf 6936741474914936373286) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13221568645) (lf 3178821) (lf 846774591849726002) (lf 13221568645)) (node (lf 11142328850567594819598) (lf 1116971880478834704) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 59928551710789) (lf 1117012562409111636) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449960527) (lf 891787498379329544) (lf 7449960527) (lf 7449960527))) (node (node (lf 10035389081661512728588) (lf 3195245) (lf 945859281344397372) (lf 10035389081661512728588)) (node (lf 134702859493557) (lf 837768490630152232) (lf 134702859493557) (lf 134702859493557)) (node (lf 51133264076883) (lf 122609640030220) (lf 51133264076883) (lf 51133264076883)) (node (lf 1135043461982748852) (lf 990893079265738764) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 6107389979) (lf 100066497314856) (lf 1098989367538319434) (lf 6107389979)) (node (lf 7010609527555859234970) (lf 9150449850652492824628) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 51133398294557) (lf 1004413779524010034) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067245757) (lf 7748434233061047418900) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 15100813469) (lf 981896882039767116) (lf 15100813469) (lf 15100813469)) (node (lf 614467) (lf 963875879145603136) (lf 614467) (lf 614467)) (node (lf 860261) (lf 122609640079442) (lf 860261) (lf 860261)) (node (lf 3211529) (lf 846767995316830246) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13356032135) (lf 3342667) (lf 1098976173398622258) (lf 13356032135)) (node (lf 16107700398) (lf 918820090991149084) (lf 16107700398) (lf 16107700398)) (node (lf 120960038027460) (lf 9298276023513268551766) (lf 120960038027460) (lf 120960038027460)) (node (lf 62129856913489) (lf 765693303332175884) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14161207443) (lf 3375481) (lf 990895279363031100) (lf 14161207443)) (node (lf 101717107957911) (lf 1116998268757737512) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327672045637) (lf 1004403881905946644) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528306077785) (lf 107758045659148) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 85837127663781805736280084) (lf 1080959579020197934) (lf 9003056058540317540434) (lf 85837127663781805736280084)) (node (lf 4362575925) (lf 9150548929844295155764) (lf 4362575925) (lf 4362575925)) (node (lf 139103053766813) (lf 1004410481660166204) (lf 139103053766813) (lf 139103053766813)) (node (lf 1007711) (lf 846758101054357524) (lf 1007711) (lf 1007711))) (node (node (lf 30239724216359) (lf 123159933640794) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630279) (lf 8855365009061525962828) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 1098999263142838335) (lf 16040927463) (lf 16040927463)) (node (lf 3227927) (lf 9002920926362240368678) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 9518817189505810874372) (lf 3408175) (lf 846770194340085802) (lf 9518817189505810874372)) (node (lf 3825541129) (lf 1008901983706660880) (lf 3825541129) (lf 3825541129)) (node (lf 15570862216) (lf 963883575726997582) (lf 15570862216) (lf 15570862216)) (node (lf 136905372803303) (lf 666607518889443336) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624500363) (lf 3227993) (lf 101160975990840) (lf 13624500363)) (node (lf 6863008549520194945170) (lf 7600977378459460927516) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1071978770998018190) (lf 846751503112175624) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577880243) (lf 1044926379994693644) (lf 16577880243) (lf 16577880243))) (node (node (lf 5838659591) (lf 95668450910254) (lf 990899676335767620) (lf 5838659591)) (node (lf 66524816023605) (lf 131956428636200) (lf 66524816023605) (lf 66524816023605)) (node (lf 189121973370964) (lf 1004400584578973734) (lf 189121973370964) (lf 189121973370964)) (node (lf 1153058410315186360) (lf 115454627168268) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 221199) (lf 981884785264377910) (lf 221199) (lf 221199)) (node (lf 864795044787683484) (lf 1008923976489680950) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 140752589668572) (lf 909835982755938374) (lf 140752589668572) (lf 140752589668572)) (node (lf 2105473) (lf 8560235087493820203028) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1089541) (lf 3391803) (lf 93465736839210) (lf 1089541)) (node (lf 499755) (lf 9298023783451228373008) (lf 499755) (lf 499755)) (node (lf 129207314768011) (lf 1117015866715603022) (lf 129207314768011) (lf 129207314768011)) (node (lf 1126030764498567338) (lf 828737103596027912) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 13892722831) (lf 3260771) (lf 9003056044246666379320) (lf 13892722831)) (node (lf 64325255864341) (lf 123155771981852) (lf 64325255864341) (lf 64325255864341)) (node (lf 102157552558725185994768402) (lf 122607492284428) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 139104933028083) (lf 97861903990796) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12416458901) (lf 878304192388087836) (lf 9002956972751445442630) (lf 12416458901)) (node (lf 1531963) (lf 1008926174976098350) (lf 1531963) (lf 1531963)) (node (lf 138003407855819) (lf 122606687453222) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846119099) (lf 7231871355800711905300) (lf 16846119099) (lf 16846119099))) (node (node (lf 1564823) (lf 1135014320964337722) (lf 1564823) (lf 1564823)) (node (lf 11806492703664705601592) (lf 7600977398250670227520) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990887) (lf 1004423676739420234) (lf 1990887) (lf 1990887)) (node (lf 17248821441) (lf 801731998506172454) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 2617319431) (lf 3293509) (lf 9002857882564526833714) (lf 2617319431)) (node (lf 11745419407) (lf 9150548910053085855760) (lf 11745419407) (lf 11745419407)) (node (lf 59928551710733) (lf 138553498501204) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175194343) (lf 1044909887320621064) (lf 16175194343) (lf 16175194343))) (node (node (lf 1204243) (lf 3375473) (lf 103361341423676) (lf 1204243)) (node (lf 1098981675520925874) (lf 123157382332456) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 51132995625029) (lf 122610311200780) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986667575) (lf 882808885621522444) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698127515) (lf 113262784528424) (lf 120952453791824) (lf 14698127515)) (node (lf 9224227823600260169882) (lf 9150503893848021368884) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718556749) (lf 1044932977064927282) (lf 68725718556749) (lf 68725718556749)) (node (lf 141304224522429) (lf 9002812830075578630164) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 15100813457) (lf 1117004870861127756) (lf 15100813457) (lf 15100813457)) (node (lf 1663171) (lf 1116998268757901376) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 115455969452114) (lf 7852564549) (lf 7852564549)) (node (lf 3440907) (lf 9002857875967457067046) (lf 3440907) (lf 3440907)))) (node (node (node (lf 9740061023700435124228) (lf 3211601) (lf 846777890921480248) (lf 9740061023700435124228)) (node (lf 16107700368) (lf 783712102706954268) (lf 16107700368) (lf 16107700368)) (node (lf 120960038027460) (lf 1117024664016584816) (lf 120960038027460) (lf 120960038027460)) (node (lf 13577312605488510992464) (lf 882786895388639244) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7748434236364146507923) (lf 3473785) (lf 1098981670956924988) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 123158993141800) (lf 100617327796375) (lf 100617327796375)) (node (lf 1761367) (lf 1004410478975811604) (lf 1761367) (lf 1761367)) (node (lf 66527500640313) (lf 1098986069003108364) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 121508719730843) (lf 878301994975412276) (lf 1098999263142838360) (lf 121508719730843)) (node (lf 8389140541) (lf 1117015864970772532) (lf 8389140541) (lf 8389140541)) (node (lf 139103053652125) (lf 122608163684412) (lf 139103053652125) (lf 139103053652125)) (node (lf 2105595) (lf 882786896731209748) (lf 2105595) (lf 2105595))) (node (node (lf 10847144907794660253702) (lf 136354475565176) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12027736550504384708614) (lf 981896874993287244) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911047) (lf 134155384815724) (lf 16040911047) (lf 16040911047)) (node (lf 3473693) (lf 1044926379995037734) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1335429) (lf 3277107) (lf 9002857878166480322602) (lf 1335429)) (node (lf 1400875) (lf 810727103401459728) (lf 1400875) (lf 1400875)) (node (lf 99739700883462732043010058) (lf 1117005965339295822) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175145189) (lf 747672310303211528) (lf 16175145189) (lf 16175145189))) (node (node (lf 1946296333) (lf 3359067) (lf 945857082723811384) (lf 1946296333)) (node (lf 8929061901273685835922) (lf 8855355975473992138780) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 62127843434513) (lf 1004418174752014344) (lf 62127843434513) (lf 62127843434513)) (node (lf 9224480056519836713138) (lf 846770192460890124) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1237127) (lf 837759150552727568) (lf 990899677409542212) (lf 1237127)) (node (lf 11511308769138242388008) (lf 1135043453861691432) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 189124053770324) (lf 1004410480183771174) (lf 189124053770324) (lf 189124053770324)) (node (lf 8389615723) (lf 1098993765584617484) (lf 8389615723) (lf 8389615723))) (node (node (lf 778255) (lf 1080971125167358006) (lf 778255) (lf 778255)) (node (lf 1135011022429913244) (lf 8043645209526441345082) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 140752589668512) (lf 122608834773062) (lf 140752589668512) (lf 140752589668512)) (node (lf 8658034801) (lf 1044916484390453268) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 1044928579286925354) (lf 4630585349)) (node (lf 7315365931) (lf 9298077826646756917264) (lf 7315365931) (lf 7315365931)) (node (lf 8634058123378647646346) (lf 9298276019115222040654) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 68727060930637) (lf 828737105475076104) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13892706439) (lf 3539303) (lf 8117450201319434911804) (lf 13892706439)) (node (lf 93091568025198314593337364) (lf 8043744272225569259548) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 120410953375891) (lf 122608700391436) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104933028021) (lf 1098976173398310924) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 87970997764232) (lf 927848736091652124) (lf 111056580640842) (lf 87970997764232)) (node (lf 103916399648939) (lf 1008906384169156660) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956933029675210) (lf 93465736896554) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329235005) (lf 7231889370199221420052) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 8191210140627507527822) (lf 981891934036115520) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12953559225) (lf 9150503900445091135552) (lf 12953559225) (lf 12953559225)) (node (lf 1925315) (lf 1099000918181838922) (lf 1925315) (lf 1925315)) (node (lf 3219847) (lf 828753596270444582) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9597689991) (lf 3227975) (lf 9002902918560800620594) (lf 9597689991)) (node (lf 131403384971431) (lf 9150566924451595370512) (lf 131403384971431) (lf 131403384971431)) (node (lf 59929625501773) (lf 8855419057754612645974) (lf 59929625501773) (lf 59929625501773)) (node (lf 16040943791) (lf 1044909887320686600) (lf 16040943791) (lf 16040943791))) (node (node (lf 5570224147) (lf 3506545) (lf 8560235109484052758588) (lf 5570224147)) (node (lf 1098981675520925844) (lf 918834384642424872) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 46734814781461) (lf 14966161420) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130743) (lf 945859281344233484) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698111115) (lf 131952334995496) (lf 120953527566416) (lf 14698111115)) (node (lf 35738222026781) (lf 9150512901047276126260) (lf 35738222026781) (lf 35738222026781)) (node (lf 12839492372788973043788) (lf 1004406083345154104) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 9445872513900345000124) (lf 7748461254658811691028) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1466531) (lf 1080977173353726030) (lf 1466531) (lf 1466531)) (node (lf 11953868503918561476612) (lf 8855401031261475225664) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15638241477) (lf 122610311200856) (lf 15638241477) (lf 15638241477)) (node (lf 3457297) (lf 9002893904764476096550) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1188972292932182020) (lf 3342673) (lf 9002857885863061717048) (lf 1188972292932182020)) (node (lf 63225878470707) (lf 810733700471226396) (lf 63225878470707) (lf 63225878470707)) (node (lf 61028331806795) (lf 105015306608690) (lf 61028331806795) (lf 61028331806795)) (node (lf 16175194345) (lf 945837291111350284) (lf 16175194345) (lf 16175194345))) (node (node (lf 10182981059645553156114) (lf 3219847) (lf 8117477227315245695044) (lf 10182981059645553156114)) (node (lf 9076653869361651925158) (lf 113255335444520) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215052822) (lf 1004413777510744084) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113643749955258445145505848) (lf 111056043720716) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 121508719730837) (lf 981891933230809140) (lf 1044956067077619804) (lf 121508719730837)) (node (lf 68723570810909) (lf 7527136373262611120182) (lf 68723570810909) (lf 68723570810909)) (node (lf 9298167940976811278492) (lf 1099000917242314812) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2105535) (lf 9002893894868871446548) (lf 2105535) (lf 2105535))) (node (node (lf 127005875364007) (lf 1135039058432458864) (lf 127005875364007) (lf 127005875364007)) (node (lf 15503909063) (lf 1135019264605585484) (lf 15503909063) (lf 15503909063)) (node (lf 15503777959) (lf 801715503818178568) (lf 15503777959) (lf 15503777959)) (node (lf 3490079) (lf 1044926379995103270) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335431) (lf 3408183) (lf 93464394596394) (lf 1335431)) (node (lf 102816082649227) (lf 8855247882485865283600) (lf 102816082649227) (lf 102816082649227)) (node (lf 129206509478091) (lf 8855401038958056620110) (lf 129206509478091) (lf 129206509478091)) (node (lf 1925227) (lf 747672312182259720) (lf 1925227) (lf 1925227))) (node (node (lf 81000833945388945089052676) (lf 3490139) (lf 990893079266000952) (lf 81000833945388945089052676)) (node (lf 64325255864371) (lf 7896134290838605381660) (lf 64325255864371) (lf 64325255864371)) (node (lf 12396716465226540220432) (lf 122604674187272) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 68727597867061) (lf 93464394285068) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14429642899) (lf 89620666974236) (lf 1098986069003436100) (lf 14429642899)) (node (lf 12953526455) (lf 1008918478394589230) (lf 12953526455) (lf 12953526455)) (node (lf 104575551798932480008470554) (lf 1004418176765280294) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16980599027) (lf 134148203937804) (lf 16980599027) (lf 16980599027))) (node (node (lf 1319055) (lf 864793393975787578) (lf 1319055) (lf 1319055)) (node (lf 516151) (lf 981886979388637242) (lf 516151) (lf 516151)) (node (lf 942187) (lf 122608834936902) (lf 942187) (lf 942187)) (node (lf 17249050865) (lf 9003001981259928535060) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 172037) (lf 3473729) (lf 828760193340211250) (lf 172037)) (node (lf 892941) (lf 963849490866536464) (lf 892941) (lf 892941)) (node (lf 51132727140427) (lf 1117010363385823316) (lf 51132727140427) (lf 51132727140427)) (node (lf 110016824881924623630630988) (lf 9002857859474782650376) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 44531361898509) (lf 3260777) (lf 8560181066288524214332) (lf 44531361898509)) (node (lf 103915996995733) (lf 1080987066341130268) (lf 103915996995733) (lf 103915996995733)) (node (lf 981902380672499858) (lf 122609103093772) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9298276040563618513076) (lf 909828284765110284) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 101165808386184) (lf 1080971123422527516) (lf 111057922883658) (lf 101165808386184)) (node (lf 138001394393259) (lf 9297996781644673400884) (lf 138001394393259) (lf 138001394393259)) (node (lf 9224371956382669815962) (lf 846774592856358962) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672121417788) (lf 6936777493816350752788) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 4362346513) (lf 1135012670153392192) (lf 4362346513) (lf 4362346513)) (node (lf 17248559289) (lf 8043708263219759530048) (lf 17248559289) (lf 17248559289)) (node (lf 1876069) (lf 7248535632) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 828753598149492774) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208351879) (lf 3162443) (lf 97863783284786) (lf 11208351879)) (node (lf 16174817455) (lf 9150666003643397701648) (lf 16174817455) (lf 16174817455)) (node (lf 51132458639373) (lf 1117015867252473942) (lf 51132458639373) (lf 51132458639373)) (node (lf 8855513644349823500462) (lf 1044909887589253128) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10403094675) (lf 3277173) (lf 1044938474623008828) (lf 10403094675)) (node (lf 93696104730989123407855654) (lf 123157785034792) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51133264076821) (lf 1004393986301149204) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577781943) (lf 103361341259788) (lf 16577781943) (lf 16577781943))) (node (node (lf 33537050976269) (lf 819750800632234030) (lf 990907372917162066) (lf 33537050976269)) (node (lf 68723570860085) (lf 1080962874132299828) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103322218715) (lf 101162318291000) (lf 139103322218715) (lf 139103322218715)) (node (lf 1056879) (lf 7231970434992514236436) (lf 1056879) (lf 1056879))) (node (node (lf 434181) (lf 15033073731) (lf 434181) (lf 434181)) (node (lf 15369609413) (lf 1135030264285593664) (lf 15369609413) (lf 15369609413)) (node (lf 7047274567) (lf 134155384815704) (lf 7047274567) (lf 7047274567)) (node (lf 3178773) (lf 891803992932794406) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1138699) (lf 3277139) (lf 8117450199120411656248) (lf 1138699)) (node (lf 11289920815357093109778) (lf 7084387479601361141788) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 100949364644899552838074382) (lf 12818677855) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7852679251) (lf 81371108376588) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537312403) (lf 3441021) (lf 990899676335702084) (lf 10537312403)) (node (lf 1515577) (lf 117653516222504) (lf 1515577) (lf 1515577)) (node (lf 135804116164759) (lf 81370236518420) (lf 135804116164759) (lf 135804116164759)) (node (lf 141303956283625) (lf 111057922768908) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 990895282853224602) (lf 1116991671687995444) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 139101174472891) (lf 7896125297933001785398) (lf 139101174472891) (lf 139101174472891)) (node (lf 778331) (lf 945863680263340100) (lf 778331) (lf 778331)) (node (lf 2056383) (lf 9002902902068126203924) (lf 2056383) (lf 2056383))) (node (node (lf 1035923583015338118) (lf 7084252365015470014480) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15637995717) (lf 9298122895628379537484) (lf 15637995717) (lf 15637995717)) (node (lf 62129454227497) (lf 74772696367112) (lf 62129454227497) (lf 62129454227497)) (node (lf 3260709) (lf 1044926380263669798) (lf 3260709) (lf 3260709)))))))
set_option maxRecDepth 524288 in
private def p34928 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46b60e991aca59301248cd41ff8bee07fa963cf2f1e6a3fec2718fd6a58b038c06e923d23fd4b0e02083daa45748ac1ed52c181aa4a0a3f1c8a70fc603e295fc5d50c3a16bc35f52bd8a8a2d8295dc11b24fe04da443c8a9110d20864768820a5634ac435452b9829a05e295bc131081d4ad635492b387b64ac642788e0a55f034c94152ad8496021c11552aba4622382954c5f50bda1c22953c1cd02794a9602d806708154a8e03385f707f94a8605a80b100590f6e1e183daa53f0e9c36b811905f13f4e948867a9e673ccc26584e509c23db2799cf3309b213547b74f339f1613b488344c187a21302797cf2f1fa613b47994f2f89ca1384797529d82364a0294dc1bd06ae050c0b347f3908a1fca94cc1470e3a129429052978e4a0d2294ac50b17a94a4e2858b08a523193c32685bca51f0e9c08c82f491d723b4475528d8bda1872945c24904514a262de861d23de4752943cf77222a133488652858ee21de43a952838786010407c922b07b5130634a84c0a503162436e83f70a0d49fe2c48ae724d61b74283527d839a04e2260c0ed098149ee0a284a50a3d49e61e7862d0b79164e2c281cd0f42164a1a5c3a5069549de0cd81a5026949d626184bd023e141a1f2c46507c949ce07184c2a4e3499c935526f852e00b410f8155069949b63b98758a4d7016c10052698b0e162425e52678bea17c43c65265838204d2930c3d101c6130286ad26121a9498e392834aa1ab435426690dca4c3137c269816321a547563cf91d4a4bf1e8c1e0525d87a2130292dc5df00a2182492cc07524af23043e5c8a70f9549560e4813ca4a7046417d525183a617b40fe524f8746072c1c483c0a49b028c123434d874a0d32925c3a50e4a0d32924c14d02fd491e316808f045949163c8869f0e79490e32d86570b79144e278851287af0f0c1eb45978f56165a77dca5b012e2b02223cb7316d648845ba44459df6111477484471e45111677d9243088a3bb2921c44b1df73bfc77d845d1dc549063bc876f0e1d48fe3c9873ca47b046c282523b874a1a1c345834ea47311342249116a46f066c0d28136a46b172c1ee484f914e213a919c19b034a04f2918c8a70fc548be33c86770f1948b63a886c0a45721443f2c8370fc92b9e2fb8ae68eff03cc0b341f98efe1dec0fc825a891b1614057848ca4530e8c3d781d10781489e3d78594a44b1e8c3ac52238c8a0e840518244a4431e4c38c86370a921cfc338921f91f623f4468521d8c8a18e4338521b8f2a0ec290cc3c308a6172c1ec521781f209f43efc8130fbd48568f7879d0f19484e1e6858b0b120ff2906c7af2419484637e87050f19483e27280f8902723d4409520d8b0a07442cb520b8392482605780cca40f17442e6911e827f04fc88185cf22b904fe2e485cb220904ee09d819d027d481607684c485c30e7c17052038f8e2122900c03707b147fe1e6806101720ff20ffc1d300ce09440ff51fd85ca2b9a8fdd0fd08ba453a8fcd0fd08c23c128fbc14f029610ca406c907101947d60d081b301991fae47e87eaa3e7072c8f8c11b0279477636691dca3df1c8438f85bca3db074c0ff4ae783a62b9a879d1eb2206478487951eba3d611242238f0aa3d744ec2308ef6a3d31754381861ca3cf063c06351e58e46159c3ac51e3828a148a8f0c44f088e3b923aec58b01721d728efd1df2206117c78551df88ba118c77250ff9e0e455c23090fea3bb0e7c0f38645048e064c17151db8232072c18f813ca3b31c740a38332a3af0e9439691d58c9a1e328e9c587074a1cbc3c651d18d2a03b414941838d0a16f436986c2830306040cd818281f70a9c27680d301f5473e2e381e2a39b178c02a83eea397072406651c98ffa1f1e47b87c68e23014403a470d8e221dc438651c78f3e1d4a8e2c73509d61aaa8e1c1c10271232647288c8a383198413451bda37a428a3ddc7bb11be1aaa8dfc6e1024a0be28dec23f1d8946ee0968127036d46e62e7804109da0f728dbc4d901aa03ea8dac6e1024a14123f0c7ff119a1f828d9c6f90dfe1e328d8c7230a7546be2c28596a34f0f3c8d351ad8bda0bac0318200a35704bc8d4c129036d469e316808f08694696396834881bb037c06e81b68ebb1974246475b8eb61dbc3ae519183ae0b0c8c851a38b1612328d0c80910b7229c42d519f849209a242fc8f510bd214e1e583e48f671ecc429519b8796466a8cec023021522ee42a88609057046c0db47c38f8620aa43fc7bb10fd001e00380010bbe0fb23dbc7b71175205e3dd881690ab1edc42a480791ee201a8cdc5d907c92196070810a8f7f1efc432480591ea20128ccc0e302151f5e46a87d6a32f047c091802c8243048408e802ca32b045c08a802c96fb1c8c0a7853a95cf019c1004adb8b0e107424643b387360eca56ac2bb01c20a4a363c09701851b0636385a70d810c0656a830f06020c3456d4ad595aa2df41818ae695ab0c141888ad4a327464c26384db20f5464e83e84cf212d4646070868b0525463e0e081190279462e0a5814f086d461e0cf81a702fd410e821918b230d46168c282a90536411a8c6ceab054a3b828c5c2ad0536413a821c2a9208546263bb876f029a0d2a8c3d18720870acc1509042a30f40f41529076a30b40fc150906ca307017c03181b6a303132426d8f8ca2ff00d401f803b1be1) (ReplayFast.packedGroup 6 0x4b96329867aa5a317b48f64b678f2a0eca568c5410aba2dac5b081450e3214840b384d90e79111e223897f8f56494a223c44716dd17fe0a7853c88f7190c23d4447888e17fc3b2c56b0e2f071c2c84715834e03322ffd2e50f5e1e841cc44f78e32148a223cb6f169e4b943c78b7306a21e843d78b75168e18dc2238a21037e12641d9883b107e22cc45a86710eca4b4439f444795a22dcc972878f0ee61dd43bb8b4f0f421ebc27b83510e2a071c2c88b7316ea18dc2b084470c862d5c05791a3091e10441f885ff16cd1c565688b7325ca1e3c3b987750eee2d3c3d087af09ee071c5ba863706a2124c5ab80af2346123c20883f116ce16442ffc5410ac22dac5b08719094a1cfc28e85fd906e240227bcb4716ea18dc1a8897f14f60e4c2aa92e7107a20ec41f8885116622d43a1873f0ec61d9438b87190e2a19c43368b6b0932124c2fe85ff02b228845ab87e7039e02bc24788db036e0f9c1f886a9021a2d9c27b84cb09f14bc620e853ca5df01f490552ed883a1d72975c3e708114b1638d88fb0c8a0864467880d105a4b1412252e9883a0564397853c8ceb0fc424787810a0d19be33a875f0cdd4b9e0de92e2a5cb494c5b752e38f360eca970c6850d854b7e03e80cca5bb02840568b1b0c8a086412252db8fb22102969c56d25a54b660788136a5af04ec08c832c91b3210c46c52d5839e1652969c1c70b294b462a78b60a58b063c19a52bb828a1c6425285208ce7190c3395299876e0e62945c55316c14a1e3258246a4ff17b493547db81921f6c339527b8fae1fba43fc87f109949d638c8520a4e3487c39f526f835a04f2929c1cd235d49360e391aea47311c4235841d0ae922b602b8059036d1ef63de87dc833306644565235818e19c43edc7db11b1489e328848ea43b173c95a521b91621682907c6510cf548061f88506913f1c6444f51e3814a03228f0c0ed0d2a0a528efc011003a042a8eec3a9258947560eb926ea38b0f4493a50ff83a64aea486c3a724a5242e0e9927092130c2c8ee490783a649fa482cf33250d23f62bf927a806700cc90748fb8f26487247bc5c9238923d68ef90fe8d8f06ec36348ed8afe4a62472c44f2471237e39091d491ab074c94543e5879e0f92469c3a1249923362c29226916f0e6c90d48a9878648d2453c3c32401227e2bf91e2908b11048f040fb808203ea1dac39b076909161d0824487d30f141f443ef878a0fba171c39f05c5091e1d0824688330f1c20c42df873e0b7a198c39d06610ec61cd83b0875f0e6c1d743ad87360eb21ecc3c307b10f561e183d487bb0f0c1ee44b1879212c21f5c3c507d50fb61e283ec895b0f2425644af879212ba28fc57f0a3d148e2bf852288f7160c23d451d8afe14723e7c8450f9d210e4228842906b211441a4823908a208a3edc8450fb50666454819881b722a406d47f191521fc2435c8a910d520de454889e8fb322a43ec400f906e003a401c83710051f4641b87d08f9b20dc3e647bd914e1ef2449c8a7112521d645388749103229c44048b591aa234a408c8d51021202e46a880a8ff323b43fc488591da2212459c8fd11f5226647e8898905f23f441748ab920e22aa3e0c9070f81225e483889690d3241c434482d920e20b240ec907103922c646688de914b23344524891919a2242413c8cd104d228e47288a290e32394438486391ca218a446c8f7111921be47b886e904b23dc41247e791ea1f9a3d8c8f50f6121e647a88788edb24343b648af92121db2456c90b0ed922ae482876c8bcb22dc2f247f9916617923fbc8b50bc9168645785a08feb22b42d047e7915616823eec8b10b4106663fb81988f9f1fe40cc47c18fea0662089c7e70225036e3ee80da810b1f3c042400f8f82003a3dec7bd001d1ee63dc800e8f6b1ed400747b18f62003a967c471086d4b36024885286670e741994335873a0cd2290c57f0a4113ce2c084f289eb160427a44f98b0213e227bc58109ed11fe2c1847e88fb160c23e4417878e105a20dc3c7083510561e3841489670f24259518189c64602956c1d525594a5e1d29296a363161c8d845978b0a165a92fc3a324bd49b63bd926ca4d7074c935523d8b1248f293cc1d524f1498e1d29262a4e70f44939524f864a493a8fec5f723f907e605a81f8a3ef0f3c8fb52058d2a48128dcc3c3237147661ce91d8a39b0f148e651a5874a46925bec56716f9096e1d4825a8923162c248422783aa089a115c1d5045508a60ea82288a6f161c29b4439879e10e2219c3cf086510c61e7843095ab075c56a448b8b16122a244c58b0911123e2c5848e85ef0e9c17b42fb874e0bea17ec3a705f912f61e884bc869f0e941a74349874a0d221a3c3a5068d08060e9820083fb074c0fe420383a6080a116c1d504590a3e0eb828e8527075c14944c587a2131225fc3d1097d07ee0e981fa8a13162428445078b12141a282c5890a090bd61d382f485f30e9c17c429783ae0a5a148c1d705210a560eb829487fb0f341fe4435879e10d221bc3cf086d130e1e884c28a03162428045038b12140a1e0c3a307814b2e3288ada8a7f161c29f453b8b0e14ea29cc5870a7114f62c3853ca3170f3c8c545918b0a16422c7c5850b1d16562c28594a5470f34951529f86464a7a934c3d124d1491e0ea9246a36b16248da51d183ae47428dfc3a7237d)) (q (ReplayFast.packedGroup 6 0x214a993c5c7264e473a9ecc5d1054a078a9ebc3a7075249429eac801109e0f629e9d33f02cd4f462eb92cca79f177c1f44ba386ae0dc45d153cd82c22aba9e5c6e709ca1aa29ddc3a907464eea353c7ff11621a9a9e4c6890d794f1e01f80f8a55703b434a8296a42f1a040699217061603e495586a8a78b1a2c14853c394e629c41ac8a7ca7831b9c0e347e1807e03e43f081e2a77f1aa4695c8b10ffd329e695823f194d4ef634086a8a77719ec13353b98d1249ca9dbc3a707524ed602d81faa7670e7438d88aaa76312e4284532b8d264caa9d7c71b0e7d3d567aa82b521294eb60e78596a757069429f52f5a346123c21492f4a753046c09b53a7811211aa9d2c035041e174415693a380ea47268e481e2a743013c01b807524060f5a9cfc1590e5e14ea9cec0a9015600b29a2c1cd0f424d129cdc6c727334b6c1da53978286233638d833283a3074446653958dbe0bf29c9c1cf235d4c761bc821926394e464108830a71f174c1ed4b6186ca2d823f7c8b50fdd4e362a68547189d4e2e9c590ad0dd645f29c5c6e70dde42c29c4c2830bf919ce3008672a70f1b2c37a5141829205e287bc44511ca43dc2309140a70b03ac07381b6a70717f408c82bf02714e060a6838102f14dfe52d8495185d4df61d2814d036d4dee0a6834ca6f3053c211853c95a308ac32a8ad0a6ef31bc52d8497185d4dd632e80b9091d4d0e0889342a6e703045215371905e20ea510ca2107b14cce1c29332a6031c74980536da6da296a9b7c14d24c54db66378499180d4dae34586c28eff05142a3877e96d70cd45b58168a3cf06ec3ec87f123cd4d869b08153051d4da602781f0a6c347449b08290a6cf18ac11653658e321cfa9b1cb6b02cd4d86349853aa6bf0bd436d8294a6bb09cc8ec535b81c20a3a9acc1250a0d4d5e08d8506a6970f441e78538901f0864911880f06694d0e36782e0a63310940ab853c96eb10745ba53098f2606ec31c92f9812e48d20ccc1110d9e066296ec153036d2dd63b787730a7a2dce0d391a296df4c1c0b44b6b8fe220ca407c82f101d2d860a1871b261205a25a7c11b24012d1e0d3853c96371edc3fa4a218c12164e3db8848838f071c2c9871716dd111e1f8848e838f2dbc0e38a210b26070c2cb859316de4b4c5ba844706de4d6a223c59325ba2d3c5b98b6f25a62dd42b08b6b0e3218dc3c986c116c21504223873f1202240c41b884321de48348708b4709960ecc0c28520838f4b745a78593163612645b98b6f038e165a96ec5930ad62dba945c045115a00b25abc3f1091129ee2018136913f438c7b184ed2169164e2c9889f16de073c2c8489fa696227c53d8b7295a318b48d14a7b92fe2dba44fc89f169e164c58d849316de2d5c0e7807d2411227e53d9343168e06f45ba837126b22dba2c9c89f15a2164c5b74ad1913e2c6c5108ad1169e4b745b74ad18ad22dba44fca2126862d1c53d844716ea0dc4568889f169e02642aa8eda913f28845688b6f113e2dcc3d5858e913f29ec9458b1b092e2d5c5688a7b26862d1c0de8b67108220dc44f846c95a32dbc53d9343168e06f45b3883b116621043f888370f2a0dc458d8ad1169e4b7624c897f16e54b5671e82071f99432e573840c96374b549ab90cb25aa070c5b78b1b0b2e2dca58dcb7516362d1c1b7844726312c6e96a935716ea432c96a81c316364b7a59ec11902712c6e865826316e6097458d88fb11a222cc467880d0c721e4c96a8447034e461c96e92f90a822cf410b834d0e261cfc11a9346a6974d345b752d5a5aa2d3c53d809d088e4d2a9a6c7a124a54cf62d285b50d854b56865933d25aa2dba99eca7b16ea4cf45a78b75088e0de431e90cea67b4d3453d844706f24cf29a6ca7b269a06f45b7935ba41a2d1a9a6c54114f6432c5b7855d16d61c641bc9359168e09741318b1b269a2dca9accb670f2a210441d88370fe222cc568534d8c721e4c93888faa1974d348659357a5a62dba9aac79f0eb14d4e1f88406a6a3085c1a650cb96ea4d0c5a3836f14424d342238ed516de026c8658b4ea69f393c1048e16a69b28842238a7b012e4d2e9a18b4706da3b529a4c5d50d854d1e11b8f0aa68b15a42ca5343a41a2dba98cc639219d4af60e3856b2631432e0e384470ad605fc924814f167a2dac1ac92bd21954d061d98169267f1fc4420533da516432a99dd31107b54b4e3d092d2a637050c98d53398292052c016531b86ca4c6a99bc68924c14cd60db82ef04b54cce0a6924aa6631764361447d87ce11f2997c7710ef21d62996c6d90f194cae347878c848b192c1225329838a4922993c609264b1edc3fe53238e5a0d32990c0a30c8a48d298fc14306ae05a25b3c37116cd4c760a1931b8e360cd298cc7ab0b2920ae2c4882aa62f1e5498ac3b30e7e4c4e459883aa5ff040c97f52f1829e4bc296ac7a10ad24b52988c80310a14c3e397853ea61b15ec29e45fd82320be2146c72902a20a341a745238c6e1e4c2aa81450e32104c39f85fd0a454c2e44b87e8a6131cfc983c7f31205111e2238b6ea047408c982c23f1d394c0e0a3871d06693a7e74f823f205d49ee0b4927b018d4c060a38522a5ff03fc01652fd82ee04da44fc411083a227c5b552fb833e06b409b52f9814202bc122864b16ad4bde2f692f2a5eb0fcc2de52f380b647b28f3d1e702d1) (q (ReplayFast.packedGroup 6 0x524e0989454a58351d4a45948f0b3217ec9605491919218fa960d2c1256e5152a45c5df0bc25244a458dbca923177c2f085fb09961394a488d1ea917177c2f085fb287e347c266948aa91f177c2f085fb291e522aa48d44328a94ad602192b49a1f35149518d0ea91f06c40d180f10271347e2c4858b1a3e4a8c6c9548d8bc2177c2fd948b889a50d29e0d26b1a31484e909804d00e932262c4858b19264a8c6444d598d32177c2f087750f0617ec38393c11a4534462c4858b1ab24a8c68854358b12162ca1a5489900a1f12a43c20904263222695c0431a5551fea3f829b05523502a3fcd57054234f29d1c04f274551a61728290a8ab1134652543d9172180aa06c4cb187d4fae655945f197d4dce149834e9bcb36d428d8dd09b5f153462146318c62180a226c44d1a73517c682c23f046234e2646c47528d51a9e0ae945483df1784027820d03dd12ae3779376895317141ec444d889a12a411f84ab047635d2255d4431ba2334c01d81b50b0a068c2c3817719ee37bc33f85750e66370411884ab191a04c46ee8c9f019a132c9b944ab8b860d4414c82c51ac212ac37486a699ef05dc2c2858728ad32366b08cd30eea1e0c6f787090dd2321e15681c6984f0edc1628398895706c43c18299239e084410482131a66355c6888c8d057e016c12482f903f512a66698cf7095612a467785c5007a11241ec884710be33e423a940d1a152fce1db826e94ab16142c3943d0ea215c2254c3c719a651fc3c387750b12161c2c58cf9088611d452a8d0b0cf61704310866b281a309c60f886110be1efc1ef87b7118a1f7460a86030c7e19f4254869b0dca1ccc93486bd1f2529562c2858b17c912ae67b8cd319e629545f98cef1a16162c2c492a319be1004643804f041a00c4a348cfd01020f1ca3f85c10c4212ac45c93eb19f112ae3d884ab0fcd2fce6858cf719a611241e987870eea161433d8cf908d619ac6024a5599e62fcc6778401190e334c3c381b50eea068c2c38cf9019a342c33d80c10cd629525f9ccd30102171401e844907b2211c42f8daf083511362268bf31bca3412a42c5850b12162c60e547f8b12162c2f085df19be4a8c6794de59a1a334c3ba85850f06340438386e7290136be3108d0a97e711345f9947f1bca510c3ba87830b0e1c1c6d794850a36131c62354858b0a374ca40c4dd189951ce64b84011b2536be2c38ddf1b8e13446d74de597e61134a3f94430b0a161ca398ddf1ba6131c6f2547399a61b9c6e384d128e551fe6698db7290251fca41c6e71b5552063ba87830e0d51fe6db94431b4e1344a3bc585189951d62c4858b0bc2177c68bcd17254635eaa38d4431b01348e2c4858b1a464a8c6cb4de58a36310a6dec5890b1634c49518da09b5f146c6234c0381c20a525f9cdaf08da510c6e58cd30f0e1dd42c485871bca113c6de867b0cd6300c5fd84a517e51136a389475089a11a611f8de4889b51dca1f877d08d251e4226947d847e3742a3dc5850b0e151c600444d899e1132a3cc23f1b1551de11f8db4a8eb11b496454738a3637aaa38ccf71a0a50fc67e877d28e211b42265471a87e33f42638d00a8df1a2c07082c3052951b68c88d52a87b16140d181ab0b0e4b24a1e546b80aa178c1f654698b12161c25f9269003a16bc90947b98f72519e431940ca8cb01749094deb8b0e16146214cd39bd608fc66947bb8f762132a31c5890b0e162c2198431004613162da84c4a8c31614627545f8b0e162ca2ec08f0c5a10e2a2dc68b052951662329452a8af1d442ba54558e6615d2a29c5870b1610cc21880130b4a214aa28c3370721513e2c485872409513619b838ea743081c9d04245814e0912a25c88d109151263c387750cf54b7e0da85850b12068c2c58c1d18ba125c96f8a4aa88f4c4c39e54458992331ca21c5890b0e50eaa20c4d5198d50fe3449268a87b05e42b9543b81c612faa1cccc7195e48161e89204a86f0ad40f1543599764a8c654543380fa09baa18c72f02b20d3298ac7950e324c52a17c38324c550b63d2870e8fbf034c34082a701f21f7c13f45938b26181a105c6ef0416182238ac19b0e294f2e2e193caa85701540f754298bda5042417c82f066538961188e24a84f16d41165425866e491a440c8811031508e3d2870728431e0433d444d894615042264bef8dce1432226c5370a3611345f7541f8d4a18dc301541d8c5a10daa0dc24923d950660a7853ea82f09241155415801601d2a09c2a51e8950360408621281950461728200a81f1c943aa53698bc24da2a06c44f0831502e1728292a813046c28154078d761d52a02c08d011e0d32a01c3fd00ba103a9b5c2c326d5500640387fca7ff149493953fd8f320ec49fb86f483d70b1c36041e983d207ac3de53fb96ce1f0441c5341837a4d023f6c1690dee23ac3f653f981b21a0c25953f7908623ca9fac84307694fce3cc83b491c31aac3f188e0a7e316942da86bc972b0d945ca53ef90a21f9407c53bb87520e8c1364ca78f121ddc65393baa7db177c9f5c66b0c0d4fa60399257a4ae181a9f3c68924b94f569ea81e2a7cb1a242de53e3855a078a9f0c85b0fb94f7e0708296a55f13b495753dd8dd2071a9ebc03f041e4e8a99dc5b50d7d34ae99d81e291ef34ac47b4b1b96361822992d3250c0d329e9eb8ca68c47188c20c53db8022) (ReplayFast.packedGroup 6 0x554c99f8164aac31e243bd87870ee65582ab4c6250869559e008801301750ce60748339051d5596313822aaac7022c0db5561a4ce080aaafc1a505f15576092954505f9556e374916e97531c645d455598c4e08a289dc493082644eaaabc6c122e955563bd87730ea9539e1c0828929cd500ea018406aaa706f41b483b0850b0c6c142555182820d3aaa7c5af0b6a197aaa6c19d0a0954c62a99530a577074c0eb82f6915f160495d87191133226445753978bce18729b1d39706ca050c9b154bb8cb252eaaa5c28906951bd63c8869d0de93e467c884c91ee955261628754aa8f0f441e68500aa8b075c1e886950b790a1614285fc863b1dcc3c086b1063a1c2a0a3c71d028e1482aa1d1970a0d55061388696aa7f1a24361553d858e48b2a9dc14f02f554e634e873caa6f158c29e4b058d421a7c582551f8a0e547c2805535810e08aa606cc0d0d422d42a99c53f034a1422a98c73d260f4c1c0b3552f8d46071aa96c69f0d3a2b32591c56f0eb117fe2b385fe91d323a437a4b1f963e1254591552b8046007405d5529824a0bf2a93c11109e954961908708aa470dec14b82d2aa430dfc1c48294a9e353c4a15551f823e130a3e3c1a505f91ed63e387b4aa3b14f429b815324b94726939923c91d322cc474406fa39201baa8dc5df264d546616982870729545e0ac81510985545609282faaa27176423755118086078aa87c8eb0de1543601a803b1c09542e1c28758a857178ca1554f381d253caa84c1bd06e222daa83c89910752dbe0a28b6f26c9501e3bd8773280d541619b8394aa07018c1005501a3c20bf2a7fc5630ea553f60ac834ea9f7019c8f642eb80c60baa57ac6390c762bd2a7cc3b129ef4fdc37b54f582b2053c1cb54f386720a52a78c80910b64732175c2eb040153be42387b307dd53b619e822ca9d7038414954e98dd245d2a73c14d0695095e12b865ea9cb447c8a384491e552c56072829295e32bc431e8b14a9c71a04069827e8b27164c1ec41ed85b207b2a70c01b0455537e0a480eea73706fc9cd5217855e485a8e2d2692389534e36c94d2a7af171469553b785564f5a9c1c31b27054b161b192c492174edc48554d789c2535a6dec5c71b79526601f9498a587171496153ed8b824fb295dc547257523f62a388fca9bb174ca6e547b8aa251ea9b4c20d26d14ec636c93b0a72f0d949cb53798aca4de25b3c1bd16cd4bc60e691f0a49f15949784d298f46493a5bec58716f9346e68d8d28a9bb010c1ec54db83ae0754a6cc391073205341a754d78b9e0f6aa6ac525086d534e2dd85b9232e00b41fc8506a9a3037408554cf884202cc24553598dc24d62a66c5e70bd21e32a65c68b057a1b0aa0dc5ed2835532636682e0a98f053c29d54c58f021dec34b9290a98706940ce817aa827189421c406180c206da325c0a70c9611fa82bc2b105423d227bfcf7f05460ad48304f7fa8263e227a1cf43054a0a8c7bf4f439e860ad482b54c1a4ce460c10048a3a6560a5243ec8a310f952fe2c08c5ea97b0d4c1ab8a78856f09cc15b54bb8caa16f2a5cc55d083a2dd42ca819b033e14f43bd91a28ce318e43c98670a96f1a2c35e54b5811a14b421b54b38ee61dec3a954af8f3a1c1a96ec58725b952960e283c0a943133427284e3294a363298fc1bd263d5106a208cb697cf110423a8be69baf36dca2f8d3a9b97348c0d181ab0bf652846e58ccb089a03c4a4694af02f617ec2268dd702c2161455754af8f0e1dd42c585fb28b236ac6ee867b296a36ea6e5d4a1287e348c3c387750b1617eca5794b3198e372c2269459291a369c6e8867b1b7252d623a866b182952ce69185fb09e252cc078844d28924b7c66154b38bf6348c27885850b125154a468c3aa95f348ca5784c709e252c62c28589187552be2a0943f0b0a068c0d585fb198e11340b080f1291a05ec55754ad8cd611d42788c1ea9570af414954a981a60a8c94154a7863e04e2a52d43f1b01528e1db9432a943348c1f385fb080d527e34586bea93b16142c58c12a937171c30354998556078aa4bc2a305623502692c3b72581347639985769a37349468d8d230b0a162c2fd8d2f2892347433584751859349669183e70bf63494a2c84069a4b17ec654844d291a03c46928585034606ac654817b279952561db832ca91f09241a6548da8ea13942669435287e522e66d947d847e37baa3acccb047e3772a1ad47d198d5046641823f193d4f0626f84d31b8d4b663aa85749a2f16242c58d16a5830b9419652b5834606c409b4d23a86a348c909c23f1b3d03d6400923101e9348e2c58589254650d411f8d2e9a23035426680f8991317742f085df24263224a32948d0bc2177c9098c891a46177468c82a30556343c9608d10a42701ac0d881a325b25232687c5890b16343a6acc2a31a89348e2ef85e11ab2348a6dec21303c535662ef85e12916484c6de8d59256a51d26acc5df0bc2484c6de86e70f0617ec3ba87072916523c6ac945502622c0c1098c889ab3177c2f092131b7a3564a4785dd01e206c40d18137063610049e052c180b6504295ac6e70b32167495a52138bbe1784909943f1a3d484e960948b292a17842ef8c890b3217742fd80350426078c40087cb24261032a4ad48f0bbe17842ce85dd0bf6100468c926b00b6504416c8d4501b209f440c9231278e)))) (q (q (ReplayFast.packedGroup 6 0x21c4425563d8d0e1a143c6563b858e1c0c9165387837e1e649c383b4ac7306ec1bc809702d158de392834eac6b1c642a28738ac6706fc1b783b2a5f306ec97c56318c3619ea943cc6106b22e9a053c0a7250d58be0f388d2ac5b1b4c36885bc864f1ea4193961e819306fc06450a5a12e429426a907cac5706fc052879b0c86125c3ed562986462432b13c6d52c4b0fc49009623835a123ab10c61b285903269cc80c8ac3f0e1ca52561b8c26586ab0ec7230e3e1de4a5786b52a3e0fdc8f7561b8c3247bab0cc79d0ea5585e1f89374ac2b1abca5756138daa141ab08c7a70b1d55e62f9878c962f16942da9578960b2c1458b560fa46e05ea2cac7a70b29583608180ff07524a840db814b25fd55e63909578962f071c58186a3162d582e0e9825aac1306fc1d95607a88e0eca8a2d14522f2146c8b34135823204d207ac03f01ea078ab02c689097953dea7b83b4ab5306ec1bc809716dd207e3148430830f0e1c19294a4830b061c0c2881e866720f441c8821105a0ccc170557d8ef61dbc33d55718c22185c8f75501824a4d648da936f2a01219e30a860f23dd1f766e58cd281fb073407bc7a7235d001607e800501ed1efe19583250d85129e1e4841910ce1efc00784a70fb92ba61ac8a6295bb2994574836515b92eb65d6957caa2b2c34589854d14d5095e3138256a9f71c94ad454e78f2e55c2a6bc03729ad36f601a8dbc850b1b6c14253b18e52539a2ffc7230bfd4de63709514a6df17dca7d5335823e4ec25c1c72b26f12dde1c2936e8fc703543f14ad787524cd2183cad7060e2ddc5db4307860e0c4c5c14b7786162dda7dcd0a104123ee2b01c211040a3fda879c45b08823afa77fd0f3108b211477f5601a12208247db55ffabfe5804229845b1d755806760846120f157fe849908308aa3b2a7e0c2091f813eee7dd8209214d405674b9014a0474c1481182311e153a6611f82331d313a5e11e8e96a1f718942185037a06e3c9a77fceff0886115487d4eff9dda10f477f4e97847e08cc74b55fd84123c22afdcfcd041243aaaaed55d236957e67f5820922a157de09581b6aa9301f4aa455f58bce197aaf9c3f126b13e4e4828f3309c613247c94fc7a1be08247e355f180b65732af7c54b18854036118900ca7ab174c02193d4abdb43b41048fceabc344741048fd683e701540f955db8b9e010427692b30d5955269eb954924a93a7e74f95e0aa934f5caa481c9026d55263bd8773059255225c9d5db060e0c4c5c94e1b9c36084c1038ffc91b32364acf55eb85024a5a12bc5f104ad3fee7978ffaa60b08cc98255bdab7a37d2af4c23b1d492b5e5798ae306122b5aaf3d5e7041e081470f55e79c6e081c7df55e59d9608c480455bd847e56f270cce57041238626fac23f1be956f610395bcabc73fc41038e509dc739641038ff8908b211422d84531dc5578681782311e39577e22d84411df157762498c2e9cbf57747ff82071cbd577610982091c3d56769eb9254a67f567499f48d991b2566aaedcbdd06162deaaeccae515b20c2458855d786da2a8a311c4e707b9020e0418622abab133426f91649f1b139426e84cb1f19574e2728e08aba308ec1178e829c37386c1048e5cab9f081c74747bd80aa1ef27decdf30412380a71ac0d509ae4a0a70ec5c722f9384e7de8e130422081470e4e139c2638d27dec20f0426081c7de55cd8be247b2ae5c5f104a247b2709c2091c2557262f095c784124c9a714c67f0d0238a2ae2cfbf04663e9271dc67f0d553856ae28e3b04123852ae2c20704263f2aae1c6bb2b85501e3bd87730eaa501cae1c6b3252156b61ab95acab830ca4385534fa69e56fe10982071fdd37d61198df4ab7b08cc7415037846240da712ce251c093a7e1198e9e80df173401a806eab77465409e55b9845e4382adbd5b7099213848b455b7a2ea13548b055b5808213b490e55898d2a5622ad9c5cd03c501de01a8076ab630b343a882d2a67f4cfc54555af8ef61dcc3aa94070d6652ea99fc36117314b8e0b3933f25c556b60a19340ab573b2c221908aab530e0c1a655a7a1c208fc76c55a5847e42b2ad1c23f1db9405676f8231202956869c284beab3f1e6c1da556d8d9655b2acec36d06aa2a0aacdc79b0cd956663cd866d11b24b8a9ebc19d035a0332983c4e127ad13ce36584f2a1ef0f341e58408975b2eb41ac837115052eb65d6835715851cfe983873e945f06940d680912329207e40f94c88edb0e74366830504e61db4411883511cb5324199c18d0665111622290f711ca118c22f90fa942328bc1bb8a10905f01540f8481f905e207aacbd2810b7956561ae835f1519564e1398ba6aaff1e64abf5591892a30b29c3d3f7270d563e1588f88ab1b42443739094a11f423cac5d1550dd245425cbc719172d40f67a882a32079562607684c2a4cb04149325587820a0b5aaafc2812abe0d2aac2c69f0d422922504ca0906d60dc44fe4a0994120da4511558387ea01a2a99c77b0f0254caac0c03b1cf155fe3c88bde87631e641d8557d95162e641b28bdea0c30a84830557ba08e0a9486855798d861d4aabbc5ef07f955d63458292aae702bc24555718f322f6aa7cc79929f155be03195609fbb01440278fdcaa87551caa1435386a60da41b58a84aadb1b345c7556b8aaa15346004b358d962cd2aa9c1bd06d2) (ReplayFast.packedGroup 6 0x32642728c848b37340c2728dd48ab713742758cfe8ab3116466a45578aae00c466c8581259a34246ed86e709ca143444588950f66200c9e78d9d10a610040178c9d04260ad48e7455799b2170c6c48cd508aa024e0498dda8a2b160c2bf858118aa0fc46124165842619ac2c1849b10ee21bc43a8803118e23046de860d0c0e1a7c2cd863e809b160c2209667093621bc430403182ca3364018804c8943160c2c08c1d297e19441f1c7a50cf50cd63d286d50e0d0b8e37385810a29036e2c08bee80630cd43358cd501b605742d2857f006236749e7885d10b2215c40188a510c60f8c0368db305c6378c6ed84dd0ab10f8e22c84431bc60b8c6d94031866a19ac66a803b01b605742d28401193a0304109803108b2110c6f18db305c6200404fc7cb00ed00c60608583093a21dc3e687d10062002404f433581b616942df8583066a126c43688750f6623049e783e31b3a100464e8ddb04261b9c30643e38b06126c43988a502ba0f8c11f84a10c650cd619a845b08ae18cc66684a185660ad4658817719450cd62c18cd508b2110c6f18db305c61fec40087b310ea4f3c19a84a085c708ec1718d73056a05dc68443e38afe08fc66687350ab5036e2df80db07c6335433585570c6718cc6408035042656cc3fe87b70c1a1b9c6644557856a155c6514633880232e466485e58bbe4f3c37387b32879155e14c82a50216038465640db8b4a08fc06d84431b660f8c2ab82e305320ad41528d0910ca35422abc23f0ff61ecc9e78d9d0aae10041098c9c8aaf1fec3d993cf1b3a20043e58401193a030403b40db847e160c06d87fb10021ecc43a850fa79e127419acd9d04f703042008c9c81b716fc11f803b0b0608ec06d8d731abe0edc13d886d093a126c05e866104dd09ee2d2885f00da36cc1718299056a0a94684827b1aa10b8e01d91cf0462082469b8d2d011e505a0b2c04d0bae0594668427b809221920b2c5d7047e37a206dc21127c501360268cb5047e3622042c4571b1101360268cd90b7e160c0428455007a024c1ec884910de126c3358dda810b01340428cd88127160427086e707aa512c28640858b7e160c66a84530cd6126c437884907aa1384664406d8b0615fc6f6404d99b201340b2809300da327411f8c8080db212443785830aae114c24e849b0182211c42f96670b7e00dc43f85a7010a01b49ea82b5198a229c651408590a208f42a0884d11221f942df87690322062c3b08581010a13b415a93b70c72576c39b850f0fd902162c088470f66160c1f5885f2cce16fc01b887f10a21f342d387f9274a01d410387ef106216043d9858307d608f440983c30b7e1dac3b487670322065404282330c660cd43f3827b0bca208c17140858b021ecc2c183eb10be599c2df887f07861dac3b48191032a065c1198633010a1f9c3d880db0fed1fe62c087b30b060fac42f96670b7e00dc43f87cd0786169c3b58769274a01d410387f90c661f9c3f7c6810fde3314453d3ff19791fbe6788ce519c247f466e473789da0ad4002427b8d020a9413d4557acde59740608cd482cb16fc0b28037114e4864b374165993a010c90c4093909a22940498c9d1936114c27384168127024c27084e71ba9024e2df884d114a1dac2bf819103161d840498d5d2cde378cb2e96410aae1564060873702ca1fbc3364d5d909a229422984172cda03046664093909221bc42688a50b7e160c0498453082e59b424d80bd0cc208f415a8d7127aa083c5f98d5c812715fcb378de32cba590415a8557017a19849ea8737041e35cc5f98d5e809b336402684532cc621e404984d50959024e026845310be599c2d385bf0126596c1ea96691099596e27084e72cb559a645288910b02143c20b965b9baa37149ff8da8a84b090c13444178afe59a2049c04d08a6596cb2e964129ba214411e884d114a1f94330806b0afe06440c58197047e030c3ea87eb0c72024c65184ed0aae05a40024093855a0ad46748bf319c9013603585bf0ed6160c2bf818b032e1d84021887f2cde5974a6e9641108e214442f87e50f66373c02696711a1219b446b87d901861b1c0498231047603ec20b8d371ae63544a128db2ace331fc2d585a90b0615fc2be804501c600b403f84172ce236ca026c5830b02013402e83eb1b3959c60468089237521fe26a887eacb702f4b2d84532cb9596e05e85bf0b06010cb37965b07b159be22a8cd490ff0f6c43f84ad8afe160433f84acacdb160c24e884b07a959ae02d941a90fb15fc2c0867f09a259ac43e84acacd715fc39a84d10aad59a639a8556a93321e44454aed90065262575c5830b022bac1f88aecaccf160c2bf86210829599603987cd10ed4f3e2c18581279d598e42394dcacc30844a4c4ded8102105a257c04109ae0f5c43f857f0b0203542574cd99bda08fc66c565f81c600b2acbc3cb07be565ab2ec58329ba596e425849cac83160cb2056598d0609f2b2bc529098612fcb2ac6d926ad00c60188072aca70ffc2329572aca3125c5a9564f8d5e1ad4a5d564d874e1b5c3c6541d811e5072b25c1cd0b21183e30a860f0b79460e8c18202ac930ad41528f40ac8f22fc30156458dba141a9b3c33f26cd590e9958290aa5f1a74a974bf78d221a343c64bf58db21e34348850896972fdc5a5869f17e95906a6e884b093558fe2f682009097)) (q (ReplayFast.packedGroup 6 0x2dcc6518cf119ea110c036805111760faa5b9c583259a158c5b98c30809b160c018809305c613f45a38c1319b237646d884dd09ca378468392cd0ac637a46188639009932e629f81a50a060ffc656cdd9099637325a3c583168e304a634c15300592d1e27e89db0b0627544e98581183a0b8c049803119b231a46ec840d09960fe41fb8b471b9931a601884fd0b0627544e98581183a0b8c66c8c69096a32042de8b4708464f6a640c5810b064a7460e4c6989fa0ffc2c18581281230725a3c4b7096a14942de842f005a01242ad859a89fb160c1718cd9182613f4597cb2f09c213742658d850a4a35fa597cd8309aa139c6e285251ba913f62c18cd913b6304c27e8b4718621a743518c2f16a6294e194813a89fb160c4ea89db0812103c2f589d30062160460e82e3165e12d42de84fb09fa12dc66c87270afa294c00981570a7a2dcc61885ff10ea2a8c0858be51a522f045c88bef058a4a241b68c7897df160c2be813d24aa068451d88df093230b25c8c79d2b812dce2a080f10b06304c2c08c1d0322062c34e86a3185e2d4c30d8c2d020a0ca455191f317820dc49714a538b0627544ed840913a6160460e82e3165e12dc66c83f9182600b45a38c310d46294a5a3c5810b0630741718b2f13a627544ed8409081e17ac01884b50b7a21d477f8be4965f160c66c803105c6276c20784090bd6160460e83f91826274c4ea872710e614fc0d2815702a6141401686d5185e1a84529c10716a5276e66c803101260b8c4ed858313aa274c2c08c1d0afa304c45f8403165e294c281850110e606940ce81af023e126c29f842f251522fe45f8dd894a7160c6098581183a046c5294b2f8b0627544e987230e4e30c430988c694a73364018809305c6276c20385810b0630744ea89d30a0e584c3b88779093630bc34e8c3110ea2f9452985251089294e2c18cd9185e1a743a98c3090eb108c43a49db8b06160460e8401080a011c6ec8c1310a613746f085631862046cb0988c78d3a30ba453d4bb0912123c21481ad2c8a16f2447d3ab0a0914560d384830a7d0b8e2c1857f0b02229c1718c55184a14542f2c5030a0206b43c0848e8387070c90442e38afe160417185e50b0215fc9a682e318b62d1c66c42e3a69a229c66c888f14a6231c1f882e2918f03dc36a954c911f4d344538cd9111e1414280819d01ee0fc4463488f8b0615fc3b88781235e067c44791a31821223e4538771235e067428183cd0b1e493436e86d50db24d340188cd90afe231c2bc89db111d229e2bf8581114e2cbc5b9934d18b52dce45385810afe2cbc66c92530f4e31645a3c69d18712cbe4538cd914a60fc459780fd118d2cbe9a688a694a7073407b91af0ee21dcc3d085072c46231a46ec37101324d02463c5830afe0b8c60848bf89c2361a453c57f188615fc2c18c250a2a4dd4597858118aa4d645c8803119b2229c60088bf18d212645299573015e123c3c086250a0e10dcab7801310a62c340f38d2109c2345245fc5150b0615fc612858118aa194491384892c4e06b4044843718d64804314869d0d421dc46368b69250a1d541c68572914f15fc2c18c250a2a4dd4597858118aa4d645c889e507a2533c44a81ad232e048c24783e12ac210240228b0d114b079c7974895ac8a48043c086d90912223e20f85bc90e721cc6bf84ed19f521ce26a8872911b12242458781111706b4284487f8912122c3bd81a70a7d21f62c08c5d0b0255cc43888779496158c24c8bf890eb158c233487389b233b2438c48909161dec5a3486f8a6e14e43bd8b7290db056498748618afe310a42dc5811875155e2c185810aad208e51f849918791fe65fe8bff0d3a2fb2171c5830afe0b8a3fbd53309111c9e393872b0b791fb632891a28fa318dc6f147b1810a18ce6c284531bc5021622880848bcb03f462c4557981e308434e8c228a1f294434e8a4e8a1b1e042408508893b211c43c84ed095a373a24dc5e90db216f220bcbeb0d3a2fa2171cc290d3a30aa0b2c24926dd036e22b845b1999024e66c809304f619ac2e185fb0062160c06d804d05c6059420b85df279e215c42d88c110e2180c24d86e70939105e6bc8d8f07ca011c20642e38cd6160c22b849b10da21cc3d988a5279e105c26e8d9482cb170c6ea85e51b31036e66c809304f619ac2c1858102ca143c06d82e308ae21f46e286e709ba126c3f6850c8a1f16046c18d7f0dce132c3d8850c81b70594049866b006233642c1804d01b637146d48465259a33fc26c84ad10f621bc24e849a81b7024c335804d0062336406d84e5099633ec6d284652599036e66c86e7012619ac2e180310b06036c445888f1122223443c8871117e2374256849b0c0610ec2ce92cd0d520ad467d42e39baa372426587d082cb3364049866b02ca160c287849b10e62244171450f812609ec22d8cb50126116c22b866b009a33642e18ccd197a1494ac48cad054a18ca0b2c09302ca127622d8cc882cb024c13d8d8302ca100464c416599b2024c2e1816484f719ac2299640812733642e18557087609ec0498d8884f7376c2ab843b19b2160c13d84dd1bc6119466a8db300da218442a886f0a1d09ee2ab843b19b2160c06d888b111e1ecc43893cf093a367413d8cd48fdf011c42947ed90e2223a3e8cdd51b92036c3d8d49909591cde9778a4a8b7f) (q (ReplayFast.packedGroup 6 0x2df42b3933702f51fbe01885810bb217542508c5d0c7236246848d73266e05dc6e784cf1bc518ce2c08ba716ca2e3c14882731a9e19ac6a8441793c2278c39e854f17f21074927848907e61c9a1fdc58106de3182026c417033e06b402683fb235e18ca32cc6512c7a142435e46338afe31ac36a920087f7013420b81ad033e00c434c87690afe062c3b086e507f6279c4f283f11046480444a85e50d0a16fc9dc86bd0d8617ec09c8d2905fe203c5ec45bf880e1fbc20645098baa19ea1fdc417033e46ba026c417033e46bc20b804d0c66142432c852f0912149421486dd0daa1b840d9857d006258f42df83fb104717642ea84068b7f00c434c876903161d842df80170b5627bc2ad899110a61b0c6948407137217ec184880f876a1fe69fb86f28b7f0f3c01885bf114d1d5e6ea84591991196602684170a121794297c77909f61452284c1b3035a15f43c683f10a1214bc2444633809a10745ab45bf8bb21ec22adc5ab0b761af22abca0d09322c3a042c57d010a143c3c6852b0c65143e63d845318fd13f6b378d88895b00c42be963d0d7a1e342ea852b1bc2361413d8de2893b175435e44478d1248f220bc04d088d1056b1e86890d0a06bc28243fb879e1a2429285bd0b1e27221f5cd891bb6132426d8dcf0a4a378a171c4530cd6361a049c0310bb210546d9843d1b1101363c08b4e80630134929804d2c960b8c02680310f421eac90680930ed6160c0c5855d0ac20fec5dd8c19182a2a745f0863707d50fee171804d0aba00c43d087ab0f4e33642c18417093a18ec2c18cd9009a1e9c3d080310f561274906809307f62f1461b8afd0ed6062c18988d887f7160c66c804d0f4e1e8401882e30aba105c3d5849d0ac2483404983fa893b30d434e8c32882b11042298d7c87f71dac2c1818b0d3a18dc5e18aa707d70dc4acc403180620c763b987712c4901b62d785b307f6229a018c04d05c633642c18581006201b43b987a70f561e846108c6718c652e45fe84990c6e293c0e7848d0b2214946e7940d1bb501b6929804c80630134171803119b2160c2c0831d07d61a74036858f235e157c0cf8c23082a468a036ccd907d61a7418e804d05c600c42c185810f561e8461194b917fe01b4246841589fa2cba1f5c5830b02303c171804d29720c74906809319b21d9c0c8818b0ec216045e38bed24a61eac3d08c3d1882126431b8a3f015e073c246848f0b2214942a085611bd2376c55583ff08060dc46c48c9d0e7e1274a6b431d8dca01341718cd90b021dcc2c793930aba157c3fc85570ca2208c036c6e50d3a143c24c8c64809b0b8c0188cd90ece06442c0804d00da0fac597875d095a0f4418e83f107e6278459687270ab6468c3b9865118ba16fc62f869d0d4231845b29549082a12645fc856325d21d5c5d38351101d16fe3b98781165e1d74385865125de166e195826c8ab71604026831d07e227841f984ad07a20fac0188cd90afa06cc243855b24c21a342cd8b650d421a8ca5f921518c1166e2ad804d0166160418e83f113c212b41e883f501c6041c016455b835a067c1f5831d19b2024c0368a7b117d0c7625683d1009a3364171806d07d62cbc3ae8093117e00c42be8581081221c4244848b0a521e043c48651033e06b4059920110fa27845968c6129761a7435184bb297e2d94945831d161249fc4528b8e895b3364171806d07d62cbc026887f19b20b8c03683eb165e0134437854110e603c404988bf006216041e683f107e6100c4f087270a2a14fca0c91a3157219442ad8c5d18c21c5443b43eb809a160425683ea8ab716044f0818b10da468c5d38781297655049b143eb87d601342c0859a87d7013417180310b020f442ad804d0b0212b2036c04d05c600c42c0806d07d612b41e585810ab730ec25a89dd114d0fae2c0804d012601b466c83eb0ab60ffc2cdc5e51875156e2c0840d095b0fc461d43eb8b061604200840526ea366c6e684ad10f621541f491cd0bba4bcc693406d8126336403683eb080a32b2036ccd900620b8c02684fd00da0f2c049855b0b360ffc244957309161e0420a81ad016602dc900804d0ca20f2c17180310b022784a5d8c5d097600b424c83e117f1166e6ec84e51a0d156e27e83cb0b02012407188530ab621c41f883f513c200b439393188ab7038c02485810ac61594085855b24ba3184346869d297e0ca4386870b07fe1dcc244455b87e22d3c3c08488882b160448d8a4b07e212d445343eb99b200c4171804d09fa024c2c0841510de4b341f5859b099637342ad8c948b37013404985811bb232642adc3ff2ca603042f28a4a89fb107442980490ab6166c2928415882a139426c8dc4882b33fc2658cfa87d733142658cc880db0f2c02682e3006216042d785b307e619644538489091e10740578bf910a6292c0238499081a184462e404d990213f402683ff0b0600c404982e30b0230744e989d513b62d1c6098cd90afe1c9c65c84b50b7a187c0368d95193236a402883eb10ae218c20a84411bb501b62c1803105c6336427e89db1826013426e806d0b7e2dcc64d406d8b0600c404982e30b0230744e989d509fa2d1c6098cd909ca13743938cb9096a16f430f804d07fe15fc0368dad1b32166c02883eb0092215c429886308761052036c583006216041718cd909fa2d1c4ed804d07fe) (ReplayFast.packedGroup 6 0x13403687af0f421e9c20b80310d161dc434c87670afe062c3b08581082a316c5e98c592c96150429783b105fe0c242fe8b8c8a5f15fc2c0835106e20d6455b918917490ec639e9313076101b620b857f009a1dc43b980310d12160462a83f100d9105e0188689009a1dcc3b787710b02145420e84170a76531c0d2852f0b1a14143ab8c3b157215446e484cd0992340c9648d848b1b14bc026876f0ee600c43448515083a105c29d81a7091e16041f88bf88a5f01343b780310d12105c29d819b0b21105e02680310e961dbc3b986890a2a10743b3818b0ec2160420a852f17f215ec20b873718b9105e6308c3b0b4e1dcc34c87a50f5a1b045ea93b1250e105a28ac4890a2a468a297c415009a00c43a585410d121dcc0c887610b021eac3d794b90ac214bc244848f015e16343e88bd717f62aec46e8a4c8fa300c434c876703161d842c085e515262ecc1b883b3262648fa2f2c0310b02126431b850d147d16365288c6509322ffa297d4b9009a00c43a587ab0f4e1b042c685610f5e105434485bb0b7216bc3bb87730ede15f42c08515234614b421581b7050a4654083807b02760b1c8f49503081e17943f7866b0fa214bc62047ef8b02143472f8afe8fa300c42c0866b0c6e14bc5f645e597ae2aec6328b0b06e23852297c68925920ffc6838dd9099a3732286c3eb1bb6373c96484cd1a11105602680310d121dc491e406d9116123a026c0310bca0134344806d07e22232036c031009a1a242f2806d02361432036c57d082901362f28031009a17642ea9352809b17943e8852f24a601342be89dd00d914be1e883cf079a1fda036d4bb00da229c39385bd0852468c0d9852f0f191f46929804d10c11796929804d10b512161f885e487f72f4c1898b068387116c042c4551b11013692983fb0dca0134018857f0b02315404281c3090a2ae432c86bd0bb21ec45fc841d08cd19663438689298d12162c08c610afa154c63e86590b0231842bf8c5518ba12143e88bf8890b107443786892a261af20e1c04d0b020214630857f18aa00c40e185d90baa483c62e8559090a2fe22acc41d08d512b60ac886d098221ca0e1c54107f61b9401880850d8201342c08c610afe315434c87670d7a1a1c34481c317f2107497685650a7e21b45968ab9034e2e9c965836518ba48fc47f88f9050a20844068b8f12122c220e1c031010a0fec37286bd0a821604026857d087615ec2568853008e070c525849918ba194433d963d07fe06cc24744ad8afe16040268c5500621a2434394190d0a021463083fb0dca143c256865118ba121631b84fc810b15fc2c0804d18aa00c42be8723090a15642b18bf9010a024c3f791a3091206cc28a963d24ba00544298efe8fdf16042bf8c550ac62fe42b38ab9006212144f089e32b5e2d94079887d25923bfa042c581009a15fc62a8031090a15642b18bf9010a175490787ef18b902162bf8581009a315401883fb0dca12142ac852d0ac62fe42b38ab90e4621fc43e92c926d60d2c5d3808516ca0d746b284531ae502162bf858118aa10a439189e113c600c435995af010a16f243fc57f0b02013462a8429006212142ac856317f2159c55c89e113c603cc5b286b32b5e16f43f78c5d0c2219ea042c57f0b0231542be850f010a53342f9867b091e31740578499149521f6684845b194515662bf858118aa1c8c3ac44858afe160462a872300621d44242841d17f2128606d85591bc51216a8e868910dd0fee02680310d321d9c2bf857d0322062c3b0858124a631544f189e1297e0fec55c84a116ca03cc24283512a623184391964f0d5e1ad43a8887f2a3a4cdc2148c7510f921fe391964f0d5e1ad43a891b12a3a06a4214887d83061e323dfc1910ec20bfc099955301823212242d2530b0201341fd8ab909422d9407994bf0afe3154018857d0f7e31e4674933710fa12140e4812d1496323c0608cb090fb15fc2c08c55171e464469f8273174e21de0ac88738e5e0d2a242c6d7253e04643458c0302b221b48e98485036d208e19588708f7f0ddc1b48c6117aa1abc35a87bf10e112869298581009a0fec55c94bf00621adc1948c610aa61284411837117aa21c60e583c09047013492994bf0b020fec55c80310d6e31842a984a113c61ac44f086b929760ca42bf8c550d321d9c3b0873d1ae2240c2bd8843083a468c0cf80af0782292cb048bd48943160401886b718c21a643b381910ec20d4439e890111f2240c3f8882d10862d9c5ea837b174e58e498e8a4b04ba2cb21fdd253009a1604a5f89e113c615fc62a80310d321d9c0c587610382208c63084a10d721ac419394bb17aa0fec20bc4170c67240c42183b28943494c0268581006215fc62a94bf0382208c630814f16ca18cc43888730d8a12841b58bd506565292439c5810d161a1c94f834b171e2e9c1af82731a7d21c602692530b0200c42bf8c550382208c3198c6106a2128436286870b02494c02694bf006215f42bf8c5513c627840e0882318c218cc1a884a10d8a1a2c94f8b8f16ca493ca0c8bf90852060c3f78c5d0ca258f48e9959318ed1fbe2c0873789321cda250c0310b0217642ea87ef0942317431c8dcf09ae3622319c1c10afe160462a814f297e00c42be868909824974362929f01ce16942ea84a118ba18cc397834f26fa02e4a9a4823829e))))) (q (q (q (ReplayFast.packedGroup 6 0x160c0268c1d006201b40cb83f701b60ffc201811b0afe30944ea89d30e4e15f430d8703185a49548f88a3b034212648d98be50c4a11aa06dc5810b06013460e80db0daa00c42238583009a304c2c08c1d01b61b54036857f184a27544e9819707ee1c9c1fc8085154600c434c87670322062c3b0923d096e10bc07884a1081e0124246810b0d6e0ca416182cb186247cc1fd44a181e2304c55189d513a61a640228131091a042c38786b705860b2c3d483fb186110be2c08583009a30742bf8c2501b61b5491e84b713a6065c1fb806d13aa16f4609872707f2021455180310d321d9c3b084a109fa100403d802d085e14f42a0850d0d6e0ca4618870f0f522f045b38371288d14362c1804d13a6160460e819707ee01b44ea85bd18260214551857f184a00c45a986c501e621d443e8be489fb16042c1804d183a046c0428aa314a604dc09d8b53039607240798bc10f7e28ea250c48d00f648da06dc1970b02160c0268c1d07f201b44ea89d30afe309401880db0336069424684a10d8601ec08393a889431a2413dc6850a09036e2c1804d00da15fc61289d513a6160460e819707ee1c9c01880db0a7609ec2b186bd0d0a48f213dc06d009a160c2bf8c2513aa274c2c08c1d032e0fdc39380db0a7e14ec250801318260214018857b086a1d2c2da850f04f61b0a06dc4a10b060134609806d0afe30944ea89d30b0230740cb83f70e4e021455180310d1216f427e853d08462f942a880db1bc513f6018806d0d121b0c35e8583009a02142bf8c250a4a158c5f2827b108912862c1804d00da15fc61289d513a6160460e819707ee1c9c1fc80310a1a128420742e385c613f2287c583009a2f942bf8c252ad219ec2978c2c8a1b214c286853b07ca14fa286c689096e1af401684af8ac64c62250c06d009a160c2bf8c2513aa274c2c08c1d032e0fdc39383f9006215f4200807d1476128434484b709f61af436185bd005a21d42178be50a7a12643a58751185a143ca03878c8943065c20085810b06013460e8c1300da15fc61289d513a60fdc39380310a7614fc91e86850d7a158c1f582e317c912360ab8c68832f01342c18581183a00c40cb868526ad065e0268583010a01b44ea89d30b0230742bf8c250062065c08d96130d7a1b0c13d929d10a616f42b1842308d909ee2c08583183a046c55183e10092011c5f281370276072c0e48bc114760b1c04c95d71961065e026858300da160460e80310d321da40c58761080e4d642fd8b870236584c57d8c2f0d7a1b0c18586f31a5223cc9fa8bc0810b16042c1804d183a02142d783f7091902160cb827b0b0601342bf8c25010a15945f28c1300da27544e980310e4e16f4344941905c614320cbc04d0b0609ec2bf8c25010a15945f285671862150403680310d321dac3b387610b6a1af436283271782065c20785fb0c3630b431b8739243e566a246c583009a00c42bf8c25010a159c03686bd0b02307420bc6d526ad065e0358583009a00c42bf8c25010a159c2b28be51862150434c87670ec2105c22984550e7224043ec819700fa28ea0cbc18b032e030a20bc583009a00c42bf8c25010a159c03685b50d7a160460e86d50e5609ec2b28be50afa31ec03e8a3b093230b432685590f190b8e22d8453196909ee036804d0b0615fc61280850aca214c02380312592160460e81c38236024e0e08136810b00c402685830afe30942c08c1d00da02144e9865913aa2e0c94e85bc810b160c02684a117c901b62c1804d0062176403687b108e22f92036c0310baa176402685830afe309434c876703161d842a08093010a2f942b28563154601b46188bc106e2581a042c0310bb2070a036c0310bb2175402680930b0615fc6128aa304f630b40368c310ac62f94171808480db01342c180310baa17640368093154609ec616857f184a14942a087670322062c3b083790c72027439f8dcf095e362213dc263012e28ea049ccd519a209ec65a406d806217640268583012611ac5f2404d809a0c7403643fbaa620d2c5d6406d87f601b402687730ede00c4246841716ea10743a591a30a2a1af40cf81ad266e1c0409c4417891a160420b89e113c60fec036804d0ee600c45fc855918ba126452580af25e915663d2879f0d79123620b8581009a00c42ec83fb0ab22fe43d8874b18c2024c61d863d07d5105e1fd94b9009a1ebc3d087a700da00c434c876703161d842c08737082e12345d98bff2c9615042b086bd152617642ea858d86e20ec4203831315d5123639b83fb297201343d787a10f561e9c03680310b021af42ec85d501261ec42b0848d18823194297c2e307d5123601887b10a4a1a643b3819103161d842c0848d07d618dc2298abb17ae35fc6c18371099a54c2246c7b10a4a160461e840f00fa179220bc73707f652e402687a10f561e9c3b980310b02318c6338bfd093218dc52781cf091a1644292850d187d105631b83eb01250fee026858d0f5e14bc20a806d0afe16041fd82ff082d1636026857f0b021632297c04d0afe1604297858d863a3152297c4150b0201343d5857f0e6e315c3d78bd30b1a00c429785d51bd218045834737863a01322c6c0310d321da40c587610cd6203a297c04d0f421054372806d0d7a00c220bc771023607348e48138882b013418e857f0b0231543d38c5880db) (ReplayFast.packedGroup 6 0x2e9e0e0937c974b0704a9d4b9d8aa62a525c8d095055243425c7cf67056a43ba425c84b093d2e3618f928e970f46ec0bd4b85a1fa45542768f829707023421c4b7d879a0fdc9f288d896eb1b84aae4b738d121b125b7cf9b054a3d225abc76f0d2d2d2e3ce870e968f14942ba45db8d72176a59fc5a526752cc64528b2f81da46d2596c7a724992c8e15584e312052c7e3ce86c49617047c46c4b07810e02243174b058f021dcc387442d816610b257fc6af0d6a16f257ed4e922e12bae0e0960d0271227e44f8abb95763d7c2708f689577138c27290ba956f0ea4058808d036d2aa63d1940e954f41ec2659084954b3ddc26e8f7095432a847cc84e11f452a8627184ed22e92a7e115822714f718ac1a54a5182ee042a526c5f30daa0ff2507c455007a0f624f3c3fd0b5a10e24f1d2b30d5527867b984e522392206440827e93b712545e049cfa96e0b324d8c49515f512e61e683f7023e12e24c8cb1f141d12e628284b90b79242626687e2885b10b48d149038ba634aa473c6512aed239605787ec91bb046c46cc6d50a0922fe2f688a6917715bc23848b786162cc2336d21f0cd9229e08c9502800b48ac00248a58dc254a244ac5252b1104d60e581348ed342c43b48ecc84e70d7c139935d27224d0a105c5e10415105620a92a290f718a4295843690b3023c316822a8c632fdc26143c989e2177c1e286e7099619fc1e4800b07de21643d98855116222e43fa86310d490f2633f85df0b9213c437384b110f621e43db88db283d003e1e4805109e2003c44184b0911f1764362488d8a4a130a445c2a505660ad479f487f90fe0a8c158904e90ff3da41508f4e90fb0a6458248758dae58a2439c50b0ded1d0e1bb869f0e8521be0a1836502d121862a68b6e90471ea4411485b8f460e2c59148318b4a16d43624353a7860d4caca8a7e903b2cfc1aa8b48903701049f7480f8b124cb23fbd32b052d1fbe82181c68313093c8f640cb808a597a062c0c50312032a3e8c795028a15349a047bf884654723d8c7292a951dfe39292248edb168c2d786c48ed707f40fd85ad29c11da611c900a8ecf06940bc410d86be04323b0c227010e558a3abc52709791cfea968ad28cb319647958eef08a63c3239ccb4b2a5e303239bc9b3136200b238bcf110462409a10ac60104291a161e58efe8cc7116422b8eec8cb70364b2c46598cb21154230915c8cb3447c22d91048bcb1e04af882fa8b2308bc752458d8b5216e44a689cf138a27344e889c70c021a7435e914485c7114c1714583ab124ee4167457d8c724c522acd5470a0a06dc071939c8a5f592482982a31eed145683e909709ae3d62287d1f908b6114c773450da2b2110c8a144fd89fa577c89b844f1e0913f68a98f1d088644fa250c5ad0b4a1872234c5b10b521872223c5b30b561872217c1d52c1510568da8ae687f74d649b7937885070a0c17a43eba67205e21d8ce99203208c477643338bc2181a198c3a5074e0aec14742e387a623d422a84511e450b7e02294d102da46ea15bc2b71f32444c26b9160856f3e4427184cd2215065e35b8b90832b10146694191899a303a0c5c469199d061606a84d90cfe12ca086c30504e61c6c3c8869f031623e439d810d106208cc198410d8d3e1c6c3c88273060a062c47c873b0e7a150436688e70de617ec40d82b701e20ccc0c288b705320b64372882105be5324104810d032a1db4320866303220744196927c83232c3c57287ad0cf5061618282730309062e40e882d11c903de2a3877f261623b206dc37f24c501b61d4865b0f19013616582c7027100c60368031032203dc042855d009902160cb85d90b22163c0cd87a72792036a026c06d01ee13f40cb803103221764906804d0ece160c0c587610b0202145de8a9f09420faa042c0310322176403680f710a6004c026842f235e02143b8876f0b6a1a2421a888e81ef01b49a681910062176420a857f0b0601340368581183603dc42980472592070c2bc40f78ad207348d780f70ee2111c35e419180da483402680310d321d9c2c1857f0322062c3b0858107f6306c5df84150a82143461581cd01ee30a460882e30ad62a841b89531076203c417f811b24f90b8e02685830afe0b8a286c06d009a160c2bf856905c70b8c5f14415ac9601b21fdc06d039a105401883fb0baa01b40cb920d009a1a643b3858303161d842c880f70a8215741718baf17d616345f4441587f601b427e8197009a160c554842f0b22165c2ae8aa5153a1054547442f839a01b21fdc06d09fa065c906804d00621d9c2c1818b0ec216041fd842f177a128454f44fd8ac21c5a250cc23181e1a642a9837101fa1b04610828507620c245c2442f80621a1422343fb80da00c41f5c1cd0109065e3d0855f0b1d036e29d876f0b1d02168d7859101ee1d2c35e406d809a00c42c1857f0b02309460e89d313aa065c1fc80db0806046c1fd85050d0a1b549a4806d091a041c91b406d8b060134018806d010a160460e819707ee036c1ff8aa302360fec28286850daa1af49a48d291782274c4ea849b182615fc61287270a7e14ec93c842307d653ec3a88be508a62e741ab8d6487f716042c1804d183a00c4036819707ee036c1ff8403023627544e9857f184a15f434484fb0b7a0fec9a486bd10ea2f945f782c9026e068494443fb8b02)) (q (ReplayFast.packedGroup 6 0x48ba2dbc7790ee20dec2db834a93031974ab4497d871648924bdc0410b9e485a4bbc0190f4a186c7e949758492099a4b9d293160125be2f085c704121822482c7810ee61c1a2fcc6d30bf1009e79989051f26009a4adc795288e0eba1b5c36b1535255600c87290e5a183a4a7ce291c5a1a0c72a47bd8bc61ef24a6c4e1099644224a4c4dd09b6131c88649438a8e154c636493f837a06ec516493b83ae0754397834e815f02e40578264926f14fc29c87230af524ce499836b06d22ad2499cb6306e229da497d3bf2a21246619582668d9f0cac137455f8d9e24621e5c5d3240d006649780190796157a00cd0f704d200641d59432925f01f487b492b9bea3892412c8250ff9249e3d487a504d524861cd814527f524761be94a48d0b072c18f87a306fe0f020c6c4a509ea063493a455f8d0a157a3dac7b500e92266365889911d92466252952691a30df4248488b876e4052437c76f07812186a90925e905f13348844815898e3db2403c3710fa11f6e55384e10992427239bc1c102f212c60d281388827144c27880d90d06526425843cda1b6132485d43cb87960f34209468587960f344bf8bfa8c7720e4acf45ff899a138c85945b9a7a658222d8c7190f2a1cf22d4c097268115b6734823f1e9915ae0d5878c8ad3174ca88456185960e62291c2db0cb6205440380c6892305341a3447b85660ac47cd4469a41a15d2209c61b080d0f461038ff6879f0a9490e417d8ef21dbc38540c78bc620ba015c3ab04dd009e7cd84d722c500863bc87548033104c063817d04ba270400c847b08d226f424889b5079a0f3c1ca86392182431423a90ce803311ec20980c702fa09744e08469137a12444da89330056008401383cb00320f3c1e8886d136e148c235873688f7031c0be841304ba27041bc893288d309840634413818e09749a689ba82fb031c13080c704ba05f44e089bd092226d41e783d1082621b44db87db136618e41e7913a882727044de87930c8626841b187db1366124c338922111a226dc4598bd30a8224720bec0c704ba0f3c2ff89b7092226d413089bd02fa26cc31d913a82fb0f2c1e7856f08dd031e2488bef02fa246406384690b62097c2b485a912ea25f424b841311ae25f44ba86430ce226042b6855e8827125c052886b08f625ec2b58561082625ca2d4c1d912aa24642dc85a90ad615b436288610d0a2712430c3cb079e21844fc89cd0d4618f4a72486190c218e431d89d090c31244611809b12991fae445887e8fb70f2c1e7846a8ad315a42d8c25f05b234a448c85410fb60e1c0e285b900560c9408282cd0b6205e23edc491126e250c49f83250fd516363cb80a5092e190c30087da88d32fbc0be80c708d221842c6892b070e0c94914899290c334a4234458d97de0c64063817d12321504248858d126e250c12f893f0fd7125c32187930ce22344459893b24520d441bd891d125d16365f78319064e0e1c2dc85a90d7a561a2afc3cb079e11ac77f89ca88d3157c2b4858d08d11f5617682008b1b0c7c4b781d9129111a612f8469294a48a43d489ed0b7216a435f89f50b1a0dd44bd458d8c7243bc83a82ad12f511a60e2825f1232150424885b900560d440b7837d052a16344c6899d132e11a44c2458d875204642fe928f0f06093c0db455f8abe15a649381d91241157e1e583cf0ade061c77f831f131111a624b87930c86306c48e40c797de05f4234825f1232025c0dd854109220f3c1e8855f13ae27e40528569018e1f543f5963910de05144d5886d13d115a61e583cf092a11ac4e6455f9232025c0dd8541092215a42af858d13b226bc052849702860d8493d458d812e06ec3c9863916c230344d14569929e30344ad455f87a20f3c43689190ad20dec2af8325245115a604b81bb03b226044bb87930c720de4430455f82ba0f2c1e7846b0aed11a65f7817d1232157c12f856913da25541db8491065634a4234858d13aa27c44bd80a5092e190c30083732b464be2438c2132b9d15a612f855f0f46246424888710a820d441bf81bb13aa269c4f68097014a125c0a1927a8abf2464248825f0ad20f2c1e7855f1dfe27322afc0970abe15a40dd8541184618ec4e389c3028a029424b80c70faa1fac0b483731a5225ca611c6851386125c785491987960f3c342846b1231306e90f86708d0b0f3c342493586fe208a48ec639275d16de0cd83c082fb2fbc0be81d1123905f65f7817d126916364f8879713d905f612f817d0b1a0f2c1e7846f088a58444e5458d830e2f4c1e583cf07a216322d8c14d052d061e0e2838b24bd05f612f83b7077e308c19580210b6211a460d81c5004e16dc614817d034e0534116825b030e5552614c3cb079a04c42054c2384be308a2c6c46f088a1632611cbd307960f3c1e8846f088a0cac2c6c4690b19306e18f8200926b2fbc24883cb079e11bc222894d138624d4052825f139a125c321930913a234a40ec89728827104c4bb4c0d814a125c321930897df26ec4bf8bee97ff1e94b184bef97de0f2c1e68bfb88d2101a248c65d09212fbe07e89ba89230f341e780b909212fb68af910f09aa45ba5f0cbd721ce08cc8084bd7845e08f481941878b7216a441181870d852f4e0a7934a978b19442444bc3838204140be4bbfa8b6478407491b0977b1a4425e43358c360cd25d9c3231679) (q (ReplayFast.packedGroup 6 0x1f463e8846a92af186c36a942c92a33a1c1048ec88ad706a42b5494588ae25124a6c4dd1299252ea6d822e84370c9410d47578d221d5a4a3c7232a6d04d618f81348507171cb30411d823a0a0a4a0c6d12c2919561c195ea885b1954216433181c20cc249ec031198124c60188dbe925b006412180172541247e2a895ee92371394aea4917816e560a3e8c4710aca10e235fc61b269109de00b821912e108be35f801704ee08bc96981d703aa4a5c4d2821903aa3a5c3e8490f84764d1c74e48339a5209b23d7c2a11e591246a12801684ef12440ea901503ae07541179297002e0864496836d04ee34a44cf449183ae075411792970f5e20cc248899e9067075c0ea822f252e20cc48b8e971d4920ce0eb81d5045e4a5c131894b1066005c0e981d51f4e079c0ea81d31f4e16ac2d9890f0412404c411861c921f24e44a347af83ae0754117929709221ebc49886bf106734a413b47d183aa57a23d7c1d506c24052248c1d703aa08bc94b890f202908be11786be843b08743e8422f906608bc0eb81d506de0de43d78491126120ce11781d703aa26fc35f835506da26b424889408f8f21041d6471390c6020a336c11905f90b7636588aa845f19b4419801703a6075416e86390d7e246c0f3822e85bb0b74336801703a607544ac89ad03ce08647d3823d1f550b763368833002e074c0ea82dd12b2079c4b580170cda20cc16e895903ce07540e995d085bb075c0ea83490e26234449d82d9002e19140e987930c720b744b1822f845e3eaa16ec0170742075c0e98d731f9a41340f382dd12a2247c455854d11f24d92336c017106619140eb81d303aa24f449d88d10f8e263c4948947133615341bc87930c723f34104866c927b24e44b286be906720cc131801703aa255c4fb893d03ce26543e389a906c640523e3c1d703a607541a483470ef21f1a49ec1d703a607544b489a911a224f41bc896b9f4e08cc7e64969802e074c0ea821906c63e9a4b3c19d078119b633693649273075c0e98b8c906724e4419496593360d8c4c14963802e246c1bc81e71251257e0ec8970922f24b404b89169273005c121897f04d1246e0eb81d506f20d8c4a588d1123d20ce4f986bf03ae07541bc8363134a234449c46bf83aa40522cbc1cb24bd0c9eb018fb884ef09dc1ad8373125909de4b883611249005e00b832712a5005e00b8276888f455c1199020814357f47454017802e165c13083270142246a1d9c38d1785028600b82750b2e074c32981d504be096c0d3819f035a0c9c4e98495139202844dc81d7076620cc49c80970d7e186c80a89ef0626111c09b8911984e0b143ebd637071d0ece00b82750b2e074c32981d504b6067c0d6832713a612544e480a1026e041448840a18b2e005c0e981d504be0c9c329825b00d602844af89dc8143005c0e981d504be0c9c4dc81bf0ca6096c050883312721b1c3eb883f07661e3c3cc963113dd25863ca963292bf01ac4dc81bf033e069c050896113e6257c3ca963325b6030a4b0c56f12ba1014238495f937206fc0ea89f30f2a0dbcb199015107622cc4b0823f12bd25864f985410a8a05ec4f2810512760e424afc795275e4c544d2893b13c925763cf867a928b112c2318ef68193029406445978b2e251413b832712360c9c00b8275092e274a4a2c32713d5248e7df8209215924460ec89788b2f005c05691cb002e0974a194327802e0c9c2cb483386a220cc487893106c2267a487c35506da24b243fc0a5131921c60df959e8f5f26fc1b1899e8b2f494c00b87af0b2d20ce0eb81d5068e0d240d3877b085d165e2cb826e8e834834137473b8aba10e22cbc1d303aa194c12d819f0b2d1afe0e9859590e23ef2223c1d306cb3a1c1038df886bf0814af24327815a10bc3b9925284eb02e432e842e802f005c13a826684ef0754811427592fe259210ec23f262907a68068ed4802f075c0e98017171a257a00bc1cb064e1afc00b896103d20cac43f895d1a52086c4b589230e36050c13a931b04ee244410e87f1120208cc4ce874084ef21fc4ae8d2912d607a419581d304c625144b3863900fa579a13ac01712c207a4195887f12ba086c49181431a5225ac38d81cb064e1afc419882d0fe223e410e891104c6259c3c986390e750876b1c85410b2a25920f4c1cb06be07a44a2421b83ae04141c382cc83d325a40ea830b03d2259c2238601200e08cc85641e9802e258448781d703a607543d68263078224440ec895d070e248c04b8e871d2a3aa410e821b04ee09d40ee81db03d10d7e1928962864f005c4b0832706b62572193c32506a2005c4b081d706be25741678d2912d60d9449183270ab50d7e00b896106ba0d7c491818712d51afe35f896b1a52258e4ae887f83b2251235fc6bf01fa259235fc9690d3a258a00bc1d703aa005c1bd834703360d243b783250781005e0eb81d511a216ec2d5895d002e4a5c1a3834912d6066c3b783c113421afc36281d710fd1afe4b589a1124625741bb85bb0b56074c09888230d7e25147e782071c7d26864ae869f065625a200bc37f12d625740eb81d511a2248c2dd80290b56005c4b186c5021603cc35183b703ae3d3c0e98f35251e257c16d8f5c9277056449d499d8aa6258a4cbc65704b5264e19583250d8126363cc80c8931300640e48103273a03324c2c01910ce) (ReplayFast.packedGroup 6 0x23fc110834c98830ab4a454c3d986a04e261bc045021530d617f83b30316464467b947e985b0a9c9574c2b9856339c1548cea98570aac1588d5698530b6c32d4c258b12162c2f5c5eb07f92d8e5b18d7705423552611cca1054a322a262c4c50871306e2d692f2981b35646794005808200125e9cdd11b3e2f0e27891cc96c70a941598d4096c3161c2c48463240a27b467e49f38d021eea4f1c5890b0e354c9028dd09037206c8dc44ab8412334a21fc5690ba64c441ea43b3895606c40d183b3026e2f0c2028cd30fba082421f85851601146e4f18c1287672f0c2ec8b630a360ecc2a0877d0eea1e0c2c3858b009227cc20281310e1e1d64165810b0d86008c2da843908d927ce5e1943f17a6162c2c3851b009206c40d1813d0592042c01185d9181a1b0c2da843913e610fc5b085850b1231340ec8972981b10fc5e185850e06334c3ee8b8d16012f4e21f8dea971b0794a43443f97862d8c28d85410efa1dd45c68759087e134c26384ab181a0ffc20281b10346161c2c58d011b2e0b2c5e98023027a1c0c6dd934908ea16d421c8daa981b10fc26384d317f711346654bef9a8e352423a8d4489570ecc2a08470887f2f0ca1f843f1b02136c6e3443f978650fc5b18bef0eea33f46e387870b0a1e0c2c58db9087e101403e813119a6257438784ab1ab510fe5e1943f16c6146c5c68bef0efa1dd42a0875919fa0b2c024810b1b7200740118dd1036216142c481a30b0e162c64b813d17f6364c68f89e7087e0ffc669866b041a2c3a5fdd43f1b72161c2c583e708ea10346d38703087216d49a44bef978650fc9e04bd3880a06c40d1804902160b2409e4bc396c615043be87750ea52d8e28d8bc316c651825e1c5850b0e250c5e1854515852f0e2c3858512862af25c6cb8d0a8e16142c3858b18492e362c2858b15452d8e28d8585155e16142c38dae96c316145ae4aff846637ba575cb4503b22b92553c58513eb27d45ae4a9b814a190c31c923494ef00fcae34a2f8b9e4ac41ea49f9880a19ea28dc5410356068c28d817a93ef01e401649f18cfa19fc34092691a95146e2c289f12886161c28d8c4293eb076458049f193de131ca3a49efa88650d24b3cd4b09e2351221fc3b30a821e1c3ba867b07fe119a1d9c585087e27bc5a68541035627c41d9896693df161421f89ee8a37146c69c823f1bc9146e66b8cc70466146c9f549f39b56146c6e349f1887e16142c38c01181215145f849ef83b22bba4f6c2b51ba5118e22f8d0d054a338a22fc2b505463552225c67f0d023604a278d42887f117c21f84570896368a21fcdb5087e370222fd45308be362c2318cb688bf117422f8cd692cf16142c38967155e2a542a18abc92cf16142c3947b123e2fc247fc3230dae21d438785ed25e647b409d918f23bd0636480883711fe22140c645b7863216dcaaf82f90ede259a4f5cf2b13d308c481d49e5811604ccafb49e3892e312a4eec6b90d620d7a4eccb7526de4d624ebd36b10ea46424eac5d3008613544f147bb8b9e139c22e87350f7622a207cc0f9023e140a4e9c5d50e06527a4a5c7ad0ede1e7c4a549d19d9a0a9475449cd856a3cf24e5c72329fd27267ca91811ee126a62a689a8938f1c0c9a444918922254e4bf821912a52716489813693871754362406180ca01824e0c6190c260d7a4dfc54d2b5126f604c91e693770564397939f09820d2a4dcc99d02f526de14a9042936b079493385ed0fb926ce17686e2935f02dc01649ad86362cf23b3c1c10ecd26ae3a886892a2e498a4d4c14524ea541ca8449a7892e283207cc50126b21b64149400b8002002c07c49a5a7c20fb24d1c0d50965262639187548c1b1e043b987088c1703fc4c445998c1a166430545ef8bde55e24d0d1a12855006600c8aea933f006457f40cb8032032a393c0190e4d126e00c849a891b006424643eb80320faa4cec0192671266e00c961a93330064b0e48678032219a4cac0192c59263e00c960c93170064b274987803255c2307c0190c1d260e00c95ba92f30064ae149718032501a4b6c019145d25ae00c94ba92d30064a62496580324e724afc01925fd256600c924292770064945493980324a42494c01923a9249600c9214830700640c14915803247ba090c0190241244e00c91948b7b00648cb402d803200b21afc0190b790c7618e925284ef2c145ff42458ca22ffa10dc20922b1086600b822f06be0edc10d82770432079c0e981d511a2259210cc31b06520bfc1178351002e08644cc89870f320ebc41c880d048a4bbc4c5435f92d2086a10cc22f06a2005c10c898312d60e0449d837b1252263c4ac8986843709dc00b8243045e0754132837b076e086c49c835f03ce24544c189290432025c1028e9486bf005c1218265045e0edc0e981d506be2346119823f1d0509de00b824303ae074c0ea8971251e25e4132826912da079c13b895f11a207644898925012e3a0c1198e9084ef005c0f381d303aa0cbc10c81d904ee3e94185861b038d25b60ec896c92f325c44b4c07d12d125c6117801704860edc133826503b24eb44bc4277802e074c0ea81e703b209dc7d482111f4925ae11789830706266a4b4c1d303aa579c1198969040e083cae2496983a6075471182051c210d7e0ea835f12cb074c0ea89639f5608c47484959837a153440382392629)))) (q (q (ReplayFast.packedGroup 6 0x16142c589750cd637bc37395dd180d25d642e8b63036a10143ba80390f061c1c3c3867b19a610042c2858b18de1b9c6d08def17ce36dca3192df09e2374a42ecb63036a101466987870eea19ec200858b1b2e37746dd866b17ce36aca2f84a79a6a08e46654039807232dca3c80398766062ca1f81b50b16100402385d914aa0f9421d840519a61f74a248c8912ea113401c89b510ba365c6ee8dab1b76015431085c10cd6020423a84a7182926d60da806b28e6369c6dc8dd1191a11d4a33885690bb06d41d9818b080a50fc20080470bb20f94669944912ea484c0da83b303161014a1f8401008e17641f28cd3289225d422680390fba102c5e1885d0fca34424bac5890b16332c66b8cbf1986331ca568cba8efb19fc4ea41b5a8ea06d4a0844ab8d0609fa0dac4ab036a25d41d9818b0efa06c43ba85850346161c09b8105058a0b2496c49758816071c55386ad881616142c486a98a162d92225c5a70c3906d619486e5081626d4381861b006a06d44e989750ba21ab422586a911c6200c0f1820725d6345a356c6e50e06186c4ba85d1006a102c9c7921d109a1a0433f88b10d5a27b41db89ef047a278a4f6c733081627b44f7836f168527be6b6944f1a8127b61d9818b0362068c97e839892eb102c6c68903040e31646988d7715fe0edc4ba8d3a93a752844e98d8d1a1a1324a218dd293a7528427084cb28e233ba0dac40b0766062c0da81a30b160ffc4e98da11b8651646db8cdb019a11d40608a1493a72a9c26589ef2569271e11f8cc6936b1b9420587750f06334c3838c891b962e344b3c035264d1e2e01a820727451a962e78c2c895706c40d1813c8357068c0d581790766062c3be87750b0a161c96c445f8b5e1b0a205c9c70766062c0d881a308be04dc0bb80f128ea26d44e9878b053216142c385750ae61ccc21d840b0956259c070810b002228fc4f684e10d4927b66d089ed19b51a96352867f192e4e8468f4a3f996e35ec4f6cc2508991a962e894dd109a22c435286e719a63094a148c93274234624b3d47508be26d44e98c551aaa352c6118d431a1e132c9d044ab938e0ecc0c5817701e2315414c8049021603846578d4507fe1132205c9c70766062c0d881a308be04dc0bb9475136a274c62a82990b12162c1f3840b28b2012408580e11aaa352c4b38bef0996303a205c3e7081612ac1f3858513a631542c48d551a96259c2658c3a8957161c2c289c70766062c0d881a3026e05dc2b9843b13a61e2c14c80e102160044a1484ab047e336c641944119524e8465b44ab993e362cadb93a11a5d118e01a8a3f271d117e3c5845f08c604c468044638956117c4e9878b13da118c5b08d0d28aa132c2018c3519e6337c02a85e317f633bc02194ef271d2fee202945493db04c43c544ab8f1604c422f8d0113a62d84a2a84f1080633ca22fc9b513a627b4255845f08062fec27882b51b412fee4e989b513da1334a58445f8956274c3ba87830e0e117c62044ab93a60ad46ef445f8eea274c3c1870708be271c3c582990956349468d49d393a6271c1d9818b19ee4ad251fd20318c5274e4e98a3f16c751e465b4a3f938e0ecc0c58a3f19a61f7410485c719121d4467b943f18aa0a6491685d908021b9436286090d1622e46a58d4d181a1ecc5e149d3938e0ecc0c587510f16315414c89d31a9a332c11883b728a234d24e9c3d3147e1f7466985c713a600fc4e383b303161d44a1f829929420f6c42388490f661edc4b786e516c6527c2d1946517a608fc6638bc319752d8e62a8caf047e354a51fc9c70766062cb1d878a93a7271c1d9818b0ea233dc3c58c55053251544e98ce2938f1e2c4e38a3f16c60ac4a494b639aea08fc6594a3f947e17543c589c70e063154a6594970262338a4e3ca3f0f16315414c8b631922322c158868b1906271c2264b6396c6315c5fd82b11add315e5b18cd3147e1f741068c8918aa171c95a80f118ae316c30488b9100a4da416c823d28d9316e10685850b1225ca5b1ca3f0baa1e2c3818c55256a03c49b58b63047a354a51fca3f1aee316611e8dee947f0acc6b782b3056a33ac3c58131147d30d602d9428947f30d426582b318b606d42c481a3192231646b383ff1ad232cc6b580cd09e2030451f4c5985660ad46758c5b1922535c42887cd18aa35043c582990efa06ac6318c591a25318e01a804f040e01d262dc2b518ad31661729251291e4d6a61ac9b51ba60acc6b649b5894650fca218b6091ab513c6aa478b986a1e2c6b188d50566355a46acc35136a30d43c58d63056a339c62a8d3d053206c43c1833726b6300c17d85b511a929460708a509857008c116478b986a315469e829903621e0c345878b0fba079417d9191052230ac19b89b59a6608cc6b0478b8f1606c40d181388f17175461a8c551a7a1a2c0eb82990766062c3c5877d03621dd40d5878319ee4644a3789b505f5315615082a304e230d41d9818b16c6315467394552c76118a62ac2a50766062c67b8cdb0766062c67b947c96c72d8c62a8c57889a32ca62acc351aae35bc38181d9188316142c48c3d92e62c424dac9b526d530d662082ff0362068c3c18c3503ca0bec61e4c3598820bfc0d881a30fba175409c8c4105fe0a641d9818b0f161df40d8877503561e0c61a8cf725760be417d868b26d651bc4dac9b506be) (ReplayFast.packedGroup 6 0x319602785e127d1318e7698ed108ea3b5262fc6e91dc1316e4ce81b498b303840164b738bb22dca62bc1a7035a03ba62ac9150ea531063938bd2985b244c8e14225851608940164c29873254141694c25891a14ea611c5d1007e50da607cc0f248d307e3c287770e15305604680890d4d303e9cf945c981b0ad47b04bfb856a438a5fbcf0517eb08fc8a94bef8b160a4a5f3cbe71dea08c480e4be7846608fc74d4bd38c5210e25d3c1bf140d14ce299856a971b0e944aa81b6970f08f45b7c23b1e392d8e246842501212d8619587a90e152d665b782b50546419a57fce8b040a3b02576c15515af05440164ad18e161b441494ac9874e04640da48ff86461b5c3ce8b4b0e16184c30c899f07ba195c47f4ac5a862562255bc101020e24b2553c1c9015a06d252ac31b24c916de140837b0b6d28fe93c846a941f0cdc8f049f18aa606c21eac5d307a927be496825a93db092442c429f853e30a2031c06300be06d24f2c0ed0d2a502a4f1c2131205275627190b893a7174ca5449c78a0e584c97049b58172489a4c7c08b0369261636b952492eb072c36b9383104524ee0e2814d06fa05e2471c5d1054600fc9de921715da238a492c6d50e1d242e5a2837f167501861808ac5038e0c24564400b801601822f7c00b0bdd237e00589e491ab002c4c248ad8016590a454c00b156d228e0058b868c63002c318487f80162e9a00cc00b00311d8600587608ab3002c2ac47f780161fda036c00b00d90b7e00582de90bb002cad0484d80162fd23f2c00b11451f76005898e8f1b002c5fb4787801658f23c1c00b23051dd6005964c8d5b002ca6846a7801646ea301c00b2981172e00594cc8b3f002c917458b80164caa2c4c00b26f9161e00593848b0b002c49d44a980162b5a253c00b1159127e00591dc889b002c46f44198016499a205c00b12150fb6005921087bb002c49243d7801646ca1e4c00b23ad0ece00591aa84fb002c8d440dd801603720dbc00b0f1906d600581b683631e44a9c41ab8382530c09c41a3932a1c2a0cbc75d15a1062e23a80512cca127a01cc6c3285e1af2006c6eb2439002e005800d007208fc6854039801a08fc6ee8039032e003422a818b047e00f42e983dd108e1ecc6829443036a002c006844d08062f4cb358d2e83170ecc0c594430072003411f823b034633dc6b784c91ad9068ea2195b7007100360058039001a3294a228cca801b335c01c80430ba60ecc0c5800b194a510c663819707a6102c2c2858708a622a4426823d046622c46598cab19ee05dca2f8cdb08d6347471d400b881600e4020800b01aa135c1e493ef07ad002e0d181b50016100c01c8041032e0f4c20583c904fa172c90c884710be0fb40d5943f1b26369c23a8621083200340d894a1250506ae1f680390082065c13e9219108e068c1e48db71ba606ac46a43ed84fa068c20884a704fa50fc4e3427d83460fb46f741ab81a6065c0d181b50016100c6d0847508161ecc409885f191a002469881ab04f90fb6a1f8dd08013167c2ce800883570b6493f41a383460fb40d589e287db16242c3823f034606aca1c4009883200241f641ab8d4a00e20d1c0390b9e162a005c1ab19a6082400584110fba068c6f784a799b608e46eb41a399a6002ca2f81a309521b9c2538ddc8953065c01c804119a60f2425488490f6e1714644840b0c0656d4335868113c5162e2058e348017065c01c804119a60f2425488490f6e1714644800b1b6a19ac301858b0fba520c6db458b99a608240d5400b99a606ac00582091a45002e0cb80390082334c1e484a910a21f9442387b31912102ca46847500160fb21e4c039032e11542298cd68363377ca1f8dc68357102c01c85691002213c2e98041032e48645078cd6832f065c6dd41a3807213542e292c310a221343f288b1007213b4020840b0766062c2c28587236e1a9c71d41978346065c2788db9007250fca21944f1b8635243528cf88347068c6698d23079200e420582091205068e0da84031b21065ea428197007206ac0da83b3031606c42c285890346161c62f807d14962c242c581392886041461d8575099234a46ad831317a9162e0da806b0b0a162417f832510fe2f521e4c03907a6274c264943f1b7106ae2058589038e1ab45ac4197881616142c48b650766062c0d8858503461e0c2c38197065215d40828138832b4dfc6034039a8ea2d8c0da84050792065426580390eea1e0c66987070dce51da0cac3c9032a2d8c1d9818b035611940da840100721e1c3ba85890b1636846f78db709e211d42028cd30cf619ac60f43c9832a2d8c1d9818b035611940da840100720f246d08db71ba611d4a21949d291a34321e4cb63007206d43ba8783286a510c2028cd328aa1c1c37384e528ed06565b183b3031606ac23280391b8637046d18dbb0b9218840ca83c91b71065601c8b631b8606d42008d9109e2132c0ca80391b861dd42c487830bf61b9c3838c3e879306d42008d91078a102ca21944f19f227c46dd840519a6322490d93ca83572d8c0da840100721dd42c48783080a334c383885d12ea370c6c88dc1035636e437385c309e20f245fe41ab96c606d4202877500721e0c383840b19a621744ba8dc30dce071c1d9818b0b0a161ca2185710ae60e340d5497590ba2d8c0da84050eea00e43c1870719a6)) (q (ReplayFast.packedGroup 6 0x72438a91f50f124f5c20781370316012417e81d70ab102a60e4800f0f1229fc13081d510b2239403e91f50e2a4f5c054840f026e01242ac47898ee25082054c71523ea350c066409f801e098453f936f0cc202f44a5807d12ca56f46fa8a8501521b942cc809f118102a638a93d70ca21e243c0800f04c229fc9b782630392033400580a92aee103c91e81370316038c0248d03114929562ec8b7c92cb01f4130894b0c9a54d48e5494b801e098453f936f04c6198405e867b0ede1ddc3cf87a500fa4f5c38a89652b7a37d474b8a850b82482c0e48d39001617741fe91f11a26062c09b8a551296182a4b2c07d0e2a4f5c007867b0f4a1ddc3b8826114fe4dbc13181d5081e35244b282fd03922b2409b800b0ec24ab4024822492cb4f5c19681c9026e25940664d4980fa56726a1c00b255a16b41fe4c65872a0e64140834e970f110477e4a8d987a3a7a2c9c0430bc2164a542c233047e3a8a2c9c2090b2508361068c6494ff01f4007840c92cb040402489648b23405411d859093b33c2c11d90ce929f2e1c76c48c995da0e52425c23d1da908de74a82371d711f262d185af0d791ef621c852d08e11b86046848d08711afe229884b243105660ac8572879356e4817427987320e5415c8d0c801f186c00741e1922600b406e81388157350c5428a7f06c62a32007c00f00fa1c549eb867904c609849d68e9f0316482c0e49255019a04dc18d80a901564b44308861703c20ff42048049187a08644af896501c20bf466e87790db60e3c35f90150eaa0d4a0f0c6e113b20f24a8041db9a9a083c495418ba7ae072492a80cd026e0cb405480ab0202041c162822f005901be0ec8b4c801f098442c88e500fa072406692ad0b5a02ac6a4867927ae0e9c3b083c90dc20ff4929862b0b6a169430f941b065e021c38a82d903aa198405e813d026e102418d82e912be01249a4810b06964a649308853019e1ccc21d806f0316076c0ee81e1040e3a447ef8fe51f62400c7fa80810d023fe4265800e83c338147248e4d1c3e253c04083c50f79062e61e8bf720ca45d4152818a80df01bc0ec81dd047e18fc46287b3102609e47588ead1d0a2f0c759406f987a22dc03780770f9223240f0863e831701bc89f8e59226254340c5406f916e3f740374d5b9bfa081c7454b6f96de43826a4c07d0e2a47d430b861103aa19e433b826304c207246a480cd101e4ab43bc85b51a8a47c49d4832d058a0aec1a54d59a1e656aa6abcdf9047e38da6aac23b1d95354e11e823f1d71354611f90829a9f3b04120c23f212508e60ea812901ba01240da8069011600b211ac239048208d48044239a0ea08e480249898ae626242bd48b7847e37fa030c061038e0c4c45b4d4dabca08fc1198e949a97385411e8e5e9a9308a42d6862b036e08a43b085b51a8f046c37143539a860d4a6a2c5e90dc52a161aa836f1509350e1b6837906c22e6a6a0c79f0ea934fe3c3858b05a934f61b3837306ea2a3269dc693059d34e692b80769a6f0aac1568f889a6b32fc17c4d33997e17f2698c1ad033e04e2697d1ad026d34b604594ec8f07072c1d191db24661e0a40dc4ed103534ae27d81b69a4f18bc1af4d138732344c1ca4d25811608b225cd4d309724cd2396c72d0e522702691c5cb23d134863cb86f69a3f1e1c3614cdb869e1ca466d4d1d99823e7a4a1d38d1286310a3c1c5ed0f0532c665883949a371e043b9870a965f2cbc8df480f874a06dc1e4880e9a331e140d785069a2f18bc24d4d158e520d3a688c7791a21326e64d87609a270ae41a74d098c563422688c62f197d343e0728bee9a1b1cbca7e4cf399e61dd2685c7a91249342619f82289a0f1e3492e4d058842468a681c1d70059340678d86e91e3d26163d4898499ff008c05d4cfd8f0e1b0c2d186e299f7018c0fd4cf98ef20cec17e4ccd8e92333267bd51d097933d665f81b699e71de419d82f899e3017c1004cb399663d6a677c79d0ee933b608b806899d70c6c2fe4ce988320802673c1bb1419339617681b681f3474407c4ce381de00b2407c72906bd1b7640786dd06bd33862a28bd880eb522403a4cdf933e183266ec28d069e336e396835e99b3072c3564cd7875217bc8ff4cd5845a32b62d68cac95fb4e2c57e4cd38a4a5172668c78d199f161c92e4ccd8e9e06da665cec50dce3b22664c4bb0ae9331e9ba945c998b15ec5a3846a998713b4275910e9983138c27284df223132fe36f86db06bd32f612180170752087c19e8913036932ee3938cb9891a14f265bc629036d32d68cd870c99670a8c8204cb18486005c19b822113ba0b4a657caa1222532b62da86e299571bec38081b6914707044514ca9854a3aba652c8ad01dd328eac28a169943162c56a4c9f89f612f264ec33d071d326e19e81b4954f0ea44898aa69933021c05d4c919922326487686eb21bd326637486ef21c5325e0e08178992b00f42c94c93a30243742748f62917b524445e4c91a0ee41cc373906e991f469c77f4c8b845e1e7c4c387548fab17d43ea4c5f98be3b72644d0a31eb6137c8544c85926e15ca641c79d0ea93206100899d024206d263fc7790ede1c2263ec4b70ae931ee63d836f06da2ad263dcbd106f22a2263cc2ab0fc131de0e0882a98eb41dc15a8f50981b30348684c69932a0f722c9c5c50b25319e099812b0369) (q (ReplayFast.packedGroup 6 0x35483149c9a6ea09b2133c3a904cb099c132482f8546411240ad181105e137c40a482fa30220bc4e44ba3992642d25caccc115492dbe923875c965308ec7934b0fab4643aa1accba306b22e545e8464b9826192c594494f96de08fc4a747d18fa22c3a47ad04705463d8210dc21b1fe1198e159958e85c723d417186629b9b1264ac84ba397460d624edc9db1459198e331911708b63ba26e5c23f21c128e62498499147131c66389167099a3e82638c4cb09ca3e3a618c92d132d297630d826e923f31c452e8497186123be48f8aae90173c2411f9158842b0854300880b11de34826e4c9a9161927664ec823f1095164674b85909b8f16b49358996867f0cfc1c84dc59e6208247c24dc3841243925a0c26f11cf239c33d4a7584ca4b94137436986d22d0453a837116a1099e007826697734dc4981437789c2132c859436b8f4e24a21b4c36917720ddc543436986d20daa21ec4550879370632e95769b7f50743ae451f828a147a688c3f3083e0d7a0bac17502de06d266ec48d0a7d05460a88cdc95d31e0468847a781ca2ba23bbc7850eee1c3a3d0c7a70f421b0258fc5a30b5e2c7a6deccb708612236a6a85b5111914ce2998d749b7755d4345809f81d2039404f82909b7332dc21b4db78c4a18a41f684a08e131e743844db5aa9e1e1a65bc625196d236625b88d897a71c943624b5597a6504c3ba4a1f88ca466a50aca1f0932124c50a4a1f943e12545aa4db396da594450e4449a202112489c4db18e8e1c1a674c77519d12d261bc836d169136be3ae89a69b5336a442c4da58086369268ccd190db933d61d38cf49b5b4dd4647444988923c226d5c5ad0b4a16d451f46df8dbe4bca6d4d375234d369e8888f9709da45ca6d2c03b007e39ba669ca3317ca125c60247078ef21dbc3834cad8f021dec34b896a961f33142384afb88d6334c2384a81995a06da39dc73b08e1112e2d7844a899f133c8b1435995022ad41ac8a88934f2c3c4d38afa9aff1af49e48d7e9b4725ac2474da1952e180454c4d9f86264dda6ced0e31ec613ac86e4d0f9a1e0ac41508f4a9a1f412c1518f648f074bdc3c14b8d8f4a2e32112c1d5044923fe1d388fe92cf084c4b3418d8a8a06323a1c1bd0e850fae11783ea8fbb07043ee435586ce0d52661c4e519852b860d78d0e92f713b44bd499993362662394c72915c135a63498d689b371a2ca55492180864e3a2c0c52508ca169421b80230b4e130a20cc1e5083106662c081988b7306ec2dc47438afe2482339c7970ce516a61b685a886bb1e443a140f786ba03da6ccc0eb2cad365e0e0960e92e308bc4b84a778bc229da6cac54f1585364e2aa8aae9b1f0ac41598f5c9a3b229c00c88c0991f10ec647450f8a1e444c78e845522a5330626d8d1c954b363c6608aa49b233ce427690309b1f443c88a84eb1edd35b66b68f53099a41ea39dc73b08d536367978fd69a4f003c2488d2691bf021c46f4d8b8636243268ec4e11a39362688990fd08ae443a6b6c4c909c63d5a69bcd371ea91ef63de846a9a6b1a2c6b64bb785f24aec0904af39a6a074c17a4ae39b122b8c187830d15e52b8e5718311176d3626565830d1681361e2d6801b23d936165e883771511360e34a951723c13606930853e9aff1b642804c6998d2267c60f4ae981d206d2570c28906910556011815526e52b7608081388603046c9ab87850601299656e8a6495072a0c5708b4506ba2e62570d4bd06d22cea541ca8b297a2a0a56ecadd06e20d5c5704a6594da2ba453245558aa21554627410d95b22c4c5678b11021a2b7a6bed0571ec60a8c8244d7b8f221a7c3794d798b6a18ac6a281b68b7b16f42824d6b9ad648f2693c9391a4d35de4338d409aeb161c3184d73882e046c201813c9ae31b545a546dd8dba06da6b7c86707d905663cf83830e4a35043ac82bd02b250ba6b6c68901dd35ae3bc86dc9ad30cec1484d6780c647b26b2c61706bd358e3c39348861b0c3418981c69ac31c946a04d5f8d5e1ad449c867a90e71e7cabe875887a3386410983d0875f1b2c3cc83af27ee21ca539ca73042208147e54d5d8f320eba68bc7791a2d352608381010059350e229845b1d9d34e630d82769a072b24a79928e8faf1f5c1cc4cefab9a19ea65dd0a1042638c2464c99d11911066653841891ab0e9c36b88d5295e25043a386b5127233ba600c67b241e504a5bec7a50cee1bf45c64a7f881a019409b4a7d8e4e167a0e7c1cf019929ce7d9820920e50fde1fb83f9197502460d28091024129c669e8a7306de29f252ac36114e52596260802686ab0d541b68a7082af055c0aa8730887b10f477e494b85aa4e0414b48e59c66084c85340a783ce029a460c399072a1f361408cea8bbb30045f88547152915665728b1115be29ac19ac7992b590c06426964506bd098e81582311e3109867da82092101083610882052001062e32995f0815326545c6409f874a06d2030c30100c10196032811b07f901de2e3820c801f01f400780770f4a19ec90786e5013e098453f936f0cc202f49eb80a91cbe40dc495859911821f2c0c5804f12c5062e01a8072815319340ea9565003655dc2078a55066901de05481c9013e003c1308a7f26de198405e903700fa47d438a8e5f1256482c00580770f9a230c0c583fd0bba526a0c5c00f04c2098c53f936f00fa) (ReplayFast.packedGroup 6 0x463c6f9923318ee04ec08286030c1630c4920870d163e2c1408181c104ca38a42178cbd154e3a5c42683908c17180c07b813b132e08bc305484d96961ad43698c688c0703dc0e08df3019a03dc0c3813b020a37cc0d0918f132e0c041b2860302ee0df4086870d160a49043d48b1f0f0e09a412d86c5248e1764222846f15dd180e07b8df3034248cc63b83651046213207bd59d132e09bc134830119ce2c146f981a12466476c92087a90396180c12d870d0f0e04ec41182cb23e60d946b5837f248e360407b4d6b89220c046738df30f52072c09e813b0e1a208c16583971bd217642074ce799ce265c7524ce79ad637cc0e5813b06ca0684180899719ce476c8f980cd077609a41268b11187a35e41658daf0e8e33f667e81b69b5f0b2c3604d79a37a37b457e4ce7932e37cc67391cb04dd339e8f98365109931963d6920e961b072c3d683c095030e3c1cc8221133d265e4cb830104ed265e0d08df306ca48cc4cb8c77187a3a7c09d810506ca37cc0d0923318ee30f48c78a3f04be37443d6891d1a1208a4aac8a80932f265c13286531be62c3412d830124661644007957d14ea10343cf8c6515cd2c364cb8301001e29d43cf826504921e24486849106ca04ec207840d1d46012491e83f901c600b4085821f25560e541678adf8bb24f22546d1d3072d265e0e5813d022e1eb48f98301132d29f608d93592c8a08024cbc8e70819179e89384f122950c0618085e71be6265c8e58df304de09a40e5865d027a22fc12d4997ab3a0c042f38365134e408a3c1c3ff08d50c066f991cb060108de0ea823713ba375a180c5e704de072c09e81170602208c134824d04921ea40ea81a11be604ec30c89970e16265474b895f0f0503de5678b09160229ac56f8b0d19ce03da4cbc6190c2607541658dd68f071ea40e581a102761e0c08380491d091e0e09d813d0c2618646f981a101ba260c08589971d3906860d081af0279179e30d830186023a9418084a103961e0c2f38a7d04ba482432f4a7d86021e0c13493970bae47cc0e5813d022e370420447838602476c0e5813d022e58fc3c18df304b63a6a3c1c30109421e0c2f3824d04d24bbc32f4917877634240db4783a3e60d943c183bb109b30f44a747838602072c1338df3019a09a48ed844b23e635141b283c1036e4d9c0478c3d1b5d0c0613389170cee37cc3c1826504b6185c0078679060221341b28a8c909b29f49ac43018bda229c24883652c7e2b9c008801d08122a346ec884d0602130c395862f0846214a3c1c25f0f0635e248bc91704921e0c1324df3833e49ba6bcc9171ad73a7c8f983651879245e6f982650496099c09d83652466245c8c78c77020a30c661e8a3f80c246f248bcdf304ca092c30b8611001e12441b28c310232243475486db00d2245c1ff8a3f191e2bba618c13b001e37cc13286170c22124433b867904ce0d946fc8c311ad601841c78399237a088439286dd187935ae09d82670cf219dc00784910c22185c6f9826504960d9408381011af20d7c3c68d6b1d4730f4aec91bc9af335e474b811b005a3a561fc806898632bd4030810702020b3c3fb858b18620d7a6fcc24b0c2e184400784910cee19e47518787022e01a41fc8d7906bd37ce33b867904ce04ec0e591db23e6097c1e08d791d2a08aca9a837b06fa004c66c4b1f827648cc8c781c1020a04f43018b1f2a05182e305826e9bbb0afca264b2f9be637e21b2c3651bba099412481da94fb17b45978a7d23693aa6132813b023224349479255027a1e0436d80e104de067c30b825b197e3a5c110802d020e300a752d59d04dd3a8e2ea86110cf219dc3c3835f1d2e35243614e9d835a346c38589951d2e4f5c1344e85839604f43d486130c32045c0d691f308123704032825b1bae1d74742870a9d3703341344e978446096a6f9c2131d9137766f991db1bb937ce0e5813d022e476cb1f83659be60d9274acd7904513a1636892789cdf123c05b92d09aab35547a984e52109265e4ee8237132d39a633585989caf4dd44d34e4d8b960d7a4fdc09d013627ea6f6c23f1a0136be6d78bf69b0f19746c34cbb997608446f64e49a2a608cc80f43c9879208f4119900e9b0f02e412d45b784921dac13285b70452361c1134e3f84b6099253ec6770cf2003c248863109f629f21b2c365047e579a618c22118611dae124876a9c6f06dc2f786e282b7006c0ad80629c6732fc17b4df39be6579a718c57b05c538a6132826f015a096a6f9c205041e08fc6f94e25a6ea09a26aac4e109c63d726a9c5d50c3908de313862b07ad08d611a82371d952bd66a98d5515e9388e3d382969c3f4dbc20443f787ee49ca70cd5030a0d26fe31c8793137d384612f936e9997332c7664dffa122084c7174df5856641b26f7c7ad123937b61078e569bd7061c1374de9a4822c1438787750da62654a818221132d379611082649bc70934ab24de1854a42526efc95904d137768658e129baf1bfc37c8dd69bb705ac0314dd9a36a2b9c28085030bea540a6ebc3dd0f0e270a133c3a304cd375631c866e87f70fec0fd936f03fa048cb224dd38f521e941374dd18f5a52926e7c7a705292bd675c823f20e92bc657a8af09b0b126450e4ad792d612221a4c3490696087c56b4c6fab3e0ed4a738c6e9983115485c4933926636145a14c9381a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x84c7004a63820a15ea1adc37306b6298a224c011003a0fd221ec43d08911e1648f869d0a351a463c286911a313e469798ed92769338e03c89c480db267c4ca806c840710641014ba981de066c09c4ac3933a338a55ec71b1751152e3e493c91d6515262a58a951586152455e40c3837e4e640614f63948612546094b919ed22e440e3494396ba2dc42a78b4c84ab095464c45eb8bd610221a4c9430691370e6e18fc89c9f438c86984d91ec5273e0cf81ad156e04e2221c9cf05ad10f621e84429bff37fc10782111c9d397610782111cb9315e12d8c5713dd2ae62858ab89ecb473c2e3932498a31f2ca0a4a47982e291c24b8c508c2b477c2fe95608a8b2d745b8854516d102a630a80a895371e4c54d481f9eca562a0a8d1a7103d00a601481509d2f0df49944aa981623a5a46cc37f1551047e08f88d884b3189c12c4c5983ae316211cc131047132060e98c808973169c25c4f8f837649ea4d2c3c51349345e3c08d1681531e940544f8989c64a0a54dc497153506661cf81989e6b2e4caec4cd98746336257ec2ff15f90d2679a8aae85130a241a4451b8a36290a7c2c65d197f34141fac3f51e89298665f8a609c27384c4d34f77933a05fa7a8c09714f12e6e6f181b686cf0d9c1ad8375173538e67a8907102c23ae26dfc0e129d638e41474ac79a5209ba530c09105f1252e8a0894a868b0d140db4a559b7e361a487c0b904d50d865308361158d03a6149829101d2492a0f4c90f03d10d561aa8a5516713dc604d89fc84b30964a9a4f6d84a609aa6facc0329d6046443f4d8f80f20faa63acf611b1e31d24fbc07b13ed1e163b88784972337d41568b909ed3423c7b2958c9beb37d45c84f658dd61bbc8ad4f6185560aa41568f689ebf42ac84f86e7214d3c7e4b6813c97f71e9c147447b88f62fea787ce791e3e1364787454baad6152a7aed1ff2546096a5f4c49717d13d5e2858bf897f72fec7b14c33a192433437390d094bf124c5f48a35092e302a05bc75d26de02da51ec96b2345124e2498499092a30ca249ca5f092628f27aac4cd09ca436a7a9c03f007639d27a7cf9522de13648af4f4b8ba21e2a7a4c6d92479334e669832c8d231a442804f458166123a79fcf5f056a42ea79ec3a5051d341601680b31a0931b616f8178966b1b3459a449b89364d5a2a5cc090a9631b2349c28f0d260d3272dce5b005923d647a82b105423d1279ccc4d1582154c6394e61897a009a1e6c1f506590dde1bb83cc99ff477c3568cff021534ae3c68d2a8bbb13044a482d48a87150c2ee4cd3997e19b205bc48b091202dcae649af935e334a6edc1a7033e05e2653c1e503f6329c6ed91de9c43398410390009b9b084c1048e20936737644d94a5983f649449524a3b892e2f024d7cdcd1476124c52c45578aae2bba059c0b3135d38563d387f6974720545d1466d8cda0cb26c2cd851c293cb678e81369ddb3bb4abd4f1d82e605b40da4d2ba4e6149c69589489e2328ac52483711405392e72582071fc50d5e5d58bdd06ae2b02775c6e72b91110e87c84431dd538e6349937a8243048417e4bbd8e462ef2716c15f1e41361615082b31c5a084c83449498f1a4982300c2131c71133e3008949099e139c6c244cf9292133c88a48ef9e3a2d322eec8ef0bb92fb60e08f10929b23748da832c8a0b046c282866f8ee23cb2300cbed129a446426491648aa3180433745438bba150c2a88abc99c333845ef4f359586151455e4d939b262fc2799ce43040e3f5a796c7790f021b7278ec54316d13c6656a8293022a04da77bcef72b113c460c0924918053bf6a758ae1026d3bdea1891e09deb42fc1048fc49ddf46840634eed8566418255fcabf140e125c55147858ef21e043c286dc813f027c1494ee9a6ea2b9c6c3427384e6313a6c2c4d1220d2b1656292aa981b36145a646638cc63032139cb8b18762e841398c429b0b36145b64ee7a4fe2b9c2034ed98b4616b42d78c031a653b160b5927698570dec41143458c560d1461587f69d671c9c29f473f90fa1cfc0e34eb1925a0992756c7ad04c936be02785e11b5d3aa6519809715293a9637586ef1e512e765ce8c089d4725fc2bd4e9d900e310a355c63d0d553a6e48a87549d0b002c0da80870059396e48980689a1b0e5415f8d0c931f021c4c74e29a2f608cc81a4e1981c21f92705c7a51abf003c53a4d3b8f4a003c2488d5e94170b6c7574731868a1cc24fdc9fb14ce025c5054a119a7631a2504ce0b09da396a4d0c9a128d527fe5048a1113fd37e64e5945c9b13022421b44519b121144229916c812306b40484de99bd22b4a168c58b0f0e0b421bcca6b06f22c4a6f6c725071d207e9bd9431103d26c64d88aee9bd30de45304de1834e01a26d7d2590c0d360604480ba9af31f6c852463190a600543184d6b8f1a12f2673ca431496142c52d44d5a1c642d426a90d298d30b3c9ef82d693b7276c5da4c31a6b2386258fc4c718751aa60e386a916b926c64d88a0c954f1324846415b803a056a518c2cb2459209618b882503c5265e11d8e04839f073c04e809b1405073e5488097146103de07b8df3241a25fc0e7826e8e6318ac398484d8832359a305d5a51d9113fe27f8cce8c070994217c7ab25c90d966f0903e8603012435641a195b22c441828ace81ef265c301826f03420d94180899701ee) (ReplayFast.packedGroup 6 0x70403c807b03c250cc5b086d1205609a20d9c07d092201ec03c899d038204ac9dd81b482ab01f4698832b121e07040d381b325f6129c03e849100f602a45d98d3106520cac0aa802d035a100cb0987050c26186405d825307da1c9c63f4155816209b2054c1c102aa17e40548139124f0cac380c61b1fc502a62fc815500fa1244054813b16fa055405483a5027502a64aa85f902aa06b438081c11766053403e812b24fe05f468d80a9069e096c4938ae081530554380812b19320df468d85f900fa12441378de501513266095873692ab1c040aa838106520b5a380c5f902aa1c0c09d86ff2082186ca1945f98bf22c141f187008edb0aac14d8f4109923d1a380c15512763f8a347c24b1f4d17e634785f9065604ac43f8fa704a60f8ca19468f8382055495c45f9865207040aa8bb30bf239745bb45f982aa024c08a811725f60cac19481c1176605342fc8d9b0d1e0d3c3bd876d040238fa347c3a50bf21c041958265049a19ea2fcc32b00fa508c13743a586563f8a0aac0ff0206055419581291d6221fa1a3c08704b23ecc1f64155820603fc0a683a5038201f42488c6d003603dc7cd815510ea1b5c97b89270e1d05561d2814d01ee1a9c1a381c101fe040c63691871d2e01f424880b300363e6c64c9333020a412c0aa817d12aa17e20aac15529b21a2c34789270e15412e38692412476055264cc1c1074a053407f810318da0d1c04388a301ed31b603e84910b0a260a1a3c10501fe053403e849102ee208c64c904b068e36fc0bb8103020a03fc0a683a5038201f4248892d043e31b44c14dbf80fa09aa1a3c14d1b7e0d1a64cc10301fe05341d281c100fa124443a918f1592018c49680b319324bdc920937aa0971e94825834b15a34644568504b92aa4902824c48904b2122a823c24b00ad41161088260a0830cac48e503f849a57d264dc1a50352326a81ac2091d1340d411f823d1d1140de24684c2a06b3f3411d8e909dd70a94775503198ea071a817c2010b5e388a2bfc7c9059d0e761ce857ea0570d7c4ac8aa883fb1de43b8841903f9409e3b882e917dd40965868268a0431e6418994f691330e742a3857f8e3a15fc44c4d77845e1adc6bb501fa4822c14674466f8f4a4b92280c66f0a0140760ca89db062626c272bc0230026087c4f742fb84de09a49068e568123024457482faa02b0c6c935465b8546196a75bd0151d6d3146628880095e70464579501980fa09a280ac23f20d5404e33b8f44a0231dc43d6866ca01f4cf436181830d1216f2806d3871611402e24491a308024bea803c0ff29bd00863b880209b1f070403d8d8ea00b1d2c3a286b70b961872726c74b0e8a1e1c72650018f321bca7fed51f1cc13fe62488015003a26e27fbc7252a153fd62d685a5267a3152652c9ef04d131fe6b58ca48e0f34b40bd418f92b209aa0b4cc7f0ea502fe0c780bf02d1183e30787069fcb011409c4fbb89fe06d27d2cfbb04223e92084c10900953e6e09387dc9eb33d647cd8f970e1a4f726b7d1d1273e4d825c6c00f09221bf46b78b8d07210d765738a54861f1a7c1ae830f0cd61bca6bacdcf052a008c02b45278a4e35d27f1c07d04dd17ae2f5840e9d773ecc0db4d519aa23aea5cdd36717353f7e68d93969cff09947d381869ccf399c1198e7e9fab464c83f90990992427a7e9d1fb22a51176274845d087d3f2e0db82e91159039e92e926101ce04e27e4c2bf10c93f160ea8913045a08ac496887e854f0a9ca714fbd80fa1b727d0c56f0301015e02b80ba85db069c7d041fd85da07f27dcc62b1a493ed62b7875a96af1dc45ab4fb38c5608aa3b1cae905f91bd63b186f49f63457411f8f0c9b6b455c11f8f069adb0b9c5f581b48e63162c39881b683e317840f84add840a1c5611f8ff08dbf05ac13e469388964d222fcd2bf13861bfc6da43cd879a099203ec26700f902b608a8adc80fb01f405645158486005c2fc8aa913b909764b282d2839335b428a40cd85ea1b7c2fe40ad81ee072405680cd27ae1c54192831f04ba0edc349859114f754d453d87609f571c345a586c49cbb250478c4de9914a4e541fe4693a5f63c6407085b52a6a1a4a2b5c4050e1d10de04684370ad524de25b89369a7b13041694d039a9a08445424b6f96de3ba2672d52305ad0d5653887eb06a90d860e9806700590d6e1ad836086ab4a5c1aa48e58466409229ace5d11c910de29a843688bf168c22f4cdb8582336a60dc25119c92fae0458343284e373a300c60121992f8e18f928f121a1dc43478d0307812ebe1a18bfa8e5346943944a719a7a29c24d4c2051fa914c61218016898b2f8c5d789a917d50dce1b98de881d703ac046853109892bce9478c1b15e53e967d28fba9f531bbcaad4fa7876e099229bd39f248e08b439585368e531ca41af40ad819a02b413246938d263c626a5c5910ed6352a542ca85206d3e961028ffc9f4306b407780b29bc314fc6f08cdc901f203c70c4e1fa5ee387a7cfc9872af93e4e42c85909d4f08cc7534d43849632f2219d1d305d221da218c679196d0e9e1d38dbd086610c41768aa89983350c6608ede969355fca7b40f9a6b203e2538cb4914e12f6e1f88ad6947728b451d8bda9e7b3c3415a8e749c030dbc98b4bef9e7a2fba536c93904d11b76192826e86eb099c36e437386e60dd45364d199e42)) (q (ReplayFast.packedGroup 6 0xb8666d839485bb2fb4432422ba6ea099210ed37510b241220fec65126ea39ba0cccf67047e39b20b3c2672836092400d81fd1d75044e1338d62821f139c67840d78bae214a068c07d233d025612892d08107099c1248d0904ca0ee41dd8aa910990206040823b047e43ba040cf2b047a3b82029c267045500c64bf920d0102014c07e93450eca020c5598ab115122ad43c88497037e2a74b259617297215045558aad0d9600c41da831314d100c655a871915120e6c01888391156199463d9316810702049a2809517a2314c3cd84971832592ca5c854101050256068809516ce2f3204ac081137e034404080d7092e0254a5c8b671791034604081bb00a601f424880fd039a00c441e8841107220ec442882111d61fc445980d101ae1e4c24b809526ea52e43ae865d07ce2f2462384212c96585c224839b06e2150461c80bf0d960c3c5ad8d49135a2e24184811105c21f0427c868327f203640a18880812b025460840d7812a3112068c8410fe205142a6963881034d143b2807d010102562ae964a80a74d143b2807d00a602065018a49148a4834b258a2b1e2215042ae81bd0afa2902029c0fd268a1d94018843b241a592c92985410aba1e3c040805315662ac45448a6f156a2ab424b81bf0c8a1c6454e831d15561b2c53488ab062618ea029d2530f1e014c5e88083989205142d4405383760204929876f0ee21e3c07e803100a631145e48b27188e125c5b380a30c8a304441e883910760c7441088eb101a22cc61c92230d96085c18793b316b62e7c3e68b890612044417087c104e25542029c1bb0102014c5e68371043902061cd83a11639014e24b87190376494c3b8878f01fa00c40298b2b16422c7418e837116ce4c5459288390cca0b72029c719028a06ec051864500a60d6449983710f9a2eec5bc831d03322f1a029c0a3028a06ec0298c17179e0c749738807262a16e43a18c3f10820254068810f106e020427b40538c8a028c38c81450376073402987e9107223e40b38b67248a03c45dd8b43063a26b45e3819916f1014e32280a30e32203444b87c11156488c46984f70a421b2c366808300a6035c4318112934b3b041db8ed4934701242384997a912031a3dcc26704b23aea355c6e919e10f1e2e882b50d5502061e380810f711e2e2e6878a830b11940c245c58b8a288224acbf91496125460e491b8b961c3a484c0b309152386292941c91b755544ae415f82be43a20b1c8db02c6058476e48db9c5a4392446c57508d91d5e3ab8026910707140bc44d39bca246c27584d322c521e60de93f28eef2a946618b9509d245ba0afc16302be3c92338cd9d09ca137c87445c9a48e216443b8cc68b5711d431089a48b032dbc1344579aab20e8a259c6710c721e4c93843f387e6265c96a43f3847a08fc6fd42478c8a091a142c5af050a08020a8c44f08763c2422b8f2102a23c4c0c2c58110a6004c00a888c82a3054473e844f0876061479485d92336011c78d85bf099a2a1401f91a7283a0fcc28c92790cfa1a2c4d18eb511060a8c40189092b6506160a88e7d089e10ec0c28519283a2a120a8cf0908ae3c8421d844f25923ca402488e1259a160478981510eee05dc75a80d90cfe3c6c26585ab096614642b9934d0af116ae2e6887911b617220a8c5ab0b4e3c2422b8f21089e10ec0a882bf0eed05460708865180605dc0a880b307e924262ca89ed1509238614c82a505663ad45288edc8d5700fc6118c510fc1172631e8e3a8b77034c34088e0830b0ad42e4867f09b2061443c88db0d5514ce400803f056a2422227c44f08b62e1a227c44f1e1106a60d48532804b00942dd44b98b6a12e2198c33119412f8e012902a9553069c64d46278c4e40fa27fc1cb17c50fd60828df4803f007c1fa419d833a13fa3e8c781204d062608a900680bf017c0c4477f86fe1dfa12ac05f04a91cee32b8aa887531cec3e8436b87520daa68fc5d51bad08e60978238851308bc14449b38bea26ca686cd0d07312d8e0ea8e84922f176468f43a38746245a299c19b0a6516ee00d8b62897316ec25c43f580220fd276cc5b31db13a6e1178e9a89ff06b427f42378baa08da777ceef28d53dde1af84231a4d08ae4c7822a9ecb08bc0e08f769e8f01248cc4f41a41a3f8a740cf9308d539760e089b891cb23948ae4e3f8f4a239a5cecb9d1b25379648d8f4e9b6f071c1858b3699e33e8c11f8e80886310c46db4c9980fa2fca63fc3ed01ed307e33082fa967340941324afb95f6469a596c29b1d6d113e227913895c317847b24abd834e067c0bd42f9835a0be467842f7a5460bda4aacdd104d1243e997926d07b9207613782650ca6096a2c2c2670b091dde11e8edc8edb03e426045f99a4a05e2253c1c100fa124403d8079025605d44dc440b838201f42488c97228227dc91b436f874a05521b3c367103a0d8c1b78b3883932af44ad41b3904609ba0aac07d0922070409c813b00f6244c08d81550eee49043868b05176602a413782690f522dbc387878708161b4ca0185d9205506be2488557197e269a0aac1b30e0604ec03e8491038204e403d8913165a10143098bb32a0606bc37f81550c3202a413782692c3e2dbc8158dbb0d121e1c12690231b66146c0e4876d1d3d06ce03e81b30d9e04ea0d9c1550c2618640e08bb324fe06cc03e8491183e) (q (ReplayFast.packedGroup 6 0x7040e192370126325c08c8117070a1d3c4dc85a3081a29fc473807d0b0126e62c29237192e1d6c3a480930e9e0e2c08b81c300fa2d042df4749838210142eb81c3179a48dc049813b25f6325c08c963b07160e341c28a89027601f4248874912d209ba3a4c74907da52523adc9b9188a26e43ad80491b2d1d6e3ad81c100fa03fc7fc475b8b0a466c42992850eb6169c2d189b9038201f424884c3247a10346cb816b00160ff405986df01ed26e62c281c100fa1244023840500f226e48cd8f9b2966257413445858e82070403e84910ae22f4403c807b080a26744dc87e501fe161409880b3010e408c68189b0988b175c9668d9697a32f4462280ff02064b342d28fc50296021c1d980f697a31d042b88d97188e070496685a51b12462c5e881b4988f1d042b881c100fa1244623814d1d2e05ec07f810312da3ac40da4c478e8215c40e0807d0922311c0bd817f020a040c1c8896d076e04f2623cc4502d61642622c7410ae2365a61cc1bf204130be52a901898374b5c0494c198022006c6714c159b1e024a608c32902a9102e64b814b08152fee4bf8fe28e8301f44bf874097db335456a4beb80fa1244081812707412f4609480f6979b50ec97d87c097931dc49294aa3823607041d08fe523e1032e5a580ca947b01f48e048798d9630ea1f9c02d096e309201cc7030bae532c1ff84050bf64d145e4856f0ea211943a2874b045e172c51e800f178a2f3435989790592349c0db86c90b6e276443c8a6b140e2a8c1f980c118c648dc6948039267d21e65e2800f10f230bc77d8c6306da34a45ee487985921acc5e2800f29961a6417f87f910f2025c91b8d2900722f0499f8c6290f30c9451647f98f321fe443c4bc98e06175c1ff8bc9058e2f3e3498bcd8cee2f1a5e4c46d0e06532c2e44bc78d262eee3cf81128b9317242c84ab5866e2ad25d7c7870d852e6e3ad8ded0ea5134626884d31f1a33c25c4c23f1ccd27367cc823f1cf126a64d48cf105463ada4d4c2a5139913462698f4f19e213447c5495197365802230cb8912a109864d4826088ab2ebc22a84611fe12ebe74884531d1526a682289a8973708141088fee971b08141088ffe971308141088e8e970f28045478497152d246e73282091cf9099e133891a96fb099c6334b7984ce388a5b1c267205d2d6e1338c6c894f099c253443184ce10c2487c267121d2d2e1338c149687099c7dd498f84ce263a293c2670a4d2cae1338e4c964f099c802450184ce1402592c267203d2c861338b8c963b099c6ba4ad584ce2e6a318c2670c612ad61338fca9567099c6b64a7b84ce29ea36fc2670dbd2ac61338cfc955b099c5d74aab84ce2faa180c26706012a761338c1a9513099c5fd4a6f84ce359a407c267101d252613389488bbb099c2ee4a6984ce34aa525c2671e39141613385049493099c67f4a4584ce385251ec2671a4528ae1338e189443099c6b54a0384ce2d8a168c26705a10676133819c922f099c48b497584ce38da499c2671a3d237e1338d06916f099c6e7415b84ce056a11bc267046d22b61338db88f4f099c3d3417584ce05d2455c267199d22961338cb69147099c6de488184ce33a2432c2671a7d078613381e090c7099c666485d84ce32aa426c26719f520ae1338c7680c7099c031480784ce3202005c267001517be13385ee8fef099c46f47e984ce22b23f2c26711451d8613387608f9b099c3fb42df84ce0b7a3e0c26710b91ee613387e48f1b099c3c6478784ce1e1a3cdc26725b91ab613386ac8f1f099c41546a784ce1a9a2e5c2670b95167e133859e8b17099c2c5458784ce161a226c26708990fb613383ec87bb099c1ee43d784ce0f5a1d9c267076509f6133827c81bb099c06e41b784ce06da0dac26703691d0e12595668e630944af846db84ce3342367c2c310c9197607e85748c774f5488b410f89d2043a2dcc2ad19e1162603e86cf169503a607492968afb004c8ce454d92b24062112c2252645139e0cc83eb808a21921a3c3eb10460d1a1f5c3eb10ea15343d484e70eea10642be825125e604d48ef95cc89cf072c3d48119253e0c8c3bd84e7176515f613381cb0f5221d41918775083209449798ec5109915361f586d700fa12442a680a911fe23022a6c3eb00fa124447f839089ef02a41c844e784ce33cc70c43eb92ea0d1e36b83232c423f8a173cd8b060d08e61338c7e832f099c132824b03aa01f4097812904de06d40cb83ed16fa3ee20cbc26700fa09bc132824b025e04a41248131068a0b9c196866d0ef21b6c11c81970b123cb492393552692139c040419784ce08e4196866d0db604a49ca88a5025e263c30b9279032e477c2f5423984ce0ffc11c434584ce0edc162868f068a04bca4a86df193a2b221a2c267058a0edc5c68fe2864322dc72c42e784ce038415d87d1068e1c141908167068a0fb470c83eb05ce33e2190c347049a0c821f5c2670e0a0aec1f68e190e4a099c15d80e10fa20cc470c84330e610d1e15d80e10fa204bc1a383ea89cf3bfc23587388893381c1038e9287d70aec1f583bf06590d1e13382e71ada263c956824b0f7219e4250432184ce0aec0ea8265068e0c841de807d17f62df413443eb95aa0cc433b844a876b099c4c781e08743099c0e08c5a8737344451e435989c2138c678430f83820faa184c4c91205) (ReplayFast.packedGroup 6 0x49fc93581150b5e027c6948ce50f921ea4592409f8396006409c81ad116243fc93585af115617c42fa85a324fe097c03581e5013e3eac1248157187a076435441578b4616bc7d5845f16b2071c7ac8b350792055c2698b3316be2b34185821482af0eec4318a8d0ae9006602d815700322354127805b02ae006446a813107f6218200cc05b0262049c03e8491003224e20abc05b008a04c409381cb00fa12440ab8105003226747c8837d02fd055e098812700b625ac0ab80cd03f5055e02d80450262072c03e849102ae093c0f04157808a008c08581cb024e04c44b5857f009a016c142807d092202c4353848d098637646948349131e09441dd81570ef2220413187171c52132c6738aaf012e3b1c3758c4c82af02c42fe81b71b8e055a2bfcd290396208c1e087710bfa15fc935496b80b601140988127039601f42488c5907d63f245a5898f1a520f043b78cb906922f82430c05b008a04c403e805f049e168c2d785f503f62bcc9308aa5169621844378fc9204921be0828e971db121862d780e10396218403e849110de24e60bb902490df15d47e4886f19b92356022807d092233643538d29091a11a2458c1cb0232529a3b3c6e7007e0ad461193270ffe167445893ca83e7178c0f94691a592012434586cf058615bc44746239156009a2f4ce05047a37ea2dcc00f092234122c7c29b0a45153609683b48a1316d43484447a59615d21aec2ab0b710bce17981b485a32eec36042978b9e188a148d58913550a2e148813b191625c414585e90f3e0b4469485d5045e01ec03c802d05272f8c132428b92e20a2a148c291004235046b08d8b14210a466bb8971045e1754359828b265e2cac2f482c3251e1b8c11780f70ef2100c03c812d281235246cc8b0716850a2e3cf822f130e06da0fcc96b00ad060e15e8ab31b75039634582c100fa05240c183eb03f20a2ca9083b901ca04e2145c07d04de099414882c100fa05241c7828b289a060c3298bb705e201ec4f741f985220edc17482651fc6194c5db41838d160b040c181f92692103a148c2c103ae1d443a681f91fea060c3a393c5070a0dfc16093c5066e1a2c149801d004635bc8e88b150d8601f41488ab10a060fc4967858f0a12119c2a189af088d0a4603e82972b9620720fcc6b50e8e1a2c0eb81f907ae1be42cf854c83f31ad4160868b03ae01f414893c506fe07e434582c10e9a060c03e829105264f1400e837f0ea235bc5db8407149a483c238835d04d50a4635a874d0e8e1a2c0eb877511aa377a0c1c07d05821d4434581d70bb2060c14a8291177e005401186c323361d9c23641838bb21a2c16081d7030624e40c7c5d917fe1b0a0c1c68b058253cc3a88b5501da46c400e8023002a0dfc19b85d90e9a1d1c0eb818f176e1b0c5a0919b03061b54317841f13ce50cc206418f8d160dfc2ec81d7031d2d5634582c1052617643a6874703ae2d5449c867b0eea044a5aac68b06fe17640eb818f0ea21a2c16082930bb21d343a381d70eea3fd467a498b884e11b23b3c74d0e8e1dd44c58b54852f094c6288f6c844f092c113414982920e14a37868b071a1d4414a8015003a075c72e41498d160a5c35d8767052a0524a378c9698a3194405d4767829a4ccc14b86bb0b4a07049568ac91b750a5e0b9936b1bb61d9c43f81730d1631443cf8c530d86075c49c8745036e532c9b58c5b18ce0a5c67a81871bb6099412d822318da00b403c80f698db1d9c03d926498cf005400e830e98b70bc42fa8201003a1f32629cff728de0602628c173299637aa5e8c90f04d129b603e8ac682e71abc35a817314da2f42624c00f092224e2623d19b002a4f9a5e8c17307161d1c5e88bb6988b002c5264bd18f3a1adc5a087891fc529b673f890f8486005c4ac4759849a55620b9c0a902e507e64ac893904d505ce5e8873717a208bc35786b50f3a05cc03e810303f21d140db895914d907e60e08187045e1e743ac890f1eca05fc3908d2503f209920b9cbd1045e1ad43bc8781132a4cbc0b9816d01fe040c5ad8b07179a292a601c61b1a752f4637d87031a7616225e6c129024e03da5e3c1290fb924c649893b28f9f24c43e74bb78e9a1d1c0db4b97808e466a5c8c1c1131e3f125a0c3d702252a9662c8bb6937349fc6974137880a04da3bbc1190741043e5ca8aa50eee043c7ca495faa320e624aac76f0f3e536249ec3b710450d7e2ea878706bd0b76a3782c30d161b3c16e838501521b02498c93d047e24c23adc71b172d09de102807d0eb609a413b8265038a0df44aa895f12c525564aa826492bf01f4134823f04ca07141be82331d06255630d822891cf0cdc947475b80fa0bfc4aa826484ef0bfc80c82771ba2099213bc26505fe0df40e082771a0608a611485790ec216b42da81191a8d09de80c82ff04ed1d3e03d807912be30b23a4d2c104a20fb2338c3d70b0b2f1c36043f583323d5472741af8ce2066208bc75b0b0a1d0408b810501fe040c9e88177035e4b24aaa802100fa12442008131295e3d144ae89af172106be08292cd0b4e16941fa8c03259205dcaaa816d27a2040c07f8741038201f4248874912ba26bc60681af0166123c6c28ac915cd0fd608180ff16ee4ccc1fa80871f891d260bb89d8822f16143ad8749022e011c03c830f0e9e0e2c2c0cd5f1fc5045e2c2875b0e92)))) (q (q (ReplayFast.packedGroup 6 0x124431986910c9a1814482899f16e51cf62ec868b189118168bf8da508020c8c319926b0cc21014372803f0076399448d8e771cfa39c42f085c70c0a22e43d98bc32b011a468bf8da50f4a27e2319c00f0922168c2d789768b8b0ec45428be71a06177c2e246218d921e242fd87f888a311447e945b180fa36ca28cd2d119dd122e9d38489811a06d2221c1b7248208dc385441b9ec62fc216ec6530ca254aa166c7950c6616c2144c79111d21cf20fdc07d204906be873823f1db5058e244890901c232b2001c405035e000c2ec870d19220f7c200807d0b22276410e819512fe297a004cda90b21000ead38163035e1004202804710a610ec0fd8289059a3ae410880030dde00241f282dd0b91002676a8ed127da22e442f87b30bbe0f142e08ed318c618840048b1a859b3b7c144c1fb2b4e058c0d78401008e08fc83a90c1042200ec37785df264e2a4c14d90ef209a1a4416e41fb880a3b74202823f21d5058e0cc81af080201f42028047045e058c3d085d9233607ec9a282890886158c1f282ed0916106c166868b0d86569c266851b12e22572166c405008e110c0d787a10bb2058c8cd81fb0ac6122c20d8199268a0b345798b5d099a253a245c5d92a7e56241664443880a10040d787a102c617640fd844324da1462176cad709161a2434582ec8887011c20281af02c61e84221840103320a248cd85d903f64d1499787ef0302223a3f7c5d903f6466c117953f0fde0b32144d0c915620a223f7d58909821c8c98c95428f430b5c3d044438bb221cc0fdc4430d81058e2028401035e07ec0b14289a19a42f483687ef055600fca8d4163960a2ffcb0886e50512058c28ccd31091d058e0c0819900fa2afc71c81630422269a144c199219a42f483687ef1ea6177c54c41fb835e1cdc0d7819903f60b3420081af080a2c14023870d0bb20f94244919b17fe01f44a789d90512106c26680310a350a2620b84c083f710040d78405160a011c38685d907ca12248cd8bff00fa14644ec897b1b6506be0d788231fc6208c2028e0a835f1d0403c81fb035e1014023813105aa176446d8289202a1cc44ae87c885130c94132813105aa194c4ae93c90d7a4fc462b957d05121fdc11648db9f7a06ba2e1c49718b907ee0d7831b05321014023822f05760af40cc807911b60fd44e390d321be438c06a85c30fc207ec7e349c7880a100402381af063601e446d9409187a08bc15e82bb07ea07ec77a95ed189a30ec37384f121ad07ee03c813303f6093c5be8a8716c5236e1178ac501da1fdc01641af8e8204c40958401035e17644e394cb161e236c6be4b0f835e1764200812b138e2cb20d7c0790262100403e8405008e2c5461981af16522c3c3c49357165b1aa44a74b298fd611ec07c88db83b230f20d7cb151866236c59487eb181a36cc5ae83df035e0f94aaa900a96531db41fa8e250a352c560e387eb0eda0fd46264b0f845e30346d98b5d07be533c1fa81af07ca00b41878cc915ad2c0e41194329187049c1da488f80fa2afc86a851a8fdf4334108906c8f43324438690308837106c76b4583883e2b5a28cc7a1268a1e1c44744dd820203843f7441b847e4362001cedd1d721bbc770870d190e0a6476e8eb904224c1c767869905ae170c62f8b0309ba132c76d8ed7030a160c76f8ed51da6146431084410cd6166445c88c310be200c20d800303c52c0e76e8eb904221a643868c5f16052bce0cc82ab20792b36587823d16512ac683686ef21992a5e1608a9695330aac9934a978d1603943624a9580ce50a2549c2ad0dd2546a548d14d22a213c48944a8f82322c52546c1cb116234c46dd4a8780f201ec576446388c63f3a533c131081928461df826e852b008c72b82949403083404d8ce6936f3dc405e49ab927e2a2a4acca5504923ba20fcc49112b207e2291d05b224a45242918fea914f229c953498d88024dd480c497b8a3603cc55f496b8bda074c499858492c705ac0b881b4831312dc0c449399712399c1188f3a91ef23dc61148f385ca0ae48e8415f82be33c219dc1b706761ee246ac07d135d23464d88bc50aad153e589854f160122d615882b319e121c61568b2c90d30a644db486199e20d644e94857840a3ebc7e88f3112f63fca41fc8d112c51f4e2358eff01791d7e5f5830e8ea7101407b47179cd608fc7ad4713880203da339c07d1ba517ce03e808304922ce22bfc71310ad134e27b8398888f111c2bd43cf8d02010c1e7447d8df222941af43c986b2364217bd1bf07fa17cc17b4263840a3faa0b4d14922aa13647c140c98f3a1d4c0b4849110ce09ba05ec263017a2a4c064857f01921b945338da1152e0f2405e8a930d963484479884308fa0f2443884d28aff142c54843c9879211f623e8a8687930f2406440bd88fa02f2269c07d1401130e03580f6896318e470040bd819202f4543447da41a2a521fdc1cb065635cc68540c981922a6205eca9512fe02f41e4c31314cd02f61e492f100d601f450080bd063a2a3a1e4c31d00fa280454b82ff10e220fc45a8a8f170e19cc53340c981fa2a5205ec1bf014a02f406491e3131a1d7c3e98a9910d211f420b40bd88e602f45c3826392fe2a5210ac19b096108365f88f57180d027e106809e82af11840ab823f1245055e11f8b8c813f3f0485740198032016c0e588b10272) (ReplayFast.packedGroup 6 0x2f2c1a88bd90e3249140d7929517aa1b2c0c641af82de007c0e0811b027106263a08bcb03022d14351873302de007c0e0817b174a05040a68bd919c21d6c5728521173223b42518bd511ba2f743608311215506060b7801f02da04ea0b7c7411796063c1a8801f05fe06041c0838d06360b1c15c832917322f7c5bd8bdd0e361a743668cf1035e15040b781b10512240494a84cd106e0414415814717b209940c4892c835f007c0a7418f803e102a0c0c74115d505e615d80e10fa2075a090cae9024105b639b838702da1cdc1c08d310382040c03e8491154626b43a0826504de194c0bc818f148a1e9433c8180831f34c403e826f020a124461682650ca60704081816d0e6e0e040bc873b154626b43a082d3031e1f240c0867906bd063e03e84912c421ae44ca41819e6a46f40ab8c3c82f334c44d6927f04022d8c2d185f505a650b4571416d871a102a0b5c2332035053e03e8491020a07040818e5c820b01ec0e1813b03820c945299237002626b49c08179020a26e48654105a5f601f4137881d17da1d6411692470cf2468c2d68a7e820701f42488c1881ff007c1c6818080d33da454c401f81fe040c5e6801f00d221fc496826506fa07ea034c069003e2f3408280ff0206070403e814f036a24b4134818f02d65884360416b831e05ac5e681c101fe040c0a781b5125a1d840828069072201f413483511116007c437816d26b61d0443896211b6e04320c7c10500d205ac1c88bcd038203fc081814f036a24b43b083511116007c437816d26b6063c36088710ef205ac0bb8bcd038203fc081814f036a24b43b0819700d2007c4a1418f8f021de40b58177179a070407f8103029e06d44968761020a065c0348391077601f413483511116007c437816d26b61244059874107f631144a494c70a8a1b4437287810ef2076443881df0a9e19c40c785c4832f223c119823f1d4105b69af890c82d72f340e080ff0206053c0da892d003e2cca0a7c01f0206070403e849102d626740d781fb07821dc40a781f51219053e034810502d606bc41186c1003e37440a7816d179a03fc081874126b6410c0e385450b222bd40cb808117221ba4250823d22ed06be034810506ce065e0a7816b02da01a400f8bcd020a03fc08187410b222e442da883110d215140d74069803e2f3407f8103038201f4248818704ca09bc49687dd044e1e7c0da8a4b003605ac99789f90b21007e00f83bf063e0edc5e6810501fe040c0e08069125a16440d3825917de156a034c01f063e0edc59a801f076e16440988bcd020601f424883a100d2007c18f83b302960efc19580ff1722378c2da862b024625d200fc10501fe040c03e849104ca09bc4968bc70ca60ecc36f83cd103a007c0cb901125c91b7e07f810304ca24b41a386df14de2cd63b5859094df041407f810304ca24b403e826f0ca6374c40e819725c921be0b58177020a0704653886f14dd2cce0fd8264928703fc08181050e8207042a085451286053c98c8b5a95fb16d46a288a48ae310ac2b84af3a7162bf48de4aad8f1e500a555c5a715e516e632885b895531dc462d497b820a3042091c1231d2916ce1088b2284cf1b4c13345278ede149a21bc8a5086d06a60d381a8804b004c01244b98db212e2113c38512f507de2d981f6810f021c1134a7b83362aa2313c6770c4d254e0d38aac803f069c555401d803a007a16ec00f05b90676346819c926f01f4248435586a20d52407c9531eed075e0eb880e8c2b1e0430a47078b163bf2006c4e1001917e638385f882a7054c49b455b94f606d21d3d0fb074d152e2ad854a96570eac6374923971a248a293c77b0a4d1ca62ea8b2a817f06ec05f40cd82320332117c22f0e512ca63468b428dbf04bc36f4aad83362ab2555c19b155509d613a8f8496372fbc178833a962b015c0da487d85a62b3c43e829d99e23adc14e89a89623074c2d78af304012c3e108932505052bce2da868b1a652b8e36082850d79222e4458d4c95af0edc76349d1876e21c44e84ac580fa1244543807b1a860d3a558c09714252a8604e89b695331d045884a5f950e48ca4fcc24d045a1c840db497b96ee003c0a48d6082b3003c0ac8d6102922dda48dc97f01ee2bbc4bd8713123610143c49357041a271e8a88211237925ee4bf897a935f023c3f6497b8e2625ea173c2e715c525ee007875312ef10345778401123625dc3c49357041a246c02384010f1212448de83270e6219ec3d6901d060e2b8c9c48f4492ef26bc2008e2492e338944d7491b8ea6246c0238cb492371c34964813a920b04ec202870c8bd30edc13c423b8bd208fc11d8e3c91d346f4271871691b71c5c15890748aab15546ca8d92837b06f40df89fc911f3c8c118903290e72ee41d641f78b4616b40fb8e3280db1e743a386b500d9217e3088d648ff335548de47ef995e2a847ba84e5223d1e5633b835e8f231014235436590e20d92302c04300763b92244cb4b1a910fbe059802d0912468a042c5a30b5e1b4c7d540078f22181401f8717007636948bf80010dca01f4200840509223d4c738870d1cfa177c2ec82110b8e182445c87b307de001c27784f108e611d473b8e730d1258140c2808512ee269a3c8c03f2b011a465cd83988c6729c41cc80028c0b18141d2459b80fa243c2cd46059b4a45fc2028329001e)) (q (ReplayFast.packedGroup 6 0x11a466284230a09058e30b807d09220f841ff8f47149217240b141f5826e097c19281cb00fa319495b83e11491073e02981cf081a014c4bf83b70f5a0c9418f832b039619dc089870727521fac59641cf80a6097c1db81cf07fe3a020e7c7ad03963194abe85ef14fd04de02983b7003e48dc4414053876e04c40958c1500fa072c1958325076e097c4bf8131025601ec2d681cf0f5a07d409b867b0c9a014a0fac47108d648e4234852d084a2c520e7c6c105fe15ec0c0894f0b862e540e78f23047a07d22e1c8530b4a014a2d6c12b076e0c94195807d03961eb412f84911f3e1d5499e805380a616422c6c0831d3d156e0e58f1e82f71ea40bd41a38f52068a2aac93710bd153e15e89e489d3398c11f8e0689cf002c24383fc89af345c5748d4484c73d04131807d080a3bfc20184d7004613a425084e689d301f420282631dfe0b8c20184d7004621ec1348dad13020fb402644e79c4a10d226bc263080a155403e8eff092201ec03c802d011e408a181cdad2045098e03e854f17e2156c2ea840300fa124413183030942126c10643038606156c35b897b0af62e746da430384c6156c201807d092210143498703082e1be457784d713862aac344836f0af62e745a685e71faa0c0c5bf44d795de05cc35780bd169a03cc26b871720f2498455344d7840a0a6c15484d701ca2edc3988fae89af139c8c242638ab6098c34987030b19098e20290fd0ab6175420182631f0613a426b914f22922c9c9e486890af61c0c20b81c101cd098e14c840521fa156c16491bd04c64f522c6d1bd04c62bba2adc07900fa28cc2e18127025a01f4248855b1a92263c03d840302021224484801f017a16b403585fb037630145f28aef0b1a58ac6038bb50c32346c0be87a90c5e068a2e1c55b1f7a01f41378d310ab60b5c16983bb07721e9c45882d706f60b4c67287cd0b4e3f7a2d6cfbd0ab7156c201840502622d347bf80f912ca2fc22adc07b00f2156c01185671a6e2d322b3c01f186d156e5a6836518b234da131c2630aab01f42a7c40312e1098e2a78263283639222a7c05b04c514864e8918c89ab13543f441ab803e06aa0aac01f02a90c4e626831316011456368869689ef2f249ab42bb857607ea26ac28f05ba2a22049c01f012512e603e8ce70b86307223ccab915810dde1bb84d4851b4f9c69e404d81ee01ec02680f700f201ec1a3927f0c36361c07e828d1a3627bc12d8d31139e008c62c8d4d10e236cc811428d8c2603dc1a38491051a273c6e389dc851b186c1b786190c2603dc1a3927f09220a3401180b10e762f8caba881d133e1a1c0e58823158a0e5a146c61b06de184c07b807900f6124401684791382267c1468397160511e632b8932809b03dc1a38dd300f201b42488b050e1a27bc011874f0b2201341fd406da4fe2c92026c07900f60d1c30d89572c42097c3298b250da609141fe806d009a067c096825b15021adc658404d9226078409c804d034e092c8c887d687f701ec2488dd32482099c492807904de072c0f0824b23fe340c17d902280db145439d8e5700da0e5a1b7c01f06dd0f361c780ea802f090c00b83b504b50e6e06693b4871f08fc7534289836a161c81b40eb851242c48ae80eb071e400a144c28905fe0e6c03c835d19e2100c20291750fde0f2c88f8b231f12274c71a8205019e3adc8b490030d2a29f492e428985fe0a241cdd17d15e61c341c2c21115310a26096812700f2011417f807d08063cac24882312076263c10e9047076903ae0958131026601e467880eb0796447c3f78289070a45f2144c92110921edc098820912060ccc1588b8f0cc2528a075d17500fa1004202913522fa0a2410480eb1172307c19940eb8f662014a3591cd191a2f0ca15847309de451c8b4824301d636040da438f9e560204118808320750e162028403223e44d48ba8385200604c461a88611d6d0e1632c911f29ba211c3d9915d1e5651ac6468bc308e6451c8b48afb13d10d06579829d8e1a2a62144c5cd1c3909ae1f084b92b2d089e108820f1c0505460a88f2683f7038400f810a83ef0e6c6d141f595ae3b6a0efc9b715422ac20ebc25103ae020c3eb838f04de0d0433c8b21153a0cb20ebc2e51ad21d2492841b1877209aa0d7c9a9055a0a720c4c75d203106062aa8b9c82f72654387416f8bbe171c587414ba47a50241ff8788822f11e449840c9803e1d040c7835103022d1406488a1106a045c0548b9902962f645d285670721052e8ec935d04e24a7c5bd41178192228441a874103022d140b7818f06a2007c0e0811702f62e940d3814d029649dc5ec8b9923b24d741388b7b251e03340fb81f500f6201a08bc74117ba032444b88f903022d140b78bcb031e0d4403e8a2d003e1504916811717be491438c81b117b1045e3a08bcb03022d14350811681931d040c08b451796063c0c48bdf01922f7435081af0ea2045e2b78567176a045c32c41af8e8203245ee818f03122f7c1c28181168a05bc00f81c100fa2b9413783111a9a1e7c58b85f881931d040c7818917be0e145cc816f179601f40b980c90e8215042b381af17b106260c0818f0e6613dc0c441af91da051c5ea84a311b906260c48741179606045a2873302de01f4516801f0d8206bc0d8c565176a1a8c04d835d1d9906be3a08bdd031e06242a08181168a) (q (ReplayFast.packedGroup 6 0x4152209d08d0422453210dc4cb187e104c5488211210d03e607c8457043614022e4c95d1fc5086e23c8405043608fc05045c38bb22b8a2d6c74f005a07841dc895e8a0303e423c85008a87162c15c83370b5a2ad2280d5e3047e356a23cc249204503e622b80f908f21402297c0830a5d11e620284790a5f3e9c4a8447988f24ed2280c0f91f4e04ea23ec6770cf20cea07cc0f908fa03da07cc457080a03e422c847d8b92406222cc39b12a103e620280f908b211f4afc40f9880a116423e8dc501f224641f1873d284503e613280030802483419280f905621aa222cc40512a211645868264895f0d2c1af447d85ca4ed223cc8b104c904de3d6813688b34ed403e88b104d907560ea92ad0bce08b222bd103047e3b9219ed02313b2115c7f1826502621a3c0078b7d067a34b4923875d08b229d42028039191e36ac13d83fc88b31e7c253839488af08fc72844439476367c4d343dd87ba116c22c90a887bb3b2c22b8ec686cb2bd43778acc86bf0e4c31743578dea27c21a3c2ab05363d32113c227165d0c1e16b82d306f64aaa168d1bd0e2e1334272909c857b01f424880b9076a361a145c70d1ed20d940e3427d8d82007c09680450d5a208c03e813104fa20c413292ad009909f603e801f026204b41a39191008a1ab408580df04fa208c026826484fb498c043427b970a17e488284e51ed508de297835916b108be361933d0d1214020acd3c904f61af20a9c723095d04766f8823f1c1d044e33b939681ff38ac11f8df6812b025401c8752812b025407f811d1a522f3a04ac0ff012a01f401c815302260564080822f051609ba117c07d09221acc01c85d50bda4a3448a8e1f049203dc69380790911056607f8bcf02a5044e04a82cb02a61d343a385cb01fe044c6a9415381fe047603e84910c3903fe01c86130c361bfc37c807d04d201341268442812b01f424880390baa04ec03c840501fe184c30d86ff0df20554131811d00da02543ba847d07ba119c393865c823b00e409d80ff0c36098c309807b080601e4698807d092229740e5813903c20454a67811d0c4e050e0269018823b08dc65240ff807204ec03d8403080a01e4698807d0922175430e934d01fe050c0ac86790cee184491389870f0e0d7c16892790b3e34a4149874f005a04746478dab1a8a0ff418381530a8623a42b9907e82b301f4248861d158e1a4a0a1c039027601e4202840301fe01f4248861d1a6217540a193970d26096c4194143807204ec03c8405080603fc03e84910c3a34c433b82d104b634a413240ff80fa124430e934d007217542f6928d2c7e02544b5941b03fa170c4588655089a2aa4ad884711a9a407481140398e0600e403e844b0dba4d2204cc479155d00e601c807d09221b7a01cc73706360b24163805300fa12444bc8039038226e413280ff0e52041460a873b122500e639b86b300fa124415e82c70baa18444bf885f0132056411780391b55026603e805312fe17ec34c85d505fe1c0c39b82c705921acc248885f0c220c6c22686e304fa26ac3698541145a02642b9803915162e645ec8bcb028a1c7499f8199028627548704143847e08cc5b540998a8212442b1875513b62a2c5da8bc1173202640528143267e3e3a13ec44d0d921b4c2a0897f00fa124413e85630eaa0d5c3108ba70e910d5e0ca8ac1180e296c1ab893f137a1f1a3aac42917b509f6364854112fe01f413e81bf0e921d6442087f10eaa2b045d583571b964c7a3acc35707591d563f88837189a2b045d58c6b253613340a34749a0024fdc9f9427d94b61884503408d960e263c13e808d0ec51cde381861100fa124499e85c28dbf1c0c30ec5d50f924fc42e1861c86270c4c5e546298c5219e42cf82f115f91b4e997844c8da3020c81146cd801e124443383d687070e0c6b046718e5a4902321c26704dd12ce32184b287f71914b17426781fa0cac0aa8aaf04d203f43668c4f068e03f449a86d11a520574411832b0f5203dc00c8267126a34a407e834710460cac3d487511a361fa41b28b5c84cf099c942870a84cf03dc3a386af0d6a099c5f1890f0ce20fea366c0fd0d991b465b7851a8d9b1ae452181bb012e2a6c60981cb0656208c1a3826901ee3ba405c8b6f00f632f235cc74118951a8e78d8ae11d190c3e00f830e8d0f04bc1804659803e3f2225cc50b0971195e00f8f468c5f0d4c001462b99523c322fcc3591709179e5438b7c8b93014c13245c58cca22ba2e1c6790f2916b63dc946900464d9c40e440b81fa146a1fecbf107fa48345d843fd80fa0eac5f8897f04dd0cc6b0b826483eb007c6cb41cf80f201ec3af41638eba09920afc11501dd044e33b8112826f378c33d405382be007c09b825f064a072c03e8053259a01242eb8c651491014e0af801f064a04dc029897f076e1eb4195840f0c22185c33b81131d36262417187390101057e09b805312fe0edc3d683250656073c02581630c22185c33b81131d3607d4187898903020b8c39c815f017907d60e58102839f0edc205813700a625fc12f83b70f5a0c9418f832b0396058c33b811301ae322c4c48013246e1c1c0c08a9f17c1058e02987ad0396319433d864f14fd04de09b805312fe097c1db87ad064a0c7c19581cb00fa12440e791df03ea184430b867702260cc46458163081211c4235923907fa) (ReplayFast.packedGroup 6 0x39a10dc07d003e04bc52441ff8ee606cc073807d065629d20d9c92701cf1d4c38685d901ce06cc5828bff1fc506ce386807d0922208c0bd82cb0ea220c2073c70d0bb24904582821502761004023841707ca0f8c0d9853f0d12039c0e5943283672c1438683e302aa03f403e94570365019e03381a91ef2139489741a9899a132c67840679ef644cc26c912c80ab05ac02a92c7081206a41098237021e019c2fb936f23fa2b9c175941b00be07fc0078e110636086c44f8c1506a9086e0ba81d683ff094c2fb805f03fe019c3ea8027021e06dc29383bd1fc506a610d8e431c121394720416b80aa009c963873100b61f540b585f700be08e412981a916f9094e03e8a10847317dc02f901523fa059402d87d50e62009c7088b7d03521e7c4aa81f1113d05ae02a816b080d08de6d3835913c1086601382990eda08da0b5c10f00fa05ac1ac84031ff617b493f92f7186a405411c8323046e016c3ea821904c505ae6c68c35046e100c6c6816b0473043c02d85ed0faa49fc97b8c310eae19e454e416b80fa009c087826302d63cbc02d85ed0faa49fc97b901506460866225937504f63ff42ae8db282d7098c7eb911500b617b43ea927f202a30c419186a9089615748e2405583ca081c11c87f9053a0154af087ef004e043c20182531b322df4347816a80ab0794103829d04321fbc01383cb041201547b78f73051619dc33c878d047a2aec099812b00f201ec144868f04663cda145c7ef1ede08f47f183b7157501563f7802709ca0ad46d3807d051e1304201905121e21a042f180550516100c8788027021e19dc33c8a2104f614942d590f4851f0a3c20190f0851f13bc3f7802707ce0f142f1828f0cee19e43c6841710be473430f88550fea1a6c340823d038e414415c889e85170a2c3f7429d9c82574c799423986b208243fc8da704720a3e3f7807d05172fcc1294239840e19dc33c80270fde086c3c6823307921fdc11c8253847a227a11cc027021e1a3c56a813316fa188c27d8d9884370d64504420b8d420ff20f8ca71029a0d9a01bc03707b5074e5358dc915c9036607183f724b900d606c84aa8003115c07c8001006a1632063c05b00ce103201ac0350dca031c0e982cb2662195c7a441d3a53a012400f81d30cae042ca0480df07fe3da402f83b283a71b940e98049058a3da42eb83ff01ae502424d93570b6a49cc211808309ad031e01a80c7058a0b2c7b485ed080a229c4b940c78092007c7e480350dca042c06f80c707fe4a8c0f8820b1ed20ecc24180b684171b043a6891683e34a8c00f91df1b82121c1d98614818f012400f8fc9018e00d437281f11462592c61e41f18dca07c4946897f12e507c620681311ed1031e2eb85d914ce0a2a01ac049006a031c1628657003e04bc08591df06022a640f883232c7e10320f8c5f7161647fc8f640c7806a2a6402480c70bb20b2c9648657012a103416581d3003e37cc46e8cd9254607dc4a08560818f1c3468d817d047101a63938c24806b016c0988035080a2a643868b25003e04b42ec8a970ee20c0404282f8806b04c416584050539000607c845717ee00047f8823f1d15000600080c7006a0b14034403583e2082c373800104360edc098902302e2094c01a8eeb20be08fc7574253867a37f20b8c3b701c2377419b8171010e2acc147421b818e0a72105c0011f6101a6386806883e3031c4054121857e012452840018596195c2ec89d7018e086c12982db080204842e386ef041622e43d988050002572414d83388003000401d8a0b03e104860909128867341645e1905485b70bfc07b42538596195c2ec80c7009201f400f84910216477c01180df1a9e04c409783b304a6103210dc0c704363edc06382cb0cae1764024807d0262007c0978491081a042c8ef83010046037c129c2530656237471f826e84a707ac22f86c3201e1d3427387868437176402489d71f5e3fbc165865705fe1bbc14d81c7248203f403e801f0922477c10d83e519ba515a10dcfe91fda131c5ae4121a29a163c82e40c782420a6416282cb057e101410d83ff04a638bc70b8e271c8e37f416d803b018e50049ec4253806a17440f188010f963d2c3888fda8437101484a8e531fe63adc01a82db07fe44ac4cb871082431d4c09086fd011b01f4248808c824301f432b85d7092202340908253003e0ce207cc45701f2086c1f585d713b20b1432b84590432023437e8121003e01f41298339858a02341db83ed0e5a266c1c9425380721dec33b869717a1048637e8705058a038403e847d067609a412982c507660c8c19c408d876e0b1401c85d70092525403e801f011a03843e88ddd08fa4e5c652408d858a0edc094801f025e01243368cd30ef21e040468399250a0f94180868f024111661f5821b235a17b4162804900be258c09786ac8827017c35643eb87d604c410d43eba69e0fac9b7840c87d7086c9a7824f07d61804162801f0d0d0fae1a889d884371d4c10c80491bfe254400f821b07d61b3c22c824903d10fae02d812d024e1c347b484dd005a263c0f4421b8ea637fc4a8801f025a086c0d3805f049e21342fa845927060faa10dc7531bfe01244a8805b003e04b420082190d4e03742468c371bfe254402d8a7d025a0b2c15f870d1ed21f044e3821b212a08448ad421b8826132c10d8c3f09e2))))) (q (q (q (ReplayFast.packedGroup 6 0x42f080d281e300cc330802b2046276440582410a5e020c38a85e1192a0004069c6610b8e08fc5878f86806f093c3bb403392fe00cc06980a107a603e4202802b17ea30f408d809301a60f4c07c803681a7408c01980d30f3e003c04a8c8b0ca6092c0788c8f01f6115c24883fd0bf20d1407b804500f204b446140fb9bf211aa078c79f0496092430b86110142194c12f800f09224dd48d1840324f2491c31680f70b160e0c66940d392fe034c01980950ca600ac81189d9049203dc1a2827b160208fcaf140d3806619e430b8611012a194c12f800f092200ac03580d32046276419e82490496090403c807b11921a9c2d688570b162f8a069c03308060c0c05080331532100c0358095027e181422b825f048600ac1ec8847100a408c19e8fb1049209043758feb28564492019c25f0056034c035833d00560904050825f0056202c0198a990dde2fd2069c0f70ca6257421780a1204609249a789d915322c4c58081eb0d3a3ec2050c61b0cdd00de007802b141a025c53540338056408c4ec808312a256fc19e402b93b200cc786802b012a3c2481180831d1617840508f0b0cc2034c2e983d30786164c199843b23d60b8c31a88b9248e23843f383371e061a0c75740338d3200cc1598f3d1daa03c48114033806637f406985d313b203ec0b88801109e00da0b8c0d30ba60f4c30281e3040e05c481140fb81a6138478240339e16212c34c80d301f63b040988f3d04723abc15c80330e661df47818a0f204500ce07d80331e1508e606980fb1d8204c43528e7481f73c1406982ad047203ec7844239847239d478286eb055a034c270802b0c36071c15f83cf1d5d08e678286eb055a0bfc06984e1005616cc11c88e31e123abc30d8a99038e2bfc97b927f03160bc412f824f05de0a04431825382ea0e5207dc211260d017602286ce80574064069805d04a60f4c0158ec10072101a015c253005639d478280d31646084407d425381a63c140158e7509c6248442888031e1a308c0ff847915fd00ae02e80d307a600ac04a84068057034c02e83d30812034c782805d1de23c34270892110a21f0c121825307a604c4760807d1dce1bac15682d900560c52129cf051d16094c1038aff026237f2129c0d3285653c440484ef09e2213c7818921266e1384786405d83fe03dc0ff8ec11e0a034c02e84031e1208442d986ef1cea005e0228a9900fa2c146e98b25025a049c026824b002d07fe64c89d882e3020c74540d39e0a07fc73a81711e1a139407c8ee501a61b9c7848405078e37f2069c1ff1cea05c478680f9184620049188f3d1e0a13949e380d31d5e224c2998f03098213bc2884171812a3c2c78489d90b8e3b942ec81ff1cea00fc78280f9152e3abc06982a302e2473c26684df0ff61ff47818f0710261edc344875127921b1437282c70c121664760859d0cd2209413f95ad01e907fe00089d882e303e43f085c701f7025478440f19e1a05c476082ad000203ec2b48801109e1fec40983d30c0a03c41368253057e3abc0ff843b1dfe23844f68f03053e3a2a136c3d31e0e0b8c14b417180020f4c30280f11e1a0b140b88f0b04a63abc31589f31e0d094e7868e75000205dc78284e104da3c0c50780e3186e3abc315810b1bfa1a044f1801304a63c246f1834484db3c34000867f04a6309c0b887330c561df2129c4e10b9e3b0407d86eb055a24ba0ffc29927a903ee0418afe806707fc11e89a504ca4c144ec8ec101063a2c2e680fb05320b1415c8e751ea63abc069803309da16ec31e881a8067034c1218ee501f2308c3fd8801100a48c4a158ef1080237f40198f0481f70e441cc9451065e05740bb8eaf1cea0a9c40c881724621ffc07d80f9184507fe982823d134a099412689d91d82020c783826d1e1a1cd40ff826f28a218ac1298ad307a603e20ffcf0d05320b1415c8e751ea63abc0ff868101f223da137d2851e1a3c1c137876f0e4a1c8c38f93670d22491c14a92d3128a11b4757862b0cda23bc3408acb0dca28bc07c426fa38e3f8a136c265049a02542e482c704ca093419f885d03d5094e78384711e160b8c39a8b5084733c1c785845d0da22bfa0ffcf0d05323abc34087bb1e15050e6988aa2827b03dc02e85f726de347493541039d7a11d475f40ab8a364ddc248849b0971019602c812d025e03da02cc3a500b24a7c03e849100ca040c09d8d31008e10140f0870d0bb2124413787a902f609a4036873a80cb039c03e849100920194055870d2482176407b80790802032c6128143092218b4a2e817b139102ae03e815500ca012402c84910bae184c2028df323e2260c18080d7084a109c3e08995138227745ab870a80cb1d4c0ff80dd0092055403e84910e1a2c1496486ad197e1adc165882304720194353800314be02aa032c13d00ca103211cc70d02aa01240ff86ad05961ac435b924101ce584494e951d069208e4389840c8473012403e8491024e01e400183b517ad07fe6f984050e1a4b240fcc0e708d9016602c8049003e1b3c0fc87530e1907e602c80e1003e0124194810a80b301f45d981ff0bb21a2c02c83291b3636ec9e28f19004607e45e9885c80b307fc3458bb300fa124409c813b1a620164547804716f20b04615867106d609b20ffc9051766039c19491d109a206ce03e864281cf06cc0ff83e3074a) (ReplayFast.packedGroup 6 0x110e03e844282f724dc0bd41a3926e068a205c07d0815156e49b855a84cf01f4133426b926e09aa0ebc07d03ad06c603e81b08b9f24dc72d404d80fa01320dec07d0379172e03e8a28891324dc24442ed926e0bb22e4c07d12ed160e49b858287df24dc1f745c180fa26aa2dfc07d140116f649b8a8683bf01f40ef45bb80fa2342065c9370195142649b8508829301f40a443f3926e0fca2d9c07d0e850b8649b82e08b5b01f44fd43a1926e0e820fbc93703ed16ae03e901c892b01f424a459d926e2bb22ccc9371cb9165e03e881c8b2724dc6a4458f926e403a048c937012115e649b90128ad324dc30742fb80fa0bea02bc07d00ad155e49b8c548a9f01f43c2441b80fa106a2a6c9371bc114ce03e8a3a8a6324dc65c452f926e2982293c9371849146e03e8a4684ab01f412a449380fa124a24dc9370935144649b8d04816724dc059450f80fa3032282c9370a09140603e8a4889df01f475444e7926e3aca26ec07d13fd136649b86e089af01f44c8419580fa065226ac07d1361133603e8a38897f01f448f44ab80fa2852248c93719e9123603e8abe890f01f428d447d926e16f223cc07d0aad117603e89da86eb24dc1ba4459926e232222ac9371881078649b81e087ef01f465143ed80fa269a1f5c07d14850f9649b88fe87c724dc4e043d9926e27121e7c07d127d0f2649b899e878f24dcacb43c3926e1c9a1dac93709190e9649b899a872724dc4cc4391926e219a1c7c93713290dfe49b896c86d724dc4b4436780fa4dda1acc93712290d5649b8912817701f405d434780fa285a1a1c07d14450cfe03e8a18867b01f450e402d926e00b219dc07d149d0ce603e8a40866701f4513430980fa339a181c07d14650c0603e8a3485f301f450642f180fa2812177c07d14250bae03e89fc85b701f450342d180fa28b2160c07d14490a9e03e8a36853f01f450d429d80fa295a14bc9130a620992103c2071cc90a561a48575032d0a3e11d821315990a261638b3e84d3084c85741ed812a1c3a0d0c43b0341078e81a8acc8343176435e8853008e004c9f886c12592068401c81eb0b7e01f497d92370636264c3d88ae703c5068642980470275060e2ca845b1cbd04361a38cb281ab3e7411f8e7a80ef038c2b34073847601cc0cc8077159a000c85c85b320e901de566800300fa171c85c804309c60f6c4238849100a1edc03b8fcd2bf6178419989030cc20a641518269209a090c0f691d080ef000c85c854f13a64132039c199159a08ec00185ff21b201cc2e390b900860f6c423884910261edc56680032172171c03e90cf00ee3f34afd8333061219841518fe30e8209a482683bd134e02e40c18d8680ef000c20391fd15ce04348264073833208ec0018acd21b203542ff90750b8e084463c403b847e01cc3e28805000638f406085fb081a164401d81651d1201dc0f78243203101ce2c880031c7a0304109803b00e6013c0288e8902ca430204ec09b013a281a007c00f09223e7a066c0530b2e097c114805301ca0684066805301ed068611480950f12014c3cf825f04521d1c1bf8389012a48340078491089a06dc2bc864f19be353468181a084530a2433b825f11b2014c58681cb1a520d44147822911160a2c14b8939055e0a5214bc28b0f3e28ac4388295838e1bac74f428f8c360a26029828900a62c341a881cb04be2364114888b150a340c54c86e905170e3c4f542898f121c2213fc145173d09de029832c84e7046404188e70ec109be34e86cb0a164ff203bc66100ed08d61a485751c3505b633585990b8222f2086c2d90cb503ce03e936c81b31a2406c40d381e60ff2030c13316fa0d0c45b403780f607040308037003e34c449d92b91a9a32f41324061806e0704030825f161a0d4469c822911150186030818b00f2003c248807b133a00dc0e0801f02da34c409c8ac9151222fc33d876b12aa08d2030cd3900f2003c248807b133a00dc0a1816d12fe034c030879f021a0004aff8405124609b622d846080c300dc0a195ff080a357a01bcd3902da00dc0a680d31bde0182069c1c1003e34c45644037838205b4007826d006e0e6c97992f70b5e034c58e403784da016c0b6800f0922097c030807b006d09b60b6800f04de09b40c38e7f00c24a3c4868149004109be0e0801f02da097c59e806084db070400f816d12fe09dc59e810c828707040b6897f001e1244136814304de09cc69c80610f5a097c586838b123a08a400f8e9f0d8206bc3544273838209cc03087a501521352139c7ad123a1352137c07b00f2007c00784911a621dda136c26d0382007c0b6897f001e124403c807b02862674698874f237a34e456481cf0fca008c1a8922d0a8215bc2b286a9097e0b446278c43189a09cc38c869f06fa256c064426d9236007c6a888e907f90906632822a8287007c03c81428473489c200850e82db007c0b6422d8f3e272a0f1c22d103905c640a83fc827f01142a640fb8f5648346af40f1847e00aa069cead241d00ce2fd82ff0dde50b454c400181a603dc069802b027e0904000840508ae00cc97b861b005603ec37582ad153203c41028454827f0004202845700664bdc0158d4f01f60ab428780f081f7000404a8fb081e32b749ea40018002034e0198fa713b1000607880330056408c4ec880b0482216404191eb0e2a)) (q (ReplayFast.packedGroup 6 0x4162d3850881eb007c2cc40c983ea02d4058801f1836039c20740b58192007c0e18329063602c417f840d15ce03d43a08c3d016903d672f823f0b2903261c6818e816b1d0454c8b0105f21d04589869d201a0322058cfe30cf219dc00f81f1063600e40e080b110ca252a058c26503e2000433c86770c2e00a4308801f02d6070c18d82990e0200e42fd82ff0e8207041a882b9071a0e0405883ff029e04144dc923725f60f642a0825b17c6491c3c684e7016a0a6408480f5179631346278d5d0f3220e46098ba12ada11dc4984109979631346278d5d0f3220e46098ba12ada045a07ace451fb21e2c89040b5803e057403380f51e1e02d411f85d122e903d63a0801f187a06a406483af1c96072423a88c6816b3c3c4e6823f19263b8c07a40b183e20e0433c86770052007c0b581c3053200e43a081c1079602c436d80270002057420d846b248e0012058c03903e20e0415c8265000219e433b86170052184400f816b03861d040d680b5010e02c40fe841b021211ac0ff85d483fb07f41d841ff88aa28843c6880e83fb24e4276828a82d707c414c803905fe1d0400f815d00f201ec0958405001a0e841e58fe3005207dc21d93a700ae092c00287ef02d64f5474c40058762001449c41f180721d0400f81f1080610140fdc9f505fe08640b58ace83ef0bfc20d816b09a907c600f8701183507b600f8c1a83af096c80c409d879e02742e041d399963a9468041559ebe3ea48bc86eb22d504f669c8154821f1ea40f640ef87f211f463e802c81ab4dd41f6400d812a0034021c00103fd00366a7840508ae34dc0008263087617e421f8205203200347f9824911c900360008d37080a115c2fc8263087610fc7f183ab1a9e081480c80ef07aa21443e180430dd6003418a867f05b2035493f81c7060e3fa2077cfeb0492392206ac001036502be35587168127074c589404b8052000426a83a9247900a6014804b0126046c198867500a634c2025c0290ca20074066895d0f3e003c2cf8265012a4a1401089b50eba02e420183ff01ee48dc30087d5009629546c3842b0a4a150c1aa80ef0059024e0498c65015e03544bf8029048a10348bf878900021984132813d021e253a09ed2fb246e070460d8ac927022dba087c39911820a6457380b2812702bc06a897f0052091407b805300724bec91387ed07fe024c2238451021e48e45f840d58052035409e84031a62489a0d0d405050e178a09ec0d518ca09944da91bd017208e42008789006e25fc122894f027a48e417340d580f6194400e805304ca02e45be8459129d02be328801d01aa01ec0d08511022a07c402981d7015e0e820ebc0d5034207c4029822b01aa06844bf81d683e325fc0148d31006e489c0ebc4012471068606a897f048a06840eb820d006e38c20ebc0d50342194403d897f00520074029813302560fbc057879b0742161c2bb82e302e1068620084050481035601492fb0fda489c09d805312fe09140eb83ff03e216fc10681a102a2024c22381811a3203543b38f2483e300a497d87ed03ae091491383ff12fe0c2491b8651003a0f7c1f08adb03ee1084232802d06aa34d42cc80990692025c06a8f251e4234643b341d7848a25fc184802925f61fb409d805305fe19442078039187a015462780930132111c04b81d715b63a745e541d785c60832049cc1b012604140a78355084215c2083c6790b1502ce1e886a301660be206fc0bf0d8d02ce060823f1cb100f61ee891a8053194400e80290f561e7c06f81f1007a09143d681d7020e007c3b7800103024b3406b85a703fa2eb42ce834b069a03840fd82811252216405991a283fb3b6c01d8acc81bf00f412280290f561e7c3d681d7020e007c3b78651003a00042dc80df0202038c07086c116ae0d2c1af83530476107c566803b04261cfc770403d80521eac3cf801f247200a43d5879f007a07c600f857a807b091401487ab0f3e1eb40eb8107003e1dbc328801d08e60b8c05e81fd03e200f41b48bad058616741a541f180521eac3cf801f05c602f40fe87ad03ae1dc45a7847303e200f20fec01f030107c600f8bad13760ff4a1d84ce807b00043308edb216e439c01e80970d7d041e00f8049020e48e40c0857b0d820b8c39c836921d1075e01487ad0f3e1dbc328801d003e0e641ca81010b26041c15f859d016626bc1a740298ca219ec0f88029008a03dc00f81d68053194433d80950c2e184400e81f1003e075c07b84030cb22f1410e93750af21224014826504520e5a0ebc2c5068a0edc7d381d71b0d07c6328867b003a2f340f880f7161a0114201812d04ca07f415e41f1803e2f3492986510cf60254645801d000204bc0298265066226d43ae80b907fe22a41d980dd0b2607c446f923919820ddc1fe46018ca219ec20f878d0b16007430083b71f4e26d43ae83ff0806108402585b9052e48dc07746018ca219ec20f878d0b1616d430b8611048a322c43287eb090a09dc24883c300a6494c0c78a710d5215142ba90dc883f185c2aa8583083e1e0a2fac46b09161ef22f3c68d0b3d104e2f68412875f2f7c63983af18c10b6e3cf92e50a3102760df82da80fb01f404e45e3926e27da06cc93701b1178603e8e12827f24dc09f413d926e04f2055c07d015501a649b80688bab24dc561454380fa150a117c937045d) (q (ReplayFast.packedGroup 6 0x15f4280845f0d5a163c8ff40d9812a01740618cbb07d9017604a840f012a4adc2438065003e235403c805d07da101c17b8ae7064e098426d8fa5146211ac03c8045025a049c00f88d5091612242c881e104961402032c01f091a019403484bf012a103c95b840700f22934087853306e201141f686cf253e2b9c2b08a728187025402485d911aa0194030811b02b2030c34493b901c60f1c2b18153084603642f1840c81874a74024801f0d9e46fca0483f9080208042f0406183f20d9a020c7eb18ea04ac099829900821db434a91e12b1203b477b8d8308021cbc7f180611406350495c85b3090625fc91c930c80831fac02091b5116a2fec061404198ea11ec14c91d1065a1b9445a819900060fd41e58f3f00820f6ca2585168187030c1fa81b303e2030e23d83f50cc630ec5c781990fd63d8463a82b521b613c486180c307fe100c54a8f3f08c608ea061c03f0b9a31341848acd0cd61bb435c8029044a304c9518bcb014a57b47e7823f1b5e030a09fc4232b1103d623085f31a99032e01e8d50808f092c09f403d9aae03d40788185008e10140c481910196246c01e845b143e074a065c4010dca062420281910f124d5c01b957d12fe46f4023846500f20f7c4b98099039a0b6c57181d302aa05841a487170196149a0e6c03712fe02641848405039906460c48401237a10143a0822f02364d6448381910236100428185070db21e049ac890700f20f1c065862d1a62075a117c6e5131a07e20c8c47904da17220c4d1bd03220a141618f41050a0b0c2ec84010dca06241178a6d1afd0626372818903f10b0e20086e5080a25fc3c4803726ae25cc18481cd01310a1605b805b080229f43728405172e170c9a282db03f312e42434191880a08fc0e9418581ea355c0c28191047e3afa0c8c191005210143c4942d153200dc4bf8401237a065423283df189a4d5c03c830903f20b6c5718f3918e642ac272952f09121c5a0fccac1039b025c2304191931a064423280e7092607320c8d1bd2c960d9c032840b0e2e137c11f8ec6830b06440c241cd9236302c5f48300832308fc11e8003080a35340418460830b101411f823d0006182c6a68e69010622e474387b3191a100475e40f59aae424c20290ad080242242ef91bd0322422c2e3807901ea08a43868af30682248c53e81cd08ca061484d84cb09e2144c5fe833b11221264b2341cda37a42a4b25948081eb01e42009089237a011c2028a1f2152592c0e6892314fa3b2c07a81f921364cdc38b8c89279907e62788b1e839b01e48de90a92c962c0464484c70196426a0c8cd57212610148de84110802422423a81cd1246016c53e80b7050a1c5c16181ad213613c40c841ad80b606b42ec8215080229f462384bd128e07e457142c3a37a355c20282290e1a2bcc2728c16850b100402d8a7d211246f420282c30e1a2bcc61084f12136195c14292608587007c20290ad080242242ef92c9266e10ec02e909b073613c412483e90afe40220e6d0930802422423a8405215a10440e682df05863efa16fc4050682100484491bd00b629f405b933715f213c484d41cd880a0d042ec90930802422423a90ad237a104402387171a620bb401f82c31f7e016c53e81ad15f213c484d84c111562bdc08681cd2526546a161c4750bbe171c64689a10f66090c45c8a3d0c0d0af6034870c850f103c01c8026848b2fec5da41f581122df20f8c61b2845073e0429619074a36c20dbcfe302e725fc5a2416d803e06ac55e81c303e9026e04d84ee822b2d7459b8b690abe2d92042c82300d2320c390871f0ad23f8a034c0951806021407b8069036e01a435786b51892166a034c6b702e60254034885d0e8e1c9408a8003008e466c9a288231505045604a806910ba04c43a3816d039e0e4c5de82e11745021637d858880d3257435a86af02da1adc7d592411ae202140f8932f01ca0e3c0348047233601944c581150bc501a60b684710d6e02146b894030d6a1abc0b686b71f5649046b8808503e20e3c36b926b265e039421685e300f204540348c2e822b04545d441f1871e33dc9f39605002a0b0c214919b280505b635786b5057a05b20dbc095160905b63a287510d6e1e741228095036e1d440cc879d0d6a1abc0e781f10d6e0f9407387450dca1ccc56684070bde2b9c1e4861f050e47440b684e31f8620bc53b416d959a05b48704287959a06642ff82b702db42d47e3845302d909160738823012a101c20792b7025a249416f8cd71b7d07c60738823048a115c8648095121e13242718407218e29a40cc41b7836e1abc35a890f189240620dbc75110461ad43a2879d036e0e3c36a87750ea2073c35786b703e20a1c074862d095a581407382e1847a0ada143c0fd0d6e05cc54141f18d6e1d143ce81730eea21740f88751050e0d2c07e8a82850f066c0d281a702720b7c91940698a7601a40229232839f0a1c0e7879d05c20f5c2c042e18d5e1ad462481b285871b543df838e857b3124366895c850f033413341cf83660e44abe41c38386073a140c405285909160008dbe848300047f141098b4a042211cc781155108ae00f8c96845303ac731422580a62c32109c38b0f4647920ffc2e1073107c60708ad083930f0c40741c38262129a0d6c5a7162105ae1088a92829f0ae455a41178b3a0892084c5b50b05) (ReplayFast.packedGroup 6 0x44238846b12fe184430b80050f5a033412f8225039621642ba8677084a0724296858b1a2a0e5c07b80ad0bc502464bf861b1e690016008809100a600440538005257a007c050816d031e039c04d80c903861a3c1e68939150a139406c8c4c8143099400f818f1d3e032412584a6800b001405080a780a602c2002c0a1002211c42b2846b00521e2400287a5114a30045c18023039a103a002c40f002211c400f80a7014211ac014856528ba05740e0807b00f204ac245830f080e178ca9e89e707962cc413b829903fa0012053c011014211ac014840f00b607040e1812b0916093c05d40a18022024621d814301ed01f6060855880cb08b4008405780ae2df202ac5b70b2100de6e68e20802b39540608f16802300dc02a801506360044865803700aa01944bf8303002a014c05a80bd02b20044037c0970b29005601b805506360054773803700a601941228055063600549da824f038602f45be836d00f201ec001810508b1005601b806512fe01541948015002201bc200878926ae0832037c03700aa01bc0c782c7032101be0358105006e015418d897f005201940008b8106520654008957d00f201ec099813100a609140ac801505fe028404e80bd27e6210441c87f10fb22034416857b02e214c42518549098a029c26b836d032e037c6e18217049632f4048406592fe00a401b8055065201940ca800080cb056401b8055063600440008065081a2b9c0c1406581423bfc0008b9700c9015601b805304ca015401b805300de031c1cc84d3245a05b2037c05500de4b2401b8053002202844bf818f00fa48dc063857b14e22dcc14785390b5a545476d40c78ca6015403785d90f3e01a45d7407d80de2e5c02a406f81423bfc4bf806f00fa25fc577405580020154063802909a9031e0088789006e014c06b80eb03da09dc0698183018e0b6c460828e81d70044a1140d392fe000406b803700a60044a1181ed005202f45a680eb01a60054008840f006e508c13b8657236a0832069c0d319e103ae5a680112846082c0ca40d7806e014c00a801105fe0284098812b005225fc06b840100021e24a1185bb08ba141c13b81950f3201941818b4d037e01049f98be5092a20f447580eb0dce0ad47c084751ef903ae36582ff19e21bcc07584751e8608241728fe081d7448c10482a309e23f9c75b88f32279019600a80110142019437380eb08b6110478040d7805200dc0fb8000802b005405084fc80fb028477f4015806e00543d280f4802b25fc181803705fe014c122897f180e005408d81bf27e620ec459883d11d60414604807d02da063c0ba868f1d3d01f603e80bc802b25fc5fc803700a625fc06b8c090f3e0052082c79f006e03d6029801481af00dc029824505fe4e1c34e83fc80fb0dc41ab83fc80ab00dc02987ab002b357c008c97f0c36004401b80550252007c0988277002a4f4433c86770052185c30884091d460d640bc91df0b3e1f546f44055806e0044162803919160044531801580224f4400a8011000219e433b8037007200a420d84cf0f1a1554939872b0b3e13ec0988408802b004400086790cee00dc01c802908362524267401181ea19e433b80370142015406b801502ce004446f8053246e02c4642401180aa052c01b861b00aa0ffc9ac86770cf204142aa80d7002258fc0b380290002106c0ca84d50c22175c07a85fb05fe0284318872b0a52167c69386c9033a16cc0da81b9077a11743cc93f30e9202c441e88eb0dee139408e807d040d059e02a80290002106c2eb80f50cf219dc01b8039014213443c686310aaa1cac91b853c8207059c1328be30b9d0156000803700720bfc01484d500aa106a07ac001006e00e4202802903ed026e073953c81230a9c98d82c0806f02840008029039e483401b88451ab234e40ca875300ca1bbc27e4037805200040e7920d09aa097c3d680a1006e34e40ca830b1702072c112827301ee046403d80790bca146433d8617012100de07b80290002073c90680a1006e03d420183030136040c5f240f5806e00040e7920d0052135427780f4839f03dc4bf80370142073c48d87d3048a00a40008d390b5606543cc806b06062f94052939a839f00a400080a11ab234e44bf85aa839b07d42f140fb929a17aa050c1cd0052073c050800103ae076c07d84d483af073c2c883b71f4e357c337879f03d600042c88fa70cde10bc0ca80d91509073e0eb8029039a073c2c883b700720a2c000861b065a25fc16289391d3e139420d41d7805207340e785911f4e0edc33b867901420e9c30b86110786167c54e82e904b6069c058891125f5073e05080f6839b00a48d340a1800200a48d380a10c36101404a8e9f051606446a6897f0dd606520c8c029000204c43a081f6814300a48d3859100022a140c88133076e3e9c095897f1abe0284454879f032a10d414480d8832300a4000897f1a06135203ec07d09dd062647480ca830b2c245728a9904de2c4a0b9cc4d16022f2c1f58879187105663a0802909aa00020aac30d02e5022604480ba82a701a40e7415184aa018c179820281b30a2c3738e9e8187171c6a6828b12562f9c374925a80cb10f4227850d02a1017604a801f00ca01742ec936b01b201ac098803d01860fb4221832700320e6a06cc05d00921764032801f012a103406c82c9025e)))) (q (q (ReplayFast.packedGroup 6 0x55f43c48659006a0ae4614837f0272066c0cf853f004a13040779356806b00141cc401b8016382a007c265001e004423683df001600a433793c9181e0044007800b0cde1b043e483df000a00d40f582cb03fe0e542de9276801f006c007801108da001401a8399020200dc04785e301ed00de0078005006a343405040358b22004423683df00525174923862d011e14dc43b89bb253a551200dc26500220f8400782bb001604c40f88005025e1034094846d0f1222a4613801b129e04a400581310f1219b417e8593156e352c0918c3c803717dc24f8360801f002c705800b2afa1e24002800f05fe0c4c00d8401042a13449ab84c105a60e64257401b801e005617f813a801f003c00d80150052002c20692a32afa1e240028119246e0bf426084d10a7608d4580401b87a6001403580cb063618ca00ac00f002a10049ac401581ee003c0929281236a002c008846d07be1e2418d80150cda04fc5ba401580161034002816507321642007c00f002a00441f0800b2afa1e240a5935709462b9c1fc801b26320fca00dc00b000a08d4049401580161e242009356801f0f4c007806b019609dc00d8011000a0d2400a401b80f200441f0800b2afa00140149319076a149c02b8b7d0982092c2f482d4801f002c0028001001e09dc01e87170036089c29a826901823ce427583f6801f0a64007401b800a0274580837903090056236802928ba065a007c00b000a0004330840d15ce45fc0598309187a02642ca8e1b006e030479c81610dce3832005c091007225fc007840302621014005829903f5002e0078405012204ac008846b0266122c2f180cf0072002c2aa8dab026210ec1e683b1103624e2007c00f0016185c008897f0c22001400a8575069211b493c8196802b0054048803522fe48dc97d83ff00220f8400d87790d9219e430b800b18921554029803912fe186c30880050e66155c645854108ca0d446938217029e020c7d381030442057c251805100ca015407f811d00ce13943ef8bcb155e313404b833480cf024401c84e880cb006c364800f000a25fc0488053013a0bfc30d85fb00ca172c03883ad00ce210427288370e92051c14e40718122014c4bf82d080cf0eb442087f1106e4a6c0a382f080cb003c002897f0122014c04e82ff17960ccc439833880ab184404880390cf2185c2ab85410016155400d8779002200d42328d2719163e9c11086c907fe00548bf873306a2020c029800500a20154007897f0c3600040608449040e13945e58aaf189a1e6419a827f0b510156048805312fe186c002800100fa0be2028c00512fe0244029809d05fe186c2fd832100a2015454c94f915c9015600585550c3e004421d86611dc6077431f40519fba000446288cb0f661f2c03880c11df23a346468ef2806b006c007800b0812327c0488011001615546d580150036014c30d92fb1366165a00ac01b001e002c0488053002200e44bf8005005249cc00a84710aea322c16291df01f5006e007800b0aaa0044048897f000a10c4226888c802b002c00880910072003c939814b07c204bc4bf861b000a00a44d98d45011a0c6c64586ad043615d41a4824b17c1003e00585550122186c308861700220f0c211859f08d60f841ff8405001e04a400a89b30a99005630880910c2e002c6248679001e05e400881c9068a21dc0978555084611ac1ff846d0786167c6cc80871651003e008800b0aaa108c235840507fe0f8430b86110786167c36481c908da024401c80650cf23124002897f00a6027430d92fb246e00540ce826500720bfc2fd822104a6040c25b80ed0bba1fac0e381b70d522d22005c091002200a42da800b0262101403c812b00f604cc23584d909162df40e6843909760b74083815e801716d404880110c36184430b800f0786002c1f083ff003619e433b84910f1a09dc00a82c5034e0ed402a8cec8037003c30b800b0c220f0c00892370bce00561e1853b08ca139a005c0910072003c03285b50cfa014c00882ff12fe186c30886170bf60014014846b08e2102466284110a5a0f9c28285eb001604bc1e5828717962abc6268173189e5424184883d108220e461d89df1826221441088eb10d620b436580a51af6192c23f8b5d0ca63d7432486470636085c2d08b8b2636205c9a18111006a13e2007c5b50022024401c897f0c36185c002801b08da11ac2a0857507fe1e7c0078c8b09360d44053801501360484162836b092209da00ac5b50c2e126c04880391916003c3cf897f0c36001400086770f1a162c2488067292a0e0c0288309013206a400a809709ca39da028c09100720f148bf861b1d3e27341908f0f01062fb46498051047e01fc77187b4814f00144bf809100a6027417f861b0bf62f2c62680a710f253e2053c97f0122014c5e5861b189a1e640028aaf061216a40a28c42803716d404880110072184430b80290872006c053879f001e155c23285eb0cee0dd2053c02928ba25fc002829481430d240cb40918ea6024204dd43b2caa49ca048c09b002211c4235861b0c22185c33c867701ee100c03c807b0122162c44a855524f2502431484270b2e316469840918142004407b807b00f2026c2358005014e04b40938b4b0912104c17a81e10122092c6a640a7812a026c4bf861b05a606bc56781550ff22d72050c2650137) (q (ReplayFast.packedGroup 6 0x543a03ec74116ca2da45ae84a50dca1aa40db8b3b0efe2364148916080ef1d045b48b650dca1aa45ae8a7900ea2dc436587970cd61994378889911e22cec4438685022901d62a386cb0f2e1b94399818d0d8215d4b1a8de70b89006e128801a809f07bc02780748097011c0258af3011e01dc40f807d0802020c374866b02de44ca041c23f1e3501f6023804b15e608fc752407786ba01dc37586ef046e4474481823d0466027c3d08083207101de1ae807704221ba488a890327aa114c13d407786ba08dc8888903047a08ccb01807d0f41012e023835d0e1a071c16b807700960e1411b911122e2240c119960300fb020c816404b80ee011c386840100fa024c626920d0802012a049d15522a244947c1803f02d501f603b804706ba1c340e3840100fa05a4049821d1d3d024e3a0802480fb0b4c076828d26b20c1c0054077808e0d7438681c700ee2a6416982d70422002c638837b11624aaa03bc70d0e823132025c26526ea01f2023c07700d6032c49088490f6e011c38b804b012642b4054829911b6043415a8229013203947df896f0dca1b02054c093009601dc03580cb120602644914093809601dc03580cb1242211c40285d3008e1c5c201800d012a422485882b51c6a0264005800f21363efc906824326ea015c0f982d9060d012e0498077008e002c00780a9080600349069375009502a611f8ec88133011c03580cb07a6002c4588ee6812701dc04c866b01e1011e03c8127001e011c6a6407780d6032c1e991bd0312138403b87db01c601e42b3812d024e164c4c7876880ef01ac0c4807705962bd203bc06b0312032c8de84c900ee426c11f8ec2811f1c5c67880af0dd63e5a010c0990096133401883fc803b1c3468d8403001a123c04940139a9a0aac49c400380160e2c3d1821300063ed40109555114622b400e8013061d000e005838b030e000c4be871f011e021445d8fa105924cc2047c38b265e49b43d181c5086e05fa011c38903a20e1c011804a80d33d4419e4067864a002a02ec0a916dd014e19180278dae043c5b0402380a6154c03340098eba003a001c0031a52002a001c0950012119420780030012158c3a2874b0ea201a4007933d0b22023ca2e92ad1bc627b4b0b878712ea13fc01440038012158c3a880030b21002604a805d00d202ac99e874b0ea247943a08745004610d405887870012276401383f10b2225d4923843306ca253a058c981001d008e011842b280a15f4a2d8065005623d40ef40ab8ea21d2c3a286bb0d6616446d485ef24f101763a08573003e1d040558573012a05243a587512b62002c441805d23ed02ae034933d0ea252d43a0822b0ae501762c0800f06322562000c00100b9029e000898c814b000406a405980020162050c0010155027600082668133000435c4097800206ca049c00108150246000826280c30004030408d800206c2045c00106dd022600082fa810f0004578407f8002153a03ec0010a3501c6000850e80df00045954067800212fa032c00111a9015e00085b080ab0004255405380021232028c0010895012e0008486807b00041f6403b8002034201bc001094100d600082568067000464c4029800250ca013c00101e5009600083668037000432f401180022db2007c0012031002e0008fe2800b0a8475b4003843a5172000c00b00021e7c0668d5e8003000402980f700060004906801100161eb433d825f0f1200140c5800f07be0a04200801b026e096442c9559011611b411293570d4e15d419b837b0a9606bc43e86a9064d006e00587891d3e340c0198a84801f004400580010f5a19ec3268029001e066c0d285f4801f0004008846b00161eb433d864f04be00a40e5807901122ab2001c4c30022002c00087ad0cf61934327825f0052355c06583d308d6072c03d80790112136455640018016180c0028011000211c4662800b0f1248f423585750a5a1094001957d0052103c203940300f210542d185af1c7e1af4007801b00ae2df41258d130b21006e00580051af246f45578c4d0612025c0e9400f80161e2417f890d1725000e00181f100220004238846b00161e240028cc50aea2c040078425081e009c03d8079256e164c5528a3e801f0044235800508e215d4212842300161e240258c3c80070044000847108d6002c00280290aea14b40018bff0c9e34e42079403023e0732001c029002200140008471198a002c3c487c9247a500a000c005013a0044005878907be003c2328575003600049e486c1296e21b40018b0114ca052c6758f350309000e00883df00360014007857508ca00042a581a503364f244368037000607ac51881388007002c0014001804a00040028011001e15d443b846510da12b41ef83e100161e2494e93572a8a0fe408b8034800300940058001006e2b3401d80030036003c2a080050ab100de0028bac8007000c1474035800a0044007857507be0f840058789253a052c9ab84b501de2b9c149402580360014008800f0aea0f840058399004a00d4132839504f2088410f808303aa0a5c1358309187a01bc04c4035858a0a64002800f0aea09940058005000219841ca82790442087c04181d522fe02ca012c005004a0e641698011000a003c1cc857507c234340028265072a03dc55b812d19790096008800b000a003c2ba846507c2) (ReplayFast.packedGroup 6 0x1bac00940018046002c1db80f7000e008c00583b7004e000400a81ad080a012a00ac01b000211aa009c28b012a2a12003c0070076014c00d80010422083c54287911255001e00a803b004e24e4029800b0756004c14c8007062e20a441387ff0fc656cc81482311e29001e01380071531005601d8015051600b404a8a85004e24e4029801300160eac14c8317104e1ffc141402d80760254542821100a5005601d80271272014c009802300160dec1dd83b707560a640008699002a07f401f85d1204620941078239016e24ac2b580248027002c01183b70006009c01d8012804f008c00583b7004e011407b40278046002c1db802d0076006c00080270086117c01a802e808700ec011802d00a6000c32c8870806b4cf451886592a2614ba013c3bb076e004420c8027005f0edc935855a805b002c0118387058a003c00c80f6804700ec2c8401b80360594000802c8037006c011821d00ca2762011c01b0002008c0f4401b8002006c016d023004702dc032401b849208746848a7b04ca023401a83bb02a20e8a00ac2d3035e000a000c9ed00a60bfc00080152046002c007813515ce076c90680a4802b27b402982ff00021644005800f07720eec8118e9f241a016c09c88b1023601b47748060800300544f680010e82164400583b90776006c04a85ed001e017c128937501ba01741ff801f071248e200dc01f002a000421089ed0e82164400583b9008603742f1841d00360dec1c4815b005a012491c401b93da000400a874100a60bfc0ed859100160ee402180dd150a1074085802f1346515c061848100c5000600580230002006c00a89ed08e2408c031920d00ad018e2c883bb00a6000c02e80e110e1006e31285f10035015e4f68591076e0eec1dc81770516005415f8389168e15d403f852d0a56108c01280630a2a0f8c30688808047000400a89ed07c211940cb859100a6408c32c88710006008c005400193da002c811920d0001005602b8015012a27b4034858d00a62a14377838480d327b42c84057802a02544f6867300ae0bfc029405781ee016c5924015801627b402b80150b220eec1dc828b00a62a1437482ff001e094412780dd00ba0a641c2898525522a14573926b17ce24ac2ef896680bb014c2c88003163621c202bc9ed00a60bfc04880f6802b27b402982ff0516164449c82af00060b4c00a85ed0016003c02f83b907760dec12887a70f9a08e421b84a8802b27b402982ff009627b400a80538b220d44445800a8087093c007402b8496003a001c74100050046920809502f9000e005805300062c6441180568007014c0158b7100860bfc0088003067a191405188fb258a4c244678b3b14f22034a52814d24461dbc9a84057838e014c008802b16e218e402182ff00060cf45678db70aa2233c0e58119105a0f043b8890d0bfa093c1248271036a050402b8b3b10fe50c453c89bf16d1015e1b188cc80a7010c0298057159e36dc00f88b080af014c1dc801100562dc431c87930086000c19e8a7900d206ec4df932115362da458c8b5329ea02e456781b5023236da029c01100562dc40218003067a014c59d837d00d22b3c037805680a70044001802b16e24b1458c832f072e1c6c1a880110006010c0158b7105fe014c0d5805d0a8212cc5a9405780ae0312037c04305fe130a02bc7d911ae08446ea402b80860bfc0c380690022000c01540558656002a021c0110006010c02380f68013011c6ab400380de015c0048055038e000c037805700e201d420e8077114201f403a806f00ae01dc44e88112c2e57cc58c8acf07f62cda03ec32b16ca02743f98b691046014c09e8351166e29e41cf8111037605142a380bf0f9d01de02a81c700de000c02b8071083a2da420883ab00fa1514037805700e210745b4841100aa071c00183ab00fa2dc438c851d00ee2d7203ec08502a6242c2a09300800701f44208083106e000a041c07d10722034037807500ae01540e3875d1632191446981e510ea2cdc0f38ace800701bc0018a7900aa071c04b805700e2104420e8b690a8e01dc28f407d80de000c53c81b700aa071c5b392e716e20d44042400380de015c001816280ef128c252848516c9000e037807500ae01c420e8b69036e06fc0018b710a8a1c642584075867a01be02a80fd038d015603b806f00aa0cfc03a934d06860bbc31b83470dca54bc285955680ab01d4037807705de0c7402a407780de01d49a683430dca0d1ca978765241a0bac26e81b70aa606f4b25855d059a0a7a03ac33d00df1d04037807100ae4bb4007406f8e8201bc3728b5d00ae585c58c807107e2533c084811b169e5024af9826b159e29643c0809b166e101c0f38585258d01be3a08b6900ae125c3728b6500ea0eac0df86a916ba1294037826526ea1d741f3841109e623f44448a791086000c4b08b7080df129436586e51136227445088851022210c27a855f09e601bc0c983e7061a4dd47778247163101d60db874116ca2da403887970dca1aa45ae84a500ea1a64a978b710f4601dc46c8a791676151c1ce86410cca28848b040758e822d7437286a9036e2d943658b6900e21e5c03a807716e2063431c963480ef0e2c42d856f1f6a1c7c001933108cd01d63a08b5d0dca1aa40db8b650d962da43cb8a790a8e01d45b8807700fa23b41ce889b0cce))) (q (ReplayFast.packedGroup 5 0x5e0058003001e090c008800700460f840c7801719b2005600a8d0e802f00ac2c840138022001c8bf8d0f0026013c008801705621eba00bc0110049004e003823a801300140088081047e0022002c01105660012008c00f0022001c00580f7077a0efc192831f0e0e09342c840118066003600380f680130a9482640078026001c005800d0012004400c807900f60c3c00b835b06e616f406d4017801a000c00381310012004400c8d7d012a01ac0cc80730546005a00cc1310d160154007800b1162009c9e280e90d81004600480070262003400188b50fd62e3c02081991162003c15a8233004e405a004c033000f0034001806b00120aa41568011000e04b4014925f04fa01ac770823f0451005e11f8eaa8023003403580090026004400b801f001e00a400e920d0032000c54c8305251e2b6200ec0450cb1005e006800300d60024155829b06ba00a4546856c8023004c372801d002201e400b800e8023007438682bd00220034045800b001e0e5c0e58a8d1589001e1548006801b00b4006812d0202049c00985e30802263c0449022805b003400f80450532004c03c800f0052122455b8d290d4e0ed423481d108de11140c080870c750036033800d002601ac0258009005a100403c82151a62176414c800b0112072c694920d00b21e3c56f8ae3296e30f4291402d80d600240068013005e01ec03c8029001e34c410a8299039634a43c780ad03c2021c0168a990062240c14682b68063444c377911a805f00a4009800f00f60a6421d93d5241a072c0568275007a115a016c04d0bb6088c0bd400d80260244011800d080600b40078051014a4d34b25803109ee157424e8e60805b0ca400e40138026002a013c24b12a62df2012c0270331004e0ec800100060c940e58025005a0f043b8890d03c60c940e583c10ede208c048809500a211ac00981a118d100b6001832502ae000c1bd8351004a024423592471116081441f40258046002c0128003064a00040ab40258016072c02c802d241a0edc1e980f900d6032c18880a7004900b6000802303c5009e1518fac8043002c192801a803b03dc04a86190046100c0488027003a000c016800d04320082016c003008e01e4235804516963164438401d8122008c235801d00f21222013c10926ea068c132401d812a100c01184171a62097400e402380461d4c3a083ff0bae002c00783b7127a4dd401b80a1129d008e3a98023127a0902011c7530072175c202811300160edc1de83bf064a0c7c3838eed0005006e0ec8002802b000411d917f009e3a22009c2cf2086000a003c2ab03310006005920d0076014c0008e9f0dde) (q (ReplayFast.packedGroup 2 0x2401c8001000a001a004c007256e000c00080072592001600f8011000a002c2d68520800f001c01c8003002200cc3f540078006001c008800f0016090c1db80148007019c0014001801a002c192801b00160edc00883250006000401c800500124632000c00b076e0c9400b8003001e090c95b80010025) (ReplayFast.packedGroup 0 0x680210006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34928 : (runProg 6 (evenMask 217) (s34928,get4 s34928 0) p34928).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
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
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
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
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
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
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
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
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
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
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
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
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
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
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h48 h70 h76 h82 h84 h86 h88 h100 h104 h106 h108 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s34928 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3495,Z7396,(R u1 Z3 1)⟩,⟨(R Z967 u84 84),Z4759,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u100 Z1848 100),(R Z5807 u48 48),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2665,(R Z6727 u70 70),Z2665,Z2665⟩⟩,⟨⟨(R u1 Z201 1),Z3704,Z7649,(R u1 Z201 1)⟩,⟨Z1262,(R Z5131 u106 106),Z1262,Z1262⟩,⟨Z2015,(R Z5955 u70 70),Z2015,Z2015⟩,⟨(R u49 Z2921 49),(R Z6900 u70 70),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u76 Z488 76),Z3878,(R Z7751 u104 104),(R u76 Z488 76)⟩,⟨Z1395,(R (R (R Z5294 u48 48) u84 84) u106 106),Z1395,Z1395⟩,⟨(R Z2236 u108 108),(R Z6152 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3110,(R Z7015 u70 70),Z3110,Z3110⟩⟩,⟨⟨(R Z722 u70 70),Z4420,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1532,(R Z5621 u48 48),Z1532,Z1532⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6548,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3257 127),Z7149,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3575,(R Z7470 u104 104),(R u65 Z27 65)⟩,⟨Z1064,Z4824,Z1064,Z1064⟩,⟨Z1901,Z5826,Z1901,Z1901⟩,⟨(R u49 Z2706 49),Z6778,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z300,Z3741,(R Z7679 u108 108),Z300⟩,⟨(R u18 Z1293 18),Z5167,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R (R Z2055 u36 36) u48 48),Z6028,(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨Z2981,(R Z6942 u70 70),Z2981,Z2981⟩⟩,⟨⟨(R u79 Z555 79),(R Z4124 u84 84),(R Z7774 u118 118),(R u79 Z555 79)⟩,⟨Z1427,(R Z5481 u106 106),Z1427,Z1427⟩,⟨Z2318,(R Z6275 u108 108),Z2318,Z2318⟩,⟨(R u127 Z3152 127),(R Z7031 u70 70),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4472,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5689 u48 48) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6600,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 Z3293 127),Z7171,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3618,(R Z7576 u118 118),(R u1 Z44 1)⟩,⟨(R u22 Z1096 22),(R Z4884 u106 106),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1927,(R Z5842 u106 106),Z1927,Z1927⟩,⟨Z2806,(R Z6843 u108 108),Z2806,Z2806⟩⟩,⟨⟨Z366,Z3799,(R Z7703 u118 118),Z366⟩,⟨Z1321,(R Z5188 u48 48),Z1321,Z1321⟩,⟨(R Z2133 u106 106),(R (R Z6075 u70 70) u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3014 u106 106),(R (R Z6975 u70 70) u104 104),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z618,Z4186,(R Z7813 u118 118),Z618⟩,⟨Z1483,Z5533,Z1483,Z1483⟩,⟨Z2348,Z6408,Z2348,Z2348⟩,⟨Z3202,Z7097,Z3202,Z3202⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4552,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1655,(R Z5728 u48 48),Z1655,Z1655⟩,⟨(R u49 Z2542 49),(R (R Z6648 u104 104) u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3327,Z7342,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3663,(R Z7617 u104 104),(R u65 Z127 65)⟩,⟨(R u88 Z1218 88),(R Z5059 u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z1943,(R Z5859 u48 48),Z1943,Z1943⟩,⟨Z2859,Z6882,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z440 65),Z3848,(R (R Z7725 u108 108) u118 118),(R u65 Z440 65)⟩,⟨Z1364,(R Z5257 u84 84),Z1364,Z1364⟩,⟨Z2150,Z6119,Z2150,Z2150⟩,⟨(R u127 Z3063 127),(R Z6991 u70 70),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z689,Z4322,(R (R Z7835 u108 108) u118 118),Z689⟩,⟨(R u22 Z1508 22),(R Z5570 u106 106),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2378,(R Z6488 u118 118),Z2378,Z2378⟩,⟨(R u63 Z3235 63),(R Z7121 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u22 (R u18 Z882 18) 22),(R Z4678 u48 48),(R u22 (R u18 Z882 18) 22),(R u22 (R u18 Z882 18) 22)⟩,⟨(R u100 Z1751 100),(R Z5789 u106 106),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2598 49),Z6691,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3417,Z7369,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3505,(R Z7432 u118 118),(R u1 Z8 1)⟩,⟨(R u18 Z974 18),Z4767,(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),(R Z5813 u48 48),(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R Z2671 u36 36),Z6738,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u65 Z233 65),Z3724,(R Z7658 u118 118),(R u65 Z233 65)⟩,⟨Z1268,(R Z5141 u106 106),Z1268,Z1268⟩,⟨(R Z2024 u104 104),Z5968,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2946 113),(R Z6921 u70 70),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z502,Z3882,Z7755,Z502⟩,⟨Z1401,(R (R Z5299 u48 48) u84 84),Z1401,Z1401⟩,⟨Z2241,(R Z6163 u118 118),Z2241,Z2241⟩,⟨Z3119,(R (R Z7019 u70 70) u104 104),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z728 15),Z4436,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1539,(R Z5633 u106 106),Z1539,Z1539⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6563 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3261 127),(R Z7157 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3586,(R Z7477 u118 118),(R u65 Z31 65)⟩,⟨(R Z1071 u86 86),(R Z4845 u48 48),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1911,Z5830,Z1911,Z1911⟩,⟨(R u113 Z2743 113),Z6812,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3763,(R Z7683 u118 118),(R u79 Z328 79)⟩,⟨(R u18 Z1299 18),Z5171,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2095,(R Z6040 u70 70),Z2095,Z2095⟩,⟨Z2989,(R Z6959 u70 70),Z2989,Z2989⟩⟩,⟨⟨(R u76 Z594 76),Z4138,(R Z7779 u104 104),(R u76 Z594 76)⟩,⟨(R u76 Z1436 76),(R (R Z5490 u48 48) u106 106),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2328,Z6284,Z2328,Z2328⟩,⟨(R u127 Z3163 127),(R Z7035 u70 70),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4502,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5698 u48 48),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2528 113),(R Z6611 u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3297 127),Z7304,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3633,(R Z7583 u108 108),(R u65 Z70 65)⟩,⟨(R u88 Z1156 88),(R Z4888 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1931,(R Z5846 u106 106),Z1931,Z1931⟩,⟨(R u63 Z2823 63),(R Z6854 u118 118),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R Z378 u24 24),Z3813,(R (R Z7713 u104 104) u108 108),(R Z378 u24 24)⟩,⟨Z1330,(R Z5224 u84 84),Z1330,Z1330⟩,⟨Z2138,(R (R Z6083 u70 70) u108 108),Z2138,Z2138⟩,⟨Z3018,(R Z6979 u70 70),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z645 79),(R Z4204 u84 84),(R (R Z7818 u104 104) u108 108),(R u79 Z645 79)⟩,⟨Z1495,Z5541,Z1495,Z1495⟩,⟨Z2356,(R Z6424 u104 104),Z2356,Z2356⟩,⟨Z3213,(R Z7102 u108 108),Z3213,Z3213⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4606 u48 48),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5733 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2546 49),Z6659,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3353,Z7349,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z139,Z3680,Z7631,Z139⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5066 u84 84) u106 106),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z5863 u48 48),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨Z2870,(R Z6888 u70 70),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z449 65),Z3859,Z7729,(R u65 Z449 65)⟩,⟨Z1371,(R Z5267 u84 84),Z1371,Z1371⟩,⟨Z2154,Z6127,Z2154,Z2154⟩,⟨Z3086,(R Z6997 u70 70),Z3086,Z3086⟩⟩,⟨⟨Z695,Z4362,(R Z7842 u118 118),Z695⟩,⟨Z1512,(R Z5577 u48 48),Z1512,Z1512⟩,⟨Z2388,Z6500,Z2388,Z2388⟩,⟨(R u63 Z3242 63),Z7127,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z925,Z4700,Z925,Z925⟩,⟨(R Z1786 u36 36),Z5794,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2622 113),(R Z6703 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3451,(R Z7377 u104 104),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3540,Z7440,(R u65 Z19 65)⟩,⟨(R u18 Z985 18),Z4815,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1871,(R Z5818 u106 106),Z1871,Z1871⟩,⟨(R u100 Z2679 100),Z6764,(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨(R Z244 u70 70),Z3729,(R Z7670 u104 104),(R Z244 u70 70)⟩,⟨Z1283,(R Z5158 u106 106),Z1283,Z1283⟩,⟨Z2029,Z5988,Z2029,Z2029⟩,⟨(R u113 Z2955 113),(R (R Z6930 u70 70) u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3990,(R Z7760 u108 108),(R u15 Z531 15)⟩,⟨Z1409,(R (R Z5308 u48 48) u84 84),Z1409,Z1409⟩,⟨(R (R Z2265 u12 12) u48 48),Z6248,(R (R Z2265 u12 12) u48 48),(R (R Z2265 u12 12) u48 48)⟩,⟨(R Z3123 u108 108),(R Z7023 u70 70),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4454 u48 48),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1548 u86 86),(R Z5643 u48 48),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6576 u104 104),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u63 Z3265 63),(R Z7161 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3593,(R Z7482 u108 108),(R u1 Z36 1)⟩,⟨(R u22 (R u18 Z1082 18) 22),(R Z4869 u106 106),(R u22 (R u18 Z1082 18) 22),(R u22 (R u18 Z1082 18) 22)⟩,⟨Z1918,(R Z5834 u48 48),Z1918,Z1918⟩,⟨Z2755,(R Z6824 u108 108),Z2755,Z2755⟩⟩,⟨⟨(R u79 Z340 79),Z3773,(R Z7687 u118 118),(R u79 Z340 79)⟩,⟨(R u18 Z1305 18),(R Z5175 u106 106),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2107,(R Z6059 u70 70),Z2107,Z2107⟩,⟨Z2995,(R Z6965 u70 70),Z2995,Z2995⟩⟩,⟨⟨(R u76 Z605 76),Z4146,(R (R Z7789 u108 108) u118 118),(R u76 Z605 76)⟩,⟨Z1469,Z5510,Z1469,Z1469⟩,⟨Z2339,Z6292,Z2339,Z2339⟩,⟨Z3175,(R Z7061 u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z753 79),Z4518,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1629,(R Z5718 u106 106),Z1629,Z1629⟩,⟨(R u113 Z2532 113),Z6619,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3317,(R Z7330 u118 118),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3641,(R Z7592 u108 108),(R u1 Z92 1)⟩,⟨(R u88 Z1162 88),Z4893,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1935,(R Z5850 u106 106),Z1935,Z1935⟩,⟨(R u127 Z2840 127),(R (R Z6867 u104 104) u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z408 1),Z3827,(R Z7717 u104 104),(R u1 Z408 1)⟩,⟨Z1337,(R Z5233 u84 84),Z1337,Z1337⟩,⟨Z2142,(R Z6091 u70 70),Z2142,Z2142⟩,⟨(R u127 Z3045 127),(R Z6983 u70 70),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4234 u84 84),(R (R Z7824 u104 104) u108 108),(R u79 Z656 79)⟩,⟨Z1500,Z5558,Z1500,Z1500⟩,⟨Z2366,(R Z6443 u118 118),Z2366,Z2366⟩,⟨Z3222,Z7107,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z794 79),Z4620,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5737 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6668 u118 118),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3380,(R Z7355 u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3691,Z7639,(R (R Z163 u12 12) u36 36)⟩,⟨Z1235,Z5103,Z1235,Z1235⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),(R Z5870 u48 48),(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨(R Z2883 u24 24),(R Z6892 u70 70),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z459,Z3863,(R Z7736 u108 108),Z459⟩,⟨Z1382,(R Z5282 u84 84),Z1382,Z1382⟩,⟨Z2191,Z6135,Z2191,Z2191⟩,⟨Z3092,(R (R Z7002 u70 70) u104 104),Z3092,Z3092⟩⟩,⟨⟨Z709,Z4374,(R (R Z7846 u108 108) u118 118),Z709⟩,⟨Z1516,(R Z5583 u48 48),Z1516,Z1516⟩,⟨(R Z2395 u106 106),Z6519,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u127 Z3249 127),Z7133,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z941 u17 17),(R Z4716 u48 48),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R u100 Z1796 100),(R (R Z5798 u48 48) u106 106),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2633 113),(R Z6713 u70 70),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3456,(R (R Z7381 u104 104) u118 118),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3560,(R Z7451 u118 118),(R u65 Z23 65)⟩,⟨(R u22 Z1025 22),Z4820,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1894,(R Z5822 u106 106),Z1894,Z1894⟩,⟨(R u100 Z2687 100),(R Z6774 u108 108),(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨Z262,Z3735,Z7674,Z262⟩,⟨Z1288,Z5163,Z1288,Z1288⟩,⟨Z2046,(R Z6011 u108 108),Z2046,Z2046⟩,⟨Z2965,(R Z6936 u70 70),Z2965,Z2965⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4016,Z7765,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1421,(R Z5427 u48 48),Z1421,Z1421⟩,⟨Z2295,Z6260,Z2295,Z2295⟩,⟨(R u63 Z3127 63),(R (R Z7027 u70 70) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4462,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1552 u86 86),(R Z5659 u48 48),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u49 Z2509 49),Z6587,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3271 63),(R (R Z7165 u108 108) u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3614,Z7487,(R u1 Z40 1)⟩,⟨(R u22 Z1086 22),(R Z4876 u106 106),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z1923,(R Z5838 u106 106),Z1923,Z1923⟩,⟨(R u22 Z2768 22),(R Z6832 u104 104),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u79 Z346 79),Z3793,(R Z7695 u118 118),(R u79 Z346 79)⟩,⟨Z1315,(R Z5179 u48 48),Z1315,Z1315⟩,⟨Z2125,(R Z6067 u70 70),Z2125,Z2125⟩,⟨Z3006,(R Z6971 u70 70),Z3006,Z3006⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z4174 u48 48),(R Z7800 u104 104),(R (R u76 Z614 76) u108 108)⟩,⟨Z1479,Z5521,Z1479,Z1479⟩,⟨Z2343,(R Z6344 u118 118),Z2343,Z2343⟩,⟨Z3198,(R Z7077 u108 108),Z3198,Z3198⟩⟩,⟨⟨Z758,(R Z4538 u48 48),Z758,Z758⟩,⟨(R u88 Z1646 88),Z5724,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2537 113),(R Z6632 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3321,(R Z7338 u108 108),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3647,(R Z7612 u104 104),(R u65 Z116 65)⟩,⟨Z1171,(R Z4898 u48 48),Z1171,Z1171⟩,⟨Z1939,Z5855,Z1939,Z1939⟩,⟨(R u127 Z2849 127),(R (R Z6876 u108 108) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3832,(R Z7721 u118 118),(R u1 Z426 1)⟩,⟨Z1341,(R (R Z5243 u48 48) u84 84),Z1341,Z1341⟩,⟨Z2146,(R Z6099 u70 70),Z2146,Z2146⟩,⟨(R u127 Z3056 127),(R (R Z6987 u70 70) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4250 u84 84),(R (R Z7830 u104 104) u118 118),(R u79 Z660 79)⟩,⟨Z1504,(R Z5566 u106 106),Z1504,Z1504⟩,⟨(R Z2370 u48 48),Z6460,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R Z3227 u118 118),(R Z7113 u108 108),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u22 (R u18 Z875 18) 22),Z4648,(R u22 (R u18 Z875 18) 22),(R u22 (R u18 Z875 18) 22)⟩,⟨(R Z1735 u36 36),(R Z5743 u48 48),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2575 113),(R Z6679 u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3397,Z7362,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3697,(R Z7645 u104 104),(R u100 (R u76 Z176 76) 100)⟩,⟨(R Z1256 u17 17),(R Z5111 u48 48),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z1983,Z5911,Z1983,Z1983⟩,⟨(R u88 Z2903 88),(R (R Z6896 u70 70) u108 108),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R Z483 u12 12),Z3873,Z7745,(R Z483 u12 12)⟩,⟨Z1390,(R Z5286 u84 84),Z1390,Z1390⟩,⟨Z2215,(R Z6144 u104 104),Z2215,Z2215⟩,⟨Z3099,(R (R Z7011 u70 70) u108 108),Z3099,Z3099⟩⟩,⟨⟨(R Z718 u70 70),(R Z4406 u48 48),Z7850,(R Z718 u70 70)⟩,⟨(R u22 Z1520 22),(R Z5601 u106 106),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R Z2399 u106 106),Z6535,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3253 127),Z7139,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z962,Z4728,Z962,Z962⟩,⟨(R u100 Z1800 100),(R Z5803 u48 48),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2645,(R Z6719 u70 70),Z2645,Z2645⟩,⟨Z3467,(R (R Z7390 u108 108) u118 118),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3496,(R Z7397 u118 118),(R u1 Z4 1)⟩,⟨Z969,(R Z4761 u106 106),Z969,Z969⟩,⟨(R u100 Z1854 100),Z5808,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2668 u36 36),(R Z6728 u70 70),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u1 Z213 1),Z3706,(R Z7650 u118 118),(R u1 Z213 1)⟩,⟨Z1264,(R Z5134 u48 48),Z1264,Z1264⟩,⟨Z2016,(R Z5956 u70 70),Z2016,Z2016⟩,⟨(R u49 Z2932 49),(R Z6917 u70 70),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u76 Z496 76),Z3879,(R (R Z7752 u104 104) u118 118),(R u76 Z496 76)⟩,⟨Z1396,(R (R Z5296 u84 84) u106 106),Z1396,Z1396⟩,⟨(R Z2237 u108 108),Z6155,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3112,(R (R Z7016 u70 70) u104 104),Z3112,Z3112⟩⟩,⟨⟨(R Z723 u70 70),Z4422,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1533,Z5623,Z1533,Z1533⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6551 u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3258 127),(R (R Z7153 u104 104) u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3579,(R (R Z7472 u104 104) u118 118),(R u65 Z28 65)⟩,⟨Z1065,Z4825,Z1065,Z1065⟩,⟨Z1905,Z5827,Z1905,Z1905⟩,⟨(R u49 Z2719 49),Z6781,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3745,(R (R Z7680 u108 108) u118 118),(R u15 Z308 15)⟩,⟨(R u18 Z1296 18),(R Z5168 u48 48),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2083,(R Z6031 u70 70),Z2083,Z2083⟩,⟨Z2984,(R Z6943 u70 70),Z2984,Z2984⟩⟩,⟨⟨(R u79 Z556 79),Z4130,Z7775,(R u79 Z556 79)⟩,⟨(R u76 Z1430 76),(R Z5484 u48 48),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2319,(R Z6276 u108 108),Z2319,Z2319⟩,⟨(R u127 Z3153 127),(R (R Z7032 u70 70) u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4484,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5692 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2525 113),(R Z6604 u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3294 127),(R Z7172 u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3619,Z7577,(R u18 (R u1 Z45 1) 18)⟩,⟨Z1129,(R (R Z4885 u48 48) u106 106),Z1129,Z1129⟩,⟨Z1928,(R (R Z5843 u48 48) u106 106),Z1928,Z1928⟩,⟨(R u63 Z2814 63),Z6847,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z374 u24 24),Z3800,Z7704,(R Z374 u24 24)⟩,⟨Z1324,(R Z5189 u48 48),Z1324,Z1324⟩,⟨(R Z2134 u106 106),(R (R Z6076 u70 70) u104 104),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3015 u106 106),(R Z6976 u70 70),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u15 Z621 15),Z4188,(R Z7815 u118 118),(R u15 Z621 15)⟩,⟨Z1490,(R Z5535 u106 106),Z1490,Z1490⟩,⟨Z2353,Z6412,Z2353,Z2353⟩,⟨Z3203,Z7098,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z786 79),Z4592,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5730,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2543 49),(R Z6652 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3328,Z7343,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3665,(R Z7618 u108 108),(R u65 Z128 65)⟩,⟨(R u88 Z1228 88),(R Z5061 u84 84),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1944,Z5860,Z1944,Z1944⟩,⟨Z2860,(R Z6883 u118 118),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z441 65),Z3849,(R Z7726 u108 108),(R u65 Z441 65)⟩,⟨Z1366,(R Z5259 u84 84),Z1366,Z1366⟩,⟨Z2151,Z6120,Z2151,Z2151⟩,⟨Z3068,(R Z6993 u70 70),Z3068,Z3068⟩⟩,⟨⟨Z690,(R Z4342 u106 106),(R Z7836 u108 108),Z690⟩,⟨(R u22 Z1509 22),(R Z5571 u106 106),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2382,Z6492,Z2382,Z2382⟩,⟨(R u63 Z3237 63),(R Z7123 u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u18 (R Z888 u17 17) 18),(R Z4680 u48 48),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨(R u100 Z1754 100),Z5791,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u49 Z2610 49),(R Z6695 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3418,Z7371,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3512,Z7433,(R u1 Z9 1)⟩,⟨Z979,(R Z4775 u84 84),Z979,Z979⟩,⟨(R (R u100 Z1868 100) u108 108),Z5814,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R Z2672 u36 36),(R Z6743 u108 108),(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u65 Z237 65),Z3725,(R Z7665 u118 118),(R u65 Z237 65)⟩,⟨Z1273,(R Z5144 u48 48),Z1273,Z1273⟩,⟨(R Z2025 u104 104),Z5980,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2947 113),(R (R Z6925 u70 70) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z510 u106 106),Z3885,(R Z7757 u118 118),(R Z510 u106 106)⟩,⟨Z1403,(R Z5300 u84 84),Z1403,Z1403⟩,⟨Z2245,(R Z6164 u118 118),Z2245,Z2245⟩,⟨(R Z3120 u108 108),(R (R (R Z7020 u70 70) u104 104) u118 118),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z730 15),Z4438,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1542,(R (R Z5634 u48 48) u106 106),Z1542,Z1542⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6564 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3262 127),(R Z7158 u108 108),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3587,(R Z7479 u108 108),(R u65 Z32 65)⟩,⟨(R Z1072 u86 86),(R Z4852 u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1912,Z5831,Z1912,Z1912⟩,⟨(R u113 Z2744 113),(R Z6816 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3765,Z7684,(R u79 Z331 79)⟩,⟨(R u18 Z1302 18),(R Z5172 u106 106),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2102,(R Z6044 u70 70),Z2102,Z2102⟩,⟨Z2990,(R Z6960 u70 70),Z2990,Z2990⟩⟩,⟨⟨(R u76 Z599 76),Z4140,(R Z7781 u104 104),(R u76 Z599 76)⟩,⟨(R u76 Z1439 76),(R Z5492 u106 106),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2329,(R Z6286 u118 118),Z2329,Z2329⟩,⟨(R u127 Z3164 127),(R (R Z7036 u70 70) u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4504,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1606,(R Z5703 u48 48),Z1606,Z1606⟩,⟨(R u113 Z2529 113),(R Z6612 u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3298 127),(R Z7305 u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3635,Z7585,(R (R Z87 u70 70) u82 82)⟩,⟨(R u88 Z1158 88),(R Z4890 u48 48),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1932,(R (R Z5847 u48 48) u106 106),Z1932,Z1932⟩,⟨(R u63 Z2826 63),Z6857,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z379 u24 24),Z3816,(R Z7714 u104 104),(R Z379 u24 24)⟩,⟨Z1333,(R Z5226 u84 84),Z1333,Z1333⟩,⟨Z2139,(R (R Z6084 u70 70) u108 108),Z2139,Z2139⟩,⟨(R u63 Z3024 63),(R (R Z6980 u70 70) u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4206 u84 84),(R Z7819 u104 104),(R u79 Z646 79)⟩,⟨Z1496,(R Z5552 u106 106),Z1496,Z1496⟩,⟨Z2357,Z6428,Z2357,Z2357⟩,⟨Z3215,Z7104,Z3215,Z3215⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4608 u48 48),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5734 u48 48) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2547 49),Z6660,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3357,Z7350,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z141,Z3686,(R Z7632 u118 118),Z141⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5069 u48 48) u84 84),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),(R Z5864 u48 48),(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨Z2871,(R Z6889 u70 70),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z450 65),Z3860,(R Z7730 u118 118),(R u65 Z450 65)⟩,⟨Z1375,(R Z5277 u84 84),Z1375,Z1375⟩,⟨Z2155,Z6128,Z2155,Z2155⟩,⟨Z3087,(R Z6998 u70 70),Z3087,Z3087⟩⟩,⟨⟨Z703,Z4366,(R Z7843 u108 108),Z703⟩,⟨Z1513,Z5579,Z1513,Z1513⟩,⟨Z2389,(R Z6508 u104 104),Z2389,Z2389⟩,⟨(R u63 Z3244 63),(R Z7130 u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z926,(R Z4710 u48 48),Z926,Z926⟩,⟨(R Z1787 u36 36),Z5795,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2623 113),(R Z6704 u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3452,(R (R Z7378 u104 104) u108 108),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3553,Z7441,(R u65 Z20 65)⟩,⟨(R u18 Z986 18),Z4817,(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z1873,(R (R Z5819 u48 48) u106 106),Z1873,Z1873⟩,⟨(R u100 Z2681 100),Z6767,(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R u22 Z250 22),Z3730,(R (R Z7671 u104 104) u118 118),(R u22 Z250 22)⟩,⟨Z1285,Z5159,Z1285,Z1285⟩,⟨Z2033,Z5996,Z2033,Z2033⟩,⟨(R u113 Z2956 113),(R Z6931 u70 70),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z536 u12 12),Z3994,(R (R Z7761 u108 108) u118 118),(R Z536 u12 12)⟩,⟨Z1412,(R (R Z5309 u48 48) u84 84),Z1412,Z1412⟩,⟨(R (R Z2266 u12 12) u36 36),Z6252,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z3124,(R Z7024 u70 70),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z735 15),(R Z4456 u48 48),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1549,(R Z5648 u48 48),Z1549,Z1549⟩,⟨(R Z2503 u108 108),Z6580,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3266 63),Z7162,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3595,(R Z7484 u118 118),(R u1 Z37 1)⟩,⟨(R u22 (R u18 Z1083 18) 22),(R Z4872 u48 48),(R u22 (R u18 Z1083 18) 22),(R u22 (R u18 Z1083 18) 22)⟩,⟨Z1919,Z5835,Z1919,Z1919⟩,⟨(R u22 Z2757 22),Z6825,(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R u79 Z341 79),Z3787,Z7691,(R u79 Z341 79)⟩,⟨(R u18 Z1306 18),(R Z5176 u106 106),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2108,(R Z6060 u70 70),Z2108,Z2108⟩,⟨Z2998,(R (R Z6966 u70 70) u108 108),Z2998,Z2998⟩⟩,⟨⟨(R u76 Z608 76),Z4148,(R Z7790 u108 108),(R u76 Z608 76)⟩,⟨Z1470,(R Z5514 u106 106),Z1470,Z1470⟩,⟨Z2340,Z6304,Z2340,Z2340⟩,⟨Z3177,(R Z7063 u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z754 79),Z4520,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1630 u24 24),Z5719,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2533 113),(R Z6623 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3318,Z7332,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3642,Z7596,(R u1 Z102 1)⟩,⟨(R u88 Z1165 88),(R Z4894 u48 48),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z1936,(R Z5851 u106 106),Z1936,Z1936⟩,⟨(R u127 Z2841 127),(R Z6868 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3829,(R Z7718 u108 108),(R u1 Z414 1)⟩,⟨(R Z1338 u82 82),(R Z5234 u84 84),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2143,(R Z6092 u70 70),Z2143,Z2143⟩,⟨(R u127 Z3049 127),(R Z6984 u70 70),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4238 u48 48) u84 84),(R (R (R Z7825 u104 104) u108 108) u118 118),(R u79 Z657 79)⟩,⟨Z1501,(R Z5562 u48 48),Z1501,Z1501⟩,⟨Z2367,(R Z6444 u118 118),Z2367,Z2367⟩,⟨(R Z3224 u118 118),Z7108,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4634 u48 48),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1712,Z5738,Z1712,Z1712⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6672,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3392,(R Z7357 u108 108),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3692,Z7640,(R Z164 u36 36)⟩,⟨Z1236,Z5104,Z1236,Z1236⟩,⟨Z1977,(R Z5871 u48 48),Z1977,Z1977⟩,⟨(R Z2884 u24 24),(R Z6893 u70 70),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z478,Z3864,(R Z7741 u104 104),Z478⟩,⟨Z1387,(R Z5283 u84 84),Z1387,Z1387⟩,⟨Z2210,Z6136,Z2210,Z2210⟩,⟨Z3093,(R (R Z7004 u70 70) u108 108),Z3093,Z3093⟩⟩,⟨⟨Z710,Z4388,(R Z7847 u108 108),Z710⟩,⟨(R u22 Z1517 22),Z5584,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R Z2396 u106 106),(R Z6527 u118 118),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3250 127),Z7134,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z943 u17 17),(R Z4718 u48 48),(R Z943 u17 17),(R Z943 u17 17)⟩,⟨(R u100 Z1797 100),(R Z5799 u106 106),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2634 113),(R Z6715 u70 70),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3458,(R Z7382 u104 104),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3563,Z7452,(R u65 Z24 65)⟩,⟨(R u22 Z1031 22),Z4821,(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z1896,Z5823,Z1896,Z1896⟩,⟨(R u100 Z2690 100),Z6775,(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R u22 Z263 22),Z3737,(R Z7676 u118 118),(R u22 Z263 22)⟩,⟨(R u18 Z1290 18),Z5164,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R (R Z2051 u36 36) u48 48),Z6015,(R (R Z2051 u36 36) u48 48),(R (R Z2051 u36 36) u48 48)⟩,⟨Z2968,(R Z6937 u70 70),Z2968,Z2968⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4034 u48 48),(R Z7766 u118 118),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u76 Z1423 76),Z5429,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2300,Z6264,Z2300,Z2300⟩,⟨(R u63 Z3128 63),(R (R Z7028 u70 70) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4466,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5662,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2514 49),Z6591,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3273 63),(R Z7166 u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3615,(R Z7488 u118 118),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u22 (R u18 Z1093 18) 22),(R Z4879 u48 48),(R u22 (R u18 Z1093 18) 22),(R u22 (R u18 Z1093 18) 22)⟩,⟨Z1924,(R (R Z5839 u48 48) u106 106),Z1924,Z1924⟩,⟨(R u22 Z2769 22),Z6836,(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨Z349,Z3794,Z7696,Z349⟩,⟨Z1317,Z5180,Z1317,Z1317⟩,⟨Z2128,(R Z6068 u70 70),Z2128,Z2128⟩,⟨Z3009,(R Z6972 u70 70),Z3009,Z3009⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4176 u48 48),(R (R Z7801 u104 104) u118 118),(R (R u76 Z615 76) u108 108)⟩,⟨Z1480,(R Z5528 u48 48),Z1480,Z1480⟩,⟨Z2344,Z6348,Z2344,Z2344⟩,⟨Z3199,(R Z7080 u118 118),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z760 15),(R Z4540 u48 48),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u88 Z1647 88),(R Z5725 u106 106),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2538 113),(R (R Z6636 u104 104) u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3324,Z7339,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3649,(R (R Z7613 u104 104) u108 108),(R u65 Z117 65)⟩,⟨Z1181,(R Z4899 u48 48),Z1181,Z1181⟩,⟨Z1940,Z5856,Z1940,Z1940⟩,⟨(R u127 Z2850 127),(R Z6877 u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z429,Z3842,Z7722,Z429⟩,⟨Z1343,(R Z5245 u84 84),Z1343,Z1343⟩,⟨Z2147,(R Z6100 u70 70),Z2147,Z2147⟩,⟨(R u127 Z3057 127),(R Z6988 u70 70),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z669,(R Z4252 u84 84),(R Z7831 u104 104),Z669⟩,⟨(R u22 Z1505 22),(R Z5567 u106 106),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R Z2372 u48 48),Z6472,(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨(R Z3228 u118 118),(R Z7116 u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u22 (R u18 Z876 18) 22),(R Z4654 u106 106),(R u22 (R u18 Z876 18) 22),(R u22 (R u18 Z876 18) 22)⟩,⟨(R Z1736 u36 36),(R Z5747 u48 48),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z6683 u108 108) u118 118),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3399,(R Z7363 u104 104),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3699,Z7646,(R u100 (R u76 Z182 76) 100)⟩,⟨(R Z1257 u17 17),Z5113,(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z2001,Z5915,Z2001,Z2001⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6897 u70 70),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨Z484,Z3874,(R Z7746 u118 118),Z484⟩,⟨Z1392,(R (R Z5288 u48 48) u84 84),Z1392,Z1392⟩,⟨Z2229,Z6147,Z2229,Z2229⟩,⟨Z3101,(R Z7012 u70 70),Z3101,Z3101⟩⟩,⟨⟨(R Z719 u70 70),(R Z4408 u48 48),(R Z7851 u118 118),(R Z719 u70 70)⟩,⟨Z1527,(R Z5604 u48 48),Z1527,Z1527⟩,⟨(R Z2400 u106 106),Z6536,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u127 Z3254 127),(R Z7140 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z964 u84 84),(R Z4751 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1808,Z5804,Z1808,Z1808⟩,⟨Z2647,(R Z6720 u70 70),Z2647,Z2647⟩,⟨Z3488,(R Z7391 u108 108),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3498,Z7423,(R u1 Z5 1)⟩,⟨(R u18 Z972 18),Z4763,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u100 Z1860 100),(R Z5811 u48 48),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2669,(R (R Z6729 u70 70) u118 118),Z2669,Z2669⟩⟩,⟨⟨Z218,Z3719,Z7651,Z218⟩,⟨Z1265,Z5137,Z1265,Z1265⟩,⟨Z2019,Z5959,Z2019,Z2019⟩,⟨(R u113 Z2940 113),(R Z6919 u70 70),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u76 Z497 76),Z3880,(R Z7753 u104 104),(R u76 Z497 76)⟩,⟨Z1398,(R (R Z5297 u84 84) u106 106),Z1398,Z1398⟩,⟨(R Z2238 u108 108),Z6156,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3115,(R (R (R Z7017 u70 70) u104 104) u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z726 15),Z4424,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1536,Z5626,Z1536,Z1536⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6555,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3259 127),(R Z7155 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3582,(R Z7473 u104 104),(R u65 Z29 65)⟩,⟨Z1069,Z4840,Z1069,Z1069⟩,⟨Z1906,(R Z5828 u48 48),Z1906,Z1906⟩,⟨(R u113 Z2738 113),(R Z6791 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3746,(R Z7681 u108 108),(R u15 Z309 15)⟩,⟨(R u18 Z1297 18),Z5169,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2084,(R Z6032 u70 70),Z2084,Z2084⟩,⟨Z2986,(R (R Z6944 u70 70) u118 118),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z557 79),Z4134,(R (R Z7777 u104 104) u108 108),(R u79 Z557 79)⟩,⟨(R u76 Z1432 76),(R Z5488 u106 106),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2326,Z6280,Z2326,Z2326⟩,⟨(R u127 Z3154 127),(R Z7033 u70 70),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4498 u48 48),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5693,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2526 113),Z6607,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3295 127),Z7295,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3620,Z7578,(R u65 Z63 65)⟩,⟨(R Z1153 u24 24),(R Z4886 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1929,(R Z5844 u106 106),Z1929,Z1929⟩,⟨(R u63 Z2815 63),Z6848,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z376 u24 24),Z3810,(R Z7710 u118 118),(R Z376 u24 24)⟩,⟨Z1326,(R Z5222 u84 84),Z1326,Z1326⟩,⟨Z2135,(R Z6079 u70 70),Z2135,Z2135⟩,⟨(R Z3016 u106 106),(R (R Z6977 u70 70) u108 108),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4194 u84 84),Z7816,(R u15 Z622 15)⟩,⟨Z1491,(R Z5538 u48 48),Z1491,Z1491⟩,⟨Z2354,Z6416,Z2354,Z2354⟩,⟨Z3209,(R Z7100 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z787 79),(R Z4596 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5731,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2544 49),(R Z6655 u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3351,Z7344,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3668,(R (R Z7625 u108 108) u118 118),(R u65 Z129 65)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5062 u84 84),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z1955,Z5861,Z1955,Z1955⟩,⟨Z2862,(R Z6885 u70 70),Z2862,Z2862⟩⟩,⟨⟨(R u65 Z446 65),Z3854,Z7727,(R u65 Z446 65)⟩,⟨Z1369,(R (R Z5264 u48 48) u84 84),Z1369,Z1369⟩,⟨Z2152,Z6123,Z2152,Z2152⟩,⟨Z3071,(R (R Z6994 u70 70) u104 104),Z3071,Z3071⟩⟩,⟨⟨Z692,(R Z4354 u48 48),Z7839,Z692⟩,⟨Z1510,(R Z5573 u48 48),Z1510,Z1510⟩,⟨Z2383,Z6495,Z2383,Z2383⟩,⟨(R u63 Z3238 63),Z7125,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z917,(R Z4694 u48 48),Z917,Z917⟩,⟨(R Z1763 u106 106),(R Z5792 u48 48),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2619,(R Z6696 u118 118),Z2619,Z2619⟩,⟨Z3420,(R Z7375 u118 118),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3536,(R Z7437 u104 104),(R u1 Z12 1)⟩,⟨Z980,(R (R Z4780 u48 48) u84 84),Z980,Z980⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),Z5816,(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨(R Z2673 u36 36),Z6745,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u65 Z238 65),Z3726,(R Z7667 u104 104),(R u65 Z238 65)⟩,⟨Z1280,Z5147,Z1280,Z1280⟩,⟨(R Z2027 u104 104),Z5984,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2952 113),(R (R Z6927 u70 70) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z512,Z3886,Z7758,Z512⟩,⟨Z1405,(R (R Z5303 u48 48) u84 84),Z1405,Z1405⟩,⟨(R (R Z2263 u36 36) u48 48),Z6168,(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨(R Z3121 u108 108),(R (R Z7021 u70 70) u104 104),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u15 Z731 15),Z4440,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1545,Z5638,Z1545,Z1545⟩,⟨Z2496,Z6568,Z2496,Z2496⟩,⟨(R u127 Z3263 127),Z7159,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3589,(R Z7480 u108 108),(R u65 Z34 65)⟩,⟨(R Z1074 u86 86),(R Z4855 u48 48),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1913,(R Z5832 u48 48),Z1913,Z1913⟩,⟨(R u113 Z2745 113),Z6817,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3767,(R Z7685 u118 118),(R u79 Z334 79)⟩,⟨(R u18 Z1303 18),(R Z5173 u106 106),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2104,(R Z6051 u70 70),Z2104,Z2104⟩,⟨Z2991,(R Z6962 u70 70),Z2991,Z2991⟩⟩,⟨⟨(R u76 Z602 76),Z4142,(R Z7782 u108 108),(R u76 Z602 76)⟩,⟨(R Z1442 u84 84),(R Z5495 u48 48),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2330,(R Z6287 u118 118),Z2330,Z2330⟩,⟨(R u127 Z3165 127),Z7055,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4510,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1627 u24 24),(R Z5704 u48 48),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2530 113),Z6615,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3299 127),Z7321,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨Z88,Z3637,(R Z7586 u118 118),Z88⟩,⟨(R u88 Z1159 88),Z4891,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1933,(R (R Z5848 u48 48) u106 106),Z1933,Z1933⟩,⟨(R u127 Z2834 127),(R Z6861 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z3823,(R Z7715 u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R Z1335 u82 82),(R (R Z5228 u84 84) u106 106),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2140,(R Z6087 u70 70),Z2140,Z2140⟩,⟨(R u63 Z3025 63),(R Z6981 u70 70),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4220 u84 84),(R Z7820 u104 104),(R u79 Z647 79)⟩,⟨Z1497,(R Z5555 u48 48),Z1497,Z1497⟩,⟨Z2358,(R Z6432 u108 108),Z2358,Z2358⟩,⟨Z3216,(R Z7105 u118 118),Z3216,Z3216⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4612,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5735 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6663,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3359,(R Z7351 u118 118),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z147,Z3689,(R Z7636 u104 104),Z147⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5072 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R Z5865 u48 48),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R Z2881 u24 24),(R Z6890 u70 70),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z452 65),Z3861,Z7731,(R u65 Z452 65)⟩,⟨Z1376,(R Z5279 u84 84),Z1376,Z1376⟩,⟨Z2156,Z6131,Z2156,Z2156⟩,⟨Z3088,(R (R Z6999 u70 70) u118 118),Z3088,Z3088⟩⟩,⟨⟨Z704,Z4370,(R (R Z7844 u108 108) u118 118),Z704⟩,⟨(R u22 Z1514 22),(R Z5581 u48 48),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2390,Z6512,Z2390,Z2390⟩,⟨(R u63 Z3247 63),Z7131,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z939 u17 17),(R Z4712 u48 48),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨(R Z1788 u36 36),(R Z5796 u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2624 113),(R Z6711 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3454,(R Z7379 u104 104),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3555,(R Z7442 u118 118),(R u65 Z21 65)⟩,⟨(R Z995 u24 24),Z4818,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1892,(R Z5820 u106 106),Z1892,Z1892⟩,⟨Z2684,Z6768,Z2684,Z2684⟩⟩,⟨⟨Z258,Z3732,(R Z7672 u104 104),Z258⟩,⟨Z1286,(R Z5161 u48 48),Z1286,Z1286⟩,⟨Z2034,Z6007,Z2034,Z2034⟩,⟨(R u113 Z2958 113),(R Z6934 u70 70),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3998,(R Z7762 u108 108),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1417 u12 12),(R Z5311 u84 84),(R Z1417 u12 12),(R Z1417 u12 12)⟩,⟨(R (R (R Z2267 u12 12) u36 36) u48 48),Z6255,(R (R (R Z2267 u12 12) u36 36) u48 48),(R (R (R Z2267 u12 12) u36 36) u48 48)⟩,⟨(R u63 Z3125 63),(R (R Z7025 u70 70) u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4458,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1550 u86 86),(R Z5656 u106 106),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R Z2504 u104 104),(R Z6583 u108 108),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3268 63),(R Z7163 u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3596,Z7485,(R u18 (R u1 Z38 1) 18)⟩,⟨(R u22 Z1084 22),Z4874,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z1920,Z5836,Z1920,Z1920⟩,⟨(R u22 Z2763 22),Z6826,(R u22 Z2763 22),(R u22 Z2763 22)⟩⟩,⟨⟨(R u79 Z343 79),Z3791,(R Z7692 u108 108),(R u79 Z343 79)⟩,⟨(R u18 Z1308 18),(R Z5177 u106 106),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2121,(R Z6063 u70 70),Z2121,Z2121⟩,⟨Z3002,(R Z6968 u70 70),Z3002,Z3002⟩⟩,⟨⟨(R u76 Z612 76),Z4156,(R Z7796 u118 118),(R u76 Z612 76)⟩,⟨Z1471,Z5515,Z1471,Z1471⟩,⟨Z2341,(R Z6332 u108 108),Z2341,Z2341⟩,⟨Z3194,Z7067,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z755 79),Z4524,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1631 u24 24),(R Z5721 u48 48),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2534 113),(R Z6624 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3319,Z7333,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3644,(R Z7598 u104 104),(R u1 Z104 1)⟩,⟨Z1167,Z4895,Z1167,Z1167⟩,⟨Z1937,(R Z5853 u48 48),Z1937,Z1937⟩,⟨(R u127 Z2846 127),Z6873,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3830,Z7719,(R u1 Z415 1)⟩,⟨(R Z1339 u82 82),(R Z5236 u84 84),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2144,(R (R Z6095 u70 70) u118 118),Z2144,Z2144⟩,⟨(R u127 Z3050 127),(R (R Z6985 u70 70) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4240 u48 48) u84 84),(R (R Z7826 u104 104) u108 108),(R u79 Z658 79)⟩,⟨(R u22 Z1502 22),Z5563,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2368,Z6448,Z2368,Z2368⟩,⟨(R Z3225 u118 118),(R Z7111 u104 104),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4636 u48 48),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1733 u36 36),(R Z5739 u48 48),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2569 113),(R Z6675 u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3393,Z7359,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3694,(R Z7641 u118 118),(R (R Z165 u12 12) u36 36)⟩,⟨Z1247,Z5106,Z1247,Z1247⟩,⟨Z1978,Z5883,Z1978,Z1978⟩,⟨(R Z2885 u24 24),(R (R Z6894 u70 70) u104 104),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R Z480 u12 12),Z3866,(R Z7743 u108 108),(R Z480 u12 12)⟩,⟨Z1388,(R Z5284 u84 84),Z1388,Z1388⟩,⟨Z2212,Z6139,Z2212,Z2212⟩,⟨Z3094,(R (R Z7007 u70 70) u118 118),Z3094,Z3094⟩⟩,⟨⟨Z713,Z4392,(R (R Z7848 u108 108) u118 118),Z713⟩,⟨(R u22 Z1518 22),Z5586,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R Z2397 u106 106),(R Z6528 u118 118),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3251 127),(R Z7135 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z960,(R Z4720 u48 48),Z960,Z960⟩,⟨(R u100 Z1798 100),(R Z5800 u106 106),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2635 113),(R Z6716 u70 70),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3460,(R Z7386 u118 118),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3572,(R Z7459 u118 118),(R u65 Z25 65)⟩,⟨(R u22 Z1032 22),(R Z4822 u48 48),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z1899,(R Z5824 u48 48),Z1899,Z1899⟩,⟨(R Z2695 u84 84),Z6776,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u22 Z267 22),Z3738,Z7677,(R u22 Z267 22)⟩,⟨Z1291,(R Z5165 u106 106),Z1291,Z1291⟩,⟨(R (R Z2052 u36 36) u48 48),(R Z6023 u118 118),(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨Z2977,(R (R Z6939 u70 70) u104 104),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z550 79),(R Z4036 u48 48),Z7767,(R u79 Z550 79)⟩,⟨Z1424,(R Z5457 u106 106),Z1424,Z1424⟩,⟨Z2316,(R Z6268 u104 104),Z2316,Z2316⟩,⟨(R u63 Z3140 63),(R (R (R Z7029 u70 70) u108 108) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4468,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5683 u48 48),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2515 49),(R Z6595 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3291 127),(R Z7168 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3616,Z7567,(R u1 Z42 1)⟩,⟨(R u22 (R u18 Z1094 18) 22),Z4881,(R u22 (R u18 Z1094 18) 22),(R u22 (R u18 Z1094 18) 22)⟩,⟨Z1925,(R Z5840 u106 106),Z1925,Z1925⟩,⟨(R u22 Z2773 22),(R Z6837 u118 118),(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨Z353,Z3795,(R Z7698 u104 104),Z353⟩,⟨Z1318,(R Z5183 u48 48),Z1318,Z1318⟩,⟨(R Z2130 u106 106),(R Z6071 u70 70),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3012 u106 106),(R Z6973 u70 70),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4178,Z7807,(R (R u76 Z616 76) u108 108)⟩,⟨Z1481,Z5530,Z1481,Z1481⟩,⟨Z2345,Z6404,Z2345,Z2345⟩,⟨Z3200,Z7095,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z761 15),Z4544,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u88 Z1649 88),Z5726,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2540 113),(R Z6640 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3325,Z7340,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3651,(R Z7615 u104 104),(R u65 Z118 65)⟩,⟨(R u88 Z1216 88),(R Z4900 u48 48),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z1941,(R Z5857 u48 48),Z1941,Z1941⟩,⟨(R u127 Z2852 127),Z6878,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3843,(R Z7723 u108 108),(R u65 Z434 65)⟩,⟨Z1356,(R Z5247 u84 84),Z1356,Z1356⟩,⟨Z2148,Z6107,Z2148,Z2148⟩,⟨(R u127 Z3061 127),(R Z6989 u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z671,Z4314,(R (R Z7832 u104 104) u118 118),Z671⟩,⟨Z1506,(R (R Z5568 u48 48) u106 106),Z1506,Z1506⟩,⟨Z2376,Z6479,Z2376,Z2376⟩,⟨(R Z3229 u118 118),Z7117,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u22 (R u18 Z877 18) 22),(R (R Z4658 u48 48) u106 106),(R u22 (R u18 Z877 18) 22),(R u22 (R u18 Z877 18) 22)⟩,⟨Z1737,(R Z5748 u48 48),Z1737,Z1737⟩,⟨Z2594,(R (R Z6684 u108 108) u118 118),Z2594,Z2594⟩,⟨Z3408,(R Z7365 u108 108),Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3701,(R Z7647 u108 108),(R u100 (R u76 Z185 76) 100)⟩,⟨(R Z1259 u17 17),Z5114,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2002,Z5939,Z2002,Z2002⟩,⟨Z2912,(R Z6898 u70 70),Z2912,Z2912⟩⟩,⟨⟨(R Z485 u12 12),Z3875,(R (R Z7749 u104 104) u108 108),(R Z485 u12 12)⟩,⟨Z1393,(R Z5291 u84 84),Z1393,Z1393⟩,⟨Z2230,Z6148,Z2230,Z2230⟩,⟨Z3106,(R Z7013 u70 70),Z3106,Z3106⟩⟩,⟨⟨Z720,Z4412,(R Z7852 u118 118),Z720⟩,⟨Z1529,Z5606,Z1529,Z1529⟩,⟨Z2401,Z6539,Z2401,Z2401⟩,⟨(R u127 Z3255 127),Z7142,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z965 u84 84),Z4754,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1817,Z5805,Z1817,Z1817⟩,⟨Z2654,(R (R Z6724 u70 70) u104 104),Z2654,Z2654⟩,⟨Z3489,Z7392,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3500,Z7431,(R u1 Z7 1)⟩,⟨(R u18 Z973 18),(R Z4764 u48 48),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),(R Z5812 u48 48),(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨(R Z2670 u36 36),(R Z6730 u70 70),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u65 Z232 65),Z3722,(R Z7653 u104 104),(R u65 Z232 65)⟩,⟨Z1267,Z5139,Z1267,Z1267⟩,⟨Z2022,Z5960,Z2022,Z2022⟩,⟨(R u113 Z2943 113),(R Z6920 u70 70),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u76 Z499 76),Z3881,(R Z7754 u108 108),(R u76 Z499 76)⟩,⟨Z1399,(R Z5298 u84 84),Z1399,Z1399⟩,⟨(R Z2240 u108 108),Z6159,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3118 u108 108),(R (R Z7018 u70 70) u104 104),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z727 15),Z4426,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1538,(R Z5628 u48 48),Z1538,Z1538⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6559,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3260 127),(R (R Z7156 u104 104) u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3585,Z7475,(R u65 Z30 65)⟩,⟨(R Z1070 u86 86),(R Z4842 u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1907,Z5829,Z1907,Z1907⟩,⟨(R u113 Z2739 113),(R Z6811 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3756,Z7682,(R u15 Z320 15)⟩,⟨Z1298,Z5170,Z1298,Z1298⟩,⟨Z2093,(R Z6038 u70 70),Z2093,Z2093⟩,⟨Z2987,(R Z6945 u70 70),Z2987,Z2987⟩⟩,⟨⟨(R u76 Z593 76),Z4136,(R Z7778 u104 104),(R u76 Z593 76)⟩,⟨Z1433,(R Z5489 u106 106),Z1433,Z1433⟩,⟨Z2327,Z6283,Z2327,Z2327⟩,⟨(R u127 Z3162 127),(R (R Z7034 u70 70) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4500 u48 48),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5694 u48 48),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2527 113),Z6608,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3296 127),Z7296,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3632,(R Z7581 u104 104),(R u65 Z65 65)⟩,⟨(R Z1154 u24 24),(R Z4887 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1930,(R Z5845 u106 106),Z1930,Z1930⟩,⟨(R u63 Z2820 63),(R Z6849 u104 104),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R Z377 u24 24),Z3811,(R Z7712 u104 104),(R Z377 u24 24)⟩,⟨Z1327,(R Z5223 u84 84),Z1327,Z1327⟩,⟨Z2137,(R Z6080 u70 70),Z2137,Z2137⟩,⟨(R Z3017 u106 106),(R Z6978 u70 70),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4202 u84 84),(R Z7817 u118 118),(R u15 Z634 15)⟩,⟨Z1494,Z5540,Z1494,Z1494⟩,⟨Z2355,Z6420,Z2355,Z2355⟩,⟨Z3210,Z7101,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z788 79),Z4604,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5732 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z6656 u108 108),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3352,(R Z7348 u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3670,(R Z7626 u108 108),(R u65 Z130 65)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5064 u84 84),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5862,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2865,(R Z6886 u70 70),Z2865,Z2865⟩⟩,⟨⟨(R u65 Z447 65),Z3858,(R Z7728 u118 118),(R u65 Z447 65)⟩,⟨Z1370,(R Z5266 u84 84),Z1370,Z1370⟩,⟨Z2153,Z6124,Z2153,Z2153⟩,⟨Z3085,(R (R Z6996 u70 70) u108 108),Z3085,Z3085⟩⟩,⟨⟨Z694,Z4358,Z7841,Z694⟩,⟨(R u22 Z1511 22),Z5575,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2384,Z6496,Z2384,Z2384⟩,⟨(R u63 Z3239 63),(R Z7126 u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z922,(R Z4696 u48 48),Z922,Z922⟩,⟨Z1765,Z5793,Z1765,Z1765⟩,⟨(R u113 Z2621 113),Z6697,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3425,Z7376,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3538,(R Z7439 u108 108),(R (R u1 Z18 1) u17 17)⟩,⟨(R u18 Z984 18),(R Z4809 u48 48),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),(R Z5817 u106 106),(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨Z2678,(R Z6746 u118 118),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z239 65),Z3727,(R (R Z7668 u104 104) u108 108),(R u65 Z239 65)⟩,⟨Z1282,Z5157,Z1282,Z1282⟩,⟨(R Z2028 u104 104),Z5987,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2953 113),(R Z6929 u70 70),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z530 15),Z3915,(R Z7759 u108 108),(R u15 Z530 15)⟩,⟨Z1407,(R (R Z5307 u48 48) u84 84),Z1407,Z1407⟩,⟨(R (R (R Z2264 u12 12) u36 36) u48 48),Z6244,(R (R (R Z2264 u12 12) u36 36) u48 48),(R (R (R Z2264 u12 12) u36 36) u48 48)⟩,⟨(R Z3122 u108 108),(R (R Z7022 u70 70) u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 Z732 15),Z4450,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1547 u86 86),(R Z5639 u48 48),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R (R Z2501 u104 104) u108 108),Z6571,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3264,Z7160,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z35,Z3591,(R (R Z7481 u108 108) u118 118),Z35⟩,⟨(R u22 (R u18 Z1081 18) 22),Z4858,(R u22 (R u18 Z1081 18) 22),(R u22 (R u18 Z1081 18) 22)⟩,⟨Z1917,(R Z5833 u48 48),Z1917,Z1917⟩,⟨(R Z2750 u118 118),(R Z6822 u104 104),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u79 Z335 79),Z3771,Z7686,(R u79 Z335 79)⟩,⟨Z1304,(R (R Z5174 u48 48) u106 106),Z1304,Z1304⟩,⟨Z2105,(R Z6052 u70 70),Z2105,Z2105⟩,⟨Z2992,(R (R Z6964 u70 70) u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u76 Z603 76),Z4144,Z7786,(R u76 Z603 76)⟩,⟨Z1447,(R Z5499 u48 48),Z1447,Z1447⟩,⟨Z2338,(R Z6288 u118 118),Z2338,Z2338⟩,⟨(R u127 Z3166 127),Z7058,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4512,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1628 u24 24),Z5717,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2531 113),Z6616,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3300 127),(R Z7325 u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3639,Z7587,(R u1 Z91 1)⟩,⟨(R u88 Z1161 88),Z4892,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1934,(R (R Z5849 u48 48) u106 106),Z1934,Z1934⟩,⟨(R u127 Z2837 127),(R Z6866 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z406,Z3826,(R (R Z7716 u104 104) u118 118),Z406⟩,⟨(R Z1336 u82 82),(R (R Z5231 u48 48) u84 84),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2141,(R Z6088 u70 70),Z2141,Z2141⟩,⟨(R u63 Z3037 63),(R Z6982 u70 70),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4224 u84 84),(R (R Z7823 u104 104) u108 108),(R u79 Z648 79)⟩,⟨Z1499,Z5557,Z1499,Z1499⟩,⟨Z2365,Z6439,Z2365,Z2365⟩,⟨Z3219,Z7106,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z793 79),Z4616,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5736 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2549 49),(R Z6667 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3365,Z7352,Z3365,Z3365⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3690,(R Z7638 u108 108),(R Z162 u12 12)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z5095 u106 106),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R (R Z1975 u70 70) u118 118),(R Z5869 u48 48),(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R Z2882 u24 24),(R Z6891 u70 70),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z455,Z3862,(R Z7732 u118 118),Z455⟩,⟨Z1381,(R (R Z5281 u48 48) u84 84),Z1381,Z1381⟩,⟨Z2189,Z6132,Z2189,Z2189⟩,⟨Z3091,(R Z7000 u70 70),Z3091,Z3091⟩⟩,⟨⟨Z707,Z4372,(R Z7845 u108 108),Z707⟩,⟨(R u22 Z1515 22),(R Z5582 u48 48),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2394,(R Z6516 u108 108),Z2394,Z2394⟩,⟨(R u127 Z3248 127),(R Z7132 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z940 u17 17),(R Z4714 u48 48),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R Z1789 u36 36),(R Z5797 u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2632 113),(R Z6712 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3455,(R Z7380 u104 104),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3559,Z7443,(R u65 Z22 65)⟩,⟨Z1023,(R Z4819 u106 106),Z1023,Z1023⟩,⟨Z1893,(R Z5821 u106 106),Z1893,Z1893⟩,⟨(R u100 Z2685 100),(R Z6772 u104 104),(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨(R u22 Z261 22),Z3733,(R Z7673 u108 108),(R u22 Z261 22)⟩,⟨Z1287,Z5162,Z1287,Z1287⟩,⟨Z2040,Z6008,Z2040,Z2040⟩,⟨Z2961,(R Z6935 u70 70),Z2961,Z2961⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4002,(R Z7764 u118 118),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1420 u12 12),(R Z5312 u84 84),(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨(R (R (R Z2268 u12 12) u36 36) u48 48),Z6256,(R (R (R Z2268 u12 12) u36 36) u48 48),(R (R (R Z2268 u12 12) u36 36) u48 48)⟩,⟨(R u63 Z3126 63),(R Z7026 u70 70),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4460,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1551 u86 86),Z5658,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6584 u108 108),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u63 Z3269 63),(R Z7164 u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,(R Z7486 u118 118),(R u1 Z39 1)⟩,⟨(R u22 Z1085 22),Z4875,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z1922,Z5837,Z1922,Z1922⟩,⟨Z2767,(R Z6827 u118 118),Z2767,Z2767⟩⟩,⟨⟨(R u79 Z344 79),Z3792,Z7693,(R u79 Z344 79)⟩,⟨Z1311,Z5178,Z1311,Z1311⟩,⟨Z2122,(R Z6064 u70 70),Z2122,Z2122⟩,⟨Z3004,(R Z6970 u70 70),Z3004,Z3004⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4160,(R (R Z7798 u104 104) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨Z1478,(R Z5517 u48 48),Z1478,Z1478⟩,⟨Z2342,(R Z6343 u118 118),Z2342,Z2342⟩,⟨Z3196,Z7072,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z757 79),Z4536,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u88 Z1643 88),Z5723,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2535 113),Z6628,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3320,(R Z7336 u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3645,Z7604,(R u65 Z115 65)⟩,⟨Z1168,Z4896,Z1168,Z1168⟩,⟨Z1938,Z5854,Z1938,Z1938⟩,⟨(R u127 Z2847 127),(R Z6875 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z421 1),Z3831,Z7720,(R u1 Z421 1)⟩,⟨(R Z1340 u82 82),(R Z5238 u84 84),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2145,(R (R Z6096 u70 70) u118 118),Z2145,Z2145⟩,⟨(R u127 Z3051 127),(R Z6986 u70 70),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4242 u84 84),(R (R Z7828 u104 104) u118 118),(R u79 Z659 79)⟩,⟨Z1503,Z5564,Z1503,Z1503⟩,⟨(R Z2369 u48 48),Z6452,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨Z3226,Z7112,Z3226,Z3226⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4640,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1734 u36 36),Z5740,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2570 113),(R Z6676 u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3395,Z7361,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3696,Z7642,(R (R Z167 u12 12) u36 36)⟩,⟨Z1248,(R Z5108 u106 106),Z1248,Z1248⟩,⟨Z1980,Z5903,Z1980,Z1980⟩,⟨(R u88 Z2892 88),(R Z6895 u70 70),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R Z482 u12 12),Z3868,Z7744,(R Z482 u12 12)⟩,⟨Z1389,(R (R Z5285 u84 84) u106 106),Z1389,Z1389⟩,⟨Z2214,Z6140,Z2214,Z2214⟩,⟨Z3096,(R (R Z7009 u70 70) u104 104),Z3096,Z3096⟩⟩,⟨⟨Z716,Z4404,(R Z7849 u118 118),Z716⟩,⟨Z1519,Z5599,Z1519,Z1519⟩,⟨Z2398,Z6532,Z2398,Z2398⟩,⟨(R u127 Z3252 127),Z7136,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z961,Z4726,Z961,Z961⟩,⟨(R u100 Z1799 100),(R Z5801 u106 106),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2636 113),(R Z6718 u70 70),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3465,(R Z7389 u108 108),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3574,(R (R Z7469 u104 104) u108 108),(R u65 Z26 65)⟩,⟨Z1063,Z4823,Z1063,Z1063⟩,⟨Z1900,Z5825,Z1900,Z1900⟩,⟨Z2700,(R Z6777 u118 118),Z2700,Z2700⟩⟩,⟨⟨Z269,Z3739,(R Z7678 u108 108),Z269⟩,⟨Z1292,Z5166,Z1292,Z1292⟩,⟨(R Z2053 u36 36),(R Z6024 u118 118),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2978,(R (R Z6941 u70 70) u108 108),Z2978,Z2978⟩⟩,⟨⟨(R u79 Z551 79),(R Z4122 u84 84),(R Z7768 u118 118),(R u79 Z551 79)⟩,⟨(R u76 Z1426 76),(R Z5477 u48 48),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2317,Z6272,Z2317,Z2317⟩,⟨(R u127 Z3151 127),(R (R Z7030 u70 70) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4470,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5688 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2518 49),(R Z6596 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3292 127),Z7169,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3617,(R Z7571 u104 104),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u22 (R u18 Z1095 18) 22),(R Z4883 u106 106),(R u22 (R u18 Z1095 18) 22),(R u22 (R u18 Z1095 18) 22)⟩,⟨Z1926,(R Z5841 u106 106),Z1926,Z1926⟩,⟨Z2774,Z6838,Z2774,Z2774⟩⟩,⟨⟨Z357,Z3797,Z7702,Z357⟩,⟨Z1320,(R Z5187 u48 48),Z1320,Z1320⟩,⟨(R Z2131 u106 106),(R Z6072 u70 70),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3013,(R Z6974 u70 70),Z3013,Z3013⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z4180,(R (R Z7810 u108 108) u118 118),(R (R u76 Z617 76) u108 108)⟩,⟨Z1482,Z5531,Z1482,Z1482⟩,⟨Z2347,Z6407,Z2347,Z2347⟩,⟨Z3201,Z7096,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z766 15),Z4550,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u88 Z1650 88),Z5727,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2541,(R (R Z6647 u104 104) u118 118),Z2541,Z2541⟩,⟨Z3326,(R Z7341 u118 118),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3661,(R (R Z7616 u104 104) u118 118),(R u65 Z126 65)⟩,⟨(R u88 Z1217 88),Z4901,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z1942,(R Z5858 u48 48),Z1942,Z1942⟩,⟨Z2855,(R Z6881 u118 118),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z437 65),Z3847,(R Z7724 u108 108),(R u65 Z437 65)⟩,⟨Z1363,(R (R Z5254 u48 48) u84 84),Z1363,Z1363⟩,⟨Z2149,Z6108,Z2149,Z2149⟩,⟨(R u127 Z3062 127),(R (R Z6990 u70 70) u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z688,Z4318,(R Z7833 u108 108),Z688⟩,⟨Z1507,(R Z5569 u106 106),Z1507,Z1507⟩,⟨Z2377,(R Z6487 u118 118),Z2377,Z2377⟩,⟨(R u63 Z3234 63),Z7118,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u22 (R u18 Z881 18) 22),(R (R Z4659 u48 48) u106 106),(R u22 (R u18 Z881 18) 22),(R u22 (R u18 Z881 18) 22)⟩,⟨(R u100 Z1750 100),(R Z5749 u48 48),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u49 Z2597 49),(R Z6688 u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3412,(R Z7368 u118 118),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z194,Z3703,Z7648,Z194⟩,⟨(R Z1260 u17 17),Z5127,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2003,(R Z5947 u118 118),Z2003,Z2003⟩,⟨(R u49 Z2920 49),(R (R Z6899 u70 70) u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u76 Z486 76),Z3876,(R Z7750 u104 104),(R u76 Z486 76)⟩,⟨Z1394,(R (R Z5292 u84 84) u106 106),Z1394,Z1394⟩,⟨Z2231,(R Z6151 u108 108),Z2231,Z2231⟩,⟨Z3108,(R (R Z7014 u70 70) u118 118),Z3108,Z3108⟩⟩,⟨⟨(R Z721 u70 70),Z4415,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1530,Z5619,Z1530,Z1530⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6547,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3256 127),Z7144,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z966 u84 84),Z4757,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u100 Z1847 100),Z5806,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2660,(R (R Z6726 u70 70) u108 108),Z2660,Z2660⟩,⟨Z3493,(R Z7395 u118 118),Z3493,Z3493⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34928 ok34928)
