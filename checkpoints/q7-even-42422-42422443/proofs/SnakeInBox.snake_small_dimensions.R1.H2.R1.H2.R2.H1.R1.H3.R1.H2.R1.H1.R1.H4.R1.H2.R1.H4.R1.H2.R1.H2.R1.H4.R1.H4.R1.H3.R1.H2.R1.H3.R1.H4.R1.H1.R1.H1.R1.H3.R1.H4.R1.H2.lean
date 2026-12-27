import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s33596 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260741) (lf 945837291111350280) (lf 57349)) (node (lf 1269903) (lf 1135026963804553306) (lf 1098979471933341752) (lf 1269903)) (node (lf 50033081278475) (lf 9298023799943902789678) (lf 50033081278475) (lf 50033081278475)) (node (lf 1974385) (lf 860280996711710732) (lf 1974385) (lf 1974385))) (node (node (lf 5033385995) (lf 3539313) (lf 6789167508031340363788) (lf 5033385995)) (node (lf 1053944578863022218) (lf 963849490866470928) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 64327135158293) (lf 136347495694388) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880247) (lf 860285396368900132) (lf 16577880247) (lf 16577880247))) (node (node (lf 5570207763) (lf 1134996726496591896) (lf 7453313349478921994260) (lf 5570207763)) (node (lf 3825639461) (lf 7084387477402337886232) (lf 3825639461) (lf 3825639461)) (node (lf 68725718556749) (lf 9298086860234290741312) (lf 68725718556749) (lf 68725718556749)) (node (lf 974959) (lf 1062972119015325738) (lf 974959) (lf 974959))) (node (node (lf 10330428900450345598996) (lf 981891933365026870) (lf 8117477209723059650596) (lf 10330428900450345598996)) (node (lf 1126004372998013082) (lf 837755299040804892) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7449944167) (lf 9150566962934502342742) (lf 7449944167) (lf 7449944167)) (node (lf 3195157) (lf 122609640030278) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1204359) (lf 3490125) (lf 1062942977795899400) (lf 1204359)) (node (lf 4362346513) (lf 684626313297985552) (lf 134148203790404) (lf 4362346513)) (node (lf 51132458688525) (lf 100060658843700) (lf 51132458688525) (lf 51132458688525)) (node (lf 7852679251) (lf 1004418175020449804) (lf 7852679251) (lf 7852679251))) (node (node (lf 42333143965709) (lf 3375485) (lf 8117396131735627300876) (lf 42333143965709)) (node (lf 11142112669538808283150) (lf 9298239956233342550032) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 135804116164759) (lf 963870381587398710) (lf 135804116164759) (lf 135804116164759)) (node (lf 16712130745) (lf 990896932388569124) (lf 16712130745) (lf 16712130745))) (node (node (lf 29138736029715) (lf 1080971123422527516) (lf 8117477200926966628372) (lf 29138736029715)) (node (lf 93694038668630720082395158) (lf 1080947480969445400) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778327) (lf 9298239982621621616704) (lf 778327) (lf 778327)) (node (lf 1958111) (lf 1062954527366152242) (lf 1958111) (lf 1958111))) (node (node (lf 6107127827) (lf 1135009371618508858) (lf 8707691956389057855526) (lf 6107127827)) (node (lf 1024065) (lf 1080949679992700956) (lf 1024065) (lf 1024065)) (node (lf 7315742795) (lf 122610311200831) (lf 7315742795) (lf 7315742795)) (node (lf 3178789) (lf 1004423676739420234) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483200005) (lf 3359067) (lf 129749620408328) (lf 2483200005)) (node (lf 1400995) (lf 8855139796094808195088) (lf 1062960569982206022) (lf 1400995)) (node (lf 131405532717199) (lf 927847081589604404) (lf 131405532717199) (lf 131405532717199)) (node (lf 9224480056519836713138) (lf 860280997248581652) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5301739535) (lf 89619861766160) (lf 9002920912068589207564) (lf 5301739535)) (node (lf 16174669969) (lf 6862972505321892069400) (lf 16174669969) (lf 16174669969)) (node (lf 104576584825608357357895706) (lf 864793388137316410) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315739) (lf 105014501081126) (lf 16846315739) (lf 16846315739))) (node (node (lf 86321931657349) (lf 1080971124630487086) (lf 747687702794911780) (lf 86321931657349)) (node (lf 31339772813337) (lf 981868288093667352) (lf 31339772813337) (lf 31339772813337)) (node (lf 942187) (lf 1135026961187029068) (lf 942187) (lf 942187)) (node (lf 17249050817) (lf 1004423675531460664) (lf 17249050817) (lf 17249050817))) (node (node (lf 6241361941) (lf 13086916684) (lf 8117396148228301717546) (lf 6241361941)) (node (lf 1581121) (lf 1134992876326617116) (lf 1581121) (lf 1581121)) (node (lf 7584194667) (lf 105015708942344) (lf 7584194667) (lf 7584194667)) (node (lf 3359023) (lf 1062964968028889170) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208417415) (lf 3195235) (lf 9002677717688710758412) (lf 11208417415)) (node (lf 15503515783) (lf 819734302119346192) (lf 1098993765584797778) (lf 15503515783)) (node (lf 63228026183699) (lf 981897974504865844) (lf 63228026183699) (lf 63228026183699)) (node (lf 138555110105330) (lf 945837291984273428) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 18143082815497) (lf 783709901133471768) (lf 9002749779680795328532) (lf 18143082815497)) (node (lf 133603213631667) (lf 981868287690702872) (lf 133603213631667) (lf 133603213631667)) (node (lf 53332555817045) (lf 1116994970223116346) (lf 53332555817045) (lf 53332555817045)) (node (lf 141304224719085) (lf 828755794152849450) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10268893319) (lf 119852807651363) (lf 9002812838871671652388) (lf 10268893319)) (node (lf 16711622839) (lf 8855220867485170778140) (lf 16711622839) (lf 16711622839)) (node (lf 1876069) (lf 981897974907617358) (lf 1876069) (lf 1876069)) (node (lf 3383707) (lf 120952655151172) (lf 3383707) (lf 3383707))) (node (node (lf 270359) (lf 1135020368882270286) (lf 97863514751026) (lf 270359)) (node (lf 11953940565910645915652) (lf 7084369475098456277038) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7584211051) (lf 6980100104) (lf 7584211051) (lf 7584211051)) (node (lf 3506487) (lf 1099008064269221996) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 548869) (lf 3211591) (lf 747687700647411720) (lf 548869)) (node (lf 1564823) (lf 138551552344160) (lf 8707773031077955321912) (lf 1564823)) (node (lf 99740291179273090748661770) (lf 8043708253324154880046) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1657386792662171752) (lf 860288693293219852) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 11476770955) (lf 3277173) (lf 8117333081340843999244) (lf 11476770955)) (node (lf 7315218469) (lf 927820694518611984) (lf 7315218469) (lf 7315218469)) (node (lf 64327135043605) (lf 1135043453861691444) (lf 64327135043605) (lf 64327135043605)) (node (lf 9150697582724241866934) (lf 105014366863396) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5570453523) (lf 107212853116956) (lf 8707691946493453205524) (lf 5570453523)) (node (lf 64325255864357) (lf 8855274908481676066840) (lf 64325255864357) (lf 64325255864357)) (node (lf 105181121531399715726983244) (lf 1080969471202066496) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2105595) (lf 1004403883919212594) (lf 2105595) (lf 2105595))) (node (node (lf 10268893333) (lf 1135014320695902262) (lf 8707809048879858073636) (lf 10268893333)) (node (lf 4362559517) (lf 864776895462899740) (lf 4362559517) (lf 4362559517)) (node (lf 6912794663) (lf 1135026961187078234) (lf 6912794663) (lf 6912794663)) (node (lf 3375385) (lf 12818645062) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1597579) (lf 3490127) (lf 101159633616904) (lf 1597579)) (node (lf 10805813393) (lf 684626314640162832) (lf 1062960569982206020) (lf 10805813393)) (node (lf 59928551661581) (lf 100062001020980) (lf 59928551661581) (lf 59928551661581)) (node (lf 8255332403) (lf 76972794044428) (lf 8255332403) (lf 8255332403))) (node (node (lf 86321394720907) (lf 3506557) (lf 909804095509397516) (lf 86321394720907)) (node (lf 11745452199) (lf 6715317487938654404632) (lf 11745452199) (lf 11745452199)) (node (lf 16711868569) (lf 1135007169977614390) (lf 16711868569) (lf 16711868569)) (node (lf 17249018041) (lf 122606553202724) (lf 17249018041) (lf 17249018041))) (node (node (lf 46731190542357) (lf 95668450787374) (lf 8117513229723985657876) (lf 46731190542357)) (node (lf 101717107957911) (lf 7896134288639582126104) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827023) (lf 113256140750924) (lf 1827023) (lf 1827023)) (node (lf 8658067577) (lf 105015709040696) (lf 8658067577) (lf 8658067577))) (node (node (lf 10537361547) (lf 105558217089088) (lf 1062940778772856870) (lf 10537361547)) (node (lf 8389042205) (lf 927827291588378652) (lf 8389042205) (lf 8389042205)) (node (lf 7181262891) (lf 122604941836296) (lf 7181262891) (lf 7181262891)) (node (lf 3326245) (lf 122609103339594) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074117765) (lf 3178845) (lf 1062970465587003400) (lf 11074117765)) (node (lf 15369281669) (lf 9297942718657935556624) (lf 8707809069770579001418) (lf 15369281669)) (node (lf 16174932113) (lf 105559559241780) (lf 16174932113) (lf 16174932113)) (node (lf 68727597867061) (lf 828743699524943892) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5301985295) (lf 878304191582781456) (lf 9003001976861882023948) (lf 5301985295)) (node (lf 16174817425) (lf 783709903683698712) (lf 16174817425) (lf 16174817425)) (node (lf 138003542139083) (lf 864793389479493690) (lf 138003542139083) (lf 138003542139083)) (node (lf 2072701) (lf 122606687141926) (lf 2072701) (lf 2072701))) (node (node (lf 83572884127876) (lf 100066497314868) (lf 6789167521225479897124) (lf 83572884127876)) (node (lf 66524279136281) (lf 1116976278525444120) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990885) (lf 1117024657037197388) (lf 1990885) (lf 1990885)) (node (lf 1157563659344281792) (lf 1062954527768805432) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 121506572230805) (lf 131954482479180) (lf 1062942977796112426) (lf 121506572230805)) (node (lf 1153027620231119008) (lf 819750793317351470) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7584194637) (lf 6375899144) (lf 7584194637) (lf 7584194637)) (node (lf 3522863) (lf 120959097700444) (lf 3522863) (lf 3522863)))) (node (node (node (lf 9739988966106397196292) (lf 3178857) (lf 738667309266403340) (lf 9739988966106397196292)) (node (lf 12416508069) (lf 837748701971038224) (lf 1099008059235991656) (lf 12416508069)) (node (lf 102158438020455122562727954) (lf 117653516222516) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2023543) (lf 105013293416468) (lf 2023543) (lf 2023543))) (node (node (lf 1224996691971784712) (lf 107212584681496) (lf 8707610881700160389140) (lf 1224996691971784712)) (node (lf 1089973376418857106) (lf 1134990677303001112) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 51133398294605) (lf 105558754033728) (lf 51133398294605) (lf 51133398294605)) (node (lf 9445872513900345131228) (lf 122606955561002) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14429642899) (lf 6442999860) (lf 8707691955289546227748) (lf 14429642899)) (node (lf 16711622809) (lf 864776894657495068) (lf 16711622809) (lf 16711622809)) (node (lf 7047258149) (lf 981902372551442516) (lf 7047258149) (lf 7047258149)) (node (lf 3260681) (lf 14966128708) (lf 3260681) (lf 3260681))) (node (node (lf 221199) (lf 10939531348) (lf 9002920932959310135346) (lf 221199)) (node (lf 56630687883271) (lf 819750796135940142) (lf 56630687883271) (lf 56630687883271)) (node (lf 7449960527) (lf 129757338238984) (lf 7449960527) (lf 7449960527)) (node (lf 3178813) (lf 738667307118723080) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 286739) (lf 3342663) (lf 90164517175304) (lf 286739)) (node (lf 1318945) (lf 1135043456478969976) (lf 990893080071340088) (lf 1318945)) (node (lf 981897982089117834) (lf 95663954755630) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194349) (lf 76972189843468) (lf 16175194349) (lf 16175194349))) (node (node (lf 11476885643) (lf 3375481) (lf 6789203536828359393292) (lf 11476885643)) (node (lf 303117) (lf 1116971880478834704) (lf 303117) (lf 303117)) (node (lf 65426781003847) (lf 864791189114060854) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528306077753) (lf 90166329393188) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12013707411) (lf 864780749122306076) (lf 990873288056537108) (lf 12013707411)) (node (lf 7852171285) (lf 7896071238244798824472) (lf 7852171285) (lf 7852171285)) (node (lf 16913244378) (lf 8855401031261475225664) (lf 16913244378) (lf 16913244378)) (node (lf 2105535) (lf 105015306403890) (lf 2105535) (lf 2105535))) (node (node (lf 12416393365) (lf 107214866579514) (lf 1062939679261524004) (lf 12416393365)) (node (lf 8389091381) (lf 864776896805077020) (lf 8389091381) (lf 8389091381)) (node (lf 66528037642343) (lf 1135043453861691488) (lf 66528037642343) (lf 66528037642343)) (node (lf 3391773) (lf 129749620613190) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1089541) (lf 3227987) (lf 101162049536008) (lf 1089541)) (node (lf 12953329809) (lf 6420169578360718196752) (lf 1098993765584617540) (lf 12953329809)) (node (lf 12249124504285601103884) (lf 864793387331960884) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16846332147) (lf 1062926485121916940) (lf 16846332147) (lf 16846332147))) (node (node (lf 79174300680324) (lf 3441023) (lf 1062926485121695756) (lf 79174300680324)) (node (lf 16040452263) (lf 702645110390882328) (lf 16040452263) (lf 16040452263)) (node (lf 51133398278219) (lf 100062001266742) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615675) (lf 1098983323445657636) (lf 8389615675) (lf 8389615675))) (node (node (lf 46732801187861) (lf 878304193596047406) (lf 990873288862040084) (lf 46732801187861)) (node (lf 135801968320663) (lf 981868287690965016) (lf 135801968320663) (lf 135801968320663)) (node (lf 12987084341976450695200) (lf 131948912214092) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658034801) (lf 101161445670968) (lf 8658034801) (lf 8658034801))) (node (node (lf 14698111123) (lf 981891934036115520) (lf 909818391173873702) (lf 14698111123)) (node (lf 532543) (lf 85768350105628) (lf 532543) (lf 532543)) (node (lf 15906726059) (lf 105014366601224) (lf 15906726059) (lf 15906726059)) (node (lf 3309863) (lf 1098989372571549770) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1006706695) (lf 3375457) (lf 6272559594774731063308) (lf 1006706695)) (node (lf 10846928735012479320070) (lf 79169937899536) (lf 9003002010946742485066) (lf 10846928735012479320070)) (node (lf 50033618231379) (lf 5637767220) (lf 50033618231379) (lf 50033618231379)) (node (lf 112434676557187077582389300) (lf 81370236354580) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 11745222795) (lf 963877532305375248) (lf 6272631656766815633428) (lf 11745222795)) (node (lf 30240126951443) (lf 9150368770466037219352) (lf 30240126951443) (lf 30240126951443)) (node (lf 138003407855771) (lf 102260219150394) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727329366109) (lf 1004423674323501094) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1677910035) (lf 105557411659811) (lf 8117333094534983532580) (lf 1677910035)) (node (lf 66524816023577) (lf 9298275989428408090648) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990887) (lf 981897974504915022) (lf 1990887) (lf 1990887)) (node (lf 3219847) (lf 6375915588) (lf 3219847) (lf 3219847))) (node (node (lf 121506840682637) (lf 113255335444515) (lf 8707773023381373927466) (lf 121506840682637)) (node (lf 614467) (lf 927837185984856110) (lf 614467) (lf 614467)) (node (lf 139104396091621) (lf 14965850120) (lf 139104396091621) (lf 139104396091621)) (node (lf 3277107) (lf 1062972122370768988) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1188963496839159812) (lf 3244397) (lf 8117306059743079727116) (lf 1188963496839159812)) (node (lf 1400875) (lf 864770298930003984) (lf 1400875) (lf 1400875)) (node (lf 1089988771729391762) (lf 136347495596084) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8121147447) (lf 1062930883168428052) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805715085) (lf 89620398833688) (lf 9002776801278559600660) (lf 10805715085)) (node (lf 31339638579221) (lf 7600878297068635340824) (lf 31339638579221) (lf 31339638579221)) (node (lf 51133398229021) (lf 1080969471202000960) (lf 51133398229021) (lf 51133398229021)) (node (lf 1139548161054703836) (lf 945860936517435434) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 7896026202252887867526) (lf 138549404860468) (lf 945846087204765732) (lf 7896026202252887867526)) (node (lf 67623924949035) (lf 1080949679992504348) (lf 67623924949035) (lf 67623924949035)) (node (lf 7852564549) (lf 1135026961187029076) (lf 7852564549) (lf 7852564549)) (node (lf 3326221) (lf 134153237332036) (lf 3326221) (lf 3326221))) (node (node (lf 778255) (lf 138551552344148) (lf 1098976173398753330) (lf 778255)) (node (lf 12027736550504384708614) (lf 7600896323561772761134) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175194319) (lf 860268902083624972) (lf 16175194319) (lf 16175194319)) (node (lf 3440961) (lf 909804095508938760) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204357) (lf 3260747) (lf 1098968476816801800) (lf 1204357)) (node (lf 6509830173) (lf 684626311687372816) (lf 1098979471933636664) (lf 6509830173)) (node (lf 51132458688581) (lf 1135002771931267118) (lf 51132458688581) (lf 51132458688581)) (node (lf 17248952557) (lf 909804096918732812) (lf 17248952557) (lf 17248952557))) (node (node (lf 1140957195) (lf 3506553) (lf 9002812825677532119052) (lf 1140957195)) (node (lf 1351139264657915916) (lf 981863890047156240) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 12618104422856248573974) (lf 8855301946572114755638) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13872528070710259417144) (lf 1004413778584485924) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12013756563) (lf 107212853379100) (lf 990873288056553492) (lf 12013756563)) (node (lf 31339772796967) (lf 9298023787849274884120) (lf 31339772796967) (lf 31339772796967)) (node (lf 16913244316) (lf 1080969471202164800) (lf 16913244316) (lf 16913244316)) (node (lf 2056383) (lf 1004423675128807474) (lf 2056383) (lf 2056383))) (node (node (lf 1946378259) (lf 1080966176089964602) (lf 765703200681836582) (lf 1946378259)) (node (lf 532533) (lf 85767544733724) (lf 532533) (lf 532533)) (node (lf 1621361843598311524) (lf 14965833791) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3440927) (lf 134155384815686) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630585349) (lf 3408215) (lf 115454224400392) (lf 4630585349)) (node (lf 352291) (lf 702640711807500304) (lf 129749620686916) (lf 352291)) (node (lf 12322920488879339945998) (lf 1080966172666970164) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577880243) (lf 1099000914021089292) (lf 16577880243) (lf 16577880243))) (node (node (lf 1171471) (lf 107212852977692) (lf 7748542315054057996300) (lf 1171471)) (node (lf 1581231) (lf 9150287705672744402968) (lf 1581231) (lf 1581231)) (node (lf 50033349713947) (lf 1116992771199860790) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980599027) (lf 860285396503117862) (lf 16980599027) (lf 16980599027))) (node (node (lf 83418980840614172431630340) (lf 107214061338670) (lf 1098959680724336660) (lf 83418980840614172431630340)) (node (lf 9076653869361651826838) (lf 1134990677303263256) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 876647) (lf 117654187327564) (lf 876647) (lf 876647)) (node (lf 8657969217) (lf 945860937456959544) (lf 8657969217) (lf 8657969217))) (node (node (lf 1286173) (lf 1135012670153392192) (lf 801734196724121642) (lf 1286173)) (node (lf 1581247) (lf 981870487116922908) (lf 1581247) (lf 1581247)) (node (lf 16846250155) (lf 105014769303560) (lf 16846250155) (lf 16846250155)) (node (lf 3244331) (lf 115461539561554) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4764852231) (lf 3490145) (lf 7748299120674179547148) (lf 4764852231)) (node (lf 11745419399) (lf 1080943082922737680) (lf 990907373722501202) (lf 11745419399)) (node (lf 50033483997203) (lf 131948912148532) (lf 50033483997203) (lf 50033483997203)) (node (lf 139104933028083) (lf 122605479182356) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13892968591) (lf 1116999919636250640) (lf 7748371182666264117268) (lf 13892968591)) (node (lf 92487031319406406334308386) (lf 864774695634239512) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 9224371956933029675162) (lf 102261024522298) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658419804) (lf 1062972118746890278) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3691175955) (lf 13086851124) (lf 6789203550022498926628) (lf 3691175955)) (node (lf 12953526455) (lf 783712102170083356) (lf 12953526455) (lf 12953526455)) (node (lf 1925283) (lf 8043744299713359953998) (lf 1925283) (lf 1925283)) (node (lf 3318163) (lf 122609103093828) (lf 3318163) (lf 3318163))) (node (node (lf 990879889489084564) (lf 113256140750883) (lf 9003074050948594499626) (lf 990879889489084564)) (node (lf 46734412128261) (lf 1080959575597154350) (lf 46734412128261) (lf 46734412128261)) (node (lf 138554573168874) (lf 122609640030216) (lf 138554573168874) (lf 138554573168874)) (node (lf 3506485) (lf 129757338239080) (lf 3506485) (lf 3506485)))) (node (node (node (lf 5033271307) (lf 3441009) (lf 6789149493632830849036) (lf 5033271307)) (node (lf 102816082649227) (lf 8855301925681393827856) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327672045651) (lf 119853210615860) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130791) (lf 860278799299035172) (lf 16712130791) (lf 16712130791))) (node (node (lf 1204243) (lf 83569326448664) (lf 801722104512135188) (lf 1204243)) (node (lf 7852171315) (lf 819738701508034584) (lf 7852171315) (lf 7852171315)) (node (lf 53332555767837) (lf 7896134310629814681664) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056863) (lf 105014769811498) (lf 1056863) (lf 1056863))) (node (node (lf 18143619751945) (lf 107214598144054) (lf 1098968476817063972) (lf 18143619751945)) (node (lf 138001260044443) (lf 9150404801462079504412) (lf 138001260044443) (lf 138001260044443)) (node (lf 15906676901) (lf 1135039055815114836) (lf 15906676901) (lf 15906676901)) (node (lf 3490065) (lf 111057050353734) (lf 3490065) (lf 3490065))) (node (node (lf 1319055) (lf 1135024766928781398) (lf 945857082321043512) (lf 1319055)) (node (lf 58829174317131) (lf 7600923345159537033262) (lf 58829174317131) (lf 58829174317131)) (node (lf 16040911055) (lf 738667311078342668) (lf 16040911055) (lf 16040911055)) (node (lf 3547567) (lf 738671705165299720) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 90117) (lf 3293509) (lf 990873288056143880) (lf 90117)) (node (lf 1564827) (lf 1135026965952036954) (lf 990893079265853496) (lf 1564827)) (node (lf 58829174300683) (lf 95663954690094) (lf 58829174300683) (lf 58829174300683)) (node (lf 62129856946281) (lf 765688908842614796) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5033517067) (lf 3424627) (lf 765688907030675468) (lf 5033517067)) (node (lf 8633913991695749628042) (lf 79171280273424) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327672045637) (lf 138546787385396) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577781975) (lf 1004400584444756004) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570224147) (lf 783715955829489692) (lf 7748461254658811691028) (lf 5570224147)) (node (lf 3825639445) (lf 837753098675372056) (lf 3825639445) (lf 3825639445)) (node (lf 51132995575837) (lf 963875879145603136) (lf 51132995575837) (lf 51132995575837)) (node (lf 974943) (lf 1098983323848310826) (lf 974943) (lf 974943))) (node (node (lf 10330428900450345598984) (lf 107214598307894) (lf 909817291662245924) (lf 10330428900450345598984)) (node (lf 9224227823600260169882) (lf 8855274910680699322396) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7986815079) (lf 1080981565830070358) (lf 7986815079) (lf 7986815079)) (node (lf 3277077) (lf 120959097602118) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335431) (lf 3359055) (lf 828760191729549320) (lf 1335431)) (node (lf 6509830161) (lf 684626313834856464) (lf 945866977925742660) (lf 6509830161)) (node (lf 59928551710733) (lf 100061195714612) (lf 59928551710733) (lf 59928551710733)) (node (lf 7852679219) (lf 990868890211549196) (lf 7852679219) (lf 7852679219))) (node (node (lf 5167521805) (lf 3391869) (lf 828739304229896204) (lf 5167521805)) (node (lf 11142328850567594852366) (lf 9298275985030361579536) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1108007568553951382) (lf 100062001201206) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17249018101) (lf 990882084351082532) (lf 17249018101) (lf 17249018101))) (node (node (lf 46730922074131) (lf 1116999920441557020) (lf 909808495569223700) (lf 46730922074131)) (node (lf 93696104730989123407855638) (lf 1116976278525280280) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778319) (lf 9298276011418640646208) (lf 778319) (lf 778319)) (node (lf 1958079) (lf 1062947375842844722) (lf 1958079) (lf 1958079))) (node (node (lf 6107127819) (lf 1135014320964337722) (lf 9002839861568947552294) (lf 6107127819)) (node (lf 8389140509) (lf 1116978477548535836) (lf 8389140509) (lf 8389140509)) (node (lf 7315742763) (lf 14966128703) (lf 7315742763) (lf 7315742763)) (node (lf 3195173) (lf 111057654333503) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630683653) (lf 3391835) (lf 111057654333448) (lf 4630683653)) (node (lf 1466531) (lf 9297861653864642740240) (lf 129749620686918) (lf 1466531)) (node (lf 1071978770998050958) (lf 105558753935412) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2007157) (lf 1004396185324437524) (lf 2007157) (lf 2007157))) (node (node (lf 3154239499) (lf 107212047810576) (lf 8117513225325939146764) (lf 3154239499)) (node (lf 1581201) (lf 7084333434206809341976) (lf 1581201) (lf 1581201)) (node (lf 121510733439179) (lf 7600923351756606799930) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846250203) (lf 91265841004582) (lf 16846250203) (lf 16846250203))) (node (node (lf 702645114753925252) (lf 1116999921649516590) (lf 8117315080136474017828) (lf 702645114753925252)) (node (lf 66524279136309) (lf 8855419023669752184856) (lf 66524279136309) (lf 66524279136309)) (node (lf 106994141370981130044981282) (lf 131948912312396) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018097) (lf 105015709335608) (lf 17249018097) (lf 17249018097))) (node (node (lf 6241361933) (lf 117660831105100) (lf 828755796904312874) (lf 6241361933)) (node (lf 11806492703664705568800) (lf 9150666010240467468316) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7584194661) (lf 101161445556232) (lf 7584194661) (lf 7584194661)) (node (lf 3440943) (lf 1062972121699680338) (lf 3440943) (lf 3440943)))) (node (node (node (lf 91269532598407) (lf 3228003) (lf 6125057699778824273932) (lf 91269532598407)) (node (lf 127005875364007) (lf 9150404794865009737744) (lf 9003074072938827055186) (lf 127005875364007)) (node (lf 102158438020456222141603906) (lf 113256140750900) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 136355885498596) (lf 1004418175557320724) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 10035172900632860393480) (lf 783709902542848024) (lf 6789149498030877360148) (lf 10035172900632860393480)) (node (lf 837769598262853778) (lf 83569326587928) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 53332555817037) (lf 1135009369001033786) (lf 53332555817037) (lf 53332555817037)) (node (lf 141304224719069) (lf 860288695306485802) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12282175639) (lf 119857706909748) (lf 828752495953510436) (lf 12282175639)) (node (lf 12953526425) (lf 9297942725255005323292) (lf 12953526425) (lf 12953526425)) (node (lf 7315726437) (lf 1117005965339394126) (lf 7315726437) (lf 7315726437)) (node (lf 3178761) (lf 122610311200836) (lf 3178761) (lf 3178761))) (node (node (lf 270351) (lf 119852807913507) (lf 1062947375842623538) (lf 270351)) (node (lf 97926681115943859833552900) (lf 819750794793762862) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7584211047) (lf 14966128648) (lf 7584211047) (lf 7584211047)) (node (lf 3522871) (lf 1099008059235991647) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 155655) (lf 3227975) (lf 765702099425329160) (lf 155655)) (node (lf 1826967) (lf 1117024662070427760) (lf 8117513249515194957880) (lf 1826967)) (node (lf 99740291233316286277107722) (lf 927837187193028654) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1657395039200723052) (lf 828739303625916428) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13624254603) (lf 3309941) (lf 765688909446594572) (lf 13624254603)) (node (lf 352269) (lf 9298086833846011674640) (lf 352269) (lf 352269)) (node (lf 12544308438262509879364) (lf 837769591886659638) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2039929) (lf 90166329376804) (lf 2039929) (lf 2039929))) (node (node (lf 82814444134824463330082835) (lf 878301993364799516) (lf 9002839851673342902292) (lf 82814444134824463330082835)) (node (lf 64325255864341) (lf 864774696439644184) (lf 64325255864341) (lf 64325255864341)) (node (lf 105181121531399715726983196) (lf 1116998268757901376) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 2105591) (lf 105015306387506) (lf 2105591) (lf 2105591))) (node (node (lf 12416393367) (lf 864793393975787578) (lf 9002956954059747770404) (lf 12416393367)) (node (lf 8389140539) (lf 7600923335263932383260) (lf 8389140539) (lf 8389140539)) (node (lf 16040911015) (lf 9298276025712291807322) (lf 16040911015) (lf 16040911015)) (node (lf 3424537) (lf 6980100166) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1335443) (lf 3539279) (lf 909828284765110280) (lf 1335443)) (node (lf 12953329821) (lf 8855121781696298680336) (lf 1098989367538040900) (lf 12953329821)) (node (lf 59929625468941) (lf 1080963973643681844) (lf 59929625468941) (lf 59929625468941)) (node (lf 7718199347) (lf 122604942589964) (lf 7718199347) (lf 7718199347))) (node (node (lf 86321394720901) (lf 3359103) (lf 945832893065232396) (lf 86321394720901)) (node (lf 11745452175) (lf 6862891440528599253016) (lf 11745452175) (lf 11745452175)) (node (lf 2039961) (lf 927841585239539766) (lf 2039961) (lf 2039961)) (node (lf 1153058410315284664) (lf 1062954526426628132) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 46730922074117) (lf 107214061076526) (lf 945837292588253204) (lf 46730922074117)) (node (lf 135802102669491) (lf 927825092565123096) (lf 135802102669491) (lf 135802102669491)) (node (lf 1585337444088922204) (lf 117653516222540) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 8658067569) (lf 101161445654584) (lf 8658067569) (lf 8658067569))) (node (node (lf 12550643867) (lf 107215269232704) (lf 1098969576328691750) (lf 12550643867)) (node (lf 1024029) (lf 8855364982673246896156) (lf 1024029) (lf 1024029)) (node (lf 16040960235) (lf 105013292728328) (lf 16040960235) (lf 16040960235)) (node (lf 3162407) (lf 1062960575552520266) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074183301) (lf 3244381) (lf 129749620686856) (lf 11074183301)) (node (lf 125355399856260) (lf 819734300642934800) (lf 9002956974950468698186) (lf 125355399856260)) (node (lf 1974417) (lf 1080969471201902644) (lf 1974417) (lf 1974417)) (node (lf 66528305913909) (lf 860288693830090772) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9731956875) (lf 878307490117713936) (lf 1062926485121990668) (lf 9731956875)) (node (lf 131954281660560) (lf 7895990173451506008088) (lf 131954281660560) (lf 131954281660560)) (node (lf 121510733373595) (lf 8855301948771138011194) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727732084829) (lf 1004413778718703654) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 85771907383428) (lf 107214597963828) (lf 765702101170208804) (lf 85771907383428)) (node (lf 35737953542169) (lf 1134990677303361560) (lf 35737953542169) (lf 35737953542169)) (node (lf 1876163) (lf 1135039055815114828) (lf 1876163) (lf 1876163)) (node (lf 3162371) (lf 1062972119954849848) (lf 3162371) (lf 3162371))) (node (node (lf 121506572230797) (lf 136352529055820) (lf 1098971775351947306) (lf 121506572230797)) (node (lf 1597507) (lf 837765192095268910) (lf 1597507) (lf 1597507)) (node (lf 8389501005) (lf 14965833736) (lf 8389501005) (lf 8389501005)) (node (lf 3162419) (lf 120953259155548) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1188959098322862084) (lf 3211625) (lf 738667309400621068) (lf 1188959098322862084)) (node (lf 1515687) (lf 9297996761853464100880) (lf 1515687) (lf 1515687)) (node (lf 102158438020456222074355730) (lf 119852807913524) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121147507) (lf 81370840555540) (lf 8121147507) (lf 8121147507))) (node (node (lf 1224996691971768328) (lf 878301993096364056) (lf 9002758786880050085908) (lf 1224996691971768328)) (node (lf 8929061901273685835922) (lf 6863008534118911098904) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725718605909) (lf 963875879145537600) (lf 68725718605909) (lf 68725718605909)) (node (lf 1153060609606975724) (lf 105014769532970) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12282159239) (lf 13087014964) (lf 9002839860469435924516) (lf 12282159239)) (node (lf 1116998273120780440) (lf 85767007666204) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 7852630117) (lf 117654187327572) (lf 7852630117) (lf 7852630117)) (node (lf 3293449) (lf 129755190755396) (lf 3293449) (lf 3293449))) (node (node (lf 188431) (lf 13087014996) (lf 9002956961756329164850) (lf 188431)) (node (lf 12027736550504854511682) (lf 9150404811357684154414) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7449731119) (lf 134153237331976) (lf 7449731119) (lf 7449731119)) (node (lf 3350935) (lf 765688905285599240) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162443) (lf 90164651393032) (lf 77978150488493595035746308)) (node (lf 2214830105) (lf 1135043458626453624) (lf 8707854095871248138296) (lf 2214830105)) (node (lf 1053955576127045770) (lf 1116988373153251374) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194349) (lf 122604942295052) (lf 16175194349) (lf 16175194349))) (node (node (lf 13624369291) (lf 3408249) (lf 801717704049704972) (lf 13624369291)) (node (lf 892965) (lf 1134986279256752144) (lf 892965) (lf 892965)) (node (lf 47834326425623) (lf 7600923349557583544374) (lf 47834326425623) (lf 47834326425623)) (node (lf 70926621024313) (lf 122606552924196) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 14161191059) (lf 878307490923020316) (lf 81370840334356) (lf 14161191059)) (node (lf 64324987297813) (lf 864774697781821464) (lf 64324987297813) (lf 64324987297813)) (node (lf 14832844956) (lf 9298122889031309770816) (lf 14832844956) (lf 14832844956)) (node (lf 2056439) (lf 122607492448306) (lf 2056439) (lf 2056439))) (node (node (lf 12416458905) (lf 927848738104918074) (lf 1098968476817358884) (lf 12416458905)) (node (lf 483357) (lf 8855301932278463594524) (lf 483357) (lf 483357)) (node (lf 66528037642341) (lf 122605479125012) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490077) (lf 129757338239046) (lf 3490077) (lf 3490077)))) (node (node (node (lf 872488965) (lf 3277139) (lf 1062950674377408520) (lf 872488965)) (node (lf 864779649611399312) (lf 702640710196887568) (lf 120953259130948) (lf 864779649611399312)) (node (lf 1695823) (lf 102259682132020) (lf 1695823) (lf 1695823)) (node (lf 16443662547) (lf 1062972117002059788) (lf 16443662547) (lf 16443662547))) (node (node (lf 85771571798154) (lf 3473791) (lf 1098955282677530636) (lf 85771571798154)) (node (lf 131403384971431) (lf 8043483061248158040088) (lf 131403384971431) (lf 131403384971431)) (node (lf 67626206978123) (lf 1116992771199762486) (lf 67626206978123) (lf 67626206978123)) (node (lf 8255332411) (lf 1098968476817285156) (lf 8255332411) (lf 8255332411))) (node (node (lf 83417800140907063963435012) (lf 878307492130979886) (lf 8707854076080038838292) (lf 83417800140907063963435012)) (node (lf 7010591510958326464662) (lf 83569326850072) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1585337444088922144) (lf 136347495596108) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 8658034785) (lf 122607895101496) (lf 8658034785) (lf 8658034785))) (node (node (lf 12550627467) (lf 107215269396544) (lf 9002956955159259398182) (lf 12550627467)) (node (lf 516155) (lf 1080949679992766492) (lf 516155) (lf 516155)) (node (lf 16040943819) (lf 90166329114632) (lf 16040943819) (lf 16040943819)) (node (lf 3326247) (lf 1098989367538212938) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1543577607) (lf 3408225) (lf 6789068428839538032652) (lf 1543577607)) (node (lf 10847144907794593103878) (lf 927820693310439440) (lf 1062960569982451786) (lf 10847144907794593103878)) (node (lf 63227757764691) (lf 117653516156980) (lf 63227757764691) (lf 63227757764691)) (node (lf 112434528969722038816768052) (lf 122605479165972) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 13892706443) (lf 981891930814890000) (lf 6567779561946705330196) (lf 13892706443)) (node (lf 32439150206995) (lf 9297942723055982067736) (lf 32439150206995) (lf 32439150206995)) (node (lf 138003407790235) (lf 102261024456762) (lf 138003407790235) (lf 138003407790235)) (node (lf 8389566573) (lf 105014501376038) (lf 8389566573) (lf 8389566573))) (node (node (lf 1677910023) (lf 105564055535668) (lf 765702103586127908) (lf 1677910023)) (node (lf 11511056563710617616408) (lf 783712100559470620) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1892547) (lf 113256140800078) (lf 1892547) (lf 1892547)) (node (lf 3252619) (lf 14965850180) (lf 3252619) (lf 3252619))) (node (node (lf 121506572181645) (lf 113262784577614) (lf 8707809052178392956970) (lf 121506572181645)) (node (lf 680003) (lf 95663149187118) (lf 680003) (lf 680003)) (node (lf 1135039063399416036) (lf 111063492804616) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3309875) (lf 1099000919389798492) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1138699) (lf 3285391) (lf 738667311682322444) (lf 1138699)) (node (lf 3959808043) (lf 7896071233846752313360) (lf 3959808043) (lf 3959808043)) (node (lf 1089990970752647314) (lf 138546787287092) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7986798647) (lf 1062972117538930708) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805715085) (lf 107212584878104) (lf 6789203541226405904404) (lf 10805715085)) (node (lf 64325255864371) (lf 819738700702728216) (lf 64325255864371) (lf 64325255864371)) (node (lf 68725718605853) (lf 1116998268757835840) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153060609204256988) (lf 1004418177033715754) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1253401) (lf 138551552344116) (lf 990882084149559332) (lf 1253401)) (node (lf 102816351084699) (lf 1116978477548339228) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852564517) (lf 131948912312404) (lf 7852564517) (lf 7852564517)) (node (lf 3375377) (lf 134148203995204) (lf 3375377) (lf 3375377))) (node (node (lf 86441664369572614215221262) (lf 981902379597906006) (lf 9003074055346641010738) (lf 86441664369572614215221262)) (node (lf 98531217821735768159698950) (lf 837765194645454894) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175194287) (lf 666609717040283660) (lf 16175194287) (lf 16175194287)) (node (lf 3473729) (lf 990868890009567240) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335429) (lf 3293515) (lf 828753594659684360) (lf 1335429)) (node (lf 2214797329) (lf 6715299469142098378768) (lf 9003074058645175894072) (lf 2214797329)) (node (lf 59928551710789) (lf 9298276001523035996206) (lf 59928551710789) (lf 59928551710789)) (node (lf 1974509) (lf 1004413776973873164) (lf 1974509) (lf 1974509))) (node (node (lf 42332338626571) (lf 3539321) (lf 828739301813977100) (lf 42332338626571)) (node (lf 1433647) (lf 1080943082923098128) (lf 1433647) (lf 1433647)) (node (lf 16577650899) (lf 9150449851752004452406) (lf 16577650899) (lf 16577650899)) (node (lf 13872528070710125199416) (lf 945860936114782244) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 14161240211) (lf 963877533110681628) (lf 1062930883168223252) (lf 14161240211)) (node (lf 31339772698647) (lf 83568521478168) (lf 31339772698647) (lf 31339772698647)) (node (lf 1826911) (lf 1116998268757999680) (lf 1826911) (lf 1826911)) (node (lf 2023663) (lf 105015306682418) (lf 2023663) (lf 2023663))) (node (node (lf 1946378251) (lf 1080971125435793466) (lf 8707628905994274553894) (lf 1946378251)) (node (lf 4362510365) (lf 963856087936237596) (lf 4362510365) (lf 4362510365)) (node (lf 1621361844068098150) (lf 14965850175) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3473695) (lf 945866978798223434) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1409392645) (lf 3424599) (lf 120952453627912) (lf 1409392645)) (node (lf 417827) (lf 7600761199080276983824) (lf 134148204068932) (lf 417827)) (node (lf 12322920488879339913230) (lf 1116994970222805044) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846315731) (lf 860277698713649172) (lf 16846315731) (lf 16846315731))) (node (node (lf 1140973579) (lf 878285499884830736) (lf 8117477196528920117260) (lf 1140973579)) (node (lf 1433745) (lf 9297861658262689251352) (lf 1433745) (lf 1433745)) (node (lf 67626072694811) (lf 9150666024534118629430) (lf 67626072694811) (lf 67626072694811)) (node (lf 16980599019) (lf 1004400584578973734) (lf 16980599019) (lf 16980599019))) (node (node (lf 83418980840616371454885892) (lf 963877534318641198) (lf 9003074038853966594068) (lf 83418980840616371454885892)) (node (lf 9076653868811560468630) (lf 963853889584152600) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942183) (lf 1080981565829988428) (lf 942183) (lf 942183)) (node (lf 8657838145) (lf 1004418177973239864) (lf 8657838145) (lf 8657838145))) (node (node (lf 51129505521677) (lf 1135014321366990912) (lf 9002812842170206535722) (lf 51129505521677)) (node (lf 1564859) (lf 9298140883638609985564) (lf 1564859) (lf 1564859)) (node (lf 15772246187) (lf 122606955347976) (lf 15772246187) (lf 15772246187)) (node (lf 3309867) (lf 115455701016658) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4764917767) (lf 3514795) (lf 8117234002149041668108) (lf 4764917767)) (node (lf 15503581351) (lf 1116971880478572560) (lf 8707854110164899299410) (lf 15503581351)) (node (lf 63227623530515) (lf 136347495530548) (lf 63227623530515) (lf 63227623530515)) (node (lf 139104933028069) (lf 909808494965243924) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 7600842263877932630150) (lf 1134996725959720976) (lf 8117306064141126238228) (lf 7600842263877932630150)) (node (lf 92487031301390908245950482) (lf 83567984410648) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9224371956933029609626) (lf 1116994970223018042) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067245805) (lf 1098983323579875366) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 5838659603) (lf 113262784528436) (lf 801730898189238308) (lf 5838659603)) (node (lf 106115288719513) (lf 7600842270470639566876) (lf 106115288719513) (lf 106115288719513)) (node (lf 1990851) (lf 963883576398102606) (lf 1990851) (lf 1990851)) (node (lf 3326211) (lf 115461539381316) (lf 3326211) (lf 3326211))) (node (node (lf 990879889489084556) (lf 113262784675918) (lf 9002839868166017318962) (lf 990879889489084556)) (node (lf 11953940565911115702338) (lf 1116988373152989230) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 138554371817700) (lf 120952655151112) (lf 138554371817700) (lf 138554371817700)) (node (lf 3522869) (lf 134153237332072) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2885804043) (lf 3457393) (lf 747674508521160716) (lf 2885804043)) (node (lf 837765199679471754) (lf 9150449830861283524624) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 51132995624981) (lf 1080983764853276724) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130775) (lf 1004393987374891044) (lf 16712130775) (lf 16712130775))) (node (node (lf 1543675923) (lf 83569326710808) (lf 9002812830075578630164) (lf 1543675923)) (node (lf 29140480991253) (lf 8855256894083166552088) (lf 29140480991253) (lf 29140480991253)) (node (lf 68725987057741) (lf 927847082797678656) (lf 68725987057741) (lf 68725987057741)) (node (lf 1007735) (lf 122606955855914) (lf 1007735) (lf 1007735))) (node (node (lf 31337759285257) (lf 927848737836482614) (lf 990882084149575716) (lf 31337759285257)) (node (lf 855786745484361882) (lf 7084387479601361141788) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16443547813) (lf 1135043453861691476) (lf 16443547813) (lf 16443547813)) (node (lf 3522833) (lf 122609103093830) (lf 3522833) (lf 3522833))) (node (node (lf 1564833) (lf 119859854442586) (lf 990893079265837112) (lf 1564833)) (node (lf 43435877294091) (lf 864786791604420654) (lf 43435877294091) (lf 43435877294091)) (node (lf 16040911023) (lf 1004392886252634124) (lf 16040911023) (lf 16040911023)) (node (lf 3178821) (lf 801722100888010760) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 155653) (lf 3342661) (lf 1062930883167813640) (lf 155653)) (node (lf 1826971) (lf 131954482479200) (lf 8117477220718175928376) (lf 1826971)) (node (lf 99740291233317385855918146) (lf 1116988373153185838) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 70926084186217) (lf 801717705861644300) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9597722763) (lf 3178869) (lf 765688907164893196) (lf 9597722763)) (node (lf 352293) (lf 1116971880478769168) (lf 352293) (lf 352293)) (node (lf 51132995510293) (lf 1117024657037197364) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577781943) (lf 860288694903832612) (lf 16577781943) (lf 16577781943))) (node (node (lf 3422773267) (lf 878297595318222876) (lf 8117396136133673811988) (lf 3422773267)) (node (lf 7852204085) (lf 837753099212242968) (lf 7852204085) (lf 7852204085)) (node (lf 68725718556701) (lf 981890277923520576) (lf 68725718556701) (lf 68725718556701)) (node (lf 909407) (lf 1099000916034355242) (lf 909407) (lf 909407))) (node (node (lf 10330428900450345582600) (lf 1080971125167358006) (lf 8707773020082839044132) (lf 10330428900450345582600)) (node (lf 4362559541) (lf 9150422815860589019164) (lf 4362559541) (lf 4362559541)) (node (lf 7047274567) (lf 1135024762163822678) (lf 7047274567) (lf 7047274567)) (node (lf 3293461) (lf 120952655151174) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597575) (lf 3408207) (lf 97861098684424) (lf 1597575)) (node (lf 6510092321) (lf 7895891089861657165840) (lf 990902974870536260) (lf 6510092321)) (node (lf 59929625468997) (lf 963870381587218484) (lf 59929625468997) (lf 59929625468997)) (node (lf 7986896947) (lf 1004423672578670604) (lf 7986896947) (lf 7986896947))) (node (node (lf 5167620109) (lf 3416479) (lf 8707691942095406694412) (lf 5167620109)) (node (lf 11142328850567594819598) (lf 6420169582758764707864) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 2040023) (lf 1080963973643862070) (lf 2040023) (lf 2040023)) (node (lf 141303956283577) (lf 1004423674189283364) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 46731190509587) (lf 1134996726765027356) (lf 8707773011286746021908) (lf 46731190509587)) (node (lf 93696104730989123407757334) (lf 1134990677303197720) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827035) (lf 113255335444556) (lf 1827035) (lf 1827035)) (node (lf 9445859000902036996286) (lf 1062972119552196658) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 6107389979) (lf 105558217064483) (lf 91264163282982) (lf 6107389979)) (node (lf 434205) (lf 1134992876326453276) (lf 434205) (lf 434205)) (node (lf 7449960523) (lf 105012755791880) (lf 7449960523) (lf 7449960523)) (node (lf 3260709) (lf 111063493050442) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630814725) (lf 3473755) (lf 1062960569982205960) (lf 4630814725)) (node (lf 1351717) (lf 783705503489703952) (lf 8117513259410799607882) (lf 1351717)) (node (lf 1974479) (lf 963875879145439284) (lf 1974479) (lf 1974479)) (node (lf 68727329415253) (lf 860285395295158292) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 5301723147) (lf 878301992559493136) (lf 9002956940865608237068) (lf 5301723147)) (node (lf 1974465) (lf 783709903146827800) (lf 1974465) (lf 1974465)) (node (lf 138003542139091) (lf 864793388674187322) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846250171) (lf 122606687125542) (lf 16846250171) (lf 16846250171))) (node (node (lf 702645114753925252) (lf 1135002774548742190) (lf 747687705076613156) (lf 702645114753925252)) (node (lf 35737953558553) (lf 9298140881439586730008) (lf 35737953558553) (lf 35737953558553)) (node (lf 1892581) (lf 136347495694412) (lf 1892581) (lf 1892581)) (node (lf 17249018049) (lf 101162049855544) (lf 17249018049) (lf 17249018049))) (node (node (lf 85837127537679366701088780) (lf 119859854393420) (lf 8707691958588081111082) (lf 85837127537679366701088780)) (node (lf 12953526433) (lf 9298239962830412316700) (lf 12953526433) (lf 12953526433)) (node (lf 68727060930637) (lf 122607894986760) (lf 68727060930637) (lf 68727060930637)) (node (lf 3457327) (lf 1098993770618060882) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13745036271623) (lf 3309923) (lf 6272631652368769122316) (lf 13745036271623)) (node (lf 8486322024707295297670) (lf 9297978747454954586128) (lf 1062970465587101788) (lf 8486322024707295297670)) (node (lf 102157552558725185994768402) (lf 1117005965339246644) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 138554908754148) (lf 990873288258060308) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1224988445433233416) (lf 878297595049787416) (lf 747678906567671828) (lf 1224988445433233416)) (node (lf 1089973376620322978) (lf 1080947480969248792) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 68725987057755) (lf 9298239979323086733370) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224653533) (lf 105014769516586) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14429659287) (lf 119859854393396) (lf 8117396144929766834212) (lf 14429659287)) (node (lf 16711688377) (lf 819740897712701468) (lf 16711688377) (lf 16711688377)) (node (lf 7852597349) (lf 1135020364117311566) (lf 7852597349) (lf 7852597349)) (node (lf 3211529) (lf 12818645060) (lf 3211529) (lf 3211529))) (node (node (lf 778273) (lf 119859854393428) (lf 1098976173398458418) (lf 778273)) (node (lf 56630687948871) (lf 7600878309163263246382) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584211023) (lf 129755190755336) (lf 7584211023) (lf 7584211023)) (node (lf 3211577) (lf 1099008066416705644) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 286727) (lf 3260743) (lf 801730896981164040) (lf 286727)) (node (lf 1564815) (lf 1135039058432458864) (lf 8707809059874974351416) (lf 1564815)) (node (lf 99740291233317385788735498) (lf 9150512897748741242926) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1657395039200723048) (lf 1004403881369075724) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 11476787339) (lf 3342709) (lf 8707628891700623392780) (lf 11476787339)) (node (lf 892971) (lf 79171280338960) (lf 892971) (lf 892971)) (node (lf 12544308438262509879316) (lf 837769592691966006) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 66528440393833) (lf 122606552907812) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10134659219) (lf 837759151358033948) (lf 909808493555908628) (lf 10134659219)) (node (lf 3557072917) (lf 7600923333064909127704) (lf 3557072917) (lf 3557072917)) (node (lf 105181121517887267174711324) (lf 1135012667535818816) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 2105583) (lf 97862910771250) (lf 2105583) (lf 2105583))) (node (node (lf 101715631349909) (lf 878307492936286266) (lf 8707854084876131860516) (lf 101715631349909)) (node (lf 483381) (lf 864776895999770652) (lf 483381) (lf 483381)) (node (lf 16577781927) (lf 1117024657037197408) (lf 16577781927) (lf 16577781927)) (node (lf 3473689) (lf 14966128710) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1597587) (lf 3162451) (lf 945857082320945160) (lf 1597587)) (node (lf 10805780625) (lf 9150269686876188377104) (lf 990907372917112900) (lf 10805780625)) (node (lf 12249124496039062568972) (lf 1116992771199516724) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 111830139851395719213236274) (lf 1062926485121654796) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 702640716170477700) (lf 3383707) (lf 990868890010025996) (lf 702640716170477700)) (node (lf 16040452267) (lf 7084252369413516525592) (lf 16040452267) (lf 16040452267)) (node (lf 16644751512) (lf 9150512902146787754038) (lf 16644751512) (lf 16644751512)) (node (lf 2056315) (lf 1062939679261450276) (lf 2056315) (lf 2056315))) (node (node (lf 46732801155093) (lf 878301994572759086) (lf 8707809040083765051412) (lf 46732801155093)) (node (lf 100617327796375) (lf 9150512885654113337368) (lf 100617327796375) (lf 100617327796375)) (node (lf 1585320401457348640) (lf 119852807913548) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 8658067553) (lf 122607895085112) (lf 8658067553) (lf 8658067553))) (node (node (lf 14698127515) (lf 927848738507571264) (lf 1062940778772873254) (lf 14698127515)) (node (lf 11658900736126495391772) (lf 963856087936303132) (lf 11658900736126495391772) (lf 11658900736126495391772)) (node (lf 16846266603) (lf 81370235961352) (lf 16846266603) (lf 16846266603)) (node (lf 3211559) (lf 1062960569982378058) (lf 3211559) (lf 3211559)))) (node (node (node (lf 90169886736517) (lf 3277149) (lf 6051198665889813790732) (lf 90169886736517)) (node (lf 1368103) (lf 837748699420852240) (lf 990902975675990090) (lf 1368103)) (node (lf 16107815056) (lf 1116998268757737524) (lf 16107815056) (lf 16107815056)) (node (lf 68727329169461) (lf 1004403881905946644) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9731956871) (lf 107212048007184) (lf 1098955282677825548) (lf 9731956871)) (node (lf 1466419) (lf 8043564126041450856472) (lf 1466419) (lf 1466419)) (node (lf 138003407855819) (lf 9150449853951027707962) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615733) (lf 945860936248999974) (lf 8389615733) (lf 8389615733))) (node (node (lf 85772108734596) (lf 102265520603188) (lf 765702101304426532) (lf 85772108734596)) (node (lf 66524816023605) (lf 9150666008041444212760) (lf 66524816023605) (lf 66524816023605)) (node (lf 1876131) (lf 1135043453861691468) (lf 1876131) (lf 1876131)) (node (lf 3187075) (lf 1099000916973879352) (lf 3187075) (lf 3187075))) (node (node (lf 88521223348365) (lf 138546787221539) (lf 1062942977796128810) (lf 88521223348365)) (node (lf 565315) (lf 864786790262145070) (lf 565315) (lf 565315)) (node (lf 110016824881924623630630988) (lf 12818366472) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3195187) (lf 122610311299164) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1188963496369373188) (lf 3309929) (lf 7453223273088327909388) (lf 1188963496369373188)) (node (lf 1515685) (lf 864770298393133072) (lf 1515685) (lf 1515685)) (node (lf 1089990970954113218) (lf 6443139124) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8121147495) (lf 122605479460884) (lf 8121147495) (lf 8121147495))) (node (node (lf 9731956877) (lf 837753097467224088) (lf 6789167512429386874900) (lf 9731956877)) (node (lf 3825639475) (lf 7084369463003828371480) (lf 3825639475) (lf 3825639475)) (node (lf 51133398294557) (lf 981890277923455040) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153060609606975708) (lf 122606955577386) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14429642887) (lf 131952334995508) (lf 90164651655204) (lf 14429642887)) (node (lf 3959840811) (lf 85767544537116) (lf 3959840811) (lf 3959840811)) (node (lf 7315693637) (lf 1135024762163740756) (lf 7315693637) (lf 7315693637)) (node (lf 3326217) (lf 129749620613188) (lf 3326217) (lf 3326217))) (node (node (lf 516119) (lf 131954482479188) (lf 9003001997752602951730) (lf 516119)) (node (lf 12027664488512300269574) (lf 9297978763947629002798) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175194347) (lf 134148203995144) (lf 16175194347) (lf 16175194347)) (node (lf 3375425) (lf 828739301008310280) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1106053) (lf 3195211) (lf 90166933094408) (lf 1106053)) (node (lf 2214830097) (lf 5756068777307456864272) (lf 9003002001051137835064) (lf 2214830097)) (node (lf 1053962173196812426) (lf 1135002771931168814) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1974511) (lf 76972189859852) (lf 1974511) (lf 1974511))) (node (node (lf 13624500363) (lf 3424633) (lf 7453286323483111211020) (lf 13624500363)) (node (lf 7315169293) (lf 8043744265628499492880) (lf 7315169293) (lf 7315169293)) (node (lf 12618104422856248672326) (lf 864791189650931766) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 13872528070710259515496) (lf 909832139095752740) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 12013723795) (lf 107212853313564) (lf 1062930883168206868) (lf 12013723795)) (node (lf 93091568007182266614972436) (lf 8855301930079440338968) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 138553297944732) (lf 981890278326222912) (lf 138553297944732) (lf 138553297944732)) (node (lf 2056431) (lf 909824987639660594) (lf 2056431) (lf 2056431))) (node (node (lf 828750302635278484) (lf 107214866645050) (lf 9003074047650059616292) (lf 828750302635278484)) (node (lf 1024059) (lf 9150449837458353291292) (lf 1024059) (lf 1024059)) (node (lf 13282196226605860044900) (lf 122606552866852) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3359007) (lf 134153237332038) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409359877) (lf 3424597) (lf 1098979471933243400) (lf 1409359877)) (node (lf 303139) (lf 6862891436130552741904) (lf 1062970465587003460) (lf 303139)) (node (lf 61028197556295) (lf 102260219002932) (lf 61028197556295) (lf 61028197556295)) (node (lf 16443662515) (lf 1098983321835044876) (lf 16443662515) (lf 16443662515))) (node (node (lf 85771370446980) (lf 3506559) (lf 1062926485121712140) (lf 85771370446980)) (node (lf 131403384971407) (lf 702645111196188696) (lf 131403384971407) (lf 131403384971407)) (node (lf 51133398212635) (lf 981884780768084022) (lf 51133398212635) (lf 51133398212635)) (node (lf 8255266907) (lf 1099000915631702052) (lf 8255266907) (lf 8255266907))) (node (node (lf 83418980732527781374738436) (lf 107214061273134) (lf 9003001981259928535060) (lf 83418980732527781374738436)) (node (lf 9076653869361651925158) (lf 1080947480969510936) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 843877) (lf 138546787287116) (lf 843877) (lf 843877)) (node (lf 8658034753) (lf 909832140437930040) (lf 8658034753) (lf 8658034753))) (node (node (lf 14698111115) (lf 1080969474624847936) (lf 8707854085975643488294) (lf 14698111115)) (node (lf 516151) (lf 1134992876326518812) (lf 516151) (lf 516151)) (node (lf 16040943787) (lf 122606552645640) (lf 16040943787) (lf 16040943787)) (node (lf 3162411) (lf 1099000918181838922) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2617319431) (lf 3440993) (lf 666609715228344332) (lf 2617319431)) (node (lf 10847144912192639614982) (lf 79170474770448) (lf 1098989367538286666) (lf 10847144912192639614982)) (node (lf 47834460741651) (lf 119852807847988) (lf 47834460741651) (lf 47834460741651)) (node (lf 112434676543674628493180980) (lf 105013293137940) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 11745222791) (lf 107212048171024) (lf 6789140490831622602772) (lf 11745222791)) (node (lf 63225878437907) (lf 819738698689445912) (lf 63225878437907) (lf 63225878437907)) (node (lf 9224371956933029675210) (lf 1135009369000869946) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389566557) (lf 122606687420454) (lf 8389566557) (lf 8389566557))) (node (node (lf 3691192343) (lf 105557613084724) (lf 8707628904894762926116) (lf 3691192343)) (node (lf 11511308765289750364184) (lf 6862972507520915324956) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1990891) (lf 1080977167783460942) (lf 1990891) (lf 1990891)) (node (lf 3285391) (lf 111063492804676) (lf 3285391) (lf 3285391))) (node (node (lf 720662262378037388) (lf 963883583041880142) (lf 8707854088174666743850) (lf 720662262378037388)) (node (lf 1663171) (lf 981880382318608430) (lf 1663171) (lf 1663171)) (node (lf 1135039063399416036) (lf 122609103093768) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3326259) (lf 129755190755432) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1812045835) (lf 3375473) (lf 8707601870102859120652) (lf 1812045835)) (node (lf 3154468875) (lf 8043645186436697161744) (lf 3154468875) (lf 3154468875)) (node (lf 8929206034056095482002) (lf 981902372551442484) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986667575) (lf 1098983322371915796) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187981) (lf 927848735823216664) (lf 801722102096216084) (lf 1187981)) (node (lf 3557187621) (lf 7896026202248525037592) (lf 3557187621) (lf 3557187621)) (node (lf 53332555767885) (lf 1135012667535753280) (lf 53332555767885) (lf 53332555767885)) (node (lf 1056891) (lf 990896932791222314) (lf 1056891) (lf 1056891))) (node (node (lf 13745439023113) (lf 837769590745808950) (lf 90166933356580) (lf 13745439023113)) (node (lf 138001260109995) (lf 1134992876326256668) (lf 138001260109995) (lf 138001260109995)) (node (lf 6778560549) (lf 138546787385428) (lf 6778560549) (lf 6778560549)) (node (lf 3440913) (lf 134155384815684) (lf 3440913) (lf 3440913))) (node (node (lf 1319067) (lf 117660831187030) (lf 101159767932984) (lf 1319067)) (node (lf 1663051) (lf 9297996778346138517550) (lf 1663051) (lf 1663051)) (node (lf 16040943823) (lf 1004384090159480844) (lf 16040943823) (lf 16040943823)) (node (lf 3506497) (lf 1062926485121237000) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597573) (lf 3342667) (lf 1062940778772611080) (lf 1597573)) (node (lf 4362346521) (lf 6862873421732043227152) (lf 111055641034820) (lf 4362346521)) (node (lf 42336231399437) (lf 837769590141796404) (lf 42336231399437) (lf 42336231399437)) (node (lf 2105585) (lf 945860934504169484) (lf 2105585) (lf 2105585))) (node (node (lf 42332338626565) (lf 3187075) (lf 7453313345080875483148) (lf 42332338626565)) (node (lf 25841409253391) (lf 1134986279256850448) (lf 25841409253391) (lf 25841409253391)) (node (lf 14430134423) (lf 9298023804341949300790) (lf 14430134423) (lf 14430134423)) (node (lf 16712130805) (lf 945846088077295652) (lf 16712130805) (lf 16712130805))) (node (node (lf 14161436819) (lf 981891931620196380) (lf 1098959680724058132) (lf 14161436819)) (node (lf 30239992635415) (lf 981868287690899480) (lf 30239992635415) (lf 30239992635415)) (node (lf 794719) (lf 1135012667535917120) (lf 794719) (lf 794719)) (node (lf 2023647) (lf 97863514972210) (lf 2023647) (lf 2023647))) (node (node (lf 3959660571) (lf 1116994973108994106) (lf 9002812839971183280166) (lf 3959660571)) (node (lf 8389140533) (lf 981870486714155036) (lf 8389140533) (lf 8389140533)) (node (lf 1621361844068098148) (lf 122609103093823) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3490079) (lf 1004418179181199434) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483134469) (lf 3490135) (lf 129749620391944) (lf 2483134469)) (node (lf 1351843) (lf 702640712344371216) (lf 1099008059235991620) (lf 1351843)) (node (lf 16040714443) (lf 1135009369000722484) (lf 16040714443) (lf 16040714443)) (node (lf 16846315699) (lf 1004392886789505044) (lf 16846315699) (lf 16846315699))) (node (node (lf 1140973575) (lf 878287698908119056) (lf 909804097522712588) (lf 1140973575)) (node (lf 1974447) (lf 783709901536215064) (lf 1974447) (lf 1974447)) (node (lf 104576584825608357357961290) (lf 9298239977124063477814) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16980599003) (lf 860288695038050342) (lf 16980599003) (lf 16980599003))) (node (node (lf 83418980840616371656237060) (lf 981891932828155950) (lf 6272640672762163413028) (lf 83418980840616371656237060)) (node (lf 1515577) (lf 8855401009271242670104) (lf 1515577) (lf 1515577)) (node (lf 843843) (lf 1117010363385823308) (lf 843843) (lf 843843)) (node (lf 17249050873) (lf 990896933730746424) (lf 17249050873) (lf 17249050873))) (node (node (lf 1946329101) (lf 113262784528460) (lf 828755794488393770) (lf 1946329101)) (node (lf 1564855) (lf 1080949679992864796) (lf 1564855) (lf 1564855)) (node (lf 9224444023324234301610) (lf 97862910623752) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3326251) (lf 122609640210514) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4765048839) (lf 3539297) (lf 666609717644263436) (lf 4765048839)) (node (lf 12282290311) (lf 1134986279256490000) (lf 9003002015344788996178) (lf 12282290311)) (node (lf 63228026216531) (lf 138546787221556) (lf 63228026216531) (lf 63228026216531)) (node (lf 1135043461982863588) (lf 1004413777510744084) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1187857) (lf 1135014318145765392) (lf 738671709728833556) (lf 1187857)) (node (lf 92487031319405306755432466) (lf 83568521281560) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9224371956382669815962) (lf 981886979791339578) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067245789) (lf 1099000915765919782) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 5838921751) (lf 13086916660) (lf 8117369123332002562084) (lf 5838921751)) (node (lf 136902151184567) (lf 783712102706954268) (lf 136902151184567) (lf 136902151184567)) (node (lf 1990819) (lf 8855401038958056620110) (lf 1990819) (lf 1990819)) (node (lf 3350935) (lf 115455096930372) (lf 3350935) (lf 3350935))) (node (node (lf 990878240020267148) (lf 1080977173353726030) (lf 97861233049650) (lf 990878240020267148)) (node (lf 11953868503918561476612) (lf 1135002771930906670) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 138554573168868) (lf 122610311200776) (lf 138554573168868) (lf 138554573168868)) (node (lf 3359031) (lf 134148204068959) (lf 3359031) (lf 3359031)))) (node (node (node (lf 5033287691) (lf 3482023) (lf 8707610877302113878028) (lf 5033287691)) (node (lf 1053944579064422562) (lf 9298023783451228373008) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 64327135158341) (lf 1117012562409111604) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130743) (lf 860280998322323492) (lf 16712130743) (lf 16712130743))) (node (node (lf 1812111379) (lf 107212585041944) (lf 828743699860488212) (lf 1812111379)) (node (lf 64324987412517) (lf 9150404799263056248856) (lf 64324987412517) (lf 64324987412517)) (node (lf 53332555702301) (lf 8855365002464456196160) (lf 53332555702301) (lf 53332555702301)) (node (lf 1007727) (lf 1062954526829281322) (lf 1007727) (lf 1007727))) (node (node (lf 31338296188937) (lf 107214598209590) (lf 90166933372964) (lf 31338296188937)) (node (lf 1126004372998078634) (lf 837755297698627612) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 134156258156708) (lf 981902372954128470) (lf 134156258156708) (lf 134156258156708)) (node (lf 3522835) (lf 115461539381318) (lf 3522835) (lf 3522835))) (node (node (lf 1826977) (lf 1080983770423492698) (lf 101162049634360) (lf 1826977)) (node (lf 58829979623499) (lf 864786792409727022) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040714415) (lf 747674510333100044) (lf 16040714415) (lf 16040714415)) (node (lf 3195205) (lf 828743699054886920) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 286725) (lf 3162439) (lf 1098959680723648520) (lf 286725)) (node (lf 1237135) (lf 136352529055840) (lf 909828286778523704) (lf 1237135)) (node (lf 99739700883462732043010058) (lf 7896134300734210031662) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13577380161132323242088) (lf 1004400582834143244) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10403029131) (lf 3195253) (lf 7748398199865981878284) (lf 10403029131)) (node (lf 2885984269) (lf 7896134284241535614992) (lf 2885984269) (lf 2885984269)) (node (lf 64327672045589) (lf 1135039055815114804) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577650871) (lf 1004403882979688484) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570256915) (lf 89620667072540) (lf 828743702276407316) (lf 5570256915)) (node (lf 31339638464533) (lf 837753100017549336) (lf 31339638464533) (lf 31339638464533)) (node (lf 68725718491165) (lf 105559559405632) (lf 68725718491165) (lf 68725718491165)) (node (lf 115457138689183988937637950) (lf 860288695843356722) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 101715094462613) (lf 1135007172595253302) (lf 8117513238520078680100) (lf 101715094462613)) (node (lf 532539) (lf 9297996768450533867548) (lf 532539) (lf 532539)) (node (lf 7047274535) (lf 1080983764853325914) (lf 7047274535) (lf 7047274535)) (node (lf 3326229) (lf 122610311200838) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1204363) (lf 3457359) (lf 1098976173398310920) (lf 1204363)) (node (lf 10805813401) (lf 8043465042451602014224) (lf 111057654333508) (lf 10805813401)) (node (lf 51132458639373) (lf 981884780365135924) (lf 51132458639373) (lf 51132458639373)) (node (lf 8255332435) (lf 105012756545548) (lf 8255332435) (lf 8255332435))) (node (node (lf 81000833945388945089052676) (lf 3441021) (lf 9002839847275296391180) (lf 81000833945388945089052676)) (node (lf 91277957943849737030778894) (lf 702645108243398680) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1761433) (lf 1116992771199696950) (lf 1761433) (lf 1761433)) (node (lf 16712114361) (lf 105014367158308) (lf 16712114361) (lf 16712114361))) (node (node (lf 29139004497941) (lf 1135014318951071772) (lf 9002920916466635718676) (lf 29139004497941)) (node (lf 101717107957927) (lf 927825091759816728) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827031) (lf 963883575726948428) (lf 1827031) (lf 1827031)) (node (lf 2105473) (lf 1099000916571226162) (lf 2105473) (lf 2105473))) (node (node (lf 10537361555) (lf 105564055633984) (lf 945847186716393510) (lf 10537361555)) (node (lf 1024053) (lf 7896134290838605381660) (lf 1024053) (lf 1024053)) (node (lf 8255266891) (lf 76972189384712) (lf 8255266891) (lf 8255266891)) (node (lf 3309861) (lf 111057654505546) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000375941) (lf 3490139) (lf 1098993765584617480) (lf 10000375941)) (node (lf 10773348927598900822020) (lf 7084333429808762830864) (lf 945866979402203210) (lf 10773348927598900822020)) (node (lf 1695889) (lf 981890277923356724) (lf 1695889) (lf 1695889)) (node (lf 68727597867093) (lf 1004400583371014164) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5301723143) (lf 837759150552727568) (lf 8707854071681992327180) (lf 5301723143)) (node (lf 1974417) (lf 7600842268271616311320) (lf 1974417) (lf 1974417)) (node (lf 121510733439131) (lf 8043645209526441345082) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846119099) (lf 105014501097510) (lf 16846119099) (lf 16846119099))) (node (node (lf 85772108734610) (lf 1135014320159031342) (lf 8707610890496253411364) (lf 85772108734610)) (node (lf 66524816023607) (lf 1080947480969609240) (lf 66524816023607) (lf 66524816023607)) (node (lf 1925349) (lf 138546787385420) (lf 1925349) (lf 1925349)) (node (lf 17248952513) (lf 122607895380024) (lf 17248952513) (lf 17248952513))) (node (node (lf 86322065875085) (lf 13087014988) (lf 93465468239914) (lf 86322065875085)) (node (lf 17248559289) (lf 9298275991627431346204) (lf 17248559289) (lf 17248559289)) (node (lf 8389533805) (lf 12818350088) (lf 8389533805) (lf 8389533805)) (node (lf 3506479) (lf 1099000918718709842) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13745036271621) (lf 3342691) (lf 6789140486433576091660) (lf 13745036271621)) (node (lf 1368229) (lf 7084387473004291375120) (lf 9003074078436385194076) (lf 1368229)) (node (lf 102158438002440724053245970) (lf 1135020364117164084) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 138555110105316) (lf 1004423673115541524) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 1224996691971784716) (lf 89620398637080) (lf 7748380189865518874644) (lf 1224996691971784716)) (node (lf 1089971177395601554) (lf 1116976278525083672) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 53332555816989) (lf 927847081589702720) (lf 53332555816989) (lf 53332555816989)) (node (lf 139104664527069) (lf 93464864260138) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12282159251) (lf 6442876963) (lf 828752498369429540) (lf 12282159251)) (node (lf 136902151184537) (lf 837755296490618908) (lf 136902151184537) (lf 136902151184537)) (node (lf 7047258181) (lf 9298276019115222040654) (lf 7047258181) (lf 7047258181)) (node (lf 3227913) (lf 6980100164) (lf 3227913) (lf 3227913))) (node (node (lf 221207) (lf 6443139107) (lf 909824988243640370) (lf 221207)) (node (lf 47834057990151) (lf 819750795330633774) (lf 47834057990151) (lf 47834057990151)) (node (lf 7584210991) (lf 129749620613128) (lf 7584210991) (lf 7584210991)) (node (lf 3277113) (lf 666609712007053320) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 155659) (lf 3293511) (lf 828752495148040200) (lf 155659)) (node (lf 8191210140627507527822) (lf 1135039060579942512) (lf 9002956965054864048184) (lf 8191210140627507527822)) (node (lf 1053962173398212802) (lf 9298086850338686091310) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1657395039200706664) (lf 105012756250636) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 13624270987) (lf 3252619) (lf 9002776796880513089548) (lf 13624270987)) (node (lf 7315218445) (lf 1080943082922999824) (lf 7315218445) (lf 7315218445)) (node (lf 1761367) (lf 9150422830154240180278) (lf 1761367) (lf 1761367)) (node (lf 70926621122665) (lf 105014366879780) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10403094675) (lf 878304192388087836) (lf 945837291111743508) (lf 10403094675)) (node (lf 7852171301) (lf 864774696976515096) (lf 7852171301) (lf 7852171301)) (node (lf 139103053766813) (lf 963875879816708160) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105567) (lf 122607492431922) (lf 2105567) (lf 2105567))) (node (node (lf 10805780629) (lf 102265520750650) (lf 9003001990056021557284) (lf 10805780629)) (node (lf 3959857181) (lf 7896071240443822080028) (lf 3959857181) (lf 3959857181)) (node (lf 135255904018598) (lf 1135039055815114848) (lf 135255904018598) (lf 135255904018598)) (node (lf 3490073) (lf 129755190755398) (lf 3490073) (lf 3490073)))) (node (node (node (lf 7158066364012550996100) (lf 3195219) (lf 990893079265738760) (lf 7158066364012550996100)) (node (lf 12953329817) (lf 9297843639466133225488) (lf 115455700910148) (lf 12953329817)) (node (lf 12249124504285601153036) (lf 1135007169977434164) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16577896691) (lf 1062954524816015372) (lf 16577896691) (lf 16577896691))) (node (node (lf 702640716170477700) (lf 3408255) (lf 76972793823244) (lf 702640716170477700)) (node (lf 11745419407) (lf 702645109854011416) (lf 11745419407) (lf 11745419407)) (node (lf 1794139) (lf 9298086854736732602422) (lf 1794139) (lf 1794139)) (node (lf 8389615707) (lf 1062972118612672548) (lf 8389615707) (lf 8389615707))) (node (node (lf 46731190509573) (lf 837765199141748782) (lf 9002956945263654748180) (lf 46731190509573)) (node (lf 135801968418983) (lf 9298086838244058185752) (lf 135801968418983) (lf 135801968418983)) (node (lf 12987084341976450695200) (lf 6443139148) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067521) (lf 105015709057080) (lf 8658067521) (lf 8658067521))) (node (node (lf 12550627475) (lf 107215269298240) (lf 1098969576328708134) (lf 12550627475)) (node (lf 1564735) (lf 981870486714220572) (lf 1564735) (lf 1564735)) (node (lf 15906726091) (lf 122605478772744) (lf 15906726091) (lf 15906726091)) (node (lf 3260711) (lf 1062972121162809418) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1105927) (lf 3318163) (lf 6124985642184786214924) (lf 1105927)) (node (lf 56628540203047) (lf 864770297587728400) (lf 8707854105766852788298) (lf 56628540203047)) (node (lf 1728595) (lf 1135012667535654964) (lf 1728595) (lf 1728595)) (node (lf 112434676557187077582389332) (lf 105013293121556) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 13892722831) (lf 107212048072720) (lf 9003074034455920082956) (lf 13892722831)) (node (lf 32439284441139) (lf 8855220865286147522584) (lf 32439284441139) (lf 32439284441139)) (node (lf 120410684874907) (lf 9298023806540972556346) (lf 120410684874907) (lf 120410684874907)) (node (lf 70926889558109) (lf 1004418176765280294) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1237015) (lf 107214866432052) (lf 7748398213060121411620) (lf 1237015)) (node (lf 66524279119897) (lf 9298239960631389061144) (lf 66524279119897) (lf 66524279119897)) (node (lf 1925351) (lf 963883575726997582) (lf 1925351) (lf 1925351)) (node (lf 3195139) (lf 12818366532) (lf 3195139) (lf 3195139))) (node (node (lf 121506840682645) (lf 138551552344140) (lf 909820590197129258) (lf 121506840682645)) (node (lf 581699) (lf 95662612316206) (lf 581699) (lf 581699)) (node (lf 139104396091627) (lf 6375915528) (lf 139104396091627) (lf 139104396091627)) (node (lf 3227955) (lf 1062970465587028060) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1188963496839159814) (lf 3342697) (lf 7748371178268217606156) (lf 1188963496839159814)) (node (lf 12349391012) (lf 7600923328666862616592) (lf 12349391012) (lf 12349391012)) (node (lf 981902380672499858) (lf 131948912214068) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147479) (lf 1062954525352886292) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187983) (lf 837759151089598488) (lf 8707628896098669903892) (lf 1187983)) (node (lf 31339638579237) (lf 819738700165857304) (lf 31339638579237) (lf 31339638579237)) (node (lf 68725718605901) (lf 105559559340096) (lf 68725718605901) (lf 68725718605901)) (node (lf 1153060609606910172) (lf 909820589593149482) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14429905047) (lf 131954482479156) (lf 909817289648930852) (lf 14429905047)) (node (lf 32439015923739) (lf 85768349843484) (lf 32439015923739) (lf 32439015923739)) (node (lf 7315693605) (lf 119853210615892) (lf 7315693605) (lf 7315693605)) (node (lf 3244301) (lf 129757338239044) (lf 3244301) (lf 3244301))) (node (node (lf 778263) (lf 136352529055828) (lf 1062947375842918450) (lf 778263)) (node (lf 12027736546106338197510) (lf 7084387489496965791790) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175194343) (lf 134155384815624) (lf 16175194343) (lf 16175194343)) (node (lf 3408193) (lf 76970377445384) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138821) (lf 3244363) (lf 1062939679260966920) (lf 1138821)) (node (lf 4362346525) (lf 6420151563962208682000) (lf 1062950674377801784) (lf 4362346525)) (node (lf 8634058124478159274122) (lf 1116988373153349678) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17248952557) (lf 122604942311436) (lf 17248952557) (lf 17248952557))) (node (node (lf 1155085) (lf 3449251) (lf 8707664920497642422284) (lf 1155085)) (node (lf 892941) (lf 963849491537641488) (lf 892941) (lf 892941)) (node (lf 12618104422856248672278) (lf 864791190456238134) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13872528070710259515448) (lf 909817291058266148) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14161207443) (lf 927848736091652124) (lf 1098959680724041748) (lf 14161207443)) (node (lf 1499191) (lf 9150449835259330035736) (lf 1499191) (lf 1499191)) (node (lf 138553297944732) (lf 9298140903429819285568) (lf 138553297944732) (lf 138553297944732)) (node (lf 2056415) (lf 1004413779524010034) (lf 2056415) (lf 2056415))) (node (node (lf 1269787) (lf 107214866743354) (lf 6789167522324991524902) (lf 1269787)) (node (lf 8389091357) (lf 9298023790048298139676) (lf 8389091357) (lf 8389091357)) (node (lf 1621357445551800420) (lf 105014367084580) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3408159) (lf 134148203995206) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483101701) (lf 3359063) (lf 111055641018376) (lf 2483101701)) (node (lf 319523) (lf 7084252365015470014480) (lf 1098999263142838340) (lf 319523)) (node (lf 43435743043599) (lf 102261024309300) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577880275) (lf 1098955282677751820) (lf 16577880275) (lf 16577880275))) (node (node (lf 85771571798148) (lf 3539327) (lf 1098955282677547020) (lf 85771571798148)) (node (lf 8781505959233624260750) (lf 8855139800492854706200) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 67626072694859) (lf 9298140897932261146678) (lf 67626072694859) (lf 67626072694859)) (node (lf 8255135803) (lf 860280998456541222) (lf 8255135803) (lf 8255135803))) (node (node (lf 83418980840616371656237074) (lf 927848737299611694) (lf 1062930883168501780) (lf 83418980840616371656237074)) (node (lf 9076653869361651925142) (lf 1116976278525345816) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 942181) (lf 981902372551442508) (lf 942181) (lf 942181)) (node (lf 8657969249) (lf 1004413779926663224) (lf 8657969249) (lf 8657969249))) (node (node (lf 14698373275) (lf 1080971125838446656) (lf 1062940778773151782) (lf 14698373275)) (node (lf 516143) (lf 963856088607408156) (lf 516143) (lf 516143)) (node (lf 16846250187) (lf 105014500835336) (lf 16846250187) (lf 16846250187)) (node (lf 3195179) (lf 1004423677276291154) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4764803079) (lf 3473761) (lf 7453151215494289850380) (lf 4764803079)) (node (lf 12282355879) (lf 79171280076816) (lf 9003074068540780544074) (lf 12282355879)) (node (lf 63228026200147) (lf 6443073588) (lf 63228026200147) (lf 63228026200147)) (node (lf 112434676557187076642734132) (lf 81370236370964) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 13892706439) (lf 1080971122617221136) (lf 738671707312914452) (lf 13892706439)) (node (lf 92484965266054652776169490) (lf 837753097467363352) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8191345281055680184474) (lf 927843784262795322) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389501021) (lf 1062954526560845862) (lf 8389501021) (lf 8389501021))) (node (node (lf 5838675991) (lf 107215269134388) (lf 9002776810074652622884) (lf 5838675991)) (node (lf 11511308769138242387992) (lf 7084333436405832597532) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 1925315) (lf 1117005965339295822) (lf 1925315) (lf 1925315)) (node (lf 3293443) (lf 111057050353732) (lf 3293443) (lf 3293443))) (node (node (lf 8117288054694580748428) (lf 981897981551394894) (lf 1062942977796407338) (lf 8117288054694580748428)) (node (lf 1728707) (lf 95663954493486) (lf 1728707) (lf 1728707)) (node (lf 131957302051044) (lf 115455096930312) (lf 131957302051044) (lf 131957302051044)) (node (lf 3391797) (lf 129749620686943) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2885787659) (lf 3408241) (lf 9002749775282748817420) (lf 2885787659)) (node (lf 90068884532267569981440010) (lf 864770299735310352) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 51132995625029) (lf 117654187327540) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130803) (lf 1099000914557960212) (lf 16712130803) (lf 16712130803))) (node (node (lf 1319057) (lf 107212584943640) (lf 7748434233061047418900) (lf 1319057)) (node (lf 3557187605) (lf 8043600154838469885976) (lf 3557187605) (lf 3557187605)) (node (lf 68725987057749) (lf 927847081992372288) (lf 68725987057749) (lf 68725987057749)) (node (lf 1056879) (lf 1004423674591936554) (lf 1056879) (lf 1056879))) (node (node (lf 31337759301641) (lf 878304194132918326) (lf 1062939679261229092) (lf 31337759301641)) (node (lf 138001260109979) (lf 7084369465202851627036) (lf 138001260109979) (lf 138001260109979)) (node (lf 16443613413) (lf 1117024657037197396) (lf 16443613413) (lf 16443613413)) (node (lf 3457297) (lf 111063492804678) (lf 3457297) (lf 3457297))) (node (node (lf 1319063) (lf 1080981571400237142) (lf 909828284765208632) (lf 1319063)) (node (lf 50033081294923) (lf 864786791067549742) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943791) (lf 860277698176778252) (lf 16040943791) (lf 16040943791)) (node (lf 3522881) (lf 1098955282677071880) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138823) (lf 3391821) (lf 828755793682972680) (lf 1138823)) (node (lf 6509830169) (lf 7084234350616960499728) (lf 129749620408388) (lf 6509830169)) (node (lf 59929625469003) (lf 864791188308672564) (lf 59929625469003) (lf 59929625469003)) (node (lf 1990771) (lf 945832893937762316) (lf 1990771) (lf 1990771))) (node (node (lf 1946296333) (lf 3219847) (lf 7748461250260765179916) (lf 1946296333)) (node (lf 61026049810471) (lf 9150666003643397701648) (lf 61026049810471) (lf 61026049810471)) (node (lf 16577650839) (lf 100061195894838) (lf 16577650839) (lf 16577650839)) (node (lf 136905775554745) (lf 1004418176631062564) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1220629) (lf 107212853477404) (lf 7748542319452104507412) (lf 1220629)) (node (lf 65424633258023) (lf 83569326784536) (lf 65424633258023) (lf 65424633258023)) (node (lf 778331) (lf 9150666030031676768320) (lf 778331) (lf 778331)) (node (lf 2023615) (lf 122607492726834) (lf 2023615) (lf 2023615))) (node (node (lf 6107144219) (lf 1116999922454822970) (lf 828753595465138214) (lf 6107144219)) (node (lf 532509) (lf 85768350040092) (lf 532509) (lf 532509)) (node (lf 1925227) (lf 122609640030271) (lf 1925227) (lf 1925227)) (node (lf 3522847) (lf 990902975072010314) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630618117) (lf 3539287) (lf 134148203773960) (lf 4630618117)) (node (lf 1368227) (lf 702640713149677584) (lf 111057654333510) (lf 1368227)) (node (lf 13893197967) (lf 105558217064500) (lf 13893197967) (lf 13893197967)) (node (lf 16309182643) (lf 860278798225293332) (lf 16309182643) (lf 16309182643))) (node (node (lf 3154255887) (lf 878297594512916496) (lf 8707773006888699510796) (lf 3154255887)) (node (lf 12953444497) (lf 6715398552731947221016) (lf 12953444497) (lf 12953444497)) (node (lf 104576584825608357357961242) (lf 9298276005921082507318) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980598971) (lf 1004403883113906214) (lf 16980598971) (lf 16980598971))) (node (node (lf 86321931657363) (lf 107214061436974) (lf 747687702660694052) (lf 86321931657363)) (node (lf 35737953558581) (lf 9150548914451132366872) (lf 35737953558581) (lf 35737953558581)) (node (lf 843811) (lf 119853210615884) (lf 843811) (lf 843811)) (node (lf 17249050865) (lf 990893079467360312) (lf 17249050865) (lf 17249050865))) (node (node (lf 51129237020685) (lf 5637767203) (lf 7453313361573549899818) (lf 51129237020685)) (node (lf 1564847) (lf 1116978477548699676) (lf 1564847) (lf 1564847)) (node (lf 1941613) (lf 122607492284424) (lf 1941613) (lf 1941613)) (node (lf 3391789) (lf 1062964973599031378) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11208351879) (lf 3162467) (lf 8707529812508821061644) (lf 11208351879)) (node (lf 15503646887) (lf 7084369458605781860368) (lf 1062964968028962898) (lf 15503646887)) (node (lf 50033618214931) (lf 113255335444532) (lf 50033618214931) (lf 50033618214931)) (node (lf 1135043461982863588) (lf 945860935041040404) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 9346855575561) (lf 878287699444989976) (lf 8707601874500905631764) (lf 9346855575561)) (node (lf 102816619585683) (lf 963853888912785432) (lf 102816619585683) (lf 102816619585683)) (node (lf 1810525) (lf 1080966172667281466) (lf 1810525) (lf 1810525)) (node (lf 139105067180253) (lf 860285396771553322) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10268893331) (lf 117660831105076) (lf 801730900605157412) (lf 10268893331)) (node (lf 12416639129) (lf 783712103512260636) (lf 12416639129) (lf 12416639129)) (node (lf 8929278100447367282850) (lf 9150548944137946316878) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3482023) (lf 122609640030276) (lf 3482023) (lf 3482023))) (node (node (lf 990879889489035404) (lf 1117005970372755534) (lf 909824986230325298) (lf 990879889489035404)) (node (lf 11953940561512599404548) (lf 6863008546213539004462) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1957999) (lf 12818645000) (lf 1957999) (lf 1957999)) (node (lf 3424567) (lf 134155384815720) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2885902347) (lf 3506545) (lf 9002758782482003574796) (lf 2885902347)) (node (lf 1053937981793255562) (lf 79170474967056) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 46734814781461) (lf 131948912312372) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880279) (lf 1004396186398179364) (lf 16577880279) (lf 16577880279))) (node (node (lf 3422724115) (lf 1080971123154092056) (lf 828743699994705940) (lf 3422724115)) (node (lf 64324987412501) (lf 9297978751853001097240) (lf 64324987412501) (lf 64324987412501)) (node (lf 68725987057693) (lf 9150512907644345892928) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007711) (lf 1062942977796333610) (lf 1007711) (lf 1007711))) (node (node (lf 10330320810210796666888) (lf 963877534855512118) (lf 1062939679261245476) (lf 10330320810210796666888)) (node (lf 1126004372998078618) (lf 7600896313666168111132) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1892455) (lf 8855419057754612645974) (lf 1892455) (lf 1892455)) (node (lf 3178773) (lf 115455096930374) (lf 3178773) (lf 3178773))) (node (node (lf 1269911) (lf 1117012567442522202) (lf 1062950674377506872) (lf 1269911)) (node (lf 58829979639883) (lf 9150449847353957941294) (lf 58829979639883) (lf 58829979639883)) (node (lf 8855513644349823500462) (lf 1004393985764278284) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3227973) (lf 81368424022024) (lf 3227973) (lf 3227973)))))))
set_option maxRecDepth 524288 in
private def p33596 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x436423b90daa63b121423f9186a5971cfc965531b8e820f2298cc3d708e14c5e2c280570b324c5603692c390da1dae427876a8f834b0c3e05313817e0a921c0c3bb07014c461dd86bf07014c3e0d581daa61b16ec04a8280849708f42bd824aa617159c2cc50bb8bf617dc2af43dd879a0f72616cc2d217642b420d90c6a17730b485d8419216142fe2b383e0a177107c616d0bf217610948544ae799362b9c9858c1f06a230b2985c34506923132573cc9b15ce2b541a38ad8a613012c0a153078842107491a5305807e4c02981c3bb0c6218d41be52ff847a4bfa980c56d07c5200e42788028f0b213c3c252ff8092092a97ec3cd084e06fc3db92bd25f720143c3c7eb0f0d4be621284271fe94bde3a086eea5eb179c1db80bf054521de45188a510ed4bce2f385c70c1514c628e87370a614bc605b873d0e491f2e44e87caa5df171c2e48d46a5db047423a4323876a0c8a975c7650ff94b3e1d892cea5d300e41ef52e781161042972c8ad0f814b8e28e8531038a214c3c8c8a50f214b8639b851d0bca10ec30692dfa586208a05bc6bb0d72157a059c0b3002e02da96ec08b08254b6e0f480e6a5b31af428786eea5af067c26052d581161052969c51d044a4b3c29892d18fea216642d8858a59f08941e152cd808e002401752cb8bda1c92964c52507761b1c39252bf8c7e047417341df8c5e157c33c866283bb07740fa81dea57b0bfc24480ff02754ace2b48246a55b162402e83f0a55701ac44fc7a30ecb227c3b252a780ae05cc03652a581ea02c2950c2350f421fec434824707c2192c2cc507b8d7e1c92438c73f0dd121ae40387fa902706e409d47e9911e21c23f2c6d30ca91d563aa88890ca91f3e343816f066d1ee6409889d0ff51ede2b8804309120f8a3dac63d0d8e0ba23d9c481020204ea3cbc21903e614bc3ca88ad10a11e0e3d2875390e61e0a3a8c4c103e6210c45287968e9b1e3c42d8898829b1af426c4147829a00640a343ad811202b21abc3d50b760254209433181120aa413f4009821e04341074007817203740608067017e4a943d9907b254e00e401b80350062001c00280031d1a3a2486b91770c3602dc05885d9038e07340e980270052022404586c9041e45cc8a5916f0b5245d43f285d70b5a16ac1ab86e10e4a0024198928b04d6456c8b182ed06da4a843db82770ea21ed43dc886b0e9a1d4c3f487cf075a0b7416b8537068e1662004c039006e002489f43578c36175c2aa8039006e452c8b985d90d9245e4956856506ad1f9601c80370a9215842bb9179255644fc1abc7e506ae09ac8b147e588f245c424e847086af1a4418280070006195c95e88870e9a1d443da87e504ee0e1c1ab52ab807200dc004c00922d94a9e9538039047a00c4955824aa55b186c2ec85d70b5a16ac37687110e820adc16552ab84da15842bd8579247a47fc34892bf0b0e4acc8e5c5990f574ab43d5507b807200dc019907b20d11ece05f80dd25561ecc8e552c58a5217f422146f3851a4542378c6f10e121bca945c2432515472e01c8037006202c40449199851a452a3d9d2c500624a742bd80390f6600c40588089051a472a3d9c039006209b405880892332158c2c392b30f561d3443485990d220a348de475d8eba1eca004c009000e00042c4825307de4b1e3d8880f909e203a962c039006202c404491c7851a471a955d2ab017e41ea961c8ad10e94abe44e8812a0f700e4019907b255d201e3a68806a567001c000858704a54ac640392ad913a21a283dd2b320f54a9606e81b9255a4aac06e92b125494b060b2820ea57f099c8d45199851a099c8cc52bd90d2221495a48338eaa20ca95bc58507dd4a9695292b6a577166495cc75110d54ade01c803320f7099c83d52b58b3214ec32752b183724ab23e8c7550fa120263a88808a54b06e405f80dd00624ac40dc92a5255a4ace00080070b0e094c3d5874d10d200e4019803104da426c94e85610af6166434890b2a56302dc95552af806600e485752ad806202da955c039006e4aa601990688f5b227c3d652a780724a9c018929ca54f15e491c52a5807200cc01892a4903704440a547598eb2206a952c0b7215d1f3639886968f6f1f343db8007000a000c16e854104ed4a8e44e87aaa54314ec29c8007000a000c16e82770f9e4a7e44787b8a53b08f4125529b8b0e166294cc0eb0eef215c2eec87d0eed05a60b4816d005d17662ee85470bb14a5e0b58167005d4a560b0815f005d4a4e35e81ad09b14a4605f80e88ec3172c051842e8ebf179c39b851f017e088c298885110ae1d843af88410eee21ec26080e70846182a333c11105cd198633385490cc1326e9488c9b069e0d0c5764c9ba522326c1a08b16a5230d3419f834b15f94a3e1cc928d071a33242708cc6a51b0e34662528b822218d4173528983ee07fc0ed5287a50e47ec20e9204a50f108421391f6a50b06a40d68414a5074a0c904842923ed4a0e211841d23fd4a06388870f0392073c107527f83f208040ed527da42a0c3c8b2527b890611dc9075279864e0daa93bc23f0aa20b841325271a4e20c14176830122c149d622889c2a4e71c4438481ab06fd49c693882f9061e4562938d16b05ea476a937c05f00c2083a936c047029549ae935926d006600dc826526da4d63fe401e8fe6a4d700d401d80411fd1) (ReplayFast.packedGroup 6 0x60e299936103054e9604f939ca7471e2c3ba53a18f5220129cfc7770a654e7605f827301ce4bd49cdd2e50ee54e661038194a72f1adc1fb84c0a72b4a5c19c443b819210ea9c9c215013e02fc2f3872b0b8e1dea9c8c6c709b94e3e33a815d09314e360b18336a71715241735389808e02ba9c3c1a509814e160b18338a70706b426d53818bca10e29bfd2e50545183e0db86c709b5182630786f70c114df63bc87f498e313d4638537b8fea4de642c8532a6ef177c221537590b21f1a9b9c5dd01d14dc643d860ca6df1af426d536d8fee22029b5d3470a654da63c787f4a6af4d9c9a3c85910fd4d164118772a68717ac152531390662002983c6af097d0a7e14f8864a60b200c3cd530182ae060297ec1ad18f94bce3ad8850a533088c051929926cd4ba63ab879aa5c707cc432477b81ce182c3bd8880a5b715c49ab52d7818203a2969c72d09fe4d9a965c85926cd4af608e863f05d14ade00a802102954a862b892a0a56b085496d47978a3a1e5a959c56525691d7e271875ea52319bc9a250bf84324b8a297c7330a5d22de39592f2916b0ec496948b38a4a4d1a458c51f268522be2119306915b10a498248ab807242fa452c6bb2595228e1db9312913b0f349804897879a4ba2447c04325f921f628f92d690b70f3c95b484f846a4aca423c04325790cc6120833085af08ec16b43c387620f0a151c3b7054509de11c8276881b0f4420647f984424a421f5c3cf07d50fc61e783f0864b0ed41924255846e0952129c23704a5094611b8250854b0edc15242a1876e0a82204c3d108110c861da8320854f0edc1534247846a091a16ec23b05b90b6611d82d887bf0f341ef43db879a0f6a1f1c3cd07c5119e1e9846687db0f3c1f643ef879e0fba1f9c3cf07e5118e1e9846288d70f4c235446587a61192260c51f098110e62918438897b147c25e47958ff21e52085c7f902151fde3fc87f68fc71fe43f147db8ff21f6a3e4c7f90f911dee3fc877a83e7216c0f9479390b61e4a410c85b104120a642d88288fd7216c423477990b61de23c7c85b0f1d004e3f580128f531fac3d447718fd61dc23b6c7eb0ed91f563f587d48eaf213c3ab487b90fa21ea413c87d104d1f1643e87c48c5b225c3164835912e20d241dc8971075222645288a290872294421481f914a207a3ebc8a50fad1efe45287be90c322b4430475b915a1d6a420c8ad108120de4568836904722b441147dd915a1f72439c87311112136439884c8fcf21cc3f3484b911e212a40bc88f102d1dbe447876e8f3f22743cf474b913a1d2a416c89d10591c1e4598706910722dc3834867915e1c1a432c8b50e0d218e458870690c322ac383462d910618b22a1c8630a85217e43085428f3f217c2a1479d90ce150a3cdc8650a8507ce3ce81f28f331e6c0f947958f3e07ca3bec79903e51d6e3ca81f282171df408540138eb6004a3abc75700251d3e3a780128e971d2c00944bf8a3e12fa24ac5210929125e29084968933148424c443b8a4610ea203c3d1080d102e1e8840a880b0f44202446987a611a29b3c51d0a5d14ae28e852a8a5b1474296535184824d420a6c5250299469e11291a6a6830eec9a0531b87724c6a98fc3bb263d4ca61eb9328a6cb088c29852cf8e764b3a973c3d525cd4bb631f92eca5ab0f5496a47b7879a1eda3dac2430f694b761ea92dca55b0f3c95652938a1e4a4a15bc3bf056d110e294844284f7090413d427f848209fa13ec24104f9135629284d4882f0f5420b441187aa1042207c3d5081d199e1218666866b0ef419a4339877a0ce219dc3bd067511b61eb846c87070eec1c1437d87760df21bdc3bb06f5099611f82648503090414042e384860b8a173c24305cd11d61eb847488df0f5c23744a38a4e128a199c3bd06650cde1de833685d7090c17542e584860b92174c24305d10a0e120828288270f54209441587aa1052239c3d708e50f261dc83c889bb149426e44d98a4a136226bc52509ad136e29284daa50b0f54942458d87ae1632986c24126194afe12192be8f9f0ef43e7536383024d8642a878b912e1e2a9afc04307c14d7609d935ba5f60f8241ec85b10791f7e44b87dea6b306ac0ea53578ca64d561f093539006222a99ac0ff264543968729334a6a30aac046827ea69f1e14445534d8b9e17442af414d836a0532068c0d501a200ba1f0c3cd07c1469e28e873b0a5d439e35e850f0dd911c61eb8470a1cb43948738489234d4396240847d21c94d2e240922ca6931224240922ea68f06d4065820ea68b1ccc290934308a2210442188ad114a214441c852f03c2125a9a1c1a50d6e114425f53418d7e0df296dc09f25b6071298ed31d22e2435c23d91728a671474299533f8bde17b42af533d877a058c199533b90aa225644b8894a673147410c84f90a5d4cde99b81c103863f9a99bd003037a3fca860c41b0852430292ed135246e11fc92e5323879a010c09c92fb07c111c631f8470970b4c8c5ca838717094cd687591b308fe46aa999ce771f8e11fc7ba4471823a11c2998c04707590dfe1dd837ea65f07d40ff81948f7b1fac3de532d83fa082c0ca532ba64a089c0ff81d8a653044c23953278a4e12b22c6c5250a4e11b22c5c58d0b161c9216dc23b05b54c961138194a6470e4c1cf8ccca6430f5c0898470a63f1afc1bf531da63a)) (q (ReplayFast.packedGroup 6 0x86c06086031909522601b858500ae522440383f1091e522c3d387a30ed64ae4036859902e6523634584aca9170bd44275489806e161402b83bd07721d8c3d0886900da213c2cc8173069e1a2c1b58f48a90f0eec1df94858b7602541415483a572216c1f8862b0c52189403685970b321794a148731290320f443253c3a786165aa3fc785027551f6591947ba8f6329a9bcd3790fc151ee1a2834919e54f162b493c5109d51e644f806ca8ef20243a7547594360d1c50f547384f63b7aa38c27d1dbd515e020830702f6515aa37c3bd077e103c208946d8a9e007c132546b8b5e4b52a34c3bf0772186c07a82ca87d716141f5546789864b52a32c0830b52102aa31c6330cb93b6e1dd83bd1d83047431f82ea9d7b16bc2e94eb99a3e0d2464c4eb78f92220a73cc3bb077e516271fc3bb077e4eca3e9c62301fe38fc16d87d30f961e14442813906a2194a71fc347068a04e49a786529b6f3adc71f8eb91d8239e410483bb03f60ee41368db7032a3af40bd8ad9070e2b5a75cc3bb077a0c4417b8edb1d72512e31a82e49daf15e497f4eb7a8960ef41dd93f11d723b0473c804b077e4a742a3857904fa3b5c75b85bf1db61c641dd87110dd60be4369836d1879512e7608e791d9b012c1254ec19d9a3ae476082fb1c7e0bbc75e82fd1db63b4e1de83b903223b1e353836a9d83512c7698ec1008a213c3d387a30ed64ae4763545f83a649b2763cec1077a0ee4a2f836b02e636dc03680571d8d51863738660a8bf3b4c34594531d8d517631986e70cc9516e5b48b6707162dd2a2cc08904f5515e09c8783109d51562c2805707e1514e2c2930aa8a308240fd8194a89f0efc1dc82caa89b044c0a4544b848a09baa24c7110e3e1aaa766c3bb077a0ee417282e3257e4fc431a80f91d9a38fc76d8481062601042b982470f4e1e943c28873027251240b9868b06d62b9c75e544987760ef4172861f0c6a194c76d54478c664ca2a22c5e70c15510e1d986b110c15106112822314dd18e631e86388eff1d2c3bf8138a87f4cec34d53cd81924f32a1ec06d113e091aa1dc055007201b497583dca873055c3999437843e50d60c0878b10aa14caa19c1b70d8e1362a18c0cb019a00baa17d37d078550b61118c4ca85719d40ae8324a853055c3378496a84f15d41f052cd811209049665425869205543388324a5df4bbc6c785cb1a85508e337941d1132216441e853303c2125aa10d30d0482137404881b10502155c017541f82de128aa0ec66f0d2d506e0d381d4a49f30b445792250852493a08bc11b022e083aa0cc4fb09fa13d45da541782aa055c65041838e66087c0c15415877606ac107541383560e02a08c257056d4d4e9a9864ea81f4fc4938540d8112502e2d8827ea81306ac98f5407867e298aa02c6350cc5500e0c8826ea803088497a873925ca1fb41e153ff84024d441c053fd842a1cac0508a5a98e3218463853fb8eee039a3ccc79901cd4fe6111939f01d14bce28e815725e614ca9fbc05504a94b4e10c92d2a7eb1c4c3da8336a7e7209c42b47db8fb621729f8c11105c54fbe06080bf18192f6e10d8bdaa7db0f5c1ea84d6a7d709cc97a53e98e5608542e393e7813e1dea9f2c79510554f8e0c88146a7c316649ebd2b90ff94eee38c86eea75b1e2c3f883c2a753151c2aa8662a68b1ab41c052fd858e1762644c579253932169a28438990309c41c04c7d82520712632c7772771316e4218852989b03040734c3ba7420f825edc5e516e703043bd4a5b8b8a4efa160c83710a214ca15fca5b057e320416082c9189a089452d82bf1902316c1cf8b73074232241c38c3b03564c44138873f0e7611246328bdb0bd6032463e80a904fe0a8c2e787c727ae4b2a63eca5b0452320439d8c5b25fa4d9c42892e51046296c11482bf0892319462d80c9279e4f2c9d68c7d04e2143c0d68c8907164eec61d42bf9902296c15f82250586313215fcc5b190a320439b8a5b057e2dcc11480f525fa4d9c42b887b0b924ea430553bd834e06a401742bfa77a1cdc52d823127c22dcc07a82bf17b6179c2e4860b10fe21649b392fd89be138c97e53e18e6e13f49b3885710f60afc5ed85e727bf172430553dd835a076a9edc63326411e662ee8798a75b4c3c0ed8c3b032e06b463e93cf272e4e9e421882498e321d43054a5ba74e296c6408c710c3a186c62d80a327ae4eb411180bf01ce1dcc2ee92e510ae4d9c37b872d05463224138827318764f660d59310a7af13ec2718c8925b231f29b0c2230a6531c6640844d27ae03642fe8c5b190a31c42e48a5b01464d94429881f085e0fd422141858a664d840c253d7990a1cdc52d822317b64f5629993c98bce02fc428885725ca177443d92f52792039a3afc1a50d6e1d7a9e9c70b0e261bba9e8c67f0e494f3e1fb93cd8bd610e231cc6390e494f2e2f582a2a7930a3c30553c780964a729e2c59927874ae43d153c18b720a0a362c6c507014bf697e81daa77f02fc2f3877aa68b4d1407353a794b62dcc62d8c81274e321416293bca74f4e9c9dec39f18994e9e10a80a109fa4d9442b85dd01ce02fc9d353bb8d8e0e029dcc0bf01cd4ede3969366a76b09c497a53b38b6209f2960c52725814ec63f584bea75f050409f802ea75b0af45ed53ab90c620ec24c53a98bce0aec5ed536ba6d6182a9d3c2b917b5) (q (ReplayFast.packedGroup 6 0xee46d5805511561fec40287fd25461db43d492b904aa01b4427930b068605cc345836b1c953f16a258e749f63528c02294a5109e1e9c4018fb109120f827d8c045109e1e9c4018edb1f62387423f83e09f63011442787a710063ec473c83cd1db63bc423f88ab1b713ec6022884f1db60eec1de8fb128963f127d8c7a70f0a08342c383bb077a040423f813b03723ec417594a78032009c07a80ae9f63187c31a8fb0a94b0eec1de83bf06260b8c17280270aaa18d41418e351e060a24a348fe09f630f3410682370f4220b43cf84690b4616a42578fe128d63ec2a51c2cd07760ef4a5193f10c4a0c4c72754a39db63d6c1e98e0f041a161c166823707760ef41df82e327e20b9431280f9004e393c30f855500821204141884f1dca1e84416879f08d2168c2d484af1ed651ac7aa54a187760efc2d88e94a93f03d4a27549d8962102aa4dc06b2586165aa4cd499007200cc70754999b8e00fc6d254978b0a165aa4ac63326314e8612393a107bd524e2aa8282a91f4bac1f0548b83a602baa41c07700f23b94a438f549b6f00e41f092eb00d508366db8267041951ce07f8e4aa8db203c3cd5335807220143fe876d257201b41a4930a9f931a2c5734f958a9e176a7c4c3bb077a0efc13e946d04f508361068f7d9efa15a42b38e889efb3d942ba8ea6841b08346db4f778c02175a7a7c57729253cbe2a2854f0bad3c46a348da49d1f055ca0e874d8e9a060272ac6010b2d37ae2d792dc9bbf15542ed4dcd8aee1b9c32e4629898611b2106c20d0c52522c7448dcd1bbe1a2c7478e891d4e16146d8803900ae514c434886d100e1dac1f7806b0866037430d844c9bbf0ef41dc8ddf15ce0dac7424ddfa91615dc7448f771d020eec1de83bf02e6377c71d8ed31d0a198c2a8855504ca007ca4d82831cf9377e07f932308fe198c3198e9a9b9b3a9c7bb8e81077a0ee47588fc9057e1a44742836b02e606447638e3a8c530834a458711077a1c7c1df86291bbe3e247a78f95079a01146f5868b0d56373412387a70f46200c95c88ab261611f4244857f1efa39541328113032200540a44deb9eee3c441de83b9057e1a44797836b032205cc7638e549bbf525c6f58fc9266a011412387a70ed605cc79c8ddea66b0ef41dc8ae706d63d0a7e4c7110e3e09ac3554ec789124cd26f5cec71bd61a2c7c1c04528e6091a6f5c045077a0ee41b58173048e1e9c3b5880307c23ce46f58489032236aa79cc05700d93b1e2c280450e221c7c35582bf1d8e015c12387a10f4e201c3b583f100da123c775c17309593b1e6f586911b81374e34882be8c530834a4594991ba60104106948b079a520c3148f891b9a091c3d38803115638fc2428eeb1f06523ca4e4629a9063b1c3148dde9d8f03fc02b8f391e7a3d0c7639323090a3f24a47c6a728c13b1e1de83b902e63b1a79ec04102f650f26e9c20d29165264a418dd3293e3ce47348ed31e86526c71f8ef89e73015c02283cd0aee0ef41dc9495048e523c37387a70f4622ac3b592b900da514c0b9868b06d6198c57386331e7a11dc79c549fa906522c72a8e3f1dd63b4ca4ecf2f29370eec1de83b906da30c460e8347068a0afc2558ad69ba7377c6e694990c5318a402283cd0aee08d438c8203077a0efc12387a10f4e1e8c403880325720f7ca29868b0cc2198c37385510c3e155431982650f3e1364027801f07de10541fc8dd2a9333d3ca4bcf651b8e16141de83b9006e015c12387a70f461dac95c806d0b3205cc3458ae706d63ca2a4ac5850aee091c3d192b90b2e1664300868b2927174ca48c5550cbd522e7bb948b1d02524417c8eb0a923522c7bb8e8105da3a1476982f71c75522e17a9482a91300540108148a9073ddc71f82851dbd51ce3d192b928a53e3e61d8246841b08347c75471990a091aa37c05702f601b27c7c3bb077e3ddc7408f211f1e153c14494709f1f0eec1de83bf04ca007c14494729eef0eec1de83bf05ca0b8c2a88ea180420992312c3bb077a3dc4a258f0a841b08347b28ea71faa377c02286251f4a106c44b88050f5209ac12382ef1e853a5604482828c4b521c1448ef88b7b153c2bf92dd08660fba106c20d0c4a37942de8dd3290e0a246dc45bd87ea16f2314c5851b9916f638c83bb0e460ef41df86290a9e16f4132801f04f518a61dd83bf051209f46dc46259b6208361068f4f1d1e3e3c02286251eee106c1ef88050f52522a312d48705123baa106c3af041a3a246cb8eab0c52189474a46298072161402b83cf0476106c2d083df0ff620143fe88070f3e1db4a4146258072365c2c28057079e08ec1d794871cfa168ca37886d0f36165c2cc861f0c5618a431287310c063a6c432883d1d420f7c3fd8805100e1db41f8942900d93a861de83bf084a10a47508df70986022c23984150042153c132546fa90e39f42d180390b0a015c1e7823b101e1dac401885b07e201b444b8433091e05cc212946f1d42130c74d84ad0c561a2c3cf886928a5321601c87a71006225c214841b190908362c280570e46083401b94891ed6522c14487a70f463b943b592b9290e01ac2cb844301ba18042265489a91e522444b548f806e161402b83bf077220143fe876d257201ac2cb80dd0c020b2aa44c037291210a420d948b190b161402b87a10f4e1e8c403876b2572216c036806b0b2e) (ReplayFast.packedGroup 6 0x39b42938529095614b47b48d4f150e357a54aca25067a2cf40c885250a4e34dc34d82231cda12ac7b48d2b1a7a138454a4b3d8d36088c19e85270a4a06442558e6d1ed21dbc7d483f7083235a46c08a958a5a2a1e2448733287d2a060e980b28edf149429492e729ca38ac2148fd88d3714a4293852515022a1c59e8a9480d314a42268a251a760cf4293852500d234dc6be8737032212ac7368f691ad2360427a84890d364cec29540698a4e149429480691ab62cf469c406981ba378c3b78e6d006a3da47c6805700d21d8c3b68807100a0fc429a83e1116b122423f8fdf29e63ef23b7cd3b0e6e149c29285290ede4b9c7d48cf907ee22d42708d2a916b14a429292e71f5233e41fb8097023e149c7e681d3116a2e6a67cc097023e149c2948d2709c63f340e98ba7116b067c85f476f944a14a46f18d3b0e6e037419e85271c561dbc69384e3116a0d8c67c476f8e6e149c0fe82050bca183443f88590ede4d9c26f84e309ce076c5cd476f8e6e1794306887f105200cc0f1821925c210e402b83f700f201a405387678ede1d9a69dc5270a4a14a46ae8d3b1afe2cf61fb8fa925ce53947158fd908523da2565cacb07852ca69a3860c962309b47544acba6e21fca512c26d1d52149c59d852916520cf45658b3d0bca1cdc306887f11021de43fb92cf16220b0c512829128592b2e16282c7057a2c445128acb0e7608941e180c10fea1fb43bc92e527720a1c9e54bdb900a1db45ed8f38a8c338ac2b394611bea010ca7a83e10ffa4ae4a70868b008653d41f088050eda1e1c993817329d238e41889323001601b46d454e98aee198433186e70c6618d47128e211c0e070408082f70275518671594f90aee518402293c71bf55186a778e210ace53eca74876d100a21bc1f094e108ee1a2ca308e24a9f707f41028525028e076c3738510a9f353bc7108e2b0ace149c71c94f908fa0f8440287fd0eda4ae4a74948d29c153be293852529dd4c260889308a9f30114a738dfaa9ef05cc99354f5891211fc71c8e2129e718cc2c654f183aa144aa77c11308dd3ac631180ff07c21fec40288010f961e1c75854ed87ae4bb2a75c313048d2f6e3fe92b9100a1db43fd88070b0a528402b859717b601aa5b9c21b16e553a60b98da91e72385aa73c579278d5396292852929c716bc20754e1a8a6385a5dacbb509ca2ebaa6fc6c7036e0e02a6ec51d09ee191c29794dba6761a5a83dc73f20f553661af8338a9af4f5c2cb54d580ba094aa4ec07908425272806c28720413fee7fd82fd05fe3fe27fdcffb06264032a69c55505013dde2d88f76a99f113c26f94cea9a31af426a54cf89aa12c42108d2ca99b16c42ed54cb8b62175aa05c2a928153dde7bb8596a993186c2eb54c78b5e104aa62c5bb0829530e1488297232901d61e9810700ea1d2aa60c1930316083aa5ec511035a1462a57c5110a3252b60d684dca947161c02a8252a943161402b83eea29b0a3c8a654918d7e1baaa3fc58727ed51762c28598a83f1eb43a74fbf851e454a7bec42907bd3c0e343941e9deb00f401b8fee9de31eb43d14edf8c66130c9944eb190e60b7442383970ca93a6e2ba8045048d3a1607a80b29d030c647a44e4b821218ac2344e458dce38062bb86648fcb093c3f28db1850a0a4c7008e3f1c5d1f9612786250fca0a1473c8ee4911715dc2d785da8fcb0eec3f28db11c8a0bd461a836d111536c61dd83b9061a30d41c38c428fcb1f941428e791dbd1f9610683bb077a0ee417a8285111611fc24484851b620c643f24db19c960a4c6d84e4ba9423c0c7788ef51c8315dca2e4db19fc23d247df8efd0c661a9c6d894a29c771a9c3314db18a8e198a6cbc6a70cc1222e73c8e40853b1fdc44d424f8c4a3a047448df711163a1414e8e3b049e11fc2448e9b1d6218cc35386630a8e15dca518eab051a39f2127c2f701fe3a241e6820d07760ef41df83b91cf239f41b68bcb183a093c7be8ea71b6222ac99187fd02e64ae41b583af8d16166214ec62511163a14740829d05f2392a14ec62511163a14740829d0c46392a14ec6251d023a246fb8e791cfa0db47be83cd041a0efc1dd8bcb077a307418e824f053a0ee46188df71b2e08dc1d7946901ea3aac52685a304421e64082879d85ba1f543ce4edb8e6a1a5c44d87f70785392e7698eb091173a04176820d06320eec1de83b90fcb30741c38c1e8f0b151ca48475d8eba2012312c6251c9651fc6fb8edb07760ef417193f105ca006407c80270c6a3ac474d8e891c7611fc021861f06221e143f28ddf1d551e163648655111602d43c281b90f6551fe1dd83bd05c60b947edc0190a924a723f2c48900860eec1dc83110da61f9461e8c4f11160e24a3f4fb982f64c8a725ce4b0aca15c47b24e4b87760ef4a56856728963f6a312c2cd1c9615d42b986249c9752bca558e4b1db639a47dc94bd062611fca5fc0451f1d52f6a588fdaa977007c05854b9837202caa5bc019004e02baa5ac027003202c2a59c34906a23252a58c3bb077a512aa57ce4b1ec952b616686248fcb120431087e4a9570eec1de93f0a9530d1c1a88abe9bbf15246ef54a387760efc74a4fc580aa01b2725c3bb077a4fc47254fb184361cc49df4e5f8d22194a725d4a31db60eec1de8fb11cbe392c23e8fc4a94b09341374e4b808a0f341068587077a)))) (q (q (ReplayFast.packedGroup 6 0x7f410286351c8a3b5c7e68e2b03b6070c5cd8b6c80b3031ca798fbd00d205cc29383e1100a1ea425686a71e8e016407c81011cda05240258ea90602091a02cc3e10ff60f947c680c70a4e53cc7de83d30a4a14a402c8d5113c635a406283e70e9601ec03f808113cd01ee29285271ad201a40ab85291aa2087c6d1851b0f2a20ac97986f708720fec696405987c21fec7c680c729e63ef402c807b09722c447d4407b80d20f9410f80c70a4e05cc25686a71e8e53cc7de8da30a3601ec25884370a5a21446f181770eb501ee034821f105a201c06394f31f7a0f4c6d1851b1f524dc477d8239018a01ec233853b0c3e18ac1f88f1f00fa189c02d875080fb031c29384df09ca139c6b68bad0cb64f6463482e902222a1a03dc3d308ba0f7202cc069018e149c0b984ad0d4e3d1c02c8e6d02f6378a02cc0c729e63ef429485271a9e1174034815713a20f843fd83e51f1a087c1e98da30a36149408f807b00b2015c1f4817f0f3e1e242cf875b0972103c7d4407b823e01a429485271a9e055c4e883e10ff60f9410f80c729e63ef41e98da30a361d2c0d187b302fe1e243ad807d00f6279e6c08fa88f6714a42938d4f00d2087c6d18db701764bcc39b873b1aaa0b1467b476f80ba16241f743e5818e149ca798fbd07a614942948d6f1ad6354c4f3845f08ba3e341eec5250a520f9c1f2874b0f3e01cc200859f082e3ea2063c5270a4a3f7c1ee8f690ede15c40638fa91fb2106420e8fcd1c562cbc28985110372074c3648e6d00862cf434d8fbd07ae4bb42c68f1f0c3e392a34dc6211a7a1eca1eecf691fbe2cbc69383dd0d363d1a6c0d3711df5349e03481731afe3f7c9a78621027215c41f1880110e6193c6c086c91a4e3f326c0c4b10da236047d4534f9fbe15c41f1880110e61fec3e588050a4e14947de83d725da3c7c9e58ab38c461e1c2b882ff108e03fc32a839705b9223e41d877c87bb01a40b9870f0e3a0cf469d41bfa6c64d9a09cc5251a5901a65888fa9111e16847b4841b00d23f3409c8fbd096211dc55981bf1fbe1884234800f000a102c3dc889c837f0f740df8ea89567106c2d088311066205c400840b000622721eec57b1ed201a47e681391f7a11dc5888fa90962223c20d8ab31bc600e41ee41bf8526223a09cc0691f9a223c5888fa91ed2106c293852507ae4bb478f94ef1cda010c24280ff113a20143c38135027206fc17f82fb1c563f7c67c8ea8965f122423e8b2f1cd901a64478b111f523da420d85bf00d21c5c38785250a22144c0dc934f1c56074c73686eb008622d4a79889d1a5a3ef4402845f0f0e04d29a7c297111d1d563aa88009f2b15147ca4b3d86262cf2447c5270a4a223c7de83d725da53bc237858d29e63c7c73680f90c3e3f7c17f8e4b1f9a121c7b485712645392e17f8525287e14442898f690d9206e42b88655269e211a447c88f1c561494a7a8fdf0c42392c7e685110a263da436481b903a615c423e8e6d0622010c69e813c9c9753d47ef8b111f5212c423c8e4aa9eb3f64a788fcd16223ea42588e4b08ee3da2725cb111f52149469684191ed1223e7ec8b111f522acc447857729e23f342108f69007e53cc7de84b108ee0f76a798fbd07ba1fec255882d280a392c78f54f18dce349a447cfd9111e3f34a7494e705223aa2a74c09729c307f4102852529e150fe2448f68911f223c01d943f1cd9223e7ef888f287f2c447ef94ef1f7a11e47d48717299d223e7368f69090e06fc5888fa90842223c3db8f1f100a357c3c38fbd020204d29e5d4ef1cd94dc62928529012a16ec20b530982224b8631a82e89b0353947ec4d378a4a144a249c493092210dc21a92e2965f53bc7de4ab3965e1b245598d278a4a1442597cb2f00d2149c2928d27163a2c6c2288fbd0b1a11c4a7786331e3e39b47ef82ff15b5349e7ec8f69018f1dbc20d8fa8818b0314063874a965f2cbc55985251a4e2d143738fdf1ed253bc598847d1f79349ea728fa9165e01a429494ef1a4e11447de4b2f8a4a14a4a728fa91a6e2d1459783f7164934de73694e51f522acc29285290dce3f7c7b484891662349e58d83f7164d2ace5598fcd0a4a34dc7e685251a4e2d0269bc4e51a6d33e62bd92fe95673f342928ab3168a33e45a54d7f8d164c9a6afc5270a4a53b26accecd0dd1328621383e295671c5c38781fd040a1bbc6508ab31ab2076c0238ed71d520bd478f8d5d822205226acc14715673f340fe82050a4a39b40ec81c1156534f69a786549a771aac9934d3789ee2cc2693c4eb166533e62708b3899433f342928ae315c2138456e4ab3956a2acc2708ab097370c0c17683011cda3c7c9848ea8967b3b5c7544a8783fa081473681d725fe2a1a588c5250a524b9c1ab94e51c563bec1478fd8952b03249e54a87860e3aa2034c5270a4a2a540348fcd150e35f42748d38950f3f34293852509ea138469b4069952a01a47b48a870a4a144c2888f4704161c3c29381fd0e3a074ca778e2b1f7a0f2423e8fdf0dce3f642148c5319d60c0419f8ea91942099c19c4a959ed22a547d485270ede34aa54ac5250a4e35a42948d4f07ee34aa543c8b51cd91a6e0228b1080d301a4163869a944b040431092e88d37149c29285290d36356c6be8d3907ee3ea43b78f688d37289434d8529067a149c2928223152a349c6ac84e30322) (ReplayFast.packedGroup 6 0xd1c5a28cb704ce5362346c1fd040a149471c8e0d03b61a446c88d8b09ce2f1a2f4ce670a8239cc2f48e770da21c5c38786e900b21c7434686cb09c209b472686ab0d2235ea365c26d1cee0164387871d0a4a393435586911b151a361368e7700b21c3c38e8e4d0d561a446c845e9802233e46fa45418022539c76b8df480b7186c2ec4011802253942a0805b00224dc41478e4280b7150402d801126e217a41478e7e8bd301642a0801129de4dc42f4868d051e3bca346d3710c423b341478f048bd34dc42f4856326e200fc214828f0d1a1a2c993817307be36ec402876d1e723bb2346c5630d1a3b3478246b5a7ae4c2a346d4ef1de60f3423e88ad100221cc369864e8bd30a3c7744541802239cc02d8eaf0a4a14a42078547278d12d62c28f92886f009c0a1405b8022016c9b88295050e3c0202dd4e50023004402d80590e1e1c7414b82911d5e012c125826d1fca3d2c35583051ba505fe33888608023016c00884b529ce10dc14894ef1d3e01642a0828b1cfe17a40bf8eb5100211f431088730d1a194c1d3864e8d1b1a2c34880691d0d17a62d88717040a1b9c2bb823b0baa0dfc15e827c8b4b161c2cb4437886e0a447464437848a10da2a0c5690ace15947468ecd1ee912d601f80331b9512ce7e386911e7511862d8828082ff0f840bf8f9d08fa3ed222fc5851d2508ee31a8e4482ff10741ef4139844a1cec1e192d1234d040e3a584610f3d016ea74801180b205fc0088e5d1cee399c729809703fa08140eb805b1cee399c7298483084204e202dc3e70906159401f8ca1100221cc3fd880707a2364c293851b0a4a12c42598e6307ae4bb4723823b0c46040c346868f0f3e16941ff8865107a117c24a849700b60fba22fc5270a52356c2738ba687cf161472c41038c46194c17982fd1c9a09b471e406983224c9a008c3e702fe016438b870f29de00441e68567007e109c03481031f3a3ed423b862107c61fec204879f046a3a64a7386e91f5e1b444e644098b0a3dea081c427007e01642b383cd29de146c03c84b51b3e3f1c22f848311561fec40287fd100e4abc3b692b9081610242598f810b0a015c21a8102896b109c01f8477293a1ee41f1445fa9de37620ddc68b28a501a61f3817f00220164a77853900d23e747e385a50b4e3764213803f0ace120c1f187fd257220143b687fb100e53bc6cf851b1f02015c081c3f10b3201b4346868f290250a2034c54107ce05fc0088427007e01642b3851b08ee0f8c3fd8805100e20b43b880691b3a3ed46ea845f08d2003c0058103020e12d42f480a70376037c6db41bba7ca10e2053c427007e06ec07080a688bf109c01f856708ee0f8c3fd880708be12d6a508f7a88bf367421384770a3634bc2f486b5084e00fc2b3847707c62004439854109ca193c346868f10c22194428845f03c614ca22fc829087101a61f3817f0022109c01f80590ace11dc1f187fb105a150429c80790b4212c423184690016117c7f294e71d6a37bc3fe92b9100a1ea43b68427007e159c985884f0b2e01a40368731069e3a3a22fc54102fe0f9c0088477084e00fc02c856707c61fec41684b108d2118c005880110e61b2c2b383e3100a1db4348845f02e606440368dc488bf1a442928d3f28722c7222ec0c127f10046a7780591eb23dd47af85650c4211e422f86cf0022168425a845c802312c41e8949d10321d64419879b002211a2367c5851ea512d628d8d990b4a0164346868f0b4e1c1c43d85a10a7200f423c86210aca372c25a882f2572182c2cb44b58b4a146c2d38865107a2164258842100f21494294846308d2002c0ad8107093201a429984931ac101a60dd80e100d2029a22fcf7529de3d7c23c862100b215946cc851b08be3a3411a84b50a721b2c95d88868d971b5432744b588f212c4310856507a2527440c875910e620cc3cd864f08c611a42c085830b0a1b2c367815b2755117e03c84210aca11e4258862107a2366428d84b508c611a4008815b08be527440c875910e61e6c32785810b06161436586cf275512d641888170816117e2d094e71edd11767b78437a9ce3a321fdc4b509664b8a1f3c17f07ce00fc7b143e79fa653bc7db80590aca3e8403c843707f63d8c23e841d0a4e14942948d2b1a5a34941f1845f07fe0f9c3fd443780f20f447e980591fa2108ca778fb70aca149c2928f631bba11f444b8d2b1a5a26fc21b87fa87f708d4a738ea4834716147c3417f82fe068c1fd443788be1d2c7c380571bb90f9e95783d108121d2c1f38f8687f73b341488ea48347068c38b843708ba0fea0bbc52509da05da1fdd4f307f5117623b94ce886f1084a7980970e2e07f410285251ebe12c4a678d3f09f2076c5ce43fb9d9a0a4474f43e98b6217521f2c73726d50f769a3860a83473b341488e9882ff53cc04b81fd040a14947338e5d03ae398c258817f175e11dc729417f9cba399ca798e630962108438b94cf0a4a05de27c8d3e818f0444174407f864e4a2a03ec5250a524b9a03dc5250dce145a034c76700d501667b480691d5201641498fd880b3031ca798fbd00b211dca788fcc80d3031c02c88b51d9a39b202cc0c700d2016402180451cda3b3475440698ada15d47ec8ea904da082c38e8f4700d23c7c19b807b05e2539c736407b9e8e308c18c82671da901a6063806902e6)) (q (ReplayFast.packedGroup 6 0x160e1348ec48b03160403f94f31ebe3a7c7678567008609a425acf3b023e376499684b48b0301fc23f847b09023a347628f751ec609a429ec53d0ac653c47b7453f8af638ea29ecdcb006a047c9968f2d096b4c9c0bd868b262d117e1868246824300d4a3740c58e1e149c38e932d13cd01fe764807f04ce3a4a03fc12107f201fca778f8080ff04840088e171ba200dc2b48235009e0f4c03f8f990c423b24062879f0f421e22062c59f0d9603147bd44098b3e16843658eca80ff0f4c7a9812108120fe46e880370ad222ac1fe88050f52091c03f82931db110260088e1707f21494a778f811ea611dc0d18f86824304842048f8108fe3d4a204d4f31f3212247a9412182423744a2b8ec904d63cca090c10101fe04847c0863f1e250f9e2b4830728ae002c79e407f85ea0c04789807f1e650cc69e182468243149c29280f9020211d47c040c58b520cc47764051808253aa027c5851ba2013c2c280c51f3201442a0830f08bd01462c280c51f321b3c01c804f1b36160c29a853b0a36122417f83e10ff6201441687870eda3c4c6af8f8100a204043c040518b0a03147cc804f05fe3c4c6af8f810d9e00e429a848907c21fec416853b024211a40bc85850d9e03147cc804f091204840288d9b02ea146c2c1853b007214d41f087fb105a0bfc7898d5f1f02119c24c883f0f2a20ec3fe92b90b0212e425d840910c6539434784b50c0a1672028c0390a6a0f843fd853d0a7e01443a580bb1b6d03162c280c510620f9c35386cf0072366c2c185350a76149c28d94f3095a3e040b9847f02020f843fd8805105a1e1c3b6878188ce11a409a819f00e201b410a805300a2223c24c40c58b0a3ccc06287808b9b4a2c75d40c58b0a3ccc08f932d02f616142e68f990d9e00e46cd85350a7a14fc292852929e64c9c7c0868b08fe04041f08b33164e2cc43fd88050ffa03143c3876d257204d4036859d033e139c02987370f2d1e0602785410602117a2e6c04f06120c2c3c0404f8d9e16143f4804f091211fc2e68f98809f1fa40218b2f08be16142c3804f04d23b22597c5351f1d1fa62c2804f0a6a15041fc845f29de20c40228f811f3211f47c747818a82117a2e6d4f31f010d563b2878085bb1ffc3f485cc8347074c289404f8b0a3ccc29a804f1abe37440d18f810d9e040423f8fb883470b742c28f331ba2013c29a87170e1e00442a083f91c2e117c0d181112516011c01b8173062e052c12381d30f4a1f9c1aa868b0cc20ff437742dd8b0a3ccc6e8804f1abe14d47cc8b1d0a82117c01b82470f4a21cc16e86cf08fa3e0258ec70f0e3a1aac588c527023e4cb425642dd8a6a14ec72f404f8b0a3ccc02783e71ba205ec996870f0e3a4c9c3558add0b0a53cc7c0847f0d9d013e105871d066e161429a853b023e12cca77845f0346374401b82470f421e9c3e5876b1e263e0408482dd0b0e16142bf811f0966117c0b98dd1006e3b24036804f04ca0aa41b68eec8347161408f84b308be004470b8a87034612d458880450d9d2c4629a82470f4e200c36785350a4a14a41ef841b25ce1022543c70f0a4e1c744f3c6ab0959278e951876293a304444e6c047029126fe02a85990f56094a45ac08904fd22b62d88330910f53bc41883011e750ff600886d707f920c6353806890570c0417a8f088f671db440841a38022068c3b3c6d71c25068e3b3868b00220164292946128d601142b482470f4e1e8c40192b907be166420494f10832068a3cec03700aa50f23b3c7671ea601646e580370ad2091c3d3876b264e4a9c6e5476780b215a41fc94ef002214940229461048e51ac3d3876b10060f7c1f094f10ece11dc7c3932702e63ce46ee47679f6e10647ce43fda8c2384a1fcc541002201646fa8e3d0ece39cc1fe83f88ea315dc33143fd8ad2394c02283fd0ffa4ae42bb87b3050a390a36bc5290c361d421fec52528d639741ef841929e2399a1fcce77002237d43b38e7300b2150471e85691ca601141fc854907fa0f8440287a90f110ff623e858d1cc50fe671e80451cee1b5c292946b1cba0f442b4823507ce149c41883df07c211f473183d725da11bc72380f9061e0fe442f879d25720db441543f98a4a14a41fe83f918c120c6292946b1cba0f442b4823507ce1fec3fe879f257216a4415ce430f6715a41f38f768f130c3c12347678a820a4c71e46cb8a4a14a404584168a83150467c826d0d951d4607a844c8daf149c29286210c46398ca768e468d97016425985410e1e1c743558e771c9a1a44292852925ce397476b8e731cee1c5c38785250a521bac3698d671b160fdc6a644b3896615042f4c1d31a6d15060088df504da0164105870f0e3a383413383391bfe15043558e390d22150471c8305057d1506a778e210a4e14949458e0705da0c646138c2508a2308a259c7170e1e15042f48d590bd21504259804b04961b2c7f286d71fa51b2e36a86d31fa112ce2f4804b00220164387871d049609b435584b31fa63d0434882671e82082c38e83391da232fc18c8f190d1b04449c593c689671c3c38e804b049609b435580590d1a1b2ca7787510ece12cc6c884e11af51d9e25880590ece01f47da47678d2211e46bd47519e7601f42588f368d9707f4136870f0792012c12585251b16345ca7784b30d963d3423c8d708d97082c38e852506a2) (q (ReplayFast.packedGroup 6 0x40626cec21f0ce20554399853310aa1e2c3ef88950f12060417f86969b371724052905e9b3304b45384d958ce205549714d938e66087c2994d8b8f62203c9564d81806a40426bfc12d030135b6961806a9ad3095c19c48ab84ae22aa6accd5922e6107c8b74d59883610948c04d55807201ac6a8d2eb112d353e99d85329a6f06ac1bf4d2b86da47ba693c803107d3496692916f084641a2692c429083641b265bc0890161328691e9257083a433a642c03918eb0154a518c6993c601aa630c22903a930ee21e92dc978f535c1ef4bb58eba0f7a5d6c09104fd0ace159827c974f0f34950469b89021a6a3e9c30b0fa5061610f81849737087c9794b458aca397a201c4e108052cf639494dc860f0c1c79e461f8432187a2c0c2230b01102602084089663159c9af4b2f877641ea58ec03f19412c4606493ce93cf06949cb496184424ee2297c51d0a5d218e2ba88628d9f05ac36741778a0605da455c16329b1226e0228ef4911f0f3445544b3823e12ca443c5252525218e02283de907f159c44b47e9898610520a5c00902951e2633883228f03009c00c80f303a202ba26cc1ad09b11b3e12e83388d97161c129468f8c720ba2329c529019e083a313c21d0301187e27393668b9b17342fa8c43024e2c3a2fac13102522b622e6caad16d204b45c6458d8b76025428784148b0717d42af4581817e4fec9b2453d8b8e1cac305450d8126132c20a44bb81120a02248c4e326c9105e11583c8880722c462d852c87fb0d1c1a28b4887e31ccca0e42c18c460b6a0d1c733043e0b04a1440f986260bfc741400d801a03e474681a30522384a0ddc6350cbd068e00681a30dae3dba0d1c00d01f20a4c74640f984ce06ea03dcbb5176100360d1807b001a159c1f8854101f2010c080840307c220143c384171b510fc60d1807b001a01fc2b3849100220ff46fd8e3307e2011418094708923159c07c804302020f8440287870f5210246fd84178606105a201c03900fe159c07c948f28dd0fc62b38da91b6a004401d840901f230ea0d1c00d03460fc41488e0c87e3068c022856710620fe407c83e1100a1ea422f41a3801a01fc2b383f11bf6150407c80431b520f8440287fd0eda4ae40d143f1802203e41f88402882f06f409d4403809e159c008803b07c21ff495c85990d162c421f8c07f009e159c008803b01f20f843fe92b90b32165c39888050eda1fec416880700f60404321851b080636546da805729423ce41f88db70bca05d40bc8491283a0304448889b0f2a218425d862708d1100e13481ba8347013c2cc868b29ee3ce203dc00d29e606ec71081a3002200ec03f856701f20f84402876d007651bc6ec400d80fe159ca7981bb001a01ec07c804307c220143d4840304ce3a7c204c307048d100e00681bb29e6068e1358f3a80f7159c2a083f907fa53bc7e18e9f008a221c1238c851bb1003603f800d081201ec1fc83fd10623abc7a58301082d01ee204800d0086159c07c83e10ffa4ae4400884d100a1ea43c38097009e14942cc868b0a1a51ac2bb807b034618d432f86c90dce0c34201450d80fe013c2b3804301f20f843fe92b90b32165c3988bdb1bd1100e74c8ea5080612c420c850c80f7040409d8247037201ec20144178ace149c1fe8eaf008a091c7c187a70d161dac25681731e7237a2204c00d00fe159c0dd854101f2010c1f088050eda09a476b8de928de3d2a006c00d04d606ea201c1c11d49068e17b830d1d0500360dd826700fe159c00681a307f2010c1f088050eda1ea422f8e8728de36d20d1c567034652fc20180391b69100e2b3804f07c220143fe876d25721664345932702e63ce46da41a38ace013c0d18e87080610941ed88050ffa1db495c8599069e36d401c8f38834716fc2b3804f0e2e1c3c022840907c21ff495c85990d161bbc330400d80fe03e423b83f903460034201840906023d02204c04703a6206c4154403808e3a1c75281d302960bb40888e82834700e40228db4801b11dc2b383cf009e149420181a3100e10243cf800d07e211444b044098a4e1494229845718e9068e29287a1048e068c75244038ace167c2d086cb1d32091c6428dd4837701fc1e7804f04161c740dd80110a820fe46ff8e7b29de08d42b48ecf082e14f42c0883106724a2c75d862b1d8a100c1fe82471db21e84204879e8b033b7423e8ec48a7b06ec1fc85411cf6105c2b48ec508063e3a20bc417061e3b7220bc20b0e3a20c475f833905de17320ddc0f900fe3b14201856707c21ff495c84170a7a06ec991453d81f23b14201856707c2105c40287870a7a0e9409a453d81f201fc76284030ace0f843fe92b9037705cc0dd9326896b4c8c32981731afd105e2938525020203fc76794ed1d75100e02180450a8239ea07cc581061a03e4a798581008215a403f852708063d7c6e5847b048e3d8c3d3853d0ed61a9c7758f38880753cc02085690a4e11fc6ec84b5048e1a9c3d384ad0ed64a9a07cc581008201fc02785270a4a14a42c18f75062612047af846f0b1a03e4013861f0aaa105c7ac84031b95160e2c08041023e01fc02785270a4a14a4244933307ae4bb4237858d1e4e03e4013861f0aaa0bec20b8fb51bde100e2b48235079e015c12387a1100e1d2c3cf8403294116062c085831d1a122475a4583963a160c24482691db9) (ReplayFast.packedGroup 6 0xa4c832484b8a121ffe42587fea10f13c427e8d6ea0df5454843914f051641bc23e9076a10f0a44142908708fa423a9d0c575008a4e82855c4812155546e674839f17315456a8d9514a4c3498423f9138aa370a141489082aa23546ca8890e0aa3711f424490d88caf15c4021848926aa195a1eec73707ba3afa9abc73726ae182a9b6d36d29ed546678184acaa2f0a4484654eb8ad2015c9554efb843204a477d4feb9fd60a3c14a900aa9bb53aca6e45ff8bfe41ea9b6d36d29d154568a5828b20d1453e8ab914b08fa453a0a6c14d298d544e0b784aca64701749745187a30e436c240918ea32715c48c952db80aa015c8a05103a1fa442c23e9102a41f040423f9322a08f15b42b39190a07f15a42b78575247140e601c92daa0034004244847f241d4006900848123f13ffe81c8fff200211f48035039a072122423f9046a07340fc2409038aa2311fc8c5550f8c461952a86c6210ca945c68b890d7090245e27f5cfeb05123fa2578c34715e1542e14391d6a01b3fd48069016aa130154955c0372556091aa83d177050a4722a82c05700aa46b2a3ac63f28e954060208ffea9bb54045c853cba9ba4f2aa81d2e5152954061c98cc8a9ff139c696546f8692324a941c34925052de6a378b78a6d71cdc9b553e58b9253a29e5d3e5279553f61c98cc0a9f7045c237546f86a251ba9b5c5c926d5493e1398a9487fb0ff4927835115f153e6894847d222153de39c83c295df0d1c1a88aeea68f4d1c30454f5843e0f9263ec21318f953c639d937ba6f64b3aa75c39f070e2e026ffd3411bfe4c7aa74c7390c1553769f2821d042e2ad25bccb79068a2ae2a6dc42f103e214a927c3fd19712d465a88345197d3e3e0cb8f8e9a9f1ccc6a783f0985b16cc21e840e915f30b492788af0856109c91454d9a57a3c0aa6bc05d04a953561c78391172d518639a94609817030405f8c0aa2df13a48b7429d853a5072a67cc4f06863272663c6af198d527627a848ca91f0894299548191121b62a3ac11d08e551c6a38947514f60d3c50f547586960d345165471857e293c1a88a18a80f0d341a38bc89beb0cfc5f54a4b949637d453d4a4ba80e0d341a38a4aa80f501c15f472182c61c8272fc05d1cbd298e531947506a20d2452f4a6394f628b41a28a629e971c5438d8f4aa8df2ab41a38aa8a8c31ca468e545782260512a1fc41d222950f66228c31188e22c462154398c6a0b9a61ccc391896332c1c78b92a7f31ccc39a8d18819b033403153f395f60d1c58a4eb99db23ae2390c0610e414f961128219043e2ab26f1cde318954f5e066816b00c517fe2a285fe8047008c00f801504ba4a5c03153cf85ee476a5c3c38507360e745c353cb9626084c5c845ff8a8e17fa9bcc72f1b2113ce28384f31a7d30e69bc8b71071230e29bcc39b070a2e0a390c7230e2a1c843869378a75716cc20953a7810e021410753978b6a09fa9c5c091041d4de62c58264a6c72ad40988ae2816b011c21b80b4a69f2da43258b8c9df713e477d533389f6139462a532d89ce067c3cb531786922f22979c5b504f94bb60ab866f1ff70d3c7fd474d8cde055c3a68698a5d7171c2e48c5ca5870d241a88c98875b01241d652bb84860cea0dfc72d037d4a86a6f8512a52715442aa85fea2df148c4f386b722dd4a0e0aa86711e25495e1a582be975b0df45d6837e9bff06cc13f477d9bfe1df20dfc21f025a13dc0df51a7843e2cf28c2c5ab0ba9460611f8243066945ce2da88b4a2df210c433507b8b56175a2c1c5f90b0541b639486470d2d406600e802901693fee096864b1e25224612c80628fbb1f744484fe5808e05127efc1cb01693f660ab81a3283a1204a1a4fcd8d6e069425f4fbd835a11ca7c9c72d1f253ee60d681d69f6b036c1074fa9843228da799c7330c9613d47994f9389f614aa7c7c44f09b93e36046827e9f074fcc5884f7ba63213727bbcd4d0c9631727b4c21f09ea122477d4f5393ce4e9c5884f4b89ba07fc2514f47825a04a45a94f3d843e055477d4f378c9a0afa459c16f11653ccea6d852a9e3f143c9c14f138e9a1a5a782c7330a653c06013802101b53bee9b1852c9deb05bc19d4ef382ba125a778cef31de22dc2779c127025231ba778c12d1765381e1ae86aa8f67015ca2a87b300d5367e7038d9e9ddb362c70b4ee98e5a13dc9b34edd88a2125a76cc351068a32ea329c2290ca53b560aa87888ecb1d943a744db89b613540d893189d771ccc75d4ecfa6d2189a765c66f09313aee10f8eba9d931cdc2994ec589d2345275fc7370a550c963ef83249d774de4a124eaf874a2e4a754c58527893a6602283e29d271c8c390871b067639fe1b9820e9cf719c41a486989cdb4a0c852909b0836427272fc58907e5392e20d889c9c8b06dc0d784729c8721a49518e169c77385c77882469c5705bc19c403d806e00f47fa4e218e2a1c3437740e38eee038a70bc58929a9383692990cb083a48e2703c2451ff6401c17d90269bff1f7c3c44df594be0d0c52747dd8fba50aa50dcdf51bfe28641a18a1a9bff0d241a78a4a9beb298c15f8341145937be6f7834f06862bea6f7ccbb06822d326f1cb15069e347a6ead17720ea10748c24dd39a62171c69a4dd18b8e33d26ddc1b7070535666ac918522ee10648c64da380aa35523d5c58729461eac2cb4d9f9ff6))))) (q (q (q (ReplayFast.packedGroup 6 0x4b9443a860b0b922c6a582c27104e64f645824bdf84f602349c54b458bce2ca639b8b292a692b0639b93d4934f08549d24975a002440a479d5451e6e3dda478d4751e05211e4d589a7005d1f4647988f1005d1f2e3e5925716451f2e1a6835115b51ebe10e93ac8f3316bc20a477f961632441a08c3e8b2b36c46fb451b8e26128a25ad075050a4232249c29720cd119e1d0838719a90b6e2b685670ae249a216cc56723250b5e2e485cb1af10b4e2ab854b0ba50b06120952e84d319f419b4255a77a0752129d41f04a508269b48180807700ec7448293050a3dac71f8ee48077083401d8f0b04da3d946e38f290b0e015418c82550f5e1f44134820905ae0b6407f86231c9e3b347b84209841209b4794803b1e160bcc67c8f7084d308241068f650b0e00ec785826d1e520c646e3805504aa1ebc3e882d319f23dc417982c0841308347b2858700763c2c1368f290632371c02a82550f62082411b8e0f2932520c13482d30eae0f447aa8273290e3b92169c20d1eca161c01d8f0b04da3ca418c8dc700aa09543d7887305a60b5407f8e4f1d9a3dc43488565072a1942134ce0f290652641068f650b0e00ec785826d1e520c646e3805504aa1ec411b83bb0e220ef438f89750eae03fc7278ecd1ee21aac3488c8e807700ec1368f28841309b410683bd077e0ee4794820900763c2c18c838717c100ee10683bb077a3b0431294b129563d6ca418f711c9e0f4c080848100760c2c6e3823700aa05ec3bf42099e52083410483bb03f60ef41df83b917be2fbc18c83451e162b04a55819482f308741108a28826b2e6469a84ff1a5d02062c383190b3221a495187cb04aa002c16d405d826a3d8cac38ea50a82010c02c856707c202043fd880110e60174768813d1fa656145a282691e8101767b185250a52017403984111f42107420d8fd0826b561c75285411ec6399c23f95891fa502060408ddc80bb3d8cac38ea50a82010c8f583cd046e1d2c02e8f8681033d8c02c85672b0e3a942a0804307be1fec8f583cd2b1602047d0937100fa3bdc712823900ee1d2a040d58b1ec601642b395871d4a150402183df0ff64a8c8f5804f079a368428d8135027a08dca1d82530e9635540ba8179017e01e40408798826b562c3fe92b9100221cc40287870ff620b44038f632b0e3a942a0804323d6016402785671b42149c7e99585096a211c09a8f1902e605e46af8fb708d2119c25b84b9095a1a2c7c385950c9e0fbc3958492896b561c75285412b1620143b68f63008612d4093806c896b3f4cac2880110e6561c752854123d601647b1856709695626a798fb6a64708dc9914e67891211f4ac48e66ab17015c7c35589a9de3edaac3c29105263f4671286d71fa147ae08080ff23d55616311862123d73c646af8fb6a1ef47ac87d847d21ed47ae244847f23d54b46a9a92d129ed2746a0481ab261e27440ec4839908620e2ac1c3bf0bf61c920d8c1b5036156060938c6caaff15dc2e9435d86ba105aabdc1b7272211c4abd557d836e55ee363837e86cf0d9c11783c8aaf33f0423f8f6c836306c40175577a5ca4ed2abac207094555ce35e84dca72306dc9c855718d821b0c2af53138ae24c4a21bc017086d55be16380b2aadb148c28e8d52aad7012405640038a46147c0015569916a0a6c77655678a3a34baab2c03f2ab21ee41ef46138c261c92ab1c5230a3e020c2d4840c968b0c2c5a255618116011c0584407811602c2001c80b100e205c3fd840700060f7aaacc5230a3e5562aafc4832ab7147c28e955aa62711f41f093132abb147c290862108c5556e3688508880b148c28f85a108090fae291852107d5556603c8406aaaf4c4caaac51f0a420404232555380ae0fb2010c02104ba0b8aaa8c5a108154fde019806aa66b201c43485c9292d1df62c380550ff64cd495193f681f703f407d80ff0ef9553e32c865b0b0555361de867d0e49531604a94c4aa9719ec355526fa4de09928add15b06260bf487a515ba1ae0bfc8ad55498c720b924aec95d13e2284c325897292bb3cdc4f7864912b9551e89991150832449279bc6471e6d18de31d86370e49551669a8c510c9234caaa1c427107d5506318862f0e490a761108735053a0f0aa9fc57b0cc954f635784eb0db14f9e10a93e6a68703249a1537b8e764deaa9dc6790cee157aa9cc5e711454d363a1934d0cee196435542d185a20c8a765c1571d9554de9b494f6aa6b1cdc9b040718e624d8442a8857112a21ec34a806f8e021832000c071000201baa99c571108e188c69e5531828204fc1df80d1041e06a49d7552f847e0adaa96d30d056d54ae13581948f83179c30587c105493ade29183b70bd63adc1524775912a1dd2a17d42f01cd48ce0b181948f0701041238783026548be919847b245d4a369468399070e30d2946d28d18854986930923aaa530adc16555278b6e103aa92c5ad0ba9548e1b19521845e4c6aa8fc26b06754dee112937a90532a549e688290f8d04f60068058826f04f40028136aa3b52f46308518a523138494850478aea411aa30c73328c14fe639893f89dab0d2476a443b8bd610ea159c5b50565213e01b884e9e3f1af478f4e2b8d0e38aa61dc5b318750fee28f83fa82070f4c08144938a46124aa8ac9f713fa11444f6550b8b66103a8a7d1912a16432a832c297051a) (ReplayFast.packedGroup 6 0x112c491958f13fe067c4a18a0713de272c27a943b217e04c415f558f92460f541eb93910726267a4a1c923014a272a46cc8d9140e272c4f784f5044614b442b85dd01464ee44a19259285a277aa5ec3d507ae1374a5e84d4a5634ac4a2e558d8ab6152c32e89cb141627bc1eb8a1305a614042e2925b246a11f4933558ba53a09baac4c0b901cd522e060948a819f0f540674905818202fc48b92591209561e95288ae908f0f5c3378846ab0b0b14507939b128e0b0c50488dd1583088c56055738052155c1d0939b04fe0e3c2ad802d072a0eac4a789090356504c1bd870905ce0d6c20b5483a90e247a4f9c3d70cde19c4a4149d58a42147c4f9497b87ae25ec78189d4918b0f5c46255458e660f5c34b83f1108f19c4423552f87ae24b4781893aa9b30f5c337867127d9535e1bd837d03ea1c241e4548193e63c0c4c04cd5a902214a43fccd510fd033e0678442a9ab17942f389db24b224faa45c3f7270142e685c84290c364922a32c0a10b014da62f389dca68f08143924d518cfa0cd24fcd39b127126f60d5837a88d7148428f846a86a70ed41d883529377004c40e840c81c7088c071852c936f02fc06488c3088e256a4d9c029003a522a4d8c77d107d26b623e8f76931b179c2f2893524b226f24abc5e70bca277c92c89429267354403644b1896251922c4c58929ad244e2a585570bad232e355887d8e261baa423c9891e0627e2414c3b5076e24b2412c2c5071d1bd62f3936a8c3f17241ee45178052155c13f93d8871f232c01680250052007422388470a2e26ec1ea83d70c3e26c49c88887131a244c1c789568c3f26b44d9851713764e6c49984e307ee2c447a988251046263442188510c3e244c9ec82711051187e43e86f50c3d232e9cd82cb005a0094014801d108e232c22289ac935f0f541eb9572919726cc4658223273624cc1ea83d701464ee49a3877304e6208c4c68b1126d126ae11180e68a2f145c2e589aa8a2f26bc4d98517122653549ad89b109ca1cb44db852b10a62224a6c54d593661cb44db84df135e5354a6cc6d90c9a255aa6ac4df13661cb4a5fc8a910b214aaa55c22327f74fec9b353fd8bce0f729b8c5e726ad26de1ea83d70d624dc228bc6c90a2e186c16945178a2e52ac9fe8449136d52ae4d982190e5a26ac283939b12660f541eb89ad26ce21444118b11295626c228bc9ab03721b24014801d07aa0f5c05788af0a2e52ae9c8839713194ff64d5939b12664ff422388caa7370aec9cd549984464d5aa43c3ab1411520e4c18f0313e923464e18b1b1e0625e2462c8c51e062342a2dc7330a5550eea1d8a070e6e282aa1dc7310e662812a0fc22b26354fb64858f0312354f461ea83d729a14eb62f283e4a74b0a5ca16539b857a4964226445582b6115424b538b8bba215ca9a537d8b8a182a92cc5fd24b14dc64c686af26d34e444d8525987aa036422151d583fe07dc0ec518da4b211fc89845f187aa17c422146f3a3aa1bcc8c651d5850a0a4c8ea535b835a4fb29aac50109d2280a99ad33526aa186c846535587aa22bc4e0508d8a96155c1ea908d13814d1ea16939b15294cd607a8029003a02c2962c0d925894b7e15c827ea59718ec23651eb8b8a4d5a6eac227282934966928dd49f73089c7dc51e18a0a2e7a8efc5770bad47763518748a37346e41878ee4a37346e487082f921a546e617b831122c1464e39284cd1e51457e37286df0e49440e28b88aea11b175c4574baf89c613f427a8bae9f5710a420e8faa9f6b16ac2d687249cff4e9c7da432d865a39fa800cef1156e04c45724afb95f640041a283411895411e3198472a07f40fc82391770ac645d2812c6590cb6157a800cae5067e2c525f5c34117d53f4e3a0949095f730ac57d834b19313f4613f827b0b720dfa32ad3550ca93ede86e82f722bd3e8602183de8197033c06584129f0f159c2c38bc6961f2c145874f778aea52fa7b8c6e72afd3dae2e484fd26ad3c162d884ba90ef088c78246078db221dc30340818c460bcc0404137a6b604da77ac6871de91ad635a883e9ecb130ca3a485f845e48ca2d1c0570b0a0f4c0198563047201dc2d1885f0f3620243ab845528a93d6e21490250852477421491e10ac64cd47ad4f63a9424b1ca514f5b8852108c8ef94a108660d5c14791b89eab16dc26484149e8302542dd827e9e5318dc2394f19811e10fc2084f0b899607242894469905a11a277bc633098611ca772c30d05ea43ea768d37d01c93b0610a80a1277d3a961a2936c86cf1d141b34e89a9b21f3a733c5470aaa1992727c08b25492e1ea2d8b8729aa2dea61ecc3d070e313a58ec483163938962aa8472908b149c9e848278c720baa260c5490ba510e61fb86b7034a279c260884503c6209c21c4db182de1a1c12b833a81d73ae45a640e581ca078c075406f8e621fc43f9889510f601bc34c4b1b876a05543ca44c1a6ce316c2604b059b620b0c5118b051562027c15c8ac91666160427e8b1a9c1f07ac0734df78d7e4bda6eec5671b6d371e9a39364960b0ae45824db1858a2cd2582cb1b15922c1459c82c3058a288c59a80a30e56296c1118b3286bb1d141ae4b05960a0b0c5114b05858a2c126d0d2df1621335639b92ca991f06b478f850f03b255840ed4b0584564c6c59a8b0506ca2cda582c73105722b242f38b0525ea)) (q (ReplayFast.packedGroup 6 0x215c2ee8853111202741c494bd13461ab432386d908461114225899307b350b446440af813a111405742d3813a112492c805303c6232445f8930815f0274029855b0a9602bc169899313ae0f6428886630e7e1afc42343d983c61ccc1c4855b0a960f6432e89e10c8e1abc30f923687b3014c4c9809d0ab6152c35f873f0cc61bb2169c3f705a6078c399852b10ae177407488d285a7112c04e40e9814650b2057c9fb07ee276a04ec38900a6078c1ea83d7013a266c9c889fd0a3e13a4a1d8a0501d254547818985076a19c4295885110ba02bc25b84b907ee21844ee85df019e110c25388d7017223fc1118b1a815f078c1c4809d287628141eb83d500a6266c9c880e92a2a27f4274852b10aa22541698f03015e156c01692250a220b9ca0440e9813a0f5c07489f7140a50ec057838907aa014c4cd939113fa13a40f1852b10aa2254169922d244614441fb851713b90b4e1eb8f03130a19c425388ff02aa0d247b4869681d30274502943b015e0e241eb83d500a6266c9c889fd09d2078c33780e90a56068ca11885511fe0cf441d8835092e12340a7811f264903a6325896e815f0274502809d07ae0f54029899b272227f4490819f071213a40f18029003a1ccc99c851310a2208c9cd89411622277422380af11ae237c05090ad08fe42fa04ec05311b2137c04e80e90a26172416940e98b920f5404e8f1f1226236426f8389122e113406e83d907ba0aec07443d987aa0f5c4ed89fb07ee48a4920924924a641141ec84510f65245e029891707ba145c4cb4917a4b20f5402985570bbe179c221893126a24f62169c3d507ae4e444d7899704020f742ef85e50886264a04ec8d90712078c2ad854b07aa0f5c32e82d3013a191c2e285a3247a498c23f913b122b03d44d9409d91b2014c1ea83d713464e44288409b813a140404d8926920b4a1c85048df87aa0f5c922922d083a430a45ec7130dd922e627a84e913f50e260f188b913da1cc41c489f100a6265445e89f9266a27ac26f852b10a2208c1eb83d527222794588851713a522f645c83d707aa014c4ca93910a26406484648b9871227c439f8053132a1afc2a58557273637fca0288478c361baa1c4c053132a1b241eb83d5272214442ad854b0d9219741eb83d500a626549c889e509de25741c4461f89f6106c66a8f928713152c2ab83d50711168e65090c12456108c8594389a4a248dc20d85db24cd014e1ca8052859343dc8f2417f8692469a074c95726d224da04dc4df26b64d52029c0531412014c04d892701d2078c42389f107661474399817f14061384a2d885110c2177c16489e1019e273c22285a282ff078c399851d00a6026c49380e9108e0ecc9ad817f09be2784295885110c20b262f5939b128d05fe029809b124e4d6c0f18a090e66147426f80e9108e0ecc92c89470a56214443084450bce283a074c3d507ae1ab435b94ad1405027604e85070a0627c204ec9cf0a0a270204dc0530372152c0148557003a027405785db00a606e428c83d50135027607482c9013903a602981b90a320f541699019013722bc1cb89ce80a7026c02982c3013b0e241c7409b80a605fc9e884df07ae221c1638915123e248422389170bca187a029c17f27a2137c4d7819707ae221c1d981e30726247c45e873304464d9c42e890500a614741eb8b9b16364fb2029c39307ae05fc44388bd120a247c11181e30e664f4426f936710ae177442889150a3a22e44d7819707660f2c46f84a712361d6c07480e700a6026c04e815b0ecb1d9403648d18a3a0f5c5cd88d092471cc476048d98a9600a42ab801d07aa175cac348c5843a53da0bfc17f070e209245fc22310ee028c632484389c2138c4e0470788a23bca359c8510a5510e62f285e712f64964a97417fa8760ecc0f183d70872168c4e089c7139226344e288cd2522147427086b726ca05fc4e145a383c60f5c49188d924b2168c4f68a0513fa250446b92910a3a069405f822313ee21dc781885d130a2c6c25388fe8b47248c46c925928760ecc0f185a30a3e1adc35989f313d624fca6a88d50e0e219c27480bf0bba21ec421860b270e22c421189f501ce129c10d88fc8d67069435b851f24b250ec1d981e307aa138c295885d10b21acc43285df0bce110c49c88bf01724a44111952f12762c6c25388e48d6719bc338952f0ebe23122d1c3b303c60f541eb89e513f624f44a188d309ea147429580bf168a179c111858110a2215c9ab92e510c21774211842905461acc074921d0b46488a491c433089910e622388d912464e6c21c89578bca17ac4a04439a87610e44f289fb13fa13d475f885710f64f7a4a1c3d70cde19c4a4049238a4650ec1d981e307ae27044e389c9131a271494884e10d6e270c75f817f9e0621440bf89788873248c271843892470ecc0f189f322de27aa46cd43b0766078c4e989db13ba275c28e929109c21adc4bd852b0ce2216443285e7273624da0f1c1e311b2267a0f1c94307aa0f5c9c881e30a2256320f1c3d707aa4e444ff8a071396250c50589ef09ea3afc428882312ae248c28b89df07ee4e040f1936a8a2f496428b48d9940e272c4a18a0b13de13d475f88511082248c46c83d526fa284c78f89ff13ce111c4ef537d940e272c4a18a0b13de13d475f885710f6255ca1d937c9287112c46c492391b2) (q (ReplayFast.packedGroup 6 0x27b450288ff12de057409681a1037e0e3c5078365013643cc167899a8413014c25581e30052009422582c5071e145c4c189f511fa05e44f5896b02ba0f5409682088a2f00949bd43d789ea04e2014c05306c200a21eac025259e0e644b541a1804a27b4502812d1d9e4b3a014c1a107ae0b1c28b8025044253c40128029003a0f5405889c70c3639b21ebc1a107ae23fc10e802529e228120d0c053071e1d1433e81a107fe0cda0d0c38f00a61d1416281a10136105c50783ab124106862ad81a08a9719d438345178732230a224c5e71b4253a21ecc36700a502be029838f0e8a4e6c1ec809b082e520a012c025003a11241eb802d015e00a43e8844711ea112c47f85e505860e3c47e84b9844a4daa224c053095602bc47e88bb089223fc560939b11c9112605788f711fa088c01680250052007422287d111ea13d4060852d10ae177405180e688031b9c2ed43d78956014a134c7430d55078e2528052815f0cf405780250aa64e6c13281e2815f0f5c029833d071e1d14057855b005a0ba413483ff83ee0f221ecc99711aa24fc50289a7072a247ca0f8a0887af02bc1a58387129d068601682e882ff3fac80640cf8e2a1bb2057c0af068a0d2c4a5817f015e0d2c10e83b107ae0f549c88f030342230c4b2895f02ae0f6422480cf097225bc2ef895912d6138c99691eb1212145c4b943d991860aec4ad83d707aa4e444b2821d125625ac39d85331f0625620d0c33d0342095c0f1c54b003a562a0d0c1a102fe02bc1a5892b09720f5c1ea93911e0627544af815712ca0f640cf890907fe2a543e3885903c50ffe13893d908010f6610e83b10eb621440f1d36112d506860bf80af06960cf40d083d707aa4e4478189d5043a0ec4495895f12b6055c25c83d9032e1d6c42881e287b312e402983ff040e051412683d889731cec4b543d989720f643e344b9854209c49888401874225ca1ffc3d50886177c38a83ff0f8e320415143ff8be225bc39c83d990b2078ea47896a834349644ad417f815e0d2c0bf9259034203044ad41a1815e0d2c0bf82bb118505fe4db892a815f0cf4029939b071e1d1404d8417015e0f241188919034205fc0f183ab11b9078e05f83ab128d068602987450ab6152c33e86650d5505fe19e939b071e026c0298745082e02bc48c882912fa0554a4383d707aa4e441d58a03265a0b1439b8a0e828b19f419c40af867a026c029838f0e8a156c2a58665015e19f435540af8ab60cf404d854b0cca00b40b9801d028a4e6c012855307ae0b9c13290e5015e0d0418c890921ee04a487a40af8ab600b4173833d0136152c3328173003a05144c4890b1296193409490fb05de4a74870409b80a60e3c3a2939b0052155c35f83fe80a7078c0d0805301360d44200409b87ae0f540299391097206840bf821f03c61ccc04d891929b20f642978855112a1a5c32589088137014c0579409034205cc2ad802d07ae546417340538136014c4c844b98136014c4c8802d034205cc00e81b9028a05fc10f81e30e66026c1ea83d727222704289812909f244a488884ad08fa3c0c9418978880302bc1c7874127361afc0148557067a0ffe1e481f504fe0e021fbc64b069a0a721ecc3d909c213e448e43d9923e13b44fd43cb8c960a721c4c03912650686012801d013600b401487d1094e06844e189c70712210c0f183cb10aa516a1e5c09b03c619bc4e3838910861ccc4e08835112a25643258697060612320d0c09b138249d41c440af815e05fe04d89c6815f0f5c0578f0307ee0f64ab984ac815f078c05783d909ee516c42b887b10aa2254029817f12ee19c4836834727360e3c49882c5116e266a0bfc1e3015e0f6427b945b10ae21ec42a889510b21ccc0bf852307aa0f5c9c881a1076a19c4836834727360e3c1e588650d5e0b1429e89fc87970b144ab41a187ae0f549c889812736156c2a5865d12ba078c39983d9015e13dca2d8853111254f435788511046215441a885910ba05fc29180250796154c1eb882904ca24b42f580c9279a10ec432840107fe19a4337866b0cda25fc25384a311d6053c10f879509720684245848d236615b40219322896f19c41a1906c87ef0e9c1ecc95d015e014c0f183d507ae268c9c88a0309c2516c42a88952a8a25cc1a69585071d05fe05781e302fe191c1ec417f813605fc4e343d98136273a1c4c09b00a60f541eb8991272227120bfc17f24b2026c2228447126a272456088cc82ff02bc02981e307aa0f5c4f0899313b61ca49c8851d09ee516c4eb885510a2214c42c86af1076225442088892a7a05fc4bd866f05a7114424b81e7260d05fe39483b50ce21a54432906d0c060d1c41289dc815f026c4e0409d8ce205fa04dc389013602bc04e83890ab600b42a583d507ae198c16983d9244648ac240910d28be0fdc85443d987120274057854b0ab6198c1ec82d287ef0f5414b861b24510f661ea83d707b2492c244911f122a42e21ecc3d508fa11fc89389150c36168a169c3d507ae4894922847d24a102be1c480af0137137c45c93d1013502be04e805303c60f541eb80af2722265c399852b10ae17741fb82d3132612dc20e844b07b112de1eb8053110e1af40f187330a56214c40f83d707aa4e444878025003a508480c80a521060a3421843f783c6014c1eb83d5015e4e444cb87330a56) (ReplayFast.packedGroup 6 0x4de021813681f3149429380f929da0bec73149258ae60bf4a87491f8c42188c48f8e9e9243149c2928f1729da3e7248fcd5f1d05246e17f9532923301049e24917868a328a3b3c7671c791f2e3e58cf316160d3c61f476783223a1a38bc911122e34fa0bbc1770e2e1d9c48c891b09c22476628839919d1246e3b3852518aa0e64676491999de24561cc8c568e2f1d9c48a85251a7e1c5c48bcd4709d634ba48ac7670a4a244438bc4df0e2e07f410292f70dae076a488c91109ee13846a0491382ae50da488cd3509ca34b2487c4e709fe3502481c90318b90bee7e383131d3d03e607c8e771c7a0bf472340f981f23c9c17d8eb482ef1d9c2928177115322a427c94fe91532e742708b98914f15542a485d68ecf1d9c45388a88ecf106420f84210ece3dba453d4e5114d22a64548f591f5e109c36b8e1a80ff015402b807e802b0054a5d490d8c42188c7af8d5f1e1d22a6212841f1eb1229e292852925ce229c7b7842b1c25229e21284271c6505de292817717622e7c2748bb882ef14940bb854d1a5d1fae271853085a722a43f588a710760b4a485c6751de5184e30c861292134ac4a2a46558aea011423e8654920f06dc36394df06fe3d0495f939092074ccc62b84ef18f10e0e356838292030c4c87948ff851e465247ec2231a9d23de77a836a91eb13f4a3248ef82aa055c2cd48eb836e1b1ca19847106fd23a627d853091cf51ac20a85b70ddd2396113932f03a9035e06b802e91bf0114a3c8e9a91bb51b41f748db8d7a1baa46cc2191ed5235e35784e510c221449db48d58e361c34355459d89f647aa2cdcd8b0b1114d62ce85350b35234e9638e168a7314e42a5401d803a4092468c01d2ae106c600e81b084ab007412a48cf803a4ef2466c01d2699232600e953a918f0074a9848c3803a4e52460c01d2a9d008e00e80228b0700742c148bb803a50c245cc01d275d22c600e92cc9123007485d4865803a4cfa42fc01d25e1077e00e81de816f007405b4847803a4a5a421c01d252905a600e8168805f0074017455f803a157a41cc203268d20a63958a5a904b1074ab242d1844a4b420acc15905a11f4606a88908aa7087c2a947958e76523a383c57116390b662ba82d88cbf0d6c42f44098ad210220bcc22502f1034600e829b058203422f8c21f1fb1156e0228ba68ab30f045bc455389ea14b22a6c503210d0dc606b8062815f0d3c6ce402ba3c63d6c849401b86e2180405782c10a9a156400d82730bae03d411e824120ca00aa00dc3710c0202bc121824100364d0411e854d0ab2175c4c785c901ea00ac142828b20e90dc605782430482006c9a083710586156a1b8c2c7015d050e0ed9285115d02be0a18387015e050c1c689528287090c120801b268202bc1b8898a815f0b1405782430482006c9a082c10286507c2a988c7133202fc2f3836506c6267447787310436263c2aec0a30b921dea2a9c38d015e006c0a1822b191e507c16083b7118225b44b180bf0bce147c0d286b706ca0d8c1ac82bf11ce154c4a443718732253204dc73701350c7e1a8937a82870b0414d82ca815f090c120801b26820dc2015c23d0482545c8aa401b8056006c121824107420eac2f889bd122100ae00d8243048226e41c3839f134226f4492401b8586006c057802b00361574121823d0a9a090493887070cbd00ae121824100561c241be8395129900ae20b81428037006c057802b02870eac483402b8486090418f401b86c60d942a6855d0cbe090c015823d0482006c8dc8143063f26f418f40af8fa2236c4c3879506c602bc1628a0c8f2b1e542ae8243047a153432f927112e11f46121823f06b20cd4199870b07fd02be480821b0f2a284416080bf015e1f444d040af8e620b042f383b704860904057837d06f6280435681970a3e36523e8c9010f2a2844160827325ea1f0c3ef8ed5059e25c23cac24304820d94383c745079207d41bd831e8a0b08ac9ee42c18a0a0aec16046959dea12b21b8c371071a0e944864371929a0e4c483431f863e25341ca8970863f0e9c1c689a08583141416082bd08990c761b8831d063e4b8a336c5e526d9187e11094f68be326e41ca898a8ab726d41c38998858303642fe82c08aaf0ecc35b81a50aa7086c3988d948a7320e445845178c360b2a282c505125e0e344944505848609044de890312524d041d48944815f06dc057444b86fe0dec21cc5b911690f660d589bd070218f438482e706b2105a1eac69d0d461c921c7c53905b9085e33c858e84130e745d241e389da141427c8d888343086410b821514ed02be12182410d8e0e0a029c4dd09ae1af428c40298e722b2a012c21d2a6e189a00ec02503c60e3c0d0801d0c0202bc461939b03420074560892a804b014c255802903c608740d0801d004a0824461438f83420074012805306d20d941c788c311d2086c104d2d112d5078e0d082c3071e145c4b541bf8ae20f820d0c1a107320e3a0d0c3d9034223f41cc838f003a4e6c4728ac1058622ea0d0c01d07324e6c1c781a1043e3b2442e8737037e07ac0f381ed02aa055c21c936b11a106fe00e821f1d920094a1a812d0586007446793c9127106861cc838f003a180402982c306ca02ba04dc223277d00b639b943680530e64474401d80a612ac0f18029004a156c016801d05ce0524104898513ee)))) (q (q (ReplayFast.packedGroup 6 0x2c4a06dc08d01b5257e11381d492bb34f409d46b98bb61ae42af495b91921aaa4acc189031e013a4abca67072a29f2040c6910aca0202199d31105d20cca4a9c089089609ea4a7cc9d06922c624a6c0871fbd252e0298512929347048de8419237d251e39e86ea928b08040fc81d892871c4c38486aa928307440e5804e927f045c9648510927b10cc1ab44018aee1002189c48906263dda49dc585126d24e60fe855e926f159c5e3493580aa161ca4d492d841602c2495c8cf009d24a6088802e81e303c4076804e924324844948a1902622852494c129025a28ca490ca2314aa049c51e491f923e41d42b19072923f15a42b790ca92330afc98b8abc921b0d0c64b48c7868e0afa075ceb927e603aa458ccff068a32b2028c57300a122966228adf068a309244fc0f905cd20ae415889f216a0a1c8e6489f85120a5484244d189a220e2436c3790501217e0d9802e905741ac8a6917e904f06bc01747e7812610523dac34506a2329a3d2cf4129bd1e5e0fc93988f070ef40b1804e836b009c0da87b509b91d9e2ba8e988e4b0aa47a0471d80c2017c027470f8aca4a6a36bc57126bd1a3e01381488caf071c02744b1883212c232ac6550cae44bc241910e8caf11dc23c91168cab53e489a46518122013a31cc67d1c0d184e11593588bab15dc7008e670c5e18c42ea800d801a184a1eac00d07a918de00695488bd3003473f458b801a3ed22a0c00d232514a60068f288a4f00346ea4525801a457a196c00d065912ce00694c087f300345ef43d3801a209a1a9c00d2b050c6e00694fa84970034347420f801a231a105c00d274d0816006863683fb0034aa04177801a49ba0a5c00d2a9904f6006814a822f003459740f9801a18e2062c00d2829030e00688b080ff003408b407d801a2292034c00d0b150176006885e801300340044059801a1c92027c00d041d00461b1941e801b0034027811f00220f4c6d4400d80fa01a40068037067a03e402c8e9b0f4e1dac02e8a8702e63ce47cc405d81f201a40068f770a4a05dc02e85110d9201f419e870f0e3a01fc24480c302e634ea061c0f91d361e9c3b580371e723e04a778e5880b314940bb805d0a221b2403e8069001a00dc07c8f75121a15cc12387a510e61944348805880ff188432a407d801a01f408f835300b2004418d8e12809f07f41058069067a065400680f9264e01641fc868b009e246203ec17700ba53cc034800d01f207f4102852500fe15d49d085110a261b9c0dc81d500fa227c0bd89210f0501fe00680691ca605ec09e400d801a36d4034807f02f6030c02c407f801a38f4006811f00220d4c6fd4069801a092c746807f001a092c6fd8db5018a03e4034868b0d4e004475a891f091240e2034c00d0496031402c80691c7a149c77580c28497092c01b80c501f214a402c83f9009e064425993268a5301fc294424b80fe092c294c11f02ee538402e424b849601fe03f83d3801a36d414986d71bd101fe00680c500b2013c07c852700fe0d4c49483f907a612b4259c68b27890f4e74680f902ee01742938525095a144434586a70d92195c75a435382ee17a402e407f80b201fc062800d01f205cc0c8892907f2030ca3c884e818703e47468567241e3a7ca798d5f1d6a030c741431b8aea03e403f92ab01ba15d407c8529009e213c3d192b91caa11320cdc037278903160cd8f2d023e01643b380c4833700347438dc50a4e39340cd84ad02e63cb418d8f4d027b03e402c813d1056213a18dd4ef1e7603e44d6419b8d1600dc07c8059009e4f12061c57112550036259800d04da0312006c05904da150425987671e5a07f4105826d096606542a0876710da53cc7af800d0a8205ec03f803500da1d8c951947f06321da43a9824d01f205dc02e8525020204cc06181b90ac61454373892d1e49030e08083d302f6003403f8035046e013c07c81770e1e07f403687630ed21db4951874b0ea61f9c437947f2946030c09983530b320c6c1a3819b0d261e5c1e48b1290db09b42a084b31b961d9e0fe820b032a013ca7985270086159c4368dd908fe1d9c256486d808607f41058195009e149c03f84ad0d164c2c436876b100601b4447817b08fe3cea497c8b50a8e4bfa490c0ff0202248420d8fc2913f394c72e841b1ce520c62a886629057227c49847678d164f841f040f9905624bc0bb805d01f236d46df830d1b5e0444a2f824b802236a207cc767049603e4186883081f301643b3807f105603e412585271d3e20c401a86a7095a05cc0368e8d0eda11fc402888e8ecf20ac3b38eb5061a24bc7938e77022205dc02e945f002238e2498c0371f891d9e415817700ba0c3c1888e3d002237ec0e9876681f3113ca7994ef01f120ae136824b9056092c7a6830f062224c2493c0270501092e415892f1e12082c38e813d049a0ce49458927105624bc78486350e3a082c09e824d06720b9c00c824a925f20ac17c82f705ea24bc41889318a823a1a418c83107f124be7a6826d1d691d9e4158767028d20ae41583030a8124b62bd871d04160ce431a82e700324a72415c92d027a20ac19e892690570cf438e820b049a0ce4415892d86020c1475a482b867a4a2c41582ed1d0524ae17f8ec6925324a402180391b5d24a672980351b95249e493830d06023932493ce87060638f217dc341192d) (ReplayFast.packedGroup 6 0x3dae85291ff242e46846939032894312844c04f69932e0b9a4d6c9ad00b13d7e2fe92c501b254b27acc4d1009d3d36a65907b056d349ea518c850f62028c6934f478bfa036415b4f3b8d020cd247fd07711fe455a796c28d05264522794c5670ada485a793c03900863ff2792d09b052e47fa4fed0ed051e414a4fcc9e713fa429221bcfe5086e043c08680f1271127be4fc91688927124c4f791689ba337446784f1785164522249c29309253c3ea0f86609e1315dc45386629de7161c35a4ef18b8e486a775c2ad272d21fe43f86089d9f171c6414ec78b8e182275cc5e707c93ade08c83808e8f1d1c20b4eb5932e0ba2752ca0701663a863a28416940f08c43a283c88f8b53dc1e193f91b19078e0f184f7140d1e363e2878c9d3f0a44865439199920e4468e497392e6197274cd51122e10cc62b4858706613a3644882b69d0f240c4fa454d8a9a2ec2741c5130ca939fe64b8d151a1e14e466444b5a0ca12d21d4c5e70bca2d6a104c209187e2dac1d18c5c8413082467a83a9171108261cd82089cef39dc85681c120a939de0e181bd22213346674838719a139ce23082b69b8b07fc6e24e1b91e212b25f5c04326b9265e08a8bea932b37642ec497f8012052232ac9950caa121c4cb4905a50e241470d8419213925f64be897f084610a4886426384c6085a207c5b3081d13462688b9c9cc750e431a8a098232045450482e49cbb16cc20a4e599ee21b9c3c24e558e7a1aaa5a2c741168925ce94981fc8b6716cc4b94e5398da04e46214e4d898611ba723c35124ad38f600d805c9c730eac1cf8c4e9c6738242148f489c374a1c84d495b8e7a256a709c73d0dd9381e28781dc9c030dcca4982ea9bf7163c02e4ba583562e926f4c5e729e937662bb86e10b16175a260c5550981375618682f521f1372e07f82529b8b07dc0ea42d389d60b4a6bfc21f1afd36d610e8db484ab006c12a420f844e083a283c4fd0a0d2a1e1cc8a86921f13f4487491b8912246a394c7310e5136fe39993388fa30114a13416182c21f42559c01b0abd01a612680688fab1f5455949bb87a226ea6ddc72b0c0d094e11b82529b6b179c75240fb876a03ea2f8c7330be10cb61de832c9b5f33cc67a864719d136a62808bc09b432e6c2838bb09b3b0c34187910a9b2b0c3c17c915c9b17347467785011a0d357ea30872d1a45350619b9181108d265e23d8997246134f631f8e452579230e8c088c29a770d3c6854d2d869a0d2c59b4cd599aa30844638c3e99ab32b4679839b174532b61a683431921329e5718b0707222d2a4b1c351068e2bfa1fec3fd12c50bee17d8ca199422b8c19f8af899430d141a58c28922f245c58f4c9d868a32c2612c41b24092fae08c804e8a0f140c2838d7497bf1bc45e3c8db0a252eee56c8f3d183d2ebe27b8cf4974f2e9c7f8841b1fe92e9e214841d20892e960488282932b49744ca934b0ca92e6ea0c8b9a973b01fc2944b9b826a13dc27c8ba4972f1cb466a9366970f13ec27a8d0c908b211402c4b7d8e7e1bba208c09308212de605480ab005d2dd6138950296cf1afc4ef4b458d7a0162034c20d00d12cbe662839317192c76838828b22a12bd6148828521112bbe4ee8b6907422dd256fc39316d12aae1c3839f06a22aaa565c387073e2df2543c387073e2d9a30cc5d10b9e1864464895b0db6003252dc381035e227c1be4a138d8e3dea508c3bd108e00bc02781190675283e01394c6941b032475b44ed915234fc69784ed173d22a65d788a8941707f432e46838d06163a504c3bb009d27fe14989fe940b281480b4a0789c22eea4fbc9f7228d27ee14989fa940b0a148104a0385120a548454a0185260a3480549ff851a454a25ac4b505160a448aa482787f2024441349fd851a42024fdc28d227927e614291c493ef0a148cd49f598ae04e461f49f38d0e12b24f8c5b900b127be14890a493db549c88149eb9f7e41ca4f3c297051647124f1c9e3170d27963e78ae688cf119c660839519e9278e1cf83ab0726333a4f0c063119d277e39f86ea93bb0e641d283a7172d276e33d817093af2c2c6798ecb19d52756a3e87b515de2c2a3dac7b528f5274e10d8a3e939f1a049c649cb868232e24e1c349069e30a248cc91913860d3c5f549c393862b424e4c09105011a6639886988e531ccc3948d8e938f3d1c5528131157927165ca8b6906862dda4e1c343157d27063638dba937305bc02749b78a2222ba4b6c01f12d926d61029318936709ec13e80170a8e4a724d7cef120022cd231cc7450c7126b60fe86630a8a1a224d1c22903ad26860348176933f3a84173499da2d6456417f90d493371cf40a549999a0a33a42718d06932f121432a49958caa122492e42fb98920bec5894845908a1a0c2af499395c60d24614490d921a346a4a7c94f1a4526464f1806c931f012465b4963992e258c68d498d843e287a4c5c01d11a926263488908930f3bb488d498588fe12248624983840a260603f931892f74154830847d20b11ed63da897a92ff50fc892497da0aa417c20d905692f70d24648497992f21214243920092f347ec24492148d0b120c88246818d0a1a042af49778ce22bd24b9c5b700b125c635f86a08d4b1a7c352805892df009c230496d804e05c24b5d11d1dda43aa4b2d16322ca121486a46a18d421aa402c49638692)) (q (ReplayFast.packedGroup 6 0x180404381730d8227b415e826f00c6089c47281c9278e151c28889e704fa3e343c189068d830b140438063044e074c91986c1012e0af426f82c7088a243452582230a5a215c2ee942d2772303c5e8839d17f1210e2a88f7a8d83006c043806303a64c9413780491086022c0af9451044e072c3cb92c1058a187430a8511136a4e44a5686c10cc218649464b75827e05040e480d112b1018e30d806295972b2ca7e8b8892af09f47a0827b0aaa009c7bd406384de018c39f801b12ae4f4c37886ef0af61c542c780b692af09bc0318445010e1cfc4ab8513265e514446d857b253a198c00b801903fa4eac5ba49eda146426c7f690790ace00e4169c0550b0e3e0a031c61b00c5043e169953c80c70b146568445057a55bc043826f0036146445789ed03fe0804997810f0126018c025802e93db14644578f4113da278a656c2c504113286541809f173d30365cd91e11a8d2dd625385190a261cfc46d86bd292a13720b3c16703b5243648682bf18920d1c6144ac7857e310c1a38c2294cb02344ac4a5b816e1baa486c90d067e0d3465c49df9086018a4dbc843264925b66798cad187d19460468650920752dc93645ef831211d61059388871f2cdc587834d15b90a7e67c826e83f732cc1a28d0a82e3126c2a04167a4fe2782043c38f02ce186c137838f0d160af416280870c2a05c44ef8ecd053e080c0fd83bb041a00ec0ea8a870b9a37c47378e691b5610a4779429f871e196c00d869d1bf505c61c7817104de0b1415e80870e8611d43559449128619a430a82450e8611145ba85ef14b60b1c48180a312da2b1c14f8a65170d25b66508391189117be4d98f41120e26da23ac38f04de0af416280871d9a11d410181fb077607544f14475871e18543a185ee810f1d0c16392ff009233e42a385492a9651244a188b51e6a504ca5a80b1010e022c4b68f7b041611d40e681d10caa4a325bacb750d9905c61c7817102cf19f46a887430d5605140b392e1022e281631a953f04dd045e2f681168c334c644ba41718c3609bc30c838f0e860b1c15e81711cda3d044fc4171816652d40248cf90162552ca24801f011605c46068c248c330e3c345801b0c0209bc6e08e2d0c32277c67c8ecd140938b616282bd08ce241c7ce83a71d0d37066e0803a8bdf07f4a9f45ed803617b42f7898a93bf250c4ef4dc1841a37047798f42995f1d84654c3f5258929963ca88570bba32a41a28caf01d22992654cad31f6a28ba366ccf519520d14592429f8742172c16386010a3a3e4c396885110a6216497287bf053e028c1458a6f152a291a14fd0cf21963fd483e8e2d05321b342b2829f0f552dd616382bd122e119c1d083ab17ee29b46748ce71712088c774941316ea214248bc91719dd3e7667a937b1a8d3cd67ce896d2ad52e16abe8510940b2e1414b8f34940328045024fdf8b664b527ecc223276d3dd6214903a9e4b22fc3d548d391a61dba342c97921fa1a1488549f19cf227c425d4559813e15645bb8aad06922e525c2cb85214530360e8820a871f186c1c74b859fda426c01c8b8520f12f1e047804e970b161c851893721352aae7f88aab1fd62c4a555c34f0696346a4a4cf751292109c21492129293429421290a08c1f2a549ba8d92871f2aac13782bd1fbe0b145e3838f088a2524163860f165e137c8104b2f83ba3b34378460f857a0b1c307890301464004606460f9e52183a555c2bd1fbe0b145e3838f0c2a11144a482c720163c947ec8b8515562cba7ecc4ad1c560ff427a8fd89e4b045c792901927a5402e4f194df0c1e10444f64fdf871e25244fc4f29a826537ca934f25a622537c20849eda9be27b41c049579d9a255c3784bc7871e2524162900b13f1255e7668bc6871f11144a48357058a183c1c7490392ae0e847ef460f858e0af445784df204239b21c7c2c50f96252422282c506ae18042498f25057a183c364838f1d9a277c2dc86bf04f90e3e7948f351e4e0a5c1c790a28c1f119c7cc9025201a183c48150259f32137c4fa5021a0023f6280cc117095a144c24d9390a01b428414b92129fb3298c0518fd8a0172754800ce2b09593e0617c831121e5252616289491f0212b27f8c2bf18920d445714ac7844614b442b85dd277250b45fc8ac706962f427f5c34d1691303653183fd1fb2303427d85dd129e215c3ca4ccd9fd60e541d08957199a22fc5f74feb9fbe088c29688570bba4ee4a168c0e9fbf29f41c38a6a9fb3298c1fe8223181a1ddc2964f819c562b9a606c223277250b45fc94a9181925264a484ac984b3f647c0842518493f1e389858e9e6b485c8ff91a11e4e3e1a4a4c26f00920b1415e82c71c56187430a80b3296a263c058808701163f147e38f3512924b642948cf9029225d4946494981163cd40438fc5009219840a4928d12ea127410581d112920a347ec4f3580763d2420d8f349fb347fc909841924113f1e1378049058e02c404294b50166119c66892d919f2052437886eb12ea074438c8b9c9f8b0eec44f844a9f3b08cc7ce438f87be0e3c49b4fc3842a28a27dfc22304322852796d18908fe437a4f7cf2d13dd3ed605189609f5f01242034f9d841655aa7ccc3a7073233d27c1d3150b2d3e068fd841f23ed3dd68ff91fb0856426a7b8c20508d93dbe37385d897332e6405280a314792e665cc809f14fd) (q (ReplayFast.packedGroup 6 0x402a13cc279071a41bc6458b05015e336213cc38d20de336a0c2c0bf0bce147c2ab416b85960a6c1b8811f0bb2229c00d8bbb067a0dac135902124fe4a2406788bd1e9a0adc19d8561018e044466686bf04f208443768727089a05ac0178031030a0afc4548e6f1c1e293c624908715b1383e9bd83c315c6295c3f887f501461e2c3bc8e0f0c4d061618b84ad091e128c22790551b4241ac3258e3507be1fec40392a3073233bc5858a6d19e20614038945528fe46ba82ad0890732422c53b8d070146192c82a508b8a66215442b88350bba422c325949ca1172c3c5389437014607ac4d550898732342c68d8b1714f6421e27a9437014607aca55506ba0d6351454282d119e540861df9021039e0364226502186d623de19488f697770b2c1b894e7023e229c2ec908724fe4a2406788bd1ad2199c573940924e222a415f9089049a40847378bbb070e3122844c2b7261a2412843c3710bb2143c3478799258a1132812c2571c550dc67da83710af217641368267283e3d341654371a10e42241b5826b1b8a013481283710899422684385d903ba507c6ce82bf15ce0b2c737826f077e229c2ec825b05621494344849b12e9421e8438359077a17640ee82cb04d637041568525065623da843c5d9283e0b2c842c25720011c3e348870ea10711f4a86507181a61132835cd8d26f6347a716d06b057d37ee7168bcd1bf631226cecd9d06020c1418190e09b3b36748b5831121a93ea61118a4e9d832b9475c8abc82d709740b583709c8b088c7d44bf18f963b04a3845f595ce4f2c722892317e222a471685f517752f265e48eb91855415e025813c9d830afc82b873120ca3b04835c93306a22af2832cb6906a22a9a82bcc4b06a22b92279c99705c513c627984f09b6b2b6c6108c3f179e36d462c5055a0fe3bb485b5045877a0cac2c5503ba8264a8273fce7f1a0d31ee63d8c47184e2b846da8bd49f07248c9ab8f829eb330c46238c1f0a7231122b9d17b1dda450a16cc57305b245e42b291749813127424d8f58980f0eec1714bf196e22d4c5b48aa71b6a2d925f2cbe517e2302429c8c0689e3351c2788d8893bf277c01750398dfa4d5a812c22b04a9408660e8ad71d7630da80cc92318b23ae45e74923857e2f5c5b78c7f18ae248c52b500d8e661a5a7fcc03900863fe26fdceb9189522a662c8a51187e0b4462b44ed915237ec276500b95ca3cf46154ff1957a3cf45e44feb86be0d8447bc8f709593f16221844c9f6b08040fc81d486ef0ca419583771072013a06bc3a907c9034e06980d6819f1c340674f9d932e0f4a716d37b18fe38b45eb48bd8e1622f20a6c14d29c5283e2369319141e136a7c1c13918953cd60df857126a5073e0e781c9009d3bce7ff892728fe4392347c0170d1d3b166828bfb198a3d4c67b4e35a4423bb48d54e1d9c3a11f471a4e878f3a4392737cadd18860c7c6364e45857e2db452a8bd318de248c628463d8c7a504a6cacc4918522f5c5718db518fd2eee27a937b17752cee59d84f509c233b21bbc04f06ee3ad2462c6bd259501be03788c48ae70b642b98569247518ee10293208a9b31ac2718c508723365462a84e118ad0e161c8839d070a338a276c8a90a9a13b21bed4df28ea0df41bd863b1c892cee7628cee95f32be45a08b070a722cea716c5e726d937ee27684e90a062ee25d7c4f5175d135e0d684d69be32f042758bb89b833d1c2264da19b8234ba09acda1026918de35f86369b8334c467482d114fd36ae9448ccd0675365627a84e918f123d647a8c50997332e4a3a4ccd83ba4c3c0634cb9a9be4af2659c0a101c932b6963858885eb36548c782f523d91f9e2d787e69413282417348f597a62db46378c6d11ea295264ad37526852cbe20e842924a527b69fa94ac92db093410681d103961c7421545b78b6e4b72499cbcd17fe0d3c56145e9839a24b2215c1d1039617a2043d2f9207a10ac7f7406380c612ac0434927a4c24d24895847d222521b6048886c8d8316e41ba892707a50a7e46884dc80c7018c64a893280c724cc04380630d821cfca0f89ed04de3b3414f82c7165e1bac26f81c90e261c6435f93851496243411189590a5a02e442b85dd1356028c4b68387073230ca5e8ccad19d127b603186c10e7e24cc14f826f1d9a0af437586bf136627e214fc1d3053e1bc2499c063010e23940438063044e48cc360941f12660af41638a4b012e4cac26f890d088a088c29688570bba26aca1693b927de2f941a18bd092670b1c0438063264a057ca288227265e1e5c96086c104de4bfc67c898f0a924f6430c80630d82507c946474793da2b1c1a6833f19651b0630d8063010e32e40a086c100361d1c113928902cd1d1e65c8933088a018c0438227027e05041638097038e02c43a380850f06243415e861d0c2a3f142338ccd09ea4a32499c063010e32e40a086c102e60b1c4998949080e3092499c66111e6486c9009219234640d42b1803900aa24ca65cc08700c61b049954cada6f634ba64ad4e704dd279ea678d228d83186c36049859dae09ba360c2c5010e09bc15e89e70d824f1c2a385490312018c0e48087027e137c11382c7088a14444c2933d0f064fd49ff82e8930b292c486890708ce028c66646c18d82021c472806292f726144bd49ed958e32541a18d0a930b261485590b293cf) (ReplayFast.packedGroup 6 0x3ca2582c0911c01098e2fd82628bf317e43414a1387722d12494c4df115d0ece1218928863b0ecc18e48d78a3e235a46ec3cf11b9239e04588e6933306dc50941e39676266203dc07b03c637c257ac28b23810616775818495df2c9c6a9831f1aad2b7e6ce866724e12b1e1a8946e950f1e7429949b995ea2c724bcc1c30382414a4b7d05b21921204861496b919e076a4b2c25b056d248e04f8b6e91eb0e94543838d16f522b66b48207282122a671c8aee904309ac7a382ca8fdf0e641c683a7199d1b061738eb705c915ce1d283991721043608684a285d704441754333a4f64802175c6670c7a0b8a16cc2911e2d0ad62d88dff27650a7e165826b1ebd0846a5a80b327b20baa0c2c6c100b105ae2ec82112a4608440b58191030905ae4538185053e0844a73816b0166129c15a932104de0b2c154906e853f0614a7388a70bb208440c8952124e215cc3334211830a05ac0a34185842209b40c284a7042205ac14f8363032605cc15a88a7059609ac1df82d9066626041558dc086673a647438ffe842305ac0c2829f094e3cbc45385d928a20ccc3449521042215e494e907b00320ad429293190ca90846199818528a24cbc3cb816b053e129c41082bf27f2229c79786890bb20b2c15a80b30b7e0b6413782a905624c4429285570caa4dbc4c083f504221fba410ccd511511fbe15f87ef12ca25e47fe9053221643fc5438057255602849a747ef921a292c3ccc0a306e10cce0c2932f02d60a7c2538f2f114e176400d865f0ae615e494e85d7016e006415a85af26323dec741429f914e0a7c1b1835f03260b2c13683bf2372113406c8f68853f36743cb85790bae41ec2d78fc4830b05ac79788a70bb2006c0c283b90e820a7c19945f58b624ecc7c68f691bfd0cce19985d9030a05ac2df87ef0f320cf415f82b911ea248c3ce8ec120322f2427a85f51e7a3ae44e347ef857e0d6415c931b11ea248c1088733203213d42fa8eb916a629144e3809f0fcf42fc0f494aa8f3b087c7df411985ce0b9408c93108f330afc98d82110572248c7608bc9294a3aea2faca59117e2f62199c5d9030a1d041dc816b1e5e229c00d85f5053f15e494e85d7299602dc00c85af0b161bb4199826d0d12006c2bc931b03ea144c24d829e8beb061445385d9237236741ac82e705ca009c08c93110b624b7a199c359263607d40fb8267066506160c2857929960b2c1338dc08ae709bc17ac257059506160b582f5030911065438adf18610cee1358ef4856b2db41cf8c42830b0afc2df82331cde0ad4573836b0bea25d41df84ad093a113406c92c5009e133c0c242b5857e39bc11988a70bb20ef415a88bd0caa0b2c12b84411b620cec103898088830ef465c84711a7a0aac4dc42b5a79616fc15a8441067a37ec12b8fea88831f3c25642b5846617644538441056a40022a6c0a31465110626f83bd279616fc19782570a4a2fc42ef8f8285eb05ac8dc8d9d24f20dac6ce91b90652229c2ec8233056a11042d882f512de0ba217ac3bd05e911068dc8cb90caa4a342ec80cf26220804a9442b586560ca41de85130dca149482282b51972537c1748eb5004e0464029844108250bd635f837327fe013a15ac3bd056a3a4c75a42b5856a3e320c2c7e7178e1e620b5c8a70bb205ac76b8185008e101c65b8f1f27b215cc2538011038e073402380b1010a1e0c17a855687230e442a68c6c85eb031c0e9928f05e915ce0b58185085b011ca5a8148830b05aca5a8ed7114e17640c282270022129c216846105ce502498c88870aaf155c1c8928c8aaf155c7ac85730a734dec61b8c7918ee14e46144573857e0d1c1c38c1c8aaf2b1c729446186be48ca216d1b91b3a0f0e1af82e6830b05aca5a8ed7012e229c2ec85bf030a50248dc82bf0786507c3a082b904d6439c239842d160a30d452a8c6f17a6086c9ce442d85b23a647ff892721ca00dc12385870f3a54243d087a325464ae4a518fb10b2d0f0e0b58ed7030a46e416582bf0bb2502478294b5114e16fc73783c3085a11cc28781ad03b110b62568db106d62b9c4ba43c3857e39bc9fc8097042207e40e880cf0caa0adc239826b04ae3c7c57383f5115225e41b88e0f189106160b594b51dae025c45385d90b7e0b9c17483bd27b21afca0694cb196e22b42d882ad05560ae42b0803104de0cf4194832b018a250402c82110e4e061415f88a91cde1954a3a8f1f07ea0dc46248c7f0f8a4db43fa870110423b6c2168483085d0dc627a94db0a65061614d8271012e12b42478461110e3c7c22783f5030a0f0c83583710c960e642998cf110aa0f9444a87010d2d0f0e1e1864b0aae0e64589812d12d5155e27a83d721160c342b943c3a11204b45a483d7162d06166d0818510a61fbc29983c31a0d118696a8fc486e30e6467741858f7e207c14c842d061a0c3c1f0900722722f6c88e416b82d6061409f8141044e229c2ec801b00220b2c068827928120dc494480cf03b6083c0d482591ce50dc60b58185077e2dd213cc0c70cce058c29341859f6a05ac6e2852712be06a423082270bb20044a958dc1059505ae2ec816b0456507c1ac82b9191e1764115818524fe033c0ed87e71f8906162ec88a706e2507c333940927660cf4a73811f0b7e137c9948279057e155c5eb8c3718f230a45718a57030a31fa2abcff127fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bc42f88f7039d217e45e8daa90870134418c001028d1d4613680f5009a00040a3822905761a3c16180ef06d612d41af827b019a18da354c27f04f616e469b4637a5124c3c1fc43278e7a008431b894685af15142a4899e83670b5c6e941b18b923482026c26d0d521d44418832706520cac07780f501ee013c02682c7114e3ad40d981b090631d4435482c701de03dc6ad47518d5216fc136833d00020b1c8dc875106b209ac15d80f501ee01346fd93cb27ae09523a8c26d23721aa42df833d00020b1c16182bb01ea1b0c26f81dd279637ea361c2c70ea21b0a387c21f044a2b62354c0f701ea0aec07782c304da20c41b084b51072111c19e82c70d52265c38748399b8a0fe46e280c49063006c07b80f5057603bc161826d067a00041b58023096a0d7c387804d119e31821afc32906bd1c3e00093cb058e46e46fd88a90e1e1bc21afc35f009d1d4600082c71b2a04e456c8bcd043e4dc238fcd29152a300a387c4df0d8617244fa446788ce2dfc1c38b8a88cf0e4c1cf8cc2847f12744c0422d98d251fa029c5250a26126c02940819ada1662000c75101023b34000820d049a3b4c137408181ea1d44000820d049a0204a01416785160a5c77e408180021c64388875129ce1bac9e3854900761c7c13686ab07760ef49f883b9094e4c840b38e33010238743a3416787760ee42334081841a38cc2148fd51fc2020479040cda8122e12010c70d0e2a1baa000c4ab045a03342538001058e03d407782c305761d440b3826f047e05040c489590a4e06b446783f904ba00842ab870f24e1059e000814101de03d4116823d04ce06240e781668ea3033407a88e500011c3e5c384b4819b00041168191031603d4135826d019a013412a42ff8b4625f424482fe8d33006c2be8a5a89b72e9c50744d3a6761a62049c09309a620e2220c8f10f9d000607a800086f3327c699834719d106dea6f8fd30a2906c60668a108003000416381b706e612ac0d843738af2532a0d8c1b700020aec16180ef03620b1c22383731d9a15eca2883790e9225ca1bccecd265e08b4919857b048204f473189b3016e0dfa1b9c2c7045a06c4077800105860aec0db8267094e111c7a083730a321d24457951b06f2062402580cd04120eec5654379832a514432a815f08810dce0db826705760004077822d06f20624025837286f306dc00082bb036208b491989b3120e144c3784373819a08241dd89b284130624120800912b2217c1fc41b7895606c4077800105860aec13782c7045a08240db826f1f1208b41b9826f045a04f40bb4209a8163cbc00f80910f0609920dbcf41045a06dc28c88af041106de2538f891e821bc428986bd036e0654997817702be210a1b9c18912b20fe41b9837927522eb20dbc18912b206dc1fc4177849a0834919932f02ed134e26984148883260494989b4800300042208ecd09561d4425a4441800203bc11681b1058648cc5ba8e63268223d209ec5451061000615d82c301de06c4000813c85931af426d4001858e176479788a7094e08b406e80010312539c95b826f049a0994106800905921b7c81d82e924e21102164c8bd066e255c75a400182e648cc997945102320dec0bb898100024a3209ec2c301de06c409e4001a1ca25d47ff892700021d8c3b692a310de3bcc3878319059104f611684b5178e012c09e83bb11e92f1e99788a9262223d24abd4df178d209e28c94328ea30b1c784435f81220dcca698eb4836309ac15d8191045a09b41b4836306be0b1c07787510a26547448386bd036239644538a09237211020d8c90700360644026818b094e03340d8895709691d461368191031608b415d80ef009a09ac1b4836306be0b1c066882725fa229c50482b5268211043a891b8904f006c6c586611b1212d40c588270965362e37888a89ab7229c5044997932e356a508d2bb14210b6e16d8d8b247615ac91c4d8b8ac6159491e4d898e224eea65dc28505264722615c33f069a32ea463c8c7185535c615a83e89ab73da4949889e899737547db441189961042597cb2f0846489a692c5a3061e34926abcc49073e2dba3aac5710ea92e1e7a788a7170d23d647a844099b715a42b2856323291b0e625813918fd1356a19930d05021b0c26a4a03852e41ca4f5d14f13d6280c8a74cd58e321baa582c04f132e2c12666cf691f1a1b024c6c39f177905e60bc898c991705e4645821b14ed32de1098fc2991f09f425a42ff85fe00aa645c179131a2c4a628c72d0a6525de3378976980f1bac7e38a5a975f109420d9120941f40f481b84231fdd24b605981d1125925c6507814c853f0a7c353829f0c363c2214fc61b175e016c1b282cb289e11342fe8971053d2ebe30d816a970f3cbc3448dd887ef0fdc6c249dd9b162e1c6748baf1b152636111898c91532774454489f980e227a5f8cd7509de35ba2f4c0b3008e17a25edca4f0272295a5e4c5fd08992f1e27689b895e32bc45864bbb8a3a14842918d5a86a70074464835296f701a41324b7589561982278cfa9189101ee278807a968b419415f410d829251340864501968a31b4641850118ad2d165a28c5109ee31725a2c4f509f631ca59dd27d060a0c048c74b27921e2b7c93883bb01f12b1e27184fb1ae113a627a84e90a023622458cac71161243ea078d9c89e3243c2784b1d86ae) (ReplayFast.packedGroup 6 0x1a3c6304353857615dc1f48353280a35c21a9c2410aee1cf42d886db06a600740348d7104fe005c013929d28720d84137475d849e0a2c73e472f84464e7c49c4605981a04d22e5c5cb0e721cbc6a545cb99e21cac67a4245a8ce130c2aa8f1908e61e0403f417da22e05f489d82450852106c830912702fa44ec177829321c10bbe0248e4e848b091487082ef222e05f489d9007227210d602a80390ada20fc2c387fb1f0e35541c486b52546181410d928328fd0fbe70b875d112d0916803911702fa44ec2b68863227244743fe85850efa015c95c93a12616442c1a7838882fb05f41228ed720c1091689c8245222e05f4803883f086a0bbe13390ea848b05f42bc91170b9610742eb85af224d05f60be80f5120641820bed0e1222e172c8038245067a240c8308e850bb2229ca0f82cb16fe44e41f7825705520ac41088fc5223a21bca35805705de143c0be88de92070a448704245a21609b4135824521c1172e42190e1048a09ac88b82bd0c3644ec48190f11e82449c20d85ca9207210c870861b051244ea3f4c2c700291df613582448b9736749d044358efa09b48854245886a09141f78293227510d6148906087df03d414f826e82fb445c2b39135007239d42c280570b96442c3f4806b01ba10d4830817d07de201c43494530d27525c345860102d510d621386b513620d3c87593a104ce43820bec05700721fa403580c10866442c0be85850b7e025c6f59127083210d435a89370d261dea3f4c0570b0a159c3b1876d100e20141f79543112e10cc83084191bd6449a2e5c04d053d14a62d784c30fd230b401384730a52152437286171d790eb602b947728a90cce7a594ad08861c4caba42eb8b962112104c633047d035606a83332429035606a920b08fa47ea06ad27b08f247e2011d3c70a8e008c1d681cd0e2203549a8800881ab008c1d693c70a8e2734388820880471c4401181890bd1008e481802304da3a8420b870b01a9043665389c313950356023810d0959008e1368ecd1dae240c13380630596074c3788d3301aa008c175837a9a67011c7668ed7120634cc0e986f1076626f41bd4d33839a071c3888047010a25644bf4d2d81ce336e9d181809807074c37847efa7a6388402e471983a63a12388d49f0e22083412680628e2339e43008c030e321c4404b826d28d21bac3f7803b049e3a6c66d82851df1336e66d820d0b0e4f0a3f7c3bb07721fba601cecd1a5a34cc00083691806517c330829f1b1134cea4f82c7085934b6a52820c987b472ca3f4c2f857e30bc1a38c4e83830eec0fa82010356415a09dc1c1090a010c09d92fb07c527262579474897712ec4e481d486f71fbc61e8395074230c2175c1ab05d60dea66ac2a904dd08c63a0823086ef0404a3b423184620f2207cc0f906ed32ee149829120f922ce27a83dc888322cc2204c9f83a610de2f784368d731b9c2008ddf1f2a16ac6e685770d720f52215c015085602ca35cc5ad0d711b5e24486d698d315dca9291850d4a3d3a437cc69213203d4437916105260a148f991bb0c3631ee78280b3281217622f7c18f0bdd31a6437829122c1301e33e8e549807000409f94b68bdf00042f7486f84da21bc6018745079207d415c894306fe26cc8dd8ea505164262601c26d23b621bc81391e504ce0b0c16291f1233a26c40b591f31eb6106c84c8faf23d121be8f8886f057a09b48ed902723ca159c437829b04ce0aec8ce85871362528c3d592a310d24c2c345816b0b9247ca437d1e504da476c8138267007247c48ce806300aa161c16580dd000201ac3b1876d254621bca3f930b062e3f22421c26d1085077e02c83d52752077a5f7ced10c3d2f1e7c093cf221524ce7168933069a0d2c568438f871e2f1c6968d3a978f0afc1a88c42975f1bc40e7928119a924e607389ab191521f6385887c827b04f42bd8938974f293c6cc8a1e962f0afc685812d162d2e7612d858e970f551c5d79111083e44325c2cd5919761bcc1428293083247425bfc2cb16030abc1374acb847a0b2c1338e8c94cb08fc02747ff8ffe0f8a508c0d312b1085e13582168b6b547c1b5454f850209ec2a785b5077e0172374c9430dd11c8e38d8723019e37647104a0f85960d94a0f4a098a1e1af43a086ec93b70d8c16549a199de02945c8437786ee28224cfc14b13b5265e2628b9c9303215c0f5937292bb188c07f895c843b087433783511db501be1a8806e92e716bc8ef4335a3020cd431a855e92af414482f8289209923c66778b1f0696315a468c345069630823bbc77701c9149e0a0813f048200bc4678a64841306240a0813f044e0904293801f011a083c1044527850209fc06885269087099c031451ba58a110c10081f9040e146c4d045cb8bf223420e2c215014207120d8cdd10b9606c2361c4a3095918de13884b4809b01343a8863710860aec1b082c3067a16fc16385d90e7a439c45386670d860b1c2ec94090b7e23c2361c001058e1b0c6da8d9509c631ea31bc751003618dc010873d04d609b42be8c068c6f01343a8836101ea0aec31b80010d1e1444483827b11ed18de42180f504520aec31b88f784da12d2478c001058e0e641c68cc917de2c046f48cca90bf00041638dfb0e1f1c3c571821d1891119e9d684668ea30b0c0268751058e229c2ec80f500020dac421822904d6)) (q (ReplayFast.packedGroup 6 0x194a4bfc03b12fd1fbe01d87ee886f00ec21b442b807610aa328c03b0ca104f601d813c83bf00ec0ef49978076265a597c03b18d11ae601d86b88b1700ec2c5432780760c9a1afc03b06bd03e601d80f88a3700ec28d45278076149a029c03b00a526b601d89ac89e700ec2794b2d80763332582c03b1609061601d81848beb00ec2fa4b1d8076302231dc03b0c75073e01d81ce95e300ec7ce4171807605c2575c03b1ee12ba601d8fde928300ec4a044a1807612824dac03b13692b1e01d8eb4952700ec72e45b3807616ca542c03b1c79103e01d840e932b00ec4ca484580762112505c03b1415256601d89588d4b00ec35246a180761a8238ec03b0e3903c601d80f08bab00ec2ea400d807600321eac03b07a9150601d85408a4b00ec29244b3807612ca1fcc03b07f10f4e01d83d2863700ec18d424b8076092a105c03b0415081601d820483fb00ec0fe4a8380764b0203fc03b00fd01f601d807c80bb00ec02e40098076002202cc03b00b1013e01d804e930700ec4c14a6580762992530c50f1c2605aa52dc0c10e5d28461e486a70de10be617b82f902f9272e01d813f0282072450848d185862342109c21f04262e7a468c35911a229846528ca315820ae45f148d186c623445908a2105722b145608b1e91a30d944688d49150a0ae46028ac11a89234652d81550ce2234462c8d430e663fec69848d194b623444e54a5b843e086c54149cb94a2315c560892b85722f3a468c7310ce205547fd80af1a5d22ce468877e8fcb00ec113892a8f5f02bc648477d80320b7c6a0475d83225132388ce4312dd1a6e76b8d9c8c4f15dca65404d80760132312d4c320ee0a4c86745f3929a476414590ce8b2b00ec3be43bf86020bb418190d287472ba41d18aa6877b0ec41db8bfa8777161c61e43b9816246420fdc1fb29662bcc1a38b0e83f707ec59b43198be62f2213ac0b12471093e3d78626845b01dc1d6416791622bc459640818ce2403201dc1671c7e00ec0408594841b2b9c0008a4a81030a443ae403b82ce38fc01d8db905163c4201dc03b02ce09b4421944f01ba38fc1e6820d046e00e402a80811e863b8c642828b04ea01ac3128e090ec63c1c38894730e95020601d81671c7e09b4421944f01ba0004040820d00aa16fc1de83b901d608b46428ddd1362179c45983fc845b3be414586251c4e1c441164081841a1a2ca248ecd296202041168f428103015401c85670b0e0202116c20d07760ef477c8e691e3605ec18c836d15d5059e549824f04da210ca2780dd007608340b38625077e37944e5803900aa08b21dfc567041a0eec1df869b1b4a51641468db882cf0a5c1dd83bf14b6059ca428faa849f093c14b82911d55093e12787e50e220a4c7174a939faa2a4c1498ea69527210ca2780f5052e389a52dc20d1bca26c47a449cb841a3a0479045958b2a1c443f249c381fe04ca034c6dd0dc601a24c0c57710ca0f524bcc97905260a148774979a1be0a34868455f8abe541a4b6c4890ae23ac24a6c28d052e423a3aac04309121d5249ac4c3298924b639b94aa834f069c2678e2525091d563aa81be922316bca644839929a03c4496469b80aa00e449a85c91aa918fe14990dc8b173ed441c455f8526466226dc1e710a61e4463e4325864a1f0a268ce6d09b605ec4be442384e2537a152c939122109e67f48297202d05262f382a4826f157c05b858b0ddd031e088881b0292031c58e80d304f102c614980b1083604dc8ba423f81ea008a09bc0b10836108c8578137131e471a0bac50f28e904de20d842301ea42ba058c5bf01622cbc85e40b1816205d4000898f051a473a058c0f5016202ca071c17b154d02c69138425249a03d426891230ada038c92a813708fe491c05881758526460a058c63303a23e9402480b0826f3e949269043037204dc0ba8941093a491c0808beb061a33e48c14137895a1a9c903830302f604da0bac043091e081c926923f00ae0f843fd880707da4ab421991b1055e25b2071d227084a49340dc80f509a2448c021856d012e3e947d18fa709120c44369869b1236491c8f3811d0c7e11cc11f8f1f01722a4c59c8d75043614b4071885102ea2fac07e875a89a33e9464f423f83a208fc4a040b1816224b4042823e8407080c26845ef8e2217ba4b7c567292d25ae0488c7a8bd31c442f4493989ea2b1a250c1f70941030e38880c2926f05e46454903843232da46fc5b126a1024616380908b03124442892e525ea138c2c0885710f61cdc14794448caf011c05681cd0e22195a1b7c22527960004722431d86de0c723eac4890fa91f1696787c482e305c44da44d183ea134246bc72d11ad11d638884748f03006c52d44a1840e12823b7ccad0edd1df6328827e830726040c147518036089c4b5444192de11040be847b2189110623c848720b10d4e8c3835321c211ec8c5435388f2121c86c40918576024215ac2fb07ca2bea048c5d9056a02449d983530d7e384a048c09106a616c413f801f1c7e532c797857904ca1d4413743e992f242840de9104865b32241374091a76616c413f809107d2005c644826f1f1a4c7c07b832c87d30d4c71f804c856b0d4c3be83bd009a16c43be827f056a4ecc17080271e820ef41f480f708822664289477d8b6209fc01382b5114e0b9a1f4c0010b620aeca068ba504fe) (q (ReplayFast.packedGroup 6 0x3b346fc40319c5200c47118e151c22121416d40319c2200c423f8e1f1c520f8e01186331c2a0fac40588171c8238c46048e191dee130c31480270a22126c3718a92806300c46d342db8d222cc20dfc6e700b500c670a8e11181a201c3fd8b311c51008e16d803107da15ac0df83e3004638447b68f61090e21ac728402387c606fc2b582db00620fb424186931f9e388c01182931d450f8e4c481bf0ad600c41f6850b0072205436885090ffe55847d6841907c514262b5850b131200e440a81bf0da2011c0188fcf0c76101c7cf43e387da15c41f18801109a147c28e86d50a111b462b5850b131200e41f686d1126a00c41f68f850ffe3e42368c03107da39943ff8e708a1706fc2b582db00620fb428f851d1c223db47b086d114122124a5c850a90d7008c4354a09900e26247a8852329423d9a4c4cdc90ad60fb44c484831bb526262b58ddb00620fb44c48043141126264c481bf14c201146d980231b59298601883ed14131ffc6f341bf837e03d44c4c2db1b4d06fe2b582db037e2622435c2931d1506fe16d83ed141206fc24180f51c4506fe01c83ed0ffe3e14606886b037d1ffe2b887fe94130b6c01880f51c61262607a8e10926b303443586d6902b0fb42b882db006238c471187ff884a1ffcaad47d39bb610946f3456b80621f4c7b6856b01ea0a4c1468e8b131e3b9a3e9c56b0e3215ac1f68815262624d41f6881526261f4c4c482451cc1262624486d7141229843fd47d387da20542b88031131212243e94a61900e146a4c4cdad1ce2396c606841b00051f4e01883ed0a3a1f4c69780b11fad24d601883ed1cae3dfc7c88489141218ec7bc48158072010c6d6456b85b615ac708463b98121ee4725456b85b615ac5308df88ad70b6c31d8e1f07da11f4aae882d110a0b6c0188e310ad61b4ca86830504da382a31dc2db102a18ec70c481585b6147c28e84c3126a3d94701837d1312381231dc2db006238c4604881510120b6c5308df91c2a099c31d8dfc94c30b6c01882931c61282628f851d098635ba4c4c36d19b925ae290851d1a7118ee29185211cbd0b6e01883ed0a4218ec7b68f5105b63d9c6e489891e560a541368e8a8c7725ac31d83ed0ae2209401f803114123eb47c887d30912120c7388fcf0226130c7268f190a22144c24e8bae941315c4412803f085230443fd8801100e21341f58f791412557c7c24a098a3e14742618d3e92d700fc0188f8b1fae3784608886b181918ee1f6803f262600c47e08c110ff6201c7bf851b87d63eea018c3ed006218ec2b8851b12d600fc412895d26263e6c2d785d71f7615e474e8f7f0b0a0fac403855a92d7387c98980391b4d146e1f680310c76146c30d85710a42229c4b5829f1c1638a470a89891b4d25ae291851f0a3a111c6b08d53090603dc0778e231097131c532451b87da18ec01885710a46147c28e884b0b5e25742ec85d70d9215e428d896b0122111c6b084c3137125ae290829f1846130c7e58f851bb6262479f495d8a46147416384451a52028c544484b8c360fb431d8571104a0a4474b857929960a2c777463b87da14847b38f511b9215944c48f2b009a0a7a262c2050c764ca424d84c500b11c1e308907a8a37147c28e8707084e120c42542eb908a0bac26484c50a351f4e0df869190d60faa018c0f50c3600c41bac0970b7e3a14108c5d90e0a147c0f281f10df2147478f8d870ef62a62018c61b06ea0fb42d78deb28d6558420385d7006201242ec88a701661584364850f141206e41658f4704ae09ac10886911ec2456c7288f0d090e2572348c3ed0d261f4c3488e6b12363c723e9c3ed0a3a367c6e18dad1b7a1f4c62446918a3e147444788010ffa21cc42692b90a164acc3488f3e8d27120c2448e6486eb503415e8f05012202cc4b585d918460dd453045698af224421f6cded1f2e3f7460a8eb3006e15a41f68fe30a420fac3d9880701ba21a4349945c982b0fb47f185790a3a186c76b89111c6e305422385d918463c7c65083ed1fc615e44888fb31dae38dc20e8f7298471c1428f81e503e21be428e8d3f153215746c34c1587da3f8c76b8e370af2244430d85230a3e14746b08d290bb2029478f8ba887db0fb47cb4c13807e30421f6cded05263acc291852100ae0fb44058817182638dc7b98c0905de3eca609c5230a42015c1f688070ff600cc7b98c118ada3df2606c5230a42554a604c41b0809146e781851a980b14746774325864a228a5fdc6b1198d2fae69591d697cf17644ca8e54960b0314563406180c209745824bd3844250ba5aec2bd04c92cde14d8af295932f4c5ae8b3717f62b245f1c74506ca105a5e9c3a517a52b265f18ac915e60b2a564cbeb159230446098bd3074e30541d28b5d17ce507a5f5cbd3074a2d7400883a718292f9e1ac8bd3015e2f9a5f1cc11058a304c5fd937b069a2f4a5e4cb332b022ec2579c2bb13392b765e48af3067e2b725e4c34b068a308a5d2cc9d166526764ce8b3787322f4a207c0590d7a103a531c5c726ad267616182bb17f507ee19e902503f5259665d90628b1f4f4c2c7813685630ac416545598ab2298a480c957051e0a54868483990720b2a17ec99d1dca0bf448048398bf6259201dc03b107104de01d8136930300ec4c0424580760912104c03b041114a601d852885d700ec17546538076) (ReplayFast.packedGroup 6 0x3a5a066c3eb100e21a43fd88110f521db42c280230af615dc018870303ca07bc37c82451d4601143e887d3109e4c2c7fd8f38818f031c08480cd1ca1042608482432aa9042606380230a3a0334728847b1ec210447868635021205346e481651d1614fc795817b15c5053606380cd1ca2008c23d8f6108223c3431a8109029a06fe74581658046006c14986b91ed9053601186350a4214742bd8663095231da084c023061a0c0c745853f1e550336063844f00621c64066846b105e20246068dc8819b008c28f85210a3a3c34945850b2611031e063847708fe1c140f281f10df2033401c8c0d00ae2044403876d0ff621a4084883f12de15740354109806239ac38c8fca819b00c46d687191bb5031e06387fb100e0baa063c51f0a42090c2328463000a14dc1f040318a3e147406680c71772148c6b08031088e142469f40c7819a00c4291851d018e34a42238ca0818f00c40528031080214740668b9f08520534063802302ca04247b784c31ce23e44abc82db1fad0596066851d0a4611145d4414d819a00c40a682c7088a148c28e8ba91a520284544414d829a14740668165173d0536011814d12e6160a0b2c0c7006206f40e18e64819b031c0ee8023037e033406384010062008c28f85210a3a11140b28d7d1a7e10a40848e71087a144436e86e31ade016424d957882cb033422284df080200c401186430e0a1bfc28e850f02ca04246a18d470b8e3eb46dd85671049059628780cd088a137c28e84c325de031c20080230c861c1437f86f90a3a39c47c8957905b635cc3038d74819b031c20080310a46147c28e8d61019a34a421481650986143c6a9822d2af239c2116c0310ad6008a0b2c5230a3a147c6b081ad018e00c44d18420819b147429184010062008c694841d085205347d6895d1edd031e20080310046148c28e80c702ca1074214814d1f5a08ec2bb86e71e2a1464066822d19ae53341b68eee845b031c0b2814d004600c4200841d08523eb437384450bb10596011822d02ca031c1998f1f0c664c8425381468667008c116863326421294330422d82ca031c01185230a3a25ac694822d06661b7426e82011e96110a199c0c702ca147411685231a5225ac1998518845b4e4428e8cd329a2135c6a38397173d059628f851d0a4635840638445021234fa0a6c401006210742138f9e821310040188023083a10a42138fad1ede3e7a063c109029a160c3088109029a160c4b580c70046147c28e843d087e059411694471e0632d2116c96b023e008c321870303ca07bc37c851d19463c0c3e784cd099e0f544ac833d1a8a3c4c58f4165887e10f4084814d0b06008c0b29447099a133c08f80230c86079437c851d07aa25646a29283163d0596084814d0b0625ac08f80310046190c0f286f90a3a08b40b284a30e2619ec26c8d4525062c7c0008ca082cb04240a685830a3a047c4b580230c86079437c8165163e4a0c2528d44845b04240a6858307d9053601185af045a15dc0a686332642511c266801b108a219483d414d804604240a6844512e508b62bb86e10c2e174a0a6c5af0aee05342ed41099e16042421f843d0a82047c018895908260f8c11644138046190c28f81e50df2147469f8b1f1946132494183d51a8908b60118edf018e100420980308213008c76f80c70062100401f83cd0a46148428e835713b234a421483e31f223f047918eff1fae379c084822c8ad716bc4ae957e8a83008c76f85411e062eea2a0c0231dbe3c0c06384010062148428e84451a723dbc209c4291f223f04791841188d6090e417880905d5031e01880230a3e148428e8243251618d498485411dbe031c00b8f55082210f42238f031a7235f454b80a1176e143c1ea86608823104420983570d891506011928b261215ac31a93210a8216b2308c5230a3a34a22d6c7030a4607940f786f90a3a12942538d63165655b47fd8c628a83008c9458635261215ac99086870222047c01881ef0df2147421e84a7094a15041f186610e822aac2c18b1f049e30122c1c401006210a42138fce8ad7147c290851d0a1750cc7818d7c8a13028454c442192ba1132200c0311ea2148c7b3858507d62044403876d10d210047b685631b9200cc14a8e8b04ce09b479c85991d863cac1a4876e88033d9c1f580230aee10044888f568803008c40588170a46147c03c9559081a10842cf84011ec10f8e01185770b5e25742eb42eb87d630346f040319c2238546d38039181a20443b692a71c52008c28482eb1c6210947118e151b4e303440688330ada00c46f983e31c3e142c2568f0325163814235c62b021211aa285c5210d162422284cda71c5220fc3fd8807181a38521f6c51f0a3a34fa175c0311be6008c2bb82eb07da1b9c36d86e11c4611dc70f93db09360fce383805887db175401142eb804615dc0188df30a46147417593db0c66126c1f686db0dc2016400d85831aa50fb60188df300464f6c252946285d7148c28f85211c3e0bac1f687fb100e20b423184650a76002c1f98e1485d7008c2bb85091c3216bc175850b0db61b840a6801b087a077a285c88b00450bae01185770a46148428e8f6f0dce184430b89e90a22354c1758d6a8a13008c2bb85230a4214741fa84191c463dbc37394af0c22185c4f485111aa635ac2d682ea87db008c0188df30ece)))) (q (q (ReplayFast.packedGroup 6 0x85c34c4375858a0dea0a5c14b0d422dec137435f8e6a2f4a152cb8513de23c415286f286673fd41498fe8865700dca80432988f211ec0be42599152504c1bd420b84b2083a0c7c189031e082c00d85ef0cae017c45c406180be018218ac65b0cb222444cd42eb86be398a0c2c2c303090b7e4bc828508fe474a16bc9fb13ed0616000818505760b5c1b58329275203dc2ca42d7800206141b58329065632e400086c2830b18d434f873d06c20b9c08c802703090b0655c8aad069a2a9a0dfc2ab04f504ae31a82c10a8e15ec09582e9004e0a04a5a84b482570b042a3863527b21afc0d582d7037e0bac09541bf84560ae41ac8b2c825704ac0ef84ac82570b5c0ef82c106d60cac16f826b067a1afc2bd86350c860ccc2398175037e4b245be872706ea0a6c1cb8315089e24dc15f937b0a6639bc6258855106a04aca4e8c3e825724dc29988570bba4dec4a88ad912aa0afc247811f1c0e025c5d380710e5e04ac0918591017a02ec3a580e504a61e841d691411d36469218ac39706ea0a6c35f817516fa077c16b836b05be18d423981bf06564b24135833d0c860c541cc8727126e2c5c2998855112a1a5c38083af025a34249b58ce8875f2c549b58b0a862b1c9c2478937062a1f6c299439786ea0a6c0ef82d706d60b7c31a8473037e0cac964872702ea1afc5be848f126e09ac19e8643072e2c4c6838d19189229dc68d812d062a1f643eb878f1126060434b81eb0e0215746774315859a190c18a829105260ebc4e68cbb1dda42d21d7c98721d10e5e49b87c50fe621ec3f888950732315c15f8c7f0d2e1c049f243758d7e05d45be82ca86670b5c0ef836b06560ca436142d78d7e4f64160857b283e335413782cb05ae1cfc197831d8c2a0162175c22726a21e0c73142db817e1cba160c1df28090a2637086db0aee097c1f9426180020044165425f8c5e15dc33181df8cb6031c36d801b03be173c464800c83bf1cf406386db04be006c32d81de84bf031c32d907a8487006c432423b85360b044484117855a4bca063c6590cb61cf400d80c70d7e4f6425586a70d3a077c08b88911dd645cc507868f0452162a063c6a70e7a196c32c941f018e08ec6e281dd0dba23947da92d900361a740ef85df11822244432950b25e60b2c1148ac7066e090c4fc825b91661dfc1cc8ada848739b44be84d115f60bec18184b915b108ee76680c70d4e006c32c865b0e7a1a7411d80010282090c36e805911222194507424380361fbc3a8826104dd08ee34e80c70036196c347854f0969031e67c823b0d4e03d4a0f801b0cb61cf406382cb0562096c05b81de84771a9c137400380060c72116c00318e108460018b1a81f7000c07d41f38006510a0f8c00303e507be001875a83cb000c44141d78006219a0e1c00310c106fe0ba8e2082db0ecc6a04165844e4cbc0eb414d8e7a1ba2090c64b1d320c340be410988de3f6c23640f982c61f92079c147283e279425640cd800605741da885510a220ec3ad8f8f1215031e353865b0036031c05b806304be0b1c00d865b018e02dc30d87430cb2219435f871313e24bfc35e8ae90afe1b7434581192ade507c255842d13de157c5008b8511661ad44ff84cb17d62b5a063c65b0cb21d0c00d886500b219e40a582c7002a2d7403140318db62602011c361113d002e07c91b88007000c7a880f300063a447c581210062031c0118e57008e1c647c2875d001611dc7bf402381e6000c7488f8b024203347bf80231f0a12141868f768047000c0118633018e1a9c0798e91006237341228f9102123de2063c0f300063a447c581210062008c79880c71f0a1c6472b80cd08123dfc3d08e41048a4abc0a640c780063cc47c5812101e63a440638e57090a0f9a063c02302ca00c49ed849d018e17a20b2c0031f1604840798e911efe033423b800b1cad05367bc8c091f2104860018dce81e7008c67c8030819b11fcaab888e818f044c023800128ae006c0e381cd16f222ec0b6804e8017159c01c83e10ffa4ae43fd882d0062025c382851f03ca07c437c8521018e1194231800b0a7636dc2cb82930ef5031e018804701ea101c14981208007031c0668f5d01e63e6c090856d0836000c28d4121806203d404b8fc11d0a186c1084109883630243dc886281e7031c0668dd7018e03347ae803105de3a74022857501ea303440888070eda1ea43fd87d11e72091c0b9812d296a273473040cd806203346e48c0d1016205c07981091eda03d40908f5705de3a2c0a682891dcd053601885210e4a16ecab48ec2824300c420f95631ec23b9c4c781be821300c401180f5021103ce018802301ea03cc084c5770c3624441ba40f3819a3724606880b102e559c403886910221ea43b680310e0607940f786f91eda10147ab82ef1d1600dc2b78f67109e3ce47fd945c819b03cc06680230c6600c433186a71e8a0bac6f0881100721db479c812102e639ac023944c81e7033401186330ace16141f5880710d20ebc33140cd804615842bd80cd05d6201c3fd8863112e36ca066c0cd004615dc0188fd7016210941228fca819b008c2bd85770a8e18cc01883eb1022201c3d487fb02123ab43e8814d1f5a022c96a92dd019a133c21f848514ca39c407981cd2711053601884191f9e1c64738830d109e379a084c0230af6106c21280cd0526) (ReplayFast.packedGroup 6 0x11a2021c0f100a6426c30d86e50dce010c08c816a8087429c46a954b098a11c401f9091178e010c4b641198c3616fc000809104624f2c1be94dd1872111c23340f18c36229c05994a702324c6423984c7093a03c208cc6e701660004a538fe5046225d40598001294e3f9434d84df1ca5032e853909b213e0c44310875480a71b9c30d86e50232552c1f3816b046200042df8513279620c401f844701960a6c57989750a52131c02985df075e4db44d740cb87ce1b9c30d86e50232552c0b582311062024436f903b00024f2c2df85ff0a4a126c343849f07da252c2d780cb01ee013a1f6c1f504022bc45e38dfa87cf1b9c37281192a96025c30d88a709be16fca0f850f07ce02449ec8079857601e40778447039e17fc24f852480f33184223811b12ea01e21f3c61b0dce05aa08cc3e70956046437383e7180e2354287941f0c361b9436f86e709be16fc12089f51ca61c3c0518bdb01224f647ac844702720fae631866d18fd09064538b2729ce0dcc3608bc682331b9c1f38c0711aa186c45386e509be12ac0a38241164e2f1c1b981188483051c01f81bd0482281c1ed43e78c360f8e37384ad000205aa1edc54d04250ebe0a385cd007d0e461b781a117210e3e14591bc84971c2c389871b2826092a19bc305060605f2194c0b1226d0ba60228ff88083010c0208d80850f24044ab90df050e43ba08dc11b1f7909f6a0b824e845b0b8c31e82e6839727541fe936b01d506061949263090e44b2005c00b1b3905b604a84d5298905362eb844d0b5e4b12082c2671c5501e60008cd115e63b1409c8aef1ae611246b7406b92ee2bf433a8b3e807f43f40359053007e442403c810521aa0dcc14590ec820b01ac0e5905280f300fc30d910880d700fc884861b00d600fc884818101ea3a147b785d902d6143c75088d528d62dfc7e2406b807e3b5c884403f9e4e3ff40b688050eda1fec951803f20a601ac0a6403f9ffa441c214803f0ada0f34724883f052a1fec40290d525461db419b826701c2037c87182370b0e3e1c02a947f29461ad403681550ce20a6c11682711e824bd488087c30f8e01e43ef81f10e960414191422d812e27f20c0cffd045a4424174905321fa00fc1c79107182220143b687fb254615b4882842704ce0cdc87180e11f0e0154a3f94a300da055414792f50f1a0602116d107071e15e448891011ffa16fc174905321fa4414724827d014f01e4aa188050ee2029c3fd92af2546159c01f84270b0e01547c38da328fe1b2c35a83890e62037c0aa86710bce08b41fd85a7081507963e481e4871f0ba482990d503970a540e5910885d30e3c30d88a70bb243f407a8ed71d0a052ca5a90d505124f6434282e905fa3dda1c7d109029a43f48829109084a0e3c883864304ce438c21a8ffc871f43f48849105084a15b434283db0ff62014951876d1ffa3c9c035416982d200ea19bc2671b46438a13ec26721c5097e370805883970a1c0a590ec80d7025c133910721c60154a51947f00d601b410d80bf02aa34b20b6c56d07be43f4214841b20a64404177814d85264352079d3e32371030e01f8039008a3fa2018c33d0186077c079801b1caa00c443e40f3829a030c0a18a0f067a507c49b81df1caa19dc33489430e7a552c60382fb15f61cdc4a38e130b7e137c9d6936710aa20ec0798add073222940b68ad5184e055c76e416d868a152c57040f3867a03cc06c816d15be229460f8c430a96311a0b6c57906e62b2a0a6c0c303be1cf4873414381860cf40ef8e550cee250c39e954b0286143c4438f1f035a0534250865312e1050e061873d03be0cf46038e550cee08a415d816d2a96507c223814282db4f642fa94908287050c947839082872bec0a185bf10f9050e0a183dd122e39fc5d28af9068a32ac5f48cb51ea632320a1c5e70bca2f944ce40f398822c341a08c92819f4f4c12f88bc818705b419e941f01e61f2c55583af071e13d406786f11c424f4c09593a90d9e0cdc06181f70285033ea0f8289117a033c3678517018735a445681f7040e4a2406191d482db0cf4a0f87cb01e651c40518aab126e0ebc26f852d10ae17749dc9085126503ce1d7833d283e08a4555838f0f9613d415d80f305124ea400d8143039605b413f868f0b1505b625a82672001050e14489d1028609f467c86f281e70cf4a0f838f15561f2c27a8229058e0ebc07986f1117a274445386cf02da25148ea8ac7066d05b6048868f29ce05b405589b881e7006c19e83af0a1e072c4f983e31c3603ca1f1c2bb045237142c5833719721b0a0e5c1cb015602a442380f0876b1b743718058875f0cf4a0f8ae6872f3194296437587423532152c2bd17ed084e1ba82c517422e7c1528b9f00022abc109831f05862e22109c3af155e084c1ba8b9f072e2e8439b82c3057228e49ea8b58875f12ac5d14397858a0dd65c4839916d500c646685cf0ba21544018895a854b28e456082b916b109a631b8a948483173409c8b6e8297186c0a585d8842f1c241bf414b8c3602440a582cb0552186c1b9826e829716c430d88df012209040a58f2f02d6262c7e282b91e81052e30d8626818f1ddc43b402389561d0c3f482bd088a1854421814b08720b1c05987430c360af4421814b0e26031c2db82c5296a0dd4964893f137a008c15240c79086186c3a180c704d2)) (q (ReplayFast.packedGroup 6 0x1924000820b01a20934120818902c2129ca30839d077a13dc0308a730cde06d452f8a4b0fba12da0dac001148e0edc09f81410036097407c88cf1172149c069808f14de17ac0da86d91112075a0dac6ad0d5e1ac453a83f714cd018610580d1048206240b0832d094e0e741de84f70c925184330813f0282047c00d82231fb22e5c42a86fb0d5a20d444a8697091a0bb4227886f00c208b4125941301f222e45fd808f03690ef6105832d28c206240b080d1027e0504000801b07f60ef45648d0314e21d1c337822304ba03e446788b90a4e034c0478cf710ee17ac42881c311ae07cc3568d05198a0fde7bd927713810fce1a6937a865b06240b080010a2e0afc068818904161984113832d00be0fca196c0d1031e149c13384b480c3089c030852684830cb412080d1041619840c783f708023cdc8538267052a45aa200cc6d073a341a1fbc0d1065a0904105866107ee4dec1fdc00114e2310c68582230c92129c6a78d0287ef06240b0818f0b7e089c000801b1e6e13dc90a81c91396073c38e80db0be50cb6120820b00020cb41fb8d0d189e29f468e84a70c96088c6a78d1287ef0cb4105800107f6320c6ba8a9d094e0fda1fdc24126f50fce062825d04ce243a196c2410416348c9bd8d9084830344126820b0cc204fc0a08001003605cc120825704ba063c45c80f901a6023c196840707e61004204830507f5101e6418d1d069a3642200c32d0002006c09f81410482034412e80f901a6095c126820b07e610046b38aa3080a306a200c00104160344126824104ae006c09f814104ba03e4069832d07e610242038527031e198432584008813319c52e840517b9101e6398d7b069a3432202cc9526c110062df829511fe210c17a432d84160344120818f04ba149c19643fb8b7e42dc8668ff700ae158c85985a307110cfe52a8a91069a29c2196c6610da62532120c0d1041600045258747121a088c1078ee910a2215c97285dd0312058412080bf1356000452580bf049a0a3c150420f985e279c19f834d197d03461378843027e050400082cb01a205840ff89588417089c0008189041e09bc0c7820b0596186c165837d07f212d2105c01b0415083e0c4813f028200044218267065a0b2c76680d1175d058600d8161041d0fce39d8d5e87db0fb41cc839f14650fb652783a5146d0fa61b08c06831f00040c743e780723e1a1ddc70907750f3e19b8bc6812716cc04942038402080a0dfc08d037d0eb6144812a82870b1c0a1432b808a0caa013c0270ef908f61e783ac827b08f409e43e3933e01621ddc715132d0c2e58e89828413081c104424b845a092c36742f385e60c2c86942f182fa21bc17882fc87670ecc898911308ee44aa1d9d22f090a46321d4c09f14a1029605283da871f158c1dd4281855a0a0435d8058866713e477d84db0a590ad615a8b25074e2b6a15ac2b50586288458f822306662c841d48b230e620ae44688ac5283e4f242f380bf04264d949f389a709be0e3a1d4c3e307660ea458143e384260e9456d43b38d7e00c40ef9413128e384c048829f00090ea61c68ada871f16fc6fb8b0286fb5024163812b16cd0cce16282b596160ad41d08b24856b0ad4585803105b30e7c10942b596164dec58f428b99e62c2c673860f17ed09e662e83a1187d097e199829104f109563b986f726fd05263b992e5294a05220e5cde31c8e2b941a68b4c838f071c0e542418482501c6fa82be84832f845e6834317fd072e64c8c4b0686347a0e3cc2b118d04d62838da9026905a655c834b1729044e061889b25524042082c001028e08a44bf401f802e007c3478254814f19f4461408380a2052c249405180a20b644fc808300a215a42df8af5071e044c14591bf014e099c08240a785163b8405391c282270a2c80f41058516465a041c9f9000a016a028c9f90c36014400285d880a327e484081c700a215a40b44051a142429c84d861b210242744828051007e020ca739066810716a404184830ece1fec40092af10e6102c25884af213e044ca3a847321221304364892480a3426c85389050f6e20143d4810500a2419a082d09b2142427484090a7120a1edc3fd92af0962427c04185a9081612bc4008873100a04143ea9090820b53b408292be838f186c7b785771222241414290671d9a0fa40ee821282d30a148334167807215b43d892a3100621a41ef85c90b4904663b187fb27ee028c1ef402f80364cc404481c7039a0ecc017895305560022078c0f11d3e4642078c2931405032e31f913681571b6c12f40a983ba4cdc10940798002276a029c001058e00140a1823101221b7c37385bf2796111c81d8053180e2bec15d82b50bca179c1d4839f17f1014e00082c7000a050c11893cb095a3a24021c0eb039617940b34005800a186c00d804300a60f8c03c80ab015205a203cc61b114e010c002805307c602449ec850f283e1b9c26f85bf00f1014e002804301224f64287941f00a61b9437388d52a962bac07a90a7213e4204142928d20ce1204a73803e80870014287941f00a6186c45386e50dbe1b9c26f816b11aa301caa58aeb008652d454086190d36394a021c16b11aa137c853909f0482394c23e909a800b1b9c02980f1214e428c2b2861b0d92426c021909f0196188423e803f106205ac345864f1e6a144c4428005095e) (q (ReplayFast.packedGroup 6 0x3d413c82c300020b1c1bd9359018a047c0a78399074e2c6468e802d1a4109e617982c304f10cb61f58c4886370e8462e42f3858e0bcc16180010e1e0c6c6418c8705761bd45ee431b85e60aec16180010e1e0b1c1d08c4918962f3427d85e714c50bce1d3839900020b0c16381b11a3a348458c821f07ca0b1c69085e705e50c262f382bb15850bfe01c83e085fb172443f42f385763002178c2c703ae4dc45794185800201341b5818506750bb675c93ad17f10b064258472854f02c4706429f893e013a14ac05f0061009e1618026838307041bf41cd839a3572144d079234210a48cf414b9292052c02842878c3a1d2212ec34b06822dda0b4cb4505820d3c0b4424b8bce234a120c65d0aaa18c431a8bac846703d425a405d91820172118d363025204b45b7422581ea39b2105c05f0bdd076632c823b00b9067e808829320790486059825e821b0434090419d8dc61982020c04121ad01f69e9807c824f179c398860c81f32504378402786ce2f8c1e08b0f031a03e4252820b028e0f04587874503ae2ec4636812706ca00fc1a08cb105722b242f38027114609341ff8144804f31b40a38bb107822c3c0938365007e0d0465882b9159202fc1db867d1ad6055c3e381f1033a067c66c8d6f004e18e4a4a87a5272103e607c8be303ae28f454681d90129082e0eb82b915822b220ecc5e711b1075e0eb8d0902be0e7c5d941d79ae6057c5d981d7151e027c10a809509fa0ae41cb8ac882bf057c59a822700be35cc0ec8d0926f60cf425592330e8d057e6b9817303b234240af820b1a11083e05c94aa84170e846bc420789f64a620ecc1d7151e025405182b9159202fc0ec8d791ae6088c0f9c72d09f64fea0eccac903ae2a3c5078d73117e35da0ebc001166a0b0c68481d90586075c68441e184da0a1a0eec05f264907661a58c6e83af4dec6b941cd80be206a0dac5d9051202ca044c08f011202d20d3c3c50465063e47a86bf11510636481879d13a5061e02f88e482cb1cf4465416186a60a542204095923a34bc04a8d3105720b0c5648ac114fd025604a82c517a1025604a8ce902c20b146984161812a33a41618a7f05722b245608d2e812b0f041cf8213012a00c41d08d34812b12ac02f822708c20de2046c08d012a110a0afc03126f50246021829e80a716e4436404382ca000416380dd00a6111c7b785d9132a25cc14482310d3a4f2c256848f0d0e126c02194d109da057a029c2c70bb2059402980910e7a22f4355409182ca000404882c3030e4f2c00082c7057603d40b08050830f0b1c2ec80910002050c07a805082bf4844817920302be47ea0b2c04d058e059436d86e70e461a947844165858e2cba0b0c7cb03962aac37a893282bf00e43d94141894e11c2002c6eb000a1bb209fc3db014a0ea209ac2fd05e20c24179412193260afa08dcb9b026a181207cc2b9159103b64e38ac881a708ac0d68505011e0762068c67304a50226000818d030e11d2006c4ab1a36089c02f8461000203e4624800d04da0224a0480d08113312495f83ad0242341a006c22700be118400680ed011203e4624801b264a26dc0af804901a65024a1c8d9c81f334741d38c4881db312406993d9074e3472069cc4901a30e34664402b80be0592006cc4919de000453b80a300be257c113800126b20e1468381a9035a506c7da81dd19de00ac08d81a71a7a411c1dd831b0aaa152433f82ff001a175a015c1dd12f61b9c1d681df00564ea420a402b92fa0bdc84b802b08364252043c83d0ef2125c0f581e101cd01860438060811f073402f804712fe081c07685e880c33fcc7ba904880bf064402f82b9000201840a0805f03120b1409f801b011e41c44ac408f803608044f04061811e017c11383c9031200440308661058a00040c7826701a2199c93983f902d612d2068c05f04ce063c0c48011058a089c2aa84c10b2a12d2047c22700be0f24384870b0022050400d93850d9e4e340c788cf1172149c07c8cb903b6023ca57406186ce017e255813f0282000400d820b01a20934120818902c20cb4a308061036a017c2008a5718922f5c79b84a718ee19bc14e890d04ba03e446788b90a4e034c0478c63141a1ab435786b118f230dc4e082e11ef5017e126800100be310c52784f1179a3cdc27b8ee9017e2e5c42886ad0dfa1abc35892e5188e30c415381ad1901017e02f937a81b73cdc27b8b3d0df62e5a02fc22528c2093409f81410002006c1a381d70402034c02f80db03e60cfc79b84f707162e5c9a28a4c83e707cc564840518bd07ce1128f3709ee0e2c7748b9710a21ab437e92e52826228c5e541d783120504113801b0fca031412e838b183906d6030820b065a51840c4816101a2093409f81410002006c6418c4f0812034c9bd87e504ba083a030c20b065a51840c4816101a2093409f81410002006c2538061036a075c6868a7d1802344c32588fd299e097407c80d3080a34020ebc00104160cb4253806107e606d668e8d75153a101c1e58d8480c30cb4253864900c20e74200820b065a51840c4816104820344126813f0282006c5fe8d0f0cde06d412e80f9119e22e429380d3011e33ec2f581d7114254f468a89ed27ea3dec23885550a92273a0ebcbfd076e070c0f986af199234544e09277133106d6337890d192e1f748364061865a) (ReplayFast.packedGroup 6 0x6320d3c001034d0fb600083ec88df006c4ef40a5800202921c8c001072111b60008f00827f000409f414d800205321d6c001075904ae000812a85b7000416d446b80021562158c001056111a600d858e8633000418c4137803604da17ac00105e9119e000872e88cb00045bf446380022e9a226c0011f8911260008a0e888f000456544418002208221ac001126d05e60008178885b00045ed442b800213c2213c001150d109600d8f3a82d700040b5401580020052210c0011731107e00d898a883b00044c7441380361a02208c0011241068600081a0803b006c00e440b800252d2204c01b1181101e0009470880b000450d44018002510205bc01b016d0b2e00082ca87ff000451143fb800228aa1fcc00114a90fde0008a5c87e7000452743eb8002295a1f3c00114310f8e0008a6887b7000453343d3800229aa1e5c00114390f060008a30877f000452243bd800229221ddc001148d0ebe0008a8a875300045374397800228ba1c5c00114e10e160008a9a86f3000453c436b8002294a1a9c00114b10cfe0008a1686770004528432d800228a218dc00114590c560008a5e8617000451b43098002290217bc00114690bce0008a1485e3000451f42ed80022a7a163c00115410b0e0008a1e8583000453942bb800229da145c00114f50a0e0008a3a84bb0004521423380021132118c00114d908a60008a9c839b000453e41b58002289a0bbc00114e904ee12e88a8822f49cc20b403d807a091a03fc68512ea01fc16040ff8b920252059c4e912722fc2054c04b039901f61e693051825018603080a880d355bc03e82c7057a0b140118069088a10ac08b807d058e0af4222842b031601a603e8063058e52d430d837d0e7e0af4a2c802310860b1496c81d303a2111421580b3044a129c0bb872107a601a41e785568167186c01889ee80fb186c5be86bd00fa4b5435f86f1058e0af474a884301660eb40da826b0112186c300903f0abe280416b86f3170a0f9c06584cb13fe04ec07f91ee836b0b1c30d80b3108601f45be86bf057a3a540da89ee820f0edc97288372686166c2c488ef28521ec40f781070ead060e0c18d92844b058c0ee421fa2ce4e848fe421d814607ca101d3a90cc24c7c14141b5867a00c414a932a833b50241d686f0819f0a4c14890b0815b017c99540438c36024402180b3036a033c72a816a80e700040ce402f808e00ba007c00f00e6204c05641cf819627fc23f925e8397186c25a419d811e4cc20c2c19d027b4ea409e412f81423132092c12f024a02ec05e876482a7017c7dc4143877e00fc18682f722b104160a881530ead03d699e8d510d29013624d89b4805b38ac2388d50801340e45cb4001800200249bd8001009a24540044001830a00b41618043000200c4082818f128d01360a18185005a010c00080f5009a087c0774185858600b40c281df0012073c00483990395078627a8ab08397072c1618001005a06140ef93cb00120b1c1cf8b710b923ae415d8b52839700b40c281df05b200220c2c009020a06149bd8914830b190c0f081cb058e0414004802d0586010c0008b471b1a08746c1820301ea061410fc94900a216341124203858e263400441e18396041422380090586000416385c907321c3c19641cf8732355a0e5c10502874dec0044105801200b4161800101ef00c41cf816881df051c01f80dd84622f22004c02d01ee03bc07a822901ba0b0c6838043000233bc0e58105009600244e888af261a08ca004c02d01ba0b0c68380f7039603bc082804b01ea00040a18229008600220e5c2c70586346467785c901ea00040a18c49162604b4021803f12fa445482f8427226616340f040f78586037462480011626341c09682c71a32010c0a38cef1342172407a905e81bb000406e80f7056900260e782330926002408bd51306d503de06e800105860b1c58a85c9161e13d418483dc81bb0b0c0218001058e037462580f716d2051c2e680f51b3630fa07bc2c301ba310c07b84f5187d03de16180dd005a00040a189f5058e0b0c62585c90576217a06ec21f005a010c00080dd01ee1cf433e8117039608a40a181df01de0a2c26f853110aa1e2c1768d7f029e013c0108203175e0d844ba42ed812a1724178428b8086072c01680f703be1bc20e5c0f7005a1cf402182c30396137c12e427989f2025212ec18f0ddd072e08b80f701ba087c01682c3008614c442892e5031e0e9400d89471336230418a8b8b05da2d5c1468a94822f0b0c1638eaf005a03dc39e82c300860b1c0ef949104b903de16182c701ee347c6c98855112a00040e580dd022e34442f881d6822f0b0c163811701de08a40b780c504bb0e34665411785860b1c75740f7843e0b0c000844701ee339c9d682bb051a0a2a07bc2c30b9203da06ec21f05860004163811706d6326c13c825d1d92215c43d804301ba172437a903323fe182464280f5044a0a24392805084f3347c0578c9884bb1ebc6794117822e1a9c0264117805a0b0c000811700620e9412e4117805a1cf4161804300020ebc11481df292203d407784f300a2045c1858009026a25d459b89b28013077c39e9491022e00245d7868f291221f41f18281278100b6179802d05863e6461f40f785760bb2016c02d05e603dc1a5831a81ef0bcc00082b4805b0b0c45480f701de))))) (q (q (q (ReplayFast.packedGroup 6 0x57e62082bf02be2b6462483f304360184625873118860b2c0308c4b07e64b1461f83f5014617241b8415f87e602ac5b48215057e0184625815f189205865948ec90e02134a0afc3f301562da410a8061189631247648853103e054c2f38603179a027c96282c9187d054e62483f301562da410a806118960f9461f809180c21724625406180c21114620406187e601840a98c4e80c300640308c4901222b6415f8d9310a24b940af8c4f06560af4618924f1799057e1f98153818230fc62483f301222b6410d821c812302ac030cb69189230fc03083f3014213f4a5580bf0121016e1bd8153187e311c6258c4f02c22f341f983ab16d2028c02d84ef0d5e17144a8815f04e2312411187eb03e64d5c1038dc70012214442981e9017a02ec2f085e3000e159442087bf103e12fc08182990ab610c20afc15f137905861f983ab16d2028c2c08829001a086c56c415f9e8e0bd4133822d081612d20a9c3f3188e312c61f8c412916208c4288491189102ae624842b07e612ac25382bf188a310c399866f0a6621544288857112a21042ee80ab067a062c836941d189e190c0af813b02a61384623415f812e562407c415380be089c09d9359287904ee28781528157061c62484ab057e1ccc215853310ae1774429881f10aa20ec6218c3f09ea025c2538c450cde017c11383f3032a48cc0a78c1f092e152c2278c47277250b44438bcd188232bc6274091857a2f32030c7330e5a0afc02ec019189d00760b081812266496c24092668033005c39e8019067a02441b2836111b6251c37886bf09be129400e8e530a723d6200ec019003a09b400b8361012221f44a386bf064e0da439e91b906e61a3c09d84b4803b005c39e82ae8033005c0028164802f005c030869d0e7a196c02e815f0d4e2a1400c80ab003a0c040fc8a1308862ba4935857f07aa103c0ef868b094a231427681d105bd057e00e80051c41017600d8233000a007432c865b0e7a10241ea86bf00ba057c04682a92781017600b801b0d4e1a7402e813788ca0762030c1df0956051a00bc65b002e4a7200cc01b0465005e002873d003a196c32c80170032012c024869d026e15fc20781df0d161bbc35e84730766018454988af0d6a39dc109401b83be0b1400d4413a6364bd40fa8c80881f103c01381df08260e645c64413874a103e013840f1885009e1628026881f077c1cf8b6c825f085409743f98ae2420a02ec65b00b9081e396820681f3001407c43a3812223da059c0b30e2d0e46047926c833b0674733437d800a52421b9c00518050dbe30d8870866b017c4af4333800a4b62000c005000106360b9818c8657186c1be420983ee082218ec0050e824b6208cc0390231086610c833281e703cc93843038e3248ca180c73d14210abe0028bde839f104c19a41a1930611b44da416b8c3a0c720a6c5c5162904fe9c589aa809b06841b781cf0721010e08e804c800b016c30d8091000a07e498d814d08c90016002861b055e25cc226400580b60c04389870b0c3602440b584ab180e00141658449004e0c0c3768513055e010c30d88a70122051c48382e5079e04fc4bd852908990c0e04881f92635001630d88a7057200142bc8373088e036411940058572016c048816b09560c04389870b19aa0014376903b11e903560a580d501290016389870b012200c4002414d8af205320b5c61b02d50c0630d809117ce26540b542af80b6186c2d5871b132a3cbc048841f02d5010e02d861b01223a14a0f8ed700860ac4137404380b63a1415785af25aa143c02142af8c36016c0488e85283e0b2c18082af08990c06048898485b72394018414d8c36053416542c987ea0a0627e842e84870b1411dc2bb07320faa0dec2c5057504ee140827a81c73bd413587ce8037006c28c801d8d3a1a9c1da84090bda08ca00dc69d0d4604ec00e801b0cca0c640fe401b8cb2006c11d8b9c803b04ec25581470d3a1a8c35384a50d160c0432c801d01c6063c1ea84090465038e2228243081e0b24276401d81c6007430d8be681c710d420880dd0b9a03b4296873b10ae4dec16d85dd060606f407187f8803b1a2c88c9111200644c489980570b0a159c2cc86b510d22e1c21488070b66416c2de801c8603051c33283010c6607f44f1882700f6446488890032262161435a85d5185a2e1a09dc6a30aee04ea180c41101ba1734076879510ae4dec2ee83030ff205ec1d142dfa63a4f141d942d38a224b540ce851283a30744186830322c9074686d8301007d073e11082f082bf3884234404185d20cac02040d381a604ae09583ad1d0904aea048e8481a7190c034809701223a142058cf9011e077c09580d309be07442879047033a40fc25d92d50466110425392c51e0609ac4688a010abe0b5c0af82bf039e075c6358c3507f231b43af8ac8839f073c16985c905bd0b4e63f8f2506a5057e4bc80550072132c23b815f025a0b4a23bc5c908ee36dc16fc2df1e5911de9628477125a0f7405c937688ef0e3410d8477182e4e74670438d871a2c1a23bc73104364efc5648be9025a4a0a069c47701223884742808f128a110c7428069261a11041e380d311cd11de0348232833b077c9d4400180020672017c001005d003e000800e83b3000441c401b80360762090c001024111d60008a5a80bb006c02e418d8002) (ReplayFast.packedGroup 6 0x138c0e6817700d204ea021c2c5008602bc42885330e6612ac14540af857a0b141dd80c90bd6185430e92e51046493c151934316224f341ed8271049a05dc1fa93911382018c102811d0785010e16282c3057a0b141dd80c90bd6185430e80af1b2621449728823249e0a8c58893cd07b609c40bb83f525924e4402189c0815f0af416283bb019200ec300853510d2201c95180af10a24b94411924f26862c4421d93cd07b605dc956858907ea1b1c06640af858a154c1c540ab819e41a2053c33d00d2008c7428c1b15a60d1c1128bec811f0cf414a82da80bb09043124057818601cc174403b9086186c01d9239052645d201dc0571086186c81f8e850076023c02082bd01960b14034844500ba46441898d9724d10176421861b0c0227fc1498357116a0ee42cf801b07be0e8416e40578076186c13680f08077017401d805680bb111402b861b054e0d5c30d884313d5015e42180570c3603c202bc063057a0b14034801b002a3a1442180230c3a18541ba80571f32087a02bc01b088a015c1a882250569015e13289d50a8a129c02f822703421d1c50589268077210c162861b00ae02c401d904a80af111403485b706ae096201dd03f04ea02c41dc9243242e494c02b8419060e499438c8328801f003c0029032801f003c1338293201d003e80d90310b0e08dc814856d079a09bc02e823f00923c9c177902b0836168401d889d0ff61e7c67c90350c461884811902d0836227440287870ff64abc01f8311001e2724aa8403b807e122423f8485206a40b481782090075017614b8fec8067027c3c98087090211e495a401b846201742228ce7018233bc1118005134a26a400d885510a2215c44a85dd25ae50b401980a7056a01940558cf3054a1ccc41192e50c022a549a1843b00ee09340838063015e39ec1368331051e3e1c8bb40ab99de017405382b5088a339c00d885125ca21543c584a5057a33ac5fb809502ae4d0c1268063067a35fc02d401b846233bc43b801b19e5029e0b9805d088a339c1188cef134a26a425584a7012a33cc675873310ee19bc22e885510a2215c41d92e50bba50b401980a717ee2a549a1807700aa11543b240a7857a0176053805d095633bc1188cf1044633d46d789dd1ba20022053c05d095633cc678823119de041410980ab013e031a02eccef19e21cdc11882230a66217402e80a719e50176a468cef046233c4111805d17ee04940a98cf301a24eb41f28ce70bbe036496280df04ae50447818ef51ebe531408e8171098600043a440df80ba33c4677823104461cdc2998855012a054c67980d1024a06e424788950fbe0ad40028c910f6a3aec0aa8789013a0204a1b8eed1236487a068c2b5046233bc1118125036200c40c18231056a019c0328cef19e21cdc02e8223135200c409f809901be048c39e801706fa0fa42998cc100b6324442a885d059e055410887df06420c8ca1b80fd01a1048e118813f013200c415a806700ca33bc6788737044626944d48cf31b26058442a85910b2622540918ceb03460fc44898a2502ba17049d64123891e33c4679823119de088c01881610b260ad46c9885d10a204fc06f809900ce019402e8bf70e6e26944d48123286e079c0f6815502a20244648874b047a095c08c91a48247123c118809900620ad40338065134a26a404a812d02461d5c3a5823d0f4e046442791f504da45b209fc03104620ad4033806500ba2fdc6778cf10e6e088c4d289a902a633cc09f847502c207ac05d85910b2650dc0ae848f012a048c0098253047a201475d8fa11922095c8d2415d856a33bc6798d9310aa20ec4d289a913ae33ac42d83770345054e6778cf10e6e08c41118533014e2172092ccef0462084c04f82b519e21cdc213813f10a607a43c882790462084c04f8c7d012902ae6778cf10e6e08c44d289a902e612ac67980ab19ea0414109809f012a13e409f81250fcd04166778231094e089c02f8ceb08c254d43378c9110aa057441d8497089e221c676854b012902ae2558cf3046233bc11189a50b8e0eac10984a7044e017c67584612a6a19bc9d683e51922215442b85e10bc6057441d887b0932125c76380570b26025422988dc803708c467782231d9231442968cf119ea137c00d836f0d7a078a053c23300ba2fdc2fe80d908664b14055836104c6504412b930d011a16ec053815f02a502ae2528ceb046233bc1118cf11d92215441d87e300ba32449c788d304b650aa048c21103de0186a3f81050f6101766788231158233ba02dc06100b610cc119405b988202440308c4b07e63124215873700b62f3405f85e70aba30fa02dc18116d202ac56c868b00ba30fc1f980a300c2312c2e4842b18921b24474820709f6167402d885300ce0bf42f187bf278a0dec211829883030064624806118960fcc62792d309fe214c40f8c3f0b8a02840b2cca9085d02460488c4882bf092466a415395660b842124091857e057c620809115b20d24573833d00c2312c1f98d9310aa2144429883b25ca207c0a98c4503463b2c227876f02ca17f406c92c5282230fc1fa816d0146172426f842e82cb0184625816507e5054e0308c4b07e638ac812824d02c902460558b6902a6018462583f3189254d4429881f18920fcc04f92c5187e0fd4048828082a701846258bcd0bce054a0b2d5391799)) (q (ReplayFast.packedGroup 6 0x320a014c12f0b26009402d83eb17ae02fc2f383b7001e0284571806500ce086c4b38969000a0934137804b046e0264a0f8c830b8e14f48ff88751102513408c809100ea4832012c3eb17ae02fc09785e7001e028457180670436047c4b389690e72187ca00802917a61fb403b92e5114600940aa806081430fac09781db00b6187c3fa87790f2603f415f873100be2dbc0b9811f12ce25a46368c570142140c0cc81c483b7017c5b78135857204bc1f58bd70bce02fc9f49521190503f60ec805f16de04bc1f5801919060ae49c98bd680df0fac097805b02e603f417d861f0fe21f7c39c8233185205540d1829b03b601940338969049e078ca128ed500de161c6e540fd8346016c1f5812f000a0c5c0f7902518ee04d430f87f1107603f406081d918c60afc7a38ecb04de10743b7828918ad03f61f5821b00b60ec409781350c3e1fd40d1902518ee055c0f88739046607bc18b829b03b60194033817312ce25a4002824f01fa1d3c3d684ad04a2006476791a0826b016c0b9839f16de00c409a41d983b2016a0f1c1d9057d076e02d8173001e2aac0ecc019026b0e8464140f985722f5a05bd4a300aa2642049c5c901d501fe4a7896316a1005e05b80930086078c09a84a700fe01a400b407f81f230ec04981a3016e010c21f941108164f6417182ef000a01fa09ac0b7012603e402181e305de04d203fc57d00fd04d601880b7000a27ba07cc093016e0014047804303c627e2049c09300d203e2049c31d0e8208ac002887d0042094c0498a9303aa0cd434740f9800a4f4c710831d0e8208ac473809303b502de2c680012619005e00b80ad095901fea04930d000a4bfc1b98043087e094c0f181d9026a02dc3c0870b00320afc61d8253008610fca04930d034650440f180f903ee0dcc00286f1048a143c2ab8641094e00c403f8e6e84a700143a0831d10fa2ba2125cf3929d6086c75494a128aa525c060866f0f9a1dd40734249806a04cc1aa8f3884874b1402141fd83fa1a22120c14d0b8e097211ec5c7034108de49183ea81ff03fc0eb40a1814232cc5e980bb017a001c3b24233813202ec5e94231816604b40eb41378bca092a006c00d026d076600681d8844b00348ee41d7801a075a0e3c00d038d01e60068078843f00341304209801a0ac2102c00d0b9507be00682f483db003422641e7801a11220d9c00d0365078e0068440836300340d841df801a1ca2075c00d01d5074600692c28397003476c41bd801a37ba0d3c00d25dd068e00682ca834300341fd4185801a2dc20c1c00d170506060068b0882f300345ec4177801a2b3a0b8c00d19f905ae0068b4c82c300345de415f801a2d1a0aec00d0709054e006837882a300341a9414d801a0c2209fc00d172504f60068ae48277003468f412f801a31fa092c00d156d048e00682ec823b0034163411b801a321a083c00d19bd04160068b6081bf00345d540d1801a2d0a066c00d162903260068bc4818f00345e140c3801a3162059c00d169d02c60068d8e815f003465e4083801a3392034c00d016202bc119843f010601a41da8017016609bc25983c5053e12b2059c00d016202bc119843f010601a41658f5f056e09bc98f858d05d612cc0d340b180d2005c0c240af80d21b8c0fe850d0a8e005c33140838dc6020c1998e850dc6005c034813d0dce029e39284b481071b8c00b8069027a1b9c16994c5096901a6006843d0465018e006814d1631010e0068232807715ec98186628047192c17c886e802b046c9c180b2801b010c0068445057a00ec00a809700d2008c0418063049a0e840578c1918360c7c05340af92c21dcc2ee92e510ae4d0c3ca8d64802b0054057403b802a010c0068445057a0cf404180ae802b010c0068445057a187401d843928b23a1400a816b0356020c19e806316f60cbc4a94083a6f6302c058403b84e2010c421861b0226030c12f8083014600ea061c2bd0086003422280c3018202fc1cf83a116b6023c60740c3867a018c126884302260af4138800d0086088422280c3018e039c01dc8430076186c3008291052e45fc49d9176818f1dcc2ee92e510ae1e5438f40c38442028c1d080e70ee61774972885705421e5460c839f011e2d7a041c8430c36247c021800d00761804041826b12ca1eac05f896104aa2f4a058c09700d2008c1af937917a502be42181ca8087090c0068445057a210c021885110ba4b943fb83a1259e0e7c19e80af00c6093405883af26860ef2058c069011d02be30d825d05060f04034826880871e54006c00d088a0b140218d01057a2fe41d480bf0036028c67d89ab0ee64b94057832b198609cc15186f7295613d467b40af858a006c222800d0752028c15e8bf9017e33ec0218d01171613f4a558733003233fa021c2c5088a0af40068bf9075202fc00d80a319f610040f9400d858a0af40218bfd058a010c00d800d0bba215c15e82c50776028c11180c103e6300415e82c50776006443b8bfe808700343b9882325ca0b1400d85eb0192493c1518b11279a09c41fa80b10576010c05781788163177442b82c50036028c058822303e6030c0348ccf29be345a061c61b125214b2058c2c51992537c68a400d858a006c05881bd014604bc626821b162600345c840b1858a006c0748043009a10d425580af05162144399852b1f26) (q (ReplayFast.packedGroup 6 0x192c03895350b26164442a885110ae20d444a884110f60094806803f0df61c0433584e1097e12f4305848b1f9a07a42d088ed00fa52aa027c009006a00cc32582f3024a54d402d88550b9a22540128aa90d0e013c95e83590f9d013e3a086bf00b22b0418c80ec801300cc00483a715750026021864b006a01ac032806710aa2254012806100ea4af40b78223023e1ccc03781ad056a13d403b839d009e03340318008809f06b41158613009e025c10740778462016c58c822b009e2b0406c8ad280eb1a2c3308023806a047c011406f80d61a2c3308035023e51d4011406b8e66192c78180610686020444c885900ce0e5c27b852a80cf088ca9a8ee9016501861d38afe806b00d40308065874e0e5a030c3a70c960184111852f10aa20d4246844f112a009434580352a322bfa030c03509ee0e5c059805b16322b0415c8ad280b70d341684035806a13d415a403fa83e0c741ac8af6806b0014399864b0d1614ac42a8835112a1234012844f006a05f40a38295201a04e4a8c868b15da01ac3a0941f04da008413586830d3100d6345864b00661ccc2958855106a12342278895004a00d4a8c8aa8806b0ad401883ad110e00d401f8017000a25f406984ac806b010c15a93a9000a1a3c20a80351cda22bc0e492c504060e8a01ac1d301123092019c13109f20e6c6df88530f22215c2ee803500b60ae4019405ba56a0cfc2f388d9056900d695a81a080674ad4161402586860202001c003004a00cc02d8035063e0afc00c83a1023500d6012813d0066016c012815100060e7c0c2803509560afa01ac22700be1a2c43b885d0fee4b3c23081c6806700940a88003057205e401982bf117e030a019c02500321d141b2811b082e0eac0c24025806a0184019801900062b040128abd0572016c07b937a804b000c019801915820afc01285c9063e24ac02d406180c200942e48213000600d40198019000a129c5608bcf073e0c641c9805b18661d04a90835b1fa61afc4d64061800600d4111803300320afc01285c9044e087c0148c55094e54d462980ff10aa1144201866f1076242c619849718424f64a04814f05c20aac5824035804a172419d4033a5d600960198501004900ce01284df000a1bc432193d31c42000c00c82bf006600d402d81a3063e4dec1f388ab041900d615c9523077e37a41f3403380320afc26f822310ee2b041f288550e022254806833d00660ae4a0f8a1316a6139c5ea4033867a006415f805b03460d1c1cf8033006205a2019c8ab015a2d92012c003006a4d941118737279200cc0128c5d00320afc495805b13ea0b6419e83470f96023c0568c21044e0c0a01ac33b00670094001801307ee00cc04b80a507ba179c1df82b9011e10b2019c003004a004c1ee8ebf0bbe17942f3885306d60efc40f80d9085e0fd40f64029802e3c7a009c73704464d94a4c8dc701464a6442a885110a621749e487010dfa17942f185e1295621043df881f03d207ac05d80bd000e10bc21883d10ace00d401984bf081a26ec40e875900521e6c16a80130c5900ce1e88033081a26ec95787590ff61e6c22d83e0806b08d411c82988067040c3fd83e108b2115c97440138ace0f4401987a90052213c14c823906da004c01a840d10324abc43987fb07f21b5c0854035897e040c44283f880672074446840d07f212fa014c7bd0f5209dc4278298804b000c39b85c7004a088c019802926ca52646e3800910a64f241ca85e30bc215943df881f1256028c103821d0ec210c405d800707a200d414c819b0c8e3dda01ac23904ee1eec94f88030a8619141f040298d921402012c003067613ec2e383dd0bce0efc1d08024800700d46418003067a00a40378ae30346001400c890d03de4cf4455887d075a355a01ac02900670e8402d402981f200a46418003067a04bc1f585e7017e22dc1ca93e910ea30dc5b792e5082e06ac97a8709190100a607c83eb00060cf4a0f8b6f042a08dc09793b9273a1dcc61b92e50d7e104a007c1451aa209bc0548dc4800704bc1f5800f0006016c0d1822126da1794631839f16de0e8464180172589000e0078003025e0fac1b1836505722b8c15f8bd704361cc4a2293bf10ea025c97293b50745003e09785c918ad000e09783eb00522f5c2f380bf0006016c39c822128024db41478bd28007000c007812f000a31b4077941f1906198479b8ef0801f1d1420b80ee80070d9c0078003045e06540a78029025e2f5c2f383eb0cbe30a43cb932f150631dc33a832500aa05cc05f803f006a0afc0368769026a1d4c4e181330f12040407d87e101c2021a014c2b907d604bc02d861f0fea1de43f8883b000600fc007806f15c6076415f84a718ee31b4337829d090200cc24b849502b60922001c0a115c601bc15c8002804b0ae402d400387d60284571821b023e000c2528c77004a1f0c3c59300804b0fac5eb80bf01422b8c10d812f023e000c2528c7702ae00a40738097004900a610d8cda80070fac5eb80bf01422b8c10d812f0006039c3b9814925ca08fc012d2f504e20142001c12f057e1cc41f58bd7017e179c1db80a115c6086c08f8025049a00a43a6812718ee21e443a88811c561f7c9728c2925ea19c476a821104e2000c0e182cd032e0e0c61b4025825e0afc398802500b60fac5eb80bf0f8204bc11b85c7283e) (ReplayFast.packedGroup 6 0x38ac1fe8f6a805309b40c3401f802209b400bc047030e0002008c2b90022001400b84b5045600342c5805f0d1e1aa413f81110aaa0b9c1ac826e802f004415c826d030e0044115800717c609b420b870b0052075400f80a9042e3f4400b4029800a00340ff81a903560ce413d803513f1005e00680f5006a0142008c2b90022102c0049459005e001c001802906ca0d64116805a802309b40144007802e507c1368011057200643a08005001a010c25685f90d32001c0ce80d3191d005e00b8243034501760068f5e808f00c4031804700ba0b42023c03100c6019402381a305360014006801b1d0a028c2e4907d11a642d2023c1a3008e005c121404780ba00c4031953510a61efc39b8173086a068c006806708ce02e40f59437003606c49b585df056e09c4023829880cf00c4051801a80cb00c4031953510ae1774074801a80bb0cf401880630e6e05cc21a81a3001a12b40fd8e2b00ba22c496283f513aa024c3cc405d8e6e10d423a805d2759018e0b9800d00c604ec032833d20020742032c0630276075c399803102e6068c00d80a309ea21dc23a821910a605c409f881f258a005c1fa81b1085d018e0b984ad001a4dec19e8e2b039500c6018815d02a6018c18f812280c70e8400c811c806308ec0188399000500c603282c100c60c2c39b81730006118c1d381cd0062244a032c1a307161294145806306161cdc0b984350006101c231864b25060c546d88065039a171c06d4065894a005c78f8e1a80c706e41f6402191520014031857b0041018e2fd826d0bee107c031800300ce0e6403240678e1a001400681cf0f01019600183a51389018e156826d00a20186177824280bb11ac07580310b8e01fa02dc661237101661e78002809f001406780ab052e45da024d2710005011e1868002807f0e641d28b94804b068c14d8587137d0056002800d236a4994909923513624122006c005002a010c219826b04ce00fc00692c504d6068c02380250886023410081f926a23f4498d83c90a8e1d140dd4025801a4b1400a826704d6124c012812103461c341e4822f000205ec001814712fa0e941094047802a099c13584930c4a0c140014025804a0034962826704d6068c00a941f082e2f8c386844326a2151c3c2800300ba3494479403f905600fc0284025801a0acc0df8442802b09ac00a8025005e099c023800925c2512ca53835d1e1d011e0a18002804b068c1338b01041200340f6401584d6099c012802f03460aa40f7800d086e0094017837303a6017c00289ef170a1bcc4ea8943002900fe002817f13d61614a508811100e1db4434903f0226000c2cc834f1e710036133826b007e00143928a01096a27bc04592a51d0a011c4bc817b000207743cb80ad044e4cbc5418163009201a47aa8225041200341ea81fd00b1012600284b500523a1201fc267007e0014053403f81164a94023826b004900d60018919037a1014560810c8053507c1158003005e002475084170e161c240148049253a33e413382b90a920f3c4978ac70d820214461402f8112000c11f820b016a3a84a0f83910222198493840099d0a06ac004835905720f1c225840b113e45cc1ec40099d0a06ac20b87090702107474282b90356105c3848381116a1c2c5f18009006a1b3c0018785005e367201ace850356105c3848381057222d42aa81170cce3a1415c81ab082e1c241c088b517c600243c2802480531984012cd9d0005004e5b18bc115820322004c7410d7e001409586ea800f0eb4a044001856a000400380b303ae057c00c800902d5001e011800102be088c05183a103e6033405f82b902ed000600985c9004600040518e85000a03740a3905e8003004c01180a30b9200a4012803500022c4c1d08b4a80031cc40118031000223e447d8435162608cc5f784df0a1e187c9b68bd3000e2ccc5a087f50dfa07a405e876508b24ec201ac02500262c4c1c38b06804b00940098b4b0e8200d4a0483ad06f900d6009838d000500ce43a957729bd00a600183a700262d2400c8b4a8027008c05180230b92026c01980130346009456981e715a2507c1ac8abf0ce2000c01888e311c21cdc0148acd09c6124494c94ab10aa02ec05e80070fbe05643b240338086008c009803309f613d49628017167100ce2e480328027172400940098012000a009c0230146008c01a84fd07560e94009403580860784011809b154a00ce9b28853103e0592011c00500460bcc0d08411028e0ad47428d9a8047008c0148397004b0e9c00140238046009400c8396804b08f40da8003004a19341ff4025865a139435781a10e6e52fc36c402380060cb418d83ff00131a2c25680330c9600fc00482f3024a54d442a8895004a3c0c5544009807e1a2c027805b01c61a2c01a811f001200fc027805b0062008c9bd80610cd219c43618aed1b8a034ca0f406180623ccc15a405b9e060b94171867f022a1b0a027c009006200fc00280012812137c1d68139056a3f4c7818f330ce22bb201fc009009e00fc0008175281100fe004804f0062113c01a864b257a00fc031805b00c2118a02dc68b00b654d442a8895004a4034576866902de16d43e7406380620334030c3d7056900fe18e8061044600fc068818109c23f3462d852e80c31ccc1e581b5034a138435b84bf10821aca01fc0310e66)))) (q (q (ReplayFast.packedGroup 5 0x5b40f6401b803e004c00b833d2a42003c008801a803f0cf400b84ab2a42198200bc00f095a004c00c800f0022005c00f801b8572006a00fc0170026009c004800f002223ac00f93e300060074238810901e50076002826d0039007e009800f11d6005c0138745001a0f244a188d503ea0dfc575826f0152195200bc01300321d1435383c903ea07e400b94d706fe1c5415c8f4103d9005e0068a048027004c00c80172a46004a00bc00f0959004e00a80110572005c009801f0726020a00fc39307a62b045fa40138026097200bc2b9072a005c1d582f715822d5200bc3ab0305005600a8011003e008c34584ab06ca009c01480190452005c671809f02520024002800d01de000c0a383411fce413c82e838f20bd00a61c9801e8047007c1c98023003e0ae408383e319c22fcc10a87310bce02fc2ae8cd28047002400f80150572003c002800d095a05cc1b19521183208a40588d911aea179c05f809f042a077c2ae800316ea192c83f90cf1fee170c02a83892165006e0028515003606da00fc015001e00445e09523003212b200ac00f00220eac0118015072a2e0200ac2f105722d7c05f81610bce1cac2558ab5031a15741b28bb10b8e005400f8bb8802b1b2425784eb0a2a0052011c011176205842e3872b05722d7c1788bb7177e191c33780231702007c0878bb88047179c1db872b0d6207949f5401f82c20ae45af85c70e560bc4019944480373d04abd4017969612ac6c8400f8022005c00d8161094a2efc39882f1094e003c0c682b916be179c05f855d0425006e00884a5002e006c063814d042622fc15c81048037004400b84a7001e063400d82b907821bd4109401b8022129400b84a7001e006c2198005001a54d456088570bba084c74280a30b9242d483e90cb1ec6039200dc18d091e0ae400f8ec901ae214442b92e50bba006c5ad8ac10505006e9d283c104822a54927827100360bda00fc10503ae031c06f814d10ee21449728823152a493c9a1843b04e2060c2cd801b013a004a007c2b9001d006e00280091fa600ec25a4017874a000a007caa5024a008c5608ab48003005c008826d001e00ac00080070062006c4ee801f008600440d18095000e0814252826d001a3d1c962816d000600b41a5812d04f9007e136802b0002052c1a58002803700ac002801f218e028c00a400f802209b400384df002e1a2c25580010062007c01480a30036003400783a11a8e1b3409c4029800a00347fa90cb20fa42c42b38024803f000400681b1034e04e41d08345001e1b342e480ae802f09b400f8011000e005c0d3401f802209b40d1829b000a003400f8029095a) (ReplayFast.packedGroup 4 0x247c4b280f1004a528c3d587310f624a8c40187a10226013c05b8c7502ce0bfc10d9075216a00f49768eec80070a44002800d00020a5c8a3809704be00240d1829b22ee349c07840018012000445480190002002c004800307320e942b980471559000600480010345002e007800b0152004c00488f5031e0702005c0090346003c00980210956002c2bd8011050e282a008c4ab001e002c2bd826d265e0044a02931e802300240d1805d0085002e0048013094e12ac00183a500060e6419b80110015004e00481a3001e00060308000801f0024009837b000e003c006826e80270034137818b0326003c00481a3018a0364021400f80060e9400480030956003c1cc8011a69e2e52007c00900060cf425384ab001d002e0268b9100162e52007c04d007e0e642b983a50017353c5c74009800a003c0098009002e08bc255801b002212d424983c700f206441ad82ab055a000c259800b00a626b2008c0172a46006c00b801300120054007801116ea00145cd851911d6042406a8191003a06cc21090c68037004c00b833d045e00341e4801f0036008c0c4802729ae012410b8651009608040d7846e804f008c0088013002e548400788eb00f6003411783c90e164e143468b3b0005008e0098017045e0f24386870900b24cbc3cb81410702)) (q (ReplayFast.packedGroup 3 0x10a009c005207e0034137833d03460a6c01294a30f62059c407914b22da5284039804118ea03041af81b08023001481f800d22fa27fc8ba914507de234c49e83b8801f001481f81a3053600340079239232246dc9218045050a385c8eb92a300e61e8422f80ca801f001481f833d001a003c8d482d7228e46b4022807321d20c3418982470f421e9c3d188070ed64ae4125400f801a0014a8281a305360094a5187ab0e621ec43b5800f22fe45dc7b18137007232145b9806c801f528c95187a10f621dac3d58731067a00dc123893118ea0c3c186821b0112446c7478eec8017000c000800903460a6c002800d04be) (q (ReplayFast.packedGroup 2 0x1c742800a80030004002800b207e00240d1829b001a000c500819f00e6015c0079017200a410480e830d1c75003e00682932026402480a87111c2e17245da400380160004002903f001a0024137800303460a6c0078293051a4b6c0088013227e45042c2801510b6201c3fd8869112e17242cb40158866) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33596 : (runProg 6 (evenMask 217) (s33596,get4 s33596 0) p33596).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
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
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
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
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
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
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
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
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 51] [30] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h30 h44 h84 h86 h88 h90 h100 h102 h104 h106 h108 h112
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33596 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3637,(R Z6742 u68 68),(R u1 Z3 1)⟩,⟨(R u79 Z748 79),Z4706,(R Z7651 u98 98),(R u79 Z748 79)⟩,⟨Z1886,Z5463,Z1886,Z1886⟩,⟨Z2859,Z6042,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z212 1),Z3832,Z6934,(R u1 Z212 1)⟩,⟨(R Z1074 u86 86),(R Z4870 u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2146,(R (R Z5582 u90 90) u112 112),Z2146,Z2146⟩,⟨(R u127 Z3057 127),Z6182,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4118,Z7110,(R u1 Z415 1)⟩,⟨(R u30 Z1299 30),Z4991,(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2365,Z5731,Z2365,Z2365⟩,⟨(R u63 Z3241 63),Z6344,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4452,Z7268,(R Z588 u44 44)⟩,⟨(R Z1497 u94 94),(R Z5134 u112 112),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2595 49),Z5855,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3413,(R Z6580 u99 99),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3677,(R Z6791 u68 68),(R u65 Z25 65)⟩,⟨(R u15 Z766 15),(R Z4742 u102 102),(R (R Z7740 u98 98) u99 99),(R u15 Z766 15)⟩,⟨Z1933,(R (R Z5512 u90 90) u102 102),Z1933,Z1933⟩,⟨(R u49 Z2920 49),Z6080,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z262,Z3873,Z6978,Z262⟩,⟨(R Z1150 u24 24),Z4902,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2231,(R Z5619 u102 102),Z2231,Z2231⟩,⟨(R u108 Z3107 108),Z6218,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z462,Z4180,Z7148,Z462⟩,⟨Z1362,(R Z5026 u102 102),Z1362,Z1362⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5751,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3260 127),Z6442,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4510,Z7341,(R u15 Z631 15)⟩,⟨(R u30 (R u22 Z1515 22) 30),(R Z5162 u102 102),(R u30 (R u22 Z1515 22) 30),(R u30 (R u22 Z1515 22) 30)⟩,⟨(R u49 Z2706 49),Z5938,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3488,Z6616,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3733,(R (R Z6854 u68 68) u99 99),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4765,(R Z7774 u99 99),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2019,(R Z5534 u90 90),Z2019,Z2019⟩,⟨Z2961,Z6110,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z309 15),(R Z3994 u90 90),Z7015,(R u15 Z309 15)⟩,⟨(R u88 Z1218 88),Z4954,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2319,(R Z5654 u102 102),Z2319,Z2319⟩,⟨(R u127 Z3162 127),(R Z6254 u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z496,Z4360,(R Z7179 u99 99),Z496⟩,⟨Z1397,(R Z5047 u112 112),Z1397,Z1397⟩,⟨(R u49 Z2518 49),(R Z5810 u102 102),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3294 127),Z6480,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u30 Z690 30),(R (R Z4596 u102 102) u106 106),Z7430,(R u30 Z690 30)⟩,⟨Z1606,(R Z5189 u112 112),Z1606,Z1606⟩,⟨(R u22 Z2757 22),(R Z5982 u68 68),(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3536,Z6667,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3767,Z6900,(R u65 Z128 65)⟩,⟨(R u84 Z953 84),(R Z4829 u102 102),(R Z7841 u116 116),(R u84 Z953 84)⟩,⟨Z2102,(R Z5561 u90 90),Z2102,Z2102⟩,⟨(R (R Z3014 u90 90) u106 106),Z6147,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨Z364,Z4061,Z7052,Z364⟩,⟨Z1274,(R Z4974 u90 90),Z1274,Z1274⟩,⟨Z2349,(R Z5703 u112 112),Z2349,Z2349⟩,⟨Z3214,Z6301,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z543 79),(R Z4401 u90 90),Z7226,(R u79 Z543 79)⟩,⟨(R u84 Z1429 84),Z5099,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2541,(R Z5828 u112 112),Z2541,Z2541⟩,⟨Z3341,(R Z6555 u98 98),Z3341,Z3341⟩⟩,⟨⟨(R u15 Z727 15),Z4648,(R (R Z7594 u98 98) u116 116),(R u15 Z727 15)⟩,⟨(R Z1736 u36 36),Z5432,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u63 Z2808 63),(R (R Z6019 u68 68) u116 116),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3578,Z6710,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3644,(R Z6748 u68 68),(R u1 Z7 1)⟩,⟨(R u79 Z752 79),(R Z4720 u112 112),Z7665,(R u79 Z752 79)⟩,⟨Z1894,Z5483,Z1894,Z1894⟩,⟨(R (R Z2882 u24 24) u40 40),Z6054,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z226 65),Z3847,Z6942,(R u65 Z226 65)⟩,⟨(R u22 Z1083 22),(R Z4879 u112 112),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2156,(R Z5586 u90 90),Z2156,Z2156⟩,⟨Z3068,(R Z6194 u98 98),Z3068,Z3068⟩⟩,⟨⟨(R u1 Z426 1),(R Z4136 u90 90),Z7116,(R u1 Z426 1)⟩,⟨Z1303,Z4999,Z1303,Z1303⟩,⟨Z2369,(R Z5735 u106 106),Z2369,Z2369⟩,⟨(R u127 Z3248 127),Z6404,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u108 Z595 108),Z4468,Z7281,(R u108 Z595 108)⟩,⟨(R u30 Z1503 30),(R Z5139 u102 102),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u49 Z2610 49),(R Z5865 u112 112),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3432,(R (R Z6590 u99 99) u116 116),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3686,(R (R Z6819 u68 68) u98 98),(R u65 Z30 65)⟩,⟨(R u79 Z786 79),(R Z4747 u112 112),(R Z7746 u98 98),(R u79 Z786 79)⟩,⟨Z1943,(R (R Z5517 u90 90) u112 112),Z1943,Z1943⟩,⟨(R u49 Z2930 49),(R Z6091 u116 116),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z275,Z3878,(R Z6993 u98 98),Z275⟩,⟨(R u88 Z1156 88),Z4908,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u108 Z2278 108),(R Z5624 u102 102),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u108 Z3116 108),(R Z6224 u116 116),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z472,(R Z4314 u90 90),Z7159,Z472⟩,⟨Z1370,Z5030,Z1370,Z1370⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5792 u102 102) u112 112),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3265 63),(R Z6454 u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4519 u102 102),(R Z7360 u98 98),(R u79 Z646 79)⟩,⟨(R u30 Z1519 30),(R Z5168 u112 112),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u49 Z2719 49),(R Z5956 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3496,(R Z6620 u116 116),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3742,(R Z6879 u68 68),(R u65 Z67 65)⟩,⟨(R u84 Z906 84),Z4812,Z7806,(R u84 Z906 84)⟩,⟨(R u104 Z2066 104),(R (R Z5538 u90 90) u112 112),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2978,Z6121,Z2978,Z2978⟩⟩,⟨⟨(R u15 Z320 15),Z4004,Z7033,(R u15 Z320 15)⟩,⟨(R u88 Z1228 88),(R Z4959 u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2329,(R Z5659 u112 112),Z2329,Z2329⟩,⟨Z3177,(R Z6260 u99 99),Z3177,Z3177⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4370 u90 90),Z7190,(R (R Z509 u90 90) u106 106)⟩,⟨Z1404,(R Z5052 u112 112),Z1404,Z1404⟩,⟨(R u113 Z2527 113),(R Z5814 u102 102),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R Z3316 u112 112),Z6486,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨Z704,(R Z4612 u102 102),(R Z7451 u98 98),Z704⟩,⟨(R Z1655 u94 94),(R Z5418 u90 90),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u22 Z2769 22),(R (R Z5991 u68 68) u98 98),(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3543,(R Z6690 u116 116),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3793,(R Z6907 u98 98),(R Z163 u36 36)⟩,⟨(R u84 Z998 84),(R Z4845 u112 112),(R Z7852 u116 116),(R u84 Z998 84)⟩,⟨Z2108,(R (R Z5566 u90 90) u106 106),Z2108,Z2108⟩,⟨Z3018,(R Z6158 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4068 u90 90),Z7066,(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1286 u90 90),(R Z4978 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2353,(R (R Z5718 u102 102) u106 106),Z2353,Z2353⟩,⟨Z3224,(R Z6312 u98 98),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4407 u90 90) u112 112),Z7236,(R u79 Z551 79)⟩,⟨(R u84 Z1440 84),(R Z5104 u90 90),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u49 Z2545 49),(R Z5838 u106 106),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3355,(R (R Z6560 u98 98) u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4658 u106 106) u112 112),Z7611,(R u15 Z732 15)⟩,⟨Z1785,(R Z5439 u112 112),Z1785,Z1785⟩,⟨(R u63 Z2820 63),(R Z6024 u68 68),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3598,(R Z6714 u68 68),Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3651,(R (R Z6754 u68 68) u98 98),(R u1 Z15 1)⟩,⟨Z758,Z4730,(R Z7682 u116 116),Z758⟩,⟨(R Z1919 u102 102),(R (R Z5490 u106 106) u112 112),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u104 Z2888 104),(R Z6063 u98 98),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u65 Z237 65),Z3858,Z6959,(R u65 Z237 65)⟩,⟨(R u30 (R u22 Z1093 22) 30),(R Z4887 u106 106),(R u30 (R u22 Z1093 22) 30),(R u30 (R u22 Z1093 22) 30)⟩,⟨Z2203,(R Z5599 u102 102),Z2203,Z2203⟩,⟨Z3086,(R Z6199 u99 99),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z440 65),Z4146,(R Z7133 u98 98),(R u65 Z440 65)⟩,⟨(R u30 Z1307 30),Z5006,(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),Z5740,(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3252 127),(R Z6414 u99 99),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4480 u102 102),(R Z7290 u116 116),(R u108 Z607 108)⟩,⟨(R u30 Z1507 30),(R Z5144 u112 112),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2652,(R Z5871 u112 112),Z2652,Z2652⟩,⟨Z3452,(R Z6595 u99 99),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z35,Z3701,(R (R Z6826 u68 68) u116 116),Z35⟩,⟨(R u79 Z792 79),Z4753,(R Z7758 u98 98),(R u79 Z792 79)⟩,⟨(R Z1950 u40 40),(R Z5521 u90 90),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2943 113),Z6095,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3883,(R Z6999 u98 98),(R (R Z296 u86 86) u102 102)⟩,⟨(R u88 Z1162 88),(R Z4914 u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2300,(R (R Z5634 u106 106) u112 112),Z2300,Z2300⟩,⟨(R u63 Z3128 63),Z6230,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z478,Z4324,(R Z7167 u116 116),Z478⟩,⟨Z1387,(R Z5037 u106 106),Z1387,Z1387⟩,⟨(R Z2478 u40 40),(R (R Z5799 u102 102) u106 106),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3269 63),(R Z6459 u99 99),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4536,(R Z7374 u116 116),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5174 u106 106) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2733 113),(R Z5962 u68 68),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3505,Z6626,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3758,Z6886,(R u1 Z89 1)⟩,⟨(R Z938 u20 20),(R (R Z4817 u90 90) u102 102),Z7814,(R Z938 u20 20)⟩,⟨Z2084,(R (R (R Z5552 u90 90) u102 102) u106 106),Z2084,Z2084⟩,⟨Z2987,(R Z6131 u98 98),Z2987,Z2987⟩⟩,⟨⟨(R u79 Z340 79),Z4028,Z7038,(R u79 Z340 79)⟩,⟨Z1238,Z4964,Z1238,Z1238⟩,⟨Z2340,(R (R Z5673 u102 102) u106 106),Z2340,Z2340⟩,⟨Z3194,Z6280,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z513 15),(R Z4377 u90 90),Z7198,(R u15 Z513 15)⟩,⟨Z1413,Z5056,Z1413,Z1413⟩,⟨(R u113 Z2531 113),(R Z5818 u106 106),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3320,(R (R Z6535 u98 98) u99 99),Z3320,Z3320⟩⟩,⟨⟨Z712,(R Z4621 u106 106),Z7466,Z712⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5423 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2790,(R (R Z5996 u68 68) u99 99),Z2790,Z2790⟩,⟨Z3559,Z6696,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3813,Z6913,(R (R Z167 u20 20) u36 36)⟩,⟨Z1023,(R Z4852 u106 106),Z1023,Z1023⟩,⟨(R Z2133 u106 106),(R (R Z5570 u90 90) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3025 63),Z6163,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4086 u102 102),Z7081,(R u88 Z393 88)⟩,⟨Z1291,Z4983,Z1291,Z1291⟩,⟨Z2357,(R Z5722 u102 102),Z2357,Z2357⟩,⟨(R Z3228 u94 94),Z6326,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z562,(R Z4418 u90 90),(R Z7251 u98 98),Z562⟩,⟨Z1465,(R Z5112 u90 90),Z1465,Z1465⟩,⟨(R u49 Z2549 49),(R Z5846 u106 106),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3380,(R Z6566 u98 98),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z739 15),(R Z4672 u106 106),(R Z7631 u116 116),(R u15 Z739 15)⟩,⟨(R Z1789 u36 36),Z5446,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2840 127),Z6030,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3616,(R Z6723 u68 68),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3666,(R Z6763 u68 68),(R u65 Z21 65)⟩,⟨(R u15 Z762 15),(R Z4737 u90 90),(R Z7686 u116 116),(R u15 Z762 15)⟩,⟨Z1929,(R Z5505 u112 112),Z1929,Z1929⟩,⟨(R u88 Z2900 88),Z6071,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u22 Z250 22),Z3863,Z6970,(R u22 Z250 22)⟩,⟨(R (R u22 Z1099 22) u24 24),(R Z4894 u112 112),(R (R u22 Z1099 22) u24 24),(R (R u22 Z1099 22) u24 24)⟩,⟨(R Z2214 u44 44),Z5605,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3096 u44 44),Z6204,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4164 u106 106),(R Z7141 u99 99),(R u65 Z449 65)⟩,⟨Z1343,Z5011,Z1343,Z1343⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),(R Z5747 u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3256 127),Z6436,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4502,(R Z7297 u98 98),(R u15 Z619 15)⟩,⟨(R u30 (R u22 Z1511 22) 30),(R (R Z5158 u102 102) u106 106),(R u30 (R u22 Z1511 22) 30),(R u30 (R u22 Z1511 22) 30)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z5914 u98 98),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3463,(R Z6600 u99 99),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3718,(R (R Z6842 u68 68) u98 98),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4759 u102 102),(R (R Z7766 u98 98) u116 116),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2001 u40 40),(R Z5529 u90 90),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2953 113),Z6100,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z300,Z3902,Z7010,Z300⟩,⟨(R u88 (R u84 Z1213 84) 88),Z4919,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2313,(R Z5648 u112 112),Z2313,Z2313⟩,⟨(R u127 Z3151 127),Z6242,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z483,(R Z4344 u106 106),(R Z7171 u116 116),Z483⟩,⟨Z1392,(R Z5041 u106 106),Z1392,Z1392⟩,⟨(R u49 Z2514 49),(R (R Z5803 u102 102) u112 112),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3273 63),Z6470,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z671,Z4550,(R Z7413 u98 98),Z671⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5183 u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2744 113),(R Z5970 u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3521,(R Z6662 u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3762,Z6895,(R u1 Z101 1)⟩,⟨(R u84 Z949 84),(R Z4823 u90 90),(R Z7837 u116 116),(R u84 Z949 84)⟩,⟨Z2090,(R (R Z5556 u90 90) u102 102),Z2090,Z2090⟩,⟨Z2992,(R Z6136 u99 99),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z346 79),Z4044,Z7047,(R u79 Z346 79)⟩,⟨Z1257,(R Z4968 u90 90),Z1257,Z1257⟩,⟨Z2344,(R (R Z5689 u106 106) u112 112),Z2344,Z2344⟩,⟨Z3198,Z6288,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4388 u90 90) u102 102),Z7215,(R u15 Z524 15)⟩,⟨(R u84 Z1425 84),(R Z5093 u102 102),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u113 Z2536 113),Z5823,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3326,(R Z6540 u98 98),Z3326,Z3326⟩⟩,⟨⟨(R Z720 u94 94),(R Z4633 u112 112),Z7488,(R Z720 u94 94)⟩,⟨Z1730,(R Z5428 u90 90),Z1730,Z1730⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6008 u68 68),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3569,(R Z6704 u116 116),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3828,Z6920,(R u1 Z201 1)⟩,⟨Z1063,Z4856,Z1063,Z1063⟩,⟨Z2142,(R (R Z5577 u90 90) u112 112),Z2142,Z2142⟩,⟨(R u127 Z3049 127),Z6170,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z406,(R Z4105 u112 112),(R Z7104 u116 116),Z406⟩,⟨(R u30 Z1295 30),(R Z4987 u112 112),(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨Z2361,Z5726,Z2361,Z2361⟩,⟨(R u63 Z3235 63),(R Z6338 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z576,(R Z4436 u102 102),(R Z7256 u98 98),Z576⟩,⟨Z1493,Z5125,Z1493,Z1493⟩,⟨(R u113 Z2574 113),(R Z5851 u106 106),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3397,(R Z6571 u99 99),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z744 79),Z4692,(R Z7646 u98 98),(R u79 Z744 79)⟩,⟨Z1874,Z5456,Z1874,Z1874⟩,⟨(R u127 Z2849 127),Z6035,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3620,(R Z6731 u68 68),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3639,(R Z6744 u68 68),(R u1 Z4 1)⟩,⟨(R u79 Z749 79),Z4708,(R Z7656 u99 99),(R u79 Z749 79)⟩,⟨Z1887,(R (R Z5477 u102 102) u112 112),Z1887,Z1887⟩,⟨Z2860,Z6043,Z2860,Z2860⟩⟩,⟨⟨(R u1 Z213 1),Z3837,(R Z6936 u98 98),(R u1 Z213 1)⟩,⟨Z1075,(R (R Z4872 u102 102) u112 112),Z1075,Z1075⟩,⟨Z2153,(R (R Z5583 u90 90) u112 112),Z2153,Z2153⟩,⟨(R u127 Z3061 127),Z6184,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z421 1),Z4130,Z7112,(R u1 Z421 1)⟩,⟨(R u30 Z1300 30),(R Z4993 u102 102),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2366,(R Z5732 u106 106),Z2366,Z2366⟩,⟨(R u63 Z3242 63),Z6346,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4456 u112 112),(R Z7269 u116 116),(R Z590 u44 44)⟩,⟨Z1499,Z5135,Z1499,Z1499⟩,⟨(R u49 Z2596 49),(R Z5857 u112 112),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3417,(R Z6586 u99 99),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3680,(R Z6806 u68 68),(R u65 Z26 65)⟩,⟨(R u15 Z767 15),(R Z4744 u106 106),(R Z7742 u98 98),(R u15 Z767 15)⟩,⟨Z1934,(R (R Z5514 u90 90) u106 106),Z1934,Z1934⟩,⟨(R u49 Z2921 49),Z6087,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u22 Z263 22),Z3874,(R Z6979 u116 116),(R u22 Z263 22)⟩,⟨(R Z1153 u24 24),Z4903,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2241 u99 99),(R (R Z5621 u102 102) u112 112),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u108 Z3109 108),Z6219,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z463,Z4184,(R Z7149 u116 116),Z463⟩,⟨Z1364,(R Z5027 u102 102),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5752,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3261 127),Z6443,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z633 15),Z4512,Z7342,(R u15 Z633 15)⟩,⟨(R u30 Z1516 30),(R Z5163 u102 102),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u49 Z2707 49),(R Z5942 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3489,(R Z6617 u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,(R (R Z6860 u68 68) u116 116),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4767,(R (R Z7794 u99 99) u116 116),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2029 u99 99),(R (R Z5535 u90 90) u106 106),(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨Z2965,Z6112,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z314 15),(R Z3996 u90 90),Z7023,(R u15 Z314 15)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z4955,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2326,Z5655,Z2326,Z2326⟩,⟨(R u127 Z3164 127),(R Z6255 u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z506 u90 90),Z4364,Z7184,(R Z506 u90 90)⟩,⟨Z1398,Z5048,Z1398,Z1398⟩,⟨(R u49 Z2524 49),(R (R Z5811 u102 102) u112 112),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3295 127),(R Z6482 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u30 Z691 30),(R Z4600 u102 102),(R Z7431 u116 116),(R u30 Z691 30)⟩,⟨(R Z1631 u24 24),Z5190,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u22 Z2766 22),(R Z5983 u68 68),(R u22 Z2766 22),(R u22 Z2766 22)⟩,⟨Z3539,Z6668,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),Z3769,Z6901,(R (R Z139 u68 68) u99 99)⟩,⟨Z961,Z4836,Z7842,Z961⟩,⟨Z2104,(R (R Z5562 u90 90) u112 112),Z2104,Z2104⟩,⟨(R (R Z3015 u90 90) u106 106),Z6148,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R Z375 u40 40),Z4063,Z7056,(R Z375 u40 40)⟩,⟨(R Z1282 u90 90),(R (R Z4975 u90 90) u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2350,(R Z5704 u112 112),Z2350,Z2350⟩,⟨Z3215,Z6302,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z544 79),(R Z4402 u90 90),(R Z7228 u98 98),(R u79 Z544 79)⟩,⟨(R u84 Z1437 84),Z5101,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u49 Z2542 49),(R Z5833 u112 112),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3351,(R Z6556 u98 98),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z728 15),(R Z4653 u106 106),(R Z7595 u98 98),(R u15 Z728 15)⟩,⟨Z1737,(R Z5434 u102 102),Z1737,Z1737⟩,⟨(R u63 Z2811 63),(R (R Z6020 u68 68) u116 116),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3579,Z6711,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3645,(R Z6749 u68 68),(R u1 Z9 1)⟩,⟨(R u79 Z753 79),Z4724,Z7674,(R u79 Z753 79)⟩,⟨Z1896,(R Z5484 u112 112),Z1896,Z1896⟩,⟨(R (R Z2883 u24 24) u40 40),Z6055,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z227 65),Z3848,(R Z6943 u116 116),(R u65 Z227 65)⟩,⟨(R u30 (R u22 Z1084 22) 30),Z4882,(R u30 (R u22 Z1084 22) 30),(R u30 (R u22 Z1084 22) 30)⟩,⟨(R Z2157 u44 44),(R Z5591 u106 106),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3071,(R Z6195 u98 98),Z3071,Z3071⟩⟩,⟨⟨Z429,Z4140,Z7117,Z429⟩,⟨Z1304,(R Z5003 u102 102),Z1304,Z1304⟩,⟨Z2371,(R Z5736 u106 106),Z2371,Z2371⟩,⟨(R u127 Z3249 127),(R Z6410 u98 98),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u108 Z601 108),Z4470,Z7282,(R u108 Z601 108)⟩,⟨(R u30 Z1504 30),Z5140,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u113 Z2633 113),Z5868,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3434,(R (R Z6591 u99 99) u116 116),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3688,(R Z6821 u68 68),(R u65 Z31 65)⟩,⟨(R u79 Z787 79),Z4748,(R Z7747 u98 98),(R u79 Z787 79)⟩,⟨Z1944,(R Z5518 u90 90),Z1944,Z1944⟩,⟨(R u49 Z2932 49),(R Z6092 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z284,Z3880,(R Z6995 u98 98),Z284⟩,⟨(R u88 Z1158 88),Z4909,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z5628 u112 112),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R Z3119 u116 116),Z6226,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z474,(R Z4316 u90 90),(R Z7160 u116 116),Z474⟩,⟨Z1371,(R Z5032 u112 112),Z1371,Z1371⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R Z5796 u102 102) u106 106),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3266 63),(R Z6455 u98 98),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4520 u102 102),(R Z7361 u98 98),(R u79 Z647 79)⟩,⟨(R u30 (R u22 Z1520 22) 30),Z5169,(R u30 (R u22 Z1520 22) 30),(R u30 (R u22 Z1520 22) 30)⟩,⟨(R u113 Z2727 113),(R Z5958 u68 68),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3498,Z6622,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3745,(R (R Z6881 u68 68) u116 116),(R u65 Z69 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z4813 u90 90),Z7807,(R (R Z915 u86 86) u90 90)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z5539 u90 90),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨Z2981,Z6122,Z2981,Z2981⟩⟩,⟨⟨(R u79 Z328 79),Z4008,(R Z7034 u116 116),(R u79 Z328 79)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4960,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2330,Z5660,Z2330,Z2330⟩,⟨Z3183,Z6264,Z3183,Z3183⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4372 u90 90),(R Z7192 u98 98),(R (R Z510 u90 90) u106 106)⟩,⟨Z1406,(R Z5053 u112 112),Z1406,Z1406⟩,⟨(R u113 Z2528 113),(R Z5815 u102 102),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3317,Z6488,Z3317,Z3317⟩⟩,⟨⟨Z706,(R Z4616 u102 102),(R Z7452 u98 98),Z706⟩,⟨Z1659,(R Z5419 u90 90),Z1659,Z1659⟩,⟨(R u22 Z2773 22),(R (R Z5992 u68 68) u98 98),(R u22 Z2773 22),(R u22 Z2773 22)⟩,⟨Z3553,(R Z6691 u116 116),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3794,(R Z6908 u99 99),(R (R Z164 u20 20) u36 36)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z4848,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2109,(R (R Z5567 u90 90) u106 106),Z2109,Z2109⟩,⟨(R u63 Z3019 63),(R Z6159 u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4072,Z7067,(R (R Z379 u24 24) u40 40)⟩,⟨Z1287,Z4979,Z1287,Z1287⟩,⟨Z2354,(R Z5719 u102 102),Z2354,Z2354⟩,⟨(R Z3225 u94 94),(R Z6314 u99 99),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4408 u90 90) u112 112),Z7237,(R u79 Z555 79)⟩,⟨(R Z1443 u90 90),(R (R Z5106 u90 90) u102 102),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u49 Z2546 49),(R (R Z5839 u106 106) u112 112),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3357,(R Z6562 u98 98),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4660 u106 106) u112 112),Z7622,(R u15 Z735 15)⟩,⟨(R Z1786 u36 36),Z5441,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u63 Z2826 63),(R Z6026 u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3613,(R Z6716 u68 68),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3661,(R (R Z6755 u68 68) u99 99),(R u1 Z18 1)⟩,⟨(R u15 Z759 15),Z4732,Z7683,(R u15 Z759 15)⟩,⟨(R Z1920 u102 102),(R Z5492 u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u88 Z2889 88),(R Z6064 u98 98),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z238 65),Z3859,(R Z6961 u98 98),(R u65 Z238 65)⟩,⟨(R u30 (R u22 Z1094 22) 30),(R Z4888 u106 106),(R u30 (R u22 Z1094 22) 30),(R u30 (R u22 Z1094 22) 30)⟩,⟨Z2204,Z5600,Z2204,Z2204⟩,⟨Z3089,(R Z6200 u99 99),Z3089,Z3089⟩⟩,⟨⟨(R u65 Z441 65),Z4148,(R (R Z7134 u98 98) u116 116),(R u65 Z441 65)⟩,⟨Z1308,(R Z5008 u112 112),Z1308,Z1308⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),Z5742,(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3253 127),(R Z6416 u99 99),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u108 Z610 108),Z4484,(R Z7291 u116 116),(R u108 Z610 108)⟩,⟨(R u30 (R u22 Z1508 22) 30),Z5145,(R u30 (R u22 Z1508 22) 30),(R u30 (R u22 Z1508 22) 30)⟩,⟨Z2658,Z5882,Z2658,Z2658⟩,⟨Z3456,(R Z6596 u99 99),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3703,(R Z6827 u68 68),(R u1 Z36 1)⟩,⟨(R Z810 u112 112),(R Z4754 u90 90),(R (R Z7763 u98 98) u116 116),(R Z810 u112 112)⟩,⟨Z1977,(R (R Z5523 u90 90) u102 102),Z1977,Z1977⟩,⟨(R u113 Z2946 113),Z6096,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3884,(R Z7000 u98 98),(R (R Z297 u86 86) u102 102)⟩,⟨Z1168,Z4916,Z1168,Z1168⟩,⟨Z2303,(R Z5636 u106 106),Z2303,Z2303⟩,⟨(R u63 Z3137 63),Z6231,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z480,Z4328,Z7168,Z480⟩,⟨Z1388,(R (R Z5038 u106 106) u112 112),Z1388,Z1388⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z5800 u102 102) u106 106),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3270 63),(R Z6460 u99 99),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4540 u112 112),Z7387,(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5175 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2738 113),(R Z5963 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3506,Z6627,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3759,Z6889,(R u1 Z90 1)⟩,⟨(R Z940 u20 20),(R Z4818 u90 90),(R Z7815 u116 116),(R Z940 u20 20)⟩,⟨Z2086,(R (R Z5553 u90 90) u102 102),Z2086,Z2086⟩,⟨Z2989,(R Z6132 u98 98),Z2989,Z2989⟩⟩,⟨⟨(R u79 Z341 79),Z4032,Z7040,(R u79 Z341 79)⟩,⟨Z1241,Z4965,Z1241,Z1241⟩,⟨Z2341,(R (R Z5676 u102 102) u112 112),Z2341,Z2341⟩,⟨(R u30 Z3195 30),(R Z6282 u116 116),(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4378 u90 90),(R Z7199 u116 116),(R u15 Z517 15)⟩,⟨(R Z1415 u20 20),(R Z5088 u90 90),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R u113 Z2532 113),(R (R Z5819 u106 106) u112 112),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3322,(R (R Z6536 u98 98) u99 99),Z3322,Z3322⟩⟩,⟨⟨Z715,(R Z4624 u106 106),Z7477,Z715⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5424 u90 90) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2800 u102 102),(R Z5998 u68 68),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3560,Z6700,Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z194,Z3823,(R Z6914 u116 116),Z194⟩,⟨(R u22 Z1025 22),Z4853,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z2134 u106 106),(R (R Z5571 u90 90) u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3036 63),Z6164,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4088 u102 102),Z7095,(R u104 Z394 104)⟩,⟨Z1292,(R Z4984 u106 106),Z1292,Z1292⟩,⟨Z2358,(R Z5723 u102 102),Z2358,Z2358⟩,⟨(R Z3229 u94 94),Z6328,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z565,(R Z4420 u90 90),(R Z7253 u98 98),Z565⟩,⟨Z1490,(R Z5113 u90 90),Z1490,Z1490⟩,⟨(R u49 Z2550 49),(R (R Z5847 u106 106) u112 112),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3392,(R Z6567 u98 98),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z741 15),Z4676,Z7632,(R u15 Z741 15)⟩,⟨Z1791,(R Z5450 u112 112),Z1791,Z1791⟩,⟨(R u127 Z2841 127),Z6031,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3617,(R Z6727 u68 68),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3668,(R Z6767 u68 68),(R u65 Z22 65)⟩,⟨(R u15 Z763 15),Z4738,Z7687,(R u15 Z763 15)⟩,⟨Z1930,Z5508,Z1930,Z1930⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6072,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨Z251,Z3864,(R Z6972 u98 98),Z251⟩,⟨Z1129,(R Z4898 u112 112),Z1129,Z1129⟩,⟨(R u108 Z2218 108),Z5606,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z3097 u44 44),Z6210,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z450 65),Z4168,(R Z7143 u99 99),(R u65 Z450 65)⟩,⟨Z1349,(R (R Z5022 u102 102) u106 106),Z1349,Z1349⟩,⟨Z2401,(R Z5748 u112 112),Z2401,Z2401⟩,⟨(R u127 Z3257 127),(R Z6438 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4504,Z7305,(R u15 Z620 15)⟩,⟨(R u30 Z1512 30),(R Z5159 u102 102),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z5918 u99 99),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3464,Z6607,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3719,(R (R Z6844 u68 68) u98 98),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4760,(R (R Z7767 u98 98) u116 116),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2002 u40 40),(R Z5530 u90 90),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2955 113),Z6102,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3976,Z7012,(R u15 Z302 15)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4920,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2314,Z5650,Z2314,Z2314⟩,⟨(R u127 Z3152 127),Z6244,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z484,Z4348,Z7172,Z484⟩,⟨Z1393,(R Z5043 u112 112),Z1393,Z1393⟩,⟨(R u49 Z2515 49),(R Z5804 u102 102),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3274 63),Z6472,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z686,Z4552,Z7422,Z686⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5186,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2745 113),(R Z5972 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3524,(R Z6663 u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3763,Z6897,(R u1 Z103 1)⟩,⟨(R u84 Z950 84),(R Z4824 u90 90),Z7838,(R u84 Z950 84)⟩,⟨Z2093,(R (R Z5557 u90 90) u102 102),Z2093,Z2093⟩,⟨Z3002,Z6139,Z3002,Z3002⟩⟩,⟨⟨Z349,Z4046,Z7049,Z349⟩,⟨Z1259,(R (R Z4970 u90 90) u102 102),Z1259,Z1259⟩,⟨Z2345,(R Z5691 u106 106),Z2345,Z2345⟩,⟨Z3208,Z6290,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z525 15),(R Z4392 u90 90),(R Z7217 u98 98),(R u15 Z525 15)⟩,⟨Z1426,Z5094,Z1426,Z1426⟩,⟨(R u113 Z2537 113),(R Z5824 u112 112),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3327,(R Z6546 u98 98),Z3327,Z3327⟩⟩,⟨⟨(R Z721 u94 94),(R Z4636 u112 112),Z7577,(R Z721 u94 94)⟩,⟨(R Z1733 u36 36),(R Z5429 u90 90),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6015 u68 68),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3570,(R Z6706 u116 116),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3829,(R Z6922 u98 98),(R u1 Z206 1)⟩,⟨(R Z1070 u86 86),Z4857,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2143,(R Z5578 u90 90),Z2143,Z2143⟩,⟨(R u127 Z3050 127),Z6172,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4107 u112 112),Z7106,(R u1 Z408 1)⟩,⟨Z1296,Z4988,Z1296,Z1296⟩,⟨Z2362,(R Z5728 u112 112),Z2362,Z2362⟩,⟨(R u63 Z3237 63),(R Z6340 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z579,Z4440,(R Z7261 u99 99),Z579⟩,⟨(R Z1494 u94 94),Z5127,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2576 113),(R Z5852 u106 106),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3399,(R Z6572 u99 99),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z745 79),(R Z4696 u112 112),(R Z7648 u98 98),(R u79 Z745 79)⟩,⟨Z1875,(R Z5457 u106 106),Z1875,Z1875⟩,⟨(R u127 Z2850 127),Z6036,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3632,(R Z6735 u68 68),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3641,(R Z6746 u68 68),(R u1 Z5 1)⟩,⟨(R u79 Z750 79),(R Z4712 u112 112),Z7663,(R u79 Z750 79)⟩,⟨Z1892,(R Z5479 u102 102),Z1892,Z1892⟩,⟨Z2870,Z6051,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z221 65),Z3842,(R Z6937 u99 99),(R u65 Z221 65)⟩,⟨(R u30 (R u22 Z1081 22) 30),(R Z4874 u102 102),(R u30 (R u22 Z1081 22) 30),(R u30 (R u22 Z1081 22) 30)⟩,⟨Z2154,(R Z5584 u90 90),Z2154,Z2154⟩,⟨(R u127 Z3062 127),Z6186,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z423 1),Z4132,Z7114,(R u1 Z423 1)⟩,⟨(R u30 Z1301 30),(R Z4995 u106 106),(R u30 Z1301 30),(R u30 Z1301 30)⟩,⟨Z2367,(R Z5733 u106 106),Z2367,Z2367⟩,⟨(R u63 Z3244 63),Z6348,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z591 u44 44),Z4460,Z7270,(R Z591 u44 44)⟩,⟨(R u30 Z1501 30),Z5136,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R u49 Z2597 49),(R Z5859 u112 112),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3418,(R Z6587 u99 99),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3682,(R (R Z6808 u68 68) u98 98),(R u65 Z27 65)⟩,⟨(R u15 Z768 15),Z4745,(R Z7744 u98 98),(R u15 Z768 15)⟩,⟨Z1941,(R Z5515 u90 90),Z1941,Z1941⟩,⟨(R u49 Z2927 49),Z6088,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u22 Z267 22),Z3875,Z6980,(R u22 Z267 22)⟩,⟨(R Z1154 u24 24),Z4906,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z5622 u102 102),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3110,Z6220,Z3110,Z3110⟩⟩,⟨⟨Z466,Z4186,Z7150,Z466⟩,⟨Z1366,(R Z5028 u102 102),Z1366,Z1366⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5789 u102 102) u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3263 127),Z6444,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4517 u102 102),(R (R Z7353 u98 98) u99 99),(R u15 Z634 15)⟩,⟨(R u30 (R u22 Z1517 22) 30),(R Z5164 u102 102),(R u30 (R u22 Z1517 22) 30),(R u30 (R u22 Z1517 22) 30)⟩,⟨(R u49 Z2712 49),(R Z5954 u68 68),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3493,(R Z6618 u116 116),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3738,(R Z6861 u68 68),(R u1 Z45 1)⟩,⟨Z864,(R Z4799 u90 90),Z7804,Z864⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z5536 u90 90),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨Z2971,Z6118,Z2971,Z2971⟩⟩,⟨⟨(R u15 Z315 15),Z4000,Z7026,(R u15 Z315 15)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z4957 u102 102),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2327,(R Z5656 u106 106),Z2327,Z2327⟩,⟨(R u127 Z3165 127),(R Z6256 u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z507 u106 106),Z4366,(R Z7185 u116 116),(R Z507 u106 106)⟩,⟨Z1400,Z5050,Z1400,Z1400⟩,⟨(R u113 Z2525 113),(R (R Z5812 u102 102) u112 112),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3297 127),(R Z6483 u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z693,(R Z4604 u102 102),Z7432,Z693⟩,⟨(R u88 Z1649 88),Z5191,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2767,(R Z5984 u68 68),Z2767,Z2767⟩,⟨Z3540,Z6670,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z146,Z3773,Z6902,Z146⟩,⟨Z969,Z4837,(R Z7849 u116 116),Z969⟩,⟨Z2105,(R Z5564 u90 90),Z2105,Z2105⟩,⟨(R (R Z3016 u90 90) u106 106),Z6155,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4064,(R Z7058 u98 98),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1283 u90 90),(R Z4976 u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2351,Z5706,Z2351,Z2351⟩,⟨Z3217,(R Z6310 u98 98),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z545 79),(R Z4404 u90 90),Z7234,(R u79 Z545 79)⟩,⟨(R u84 Z1438 84),(R Z5102 u90 90),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u49 Z2543 49),(R Z5834 u112 112),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3352,(R (R Z6558 u98 98) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z730 15),(R Z4656 u106 106),(R Z7596 u98 98),(R u15 Z730 15)⟩,⟨Z1782,Z5435,Z1782,Z1782⟩,⟨(R u63 Z2814 63),(R Z6022 u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3582,Z6712,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3647,(R Z6751 u68 68),(R u1 Z10 1)⟩,⟨(R u79 Z754 79),Z4726,Z7676,(R u79 Z754 79)⟩,⟨Z1897,Z5486,Z1897,Z1897⟩,⟨(R (R Z2884 u24 24) u40 40),Z6056,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z232 65),Z3849,Z6944,(R u65 Z232 65)⟩,⟨(R u30 (R u22 Z1085 22) 30),(R (R Z4885 u106 106) u112 112),(R u30 (R u22 Z1085 22) 30),(R u30 (R u22 Z1085 22) 30)⟩,⟨(R Z2159 u44 44),(R Z5594 u112 112),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3073,(R Z6196 u98 98),Z3073,Z3073⟩⟩,⟨⟨(R u65 Z434 65),Z4142,(R Z7129 u98 98),(R u65 Z434 65)⟩,⟨(R u30 Z1305 30),Z5004,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2373,(R Z5737 u106 106),Z2373,Z2373⟩,⟨(R u127 Z3250 127),(R Z6411 u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z603,Z4472,Z7288,Z603⟩,⟨(R u30 (R u22 Z1505 22) 30),(R Z5141 u106 106),(R u30 (R u22 Z1505 22) 30),(R u30 (R u22 Z1505 22) 30)⟩,⟨(R u113 Z2635 113),(R Z5869 u112 112),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3436,(R (R Z6592 u99 99) u116 116),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3697,(R Z6823 u68 68),(R u65 Z32 65)⟩,⟨(R u79 Z789 79),Z4749,(R Z7755 u98 98),(R u79 Z789 79)⟩,⟨(R Z1947 u40 40),(R Z5519 u90 90),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2935,Z6093,Z2935,Z2935⟩⟩,⟨⟨(R Z294 u86 86),Z3881,(R Z6997 u98 98),(R Z294 u86 86)⟩,⟨(R u88 Z1159 88),Z4910,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R u108 (R Z2291 u106 106) 108) u112 112),Z5630,(R (R u108 (R Z2291 u106 106) 108) u112 112),(R (R u108 (R Z2291 u106 106) 108) u112 112)⟩,⟨Z3124,Z6227,Z3124,Z3124⟩⟩,⟨⟨Z475,Z4320,Z7161,Z475⟩,⟨Z1381,Z5034,Z1381,Z1381⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R Z5797 u102 102) u106 106),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u63 Z3267 63),(R Z6456 u98 98),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4524,(R Z7368 u99 99),(R u79 Z648 79)⟩,⟨(R u30 Z1523 30),(R Z5172 u106 106),(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u113 Z2731 113),(R Z5959 u68 68),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3500,Z6623,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3746,Z6884,(R (R Z87 u68 68) u98 98)⟩,⟨Z917,(R Z4814 u90 90),(R Z7812 u116 116),Z917⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),(R Z5540 u90 90),(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨Z2984,Z6124,Z2984,Z2984⟩⟩,⟨⟨(R u79 Z331 79),(R Z4016 u102 102),(R Z7035 u116 116),(R u79 Z331 79)⟩,⟨Z1235,Z4961,Z1235,Z1235⟩,⟨Z2338,Z5661,Z2338,Z2338⟩,⟨(R u30 Z3184 30),Z6270,(R u30 Z3184 30),(R u30 Z3184 30)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z4374 u90 90),(R Z7193 u99 99),(R (R Z511 u90 90) u106 106)⟩,⟨Z1407,Z5054,Z1407,Z1407⟩,⟨(R u113 Z2529 113),(R Z5816 u102 102),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3318,Z6492,Z3318,Z3318⟩⟩,⟨⟨Z708,(R Z4617 u102 102),(R Z7459 u99 99),Z708⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5420 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2774,(R (R Z5994 u68 68) u99 99),Z2774,Z2774⟩,⟨Z3555,(R Z6692 u116 116),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3799,Z6909,(R (R Z165 u20 20) u36 36)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R Z4850 u102 102),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R Z2130 u106 106),(R (R (R Z5568 u90 90) u106 106) u112 112),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3023 63),(R Z6160 u116 116),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u88 Z382 88),Z4073,Z7070,(R u88 Z382 88)⟩,⟨(R u30 Z1289 30),Z4980,(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨Z2355,(R Z5720 u102 102),Z2355,Z2355⟩,⟨(R Z3226 u94 94),(R Z6316 u99 99),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4410 u90 90),(R (R Z7248 u98 98) u99 99),(R u79 Z556 79)⟩,⟨(R u30 Z1452 30),(R (R Z5108 u90 90) u106 106),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u49 Z2547 49),(R Z5842 u106 106),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3359,(R Z6563 u98 98),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z736 15),(R Z4664 u106 106),Z7629,(R u15 Z736 15)⟩,⟨(R Z1787 u36 36),Z5442,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2834 127),(R Z6027 u68 68),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3614,(R Z6719 u68 68),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3663,(R (R Z6761 u68 68) u116 116),(R u65 Z19 65)⟩,⟨(R u15 Z760 15),Z4733,Z7684,(R u15 Z760 15)⟩,⟨(R Z1922 u102 102),(R Z5493 u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6067 u99 99),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u65 Z239 65),Z3860,Z6963,(R u65 Z239 65)⟩,⟨(R u22 Z1095 22),Z4889,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R Z2210 u44 44),(R Z5601 u106 106),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3092 u44 44),Z6202,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4156 u102 102),(R Z7135 u98 98),(R u65 Z446 65)⟩,⟨Z1312,Z5009,Z1312,Z1312⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z5743 u112 112),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3254 127),Z6419,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z612 u68 68),(R Z4488 u106 106),Z7292,(R Z612 u68 68)⟩,⟨(R u30 (R u22 Z1509 22) 30),Z5146,(R u30 (R u22 Z1509 22) 30),(R u30 (R u22 Z1509 22) 30)⟩,⟨(R Z2668 u36 36),Z5886,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3460,(R Z6598 u99 99),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3710,(R Z6828 u68 68),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4756,(R Z7764 u98 98),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1989,(R (R Z5525 u90 90) u106 106),Z1989,Z1989⟩,⟨(R u113 Z2947 113),Z6098,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3885,(R Z7007 u99 99),(R (R Z298 u86 86) u102 102)⟩,⟨Z1171,(R Z4917 u112 112),Z1171,Z1171⟩,⟨Z2304,(R Z5643 u112 112),Z2304,Z2304⟩,⟨(R u63 Z3138 63),Z6232,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z481,(R Z4336 u102 102),Z7169,Z481⟩,⟨Z1389,(R Z5039 u106 106),Z1389,Z1389⟩,⟨(R u49 Z2509 49),(R (R Z5801 u102 102) u106 106),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3271 63),Z6462,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4542,Z7393,(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5177 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2739 113),(R Z5964 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3517,Z6628,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3760,(R Z6891 u98 98),(R u1 Z91 1)⟩,⟨(R Z941 u20 20),(R (R Z4819 u90 90) u106 106),(R Z7816 u116 116),(R Z941 u20 20)⟩,⟨Z2087,(R (R Z5554 u90 90) u102 102),Z2087,Z2087⟩,⟨Z2990,(R Z6134 u99 99),Z2990,Z2990⟩⟩,⟨⟨(R u79 Z343 79),(R Z4036 u112 112),Z7041,(R u79 Z343 79)⟩,⟨Z1254,(R Z4966 u90 90),Z1254,Z1254⟩,⟨Z2342,(R Z5679 u102 102),Z2342,Z2342⟩,⟨(R u30 Z3196 30),(R Z6284 u116 116),(R u30 Z3196 30),(R u30 Z3196 30)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4379 u90 90),Z7200,(R u15 Z518 15)⟩,⟨(R Z1418 u20 20),Z5090,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u113 Z2534 113),(R Z5820 u106 106),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3324,(R Z6538 u98 98),Z3324,Z3324⟩⟩,⟨⟨(R Z718 u94 94),Z4628,Z7484,(R Z718 u94 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5426 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2801 u86 86),(R Z6000 u68 68),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3561,(R Z6702 u116 116),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3826,Z6915,(R u1 Z199 1)⟩,⟨(R u22 Z1026 22),Z4854,(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨Z2135,(R Z5572 u90 90),Z2135,Z2135⟩,⟨(R u63 Z3037 63),Z6166,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4092,(R Z7097 u98 98),(R u104 (R u88 Z395 88) 104)⟩,⟨(R u30 Z1293 30),Z4985,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2359,(R Z5724 u102 102),Z2359,Z2359⟩,⟨(R u63 Z3232 63),Z6334,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z567,Z4423,(R (R Z7254 u98 98) u116 116),Z567⟩,⟨Z1491,(R Z5114 u90 90),Z1491,Z1491⟩,⟨(R u49 Z2551 49),(R (R Z5849 u106 106) u112 112),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3394,(R Z6568 u98 98),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z742 79),(R Z4680 u112 112),(R (R Z7643 u98 98) u99 99),(R u79 Z742 79)⟩,⟨Z1871,Z5453,Z1871,Z1871⟩,⟨(R u127 Z2846 127),Z6032,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3618,(R Z6729 u68 68),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3670,(R Z6777 u68 68),(R u65 Z23 65)⟩,⟨(R u15 Z764 15),Z4739,(R (R Z7733 u98 98) u99 99),(R u15 Z764 15)⟩,⟨Z1931,(R Z5509 u90 90),Z1931,Z1931⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6078,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z260,Z3866,Z6974,Z260⟩,⟨Z1141,(R Z4900 u112 112),Z1141,Z1141⟩,⟨(R u108 Z2219 108),Z5607,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u108 Z3100 108),Z6211,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u65 Z452 65),Z4172,(R Z7144 u99 99),(R u65 Z452 65)⟩,⟨Z1355,(R Z5024 u102 102),Z1355,Z1355⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5749 u112 112),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3258 127),(R Z6439 u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4506,Z7331,(R u15 Z621 15)⟩,⟨(R u30 Z1513 30),(R Z5160 u102 102),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R (R Z2673 u20 20) u36 36),Z5922,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3465,Z6608,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3722,(R (R Z6846 u68 68) u98 98),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4761 u106 106),(R Z7768 u98 98),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 Z2006 104),(R Z5531 u90 90),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2956 113),Z6104,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3980,(R Z7013 u116 116),(R u15 Z305 15)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z4952 u90 90),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2316,Z5651,Z2316,Z2316⟩,⟨(R u127 Z3153 127),Z6246,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z485,Z4352,Z7173,Z485⟩,⟨Z1394,Z5044,Z1394,Z1394⟩,⟨(R u49 Z2516 49),(R Z5805 u102 102),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3291 127),Z6478,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u30 Z688 30),(R Z4592 u102 102),(R Z7424 u98 98),(R u30 Z688 30)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5187 u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2750,(R Z5979 u68 68),Z2750,Z2750⟩,⟨Z3525,(R Z6664 u116 116),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3764,(R Z6898 u116 116),(R u1 Z104 1)⟩,⟨(R u84 Z951 84),(R Z4825 u90 90),Z7839,(R u84 Z951 84)⟩,⟨Z2095,(R (R Z5558 u90 90) u102 102),Z2095,Z2095⟩,⟨(R Z3012 u106 106),Z6140,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z353,Z4048,(R Z7050 u116 116),Z353⟩,⟨Z1260,(R (R Z4972 u90 90) u106 106),Z1260,Z1260⟩,⟨Z2347,(R Z5698 u112 112),Z2347,Z2347⟩,⟨Z3209,Z6292,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4396 u90 90) u106 106),Z7223,(R u15 Z531 15)⟩,⟨Z1427,(R Z5095 u106 106),Z1427,Z1427⟩,⟨(R u113 Z2538 113),Z5825,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3328,(R Z6547 u98 98),Z3328,Z3328⟩⟩,⟨⟨(R Z722 u94 94),Z4640,(R (R Z7588 u98 98) u99 99),(R Z722 u94 94)⟩,⟨(R Z1734 u36 36),(R Z5430 u90 90),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6016 u68 68),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3572,(R Z6707 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3830,Z6930,(R u1 Z207 1)⟩,⟨(R Z1071 u86 86),Z4858,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2144,(R Z5579 u90 90),Z2144,Z2144⟩,⟨(R u127 Z3051 127),Z6174,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4108 u112 112),(R Z7108 u98 98),(R u1 Z411 1)⟩,⟨Z1297,Z4989,Z1297,Z1297⟩,⟨Z2363,Z5729,Z2363,Z2363⟩,⟨(R u63 Z3238 63),Z6342,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z582,(R Z4444 u106 106),(R (R Z7262 u99 99) u116 116),Z582⟩,⟨(R Z1495 u94 94),(R Z5129 u102 102),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z5853 u112 112),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3410,(R Z6578 u99 99),Z3410,Z3410⟩⟩,⟨⟨(R u79 Z746 79),Z4700,(R (R Z7649 u98 98) u116 116),(R u79 Z746 79)⟩,⟨Z1879,(R Z5460 u112 112),Z1879,Z1879⟩,⟨(R u127 Z2852 127),Z6039,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3633,(R Z6736 u68 68),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3642,(R Z6747 u68 68),(R u1 Z6 1)⟩,⟨(R u79 Z751 79),(R Z4716 u112 112),(R Z7664 u116 116),(R u79 Z751 79)⟩,⟨Z1893,Z5482,Z1893,Z1893⟩,⟨(R Z2881 u24 24),Z6052,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z225 65),Z3843,Z6940,(R u65 Z225 65)⟩,⟨(R u22 Z1082 22),Z4877,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2155,(R Z5585 u90 90),Z2155,Z2155⟩,⟨(R u127 Z3063 127),Z6188,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4134 u90 90),(R Z7115 u116 116),(R u1 Z424 1)⟩,⟨Z1302,(R Z4998 u112 112),Z1302,Z1302⟩,⟨Z2368,(R (R Z5734 u106 106) u112 112),Z2368,Z2368⟩,⟨(R u63 Z3247 63),Z6402,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z594,Z4466,Z7279,Z594⟩,⟨(R u30 (R u22 Z1502 22) 30),Z5137,(R u30 (R u22 Z1502 22) 30),(R u30 (R u22 Z1502 22) 30)⟩,⟨(R u49 Z2598 49),(R Z5863 u112 112),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3420,(R Z6588 u99 99),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3684,(R Z6817 u68 68),(R u65 Z28 65)⟩,⟨(R u79 Z785 79),Z4746,(R (R Z7745 u98 98) u116 116),(R u79 Z785 79)⟩,⟨Z1942,(R Z5516 u90 90),Z1942,Z1942⟩,⟨(R u49 Z2929 49),(R Z6090 u116 116),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z269,Z3876,Z6981,Z269⟩,⟨Z1155,(R Z4907 u90 90),Z1155,Z1155⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z5623 u102 102),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u108 Z3113 108),(R Z6222 u116 116),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z471,Z4188,Z7151,Z471⟩,⟨Z1369,(R Z5029 u106 106),Z1369,Z1369⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5790 u102 102),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3264,Z6448,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z645 79),(R Z4518 u102 102),(R Z7356 u98 98),(R u79 Z645 79)⟩,⟨(R u30 (R u22 Z1518 22) 30),Z5166,(R u30 (R u22 Z1518 22) 30),(R u30 (R u22 Z1518 22) 30)⟩,⟨(R u49 Z2717 49),(R Z5955 u68 68),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3495,(R Z6619 u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3739,(R Z6873 u68 68),(R u65 Z66 65)⟩,⟨(R Z888 u20 20),Z4802,(R Z7805 u116 116),(R Z888 u20 20)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z5537 u90 90),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨Z2977,Z6120,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z318 15),Z4002,Z7032,(R u15 Z318 15)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4958,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2328,Z5658,Z2328,Z2328⟩,⟨(R u127 Z3166 127),(R Z6258 u99 99),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z4368,Z7186,(R (R Z508 u90 90) u106 106)⟩,⟨Z1401,(R Z5051 u112 112),Z1401,Z1401⟩,⟨(R u113 Z2526 113),(R (R Z5813 u102 102) u112 112),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3299 127),(R Z6484 u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z702,(R (R Z4608 u102 102) u112 112),(R (R Z7450 u98 98) u116 116),Z702⟩,⟨(R u88 Z1650 88),Z5192,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u22 Z2768 22),(R (R Z5990 u68 68) u98 98),(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3542,Z6672,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z152,Z3774,Z6905,Z152⟩,⟨(R u88 (R u84 Z997 84) 88),Z4838,Z7851,(R u88 (R u84 Z997 84) 88)⟩,⟨Z2107,(R Z5565 u90 90),Z2107,Z2107⟩,⟨(R (R Z3017 u90 90) u106 106),Z6156,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4066 u90 90),Z7062,(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1285 u90 90),(R Z4977 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2352,(R Z5717 u102 102),Z2352,Z2352⟩,⟨Z3220,(R Z6311 u98 98),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4405 u90 90) u112 112),(R Z7235 u116 116),(R u79 Z550 79)⟩,⟨Z1439,(R Z5103 u90 90),Z1439,Z1439⟩,⟨(R u49 Z2544 49),Z5837,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3353,(R (R Z6559 u98 98) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4657 u106 106) u112 112),(R Z7609 u116 116),(R u15 Z731 15)⟩,⟨Z1783,(R Z5436 u106 106),Z1783,Z1783⟩,⟨(R u63 Z2815 63),(R Z6023 u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3585,(R Z6713 u68 68),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3649,(R Z6752 u68 68),(R u1 Z12 1)⟩,⟨(R u79 Z757 79),Z4728,Z7677,(R u79 Z757 79)⟩,⟨(R Z1918 u102 102),Z5487,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6062 u98 98),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z233 65),Z3854,Z6945,(R u65 Z233 65)⟩,⟨(R u22 Z1086 22),(R Z4886 u106 106),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2189,Z5596,Z2189,Z2189⟩,⟨Z3082,(R Z6198 u99 99),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z437 65),Z4144,(R Z7131 u98 98),(R u65 Z437 65)⟩,⟨(R u30 Z1306 30),(R Z5005 u106 106),(R u30 Z1306 30),(R u30 Z1306 30)⟩,⟨Z2384,(R Z5739 u112 112),Z2384,Z2384⟩,⟨(R u127 Z3251 127),(R Z6412 u98 98),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u108 Z604 108),(R Z4478 u102 102),Z7289,(R u108 Z604 108)⟩,⟨(R u30 Z1506 30),Z5142,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R (R Z2645 u99 99) u116 116),(R Z5870 u112 112),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3437,(R Z6594 u99 99),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3699,(R Z6825 u68 68),(R u65 Z34 65)⟩,⟨(R u79 Z790 79),Z4750,(R (R Z7756 u98 98) u116 116),(R u79 Z790 79)⟩,⟨(R Z1948 u40 40),(R Z5520 u90 90),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2940 113),Z6094,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3882,(R (R Z6998 u98 98) u116 116),(R Z295 u102 102)⟩,⟨(R u88 Z1161 88),(R Z4912 u102 102),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2295,Z5631,Z2295,Z2295⟩,⟨(R u63 Z3127 63),Z6228,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z477,Z4322,Z7162,Z477⟩,⟨Z1382,Z5035,Z1382,Z1382⟩,⟨(R Z2477 u44 44),(R (R (R Z5798 u102 102) u106 106) u112 112),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3268 63),(R Z6458 u99 99),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4528 u106 106),(R Z7369 u99 99),(R u79 Z656 79)⟩,⟨Z1553,(R Z5173 u106 106),Z1553,Z1553⟩,⟨(R u113 Z2732 113),(R Z5960 u68 68),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3503,Z6624,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z88,Z3756,Z6885,Z88⟩,⟨Z935,(R Z4815 u90 90),Z7813,Z935⟩,⟨Z2083,(R Z5541 u90 90),Z2083,Z2083⟩,⟨Z2986,(R Z6130 u98 98),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z335 79),(R Z4024 u106 106),Z7036,(R u79 Z335 79)⟩,⟨Z1236,Z4963,Z1236,Z1236⟩,⟨Z2339,Z5662,Z2339,Z2339⟩,⟨Z3189,Z6272,Z3189,Z3189⟩⟩,⟨⟨Z512,(R Z4376 u90 90),Z7196,Z512⟩,⟨Z1410,Z5055,Z1410,Z1410⟩,⟨(R u113 Z2530 113),(R Z5817 u106 106),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3319,(R (R Z6534 u98 98) u99 99),Z3319,Z3319⟩⟩,⟨⟨Z710,(R Z4620 u102 102),(R Z7465 u116 116),Z710⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5422 u90 90) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2781,(R (R Z5995 u68 68) u99 99),Z2781,Z2781⟩,⟨Z3557,Z6695,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3800,Z6911,(R (R Z166 u20 20) u36 36)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),Z4851,(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨(R Z2131 u106 106),(R (R Z5569 u90 90) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3024 63),Z6162,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4074,Z7080,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1290,(R Z4982 u102 102),Z1290,Z1290⟩,⟨Z2356,(R (R Z5721 u102 102) u112 112),Z2356,Z2356⟩,⟨(R Z3227 u94 94),Z6319,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4412 u90 90),(R Z7249 u98 98),(R u79 Z557 79)⟩,⟨Z1464,(R (R Z5111 u90 90) u112 112),Z1464,Z1464⟩,⟨(R u49 Z2548 49),(R (R Z5843 u106 106) u112 112),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3375,(R Z6564 u98 98),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z737 15),(R Z4668 u106 106),(R Z7630 u116 116),(R u15 Z737 15)⟩,⟨(R Z1788 u36 36),Z5443,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2837 127),(R Z6028 u68 68),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3615,(R (R Z6721 u68 68) u98 98),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3665,(R Z6762 u68 68),(R u65 Z20 65)⟩,⟨(R u15 Z761 15),Z4736,(R Z7685 u116 116),(R u15 Z761 15)⟩,⟨Z1923,(R Z5504 u112 112),Z1923,Z1923⟩,⟨(R u104 Z2899 104),(R Z6068 u99 99),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z247,Z3861,Z6969,Z247⟩,⟨(R u30 (R u22 Z1096 22) 30),(R Z4890 u112 112),(R u30 (R u22 Z1096 22) 30),(R u30 (R u22 Z1096 22) 30)⟩,⟨(R Z2212 u44 44),(R Z5604 u112 112),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3094 u44 44),Z6203,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z447 65),Z4160,(R Z7136 u98 98),(R u65 Z447 65)⟩,⟨Z1341,Z5010,Z1341,Z1341⟩,⟨(R (R Z2398 u102 102) u112 112),Z5746,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u127 Z3255 127),Z6420,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z618,(R Z4500 u112 112),Z7295,Z618⟩,⟨(R u30 Z1510 30),Z5147,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R (R Z2670 u20 20) u36 36),Z5887,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3462,(R Z6599 u99 99),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3716,(R (R Z6840 u68 68) u98 98),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4757,(R Z7765 u98 98),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1990,(R (R Z5528 u90 90) u112 112),Z1990,Z1990⟩,⟨(R u113 Z2952 113),Z6099,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3886,(R Z7008 u99 99),(R (R Z299 u86 86) u102 102)⟩,⟨Z1181,Z4918,Z1181,Z1181⟩,⟨Z2312,Z5646,Z2312,Z2312⟩,⟨(R u63 Z3140 63),Z6234,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z482,Z4340,(R Z7170 u116 116),Z482⟩,⟨Z1390,(R Z5040 u106 106),Z1390,Z1390⟩,⟨(R u49 Z2511 49),(R Z5802 u102 102),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3272 63),Z6464,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4544,(R Z7395 u116 116),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5179 u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2743 113),(R Z5966 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3519,Z6660,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3761,Z6893,(R u1 Z92 1)⟩,⟨(R u84 Z948 84),(R (R Z4822 u90 90) u112 112),Z7817,(R u84 Z948 84)⟩,⟨Z2089,(R (R (R Z5555 u90 90) u102 102) u112 112),Z2089,Z2089⟩,⟨Z2991,(R Z6135 u99 99),Z2991,Z2991⟩⟩,⟨⟨(R u79 Z344 79),Z4040,(R Z7043 u98 98),(R u79 Z344 79)⟩,⟨Z1256,(R Z4967 u90 90),Z1256,Z1256⟩,⟨Z2343,(R Z5683 u112 112),Z2343,Z2343⟩,⟨(R u30 Z3197 30),Z6286,(R u30 Z3197 30),(R u30 Z3197 30)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4380 u90 90),Z7201,(R u15 Z519 15)⟩,⟨(R Z1420 u20 20),Z5091,(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R u113 Z2535 113),(R Z5821 u106 106),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3325,(R Z6539 u98 98),Z3325,Z3325⟩⟩,⟨⟨Z719,Z4632,(R Z7486 u116 116),Z719⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5427 u90 90) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6007 u68 68),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3564,(R Z6703 u116 116),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3827,Z6916,(R u1 Z200 1)⟩,⟨Z1049,(R Z4855 u112 112),Z1049,Z1049⟩,⟨Z2141,(R (R Z5573 u90 90) u112 112),Z2141,Z2141⟩,⟨(R u127 Z3045 127),Z6168,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4096 u106 106),Z7101,(R u104 (R u88 Z399 88) 104)⟩,⟨(R u30 Z1294 30),Z4986,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2360,(R Z5725 u106 106),Z2360,Z2360⟩,⟨(R u63 Z3234 63),Z6336,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z573,Z4424,(R Z7255 u98 98),Z573⟩,⟨Z1492,Z5116,Z1492,Z1492⟩,⟨(R u113 Z2572 113),(R Z5850 u106 106),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3395,(R Z6570 u99 99),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z743 79),Z4684,(R Z7644 u98 98),(R u79 Z743 79)⟩,⟨Z1873,(R Z5455 u102 102),Z1873,Z1873⟩,⟨(R u127 Z2847 127),Z6034,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3619,(R Z6730 u68 68),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3672,(R Z6781 u68 68),(R u65 Z24 65)⟩,⟨(R u15 Z765 15),Z4740,(R (R Z7739 u98 98) u99 99),(R u15 Z765 15)⟩,⟨Z1932,(R Z5510 u90 90),Z1932,Z1932⟩,⟨Z2912,Z6079,Z2912,Z2912⟩⟩,⟨⟨(R u22 Z261 22),Z3868,Z6976,(R u22 Z261 22)⟩,⟨Z1142,Z4901,Z1142,Z1142⟩,⟨(R u108 Z2225 108),(R (R Z5618 u102 102) u106 106),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3101,Z6212,Z3101,Z3101⟩⟩,⟨⟨Z459,(R Z4176 u112 112),Z7146,Z459⟩,⟨Z1356,(R (R Z5025 u102 102) u112 112),Z1356,Z1356⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5750,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3259 127),(R Z6440 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4508,(R Z7333 u98 98),(R u15 Z622 15)⟩,⟨(R u30 (R u22 Z1514 22) 30),(R (R Z5161 u102 102) u112 112),(R u30 (R u22 Z1514 22) 30),(R u30 (R u22 Z1514 22) 30)⟩,⟨Z2700,Z5930,Z2700,Z2700⟩,⟨Z3467,Z6615,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3724,(R (R Z6847 u68 68) u98 98),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4764 u112 112),(R (R Z7773 u99 99) u116 116),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2007 104),(R (R Z5533 u90 90) u102 102),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2958 113),Z6106,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3992,Z7014,(R u15 Z308 15)⟩,⟨(R u88 Z1216 88),Z4953,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2318,Z5652,Z2318,Z2318⟩,⟨(R u127 Z3154 127),Z6248,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z486,(R Z4356 u112 112),(R Z7178 u98 98),Z486⟩,⟨Z1395,Z5045,Z1395,Z1395⟩,⟨(R u49 Z2517 49),(R (R Z5807 u102 102) u112 112),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3292 127),Z6479,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z689,(R (R Z4593 u102 102) u106 106),Z7426,Z689⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5188 u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2753,(R Z5980 u68 68),Z2753,Z2753⟩,⟨Z3528,Z6666,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3765,Z6899,(R u65 Z126 65)⟩,⟨(R u84 Z952 84),Z4827,(R Z7840 u116 116),(R u84 Z952 84)⟩,⟨Z2096,(R (R Z5559 u90 90) u106 106),Z2096,Z2096⟩,⟨(R Z3013 u90 90),Z6146,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z354,Z4052,Z7051,Z354⟩,⟨Z1273,(R Z4973 u90 90),Z1273,Z1273⟩,⟨Z2348,(R Z5702 u112 112),Z2348,Z2348⟩,⟨Z3211,Z6298,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z539 79),(R Z4400 u90 90),(R Z7224 u116 116),(R u79 Z539 79)⟩,⟨(R u84 Z1428 84),(R Z5098 u112 112),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2540 113),Z5826,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3335,(R Z6548 u98 98),Z3335,Z3335⟩⟩,⟨⟨(R Z723 u94 94),Z4644,(R Z7589 u98 98),(R Z723 u94 94)⟩,⟨(R Z1735 u36 36),Z5431,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2806,(R (R Z6018 u68 68) u116 116),Z2806,Z2806⟩,⟨Z3575,(R Z6708 u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3831,Z6931,(R u1 Z211 1)⟩,⟨(R Z1072 u86 86),(R (R Z4869 u102 102) u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2145,(R (R Z5581 u90 90) u112 112),Z2145,Z2145⟩,⟨(R u127 Z3056 127),Z6176,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4112,(R Z7109 u99 99),(R u1 Z414 1)⟩,⟨Z1298,Z4990,Z1298,Z1298⟩,⟨Z2364,Z5730,Z2364,Z2364⟩,⟨(R u63 Z3239 63),Z6343,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z587 u44 44),Z4448,(R Z7263 u99 99),(R Z587 u44 44)⟩,⟨(R Z1496 u94 94),Z5130,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2594,Z5854,Z2594,Z2594⟩,⟨Z3412,(R Z6579 u99 99),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z747 79),Z4704,(R Z7650 u98 98),(R u79 Z747 79)⟩,⟨Z1885,Z5462,Z1885,Z1885⟩,⟨Z2855,Z6040,Z2855,Z2855⟩,⟨Z3635,(R (R Z6738 u68 68) u98 98),Z3635,Z3635⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33596 ok33596)
