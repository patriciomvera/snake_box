import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s37930 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522841) (lf 1098976173398655026) (lf 57349)) (node (lf 51131384569877) (lf 136349643374616) (lf 51131384569877) (lf 51131384569877)) (node (lf 680003) (lf 891817739512496148) (lf 680003) (lf 680003)) (node (lf 134155989721284) (lf 6936741460621285212172) (lf 134155989721284) (lf 134155989721284))) (node (node (lf 40133315338245) (lf 3342663) (lf 107759388033092) (lf 40133315338245)) (node (lf 417827) (lf 8855419025868775440412) (lf 417827) (lf 417827)) (node (lf 99740291179273090748661770) (lf 1099000916571226162) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194319) (lf 81370034765844) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956875) (lf 3441009) (lf 9731956875) (lf 9731956875)) (node (lf 11745452199) (lf 136351925076026) (lf 11745452199) (lf 11745452199)) (node (lf 16175079625) (lf 884831) (lf 16175079625) (lf 16175079625)) (node (lf 16577880247) (lf 828760191729549348) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537312389) (lf 14631067738) (lf 10537312389) (lf 10537312389)) (node (lf 7010591510958326464662) (lf 9298239989218691383372) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555817037) (lf 9002812823478508863496) (lf 53332555817037) (lf 53332555817037)) (node (lf 909407) (lf 891803992932794406) (lf 909407) (lf 909407)))) (node (node (node (lf 1204359) (lf 3260709) (lf 8560181064089500958776) (lf 1204359)) (node (lf 720662262378037388) (lf 8855446045267516456984) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13758931077) (lf 122607492284452) (lf 13758931077) (lf 13758931077)) (node (lf 66528037642343) (lf 7453313345080875483148) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 110511187435657) (lf 3457359) (lf 127557442535506) (lf 110511187435657)) (node (lf 15503515783) (lf 138550143057966) (lf 15503515783) (lf 15503515783)) (node (lf 51132458688581) (lf 1044938474623066172) (lf 51132458688581) (lf 51132458688581)) (node (lf 1974511) (lf 101165002326036) (lf 1974511) (lf 1974511))) (node (node (lf 1224996691971768328) (lf 3219847) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 63225610018867) (lf 131955086458956) (lf 63225610018867) (lf 63225610018867)) (node (lf 14698602707) (lf 6936606350433440595976) (lf 14698602707) (lf 14698602707)) (node (lf 141303956283577) (lf 909830483788398628) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12282159251) (lf 1008919577168183374) (lf 12282159251) (lf 12282159251)) (node (lf 1531963) (lf 9298276037806919712880) (lf 1531963) (lf 1531963)) (node (lf 778331) (lf 107761266884616) (lf 778331) (lf 778331)) (node (lf 9445859000902036996286) (lf 103365502009386) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4630618117) (lf 3506479) (lf 107764756545596) (lf 4630618117)) (node (lf 1319067) (lf 102265050841116) (lf 1319067) (lf 1319067)) (node (lf 127008023109831) (lf 127556167467044) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638241481) (lf 7453367388276404027404) (lf 15638241481) (lf 15638241481))) (node (node (lf 13624369291) (lf 3490139) (lf 13624369291) (lf 13624369291)) (node (lf 3154468875) (lf 16912449588) (lf 3154468875) (lf 3154468875)) (node (lf 112713566560397) (lf 13289119814) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846315731) (lf 882786898073387028) (lf 16846315731) (lf 16846315731))) (node (node (lf 1543675923) (lf 10939924496) (lf 1543675923) (lf 1543675923)) (node (lf 64325524299827) (lf 138553095848026) (lf 64325524299827) (lf 64325524299827)) (node (lf 1761367) (lf 81372987424776) (lf 1761367) (lf 1761367)) (node (lf 16846315739) (lf 108858899480612) (lf 16846315739) (lf 16846315739))) (node (node (lf 84122774184073) (lf 113259361976336) (lf 84122774184073) (lf 84122774184073)) (node (lf 7010609527555859234970) (lf 74773166784520) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 876647) (lf 6272559594774731063308) (lf 876647) (lf 876647)) (node (lf 3187075) (lf 1044928579286925354) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617368583) (lf 3473723) (lf 134153036005436) (lf 2617368583)) (node (lf 2214830097) (lf 9298059818845317169180) (lf 2214830097) (lf 2214830097)) (node (lf 13490512069) (lf 11409285162) (lf 13490512069) (lf 13490512069)) (node (lf 1126030764498567338) (lf 134149814779916) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 112710479126669) (lf 3228003) (lf 112710479126669) (lf 112710479126669)) (node (lf 7315365931) (lf 117659958689846) (lf 7315365931) (lf 7315365931)) (node (lf 8781650092016033906830) (lf 14093639762) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712114405) (lf 801731996492808228) (lf 16712114405) (lf 16712114405))) (node (node (lf 29138736029715) (lf 12215148598) (lf 29138736029715) (lf 29138736029715)) (node (lf 31339772796967) (lf 9298167929425630068808) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798001593970114710) (lf 747672312182259720) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792886373586534460) (lf 134148204101668) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 85232590957988797898440714) (lf 9298275985030361579536) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 139100906021021) (lf 1004418175020449804) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990819) (lf 891789696731217932) (lf 1990819) (lf 1990819)) (node (lf 3244301) (lf 107764085456946) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 548869) (lf 3440925) (lf 103366441533496) (lf 548869)) (node (lf 85837127663781805736280084) (lf 8043699234030272217112) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1728707) (lf 9932890132) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 765688908641288204) (lf 6912794663) (lf 6912794663))) (node (node (lf 9740205143286557491204) (lf 3162443) (lf 13288308806) (lf 9740205143286557491204)) (node (lf 6778429477) (lf 9298167905236374257692) (lf 6778429477) (lf 6778429477)) (node (lf 129206509478091) (lf 12348809272) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040911055) (lf 91269397528596) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745222795) (lf 3539313) (lf 11745222795) (lf 11745222795)) (node (lf 16040452263) (lf 112163608428616) (lf 16040452263) (lf 16040452263)) (node (lf 1080987069697327304) (lf 16376389748) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 9150697582724241866934) (lf 97862709297188) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1677910023) (lf 16107462768) (lf 1677910023) (lf 1677910023)) (node (lf 9076653868811560468630) (lf 9298140911126400680014) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398229021) (lf 101164197019656) (lf 51133398229021) (lf 51133398229021)) (node (lf 2105583) (lf 6789203553321033809962) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1335435) (lf 3211559) (lf 909828287046959160) (lf 1335435)) (node (lf 846764701413179532) (lf 95667980976156) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 47834057990151) (lf 122608700391460) (lf 47834057990151) (lf 47834057990151)) (node (lf 13282196226605860044900) (lf 8560117989505461846028) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1138699) (lf 3195219) (lf 16375513180) (lf 1138699)) (node (lf 1515687) (lf 9150593962542034059310) (lf 1515687) (lf 1515687)) (node (lf 51132458688525) (lf 1004413780731969604) (lf 51132458688525) (lf 51132458688525)) (node (lf 7852679251) (lf 9002839851673342902292) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731956873) (lf 3441021) (lf 9731956873) (lf 9731956873)) (node (lf 133603213631667) (lf 119860592590926) (lf 133603213631667) (lf 133603213631667)) (node (lf 14698569875) (lf 7748263089678137262088) (lf 14698569875) (lf 14698569875)) (node (lf 1153058410315284664) (lf 103361341259812) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14429905047) (lf 85771570872336) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558541550665770) (lf 630578720997998600) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1827035) (lf 891787500258377736) (lf 1827035) (lf 1827035)) (node (lf 8658067553) (lf 7305793452179133595690) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 9463472261) (lf 3326259) (lf 9002893916859104002108) (lf 9463472261)) (node (lf 1826977) (lf 113260167282716) (lf 1826977) (lf 1826977)) (node (lf 8486466157489772093634) (lf 134155384815652) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16712016073) (lf 882782500026875916) (lf 16712016073) (lf 16712016073))) (node (node (lf 15944059559947) (lf 3277149) (lf 15944059559947) (lf 15944059559947)) (node (lf 129205167055019) (lf 981896874993221684) (lf 129205167055019) (lf 129205167055019)) (node (lf 61028197556295) (lf 108864469827654) (lf 61028197556295) (lf 61028197556295)) (node (lf 2007157) (lf 891794097328144404) (lf 2007157) (lf 2007157))) (node (node (lf 5570453523) (lf 1008895936393117712) (lf 5570453523) (lf 5570453523)) (node (lf 33538930286629) (lf 136355548954736) (lf 33538930286629) (lf 33538930286629)) (node (lf 12617996332616565440534) (lf 765686706262540296) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16846119099) (lf 111057922768932) (lf 16846119099) (lf 16846119099))) (node (node (lf 101715631349909) (lf 131951059927056) (lf 101715631349909) (lf 101715631349909)) (node (lf 9224227823600260169882) (lf 105012755988492) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892581) (lf 7231790286609372577804) (lf 1892581) (lf 1892581)) (node (lf 3285391) (lf 7231952437086679138354) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10134560903) (lf 3547567) (lf 1044938474891575356) (lf 10134560903)) (node (lf 6509830161) (lf 8265060165114212745244) (lf 6509830161) (lf 6509830161)) (node (lf 13490512009) (lf 1044940128319766570) (lf 13490512009) (lf 13490512009)) (node (lf 8389533805) (lf 1044912086612508684) (lf 8389533805) (lf 8389533805))) (node (node (lf 918813498284261508) (lf 3178857) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7315169293) (lf 136351656640566) (lf 7315169293) (lf 7315169293)) (node (lf 13893214353) (lf 115455969452114) (lf 13893214353) (lf 13893214353)) (node (lf 8121147507) (lf 11140382756) (lf 8121147507) (lf 8121147507))) (node (node (lf 83417800140907063963435012) (lf 1008908582051905594) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93694038668630720082395158) (lf 8043708269816829296716) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 51133398212635) (lf 7305676339897124077576) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153060609606975676) (lf 801732000385220646) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14698127515) (lf 10200973336) (lf 14698127515) (lf 14698127515)) (node (lf 138551150198940) (lf 14966423564) (lf 138551150198940) (lf 138551150198940)) (node (lf 7852597349) (lf 76971988254732) (lf 7852597349) (lf 7852597349)) (node (lf 3408145) (lf 108863597101106) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 286739) (lf 3359007) (lf 7305793459875714990136) (lf 286739)) (node (lf 86322065875085) (lf 9298077831044803428376) (lf 86322065875085) (lf 86322065875085)) (node (lf 97926681079912863791333380) (lf 81371108990996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257831) (lf 6936777489418304241676) (lf 15638257831) (lf 15638257831))) (node (node (lf 9731907719) (lf 3293515) (lf 108858899660870) (lf 9731907719)) (node (lf 10847144912193109418018) (lf 109962840309806) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 120410416439435) (lf 1099000916973879352) (lf 120410416439435) (lf 120410416439435)) (node (lf 1974385) (lf 765693307761541140) (lf 1974385) (lf 1974385))) (node (node (lf 13892968591) (lf 3375481) (lf 13892968591) (lf 13892968591)) (node (lf 8781505959233624260750) (lf 123158724870216) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1080987069697294480) (lf 127550597431391) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 113643749955258445950943288) (lf 846777889042399268) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5838659603) (lf 16912769148) (lf 5838659603) (lf 5838659603)) (node (lf 66524279136281) (lf 9298140915524447191126) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057693) (lf 9002839845076273135624) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056431) (lf 6936804527508742930474) (lf 2056431) (lf 2056431)))) (node (node (node (lf 7158066364012550996100) (lf 3326251) (lf 12348915768) (lf 7158066364012550996100)) (node (lf 516129) (lf 10469408796) (lf 516129) (lf 516129)) (node (lf 98531217821732469624815622) (lf 122609103093796) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282196226605860028488) (lf 7453331359479384997900) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 5033517067) (lf 3342675) (lf 127550597431388) (lf 5033517067)) (node (lf 15637733513) (lf 13422362676) (lf 15637733513) (lf 15637733513)) (node (lf 59928551661581) (lf 14966882372) (lf 59928551661581) (lf 59928551661581)) (node (lf 8255332403) (lf 8560136008302017871892) (lf 8255332403) (lf 8255332403))) (node (node (lf 9731940489) (lf 3359103) (lf 9731940489) (lf 9731940489)) (node (lf 1089973376418857106) (lf 138552290541646) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 16443400341) (lf 630578721870413832) (lf 16443400341) (lf 16443400341)) (node (lf 2056315) (lf 13153894436) (lf 2056315) (lf 2056315))) (node (node (lf 18143619751945) (lf 9297861653864642740240) (lf 18143619751945) (lf 18143619751945)) (node (lf 103916399648923) (lf 882810539452432392) (lf 103916399648923) (lf 103916399648923)) (node (lf 1585337444088922204) (lf 9127690248) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 17249050873) (lf 8560181056392919564330) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13221601413) (lf 3424567) (lf 909830484996472892) (lf 13221601413)) (node (lf 1826971) (lf 131951865233436) (lf 1826971) (lf 1826971)) (node (lf 8486466157489704943750) (lf 14966636582) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742763) (lf 891789699281633292) (lf 7315742763) (lf 7315742763))) (node (node (lf 42333143965709) (lf 3408225) (lf 42333143965709) (lf 42333143965709)) (node (lf 1053944579064422562) (lf 1008926169741606964) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12322920488879339945998) (lf 13556768842) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13724918087124272316468) (lf 9932865556) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 14161191059) (lf 10940022812) (lf 14161191059) (lf 14161191059)) (node (lf 64325255864357) (lf 8265060189303468556360) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116164807) (lf 882780298319003656) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329366077) (lf 15570108452) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 828750302635278484) (lf 7600977371862391160848) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 68723570860085) (lf 860280996711710732) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876131) (lf 8559955859918876213260) (lf 1876131) (lf 1876131)) (node (lf 3350935) (lf 9002839868166017318962) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355835527) (lf 3260741) (lf 111063828348996) (lf 13355835527)) (node (lf 10805780625) (lf 7896134290838605381660) (lf 10805780625) (lf 10805780625)) (node (lf 15638012041) (lf 1004403883919212594) (lf 15638012041) (lf 15638012041)) (node (lf 1957999) (lf 765693303332306964) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 3309929) (lf 1171471) (lf 1171471)) (node (lf 1351139265865924620) (lf 8855401025763917086774) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 16175079631) (lf 1564764) (lf 16175079631) (lf 16175079631)) (node (lf 7986798679) (lf 846770192460890148) (lf 7986798679) (lf 7986798679))) (node (node (lf 10182836931262867980292) (lf 13423370312) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 101717107957911) (lf 9298122895628379537484) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357961242) (lf 6789203534629336137736) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140754468896956) (lf 7231970444888118886438) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 14698111115) (lf 102264782405656) (lf 14698111115) (lf 14698111115)) (node (lf 516151) (lf 76973062479884) (lf 516151) (lf 516151)) (node (lf 7315693637) (lf 6272640659568023879692) (lf 7315693637) (lf 7315693637)) (node (lf 3522833) (lf 909824988512075826) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1204357) (lf 3490079) (lf 882806688208945208) (lf 1204357)) (node (lf 103914654638229) (lf 9150512885654113337368) (lf 103914654638229) (lf 103914654638229)) (node (lf 112713432342661) (lf 105014769303588) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577781927) (lf 801717706734059532) (lf 16577781927) (lf 16577781927))) (node (node (lf 10268778629) (lf 3490125) (lf 127556905664586) (lf 10268778629)) (node (lf 11745419399) (lf 119858445107246) (lf 11745419399) (lf 11745419399)) (node (lf 8634004080183119200394) (lf 945859282216828988) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1657386792662171752) (lf 97866467393556) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10035172900632860393480) (lf 3473785) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16107552912) (lf 113263388508236) (lf 16107552912) (lf 16107552912)) (node (lf 12470512453668972421186) (lf 5460866824533992112136) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 13872528070710125199416) (lf 1044936275599491108) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10268893331) (lf 1080973872671359048) (lf 10268893331) (lf 10268893331)) (node (lf 16711622839) (lf 9150593986731289870426) (lf 16711622839) (lf 16711622839)) (node (lf 12839492372788972978204) (lf 846751502910849032) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 2023647) (lf 828755797172748330) (lf 2023647) (lf 2023647)))) (node (node (node (lf 2483101701) (lf 3522861) (lf 1044936275868319800) (lf 2483101701)) (node (lf 188431) (lf 100066027552796) (lf 188431) (lf 188431)) (node (lf 113812943986823) (lf 1826852) (lf 113812943986823) (lf 113812943986823)) (node (lf 15638257865) (lf 8560136003903971360780) (lf 15638257865) (lf 15638257865))) (node (node (lf 13624254603) (lf 3490135) (lf 13624254603) (lf 13624254603)) (node (lf 15637880969) (lf 14630469684) (lf 15637880969) (lf 15637880969)) (node (lf 12249124504285601153036) (lf 107759388057668) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16443662547) (lf 7453367392674450538516) (lf 16443662547) (lf 16443662547))) (node (node (lf 10805715081) (lf 3473791) (lf 10805715081) (lf 10805715081)) (node (lf 31339638579221) (lf 138552827412566) (lf 31339638579221) (lf 31339638579221)) (node (lf 16376283284) (lf 6567707497755597504520) (lf 16376283284) (lf 16376283284)) (node (lf 16980599027) (lf 1098986069003108388) (lf 16980599027) (lf 16980599027))) (node (node (lf 10330428900450345598996) (lf 100065222246416) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 138001394393243) (lf 945830694914506760) (lf 138001394393243) (lf 138001394393243)) (node (lf 1585337444088922144) (lf 1044909887589253128) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 17249018081) (lf 127554758180906) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1006706695) (lf 3277113) (lf 8560235109484052758588) (lf 1006706695)) (node (lf 1826959) (lf 7600959364060951412764) (lf 1826959) (lf 1826959)) (node (lf 57729259986953) (lf 891817740988891178) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943787) (lf 115458116829196) (lf 16040943787) (lf 16040943787))) (node (node (lf 86321394720907) (lf 3514795) (lf 86321394720907) (lf 86321394720907)) (node (lf 4093992997) (lf 1135039055815114804) (lf 4093992997) (lf 4093992997)) (node (lf 13893197967) (lf 111063493083210) (lf 13893197967) (lf 13893197967)) (node (lf 16712114419) (lf 81371108966420) (lf 16712114419) (lf 16712114419))) (node (node (lf 14161240211) (lf 13087653934) (lf 14161240211) (lf 14161240211)) (node (lf 64325524299797) (lf 8855419050058031251528) (lf 64325524299797) (lf 64325524299797)) (node (lf 1108007568553951430) (lf 1044909887320260616) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 114852675792889672658419772) (lf 7248511012) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1269787) (lf 8265123208911926280208) (lf 1269787) (lf 1269787)) (node (lf 4094074909) (lf 1004410478438940684) (lf 4094074909) (lf 4094074909)) (node (lf 1990891) (lf 801717702841630732) (lf 1990891) (lf 1990891)) (node (lf 3260681) (lf 8560136024794692288562) (lf 3260681) (lf 3260681)))) (node (node (node (lf 7305658333200028598407) (lf 3211591) (lf 127556503011396) (lf 7305658333200028598407)) (node (lf 1335331) (lf 8043744272225569259548) (lf 1335331) (lf 1335331)) (node (lf 50032947060747) (lf 12819251250) (lf 50032947060747) (lf 50032947060747)) (node (lf 7584210991) (lf 882786895388770324) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301739535) (lf 3309933) (lf 5301739535) (lf 5301739535)) (node (lf 11142112669538808283150) (lf 112162668904506) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16174915785) (lf 15570108511) (lf 16174915785) (lf 16174915785)) (node (lf 16712130791) (lf 11408850980) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537312403) (lf 13691805772) (lf 10537312403) (lf 10537312403)) (node (lf 100617327796375) (lf 8855446073854818779212) (lf 100617327796375) (lf 100617327796375)) (node (lf 999919527894007962) (lf 97865662087176) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1056863) (lf 9002857875967457067046) (lf 1056863) (lf 1056863))) (node (node (lf 51129237069845) (lf 117657945423896) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564847) (lf 81370236092436) (lf 1564847) (lf 1564847)) (node (lf 6778560549) (lf 91268860657676) (lf 6778560549) (lf 6778560549)) (node (lf 3293461) (lf 11946262578) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 90117) (lf 3244315) (lf 1044932977333436466) (lf 90117)) (node (lf 51131384569869) (lf 138548666662936) (lf 51131384569869) (lf 51131384569869)) (node (lf 1614019) (lf 909808494965243924) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 7231889365801174908940) (lf 1892455) (lf 1892455))) (node (node (lf 40133852274697) (lf 3375433) (lf 1044942872938086468) (lf 40133852274697)) (node (lf 1368227) (lf 9150566931048665137180) (lf 1368227) (lf 1368227)) (node (lf 99740291233316286277107722) (lf 1004410481391730744) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175194287) (lf 1044916484390027284) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731956871) (lf 3457393) (lf 9731956871) (lf 9731956871)) (node (lf 11745452175) (lf 138550948364346) (lf 11745452175) (lf 11745452175)) (node (lf 15101141137) (lf 1826924) (lf 15101141137) (lf 15101141137)) (node (lf 16577781975) (lf 846774590507466788) (lf 16577781975) (lf 16577781975))) (node (node (lf 702645114753925252) (lf 14631329882) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9076653869361651925158) (lf 9298276018015710412876) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725987057755) (lf 6936804508817045258248) (lf 68725987057755) (lf 68725987057755)) (node (lf 115457138689183988937637950) (lf 909818391442309158) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1335431) (lf 3309861) (lf 891813888537444408) (lf 1335431)) (node (lf 846764701413228692) (lf 9150666008041444212760) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 8412634141899923931268) (lf 122608163455012) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500755017) (lf 7748461250260765179916) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 13490069641) (lf 3490127) (lf 14093746258) (lf 13490069641)) (node (lf 100617059360903) (lf 8265069182209072152622) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928551710789) (lf 105015977803836) (lf 59928551710789) (lf 59928551710789)) (node (lf 1974505) (lf 828743701471100948) (lf 1974505) (lf 1974505))) (node (node (lf 79724190736521) (lf 3375485) (lf 79724190736521) (lf 79724190736521)) (node (lf 63225475784723) (lf 136353133035596) (lf 63225475784723) (lf 63225475784723)) (node (lf 16309215443) (lf 7231754255613330292744) (lf 16309215443) (lf 16309215443)) (node (lf 136905641238713) (lf 12616957988) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14429642899) (lf 5756068777307456864272) (lf 14429642899) (lf 14429642899)) (node (lf 33539064487979) (lf 12818571300) (lf 33539064487979) (lf 33539064487979)) (node (lf 778327) (lf 8560172030501967134728) (lf 778327) (lf 778327)) (node (lf 2105473) (lf 846770194608521258) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2483200005) (lf 3522863) (lf 882808887232200764) (lf 2483200005)) (node (lf 1319063) (lf 9297996768450533867548) (lf 1319063) (lf 1319063)) (node (lf 118211393151111) (lf 127550328922148) (lf 118211393151111) (lf 118211393151111)) (node (lf 136905372803273) (lf 107761535320076) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13624500363) (lf 3539291) (lf 13624500363) (lf 13624500363)) (node (lf 7181033515) (lf 981894675969933364) (lf 7181033515) (lf 7181033515)) (node (lf 13758931085) (lf 13288333382) (lf 13758931085) (lf 13758931085)) (node (lf 16846315699) (lf 9002893894868871446548) (lf 16846315699) (lf 16846315699))) (node (node (lf 1812111379) (lf 13087408144) (lf 1812111379) (lf 1812111379)) (node (lf 29140480991253) (lf 131956428636256) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426781003847) (lf 8559955857719852957704) (lf 65426781003847) (lf 65426781003847)) (node (lf 16846315707) (lf 1098987168514752548) (lf 16846315707) (lf 16846315707))) (node (node (lf 101715094462613) (lf 117657408552976) (lf 101715094462613) (lf 101715094462613)) (node (lf 9224227824150620029098) (lf 1044940126038065160) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 942183) (lf 6567707499954620760076) (lf 942183) (lf 942183)) (node (lf 3195139) (lf 9003056036550084984874) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617434119) (lf 3506491) (lf 1044938474623041596) (lf 2617434119)) (node (lf 6509830173) (lf 7600977378459460927516) (lf 6509830173) (lf 6509830173)) (node (lf 128106595147973) (lf 14966669354) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584194667) (lf 1044912086343974924) (lf 7584194667) (lf 7584194667))) (node (node (lf 112710479093893) (lf 3260771) (lf 112710479093893) (lf 112710479093893)) (node (lf 7315218445) (lf 119858981978166) (lf 7315218445) (lf 7315218445)) (node (lf 13893214409) (lf 14966997074) (lf 13893214409) (lf 13893214409)) (node (lf 16980549861) (lf 846767993437601828) (lf 16980549861) (lf 16980549861))) (node (node (lf 29139004497941) (lf 13087719478) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772698647) (lf 9150666034429723279432) (lf 31339772698647) (lf 31339772698647)) (node (lf 51133398278219) (lf 6789167505832317108232) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067245757) (lf 6936741474914936373286) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10537361555) (lf 85772107743256) (lf 10537361555) (lf 10537361555)) (node (lf 12685099164) (lf 9395757068) (lf 12685099164) (lf 12685099164)) (node (lf 8929278100447367282850) (lf 909804095509135372) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260685) (lf 8560172053591711318066) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 90119) (lf 3473693) (lf 846777891189915704) (lf 90119)) (node (lf 85837127663781805736280076) (lf 8265060162915189489688) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1613893) (lf 14966489108) (lf 1613893) (lf 1613893)) (node (lf 16040927463) (lf 8560054939110678544396) (lf 16040927463) (lf 16040927463))) (node (node (lf 9740205143287027277830) (lf 3195211) (lf 127556637229126) (lf 9740205143287027277830)) (node (lf 10773348927598900822020) (lf 9298275991627431346204) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 129207314784459) (lf 14966784056) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040911023) (lf 747678909252026388) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892706443) (lf 3178869) (lf 13892706443) (lf 13892706443)) (node (lf 16040452239) (lf 113263120072776) (lf 16040452239) (lf 16040452239)) (node (lf 1008919579920498832) (lf 127556167467100) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 2039929) (lf 1044932977064558628) (lf 2039929) (lf 2039929))) (node (node (lf 3691192343) (lf 16107724912) (lf 3691192343) (lf 3691192343)) (node (lf 1515577) (lf 8855446074954330406990) (lf 1515577) (lf 1515577)) (node (lf 68725718605853) (lf 828737104401334280) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105567) (lf 6936777505910978658346) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1597579) (lf 3309863) (lf 115461069619256) (lf 1597579)) (node (lf 270363) (lf 7379481341585722294300) (lf 270363) (lf 270363)) (node (lf 98531217821735768226848834) (lf 108864469516324) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13282160193960349040712) (lf 828739304498331660) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 2885787659) (lf 3227987) (lf 15570141288) (lf 2885787659)) (node (lf 1368201) (lf 12214255668) (lf 1368201) (lf 1368201)) (node (lf 59928551710733) (lf 1004418178778546244) (lf 59928551710733) (lf 59928551710733)) (node (lf 7852679219) (lf 7231970434992514236436) (lf 7852679219) (lf 7852679219))) (node (node (lf 1187983) (lf 3473789) (lf 1187983) (lf 1187983)) (node (lf 837769598262853778) (lf 123159127523406) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8929206034056095482002) (lf 76974940848136) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1121531563521933496) (lf 1098981670956531748) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 7896026202252887867526) (lf 7379400270195359711248) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 94905178124558541550665754) (lf 666607518017028104) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827031) (lf 909801898767892488) (lf 1827031) (lf 1827031)) (node (lf 8658034801) (lf 107763548586026) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 10000343173) (lf 3506485) (lf 108864268189756) (lf 10000343173)) (node (lf 1269911) (lf 117658213859356) (lf 1269911) (lf 1269911)) (node (lf 7896134315035445444742) (lf 860280998456541222) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9150666052579048063176) (lf 108861046964236) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1140957195) (lf 3293533) (lf 1140957195) (lf 1140957195)) (node (lf 129204361715851) (lf 1008918473160097844) (lf 129204361715851) (lf 129204361715851)) (node (lf 43435743043599) (lf 945866978798223434) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727597867061) (lf 111060607123476) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10134659219) (lf 10939990040) (lf 10134659219) (lf 10134659219)) (node (lf 33538930286613) (lf 138554572243056) (lf 33538930286613) (lf 33538930286613)) (node (lf 12618104422856248672278) (lf 801715503818375176) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9298289549712696230074) (lf 14093533220) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 101715094446217) (lf 136349106503696) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548349) (lf 76972189581324) (lf 1548349) (lf 1548349)) (node (lf 1925349) (lf 7305577262904345001996) (lf 1925349) (lf 1925349)) (node (lf 3293443) (lf 101167015591986) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208302727) (lf 3178821) (lf 1098981670956924988) (lf 11208302727)) (node (lf 10805813401) (lf 8855355975473992138780) (lf 10805813401) (lf 10805813401)) (node (lf 128106595147913) (lf 105014769844266) (lf 128106595147913) (lf 128106595147913)) (node (lf 7584194637) (lf 9003056020057410568204) (lf 7584194637) (lf 7584194637))) (node (node (lf 918820095555379338) (lf 3211625) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 7315365901) (lf 138550679928886) (lf 7315365901) (lf 7315365901)) (node (lf 15101190345) (lf 122609640243282) (lf 15101190345) (lf 15101190345)) (node (lf 8121147479) (lf 91266713174052) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182728842672787832836) (lf 13422362659) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 93696104730989123407855638) (lf 8265069198701746569292) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 67626072694859) (lf 93467615510536) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153060609606975676) (lf 7231952430489609371686) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12550627475) (lf 1080947480969248792) (lf 12550627475) (lf 12550627475)) (node (lf 16912982172) (lf 76972190040076) (lf 16912982172) (lf 16912982172)) (node (lf 7047258181) (lf 1044912086343516172) (lf 7047258181) (lf 7047258181)) (node (lf 3440913) (lf 891810588928819250) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408159) (lf 7453367412465659838520) (lf 77978150488493595035746308)) (node (lf 103914386186389) (lf 7896134288639582126104) (lf 103914386186389) (lf 103914386186389)) (node (lf 11953940559313576148996) (lf 122605479493652) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040911047) (lf 97865930522636) (lf 16040911047) (lf 16040911047))) (node (node (lf 10268778631) (lf 3342667) (lf 1098987168514932806) (lf 10268778631)) (node (lf 10847144907794593103878) (lf 112161863598126) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 129207314768011) (lf 882808887433527356) (lf 129207314768011) (lf 129207314768011)) (node (lf 62129856946281) (lf 6789203541226405904404) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7600842263877932630150) (lf 3408249) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1433745) (lf 131954818023496) (lf 1433745) (lf 1433745)) (node (lf 1080987069563076752) (lf 1099005865245966440) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 13872528070710259515448) (lf 882806686598234148) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 3691175943) (lf 16913031292) (lf 3691175943) (lf 3691175943)) (node (lf 66524279119897) (lf 8855446079352376918102) (lf 66524279119897) (lf 66524279119897)) (node (lf 68725718491165) (lf 7231970428395444469768) (lf 68725718491165) (lf 68725718491165)) (node (lf 2056415) (lf 7231952432688632627242) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1089541) (lf 3391789) (lf 134152767569976) (lf 1089541)) (node (lf 778273) (lf 918820090991247388) (lf 778273) (lf 778273)) (node (lf 98531217821735768159698950) (lf 122609640030244) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136905372803303) (lf 7748479264659274694668) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9597722763) (lf 3359063) (lf 1099005860212703324) (lf 9597722763)) (node (lf 1515657) (lf 13690830900) (lf 1515657) (lf 1515657)) (node (lf 59929625468941) (lf 107758515617860) (lf 59929625468941) (lf 59929625468941)) (node (lf 7718199347) (lf 846758101054357524) (lf 7718199347) (lf 7718199347))) (node (node (lf 10805715085) (lf 3383707) (lf 10805715085) (lf 10805715085)) (node (lf 8929061901273685835922) (lf 123159664394326) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16443285653) (lf 9002641686692668473352) (lf 16443285653) (lf 16443285653)) (node (lf 8389615707) (lf 107758314094628) (lf 8389615707) (lf 8389615707))) (node (node (lf 31337759285257) (lf 95667175669776) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001394393267) (lf 882780300131205128) (lf 138001394393267) (lf 138001394393267)) (node (lf 1585320401457348640) (lf 134149546344456) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 17249050865) (lf 891806191956049962) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13221666949) (lf 3473719) (lf 8560199080687033729084) (lf 13221666949)) (node (lf 1237135) (lf 136349911810076) (lf 1237135) (lf 1237135)) (node (lf 1646665) (lf 105014501408806) (lf 1646665) (lf 1646665)) (node (lf 8255266891) (lf 111060070252556) (lf 8255266891) (lf 8255266891))) (node (node (lf 5167521805) (lf 3440993) (lf 5167521805) (lf 5167521805)) (node (lf 1053937981793255562) (lf 1135026961187029044) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12322920488879339913230) (lf 14966931530) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13724936101522781798452) (lf 127553281785876) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 12013723795) (lf 13087506460) (lf 12013723795) (lf 12013723795)) (node (lf 64325255864341) (lf 8855355999663247949896) (lf 64325255864341) (lf 64325255864341)) (node (lf 118211661586583) (lf 891787497707962376) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329235005) (lf 884772) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 828746454143238280) (lf 8043699229632225706000) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4094124061) (lf 1004396184787566604) (lf 4094124061) (lf 4094124061)) (node (lf 1925351) (lf 666609717912698892) (lf 1925351) (lf 1925351)) (node (lf 3178761) (lf 7231970451485188653106) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208417415) (lf 3293509) (lf 909834883042984004) (lf 11208417415)) (node (lf 15100813465) (lf 8043708243428550230044) (lf 15100813465) (lf 15100813465)) (node (lf 1044945627757707400) (lf 1004410480989077554) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584211051) (lf 801722100888141844) (lf 7584211051) (lf 7584211051))) (node (node (lf 1140973579) (lf 3342697) (lf 1140973579) (lf 1140973579)) (node (lf 1351139265865875468) (lf 8265123229802647207990) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 15101190289) (lf 778332) (lf 15101190289) (lf 15101190289)) (node (lf 7986798647) (lf 882798990016725028) (lf 7986798647) (lf 7986798647))) (node (node (lf 10182836931263069331460) (lf 13690830883) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 135802102669491) (lf 8265123241897275113548) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825608357357895706) (lf 7231925392399170682888) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056891) (lf 103365233573926) (lf 1056891) (lf 1056891))) (node (node (lf 14698373275) (lf 109961363914776) (lf 14698373275) (lf 14698373275)) (node (lf 516143) (lf 122604942622732) (lf 516143) (lf 516143)) (node (lf 7315693605) (lf 6789149493632830849036) (lf 7315693605) (lf 7315693605)) (node (lf 3178773) (lf 115460666966066) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1335429) (lf 3522847) (lf 8560172056890246201400) (lf 1335429)) (node (lf 103914654638221) (lf 8265123213309972791320) (lf 103914654638221) (lf 103914654638221)) (node (lf 15369576645) (lf 93464864047140) (lf 15369576645) (lf 15369576645)) (node (lf 15503777959) (lf 6936804511016068513804) (lf 15503777959) (lf 15503777959))) (node (node (lf 110511187370117) (lf 3359055) (lf 13556875338) (lf 110511187370117)) (node (lf 15503581351) (lf 123156980039726) (lf 15503581351) (lf 15503581351)) (node (lf 8634058123378647646346) (lf 12617244732) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1657395039200723052) (lf 8560090972305744085012) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1224988445433233416) (lf 3506553) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1466419) (lf 117661435084876) (lf 1466419) (lf 1466419)) (node (lf 12470404365078690807826) (lf 630578717038575624) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 136905775554793) (lf 101162317971492) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10268893319) (lf 981896874993221667) (lf 10268893319) (lf 10268893319)) (node (lf 136901614297241) (lf 9298167939321234718810) (lf 136901614297241) (lf 136901614297241)) (node (lf 12839492374438441746460) (lf 8560136001704948105224) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 2023615) (lf 9002839863767970807850) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4630585349) (lf 3359023) (lf 1098979471933669432) (lf 4630585349)) (node (lf 516119) (lf 7527091322972686172188) (lf 516119) (lf 516119)) (node (lf 127008023060679) (lf 12818546724) (lf 127008023060679) (lf 127008023060679)) (node (lf 136905372803301) (lf 846753703007846412) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11476787339) (lf 3359067) (lf 11476787339) (lf 11476787339)) (node (lf 127555698213000) (lf 15033172020) (lf 127555698213000) (lf 127555698213000)) (node (lf 12249124504285601103884) (lf 122608700719172) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16443662515) (lf 107762072190996) (lf 16443662515) (lf 16443662515))) (node (node (lf 1187977) (lf 3506559) (lf 1187977) (lf 1187977)) (node (lf 64325255864371) (lf 123159932829786) (lf 64325255864371) (lf 64325255864371)) (node (lf 134154513055892) (lf 6789068426640514777096) (lf 134154513055892) (lf 134154513055892)) (node (lf 16980599019) (lf 13288128548) (lf 16980599019) (lf 16980599019))) (node (node (lf 10330428896601853558792) (lf 102264245534736) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 102816351084699) (lf 12818907144) (lf 102816351084699) (lf 102816351084699)) (node (lf 140752589668512) (lf 1098953083654602760) (lf 140752589668512) (lf 140752589668512)) (node (lf 17248952545) (lf 11409391658) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1543577607) (lf 3359035) (lf 12617220156) (lf 1543577607)) (node (lf 8191210140627507527822) (lf 8043681221830785957916) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 57729259970569) (lf 909832139498405930) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846250187) (lf 9395994636) (lf 16846250187) (lf 16846250187))) (node (node (lf 112709673787531) (lf 3539297) (lf 112709673787531) (lf 112709673787531)) (node (lf 2885984269) (lf 109963377180726) (lf 2885984269) (lf 2885984269)) (node (lf 16040714439) (lf 111057922941002) (lf 16040714439) (lf 16040714439)) (node (lf 16980549875) (lf 1044916484659019796) (lf 16980549875) (lf 16980549875))) (node (node (lf 14161436819) (lf 426019) (lf 14161436819) (lf 14161436819)) (node (lf 64324987297813) (lf 9298140907827865796680) (lf 64324987297813) (lf 64324987297813)) (node (lf 999917328870719638) (lf 74774038741000) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 114852675792889672658288700) (lf 134148203970596) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3959660571) (lf 9298140877041540218896) (lf 3959660571) (lf 3959660571)) (node (lf 8389107765) (lf 891817738975625228) (lf 8389107765) (lf 8389107765)) (node (lf 1925315) (lf 828739301008506892) (lf 1925315) (lf 1925315)) (node (lf 3293449) (lf 846774593728774194) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1122313) (lf 3227975) (lf 13154222148) (lf 1122313)) (node (lf 303139) (lf 8265105201110486532124) (lf 303139) (lf 303139)) (node (lf 58829979639883) (lf 11946156082) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449731119) (lf 891794094777729044) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301723147) (lf 3285391) (lf 5301723147) (lf 5301723147)) (node (lf 11142328850567594852366) (lf 113262180548666) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 13758963857) (lf 15571083368) (lf 13758963857) (lf 13758963857)) (node (lf 16712130775) (lf 93464662720548) (lf 16712130775) (lf 16712130775))) (node (node (lf 86321931657349) (lf 13825761358) (lf 86321931657349) (lf 86321931657349)) (node (lf 135801968418983) (lf 9150593979034708475980) (lf 135801968418983) (lf 135801968418983)) (node (lf 1126021967331868826) (lf 801715506637062152) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1007735) (lf 7305793449980110340134) (lf 1007735) (lf 1007735))) (node (node (lf 51129505521685) (lf 119856968712216) (lf 51129505521685) (lf 51129505521685)) (node (lf 565315) (lf 122605478903828) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 747674511205515276) (lf 16443580645) (lf 16443580645)) (node (lf 3326229) (lf 134152364916786) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 155653) (lf 3375389) (lf 9003056040948131495986) (lf 155653)) (node (lf 85835946946058649289785356) (lf 7527172385566955733016) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1630403) (lf 1004418175557320724) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 7305676342096147333132) (lf 7047274567) (lf 7047274567))) (node (node (lf 9739988966106397196292) (lf 3424585) (lf 9003056050843736145988) (lf 9739988966106397196292)) (node (lf 1400995) (lf 9298140883638609985564) (lf 1400995) (lf 1400995)) (node (lf 99740291233317385788735498) (lf 909828286174543928) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943823) (lf 81371108507668) (lf 16040943823) (lf 16040943823))) (node (node (lf 11745239183) (lf 3482023) (lf 11745239183) (lf 11745239183)) (node (lf 16040452267) (lf 9298140900131284402234) (lf 16040452267) (lf 16040452267)) (node (lf 16174882961) (lf 16376127604) (lf 16174882961) (lf 16174882961)) (node (lf 16577781943) (lf 882803388063301668) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237015) (lf 15033720928) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 8265105228598277226574) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555816989) (lf 7231952413996934955016) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105595) (lf 11140956198) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1597575) (lf 3326245) (lf 111063023042616) (lf 1597575)) (node (lf 846764701413228684) (lf 9298239960631389061144) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1630279) (lf 107764957872164) (lf 1630279) (lf 1630279)) (node (lf 66528037642341) (lf 101164465455116) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13490135177) (lf 3539279) (lf 15570108508) (lf 13490135177)) (node (lf 127005875364007) (lf 9298140893534214635566) (lf 127005875364007) (lf 127005875364007)) (node (lf 42336231399437) (lf 891820491177246788) (lf 42336231399437) (lf 42336231399437)) (node (lf 2105585) (lf 8560117993903508357140) (lf 2105585) (lf 2105585))) (node (node (lf 9731956877) (lf 3391869) (lf 9731956877) (lf 9731956877)) (node (lf 92487031319405306755432466) (lf 138552156323916) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14430134419) (lf 7305541231908302716936) (lf 14430134419) (lf 14430134419)) (node (lf 1153058410315284712) (lf 103360267517988) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12282159239) (lf 83572547584016) (lf 12282159239) (lf 12282159239)) (node (lf 67623924949035) (lf 1826879) (lf 67623924949035) (lf 67623924949035)) (node (lf 778319) (lf 882780301003620360) (lf 778319) (lf 778319)) (node (lf 8658067577) (lf 8560136020396645777450) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4630683653) (lf 3162419) (lf 8560172059089269456956) (lf 4630683653)) (node (lf 1319055) (lf 109961632350236) (lf 1319055) (lf 1319055)) (node (lf 127007486173319) (lf 12818677796) (lf 127007486173319) (lf 127007486173319)) (node (lf 16712081641) (lf 882782498953134092) (lf 16712081641) (lf 16712081641))) (node (node (lf 7453250302387237781643) (lf 3178845) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 90068884532267569981440010) (lf 1008916274136809524) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 112713499443340) (lf 14966898758) (lf 112713499443340) (lf 112713499443340)) (node (lf 16309182643) (lf 108861583835156) (lf 16309182643) (lf 16309182643))) (node (node (lf 3422724115) (lf 900809545336029200) (lf 3422724115) (lf 3422724115)) (node (lf 64324987412517) (lf 136354475212896) (lf 64324987412517) (lf 64324987412517)) (node (lf 47834326425623) (lf 666607518889443336) (lf 47834326425623) (lf 47834326425623)) (node (lf 16846250203) (lf 13556596772) (lf 16846250203) (lf 16846250203))) (node (node (lf 101715094462601) (lf 119856431841296) (lf 101715094462601) (lf 101715094462601)) (node (lf 9224227824150620029082) (lf 105012488142856) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 942187) (lf 6789068428839538032652) (lf 942187) (lf 942187)) (node (lf 3219847) (lf 1098971775352274986) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4765048839) (lf 3522875) (lf 103361341521980) (lf 4765048839)) (node (lf 2214797329) (lf 7896125283639350624284) (lf 2214797329) (lf 2214797329)) (node (lf 110514274869385) (lf 105014769713194) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584194661) (lf 76973062455308) (lf 7584194661) (lf 7584194661))) (node (node (lf 702640716170477700) (lf 3309923) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 4093943821) (lf 123157516910646) (lf 4093943821) (lf 4093943821)) (node (lf 15101190349) (lf 115455097012306) (lf 15101190349) (lf 15101190349)) (node (lf 1135043461982863588) (lf 882796790993436708) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 29138736029701) (lf 12483584058) (lf 29138736029701) (lf 29138736029701)) (node (lf 30239992635415) (lf 9298239987019668127816) (lf 30239992635415) (lf 30239992635415)) (node (lf 67626206978131) (lf 6936741458422261956616) (lf 67626206978131) (lf 67626206978131)) (node (lf 141304224719037) (lf 765703203366191142) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10537361547) (lf 7526974227183351070744) (lf 10537361547) (lf 10537361547)) (node (lf 16912982202) (lf 12818939916) (lf 16912982202) (lf 16912982202)) (node (lf 1876069) (lf 945832893064970252) (lf 1876069) (lf 1876069)) (node (lf 3293453) (lf 882803390747803698) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 155655) (lf 3490077) (lf 846777892263657528) (lf 155655)) (node (lf 85837127663780156267462668) (lf 8855355973274968883224) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11953940561512800755778) (lf 81370236551188) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16577798375) (lf 9002776796880513089548) (lf 16577798375) (lf 16577798375))) (node (node (lf 9740205143287027277828) (lf 3244363) (lf 13288439878) (lf 9740205143287027277828)) (node (lf 1368103) (lf 11677368366) (lf 1368103) (lf 1368103)) (node (lf 120410282221707) (lf 1044940129259290680) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040714415) (lf 93468420816916) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745222791) (lf 3277173) (lf 11745222791) (lf 11745222791)) (node (lf 96218744414351) (lf 117661166649416) (lf 96218744414351) (lf 96218744414351)) (node (lf 1080977173958426768) (lf 7248535644) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 66528306077753) (lf 97863783039012) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5838675991) (lf 16644333688) (lf 5838675991) (lf 5838675991)) (node (lf 31339772813337) (lf 9150593980134220103758) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725987057741) (lf 8560117987306438590472) (lf 68725987057741) (lf 68725987057741)) (node (lf 2105535) (lf 97867943788586) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1335443) (lf 3326247) (lf 12348784696) (lf 1335443)) (node (lf 270359) (lf 7600842270470639566876) (lf 270359) (lf 270359)) (node (lf 98530627489893313900199942) (lf 111063492804644) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282196222757368004680) (lf 9002839847275296391180) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 5033271307) (lf 3277139) (lf 134155988795496) (lf 5033271307)) (node (lf 1908903) (lf 1080963973643681844) (lf 1908903) (lf 1908903)) (node (lf 59929625468997) (lf 13154902084) (lf 59929625468997) (lf 59929625468997)) (node (lf 7986896947) (lf 103364025614356) (lf 7986896947) (lf 7986896947))) (node (node (lf 88520417976457) (lf 3506557) (lf 88520417976457) (lf 88520417976457)) (node (lf 1089973376620322978) (lf 131955220676686) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 16443400389) (lf 630578720796672008) (lf 16443400389) (lf 16443400389)) (node (lf 1153058410315186360) (lf 891820483057057828) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1253401) (lf 8043483056850111528976) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550600218) (lf 105012487553032) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827023) (lf 9127559176) (lf 1827023) (lf 1827023)) (node (lf 8658034785) (lf 8560172049193664806954) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13221568645) (lf 3359031) (lf 891816086486958140) (lf 13221568645)) (node (lf 1269903) (lf 119857237147676) (lf 1269903) (lf 1269903)) (node (lf 8486430125394151096454) (lf 846767993639108646) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925227) (lf 891789698207891468) (lf 1925227) (lf 1925227))) (node (node (lf 42333143932939) (lf 3318163) (lf 42333143932939) (lf 42333143932939)) (node (lf 129205167022219) (lf 1080976068271767604) (lf 129205167022219) (lf 129205167022219)) (node (lf 12322920488879339946054) (lf 13556596799) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 13724936103172250681444) (lf 909808494763917332) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10403094675) (lf 13087473688) (lf 10403094675) (lf 10403094675)) (node (lf 64325524332597) (lf 138555109113976) (lf 64325524332597) (lf 64325524332597)) (node (lf 12618104422856248573974) (lf 828737101985251336) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2072701) (lf 115455969345572) (lf 2072701) (lf 2072701))) (node (node (lf 6789122479188201341064) (lf 138548129792016) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4094124085) (lf 122604942032908) (lf 4094124085) (lf 4094124085)) (node (lf 1990885) (lf 81373255860236) (lf 1990885) (lf 1990885)) (node (lf 3318163) (lf 8560118010396182773810) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355786375) (lf 3195205) (lf 108864805060676) (lf 13355786375)) (node (lf 10805813393) (lf 9150503880653881835548) (lf 10805813393) (lf 10805813393)) (node (lf 15638012101) (lf 122606955888682) (lf 15638012101) (lf 15638012101)) (node (lf 8389501005) (lf 1098955282677858316) (lf 8389501005) (lf 8389501005))) (node (node (lf 918820095354028164) (lf 3228009) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1351112876378849292) (lf 8043699250522946633782) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 16174932169) (lf 1099000918718709842) (lf 16174932169) (lf 16174932169)) (node (lf 8121147447) (lf 1098969576328445988) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182836931263069331474) (lf 13423108168) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 93696104730989123407757334) (lf 8043744298613848326220) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 50033349713947) (lf 8560054936911655288840) (lf 50033349713947) (lf 50033349713947)) (node (lf 140754468946108) (lf 101166210285606) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 14698111123) (lf 1134990677303001112) (lf 14698111123) (lf 14698111123)) (node (lf 1564735) (lf 1044940126306500620) (lf 1564735) (lf 1564735)) (node (lf 7047258149) (lf 76973061996556) (lf 7047258149) (lf 7047258149)) (node (lf 3457297) (lf 8560181060790966075442) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1106053) (lf 3440927) (lf 7748515317645549535288) (lf 1106053)) (node (lf 103914386186381) (lf 8043708241229526974488) (lf 103914386186381) (lf 103914386186381)) (node (lf 11953940561512599404548) (lf 1099000914557960212) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040911015) (lf 801717705660317708) (lf 16040911015) (lf 16040911015))) (node (node (lf 110511187370119) (lf 3375437) (lf 1044943972449714246) (lf 110511187370119)) (node (lf 10847144912192639614982) (lf 113261375242286) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8634058124478226456770) (lf 1004410481660166204) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 70926084186217) (lf 7231925398996240449556) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1187857) (lf 3424633) (lf 1187857) (lf 1187857)) (node (lf 1974447) (lf 136352864600136) (lf 1974447) (lf 1974447)) (node (lf 1728595) (lf 134153237332076) (lf 1728595) (lf 1728595)) (node (lf 13872496543863466164280) (lf 891813885987192868) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5838659591) (lf 927851485340483656) (lf 5838659591) (lf 5838659591)) (node (lf 1405189058262908952) (lf 9150593984532266614870) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 12839492374438441861196) (lf 7305757404690416893960) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 2056383) (lf 101166478721066) (lf 2056383) (lf 2056383)))) (node (node (node (lf 872488965) (lf 3457325) (lf 101162318266424) (lf 872488965)) (node (lf 221207) (lf 981870486713958428) (lf 221207) (lf 221207)) (node (lf 118211393167559) (lf 1564708) (lf 118211393167559) (lf 118211393167559)) (node (lf 136904835915977) (lf 103363488743436) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10403029131) (lf 3424599) (lf 1099005860212736104) (lf 10403029131)) (node (lf 1908921) (lf 13825065012) (lf 1908921) (lf 1908921)) (node (lf 12249052438445024641036) (lf 1044942878508122180) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16577896691) (lf 9002857866071852417044) (lf 16577896691) (lf 16577896691))) (node (node (lf 10805715085) (lf 3408255) (lf 10805715085) (lf 10805715085)) (node (lf 33538930286643) (lf 131955757547606) (lf 33538930286643) (lf 33538930286643)) (node (lf 16376283332) (lf 666607514057605128) (lf 16376283332) (lf 16376283332)) (node (lf 8389615675) (lf 1044942872669356068) (lf 8389615675) (lf 8389615675))) (node (node (lf 31338296188937) (lf 9664102416) (lf 31338296188937) (lf 31338296188937)) (node (lf 103916399583387) (lf 891817738707189768) (lf 103916399583387) (lf 103916399583387)) (node (lf 12987084341976450695200) (lf 74774039199752) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249050849) (lf 909820590465564714) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 882786900221427845) (lf 3506487) (lf 909830486070214716) (lf 882786900221427845)) (node (lf 1564823) (lf 138548935098396) (lf 1564823) (lf 1564823)) (node (lf 57729259987013) (lf 860285396771553322) (lf 57729259987013) (lf 57729259987013)) (node (lf 7181262891) (lf 909804096717406220) (lf 7181262891) (lf 7181262891))) (node (node (lf 5167620109) (lf 3473761) (lf 5167620109) (lf 5167620109)) (node (lf 1053944578863022218) (lf 1080987063388209204) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 13893198023) (lf 111057050501194) (lf 13893198023) (lf 13893198023)) (node (lf 13724936103172250566708) (lf 9932996628) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 14161207443) (lf 1008895937198424092) (lf 14161207443) (lf 14161207443)) (node (lf 33538661720085) (lf 9298077857433082495048) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804116164759) (lf 9127100424) (lf 135804116164759) (lf 135804116164759)) (node (lf 68726792364093) (lf 16375513124) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 828750302635278472) (lf 8265060158517142978576) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8389107771) (lf 860285394758287372) (lf 8389107771) (lf 8389107771)) (node (lf 1990887) (lf 747674506507878412) (lf 1990887) (lf 1990887)) (node (lf 3211529) (lf 103366038880306) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355901063) (lf 3342661) (lf 909834884116725828) (lf 13355901063)) (node (lf 15100813457) (lf 8265069172313467502620) (lf 15100813457) (lf 15100813457)) (node (lf 1663051) (lf 945860937054306354) (lf 1663051) (lf 1663051)) (node (lf 7584211047) (lf 828743699055018004) (lf 7584211047) (lf 7584211047))) (node (node (lf 1140973575) (lf 3178861) (lf 1140973575) (lf 1140973575)) (node (lf 1433647) (lf 9150593966940080570422) (lf 1433647) (lf 1433647)) (node (lf 16174932113) (lf 1826908) (lf 16174932113) (lf 16174932113)) (node (lf 7986667575) (lf 891806189405683748) (lf 7986667575) (lf 7986667575))) (node (node (lf 86321931657363) (lf 13691543628) (lf 86321931657363) (lf 86321931657363)) (node (lf 135802102669479) (lf 8855419052257054507084) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003407855819) (lf 7305712368694143107080) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056887) (lf 846767995585265702) (lf 1056887) (lf 1056887))) (node (node (lf 8043618171440365453450) (lf 112160387203096) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564859) (lf 1099000914021089292) (lf 1564859) (lf 1564859)) (node (lf 7852564549) (lf 6936723446222775697420) (lf 7852564549) (lf 7852564549)) (node (lf 3195157) (lf 11946131506) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1597573) (lf 3178789) (lf 882806689282687032) (lf 1597573)) (node (lf 103914386137229) (lf 9150566928849641881624) (lf 103914386137229) (lf 103914386137229)) (node (lf 13490495621) (lf 122606955348004) (lf 13490495621) (lf 13490495621)) (node (lf 9076870068535266164902) (lf 7231952416195958210572) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13490004101) (lf 3408207) (lf 111057922916426) (lf 13490004101)) (node (lf 12282290311) (lf 131953073193006) (lf 12282290311) (lf 12282290311)) (node (lf 8634058124478159274122) (lf 14966816828) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1657395039200723048) (lf 801722104780570644) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1224996691971784716) (lf 3539321) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 32439284441139) (lf 119860458373196) (lf 32439284441139) (lf 32439284441139)) (node (lf 12470512451469747699730) (lf 6272523563778688778248) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 136905775554745) (lf 1098979471933243428) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12282175639) (lf 1008918477656555596) (lf 12282175639) (lf 12282175639)) (node (lf 16711622809) (lf 9298240000213807661152) (lf 16711622809) (lf 16711622809)) (node (lf 1826911) (lf 846751503984590856) (lf 1826911) (lf 1826911)) (node (lf 1958111) (lf 7231970447087142141994) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1409392645) (lf 3408175) (lf 7305793462074738245692) (lf 1409392645)) (node (lf 778255) (lf 8043600157037493141532) (lf 778255) (lf 778255)) (node (lf 118210990497927) (lf 6376095780) (lf 118210990497927) (lf 118210990497927)) (node (lf 136904835899593) (lf 9002857861673805905932) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13624270987) (lf 3391835) (lf 13624270987) (lf 13624270987)) (node (lf 1400875) (lf 16107044916) (lf 1400875) (lf 1400875)) (node (lf 13758980293) (lf 1099000917779185732) (lf 13758980293) (lf 13758980293)) (node (lf 16577880275) (lf 882786896999645204) (lf 16577880275) (lf 16577880275))) (node (node (lf 1319057) (lf 3539327) (lf 1319057) (lf 1319057)) (node (lf 33538661834789) (lf 131956025983066) (lf 33538661834789) (lf 33538661834789)) (node (lf 134154513055892) (lf 7231790284410349322248) (lf 134154513055892) (lf 134154513055892)) (node (lf 16980599003) (lf 108857825738788) (lf 16980599003) (lf 16980599003))) (node (node (lf 10330428900450345598984) (lf 109960827043856) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 138001260109995) (lf 9127583752) (lf 138001260109995) (lf 138001260109995)) (node (lf 843877) (lf 666609713080860684) (lf 843877) (lf 843877)) (node (lf 1157563659344281824) (lf 1044928579018391594) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 2617319431) (lf 3391803) (lf 127555966140476) (lf 2617319431)) (node (lf 1318945) (lf 8265042150715703230492) (lf 1318945) (lf 1318945)) (node (lf 1477237857281687620) (lf 11409023018) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 16846250155) (lf 127552744914956) (lf 16846250155) (lf 16846250155))) (node (node (lf 112710479093899) (lf 3162467) (lf 112710479093899) (lf 112710479093899)) (node (lf 7315218469) (lf 112162400469046) (lf 7315218469) (lf 7315218469)) (node (lf 13893165199) (lf 122609103372362) (lf 13893165199) (lf 13893165199)) (node (lf 139104933028069) (lf 9003056024455457079316) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 7748434236364146507923) (lf 1335348) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025198314593337380) (lf 8855446071655795523656) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108007568553951382) (lf 1098953083654012936) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 114852675792889672121417788) (lf 127550597431332) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6107144219) (lf 9298167898639304491024) (lf 6107144219) (lf 6107144219)) (node (lf 68723570810909) (lf 909832137485139980) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925283) (lf 846753699786424332) (lf 1925283) (lf 1925283)) (node (lf 3326217) (lf 9002857882564526833714) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13745036271623) (lf 3260743) (lf 134153572876356) (lf 13745036271623)) (node (lf 319523) (lf 8855401011470265925660) (lf 319523) (lf 319523)) (node (lf 99740291233317385855918146) (lf 14966734898) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16175194347) (lf 909808493555646484) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301723143) (lf 3375473) (lf 5301723143) (lf 5301723143)) (node (lf 11142328850567594819598) (lf 123157785346106) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16175079629) (lf 884799) (lf 16175079629) (lf 16175079629)) (node (lf 16712130743) (lf 1044928579017981988) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537345173) (lf 13826023502) (lf 10537345173) (lf 10537345173)) (node (lf 135801968418967) (lf 9298167931624653324364) (lf 135801968418967) (lf 135801968418967)) (node (lf 1126021967331803290) (lf 8560090965708674318344) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1007727) (lf 107763280150566) (lf 1007727) (lf 1007727))) (node (node (lf 33537050976269) (lf 123155503644696) (lf 33537050976269) (lf 33537050976269)) (node (lf 581699) (lf 860280997248581652) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 6567806579146423091212) (lf 15638241477) (lf 15638241477)) (node (lf 3424537) (lf 1044932977064902706) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 286725) (lf 3391773) (lf 7231970454783723536440) (lf 286725)) (node (lf 85837127537679366701088780) (lf 9298059816646293913624) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1663171) (lf 12819005460) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 93467883945996) (lf 7047274535) (lf 7047274535))) (node (node (lf 9740205138888510980100) (lf 3457353) (lf 909835983628353606) (lf 9740205138888510980100)) (node (lf 1466531) (lf 9150593952646429409308) (lf 1466531) (lf 1466531)) (node (lf 120410416455883) (lf 12819300408) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943791) (lf 1098959680723779604) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892722831) (lf 3506545) (lf 13892722831) (lf 13892722831)) (node (lf 11745419407) (lf 9298167921729048674362) (lf 11745419407) (lf 11745419407)) (node (lf 16175079569) (lf 16375513183) (lf 16175079569) (lf 16175079569)) (node (lf 16577650871) (lf 11945787428) (lf 16577650871) (lf 16577650871))) (node (node (lf 1677910035) (lf 15033983072) (lf 1677910035) (lf 1677910035)) (node (lf 9076653869361651826838) (lf 8265123242996786741326) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718605901) (lf 7305739390291907379208) (lf 68725718605901) (lf 68725718605901)) (node (lf 2105591) (lf 1098969576329019430) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1204363) (lf 3162407) (lf 909828285973217336) (lf 1204363)) (node (lf 846763051944411276) (lf 9298275989428408090648) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 47834058006599) (lf 107758515421220) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642313) (lf 828739303424589836) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7379382255801213173892) (lf 3162451) (lf 884828) (lf 7379382255801213173892)) (node (lf 8486322024707295297670) (lf 8855446057362144362542) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59929625469003) (lf 909834883244310596) (lf 59929625469003) (lf 59929625469003)) (node (lf 1990771) (lf 828743702544842772) (lf 1990771) (lf 1990771))) (node (node (lf 9731956877) (lf 3416479) (lf 9731956877) (lf 9731956877)) (node (lf 102816619585683) (lf 117661569302606) (lf 102816619585683) (lf 102816619585683)) (node (lf 16309248211) (lf 7453115184498247565320) (lf 16309248211) (lf 16309248211)) (node (lf 9445854497302812360888) (lf 1044938474622779428) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14429642887) (lf 702640710196887568) (lf 14429642887) (lf 14429642887)) (node (lf 94902964506261946789871642) (lf 860264503768612872) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1843423) (lf 108860778528776) (lf 1843423) (lf 1843423)) (node (lf 8658067569) (lf 846770195682263082) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4630814725) (lf 3309875) (lf 882808888305942588) (lf 4630814725)) (node (lf 1564833) (lf 112160655638556) (lf 1564833) (lf 1564833)) (node (lf 127008023044231) (lf 14966161444) (lf 127008023044231) (lf 127008023044231)) (node (lf 16175145161) (lf 8560172032700990390284) (lf 16175145161) (lf 16175145161))) (node (node (lf 1155085) (lf 3244381) (lf 1155085) (lf 1155085)) (node (lf 102816082649227) (lf 1135017065582231604) (lf 102816082649227) (lf 102816082649227)) (node (lf 1695823) (lf 1044943978019749958) (lf 1695823) (lf 1695823)) (node (lf 9224480056519836713138) (lf 8560181044298291658772) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5570207763) (lf 927831143100301328) (lf 5570207763) (lf 5570207763)) (node (lf 64324987412501) (lf 138553498501216) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426781003799) (lf 9002677715489687502856) (lf 65426781003799) (lf 65426781003799)) (node (lf 16846250171) (lf 111056849027108) (lf 16846250171) (lf 16846250171))) (node (node (lf 88520954912905) (lf 123154966773776) (lf 88520954912905) (lf 88520954912905)) (node (lf 9224227824150619963546) (lf 860268902083624972) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 106994141370981130044981282) (lf 6936642381429482881036) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227907) (lf 6936804531906789441586) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9597689991) (lf 3350935) (lf 1098981670956793916) (lf 9597689991)) (node (lf 6509830169) (lf 8043699236229295472668) (lf 6509830169) (lf 6509830169)) (node (lf 15638012103) (lf 93464864456746) (lf 15638012103) (lf 15638012103)) (node (lf 68727060930637) (lf 1098955282677727244) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7526974222789667537028) (lf 3342691) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7315365925) (lf 131953610063926) (lf 7315365925) (lf 7315365925)) (node (lf 16174932173) (lf 1044950569250971730) (lf 16174932173) (lf 16174932173)) (node (lf 2023543) (lf 909818389160312868) (lf 2023543) (lf 2023543))) (node (node (lf 29139004465157) (lf 13087752250) (lf 29139004465157) (lf 29139004465157)) (node (lf 65424633258023) (lf 7896134317226884448332) (lf 65424633258023) (lf 65424633258023)) (node (lf 67626206978123) (lf 7231889363602151653384) (lf 67626206978123) (lf 67626206978123)) (node (lf 140754468946164) (lf 97867675353126) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 12550643867) (lf 95667712540696) (lf 12550643867) (lf 12550643867)) (node (lf 138551150198940) (lf 9396019212) (lf 138551150198940) (lf 138551150198940)) (node (lf 7315726437) (lf 9395535884) (lf 7315726437) (lf 7315726437)) (node (lf 3375377) (lf 9002893911361545863218) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 155659) (lf 3522845) (lf 9002857885863061717048) (lf 155659)) (node (lf 85837127663781805736230924) (lf 9150503878454858579992) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11953832472922519257092) (lf 105013293449236) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15638257863) (lf 6789203536828359393292) (lf 15638257863) (lf 15638257863))) (node (node (lf 84122371432583) (lf 3260747) (lf 134153707094086) (lf 84122371432583)) (node (lf 10846928735012479320070) (lf 100067235512366) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 129207314800843) (lf 1044936275599810616) (lf 129207314800843) (lf 129207314800843)) (node (lf 8855513644349823500462) (lf 8560054943508725055508) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892706439) (lf 3252619) (lf 13892706439) (lf 13892706439)) (node (lf 131403384971431) (lf 119860189937736) (lf 131403384971431) (lf 131403384971431)) (node (lf 1080987069697327248) (lf 127556167499880) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 13872528070710259515496) (lf 1098976173398310948) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 3691175955) (lf 16644595832) (lf 3691175955) (lf 3691175955)) (node (lf 66524279136309) (lf 8265123247394833252438) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555702301) (lf 828737105475076104) (lf 53332555702301) (lf 53332555702301)) (node (lf 2056439) (lf 8560090984400371990570) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1597587) (lf 3162411) (lf 127555697705016) (lf 1597587)) (node (lf 270351) (lf 8855220867485170778140) (lf 270351) (lf 270351)) (node (lf 98531217785703672605851654) (lf 111057050353700) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196226605860044872) (lf 7231970430594467725324) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 5033385995) (lf 3293523) (lf 16375513196) (lf 5033385995)) (node (lf 12416508041) (lf 12482723892) (lf 12416508041) (lf 12416508041)) (node (lf 51132458639373) (lf 13154115652) (lf 51132458639373) (lf 51132458639373)) (node (lf 8255332435) (lf 846758099980615700) (lf 8255332435) (lf 8255332435))) (node (node (lf 9731940489) (lf 3539325) (lf 9731940489) (lf 9731940489)) (node (lf 1089971177395601554) (lf 136353267253326) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 14161584277) (lf 8559919828922833928200) (lf 14161584277) (lf 14161584277)) (node (lf 1153058410180968632) (lf 909834881834975268) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 13745439023113) (lf 8264843985735028801552) (lf 13745439023113) (lf 13745439023113)) (node (lf 103916399648939) (lf 860280996443275272) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843297) (lf 127552476479496) (lf 1843297) (lf 1843297)) (node (lf 8657969249) (lf 882798992701292586) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 10000375941) (lf 3408183) (lf 8560181066288524214332) (lf 10000375941)) (node (lf 1564827) (lf 123155772080156) (lf 1564827) (lf 1564827)) (node (lf 8486466154191170060422) (lf 11140849702) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315742795) (lf 8560181039900245147660) (lf 7315742795) (lf 7315742795))) (node (node (lf 1946296333) (lf 3375457) (lf 1946296333) (lf 1946296333)) (node (lf 837765199679471754) (lf 1135019264605519924) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12322848423038629232654) (lf 13557555274) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 112434676557187077582389300) (lf 909808495837659156) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12013707411) (lf 837759151358033948) (lf 12013707411) (lf 12013707411)) (node (lf 31339638464533) (lf 7600977402648716738632) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038389123694614) (lf 846751500763168776) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 68727329366109) (lf 753700) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 720660063086346376) (lf 7527172381168909221904) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 33539064504349) (lf 860278797688422412) (lf 33539064504349) (lf 33539064504349)) (node (lf 1876163) (lf 666609716838957068) (lf 1876163) (lf 1876163)) (node (lf 3326211) (lf 828760195219259442) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208351879) (lf 3227973) (lf 891820485607211076) (lf 11208351879)) (node (lf 15100813469) (lf 9298077833243826683932) (lf 15100813469) (lf 15100813469)) (node (lf 13490495625) (lf 1098983323848310826) (lf 13490495625) (lf 13490495625)) (node (lf 110016824881924623630630988) (lf 747678904554389524) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 918820095555379332) (lf 3260777) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1351139264657915916) (lf 9150503894947532996662) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 13893181585) (lf 753727) (lf 13893181585) (lf 13893181585)) (node (lf 7986896983) (lf 828755793682972708) (lf 7986896983) (lf 7986896983))) (node (node (lf 10182836929063844724740) (lf 13422362691) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101717107957927) (lf 8265105227498765598796) (lf 101717107957927) (lf 101717107957927)) (node (lf 104575551798932480008470554) (lf 765686710691774472) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 139105000128700) (lf 828753598149492774) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 12550627467) (lf 100065759117336) (lf 12550627467) (lf 12550627467)) (node (lf 516155) (lf 105012756578316) (lf 516155) (lf 516155)) (node (lf 7852630117) (lf 1098955282677268492) (lf 7852630117) (lf 7852630117)) (node (lf 3490065) (lf 111062620389426) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1138821) (lf 3473695) (lf 107764488110136) (lf 1138821)) (node (lf 88521223348365) (lf 8265069170114444247064) (lf 88521223348365) (lf 88521223348365)) (node (lf 13758963909) (lf 105014500835364) (lf 13758963909) (lf 13758963909)) (node (lf 16577781959) (lf 8560090967907697573900) (lf 16577781959) (lf 16577781959))) (node (node (lf 13490004103) (lf 3391821) (lf 13556744266) (lf 13490004103)) (node (lf 12282355879) (lf 117659421818926) (lf 12282355879) (lf 12282355879)) (node (lf 8043708269824413548682) (lf 891817742196850748) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13577380161132323242088) (lf 7305712375291212873748) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9346855575561) (lf 3449251) (lf 9346855575561) (lf 9346855575561)) (node (lf 1974417) (lf 138551887888456) (lf 1974417) (lf 1974417)) (node (lf 63228026183699) (lf 134155384815724) (lf 63228026183699) (lf 63228026183699)) (node (lf 13872528070710259417144) (lf 12348489764) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5838921751) (lf 1008916278633300040) (lf 5838921751) (lf 5838921751)) (node (lf 12416639129) (lf 8855446081551400173658) (lf 12416639129) (lf 12416639129)) (node (lf 12839366271999406604316) (lf 103363220307976) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 2023663) (lf 8560118005998136262698) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1409359877) (lf 3506477) (lf 1098979471933538360) (lf 1409359877)) (node (lf 221199) (lf 1008892084880834588) (lf 221199) (lf 221199)) (node (lf 127007486189767) (lf 778276) (lf 127007486189767) (lf 127007486189767)) (node (lf 16712016103) (lf 846753701934104588) (lf 16712016103) (lf 16712016103))) (node (node (lf 11476770955) (lf 3473751) (lf 11476770955) (lf 11476770955)) (node (lf 1908873) (lf 14362001460) (lf 1908873) (lf 1908873)) (node (lf 12249124496039062568972) (lf 107764958199876) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16846332147) (lf 7305793440084505690132) (lf 16846332147) (lf 16846332147))) (node (node (lf 1187981) (lf 3441023) (lf 1187981) (lf 1187981)) (node (lf 31339638579237) (lf 136353804124246) (lf 31339638579237) (lf 31339638579237)) (node (lf 14094467220) (lf 6124985639985762959368) (lf 14094467220) (lf 14094467220)) (node (lf 8255135803) (lf 107759387836452) (lf 8255135803) (lf 8255135803))) (node (node (lf 10330320810210796666888) (lf 918813493921480720) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 138001394393259) (lf 909832137216704520) (lf 138001394393259) (lf 138001394393259)) (node (lf 12987084341976450695200) (lf 1098953083654471688) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249018097) (lf 11409260586) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1105927) (lf 3522871) (lf 115461338054716) (lf 1105927)) (node (lf 1826967) (lf 7527172387765978988572) (lf 1826967) (lf 1826967)) (node (lf 40136939708425) (lf 882810541734133802) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943819) (lf 909804097791148044) (lf 16040943819) (lf 16040943819))) (node (node (lf 81000833945388945089052676) (lf 3490145) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8633913991695749628042) (lf 1135030259721961524) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16040714443) (lf 1044946177043005514) (lf 16040714443) (lf 16040714443)) (node (lf 139104933028083) (lf 134150351650836) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12013756563) (lf 11678277678) (lf 12013756563) (lf 12013756563)) (node (lf 64325524299813) (lf 8265123239698251857992) (lf 64325524299813) (lf 64325524299813)) (node (lf 135804116066455) (lf 74772964999176) (lf 135804116066455) (lf 135804116066455)) (node (lf 114852675792889672658419804) (lf 127550328897572) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 828750302635262088) (lf 8265069165716397735952) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 68723570860061) (lf 882782499154460684) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892515) (lf 765688905285795852) (lf 1892515) (lf 1892515)) (node (lf 3227913) (lf 846774592655032370) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13356032135) (lf 3162439) (lf 13154091076) (lf 13356032135)) (node (lf 1008894837687255184) (lf 8855364982673246896156) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 50033081294923) (lf 1004418177570586674) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584211023) (lf 846758097832935444) (lf 7584211023) (lf 7584211023))) (node (node (lf 3154255887) (lf 3244397) (lf 3154255887) (lf 3154255887)) (node (lf 61026049810471) (lf 109963645616186) (lf 61026049810471) (lf 61026049810471)) (node (lf 15101173961) (lf 15570821224) (lf 15101173961) (lf 15101173961)) (node (lf 16712130803) (lf 909820588183601188) (lf 16712130803) (lf 16712130803))) (node (node (lf 10268876947) (lf 13690830915) (lf 10268876947) (lf 10268876947)) (node (lf 135802102669463) (lf 9298140910026889052236) (lf 135802102669463) (lf 135802102669463)) (node (lf 1126021967331868874) (lf 7453286321284087955464) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1056879) (lf 846767996659007526) (lf 1056879) (lf 1056879))) (node (node (lf 1286173) (lf 113259898847256) (lf 1286173) (lf 1286173)) (node (lf 1564855) (lf 105013292859412) (lf 1564855) (lf 1564855)) (node (lf 7852564517) (lf 7453232280287582666764) (lf 7852564517) (lf 7852564517)) (node (lf 3277077) (lf 127555295051826) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138823) (lf 3195173) (lf 108863999754296) (lf 1138823)) (node (lf 6936696433977169445004) (lf 9298140881439586730008) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15369609413) (lf 105015306240036) (lf 15369609413) (lf 15369609413)) (node (lf 1908841) (lf 7305739392490930634764) (lf 1908841) (lf 1908841))) (node (node (lf 10268844169) (lf 3440975) (lf 1098989367538319434) (lf 10268844169)) (node (lf 15503646887) (lf 136351119769646) (lf 15503646887) (lf 15503646887)) (node (lf 1679437) (lf 103360469106748) (lf 1679437) (lf 1679437)) (node (lf 1657395039200706664) (lf 6936804515414115024916) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1224996691971784712) (lf 3187075) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 30240126951443) (lf 123158993305676) (lf 30240126951443) (lf 30240126951443)) (node (lf 12470512453668770955282) (lf 6789032397843495747592) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 141303956283625) (lf 882808885621522468) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14429659287) (lf 1080976071694614604) (lf 14429659287) (lf 14429659287)) (node (lf 136351858475160) (lf 9298276029010826690656) (lf 136351858475160) (lf 136351858475160)) (node (lf 794719) (lf 7453367386077380771848) (lf 794719) (lf 794719)) (node (lf 1958079) (lf 7305757423382114566186) (lf 1958079) (lf 1958079)))) (node (node (node (lf 2483134469) (lf 3457327) (lf 7453367414664683094076) (lf 2483134469)) (node (lf 86441664369572614215221262) (lf 8855256896282189807644) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127007083520135) (lf 14966030372) (lf 127007083520135) (lf 127007083520135)) (node (lf 16712016101) (lf 7305793435686459179020) (lf 16712016101) (lf 16712016101))) (node (node (lf 11476885643) (lf 3473755) (lf 11476885643) (lf 11476885643)) (node (lf 3959808043) (lf 16643981364) (lf 3959808043) (lf 3959808043)) (node (lf 13758980237) (lf 909835989198389318) (lf 13758980237) (lf 13758980237)) (node (lf 16577880243) (lf 8560172037099036901396) (lf 16577880243) (lf 16577880243))) (node (node (lf 1204243) (lf 734172510832263184) (lf 1204243) (lf 1204243)) (node (lf 33538661834773) (lf 136354072559706) (lf 33538661834773) (lf 33538661834773)) (node (lf 16376168596) (lf 7305577260705321746440) (lf 16376168596) (lf 16376168596)) (node (lf 16980598971) (lf 1044943972181000228) (lf 16980598971) (lf 16980598971))) (node (node (lf 10330428900450345582600) (lf 112159850332176) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 138001260109979) (lf 14966390792) (lf 138001260109979) (lf 138001260109979)) (node (lf 942181) (lf 6124985642184786214924) (lf 942181) (lf 942181)) (node (lf 3162371) (lf 93465736871978) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764803079) (lf 3440955) (lf 12617351228) (lf 4764803079)) (node (lf 2214830105) (lf 8855337961075482624028) (lf 2214830105) (lf 2214830105)) (node (lf 1477237857281687560) (lf 12819185706) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 15772246187) (lf 9396125708) (lf 15772246187) (lf 15772246187))) (node (node (lf 86321394720901) (lf 3195235) (lf 86321394720901) (lf 86321394720901)) (node (lf 4093992973) (lf 113261912113206) (lf 4093992973) (lf 4093992973)) (node (lf 113813078204559) (lf 14094426194) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980582645) (lf 765703198936973348) (lf 16980582645) (lf 16980582645))) (node (node (lf 1220629) (lf 1597492) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 9150593976835685220424) (lf 1499191) (lf 1499191)) (node (lf 1108007568553853078) (lf 6567788562548890320904) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 114852565098911132447113276) (lf 1099005860212703268) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 6107389979) (lf 9150666003643397701648) (lf 6107389979) (lf 6107389979)) (node (lf 8389107741) (lf 1004413776973873164) (lf 8389107741) (lf 8389107741)) (node (lf 1990851) (lf 882782497342259212) (lf 1990851) (lf 1990851)) (node (lf 3195149) (lf 7305793456577180106802) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13745036271621) (lf 3293511) (lf 1044942872669552708) (lf 13745036271621)) (node (lf 352291) (lf 8265123215508996046876) (lf 352291) (lf 352291)) (node (lf 99739700883462732043010058) (lf 105015306715186) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194343) (lf 9932406804) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301985295) (lf 3408241) (lf 5301985295) (lf 5301985295)) (node (lf 91277957943849737030778894) (lf 131953878499386) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 15101173905) (lf 1564780) (lf 15101173905) (lf 15101173905)) (node (lf 16577880279) (lf 1098971775351734308) (lf 16577880279) (lf 16577880279))) (node (node (lf 10268876933) (lf 14362894422) (lf 10268876933) (lf 10268876933)) (node (lf 135801968320663) (lf 9150666036628746534988) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956382669815962) (lf 801715507710803976) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 974959) (lf 108862791794726) (lf 974959) (lf 974959))) (node (node (lf 51129237020685) (lf 131951596797976) (lf 51129237020685) (lf 51129237020685)) (node (lf 614467) (lf 1004400583371014164) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 6789167508031340363788) (lf 16443547845) (lf 16443547845)) (node (lf 3490073) (lf 97863783383090) (lf 3490073) (lf 3490073)))))))
set_option maxRecDepth 524288 in
private def p37930 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x135471284a520491f0609f88230f9a21cc40e87c1114e0fec89290330bca053c0a88fcb20561aac28e84130a8244d289ccf17008e09ec2f2828aa263012489851119e2e011c1fd827b224a40cc2f2913900963a841ad911110e61f34411828aa2733c5c023827b104e449481985e50ba2173c018913710e61f34411828b06b60d14750814f1f9544de1fd8414a26b173c2e4845308aa113c80f512d84d60742091d12f043a053409180e4904f209c78b803f1c4a44d48969008a26b3c5c1739030a2670394108821704b544c609880e891ef243c47b4827904e01ac8948f6ca25b01a40338015190e322c896512f843604b4072512d825e039410d821504b544a613e9125206617942e885cb1e2e40c414582dd224f0b9c1a291271f29209e78b90312232172c2e8806d203e18140358f6d103a1f04413805704fa0a4c17a82d2a24b40c48929128a25709ac1f15129a23a3c5c2ff9017008e09ec81885e50ba2173c2e58c8719160ba416e82e71c4a3e5480482d305aa0c0c1d78fcb05160d0c750804f043a1f1407290d304e204bc0ea512785aa40241d78fcaa24b208c3e688731e2e17fc80b804707f61794892902509461052892cf170bfe405c02383fb0bf640bc2f285cf0b92104c229845508b6407c6c484d500da1132891c7c9121a1b4a890c70703520e1288ac0b522292226444891f10d5447e3a7902ca23b40c488b8f16a2370ba47125117a22e389405b911985ba3e5288bc2e92061445600f8017016604c40539113838e070412d51118bea011420a51018d861d2419850ff8e0e06a42ae50fd84c608fc2da88111266233a87dc17121ef2084878c8fb0fed43b638d871f0f41439602884229e431c5c77bc7ff11b2246a740c73d0af539f605b80e49457101c5154a5994b207240c14a59829a096c0e181829457197c0618498940f1d1c1e14a05816e222e18082d28f8b060c013814d026603920a6c14d0296096a004c11500fe00243e2888b0072130c01b803301de03a405a80b9188e3a147a48533043a14bc0be8f611e521dbc7ac8f4d0af21d4c2b18a1e911700ec01c8f3690f3155c3844877908a247c485482d8c0e44043168829a1fe209a3e2c039006a37b2004d0e501ee020403f80f9022a03c487888291456281c87d84c30bce00e401b803301d202dc05c90fd1cfa20b47378a051cf6181487b887710f21f043e288e9111618ac3358008940b02dc738801f0986100c230861b089e28141708e76940b02e473e80b517f62fdc10d8e8104b6129c0cf8a04940f20a45158039098600cc07780e9043a02dc05c85330ede281c2308f2114b23bdc00450df8b5a1a342704f2191161f1443c90f71e753bde52c84a71e4a3b961708efa94b33bdc1708f20940f05f4502866d140d28ae01d80391e6120a601c8037006620a451590e71d0528ae41480390066130c07780e9043a02dc87387719e4e0b8477e476f8ede1e143b84829807600e479a8ee514b2444c24f8039007612fc86f800911161f1441488890f82242c7998f350d4600dc73c800700020a348888293051e3cb42de85c30c060d7c233864b056a1c2c78983611e0a431479c8a2b0e9e1b3c15e834d21da087478f50c5850e431252cc03900763cd452c8ee5855a3b9252cc03b00723cd42e885cf0b96444c24f84bf21be002444587c5105200dc73c8c25185200cc0038001051a44441478f2d06be119c51582bd016e0b5487681e7042e096c869814b00ea435c0d54a2b807600e401b8e79184a3bcc1708f1f043a28ac52c868d0621444e01d8039006e39e401980ef01d2087405b90ef9e3e0b8477940098012000c877482d8bce002400186072202209c41487c10f8a23a4445862b0cd612023e8c7d110594446004800700021824149842f221f20ac43fc8cd10fd44363c1869d1262442e49988fca21320a4490888aa20f242c882c91f1111440e3e08876a203001c0008607052543fe48f88e8a1fb19443278ef6905f247c41750fb8066130c07750f9833e096a456c7c9115943de004800121eb181421748eb8f8a23aa873c5fd21cd43ce3e28878a1e300e401a8de6a1df193c24050ed807600e401990ed01de039405b84c31de543b601d8039006a00dc0198009000a000c8718dbd1bbe37ac201846d084614bc299849f097a37946f48def1bc637b435485630c9e120428f90eb911a243c45550e9924220a2873c40308da130c21148918f9a2242872c1f7022a00ec01c80350066379c07784c31e61438e6ef85fd1bd5438648f8826a1bf130c79750dd8242436e46a87ed920a1fb286cc26d01be088286bc1a3034e00c286ac1a5034200c2869c19b033200c2868c73d03d215ea867c0f7023d433633680d30971432e0a7832ea19343241c9838f13dd4326574838d1401431e22784e308a143160a786bb065d430e121824b0449430686090290962404a860c4ab094a407285fc4b1207d3f76122824d0449369e22a845b1b4d3f461b7839e9e1f3c3c85f90c11e560cdc7ee4f0f9fa20d3419a83491e1d430619d83511e0542fe85f8fd19fa20d041ab8f009fa33c7419e8fd0a17f3c447e38345201d42f6037807304b542ee1cb819d03a5103e1fd840ea17342e485d8035007236f285dd0b91a6a00fc68c50b9806e00f40218d1aa16f42dc72f84af214d42de25884ad1cb5) (ReplayFast.packedGroup 6 0x1e0a470c9370f05237e49887828b8f238c2e348dd91c2171a40dc8df0b8d206646e85c6902f239c2e3481591ca171a11fc819047d204640b823e900f206c11f4803902a08fa3e7c811047d078640181e080271f3c00947cb8f96004a3e3c7c700251f0e3e180128f7f1efc00945b784c6167c2db88d1124e201c0ed8209124a1cd43ad88cf1266216c1a383aa874f0fbc1d343ab87de0eaa1d6c3ef075915c62d085708a97168c2a5454f8b46153a2a4c5a30a9115362d1854c899f169426744cd8b4a1332269c5a509a511fe1ff847e89070ffc241447d87fe11f228fc4010a3d16d62cf85b48b63167c2d845b38b3e16ca8e0c3f523813a062d48e808b77169c2dd51898b5646228d8c2852361468e1fa91a2a33b03848ce51df84d245ba8b0c40722c1458e2039162a2d71b148b55147880e451a8eec26f227544061439100a2830fbc8a0514f880e453a490c3fd124144d62019134a1cb100c87251458b524512503c3f5140d0c461fc831089c316b427042cf850a0b3a169c28505a50b4614282d08847100c21145778b5215da24ec4070939125e2038496892b101c24a50cb850e432a1c1c3f707050e1e1fb838687130fdc1c443c987ea0f221e1c3f507850f061fa83c0854f0a0c15342d5850a0b52195c28706550cbe143832e8a571024295444f880a113a2b0c5ab0ac1157e2d5855e8abb16ac2ae438187ee0e021c2c3f707090cce1438332865b0a1c1964331850e0cc216bc28505ad11462028450889b10142264449880a1122225c4050895126620384988937101c24d45598b5615622adc5ab0ab515fe2d4857e8af716a42bd45798b5215e22bec5a90af9472e20291caa38f0e6c8e35197850a465a87fc5ab21fd08a61438228a2430fdc89050e780a2439a8edc5fb0dc947660dc91d791a61ff648b87fca3ab05f40e74813902608fa8e9c045082547462ea86e49173236445c4851922e21428e7c27303a94736035807708e5472e03b861b08a1472608681090061104e1fd8412a38f0fdc37e819d070947160cf91b4a387098c46d8209101f21a440751c18e7e0f0a2dcc59f0b7146fe33f867d0bc546f61fb819d070146ee4698915922e24528dcc7870f1e1d9a8dbd1a514a546d62d587030876157a8d9c47309aa11428d8c4070cbe178a8d7c04f1cf90f161fa83c4a35b090412581cc8b7709cc2dd483190ce20c28d5d1a704d6092c11151a9866600c416381ef078d186630c86150f41469e13581cca34b0f4c58051a38e7e0f1289ec7b32279468647887db919a1f6a885c27103a920ee885883aa33f03dc17e519d84da0f848cc43c787ea0f1a8cdc3f50e7e0f1a8ccc1e70449465e32f80c305a946563d286cb0eb5464e2f5862ca31f1a2c34385e2a11711cc26d845094af273c0678a56a0db422c83c845920d9431e8638472a117116c22b908a9c8b38940d98dcc9c8339048c78e45094639928c7ce41231e1284724519188b617ac209518f894e390272ac4d70939390672b8e55095a39028c6d0c9231a2aac1c88abea31b43244f4518b8f1e2e063c2872c96eb2dd45c0858316f146260cf855ca30f0fd435b86bb0791461625484a52101460e0208414a303090412581cea2ff0fd435b86bb078545f635c8536882b17c420a4873919a21ca8bdc241049607523fcc8cd0ff145e643a87fb90ce1fea8bbc5a31136228449989050fce22dc08e822d0a9945d633c83f301ee0bea8b9c7a70e66199c2c3875d0d3623fe492892711fd45c633c86690d3545be2cf87af0b6d20be417881ca2db45443d887a090ef1aac0a286d310ee0c92422c91f1089075e334866b16f9074e0e9824303ad45ae0ad852a86d70fc41b551698f9a21b28b3c03b082145962028071022211428b1c0b9092d45860f481e5092d457e499883aa2bb167c2db820722b723448acc927100d455e0cf81d4a2ab1a748a9d10b1135454639d87390bc503be32b868e81d703ac00b80eea29f02e424c514d846e04728a5c73d0ed945260ee8572a28f02e424d51458e82149c2bd48d791b2235a8a1c04f029a00c28a0c73703be0eaa89fc3f50e8e44f633e87a0a277169c2dd51398b520fd43a487a0a26b014c21151298c6a1c92893c6df0ed508a6362815b065d089e1138241045144961a3814502e1445e2f6828a9243182403284309117021c3eac81f0f9b24843ea41239116208c3e68873024640bc2fe901707f63c5c02385e5082a048c81785fd202e40c4888c4ad2059222e091902f0bfa405c78b804704f617ec81990310bca17442e5828b05ba445c89341238c3e048c15d8f17111640c2815c13701d1222e2e885cb05ba445c4458f94904f21ac209472f8e7e1e82395c72f0f0e1caa3e4c7b30ecd1f06881886a824740c40918f16881b0fec2064123a22e449481985e50ba2173c4138f1722221f0480b804d206200c40918ea1008640ac1558f6d0f9244a2815c6a90d5640ac0ad8fcaa23f1d3c3694123a24a40cc4138f17222217442e787c1202e01340189031190e322c1748e2505ce048c80447c990421f24486911f0da544462e885cf06b60d147508fcb0096053c01847c1a2221f0402487f79c4a12bc81647c1a272208c3e6887310421f243fb91111e2e011c1fd88270bca17442e785c9006204fc3e08ea1082605bc2298455035a407c053844d0262)) (q (ReplayFast.packedGroup 6 0x15ea987c04b014d4c360d08380a6171344984c8a111a94c1e0f1817904414c1618e9140a607053c19553018352157a97fc19f0abd4bf6295853ca5f7099496151e58f52479297cc409080e15e2897c24b0336066490c9269225d4bde37a836aa5eb1234979c1f10af9467e8cf81d503a605fc869519f81260264869919ea5e300840c152778f4e098433480cf2291227e93b889ea5df201c45252ed832e1bd48ae52eb80f6047a974d1ef023d4b9e497820aa483076c39a924104154b963fe8802a3ef19a48fb52e380ba181c8c152e1809e03922dbc5910b6d4b7e0cf912887570fbc42d87cf0756061418d8384a5bb23ac40d52db8a4243fa96cc62d25af23ac43652d58096461401851e3a3c616d2969c617089d487e39e921ea5a3456410552cf833a0742966c5330edd490e16982cf0cbe490a965c8b511a54b2686d9284917b22f446852c781f20472962d26508254b0e33b80f922914b06333928ca57f22cc46785b8a57b078c0f28030a577062c0de52b984de49d295bc25b06f20c4295ac7ed1021227645e889ca4cf499c08f52b383ce466a958c17d03a14abe13485b8a55b078c0bc8222a55716e48eb81bea553222420952a78a66131294ac67901ee229444d87f1108623f48ba929502394a963c3878f0ed94a8e3da928ea5431f9c33b84771136134294fc6ff0f414a7623b929b8cf6134294cc6bf0f414a5e33d82faa52b0b8c34d52938c5a23ac40f52918e8e0f1a947c73f0ed94a3607b867922914a2e126919aa51347bc08e528791a6221422f528581ee0472941c79706214a062c8927f8f5216d293ec1db0e6a0eb287cc5ab21f149ee39e922a910f221c46a417b82f605d40185279857e0eb293bc8b50a9949d63da913aa4e7020c08f527182fa074a937c73d24db07a490f51f9a3f21a6a935c5b923ae06f2934c0e303020882914c73d2451499e3fe87eaa4cb209443a526381064986090925fa1b616e292ed15f0fcd496e39b925988ee15ca92bd0d5070d495607f84d2a4a719a48a45251a27a0472927c591241549363a4857ea417098c06791df2416235411b87ed0239492e21392498dea065c2a65247833a0e12903c677240d491602780e6a443199c3d3859303ba1ccc23b875d244215ca921c1f30af9204e8ac8812a4831d74497c80f125d48fe0ef8737075948f670382e91f7548ee36d8766a473105c29a523783be15ca91ac24504a6073a919c19d070d48c62438578a45f1ea42c6866d23c948b60c681bca45707a42be52298a4215da913c67709a1489630d844ea4471ccc2b9522190ce24b290fc4870af9482e131920aa43309ac0be8220a41f483c26851f78f4e48648ef493b8e6a24ec33c82bf11fa457c42d91f705f54876243921b83e61d242be469f8f2e157a34cc69f0eee1a6290cc8d111aa243448192178eba1df434d5215857e0bea909c8d70b7148462d5852121a1483e23a84c4a41b1b8c3b3520ba3be456c105520991ae2102903c0f909a148163f6811ea40702e407652018416456c2da51ff8cd61a6a8fec73d0af947ee33b842709a547e68f985b8a3ef08dc1d651f58b6a47ce46b8906a3e344f408f51ef91361f9a8f6c67b05f9202e3f6880aa3d722b443851e98e6615c28f3c25303a947962da875d23c7243446851e1a3be46ce86d811ea3530384110519f806205dc0e851918f9e233a86ec26901a643742da518580ce01a412d51838f9620528b8d14d0415459e86e91dea2bb08fc4715149823a1a6c89ec7f1121144ce13591d4a25f03740185129886a157a893c733123d449607c811e90cb219446d511f82b61b141985117850e46a2413c5f5104d1f1602787c4a1fb013c89950f5880e46ca72ac4071ca928162cf90fc90ef0a0443b493d84c6457249dc7a722e124e62f7911e926f12ac8c249358962460a499c03b232124c639d913c924f0fcc8cf441587f61052492c3fb22cd247e2d09148922f0ff487a490f84f6445a482c049225d23660229124919b1be489448c18f62449a434c28514090bee1f982fa858b09fc162448587fe1212215c3fd085510c61fe843086db0fc41b6429584fa0a52148c27d05210a4e13e8292851f09f414742fd87e60bf217cc3f305f112061ff848086d30fc41b443a987de0ea217fc3f305fd0a2e13d828a864b0a04192441187f6104228ec4010a3910b61fe842c885f0ff4217443387fa10ca28cc4010a31146e200851a8adf16842b745738b4215ca268c5a509a1201e434880690cb21a4432485790d2215a421c869108520e64348838900321a440047f190d21fc211fc8d9047d203646c880c9133236444c48a391b2228a433c8d911811fbe46c87ee8fff23643ff401390ce004a412c86710491f7643387dc9093219c42447cb919a1f2a465c8cd11951f9646687e4915f23344574903920a240a450c9051141221e4828886907f241441f4835920a20d245ac9171169221648b8884921b249c49248bd924e22f244bc927112d2176493885c9067249c41948df9266237a3e7c9330f9d22ee49988ba916724cc459489b9266226a42dc93310b52136499884c91f723ec48648c991f6232242cc8fb10b1078648781e0918f243c463488d921e22323f0c90f0fc1206648f88188f7f247c3df48a7923e229a3c1c9390f05239e49e878291cb24d43c148e39276) (q (ReplayFast.packedGroup 6 0x116402f83fd126621ac43a886d22061f7447589170112021c315862d04ca03e406987ab0cd619dc8a44c0787ea243c16d8343067a2fbc6078c4b19452bbe1fa83f9141f197c06182d68cab23ac48b84310d661ac435680890c5618b433b93630f5622e447140ab979e4f3c05585e50bfa17fc1fc83f70b920a9c03583f50b96007c16b85cd00420ccc507805715de19546158cc917770b7462c4aef9882343c49cc2dd18d119561fa83f905ae195460c8c6f18aa31ac01c8aef068a3194487939b1271195661a84590072195416e8d148cab09fc30283fd15de31e41a2890f103a440c40c89170caa1944263849919b12bbe3558c78941f2f145d688ef85ba2eba3ead2dd0c5903361568bce815702ac5e782ab177502ae0668bcf00f602ac23687d511de301c1548c87036627d2477c07b0faa1e341fb879b0a661c941cf878d0f361c941fb8c872796283c058c8ef15dd02ae03d93cf07ea0fdc1fc913521ca108c00a8017003200cc15385d30baa184416b8333016233dc6608c35180e317c63c83fd00be09ec2f680ab068605143df881d0515333e2e9849898b7484c42a48ef87222c8a3eac255048e073c3ea9134819b2f3c1558c5b1776033421182ab08da23bc3ea8cdf199e301c02f845319ee34143028d130bd223cc31682a92795333e2368cdf00be1f5422993d1180e33dc6788d131102245c26393c7199e129c67f4d13806e0fdc3ee808903660e7c6434cdf87ea1e341fb879b0e161c9436c832d19be301a685c8ad10f9337e229803719ee31e461a8605068631d62f69293121d316e5e793cf198123be066842305561f5422993cf0a6614bc66082470f1a44ec12787950af61e6c39283f719ee34146788cdf0c0a1aa4477839f279523be2f4862d11de23ec366858d0b0e2e625fec039121d1f569e7825507ea091c1fb81ad039e14cc9818cc11776114c02f8cf71a0a31e461a834500721f525fbc5f717db0d1414547d5921e1f540444bdda1e61f0a5eac2cf18a92f261688c54978f05141a190f6819b4f3c1fa83f707f2005400b80190066014c0268051054e174c2ea86030c220b5c19980b1019a316416d8c2a819b0fd41fc82d7019a2fdc16d8bfc819b0fd41fc82d7019a2eb416d8bae819b0ff41fa83f706660fe416b805f019a126c5ee84a9015a30ec5e384591a152f1e13d805f07fa0fd41fb833318b6440c3df8431028e05142a0852b18e903369e88c79186a09ec1a18145019a243c14585f71a25033640e88230f7e1fe4066817081630fd41fc82d717da2f1c5ed8bd5174e2f2405884590686017c24c890f098e2074881891698b71f4c069808697bb316c16d8c2c81632fb45e38bdb17aa2f745d38bc917a20ff41408343028a017c058890f0f96208a9e8c795049e14b42bd53cf87ee0fe49e6c61b00ee0a9a9e5cc871a0a1c3467b53c98c861c929e3c3f707f2125424b93c58ba6007c15353c3803e039a9e0c4d5145510ae302842aa77f01b422753bd8162195424153bb8262029a367c82111f61b3a9dcca8f0722279a9dbc13b014d4ed60ad86c506654ece0268422a7631d341f453af96920e4457353ad8d460c62629c3f507f24eaa625c21d07c5305e35d832c979f305c1fa83f918a60b741748c4b179e4eae05b82cea1ef05bc87b890ea7531c2c1cf53a788b2181402f8430a74b010c0b793a3a1ee0a2a9d0c04726b94e7e307844ea73b1acc0a4851c8da31b449cdc8fb10414e6686d92aea72f19e434d539587de1cd446f539395620f4457b539184d2270294cc6c325314e3e39a875ca71b17fc872538b8db61b8c8c7538984e6067c9c3d13b0f0e157a9c2c6eb0e1d4bae30f92eb08e54a6e07f929aa707067c0e75381a3c61d5a985c26901f24c2c2dc537f81c209b4112537d81f222dc45988a1119e134c9bdc777255d4de6133937783721ff446985b8a6eb07cc3a4857aa6e71ec436f8728a6e304040818030a6df1ee48ee536d8e0a0e229b5c7a90b0616d29b4c7b922754d9e13492c6a6cb1bd40cb836ca4fb0f7c15f927ca6c70634375854aa6c3214442f52418b2649029afc85d11c94d762fc8412a4830f5c920535b8cee1a6a8a1c0b7050a450a9acc26303ba1614900535787224d560c586ed06d94d4e0eb8b9d0cda2de29a8c201040637329a7c6eb268a246c46b88b90b7208b42a5534d8cd21d829a5c1a90ac14d2639991e4a68f099c0de53458dd61c4a839ce41126e41cc258909c82b305640aa825a950b16342c78581150928963358a24a16f42dc83b53438f5a49ae133926aa6830fd40f3825aa67f079c1e3533d83d2122c2be52bb81064aea8eac26b225e475299dd269260e00c299cc29706214bde0cb92f6a66f0afc91f53358c960aea999c21902994cc69818f0ea5b34b6420852b387c24aca91bc737246d4cbe0f391a2a65b09bc8cc532b84c21e9c06892c0a2e309843f7880d22e14ca607c826125034a04993d0db02394b0e3d7826925854c960cb86f5047e21541b5532382ee05fc01852b5a56a0472990c26924be047a98fc04901c9499e13081630106499c0df531d8a4215728c8c59f031a46442dc5311a62207b4195531b80ba0a5298cc08303794c46114931106594c5e32e82d4a62b058c12f8208a627098c9404b7b8e661d72543d313150e164c5bd53138b22163453653118d86) (ReplayFast.packedGroup 6 0x80461154118a5a1c92a07c02700320392a06c3e10ed5502e09b91aea81308749704d0b8086342aa03c6df07d51fd63e687f4a80b010c0b754038c0e18149ef5401a1c21f4a9ffc05d0c5a20a414953fd816e0b4a67bc5ab0b5a33da9fdc5a90b5a02e424e53f98b5216b42609162a7ef02dc81553f5826e143a9f9c45519614fc65e9934b17bd459e1349166a7d708741f54ceb865e0f22636ccdd0ac633aa40bc1490d66205a008d3eb18da00449a582e318394fbe96b9192a7db1d3c36653eb988e31b6008934b18d94fa60138182a7cf0c649f2c2a9062131b617482db18d94f8e0a78182a7c30524192529388b6249228bc7bf0a2e2062008c0111815304e28a853c802333d4609929319a614bc67d8d090bd2338c3548cfb27c24f7c3038010a7c31814008c0110c9e340a990cd090e1a322a977d2ef09a10fb607c93208023158c1ff83ed111e224445688150022147a949d293196115a62b4856722b94a4e6098cf519f617ac020929310ea20946848c39121e0d149d48c7ca7bf16ac2d68c5123963312689c5ab0b52344a9eec7af23f14f6e8f9869aa7ab0c041534c13a7aa4f6c6094a438ac6290a9edc2e917f54f6635d93d7829e0cc29eac5310a66340c65893d505d230fa9eac3fb126a21ac8828cd30c9e0fb41748c32a77701249dd535f8b5216b49af53d184ce4f4426453d3922a23823ebc7d7010d4f463d787a90cdd4f3e0328609085d29ce2b18a7314f2109c52d53cba3761c5a8ecc18d04ce1ea48ec85b4a78f11a467b53c58c9e129c2b1847c94672b2c519858515914ea696e8534a74711bc9d9539b8bb214aa9afc4bf22c54d2e2d485ad0a8b030c32f849c8a871aec19844c98a8a150c26584c922b94c0e00f80e481fb134c3bb85b481f703ec07e87bea5f70ebc1f24169a74605a296ec5ab0b52343a962c4610a6d4a5e1d783e2a52712bc89b5225813e142a909c0ff252d43de3c9878b0ecd3bde1318d150b69352e2d585a90b06164453c47e1828e1aa48c147d78fc21f5a69cc7af23be34568f9869c9a0b1cdc9af930491df21d43ee8d0511dd344e0a8852a9a1f10248b54d0b86b60a2a682c86d11d621d43ee886b22061814632805f0c564bec0434cf780da112a678c74903e60f1a66fc58d0e2646ec2da4cd980ee489266bc7b70e591cbe3d9872e99930e5c1c34cc7881a330696b862a997f019414943ed815a12a41f64cb785b635ba65accb5068a0d1c69a4cb59a720d6c6a54cad8c1e1132652c3311947176416a4c97875e465a423c8af108d3236685851898ff0ebc16a4c798e7a15da637c65f09352c1e583832498d7181c02e829298d30ebc1984c45815a193c6224c658c0a116402f842e98b311648464c578c0e4c6a62ac60508b218b2625d0e90f853116255848098830dbc1974c3b89621042616c707269530ae2e585c909aa113400f8498984b00fc01c8d22983f47ac89b4c19a1d2207a15cc1cf05720742607c5f9008e0a2a583c84510392c1609b80ea94870524359851e90932c1458385851485205e1928849102d301e2b1851e8fa31f4443a47f38f7e1fca600c4670c952fbe00c802701d12f4600f80e8979f006401380e68a3b168c28e4bc58c1e2eba5d8c66722912ebe351864a974f01740444ba3803200849db46518032009c09b80e6815702ac3288bce87db158c24140ab986a2f3c1f680ab17460b6c1748c6a97472f3c1f68c3517a20b745f740ab981e02aa066c087234218aa055cbcf05562e9c5d88bcf07da30d406685ed0156127c9e78ba3082230045d782dd1789300643a8825179e0fb45d38c35019a17b49e78c5518b20b746034bb1979e0fb461a8c5705ba32da5d3cbcf055630d401c803f008e02ac5d884c3174d03360668d0f186a03345e782dd1801303e26180aa98030fb46344bdb8c0a18aa5eac28b24ca1042055cbcf055a02aa5e4cadb07222c525e1c35105152eee01d841322d2021a5dbc87f10292ed64358412975b448c43e4ba388aa116c5da43ed87ea0fdc1fc82d1278a0b3a055c0ab07da2e8c2f685eb18492e8e65a85f918810fb605583ed179d2bbe45088b692733bdc0dc48ef80be0222358c5d90dc91ab60d693a88cab011c962828a87db0fb4328c3f507f2194460f8c7f0caa174c16e8bc88cab0fd41fb83f9054e007c16e8bd48ca30fd41fb83f9065a0cac2ea8021054d0fb61f68cb51882343c1558bc3279e331c22b80470ca2335c251892510ea2094154828b066e323216bc0b705ad1946577893887db0fb4328865505562f1232ac6550d5a0aac5db46ad95de0aac477465588ea1e541fa879f07ee0fe432a85d30cc20a9c00f82ce8cab0fd41fc82dd05a20aac5d7465187da0aac5d643eda79e0fd41f68ca518563324023845b0ca232fc251841110ea20944878343067a0ba46008c9718962f6a328d3cf15de2eea1f6c3ed181e30945d18c450caa194461646558076181422c805f07fa0a04251864f082221ac43a886d220620643ee86548ca300ec5d1860508b2017c1fe828107da2bbc60c865118ca23c440a862b0c5a1acc35886ad0f561a4c47188b918761044435887522061f742189363011130ee2568c3a98cb00ec22c88730825303e6568c5508b2303c4924c558072181422c805f07f221d443687dd11d6021c31581150d220c62607c0390c0a)))) (q (q (ReplayFast.packedGroup 6 0x52f620f8600a183055c12d5037a18238ac70e84a31c411d463aa8751206d10ce3048432882b128c20a54bb83520e1a441c4d31136220aa5ccda9197e3582a5bc021014d52d683d8455211952ce7e08faf08aa3ecaa58ce691c92115472854af9cd234c422c8e50a12b36e484184572129046686d8118997f182465f54ad9146134a7b3c3431ecd483e46b88a30b7208bc90754ab9da60d0c7fb548f82ae523a83cd0ab1cba12c483c54a99a8a0d0c6bf4ec99d92116476d52e783ba4b9c5bd4d5f9b6241ec22b908c960f1aac5834cb58686357a107ccb51a8e0d0c6c041bf837e350a106c20d0456083aa53c52126e906fe1a18d7c837706fc11681baa94b08d41044e19868a3862a51c851286916de3d485b6a5af464c96b840ca94326e41c789b4a93f27fc1c98b48a93b3d746ad845b1e6d520e05a9482a937013405354999e6e37b42528f48a92f01a42b054958f5a4f2aa49c66916492d56334866b16a952460f983c89e5f3cbc7a48f3709423d62790d1690119369e8ee80ea9abb12b46ef47ff8dda3c8495d47c780ba518a11fc8290c55078665a8d5c82cb36bc6d38da0815f1b2c3d280f90b4a0994389891b12221ffc451823f272a237c0dc81bd09a2050c057873302c6059403e81e10f8d523e1d88330a91b099c376818b0f5a16e446987fd10a22454a1a81b9068e1c4aa45c7d3010d52263d286cb0e25521e3d6948584ce16e2981c015260551ee789947b1a99520e10a80e4a903128c492546d809e51b243fc82b10fe2482a27c017289d3d0e6ae84571e8551fe6aa8f3108ae3ceaa3ec8b3110551ee22b8f14910f221c2dc5479806e3542a3bc51511f14dde0b19376a8eb109c2a65473829a060aa2bd457123141be22c845b20dd51c68d08086a8df1c34857546d843a060c01380e4a8d7056429553cba79616e2a34c297070d519e14b8cc8a8cb1bb438b4f2fa8ca3ccc2538f2ea8cb128c2568f46a8c700eca31446b88d601b46565463810e51868b48924a8bf46ec2dc545d83ce0f12a2dc9151201516646a945792061a5a187c30f0d1d38c671884a31c5d5156a2a8f2f0956377aa2ac4b10946378aa29c4a51c75514605b80e88fe71fcc0b8544f803e029aa26c153065d512e1e3933f03de03b2a24c03b08b601746359401010d511e0c6926aa88b01b4226544399821042413c3fb104d205e2008816a64b168c99252ab84ce4aaa8c8c2672321498e13292629cab195c72a53ed8bde4fb29a4c58326912f1e0218bc6a69b1e9c9a652bb84ca4aea897c243225d24ee1ea893a8b6f0f442db4877868e21da821c26320854afe13492be94f3161453c5441825e4c7aa09c04328251abe2f586ae8e5f0fd4397529d81fe4a7292dc1df24b5493e1ef924ea87f17e4a1f53fb834a4fea664c19d199130960238c24926b0fec49a493387f624ca868c5a921a150fe0238410a87b25944c883d712a150ee143828528730f941f581e707914a4e2f59292a40701442609202a6031c1c98054378c1618343d054358dda0daaa19c5b52612134aa18c521285d428684c90a50ac64282a17c1e90af550b61a783531ab950ae03a844aa853092c1218220a84f184c226542580e2096a9fdc29d070d4f7e07c84cea7a34f4474c833d1cfd4f461aa833f1e0d401630382929dbb3b74802835b1d353b761a283431db9414694c8330a08716142da503fa07e12b42519050a07f410c253903ea6bf1a142f152bf81ee4c9c8ef51d38cd21e9c34d516b81f219dc2694d39816e0b52603c7890f221d9a5d2c7b10e492db62c091de95db19dc69c4a7983ba2992539c26304112996131820a94131eb49a2499b8b4e16a45ab8a5b0b222d6a47cc7ad04ce4afc9b1489186b60d1c61046af88aa474a214d3df049209442d4861f22d614b42148be919c600440af822119ea07fc357889119a622be9a58c6305c6340a448c5630952299a357c61f002233d40ff85ab0b5216b420b84bd14e6334a329c5ab0b52163c2c28b6c8997169c2d585a914ca29e42c08a7a885310a42f68c38885345ac9ef93f919a614b4671889107fa500c21486af0ca6205413d8c38885345ac2998c0b0bfe4f7c67a852d19c6130c4488c512806340c47c93f919a6158c1fe85a927f6129c4cd88150d664fe466984a7028e158c5d283fd04ae169c2d582490b3a16a42d68b6d16e62da426584292746224c0e78bbf141200dc9e880af002522468b5852d19c614cc605814719ea4fe466985630bfe31449ef88af1122301c521851b0b8a340c265cc7d27f2334c2b18ba504ae09242ce85a9094e4f1424184cb015e130c9d181cf177e28240d881b3264a322c1b78aec980f051c603516ba7be0ff4a0185a90b5a187c9f98cb10bd645ac0088c0b0a624d7c5f48c391a06338c63e827b008e1acc9fd881910d6104424f84a322c6334a9fdc64d0c9e4fec669535f8c3e45ac60593df27e600446588c51218a4f641b785eb17d230e46818c8b26be011c66984a3082221d4412828b06920b7464e83af18c531de0a3814518ed508e2d585a928431ae4295541f8c9e19ba8b5ccb127be4fcc2f58045082621d4412815f0a6e16ac2d4840922d631f461c8343051550760a393a4a8371aec37250fb808643ec1455419843a46ba5e9d34b05ba2f4aa0bc3af059d50561d793d8a8270d3c1454c3f987e) (q (ReplayFast.packedGroup 6 0x21ba5eac5f9008e2f52af1c1ff02e2003c06b523da47a578aa68d5e72bc94f6e3d793db29a147d63d791f50d3551663d794590b690c3e30a830eabcf3bbc1718dda911717b422c805f1115579678d8e2b05b63e62778c2e305d63bc268ed5e51a3948f691e8ef905c6379aaf2c2e305d23522af1cfbb1cbe0b6c7a94d2f8c26136c3474d259a4a115469755e19c6a3c8c16d8fa0abbf01948c155dd8be217ac7ae55db8bda17cc2fc9082abb3098c1074d1d9a3a0b7468d4fc185b63f0265bcd31196e356aaebc05d111548f616e923cabab17cc2f38f50aba739fc0d98f16911700e4445828aaba33cdc7d782d9208d573e86981d49e43249401d8f20ab9b0b6482f4f8180be01747c055cb808634f2ae4c5f3051556feadf8a4e9ac7358c16e8d4cab8f3e4c16e8f12ab8b29141e98af6ab871ebc68a55c1a2be484aadfc3d315f955761c88adea07340e41748f1892730e4449c51f98f5e47e2563cac72ab938e671c82e91e4d03b600d802901d947e633591f8ab7b0afc90955bba9a6189c68a55b98c4e1a72539c1dd0b0a29ca8f9d1f30d31393e22b8e4eab6f101420184728a77056c29d55b58e6607742c585708f3f1e440f5879f079156ce2bf8b0eaa2f1c64a8b54f583b253d2ad8c7ad28be2822900c4571c8541d61258253018a434a839c1e9243139061349200926f39048398937096612bc83a520181a2163c90055af939a0f744da40af87261bac0c680aeab5b019414a55ab8cce4e3aad4c24322750f461e783d114a92a8e07c80f71545214e41f8852aa6f54dc59255a7a9e248ec8df55a584be26a2ad1cac1071e2baaad0c5831499567e74f8fc706863c42acec0a52265046608c85b4a7971eb437593caab1f563c4f9559b936a272c1c989a4a94352844e5443380ca10caaccc049014d565e4e589a5072226e2acac7a92865564e0a88534ab23447c9ec8536a78700549e1558f87262ac2ac6ce4b08b239729f0c6ab27c148ee3c8878924750bfe07f82feab1711545ed55899cfe00fc6e655878f4a2d1a8f1d01f205e115480b50c18b22478a3cfc79f0f3a054c86055858a86447c29d4887910e117aac1c585163956063098450aaff199c8f2557d8d760cbaabdc7ad168555e62c28b3eaaef00d401b8dcc9eff017c02e8f7eaaeb14942ae55738cce2c8a563c26304ce278a562d0771b5a115c8444ac3958e2b142c18ac2a95752ac7a85571a0fa0d147f0556fa0ba410422d8d96aadb17eca8c556b8bfa5462a4fd49f157955a63098448aacf09d489d55658046007c00a829d21aa01e2ab1ca550b0a2d02ab0cf3b1aaa11647a8555fa112429422c8dac8eeb54343ba555d93fa097c527550b8d76542aaadd2f7063a2bf2845d08b0c2611caaacc79f0f221e743c494372a32172c34755578b26162c5b955558cae1262aa9c0b50166096aaa8c05101c9553e00a801702255536038844ca0db1bac213906d0a99552e32c82d2aa9302fc12d5547868a3fe2aa2c409080614d2a85d50b0a75550e22d8d2aaa831c34854553f850a0a1c4c0949112c954f62c685b4aa77007c2264ac98b1a160c5644a058b0a07745024715a8b61c52a9cc65905a154de2c58b1caa6b01a40d548658cd219ac56743a784c6076ca698865074d54ce3c48797279154c621385b926124952a97c023089954b604f819d072e442aa52c5d50bb21a3a49cc18b0dda24e2a51c7a902c61644a524803a946200aa92d525071154ae291855ca8af1eac365866728ae1c42a94c5590a5a11ca40bc281102d549e20b853eaa4b092c1e455238a2a4d8aa90c04f0305547e0708226aa3b0a0c1438382aa3746ec38a54a584be16d446988d10ffa4564a5281b8aa33182c325535f8d124d7a8ebd1d7036d545ea8685e2a8a74154a2990469d8b3aec76284571a81149e293942eaa2b4e2c6035513853201e29bbc18b04ce0e349bb5511852e0e64a5d550f8aba15640d3844caa1b10242028558aa170a1c20486c50bc55426324872caa0f0d647aa5505868e3c1aa81c45100ea0e2279fcf3f08ae3cd23bad0d70abd1c6629191888e2b1c643ba8714aa03148c2ac54fb8f5253eaa7fc11304b5465636587ad232953f613189a8a99b0354a6654fb8b1a16c2a7cc19f263946562d888d311a2245448687130ef64652107c20f0b6553de06a9358a9eb14542bf492f8966390a44fd25b113b227494e475b81fe065c44f42098e6607743ad892f0411478e8f1938ea9930354a6454e78d96539a44fc4270dea227aa79c14721f553c63718c06a9df03541ec8163041b163c106493992721c4aa76c3af05a134162d08d04a9d71eb41ed866d0d9616343b054e98f5a16e2a67c0270042044a8e1c1a90711456e0cb854a9a0b0fc46824edda38616d2532cedd299e538c7af420fa2b629920f0c20f03c1539e3ac877b0e2553960b181b8a9c70d1c1ad8f0aa9c321fc65f54df848215ea44fc89f09a549660ee92589da73aec76284551da553760c5926aa9b7092c1c447c38f9a1f0a62dc7ad18b5536621394d78dd61532a6ac90d1225316e1338c5aa9a71ebc2dc54d18f5e16c2a67cedd1d055336131858f07b24802836c23909a5316e62d935682cb41b40b254cb87b22942796c45b08b23cb2a64c1630419531e3028c74a98b011c89b54c380be51c45ed54c1829a06aaa5fc4c30c01) (ReplayFast.packedGroup 6 0xc74982936125ed323664693a6ad93007c00b93b6ad8f4684316450b8a160c5c28456c598ca443c63556c389aa591ab60c0c30cbe0b4ab5fc0bd09b2125ab5ec5d50b9a192a615cc2b09aa108c00a8017199e1132b5dd10318c958c637e9630a2fb03e467fc0cf0239082e0ed83d70415317e8be86e4986b1b7c3b343d194620f445204be599fe5aec62f8c5317ca0ba461a56bb85ba30d27e3c31d1f8d4a7e2d5929ead7316348f256b7a5320cca5d8c7a717615ad60d48707052e0e22b59c1ed0a5215e2090c55708a1046e08d822f02415ac61f8818b100d091e1238255039d4ba607c92e922d55abe2da88bd0ae556ae3d395aaad5b17ac22d8bbaad5747cc8ef5549859e02ecaa456a98dfa1cb2b53c6791a2b1ebc68a962aad4b25e44ba8030ad4727d456e838d15655a8631b863f0bc55306a60825aad3f175c2e8864aad3b0bac6ed569b8bf217b480d56998cd619b45d056978b92113ab4ac5d30b96192ab09c2852c255a4e32287b707321cb2701c0a503a5312e7018faf1e6e0b6c724429398960a4ab48c6070c555a3e1fa83f706551d6e33d875aabbf09f4aef568d89864e32b45c0b72d130874b43c13725c15a16354851e8983130402880e6ad0707a4b40c26f044559fe37d8558acfb1b8436c85e2acf70fe434587a0acf3183c224566f8d7246220f8c1f12cdd59660249658acef067cb3ac26b039d275e06789d6ace71d042f1848f0af959c60f98749078944a637d9128acdf07b4018448b891615da3ffc3910ffd49360f9924c8e831d043a285e2acdb14845b9566b8a422da2b34c31701d5599e90d8d38918b11f44628594accb1edcb1756638f7258bab30c0b92261324e1738c92acbf02e4074565d86b62ff2b2ac5a50b425952b2dc6a90b42168c28c45958b42167c2ca5659817200c2096c0b52aa6444c09695988b2b1d3c2ca5657915a594223ec5a50b42193c23e442b8b4a168c2155655815a11fa8f5d1eb2ca1594e0ff8596aca316842d181470a35593e23f88c5a20a2312b26c05f0859023e047910aac97193c24152cb806a021a401d4d3259615320a0c14302820514401564987ee1bf43d04c6f818631bab23c0772c8d18ce31d86330bc542f600d802901d13ea685e82a69acf3ea47d684591acd3cfe7218e4b08aa3972796cde9068a38526a9cd531e5a3cfab23c61b0899354e6ac8d5108aa354ab22c7030abd4c5e1db9316ac874a641964ecf9db23b042508eceac832d6c2138b888d831b0435e87a0ac7f1bfc3d086c10ac158f635b86b50f4158ee13083df019e082ab1cc73f079147b60bc81812391322e07f91ec990f322c643825aac6f56e43bf8716ac6b1be437b85e2ac6719e44935631873648cab17c6fb0e4958b63218cd6a9af0634a6b531984ca4c62b13c6352c4d58ae3d792aeac53124427056278c7a4542b12c7b10ecd588e3d592af11a6235448a89030e1e1dfc34e562184da0882b0fcfcb20660d1478b408d8aa601d4227408b8df6157a000c08d0002022ab0ec4492ad2586e30b87a0ac3350dc3255393a7262c5ab0bd18104415856868873d0a621d9ab09c283062158168cb8310abfb0aa4b0247158c4e1c54adc55138126544a941d2830711173e2e7826f02fa57f2a10c53f284214dab07c0710895583633c95b8abfb0884a1496132301516e313867928b64e1241dc67905fa20ecadcc7ab2b71551615f95fea0db19dc3d586270d3a240448388b520d95356a6a8758aa5f06740e64169808605a299ac2830bae174499a506d914641b22e7c0dd01c613f413785a722764ae43c2878d0f72139427b84c3097e48ac2e7840525fe434ca97806d02f6584aa97c40501ba038c97f90d32c1a57f4038817aa5ff175ca9752b186220c622e7c78725fe1e3495885ce8bbf2ac41ed8b168b9f173c2ef85d1005a178429586e50a69177e07080dd01c6434c0e795fd02ea472418c45cf8b9e177c3729544abfb0374afe81cea5631e343c292b101ba038cb0a824b0382583ca1d90d3081214dab0ac0dd2bfa584e15981d0a563094c15992b0ac2305f4111560fa226088ab06d3832856073aa2dd45b0d394b9e13083df019e4b9ab05c65b0929582636f876eac0f1cf44e255bb8f5656eab02c2ab0399580e36f8ba4ac03129c25482f0abff484c94d941d91462102214c42919f505ce2fc941c82db05cc002816cabfb038487e4ef78f5e3bdaafdc4770cee1e9c33385870e661a5c4838867114615cc11b84d0abf342b422c908eabdf1014af755f78f5e1ea45a555f5949e57ce5a3858b16750c3e32c830eabbb17e4aee55878f5a561aad2c2652b4954ae37f952aaaf71eacabd55118dfa5442a80c6ff2a01495633d92548a4f1d0429347198dfe1c62a5dc70729754cf63a2933ca65f0f8499748ef88b223ba2b4c5a10ad1145e20085168993169426452ef8b4a4bba66fc7a519bd4ade1fc92b6a18f56dc863508bab6e422aae1ce291c3e115470e549780da525a5aed5c329a52d6626d942694bf2d745ac858514bd57be30985e2a3af0ba47774ef384ce475a701ce0305d20b8c7794e039c060b746ef4ef1abde3bc2af8c65709293f067ae8fc11cd157be17582e105ce375a778cef11bba0b747004ef185d23bc20fac0bf0776055c0fa55ed8c161a3aaf5c435260157a62c28b0eabcf092c2bd486f918e))) (q (ReplayFast.packedGroup 6 0xf3c4af4409818e250c201899323f6256401585db05a64accb8182bf12cd101eb97849f2bf51016134811c8807100c2038987080a254c2c195b68807101c4c387a923f62564b9780c7080628144a14403880610144a980e10cda25e2201c407130e1ea4202895312c64be44c1858308061d5c27a892c880747ec4ac83f312c6101c4c384c90a8e10144a992f91306160c4b88c2d131e54344bf840308121b2429e815f02fa25344af826723b20d348f249718f52167c47184f591ae16c2264c407130e25e42c684c913161ea4202895312c647ec4ac92f913063cb446788d11136243494e875d12fa0f2c27a84ed2e12250c4b880f1049a09147ee82690446031c0be811901062532796c40729f6261a502c0f711cb09a42dbd3270b6913262038987080a254c97c89830b06132409b972e8a0f19e48fa44c9a3f6256433c972d1285101e20384fd13161e9c26491fb12b25cbc27f80c7128619a494644c9880a254c264840792f210144a9937d1316199cb9780c7080a254c97c89830b0e47ec4ac8407213a11dc4be84f109e613ac4c5894312e21e9c9cb91ff2e2d13262e7894d04ca13fc4a1440592c647ec4ac83f3080a141c4c78c2d0f4a151c2db898709922814472885d24f928162d28a048993132412f894d1e5a25fc0cf97289e5b132411690810a0e263c3d284050a8e47ec4ac83f312c630b4204840712ce49344c185a111c222d42db898729b25c6a264d08112c610242038967249a260c2c581dd0a0e263c3d28c2d23f625641f984050a8e168447188670ae2488c45188e71e5a201c91084c912fd48860c29728a10310142db8987140b13944be4963880e102439a970e8b6f10142a38507131e1e9461691fb12b20fcc20384090b3e098c2c885b5119e235c47193952e1d151e8fd89590cf219ec4c584e712f9141e2028f2d0a0e261c3d485910b6e260c39981dd2a1a25fc131859f23f625641f985b5140a233c0cb88bb12c615c437e854711be5a4c33c898a9e5b47ec4ac80f701fe250c274897c8b6f141c4c38407081249344b385b712bd141e0fb87b90b763cb2202c5072102488420284f5131548864c382630f5225e42c991fb12b2101c204897d0b6a233c468889b22b2243494e929b130649344b3820b09565c52840c97903ee00ac201801d080e56aa202c507130e098c4bc859323f6256420184050cf24cac333894328b213bc4b8909108aa4202283c97923f6256420384090a0e0f5c4b3924d244225f4278898b265613cc4a15221930625e42c991fb12b211dc44e91268a0f25e4910898b12f207dc0158403003a101c28395ab81ce24da910d1fb12b24cac4a1922109e625f2910d1fb12b24cac4a186670cf21e9c2c98403080e10249108983249a259cad5892d1256228c48192550d2e140c4b8845520f547ee18991faae5f100c20384c5126e25e2b96c26923e95cae0c583f110264c52b94c4050812156a405c80b14f15c9e3d781dd02c63b729c7c669271d3cb60178403003a10240c185369ccf3cb473357258cee4f72b86c0f90cee49daafdc02b003a03a29bec7bb23b930b620284090dda1bac4b18c2d12fd4bae46a92a18fda4d9a8ffc403080a424422b9080a3f70c54b8691fb0a1a4bac8fd89792e1a25f44c5867712864a84afd937d120e47fa9bec0f90fde228c08e922701a211dc9be55fb88061014130826512a6253405284732572187c4c995fb2b6f4be44c152a181f21eac3d3898f1326192495c95b712a601ec1309711023e4a844c157219136489a975d1fb2e1a143a8fdc98b2e1a25f44a191fb2e4214444c387af04d219dc07c8403080a16e446a87ed12064bac34e5723833e156ab90c4f72e1a25f44c5897101062534139840527124da44bf906d131d5c7e1399368a3f7250c4c5970d12fa03e48fd89872e3b09a408f97198fda2354b1551fbae1a25f433b80f92e32047c27b87e70fde25c444d890723f656e44bf898f2a1b1beca86571b89ee25c2b8cc26104ca254c2e7894cae2f241c3f7811aae2b0f5c9c757138f6a16eab88c407081231e2b86c68d2e195c3e4b38733249a260a9bec98325f2254a925c42726fa492ab86c405080e0444270570b8496090c1115709880a101c34084e0ae0f3b94b82d0651f460b747924ee5ae0a3b947ac570585b20b9c7df52f983d24be2b81d36724ba484a86fc11121bd5c0618a82d2adff0d5c78356fd8a86447c0ab8e80adf7190cb3252cf87364b3ab7cc66723e952661359340a8ab5154a4c56f79d663ca41ad906aadeb099c4ff56f38c2e1c1c9df48878f5e189c4434edd84c6161476e56f18b22098c8f256ef8c2e1bec9df4c2b897a30aab76c18b07224d1aa7fd55329fd5bae76b8e7f068a3a62b74c35106924182b73c7b10e591ac62e586b0adcb470c0ad90feadc72b9c4ff838d157955d637d9574abbb1e5c3c4872cabb7576caee8f370bce3cd236ec6d70dba178ab70cf510e1a3d52a37d46f21553306206860719815b7e30b86fb08a15b7610e9520adb73a0c19f8f0aadb3011420854438bd6181ca2156d78352114232ac5f90ca95b5688f9120ada7067c37d855cada303e48fd93092c5513261f984c924a95b3e335858f23e903f607c80fca50f4a1ca6956cdacfa58baa74c26929d15b2e2688aef0a95470e38391c2a7df116c9f79292a6c3) (q (ReplayFast.packedGroup 6 0x258a4cfc263133d265e2e68996a5831e9c96052bb87aa4e3a4b3c58712cd472639e8766a2970434a8950c1a87603b2090c6170241023e0cd808e898302e42604fa7816e4c5a615c46118553e7e0a7968e9de3007417a88c12391380601e95e299bf1e94a73499f8f5243024cbc5d52a1508262c58208932b099c66f4827808e209a4c4c3dd294525d61f8932492db1eb49a7496987224aea4a7c393291925166d882dd1ad5248e4c8858d12e903b614288c101da0afc491894f0d463e94af080c7026e42f427e84f909ce130c97f8f9d1f3e11544a289972e0626524a7c2f7026e5c54491c0ed079a2572409c0d30cd645223aec7b522950f0e4c6970f12c103b6143828501da47044b24367a37a252a17bc8c105ea0c62076c0ed003600a41b380e52de62304142875d057e38044a880cf128103b607684ff06ce0f0c17b89911182248c15f83171025248e4a7859112d103b61b396f3050a03b4af04813ade626441428fa70cd226221b3c367050a5bcc460875d057e0bd4af080e1063213e427386a309864bfc7d28f9d1f3e11544b6436791821d7415f96f3050a57847d3836721791d7617b896487870bdc4b296f311820a1415f8fa286cf0a144c8866d1de219a40708365862e267a17bc287050a0f040ec81e7287a4c9cb79899111820fcc0148283003626044b089510b42162c17b894101ca4be406788131bea0d9470842f7850e0a141e081e712a2264499389810b161684a1e896107861cc4b79828325065bcc4c8828505ee3e9c334831713110bde46096f313220fcc14382f7062e26243d386690eba3f6c1b38922ae2b0a14af056f393220a1c14283df2de625344a853158b164c52b88c7310e661cd4a9f436786ce237ab87c28705060e644a95709930a099c4a5561184d65842a1ec28705060a141e183c10f1e536a941cf631dc60b747bb4957a17a4a0a460c8c1130a255c189943cad27034c4ba5613833e022aafdc6df0e553c3674283391e19577e20b84c4ab6f187c15d543da87a255cadb894112f609a414294d311aa1fb491e80c726cd50f64ab83151311395eb1c83e29183395c27f89571cae13f446085cf128250f44c495b712f619dc4a58265010644943f7890723a64ae44c8543d9cae13dc4b65283850a32da460ce5712ae00a4142801b01ca4a0c9b482452bf6584c3c883e3118250f2941c01b2e2200a40728287050a5c3c94195df2c720facb4955df87c6577a941c28705060a14125824d2505577eb4997092bbe5c54b0997178f221db2b8ac2870506094c9528388ae23006c01480e5050e0a0c14285bb2e261e143c48311049a0f241f4943cae1f13f427b802300364edc1cf9334abf70a1c1428241048a57ec1e45709850a50f6a1e95e0ade726441ea8964ad270a1c14283c107860934afdc7912c25395e4ab8975062a395aaefc28705060a143c387890712094c18845478bc217442a34e5786261774adb8029093242f4aef89892bf64ae4b4980d31cad5a4e49f80d51caf19acadb8e57130211dc4bd55fb8f6a1cf449b85770a5a1d9aaefc9890cd625040698e571322034cadb87a712f619dc07c95df24ee2542aefc67701f211dc8a4898104ca48ac4a587850b7556de088868d2c2556b62738318ab5713f418c5067a0ce3c941a28fd6aa631e9c3348758aa1b0a1c74983451ce94e3e3d3938ea64f07cc99355098d0e0c42a3ac26f04411d860f383e5044d1d7e3b087730ebd2186213889b1166134c3bf94748e6f1a34aaa43ad83be1cdc1d682f1106a2182a7bc01d0dbe1e3cb138ba4a9b30f141e092458cba4ff24f6c9eb0cd227b25b0c0b9248929765b08a5d0b162d5aa64d6f3246552061f08222a8c3181c2f6862ca8b71e5c3c48724a8b31be430e4633803a1d0c3a38632a7931824aef539584c609844e35327850e0a143a483c8a5f309844a0411984c6163c06881189b3716443ae4d939b36364c22c90449b37115c22a8d9aa2333c5c88c9030a51f0f8494752eb8f5e4de2808c45920214b9671484551c3d36363db93c89b0f361c22a8d8ca043115c22d90209ac7358c6c752c98dfa4dca946c2d3247949f6262850c907320e446d4d1d8f6e19143934cb79a3a32da7d8c45b1f61488e3db8318a443140418c51ff8cce4f6a8fdc7b92a11476646a890323a5449e37e8386902703dc409963a880700ec201505581a64d9a81fd03f20aa411c25090648f871f0c044498f8f56263a84ec18b07224b9495d508184d253a406992c89e5b058c5394c2d87c230b25d6c5e9175a245a703c3d929ed30b63d9928e983f1eaca2d4a4387b25322502c2a70575264e33d9530931f189c3ff498b84d6087c4c3c24b03a1260e284851312ff041c270497d8c921caa4bcc39d1c0525c6213925492cf11dc89342df85be0b9416c8e0685bf379c16f8ef892c709443d0495f85d23c8a4acc0470bf2128460f8a4292a71bf41c1494d83ce0f024a1d2eb2c55227e825845520b9176e1ab83551dad151e9b786e489eb3f2c1a290328993087407244098dfa5a4a203c5f12901100ea308088879f1e3c3c28728841f04dc49b402f8c1256b2015c67923f100962c0889e803b5cbc09b91fb0632100c4c98025003a00bc01584072d4a1ecc4a197112e5e13f44c180c7130e139c134897d0812254c0ee8585041e0f2c3b6873f12ce) (ReplayFast.packedGroup 6 0x1e2c118876c8ad3334c2b18ce2846315a411885050b561e642d483cb07c22c6c58e8b2315f21b7c68e839926c22b722b4c4cb046214142d48b1d062a141454989f504ce0fcc28287ad0b5a0c5c4c886eb031a2c644df80ff0cf615a498549918b562c6a265c4cb04ae56742d385ad244a095c89944cb9322132a118c5050b4e2c7c11889918a0a16a4ac142318a0a08c44c885050b5227965928583163926462d38b1e84631d341188505132243dc2988c391962338c02385f9226e21c446485990ac6334c4d0d34b1a060b7463149918f261e2c4b6c5330ecd194e61c8cb118fa338c4ac8cd28acb06349bc44cb8a0a291a118c505049209444c8822114162f44535879316ee1e2c32986770f5e1d9c2d4850514ce132c5bb859d0d921b7c4d08a6d0dd62f7c4f28a3b12da56c49a2856504624f4a51dc25704921e641c5838f147657f41c34bdf84ce0e4cad84bd19322302c0ff8be89417302c12882491322088428285a714d2095c2d689a102c6282c287813b039d2dde28285a70b5229bc5be8b730b1629a2537cacf14de160c5334acf8b0a16445bb4ac986ce2b3a552cc7d068630e2531c13717dd268628285a70b5228ca4c8c5a70b5a4fd24abcced06b630ca448c891182a2fec1a28bfe9123224464083431891194e28285a70b5216b45b48b6b0b0a298a282c6530a0a169c2d693f512ad14162d485ad0a0a125466984a71a05263600a8bd092f717a42f68c4892cb4b74639495d8b1a2a92282c79d0f26194c33089570a0a257466e84a11975257625684a71951141602885cb21ca1414a28495792ae2fcc2548cdc92af12cc2538bde8ca716a42d691631a0612cc5f444cb8ca6132a4aac6df237122561988388896b077423b84b5112a226c45d84d10efa15ca4a8c58122dd25063d383df0cd2366a37ac6f522b51bfe73682db1f89177610d8e7c821f042c08793228ba3053cb6e44c98dfe068c2ad43c383e61d2467883c52d8208a4926436795922b2c2c38ad08047008c4ae431f8f7616ea17bc2fb0efa49e2160c66d04d25ae213cc0cf2501008e17b802304f20e2c160831f06ce0e3c4c6431f87160b0e322872a85830e4c1c683c284f30bdc4a085dd00461744142801b12aa42f426482b3056a255c27684232bb6312c1fd803b12a2230414382c10586259413c82dd1c3109e61438279050637546ec8deb00ba181c18f49659bde0b7473644c980461324716495585ee139c2ee4951850e0a146fe8e0d068a375a4a0c94105ee177427396928993132497c492386b63a4a40dc6fb0e510c8e1718f60863f0c8c62b831f0642460a191c82b21d21f2c191881a8d5b23ac62b835f0d591326011892301da0a1c014801b05b60d141ad8e0f09925432491c287050a3e2477783451f3500b60ee9314804725042ee82f7124625442ee88c1005a008c014801b131a139c84096a492a313c44c2492385ee177427884e71282261400d88c1005a008c01482692d4a034c94287ed0dbe2354491927f13212526135921902fa261a49fc7af0d39202e290855a8d5b18b435680888bbb250449f93270bba26144a882691182202c06792850fda2354989899112ca1cfca9f4947a2b258ea405c26901da0f2c46080cf10164a1249fc955264e177407683cb118224fc4a3894904c6076c15f9213108220f446b885d24f21dcc2dc4955a64e1774460897b1342255415f8261019e484c92e928492f74c9c4bd88c1057e5c0c0678950a64f17744a0932701da0f2c460897b13220f844b282bf2bfe484c23a883d24f6217499b8980a64f261413480ed079623044bd95ab12ca4c9c4c0936b2692233c46a915f0fda484c1719366ab570e843a683e501d9227644e89668bbb230417a95ab217a1774014849911820bd42e8801b063214042118937005a008c014801b2d49509686981cea35307a48d4463d80ea509231ac63d0c6a178a973c58b25cd45c60689170ad9f1b7c3d891c8ad9b16348b756af84da0384a40d2bd044146b60f39480a35309b48d44fdb84d646b410f4f8b9f163c0c16e8fda976b145c5da56a1821e00c2b47c0d901be434a8f0c1dd04c65aba5dbc26923c11bfe2ac93010dfe0cba217cbb7085d59f60a3851e87730ee41f35673872e51cab2cc18b26f10bfe33d82feac6b2a345588ab515561d6c55b562796562a6c572875b1665586e5148a3914921d6c52555e384c65b3aae7d13b04864c728f8c58d2df121fe13280830c6347c4adc462f90fe00ba2dec6310b7a18ba309c6132c35569e8878cbe8dbb0ab4188401d803a1b72ab2c01d2d99545600e96a0aa270074b3e550b803a5962a73c01d2ce51d0600e874083e300740f851ed803a47b295ec01d2579534600e9626a9470074b1a5257803a495aa46c01d2b9d41d600e9074a87b0074ad3543b803a55929afc01d26bd4e3e00e9514a71700749c55371803a4dc28eac01d23a905ee00e817aa6470074991533b803a4cea8a1c01d2285463e00e918ea25f007489752d5803a4b528cfc01d233d46fe00e91bea22f007488b516d803a45b28a8c01d22a1435600e90d4a1a7007486950d7803a435a018c01d0061178e00e85e2a70b189c9c24961803a43b432e967c86cf0a1c141836712c14d3e74083e69be30b741748df0a64b37541718edea5ff3d9416d8dfaa5f30a14a684963849e))))) (q (q (q (ReplayFast.packedGroup 6 0x4431e844c8747197c06184bd09310d86008865912c10c965428a6e84b35b0490d42578d7631a2128c1dd1db9092655b8427156905be01c935d22d200e45d3416d804e0b520a0c01525e1004667a80110f32095c0b6814108520a341c3879d02de14e428a816d0f3200443c5872719f616749908abe84632ae455d8583158105be1d1816d19f610a4605816f002208c424f85ab0b5a19bc1248cb10fea2f441b0886b21c200bc9e38cc4849305b4008879904ae10a414683870a5a00440b6878b0f321cb4605816f074608c412482510b52130c25e822117d215a40ff8a83072228f20b7c01104b2095c1248251190e00443cc825702da0504214828d070e30e40b7876b181505be008879904ae05b40a08429051a0e1c67d8c390bda504c1a793a5104604fc3fc942318ee1aec0b74141908a050461c85ab0b520c941a883370ff63202192c16d19f630e442281410f3200443c587270bda08c424f8325197a1c3455f4845828205b467d8c390bda0044118849f1906324402394c510ea20949d48bf718e11fee68785348283050461c47f58a6e4b7463e465588b61952329c28d0575103e3fa940482df501409f832f18ed05b62d5823102da105c2d48845284204fc008865325ba0e8c229849f196231f46058339008a103c43a87fb02de0adc33748458ca64b741d1823102da105c229849f0a62344c3538cb118fa342419d85f5081a21c447d86d30e9e340a329c23102da105c229849f187232c4a1f886b220a268461c85350a6e08c424f865319a626449ec93bd18c60ebc68182e719390e8e008825904ae09241288c8682db004412c82570492094464382ad07463314628816d1872340c605834f0086019413e83fd002216ac2d485f32b92207441190e10ff200bc1b08c7d1a1e338c0a390fb02de1efc0fb81ff0cde02a4a208be882db057c15683a3198a00443cc8257070e08c424f8c390ed634241a885f7064a05b4658479d8022096412b824904a2321c61c876b8a664314118849f19621dac63e4793871a2b923b5c5f9066e0c92337c25904ae09241288b768b4f012c0c140118552004461c43a38b5616b4b3c401180220ad467d40118022050611884c31a060ba45f440118022057c2f68231093e14dc65892dd154a0c92008c3a30282302c299801127e632c422d8bcd177d00460a0861f181614cc00885ed28060e8c118849f0f261e2c2d382510b5a1dac206886d11d618ac34888af0f3a1db4337937f0a211e7610e81410f3a1e4c12c825107c6502c18883c906324314a9685d08ed70504605853319610e8e0a08231093e114c20b82b519f631443b5870b0dbe0e8c422946111e221cca1f8849181600449f58bd8909308c424f946111e221cca1f940302be282c29b834312c921163b5870b056a33eca018231082e114c24f884487471dac38582b519f6500c6288231082e114c24f83a3108b30a42f592d6874733ec118849f28c20e8c478476b98720ad4118884508a613e467d8c5109f6105ca01849f0ed60c641cf82f506be0a4441583a390e650fc1d14845856a08c420b814104ae1e6427d84f90ed60e7c1af8389108a0c643ce8259252e0c42422c5a90b56343c67d940318a208c424f879d04b207dc18c82f506220a449a583af10564f641f288731196302c3a68bd114d616623b5c23109f213ec20b879d04b2095c12480a50632073c8998311269646bc26246d58c72178a1d1c3a3192919be2d385a914ba266c2c2858314c116762d485ab1122343c4ab8c048a0b592c007968482db340c3c587930ece342411884170b5216b43a78c0b0a5e05b4b20856927f214120b6c2310b5616a45c884bd0ad1050615a823119f631444bd814102da16740af8043098608c424f853d25ba2244192828b197a32ec63988210e9e1aac891459d99f625ec628814102da167460587930f161d9c9f58c9c8b3b08c4261859d05ce345a2cec231093e0d5c19283a385ce32ea192d4c524ca303a0b6cc51028209f467d897b280608c424f8c4902da30a41fd832518161b541d1821d18461d4c62382e1183a4d2c618864f103221ac47a890b081a19bc31386cc874733ec628814102da0c9460587930f160e8c4d78c22874731242ce87930f160f2c3b583a28dab1a9c3548d1318650e8e29a8c230f26169c12885a925ba344c61083c50bb2212469c83a3183916763a6875307d6308a192cc29189225ec118849f02be14f45e892dd10d621d44388c21112221143fd88fb028a1aac46c83250da607dc61f83a1276105b62618230828333ec4bd8c3902822fd41748d1682830e2c5f48cfb280608c424f85a70b560924128859d002207fc01f815f06b6088487d828b001a05140a1881d1046208487087f90fca23ec802829502da38041f980f704ca25d40a08a7b1a961b524d7c76707d526b64d889ad0b0626ba5e8c5eb008a44da5e6ccf719892dde6438bbf0366302a536cc0f0bf24994a624a6b9956158c6544a6781f219dc9294a0b808631d2457c231098a2f4c5f945058a0a22bc63682e9141514165f98bcd17c20b742b193f08463169c2828231163d282e6188563186508c62d485050462132eac18a46846314142d489e50462132c2828a0b14772c8c4fa83931565282e3c9878b186908c62828ab30a0a16a411889e4932314c42b442318f26) (ReplayFast.packedGroup 6 0x174ca9d47698f661da25e4cbc913e552461ec83db14a951ce19383e4a8d727f45a294d7166550de4fa8b2329ae2c6a75bc9f501633adc0585423a2d20e12a02c3af065a176469c540385920ebca00d16907114fe633085e2a7eb14942ad53f38f561c5a9f8cf532a8e42ba8c1c5fb0ec6266a3a1c3c90e86460a9f0c0b909c14f4e5298a31071e28e2900cd2b2402392a0b9c1b302e54f1e00b8422a77b128484d53b18f2e1e2439453af8e861d1ca8a539d87ea16b495bc799256d211e9f0884727394d763c7935ca04740746c78457204541be8378a3ca75352d485553618b225682990c65d26414d763309168a6ab054c638534b8e925242891c21b2245492e547924b152d19f633e95132a6543a600f90e8a683096c99bc3770b594cce00a80e8a64f00442285321876e0b4298acabb0d962d1297ccb1715621b2c58a52f1adbe11ca96ed1cb2daa43fa96bce5d0e1a3982889c011089d393e5c889369c7f45a42d643479e3a3c041a38e749a4b38fc692845b1c9d3a9e78d91131d4d4b566d892d3a0f6116c85552c98f62255a723c6512a4137866f08dde9c7f38fc72384591a45132611484c8896b162425a479395761e4c4fe52b78e86178a94fd29f0e06178a655ccab16893126b758c492a0a3d526f0cde108aa37aa7c4cf8916994a6621d861ca50350040445279ab1a34aa932c4591c95413e572904f1689497627691caa4a72c4404189fca44b2b6c58a935513e5461613389a4a3071d1c2f143f987f2184c8b24f419e8236c2722ce451a5545b67158e21094e389a763cedb1d82116c6a24eb787222b72512c66d1449350e309844c9a7f34fc75f8d4308ae3b1a69fceb708b6115469f4eb79a7a116475b51698e0a1c042f1515b85ea23041fc82c7076a434c12d51438e8207c60f8857ca27f0b542ec8332a25b0bd4460868b0d0e544ca2d512397de03a40d58990a22b196c2d64ef39de65212889c3431f9d43f638e87210b593c567898f1908aa3c5287bcf511e62115479d50ed9aaa3d4422d8f30a1d3009c0d550bd8b5a0f2447a87089bfb236410c82131bf942561da83e2a0df0ed412d505195b60e3c58a504f872227f270fcd1f1c3a115c70f4c3180ea30c2825c0bb022540f652883d315fd3ec6804905d0e1a41826d4c4d522c135ae22d8d6a9ad342548378da508aa36a26b3cd67207a3ec46b4503d88aa115c6b649ab81aa034c4d54d95819e29126c9cd931b2a40f27e5ce5d2a86390a7e3c61d22a13f1605b94d9059d3ece05a80e49f5328ac49b4f8995d60e4450148ef91de24ca7a0c1b31da93a366b581b31d193bee14680ab04b643544b24ef58f621da276ec24d048a088a749c78f0f0a1c9a68ecd1d1489383e22c94c29c0b57a45224e0180a2130ca284dfd8356096a6cad04f08b636526ecd00f06b63a7a3d0d4a30f41375e0249599263e366e8698a6a9a9713842874d1d87be2c5a68bc4c321c9344e1ad8e3c819b017430380cc9a170d4c7954d09932203a2322c6450f6e462c2048d038c320a9a67dd2bd04b533de0a7803099eb04cc092825a99db33b46f685e71bd533b62f685f31cd1338e1368cdd83ce0882669c24d04a60572662c7b1197b45443b3436186c2544a65dd71f0a2132c6869912c99570e3c5724ca983e215ea64ec34f06a63d5264ad3af13fd324689383870c1a192a643c7950af9320e2fb8d0a8da31aa43684c818f361e34394459daa26167263ec0c1017a24c263bd145093931ce1ad906098e323d41974c39987231c472882db1f6531c616e82e91c0931b632d849c91bb1d042be463387ea18cc2d645c7a23e486c68745058bde193c1ff85630d5223742e3888d115a1412634c2e718c70b9472f448d83e2123406241298252096a628c5ad0ece0fd41f34c49add60d6c623c3431ff530fe1a1834f1f9530e66f08f4105c63bd261acefb1bd20b8c7ac4c33897a41d252dc5910b06296a0f5c1ef03d600c2618c55725a530a66cb8457209505ee02781c1038e26440bd80e704221fea611c3f7033a096a610c39b2591307613688ae982b0e347e3448b8a42122a605c3af223d05ee0118991009e05ec0734c05a63a1e1c89d4b598b5a00445ac4bff833e07425fdc5f929892fde778831097eb0c04b604bf380e601bc12d4be982b61b146204be180be11640d9803701112f661dd825a97a74db40d0852a97a3084412d4bcda1ae2efe0c0942896cb02fc12d4b5596aa2d4c3368b64974f0e740e94b918932125c32d857a96ef096c95e8a7a954b1bec396463daba63552008c0110c792a1600896728c270044309496180222582541c0112c8529ee008947294df0044a7f4a6b8022526252cc011298128f6008954894170044b5b49b1802259ea096c011025926be008963e93430044828499b802258624c8c0112aa51b0600886c092f70044b1e4975802258724b2c0111f51255e008964892630044889490b802250da397c0110e5d23d6008929891b3004499948af80224d02448c0112285056600881589093004496a484580224ada3fdc01123091fd600890fc8f8b00444984619802218623d0c01122d91e7600890ec8f33004489f478b802244523b5c01114b10536008814c8cdf00443e245ad80221e8212dc01104b516ae135942903a116a600886c128d51676a5187288ad3004410894728853)) (q (ReplayFast.packedGroup 6 0x5dbe164976ead3b16b430987089dff45a41c143239bde0c8c77f4eef85c20b9c7775547826e3802508c4c3026e144a506ca0d0cd22842aa1c669144d524e32c865d0f393e667cc8f1a9fe7550c7f995471e3504cea498b20824b0494099814caa873fccaa1969ca6d74d6c8a9d15322d54b9e33487a725cd47a62c1936b176e233c11b88bb23d15e5610e8e468cdf04943375793a2d64a2607c9288af2330fc750578f816e5e36182954aaf1714c49ba51f39df20b847914ef78cf23bda8b7d1f322dd5e2627180eaaf0f240cbc0458b8b162762bc2c6fb19ad5e0e1ed977faefe474abc0c6690d315dfe3be9530aefb19e49ee56e9819e29e2788d6e91e460d347aa4dd99bb23c42819cf1720120d5c819577bae620cc27f9ce1b1e220ba48064fe1828a051c7f94ebb9d763cc41a18fe0aef33fd476883431e9d5dde1728e68aa7f3974a9f90aa9c7338e4834576d962e2c442c18b0e98d31104a104c6398c65db463457759ea63b541a18ff8aee71ea41f6577180920aac5fb576f9de254227e3cc071f8d55c6ab88f309c3339b470c8decaedb0bac4af576b9e961acc78357698bee42d21dbc3b707c928b633c867714595d9ebb38ab29fcf0dc41d8825a9e0b3c141ab833d1fcd3c1679c83411e095d9e59283dd148d5d967588f26aec71a34ac0456f83ba15babb0c28725791e363cd878d0e495d7e10d821504b54d763cb935ca3a317248e854a5866252944d0573182a65cc2baed29922a15d6e33f861caeb31e3ca1856a98f725aa2babc6fd0e495d560f496209f9b4d7c2704f19935e544a752cea51e320d0c7e65753a22a1252ba8d57d0d763e960ab81531f4a0cb2ba7d11509355d363d88726a22b195c88a41bb82c606eaba5c7632e8d5d26a4883df158105460a885a68a77053c29d49af8cba196487e469f8d3e26ba01fc047007d52c625784ad2961333e26a8ccf288938fe1fb8e3eabcb396c0fe8ed09b930104af2403f807e010c6e457478f1e1e143924a0f8a1213846379671141d1b1e3cb87910d8e4d7aba2c5d50a555d0e8b492569d633ac41aa833d1d353ac67ec83431d6159eeac4803d1bcd2fb601c8beca3c316148f04895833a2252096c0b3025921e630b8878a6ab09549aa4acf8b1e2b3a36ec68d0db94e163d59384932f17644cb55758d8659ea245c7450915452e0cd914a8347068caba412180ea0482051c09d012e028c011803081570a3405552ed8b464bb2b95c25f2e550a4e13e8292825b007c09640fd84d203f277bc58f1ded585e13596169d530d541ab8ea8ae8333c468756f3862e008cb79573f817602fc4984f0986ae0d047844a97952e4f2c54f573d964a1644523573bab0e1ea45a65739870a547486a5423a8460a0c1c042ffa2be226c17f929b057a11d433057378f5a2d32b9ad315168d5cce1c08387050e45a292bd51d24ad00965468aaf15722aec0128ab499032acc591838f15b900763d0801d1901409e2519026ae63055c12d4ceb96461b2c59241ef804e07bc675572fa7a25ca67568f2306863f52b8dcde709563d12b8ac7a50d961c42b87c6e3237d259e5598ac112ce2ae2b7cd0d70ab95bce8df93f8add72a7cb73cae9166e1d6c59756d584ce27d26d5cdab1a4e128c6984dab896212946d556b98a6e0564a1056b78b1a163c52a53818f524e0209cc6fb2dcd04a609c8128a53f116492a499fa53e16b21ebc3d7133d5a4ea519602ad0b1ecc3b6567b87660cb2b39c0c1092d31de63b85e2ac97036406f8030ac930ecc4d04c1d87d630741f25645857a5702b21c6df2c061e3c3b44e57865e186672b83ea815702ac30c5641842a33d25adc6132225298667183e494bb05f41f5467d8cfe19f252dca5d14b629842c28b5a990f093c643563f8496031486a563da92228c2b0ec3d3146157861fb90d50062096c0ab838885bf0b7caf05619962e2cc45758b390eb62a82afec32f287126be4d796450bc557960228dbcaba71c0c30e53f583464fd2ae6c5e325331c0c94c4633a94618ca7d2c3f504b53d9636f96248ee31dc4173877105ba3e923e3c7c71ab53d8e03a819f08a13b7e7b28eea847f181c11f8c569adf3b7c16e82e71ec51f1e3e38d6e9f233e4478882dd20194bfe97f8eeaab5754fc72e4e0b808e510a6b2c2dd05d2382a6a4cd651a920b846a74d6585ba0b9c6b24c699bce31a471a47c785b236722fcc5f90f8d5686ae68fba9dbf3b7c1708ee29f333e6416c900c9ecb3d9416c8f76ab3b0f44af0558da1a600c40a681d0ab0719741684f93a03a38741718f92a7930ff49e455538cba16b2631d05f18c63d4aaa4cd1f1a9a0ba46c7554785ca38aaaa1c2e705d2386a85fc2e9203938c685f8e30a6831edc392879b268154fe1748f509dfb37ac1718efcaa770b3c8748a3ca6831edc3929665268142fe25590be9a4b34946b382e31ad14d063c78974a66f4cdc1fb9321076a4d02a99d647089250ac9b6550da386591c980533787ee0b4451e865d266d2f661fb8bd8a3af35541748d2a9bff36c48558f53111642325ecc1a917b244826edd5e51bb60b8c8eb4ddb9bb60b746ff5505a062446c78b53c785a20b3c2e593c6a9ff4c84a4c83f50c2652641da8428a9b3354c6b482e91a490f46a6083d0a98b007c65654c395f20f5459254c187be0f4c58154b580f24af2a4cc2d1059e) (q (ReplayFast.packedGroup 6 0x2f249124e4f893e393a6ebc0231bad10be1fe842e8c671edc31951838eca460a8fcc28528053bee1418efa950b099c8fc4569848215a21fbc3f715094bb61f892ecac931e44b2455cd8ce619d440c45238a465732c03c34d21963c3a4d1c9a30b71031612582530189371670d8203040237126ccc88b1b3129061ec83cd14816016a3482532671600e15495a106314fa600b93e8b0035e342d657ff879a0f6c58157d1830205e40184e9fa81e548270dce9f201607fc70d56bb87b2293ab0ec14f21964114195552f848e3ad2993cdd90631466e2ab825a82db05b42d65165a2ca0c6275ad18108e64e0c99349a384ce268a0abc32f065a055c8cd46538c3e01ec3294ea9852e0c62743d61d155d269e06989a69cef0c2c18c4e75872e54ba6ecc2972975342eb5d886a86b32a34be88aba869b0d6475a834d1a1639da1a6c34d06963a1a1accdd91d523c741ac8e74affb0254018479b8f0e1e6abfdc0a524e15fe613489b4afef143cbfac46709c15fae9eb97eaa9fb09a4a7e4eb5869e0d241a88eb4afe70e0c1c095a98f0e56a2bf8c2290a715fbe23984eb08a15fb615694baafd73c3c1e88fb1157d3d8e7b181d4aaaf0a7c1c35507ae620caa639cc730bb6541c73f4b7daaae2df24e9c56313a55f9e1548388a2cb45948e58310aa6f54dc52357e5afce5f9452a4a35946a28ca639cead18e63c8a51ac5810b1e28d253eca7d0a255fa6a478220afcf16242c98b40afcb161c526574188c24c02afcc02308c25d0428754b7821e13826a5d5f91b6529f62308d4a913f227c8204a778432084c3fd4a3f803252da517ca2f147e29f43ad8a76afc702b4149504986e60ecc2d64eab9d560d6c82457e187ea0caa1dcc3e707ea0ee22cdc8c90b355f7e0118bcf2a1535d622a8d748773096c1dc85acafbb14d4ac9852aa05350ecaf04b9b842e40a25becb7d0b122e6abedc0bb2fb301c40895593ab2614faa6dd1690652536c8d1407980f200c2bebc77d23e95f563d6871297a717546878bd2afa700ec0228d3487af0f5c58b57d1aefa2af2092d521024a4062012c02515655f3e66c90ff27990f5e58883d714895cf6b5b973caf9b27a42b28ab68fa31f4462b57cb8d6250041cf496389ba11ca1d8c24b07620e221dfc37106e60efc4b1825aa0b30fd41e8495992b24162baed0c5045214daba0d6a109c11b163628534945b28b49ee56a182165a8280fd01f0302089ab7fd35f0a19443eba0911ea0cf1e2430e50538a1a559c2844ec38882574a1abc35506ae3b0a1ebc3d715ed031606290d69fa73c7c7e9834520914116361933e877f096c1df977a9fb343541c44f278f225d724acd0531fb241144ac8f26a0c34404a174ad786ce2b5a800c1e90af13f5621b850e9eb7432c1978199039d0cf619e90669e13034408d4bb18cee2ec24cfd10f005d15d62ba9420867b3c247ad833d20010d064cf8fd506825bfa7eacffb067a3d524cfd0611faa0d14791479b8f1e1e5c3cd899e9f4b3e9419757c99e4a39dc0ff8ddcaf8f05f48d3465b8cb6453abe2ca8d153e0e4c4f34a0b842e34220b6c65d077a05b4505457f8e8215faba4c6b3279152d61128fdd089252d2ad1d5a316993f6e0be8fdaac7b5d24b1e57c393aa033c53457c1968e0f7c527427984d209e2bdfccab1575517e3d6945f0f5a1c3a214c4dd08515ea6008825b0852042c0184079a1a601e2ad7d169246541468288ab096cb02ec5b252e181c60374869502193224b8252bc14f134126ae4d58a56a0230c5c9b780ea9b0f40448108d86a03f430c1128fdd296935a66c4901f202d359e6b48d6705ba354a8d9cab113e60e3456d512381d603a400f91229b2b36544de472792aa1c9a81ac08304d246cca424b61897e2d823a8c75120761d4c81a474b877a1d2a6a4c6f92f511f1e6a487c6a7c302cc9f0501f88ae407aad3d5a7279d554ead789a898a7314caa98d38af7b033cbddca3913c60e44529558fab1e2c5280dd6c10989404680d90111b0958fe129963eaf7309148f682209b232aec4fe839316891fde3fb8d90ac17034c06a89a8a413484c9049486ab8f4cfc678960aa04f18749ce501394060e4c5a64f999f32404c2569026a05305e4108801100613e6680e9035094240a2294c529285d268e134826313453e46ae3901c9ddf3e647778f90af6f1a8c15d57b594060f544f857b38eba508280ccbcf2a413eae36d86e30bc535ae7dc8d6b1f55404e80c84a720255e764c880e69b23407480c84b31c3934ee6c8835b1a7530a6614904094b35afcb398497003e29623a5c65d0e9540e681c8e28acdf591cbce55efae620cba34fc19f133e1a7c3cb966f2bdd40ce346850e9e233c448195789826e5e227b1cf6308e55ec661884e0af5f465c95357ada14e3d3c1748e5aaf57183c2704961850a2582bd4c78f0dee5bca3fac285009e02dc62990d30fe9479e12291e6af4f10f403c57a58c1e444abd1c46700f10b2e1658310ac0b1a3486f81112c095e8610e80eaaf3f45a41c3579da9761124a158617070d5e66b60893698333d4c5fe8c1918d5390e1748e42ab431a34bcc5333889e007c99951f38946425a7d0d1f32b420b9c16e8fa0a3e747cc7a94c59a15631646d8579b9aaa116479d5265a4ca34aabccc11106214cce18b8449089e139c999525da4ba11cabcbc4bf01d1) (ReplayFast.packedGroup 6 0x1b4c6c08bc71a8d260609d923504e2460461180a12fe2186231dc2710276073c0cd92352302308c9c1824701420c5c31d831307d649d44c085c90b9a113caf786192d82142460384e093030fac1f1873f04e2073c0cc92352302308c9c180a10846005c29c82290c320b4c921939a8c7704ec13892352302308c9c180a1062614e411484e9189258d2207c3eb07c61cfcb1240dbac4a0faa050c533014204ec0e940a18a66028431d839d081e028429985ff28361b9435885e10d6e027c8c080db06260fac1e282d12b39103e0508533081e18ee04f961701c24e32207c63b04e249d436d86df014214cc207952d013e3d6c15a85ff013e48d413891812706091ca96898081b709c49c6805101b650924c0c31715764f44b9487650ec62d6c5a193d12e5252ac18983e32c720a14b608fcd13022d7c5ca8af515521d6c5c649818c4e2c4231dc0a10a5a14cc2ff873d1d0215dc8c084bd2765103e13892750db61b7c050852d0a66027c2078271035a48d48c081cf18460664197863b2ef23b447a790a71fc217cc9d2463b84e248d48c08c232706260431d84e9062658d24c0d23504e246046119383062e297c2748313145e161459e463b8c762336abc8a528c770ad4a5586271c09103e2ff82712766108c91a938323020064611957d0d920c5c18984cb2ef22ac455f8abd156e307c54640a18a6617fc13880a12302073c0cc819b119a103c90c964b0bc225e4372440f919a14cc0509181081e45142ff8980881f233420b840f0a66140c19280a1246a09c48c08c23039e0664abe83170c76297456548cd881e14cc05082712302073c0cc819b082e14b47409275119a48644c2964a919b028491a82712302308c0e781992afa0c5c4668b1f14bb2aec5a1866b146f3d6476c83431ffd233658f88cd149d24fe51b858915a123362c48b3a8c7752441f5863a881f103c2d78533082e17fc46680a104e246040e78199033624fc52e92192c9617844c04a5da3020c948a28981873a1b9249fc0a1246a09c48c08c23039e0664abe89792ef22afa207c8cd082e14cc05085ff083a14b4229870b246a09c48c08c23039e0664abe86e5228a103a466c533014248d413891811846073c0cc957d083a105c229852d1d02103e1389181039e06b408a893f119a3b446d68f4f1fc2103c000493faef223360cd819909964864466968f2d4a16044c044cb8b5e132c2c78eae919b036490c47178b724f2c46988d5122a240ca32871715e21dfc49f478da4ba09944e347698ed21dba0a8c1510f6614fc32382a9062a13b435086010f1a472401185350ede1d9c10c87950e723c9ca81478d82a214ee3d983150a761da61f1873f0ecd14ee3b4873f2b063e820a8c53f0f1a3e7c0a886a50d420f94824853a8f1b054429f8a5d0c8e0acc154847309da1a9435083eb07ca084c10c83f50a6a00443c6839f2dbe36323c6c47323862f4c228870522710d069ce8a5682a314fc28084ed09f205440be81c3039205fc0bb83411f3e5e747cf86a50d42295c638936106e60c94ba985ad126e0ef4bb38fa320ca0b8c71b43418a7e05440e581770392070c0be84f90a02008c29a864708e61a94350831501d618041a08521238a1544192939d0a470f4482d4341868214ac19286c120b2416a1a0d6710682465cace4341990e28f416f4151804614d43238151223e2fa411483730d4a1a843cc96490c02148a0a8c6472b2614d427c84ed0a7e0d04b7d87b71b1a1e34a2d9747119a5d5c360815105660c54295922b0786465c87a898d05bd0d06280853f02be0e2c1cf82a923860d020a8c15102824bc21a0c3412b8d5f7e16882deae7f087480c56f9a8862562b24cd0f26c2447aab1d6c105bd383616e8e0caa0716a4a67852aa6c344e41b9967097a711cc5e9861708a149768c289fc9fa71ea42dc4f9d938a271c2c189cc9e0b4d84ab14ecd85ba3e725e9c4731a1e49745e995029b3f12b42518ecc9a4736946cf84ab1a45149601385252df1132698084c88a7714ec6384db79e0a3f4a564cdb707c527964f2858d15914616134918493a3322c49389d098e35f8463855c7957e561caaed7cd1575282e075804f1415545e1098182a80702cc08949b18e0a26c26dbd34b06e644e26bdcd571b6e0d146bd4b859b6635e41a28d5495af398470983451bcd0d9e1b38ad69517167c2d185a517092a1e5438a8b17050a9e05582a6946f28d451b533182ba09040e850e38b8e14da833c78720cd412e13289f48c37186c2394ad39676161c58f4ac993ca16045a0436795920d9c2c08ad29faf43fca814a89aff22aea192cacf064a29a4544858714fd25762c0895c95172a1c545858f173d1d062d6861d0e813dce82e86071ee53b0eb9f9322861b0c348254cd38622334c5fb4eaf949e1604526463b9d5e3c941a18fd68c6718ec3194505894e14126f6d55d165d15a6127856894cf1e9c5334de58f36545a6f1d33106992df69e197de959f2b3c5be4ccf9456571a5f6c469199d22b63c296488dbb17dc5f645c18d123b0a165c7b91549042608482ca8907044436e4007807200d401d8ddf00f642e46f5846d0a6637bc2978de50d52001401990e3084612f46f18de90ac6147c456849f0006001c6f685050b82223c2414cf7850e33da1b2c365004526660118317133142f61fa90bca44b)))) (q (q (ReplayFast.packedGroup 6 0x3aac78f4eb1ad825492743cb4d07be294a6b2cd652161351e03a81aa98a319ac5a54a2f84ce27a206dc13701b6318a410c39f104228bc382844890430e7c51786ab28560e22283c3170a0e2af206dc0db1042118429f482181b604f409b83130256208472b87b11a8e1ec46284e5787d62e0ea148c1c8a0f219428348219706036c09e8137062604ac15483171c62395c274923d20de1aac1258c4904422afc55888210c4e2af272bd23d20de28bca154e3180020e7a6a3c4db247a4c848378c310b593146a7f923c987329841f54b8381b604f409b8313025613cc281923d20de50ac2a985388d570dc435543c387862aca517d1c303521aae628825a81b7297c09b813d062604ac15480db0d5628bc62446ab8d5628be1b88a2e814330e465b805f0141036e09b90b9027a0c4c0958001022a0e7c3858b83264241bc12580da8a0f000455d89e9151a099c28340db8442036a5c1cc1f18721a9c65b860500be021c5af96c68d5704546ff86ab2b565e6c174926484b309649a54b7f862e04546a3866b02651aae85c8dff247a5754b608b7f05d23ba47838f551cfe3cec7a286ab028a02b432793c896ff37e469595d71bcd2896b4c8b830cd22dfa506c001062e289400083171419381672c82e91e951d2e47a874b0b5937ae3b391b91f8d31b663684c49b77181c14a4c6da39231b43b346bd8aa2185c35e87088c5b51c43164daf875e541a6d6c7b52acd36ae309844e9a4736ac6914d99a3764fca03bc28300ee00c26c0d04d20c636647924d659eae0b747de4d4f912612026a3cdb51eb2424444590b09a171dbcb1e4c8785d6353a640c66b1cc912660608498877732dc625845b0d4d02fe05f9731077644fa628c0bf0776328cbbd45618f361582611c6bb02ad000609d813700012f4e8418fe51d822f1c79b4001972a00025adc30f0b591c5e16c82e71f5d186e1ec8a448a1312b49de4001826e00046314271845214d2123d5630989000609d80012e260faa00eccb71896115c61c4001990e05dc0bf83e307ea0fac1898b5b048e000413883170256096c611819b1a1614242778717050a4a5c515948d059a186c32086391f561a3c00e89371902587c559461b9ec6186c15d471798460f8c1fa825b0c320a1caf790750bb2451424a450987c60fd412d819b21f2308c1f587170a122f4ca0393b10f6247249aa84e118de18625e9c73f266a2f4ca4681ef2d823142685c3eb06260c5c27d8c33098a2f4cb608e56990f091c0e94c5189c253c49af4b5b82762d6a619c95526e52d6e123917a95eb3ac4b6d9764848f04ec1234ad19f022bc252ed4f71de9283e9529602940b2554b01496598961a9c65b8c391a1624ca246ccd906225684ab4424798c609c412381c3062604ac52e43c39c62514a123c96504e2073c0ce8199048e4e0c0008313056a281424684ef1d6a174c16883c3284112365028271039e0ad41548313073a2594246819d0332460491a8247270600040d68317141e49d4b1e956f16aa290679490471b3a05bc7bb4a0f948250843de83c32a0e560ca9c8a0e94835b045204a0f96b6283a520d1fd2d71281616f896584e2073c0ce9181246a091c9c1800107d60f8c29b873f0452186418996c10afa5ae2246c00104e201548c081cf033206744b280ed284a123406184c4891b50940e7819b033248d49c1848d2841259629f957d098a18640eac3132d81028662586a72d5a32da047ca411d0d0006047817d0002028409781d2814309c4000808f027605f4a1481d4813f434c99181d0811f04ec09b800104e2075404781d30a5e0284236841709de140c04f4255a6ea4d3a04fc72b03a6067412a824b04e20c4c15d89650baa432c04f876f300e5fac9ba836715e9027e39583e30c324dd41d1809f157e24fc816954115a1027e3958ad7152e2604640961e811f000404f8c33226a023c88585c90bfa06741898a04986700040e94c1f8d4e32dc22c8c3897a717542e6864b14091c5ebd286d399b20aea04fc001014209c418b84e909fe442c8ab8313097a45ec0e9852f0af2067463183eb07c6301c8dc873f26e6314499a96350f461b4c94b8a9717a6589c38b88cd013e586a5e9ce0516211c5e38b9626813f16141c78ae28003027c09b8001172b05f4b0b4b8d96be3d742f78f5e96bf17b42f485e71ec12bc66bf8d5b068a36ea51acd4b146a2bc47a84a35af360d146bc84591fd128ce84f8f49068a3fc249fca35127e28ca57ad0a720b60b9c7a74ad195a2398a3a2d375232e0b543a2857695e30d147fb4ad19eae0ba48584acb9eae42cc1a28ffc95533fac79e834521252a5e7fa90a9068a3d3a000c00114bf04dc63140018626000409b812b038609c452ec3e307ea28be837923c930312cc254909a90432aec5598a8d14623bdc55e47178e2e208431396ea90432cb454e8ae70eb62cd238bd61b04c61c5cb738a96800304dc00047cd85d637aa000c00118c51b4e2108c328d4f3f0477e8d651f8118ee33c95e2800318ec20e845304e204ec0e78199270602840d68115056a0c4c1f583e30e9a0e844c08285252e5b04a1280b7217231243538daf00021f3440f86d31ebe3d747418f0b0bde21da369c28b2b925da2353c5392172486c29586a7104235547a980010bce1f6447d86d31ea920862f6890f104620843ed88fb0002) (q (ReplayFast.packedGroup 6 0x1ce4a8a4dc7a31e0c626e0cc6f09ca1512437c86f226d197611281e50cb91b3ebf3839e8c0b17dc1a886cf051511ee8b19673044103ee0a380370c0a440c45395cd10323194b3e847b01f613426dec2532f6136de9b485108da74efc3694daf809607426c0cb1f01aa293a6bdc13b00ad351e13490ce9947581418c43bf877e3e9262ac22926ea4c42628c76f262e58920a8c31702a12f3689d87bb0a192e96285937d0a192e2687293b32c2d2e1615b81d28c8f191c2394b7588ee481a5afc8d5047248125adc77f16b92b5607b867910fd2b463dc956695971e9c333935a955b59bc980486181f2449443087e6955310143f688d529d12a5e2338cac95070cac1968027194529ee78990bf1c39297698b980094b337046e982dd1b7928ce01f8dc8945f5b5458f49ed862e2d0a3efc7df216d257680b8bd51e2d24be3c4971691f74e7c3694847809e000407081828fbf1f7c497907a902f060411080510a6d1f8e86d811a8fbf12bc2568e5e8faf12b453646cd8a42573c89d878f29bd19be2d68373150518a68ad83108a0f019c08943c3afca54da103c26101a2081a19ec1330cda3142123d197098908c620e8054824b0dd45ad40db9a5a398c22c8e4c8143000433740578142049402b826d06262b4202bc0570142036c0008125062604ac09e8a7b00a6091a050c2b5014246e45d2838881430e2402b80db155a04941898399071604ac13688d90426000408a82311e4a1314b6080a0846309b41f288af09f60e8427f84e903ee127c385815f0a5e4dd4ba390c1247a0ebc19e85410df658bc5e6950f0f4602a430181150786211c3eb82312baa381433188171fe90f0e56b8b85006a035c3f187df0fca23ec475882307863d4c85786dd1ff10f0ead595d505d218a47aa976b0cd21b3219ec001062e351c1e18ab1162e0cf458943c3946a58d2092c05713da036a02bc2b5024a04dc136831315a20e2402b81a3ae8e589202bc1250712036c9b7974707ca015c109826d026e0c4c1cc812b11b2068c49b96c12bfa1b141e441a382565d1c18b923d2d8236bc2be83c30345015e09280db026e0c4c1c483992e8e589486080010a5e50bc9b7805304da1c2c0bc9371034628cc22984ef08c259fc6fe8a5900ae141c6d7923c8a0f0c5c08a9439057a141c4ae8e67159635ec5548b5f006a021e04391a118a925765179353094e16342c0895d2bfe2e22519c0530846173486595fd2d823d7c2834a2f9c3212a45194507862e0f0e5928a9716ea0cf633493f083470d9c283412581b60e241cc8a2f155a000409281a301da2974ba3963d067a13bc9f4853504520c4c1e19671248656721e1c325092e0f0a19ec0ed0002050408a852f00a611849f18ca9064a0cf20d1c3172e8e283cb1e81a32ade2d5482f41a381da00040a081150a5e014c211818327c632a42e481a3064a113c19ec33d1b012ab62078388945f0c5c27985030f72414a1c4c2b5071127b6000804f01c2049c09a8a7a86b3000418b835913d728bc55d47d780020c5c5568ad52cb227aa1c4c313055204dc1c480db0fae04ac4f68b7f898a28f6b60923c93db13ec000839f02f20604274826d09fe0c5c29784bd083e27b4076876f2332430c51e87bd294a371a4f6d00100020e7c87f84e904da057c1c5951704b606141b8942b247a4c844f687670f46557451a89f326f22c424f6c38b13da2ac4bb68a9693db000418b8115146a37fc6a58abf13da55ec9bc97348faf000406d8389026e0aa4189839f025604f453d805318c60fac1f18fe7098a1cfc8dc8eb087130ad41c4465d81da5f421fbc2d3059e1974a2e438980020e7c1fb87d7026e036c154812b062604f40a68b7f05be1aac51e96c127d20b4c167865d2ce20f141258389254a58f419283c3867a0f0a5bfc00100a6060c568ca3d05bd208632e82d287ef00041cf87d70ede04dc13a850309e6036c18b8115055204ac1fb82df0d562084a6c85df15622d546db8af115a25ab483443f78a0613cc13a82a9025603b4297805308460fdc87f90c30b9252d23ebc0db00020aa40958313027a0e7c79381810426096c0d281a906e20ddc79e828526425b04af0922b1eae1f5c5bf932f05a21764bee4b7f80023d5c1898f3d2d82036c7938137055204ac09e821304b60e7c1b88377034a060414295e101524c8491581f716fd1f5e054932101b65b0491581f7026e057c1c58f5b265e4f1c22984610ece1e8c08a87d700020c5c08a8dff15665f343358ad49eb702a4b609321026e2dfe18b83e50f7a0b342d68d2f022a2dfc51a87d795ae2e1454b8981006a035c7bf87d696ff0c5c1b38b7f15793d5e154813d00020e7c09580db1e4e084c12d8f3d06260dc409b84f30a06208428196c124ea3d5c7ad8f5f95ae260454b4f5b862e045455f8ab11bfe54fc313866d16953d5e5918f57146a2c227abc31715622b34313953e9e7b04dc91e4f2781b604ac09e814d00020e7c18982a927d2060c1f583e30036014c7f3860123863c9c84a82d32d82174c2ec88dd0a5614d2793c3e30e7e46e4a924d038b5a0dd46814a3da186466451e4f2584b6351c2a985349b8f4d741c44847a15e428c4238ff89a27371c6898ddc9e3f3c7c9a895e49e3f3ab471a81ff20b5036e15a80da9dfb1dfca4a4ef78bfa108a77ac4a720e13ad6b4b84229d57) (ReplayFast.packedGroup 6 0x3dce82e8d9720823dcc9f74e97a756406a74ac337069e3a6c74a84551d2d4e7e1a88ed6a4e734e412351c184ca49ca0abc15723814e6e0e283e4a56f1e3c95b51d7a3ae36c277ed5bb0c4e3bf29cbc26113ea00044df4d7b97ca35ea9b0c72d0c7e16729aad1dd0a1d4d465f28b652b1933ee5f2826b19f54d3e5f281d3013256328cfc273233d4d0eb9e8b1ea66b253c56e53178c4e3b3a84ec26521394c463d886df17ca1bec6bd872894eb0064193973890a74f3487f91ca903301444c544318c120194023827d0be20feca1f8e0b24d22f54435866305ba440c8708819122e10c465f802f24260e3c190819710a650d24ebc9d714e9015e5f280569e57186c5584e6d80a64f8a6f7c4e92b590d2e1a58def1e560ba48354def85ca0bac7b0434b9bde39b41738e3c866b0d2419a834b1ce5073604981cc92bf257c82f4d2f8d4234ba978d6e11e2d4b8e049809903d540ce23897a28d071a0c819464f815a193c9714ded9bda27da910c50324413a8e75195a513c54b6637697d4a57f024c04c8030a4d317ac96c526582760aea887d18d00025282316c05d007617ac303845b0c593b36485872c8993132488742e185c20b9c16c8e9085c33a141708e709d673b34ae842038a1e105c28841fd83fa3acc6e982031db11fce0ff8db4880310040a387f2a4bf176424d525d89aa453a923c50b02a2143a100c45b288507f6923820103fa3992923ce3b03fe4192921c4c509c61512660c5eb1981021e22c805f010d48de439866b2525033602e803b08b603343359462a1df0b9c7414ecda1de0b9c7665223857a33c2902c26716b9321e68d8c871ab5426633c82fca0ff45443b64e63a13212ac25184a720fe481473151bb826205ec8dd5205826e38046b251f383ee2c128e4c4c90b8d47163508512a37711bc8d0cf9f261d3fae0148fea849f09341274fff8cb23ffa7cfcbe51f3d3d8e5f28f62a33717acac54a0b97ca282a292c0190a491fd600087f482f72f940bd4569849a15a2096cbe5025922465f288909f9b2084921478b97ca1e2a74fc7b5239136f63cb8fcc9467013474f48ad8f2e36f23cac40b1465042e08596288f1b46143c6430d80de0c32343c7951159151e95c854682131a1c084517596da233c8af91750b024afc46a89030f5e0b8c9cb4bd1842e2f945e840a197ca02828bcc5af158e0004a7e515ba8365f2a80fc0ed203d17862f094da9737013c5cd502197ca40824cfc99f279d44fe12292692d41247e1e6923e8f070fc43d286ed0f05081e07c81dd08ee081c402889b117613443be891ea2172d7c9a146d58c821b52751c25f04c22692713d05906310e261c482ba9b8b371470d8e2703fa3a8a87cc26b290143d658a87ad162143a6134925f1d7942fe01980e5217142de59087a7164942ce1ce95988d2b462caee86608807017401d85f12526116c303886b2886518c20193ef21c21a54132893918ad42b68a294e6a153130c07480eb27c24774285509f8092597a849c3371ff541f602f8bdd274d41d6220967ea01f09341228220891b3364ad0960f0919402e0d4839e931702e4bcb458b8b22162a363c6c709c11d4601d96f88c975464bd5864a834b06941c0474380465f42356c86b10ea21b487087dd0d5918ce9ae924687eb1d44807900b0e9e40321b0d0d125722cea0b8c201013701140b89179226d025613580010046026c04a948085735ffc15c8ac0859b09ac00080230446089c8c080b503c60124bfe42b987aa2aba0e2c26b02fa41f415c817d174e41f40be825306c209ac96781e70002071415883cf27620b341e4831124464d52166c09902fa0d840e283cf07ea4ec483e825304d6000401190d322b60b34319831887eb07140008023131641d499f4361a0fa05f4135872303a24b3c129975120fa079c00080230c6e17ec1fa83610e8541f60be839d03a60264135817d073a0744967872b2316094c826907d19ae1be4000802321a60b34a89507d82fa0e740e9809902fa09ac1ce81d103a64b3c395918b04a6413483e898b0002456c18c507d8002008c83ac04925c25142826c1e7209941c600091e70176141a831c1e72c3a0f0282cc30105754136ba883c889b71a8ca49896109b63ffe18295ec849f092c127906e9ffb466c2d64dfb828e2f7247ac6fb282259fa1dfc8f5077d37d66fd82e905ce37d26fdcf7705ca37ea7fbc34d157d3fd678295f49fe34cfc1994feb8bc6463c0844fe9a1d22d927e6c78706e631c27e3c28d29753f061298a0b1a12012491a4fbd848a094c0e84fb5804e005c1638bf69f5f58fc9ae838682e70d3c0b94bc38bee00e45e14e9f80da119405340a181423a7a7d2c6fd2e9905d60008175281d3e8e10e80a128d93e7e0a08067002a15a410b87fa8853086c214975e9eff0124a419409016624c4a274f63a8da08740e481c320413d6e6d9907d08b642b27abc4bf01d53cbe26a84729e4f2abc91b8ab89e4b47cc8534ee5a2a24fe2767d51b290d3af608e84050f193aae36b951486af0d5c7554eb9a31a376a250c4a1207d3ac6011801900422fbca404e679c3a39365f783309c3b5fa41134e19937e2a4c5918b2115aa27d26cfc29b06211c5e7678d9f1d7a129c75c44a19e5e1c5c77282d905ce12847da429985320c62702d43b073d37f618c8307057537263b387270e76))) (q (ReplayFast.packedGroup 6 0x17d66498c268b2b17d42ca4b7d80762df25d5c13717ad2df609b886f9a0e17d42f78bf117d61656256886f0b292dc601d80451755105623e88890829223e0978b7c8bdf223c6838d01008217bc258913710e2232467348ab85c6319a447cd01111e30ec45584bd118d22ae680888f1156231c6798d011a0e168c3a784b305d20b8c60d8c6f16e23a7c7a148c785d230ba455cd011a0e3384b2d88ab118e339e6738f389f03156cad4855896e314845b8488f9a0e223c6804f438b42168c2cf966d16dd223e25585a5188a223c46485951e730ba461e44338b4a168c2194f25815a16942d084a92c9e3c92673c4b30b2930ee65c82e9184d2ee62d1859f177213bc27684eb187614845b74bb98b4a16842d1966b16cd10ae229842b085a339c2388bb8975304ec5d44f258b42167c25496528f831f042154ef58f72206a758c455085530ee3c085a1046608f43bc859f16e627644098b9697db12fc5f64c05808217c461d442d8b4a168c02f8457085911f6251847c97ff01244c54bd3809204c44c545098a123bd483d4bcd9e4a41da56cc89b1176134c3be8570959b1e0456c8acd16412b662cf8b1f0b462c6c2d08b1d0f761b32566c5a51632167c58f85a3163613ac58485a1163a08f45e689bf159a27d443f8ad916452f362d28b190b3e13cc58f4ad98f721b32566c5a1163a168c58d859f163e09cc0cf8c0490cb2194566866d15b12e2645794108c53000418b96e316ba1e4a166cf431e71027e0be82cc806705f45c480330a024ae4135800123ba027c29f82cd0f120acc154841d06320f9491a8628971300cc95c826b000225e48e8913b059a027c3c38785014a13ac1f282a9199248d4b0b82b5209a3804a9742d985ce0b64a5945e58002008c04c809319f500ce01982b3013d173e000802309ba01b467d40338b9e09ac01985e502fa59dc8c08b890b92444a2f2c17d0002173c135913b0f0a2f3401984d5245659dc75894208067173c1358001179a44ec3c487852e3e4df495c81ad271205f40e99675230248d4b0b819d03325c2c270898b0066014429f8817279e1ae4abe848f0dca476cafe85e502ca4ff45aa82f517a606b4209886b10ea0aa487087dd29723e0404441d18022112a04fc5cf0002008c13591dd02fa2ffc4a487850f12074c0e880490336066404f950b245650842378bcd1d6a4f820dec08304ca234c46a87fd0fda06f411c91c09b5f067c1358cfb1b5e455a920c0111959461e15197a69bab1e9c92040fb8cd247d201bc267031a1bac3d594d3100649ac46988cf00be245444d818d0dd6099c40188f90f564d149e5856524d61aa4312803701f6522a6e3cdf51ba9340e14f829d22a2340a36bd2a50c3a41fa092cc5905d25582035c4fd2e2651b420f84ff00464ae43da806b227613941208243048a4db43b181250dae371c87e4125a6da0f8c3b18125230e42f2092c39f07c604948fc8318a6db008c3b6892f0e761cfc39c9151217a0b5416880270dbe0e7c4d082a526d942f60118319231e4f9a035c4f7098601aa7d7c309063101aea31948d00d651b420f84ff25721ed489d84e50482090c3b18023280e14b436d899b07c60aec055964706323aa42ad918f217901aea36841f09fe008c95c87b5009a029c51f913b00d612f412086191f5e55f2a46d46d28c64ae43da84ff291a013489d8e7d09ee090c0538a3f280e01ac12b8381231a5412a46d46328da1d8c20f84ff25721ed427b94071336389aa31c41f09fe008c3da948d254a1db4497873b0e7e4544ac18d3905aa005c619829b28c646347f9548da91a1ed427f831929261e4418882452275524e3da876ca91b107c27f80230f6a0c6414d907ea8e35ef4acb4e7194b20b8c1748e709d07429c0ff8e5e988f3b6c74182e91ba1248e76a8dcd05d239fa1a3c3471246311c76b4923868a248a3f9cd450fe634c2a36c7b50ece1cfc3b792b907c5518eba18383004e2682345c68b1b3d3b361ec81631d592f965f28ecc87132f941c444db97ca136a7fecbe51ff93fa65f28fe898fb2f9463e4f7f97ca3dfa53bcbe514ed3e8e5f28fa288532f942144b6597ca2d927e0cbe51f8129765f28a5c8cdf2f943374dab97ca36aa355cbe50d550efe5f283be9fcf2f947f3412597ca0492681cbe51a0502fe5f280be8e972f943a54f1997ca3c62a2ecbe52a0d41265f2904886832f941a0545397ca54ea891cbe522453b0e5f28ec28e832f943a0416d97ca05b25cdcbe51735295e5f28a569a132f94684544397ca5ea234fcbe50d3d50965f2969ca8232f94bbd496197ca25829fccbe529254fce5f2974ea7e32f94b9849af97ca26ba9f1cbe52ebd44565f29114a7a32f94ba953cf97ca5ae2094cbe5025141be5f2906ea7932f94ac653bd97ca59028c1cbe52305444e5f291129a872f946a150fd97ca43f23d0cbe50f4119165f2864497e72f945f94b5997ca2d6267acbe519e92dde5f28b768b532f942d4401197ca0042309cbe50c2529be5f28a6e93432f944d0499b97ca266a4c8cbe513211b065f286c092f72f944bd497597ca25d2498cbe51261242e5f2890a91b32f9446c415997ca0562424cbe510911fee5f287fa8f8b2f943e2479d97ca1e723b5cbe50ed505365f2814c8b5b2f942d6425b97ca096a9d3c48721bd4e9698e85212bcd406e09b936f2605) (q (ReplayFast.packedGroup 6 0x5bc159847282df02840bc82170a620c5c027898b0ad214cc3c886df00461a445d2849f01ba5f44424807302ca516478c816e82e702840bc82170f6e0c5c027898b0ad21e44011869104a602cc8f68a0b2fa22124922849f09f201bc0b29459068205be2ef905b208225646609282829314245e64131862e02dc4c6913127aa5eda03bc5fb12f6178a007c21508510036680800f001a183c20a807709b630dc16e8c6080ef003c252800c801f0524661400d8292330c03b81310ab605bc67c8c3719c232240b98c0908b601ec0eb800d0172135425f823322f62e42006c45b007616942d085a302ea24cc32a886b10ea21b488288a70fba23ac28d8519001e00342e285c3011212148c98393190905d6665843319d105be61b8cf300ee32242ad8131082a33e422d816f17aa0d3c215416f895a340203bc55b026233e461b822903ae33842b08c09009e116c11981ad0392070c0ba816f132201dc6274229882a10ac499865510d60d0c8708c7b04522fa41af8c57189d04c609882b3177904c66448bbd0ab633e42f5814903ae330c61b8469026210b44498825181e504c1a48c091efe326a216c1d70292330c28e842c8ab7105465785ff0ab515868f589328ab705240eb8cc308fa32ba28ec0b917d9129620a86a3056111f62308d168867101c444847c856317ec3078c00847b01d4010804f0422085ca2142338bd600ec209886d11d621c4464886b114e075c06387810b4208cc11e87790b46167c158851b0a32003409f85c317765b74a90862b03ee204c8a4859705ce327a158c1d71f4632641738ce882930ac40a4841519c210ae2988c08856310ac158859519f110ae2528cae8563129465781d7085612fc158887b111a10b6680847d19a10ac630f842d08660ac2215cd01056e187c2528caf0a3a05242f88561095a156c206886b22062ee421545618a3a05242b08b71082621ac881842d1781158620a853119c9156e0eb80c70f021694119823d0ef2167c5a88b4f09e213cc5a989cf24a21a7228ec4a5195e115c5de44a5882a05242968ce08293075c20a8515029217fc29984c31a2e30249d184530bde2ef20a4ccaf029221ac88184a4829316842d1851d2ca2052428d8519000a16fc209913708a6115c24f81d718122ef463d8131009e1e2c0bd8f9f19ed147645490f3094b10b42198eb105632ef462782b119f1075e2ad8c0903ae1294359855b03ae129435788c709ca2f9c2d285a30a3a29c2252c1d71a0212945f38dc10a3a17d45f3893510e2232425885a10b3e165c45544a597ce12942b09655220a21ac2ad85f517f61f045fc4561894a156c2fa8be70b42167c66a8c0303fe165c464887117f630ba0ebc5a10b3e075c3668a7f0b4a2e1c5f3856109d2033c4ec45618b42167c0eb85f517ce21f45b941d78d9a167c0eb8561118a1ffc4588a68918b0c5c2cf88b113a91ffe0678be68ac3075c18b86cd17ce16942cf84e713ad075e2fa840b03ae23145c741d78b4a167c4588b6b0b3e22c45bc86cd14d215847a18c7903ae1ffa2b0c59f11621b34534848f09aa1ffc9a985a30b3e2dbc4ce84151e861b8c740824b0ac1231624384c48fff156c5f38c1103fe3432366c6cd118e13a401184e709c6127c2ad85f5081610542d087790b3e50a426284d909aa121c462848916ae2e5c4ec855f01164c043cd8b9915e617ec31387ff02ca179450d48c791622b32366c5a10b3e16945c38a8b0ab617d420585210a6d156e46386cd0ab610542d1859f0a6212942bb85790f1e092c98e92a716dd231e366855b082a16842cf84a5254e2dca366c55b094a1b342728acc8d9b156c25285a50b461b3435988c716cd1b362ad84a50b4a16845b484150ab64a9a252c5f517ce12942578cd48ab722c40af84150d92168411987790b3e14c45b090ff0d9a2ea426a967f2e4615642ad878f049615ec5798b991272286a5d4c8b1082a14c45b086cd171f16942cf8b2a8d9b16942d08f8109aa2ca4359c6cd0f0e1aca5b0c5a3118a2c6c463c5a50b46139459348c58b42168c2cf8a8b16de121c5c748b18bea2f9c43ec4b1095e34323e0cc3d1e4a30ba2fac5f517ce1f0425e8acd19e612cc68047c18bea10542998be70f82231c1748bf91e4a30f23e0c4150a6634346088f2519b51ace3c293a48d5f07a4a3a45f598762f9a2f7c5f510fa595c670451d83fe33ca0a4c6b3029214722cac4550f821aba20ac5ef17ce10542618d071162340467988c519a21654b308bbc8b2b10546158cc30b2a302468385a518ca2204412965d186d22c620a90e719f1165609b8415098646ec87380511a0e16545de8b611a22310cb2d88b1104a2f0c1738c8f19420874bca8b7d81ce070c0e4899096c3105426191bb0b2a2ef468386a90b42168c5b08c8d19852d8620a8d071856334467988c51a0117d62d285a32c991656670852f082b17d420a803b1a0e165467945f59a0e32e465988c5194e17bc5eb8b7d0a7e2d8410e85f4882b2df42f78d07082a2f5c65c8cb3176623145ff8ca6918b129c462486f80d2019c5e8441590de2df40118ba91a1a2f045e58c0d187a011c20a8cd501722d84108821702f221225e5cd0d16fa011420a8bff19a92ea661b8d07008e16562ca8d0090df17bc437804717952df65be81370bde2ea25d5c8eb23352df62f78b7d1755) (ReplayFast.packedGroup 6 0x591c24f87b70e16008c4088cad089a112c39286df0f9e58f4a038f728f9f038c06e87ce88d713e427396472f6e11ac43d488980da42ca438c4f909ce21c243ec6a10b5921ee66b96ef2f6d1c8e391846b2f6d21c6351934090db445425f925c90231e3c37d8daa900f154c29b47ff9a62346c1738d208f9f185c22385250061019e03384e08f8305f4216478b838e4d423c1cf530966379a3c0c04f16fa40620bdc17b23411de601c95ca8e830c5c01183e5256e50e22c5c9ad0b16276c2c289dc8d9b12a44e946ada89e0124acc9483120a1fea2fac34f273d0dfe1bf825a8ba311b415d45c38b4a2684013861d27e1122605b931e86fb120c8cb90de86e71aacba84129826e04a2187cd6f1dbd04a600086df073e04a409e812b0d5504a616f80ab8d760a1c3b18765291e04a436f8373015617d4000839f056a0dc467a830f083a14ccb1083e3064e4dc409e8fe6861f11cc309830e8157170cac883af09120dcc2e1975d2b220c9c1d786e302521aeca4782870d5a1744740921b0a6202ac366870522d20df4187849319ea01549b8903300611b362e195910eca04a437183af2eba0c9c35d948f0d5a174490d837306260c5c14384c927f644549af95ed21151ab60d491b529760ab418745d1800250842e8923c8b871aeca4785f50a66170c19883e302a64ef4b1045c3875e3cf21b9c13b0be90c3e09d8473027a04ac27780112dae096a094c7631eca1aec187832f00425134a4787650ec617d418b800123060e7c0948313054d0c3e18784c906f60df41b986bb291e17d418b9183025304a415d4489891248f2187c6e3061e1aec14385c2861f04ec18b91830d76523c14386e326be1ab415d8379061e33d491e46ad8d76523c1b88cf50cfe0f849ec96208cff4a5c91e466fab4237ba32dcb35169227fc5ef8abc8b87463c2e14655884601ac10145f58bea0cb41f145f589120ebc91e448989121aec196940f065e166c1d783190eca1d8c4d882871f564e2c7ab86608b3712243b282870b3613243cc867f1f55166e1968489281e0a1c35d832f01d60ebc25f865481571d943b1828701560dec88a8faa89131aec196940f06610cb635d809b07c20cc42cd832d097e2fba196c09b07c2166c8cb86bb066200640108027065a447c9ec96fd291e1d943b182871c3a43e41228e55099219bc1bd8311063212245c897b709f228fa244c09b07c24f6435d8e1d048a5bf419880270b3639548cb832d09920dec18883190eca1d8c337801900420a1c87c911f09da28fc24485fb0575122614391690912108c29b459b81361aec1f08331065a008401387650ec617d41b9866f14ba166c32d86e32179196e35d82872e1d166e185859b1ced17d635d809b07c20cb419881a10042009c2fa8bef27c6196c2648387061239dc27381128cb7026c1f086bb0662009c19681a10bea4f8c30e82870cab1b8c9ae461d86060b3a2fac09b0d760f841988019065a0684010802727b21d943b186df050e43e430e84c50bfe17d4aef837b26ba28fc167831513360aea30ec09b07c24f6435d8e1d048a0cc4143832d0342009c88f92b90dc617d43cb935d059e0c5453e85368beb1aec14384c9070e46fc7d7409b8dc6026a2cdc6810225026e2fa87b301364a3c9ec8226813717d43d9928f182e17d43d9928f27b23b74b8586bb050e4a9483f86032d0a1a4436f81f70d921d34a08833104d604fcaab838b05660c5415a958317de130c27c849f0b36576c3e38eb308b61dc48348edb293a0d5404d459babb627cc3e38eb3162a00ec2098cc710e23594767859a8beb318c2fa84c30bea0c6407180dd254a0a1c25f861d06060c0432a8217218a053c1088849173640a232ac5f5063212fc30e8301125e1aec14386550592178c95c86bb0cb6144486f844121c5196e14386d52532438a32ad11f0a6d187618c892f0d760a1c95993d91dba1a2c77245f5a54a4ae435d82870bea4acc94794510032013c18c970b06020b242f1832f28d20ad48338fd50a2517d635d8e4c8bdf03dc874455780020c6206cc5510aae10f429b97d101b2282a2e2c0112dbd170e8df83188b7f0bd4460918e8b4b0c14a9c45a3a3565c2c76e85e4801b003484e45a1801a1e0a2cfc00d22b9165e006972a8b2b00348864575801a5ac22b4c00d25690eae00683aa8ac30034470455b801a204228ec00d0f9d146e00688068a3300344734509801a238a26dc00d11bd13263b287630b591296261851288671ec46e4442da85209ac0e78221049a1792215c05d0c0e1ab2214c73f28191056034930e881b067467d4233801a065c1f888d3119e22d43e794f50de908a69ca8d95162e26f4989827911a208dc96841d7962229142c88b1682eb0ae481f956f161105be36f87910e3a1edc18b802302de05d468b823303ae094c76e808b281e08a4a1041d79a2e14dc264831703ae127c27e82a90f221edc385831700461a443a082b302ca576c759840d10da23ac2de8d6515ea2b0a119c71d135e3c64434861c84531e44154874083af14dc3c880eb17de5c2c5d2808b0aea13820bac16f0dbe1adc3c887b70e3a0c5c01184f909da14040758bef0566196c2398e010a5a40040b98c41204e26820b9c94d05725c14b97836682df1b7c3c8871d0f6e0c5c02785330a6202842b4898b042e05cc12d84e1077e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe2c06f8d91231a0f8451d959b01a6196c7548319237251a41c1824304a650442ec923b300a465c69c8a7d126d196e18c8dd91d524ae43c686c9065a0e0c1c0879704a64ce415e865b0cd61746a69883905e10a0e06f918d0716026c18c892f254a4fec141409b80461ecc3b6876f254a1cec04d8fab053e0e0a141d469300a090c12990c311225c2a06fc0df04da46341c592b914760c4c33e83e10ba20a74340828305560a7c15692bd0cba08843ef852f0a661bdc277841b247a5b0446e8f5f00491bdeac797cf278e307a340c38b231a09b41c183812372092c09b82210a661f7a14ec29d034919f630b92a527f51746143826d07c202ac88f91b927f65d8432e8221260e4f5c9b885350b9a096c21183790276174232ed3bd0342592a06fc26d002a037c0c090d90c2e50a41268645862641bc91e461784da4ab4076964b0cba089a305d3b9153d1716376859485ef076c15f82f688d70634132808310c1113612f839329c9111e6e38eeb05d63b8a21dc61f0276361a1fbc39d0002143405291fb12f219244be91cf0a66048423943b7a3a60f6c47f934c855f106c65e42a18482261a059c04b1f4604bca049483016624c20b9c4c9076e43f20b7c42521bd04d625e84e0824f211c09a8127029904c6213888308b903be07784ff09e604c2077c16f062e03bc09b8fff05bd05be156813709ae13a415a816e81df0ad409b812b0c160c5c3cb831302e64ec415784e901de0a82157c2ad026e142c26b816e82e70c4c1568137062e1e5c00096952ab255ac26b84e902e50a869b992a71706501a0bdcb5d164105be342860b0f120c5c0b7956b1dee17f400d859c82df1a34342860b0f121e5c000816f26c205ce49b8c63247a541475b94ed070505be142923c82630c4c18b9559027a4da428540738fc653a2038c31702de04c435180710f6e008c35082a928b201cc36f871d07ca1b849ce407382de01cc18b8bef02620e74b9f84090d461edc39297470dee46e4afe8e010a7d04c60b784090d4601cc18b8cd70e56462c37b86f90dbe2fbc09895fc82df0c543518073062e05bc4c68645057601cc18b86a302de102466b86f902621cac011909f02f505be15982a10a020e7420486a300e601c43db8317004611cc02888f5055e51444c680eb17de262c95e8c710356282c0b797470ede15f40b9416fa1fa17fc0b742af862e008c33e42a1854201cc808850a8543102418a807300e21edc18b868127c203ac5f78c7107ee3e8211ed47f00863b12039c23d00e60a8211ec6a1062a1a8c11e86df098601c43db90fd05520e641ce924528b21b84bae874102dd01ce21d82af00e510ee15984c300e2139c27c86a3047a1a8421d9459097e0c5c011817a88771edc18b80b709120c54b8085071d2e3f346eb8799038a008437d91a128410a8603997b6847b130c25f86a30d42180418a87b70e4a59946a480b71f9a14d436097dc82f71a54a89415180de500a039c6a30d421a9403884c309f20c5c18a82ab0e561b7c3228023003e0084039829d00de0a849818c712a2644cc9f183f7140e0ae46c991b31ddd03660378307280502d618b84f901d60c54230831701ce1a8427c898d016a13b4038817b022603649f18121100e11442e4815081b3118427c84ed0d4a05ec11e831700463e849d593fd01b21e6211ec317131a11442e997011f4105ee07384610d4202d4038823d0b92185c0bd8151ae1605441dfc4c918bd08f6230831709f2263405a84ed08a2201c0bdc0b7016605ea073c4ed09f211a4bdb91cb01ce02cc05b9669062a214c2a9817ba7c63e82073c4f9062e03ac276846108d25edc8e58467239a0c5c35086a5062a214c08985510aa64f8c22385ac816b13b427c8469062e013c05a97b701d20c5c07591cb042e26442a9831510a502d605a82170422087400880e702eb02dc7d040e7862e1d0a05ac4f9062e1e02038c31700e210ec027817509da05ec9e18bcf01ce5b7c05980b50ed658b20bdc17509da119c2348453062e1edc038843b089a008c10b82110b8a21b46c6962d0cfa013c3db821702f614c412986df043a0c5c3489451077e253415482b9207e3acc3e397070ea24a0a0bdc317141505d635187b7062e01c421d823d10da05ec226804f0e4a335c36f8781042e08749b791c50a161374a2883bf129a05d211ec0230df208f2226c02308c2439c68b85330b921c9411ec811047a4f0a21dc0710d4610ec2268d17271a1724b329332889b10ec35086a300e21edc18b8023089a21ec39187252c0611ac37083e501d62fbc9ce913918d22e92391c71d0a7d11ae21d87b70d4201c418b898d102211ac89c8c531f4111ae35187b708760c5c038898d10221c94370886d01d62e945f79643089a21ec44486a1004605d4a1084412739113621d86a319b21bec1548cd688771a8c3db84ed0876472c1548aa4887710ec3db86a108c21404276846900e20c5c01197b7248e3c6438e86df0dc24e741f28fa088771edc35084610d4601c418b80230b92174c37c843b0c265a4c2268bef07ca44e4a10444d862a111e9228fa080e321c426184e709f2591c39186df097e11ac226807100ea008400f831711121c2c01184472606127c5cd93e328423dcc90d82b8888f0c5c27c846b0986139c011844d00ea111c78c9303001e3e82226c3171112) (ReplayFast.packedGroup 6 0x5f4a022c045008651e223dc2af2c7a11ec2a38033073d11ee1e5852508c213ac27b82af0d6643fc298887b044611ec0f38149298521ee157963c8a8f140c28093270a4a11a48ab85030046118421e84f7055e21ec8ee8785118a0794be88546918b0f2c1128223009e2e6c05b944b057121ee1e582af10f614c4862913b0f0e1e142ae824b078a0f4243dc52508d2455c23084f70a8f1acc27588e301b114967c09387033e140c980950127ea13dc15786b309d614b4298855522764da43c291db11c62314a94887b148e50a4b85804928a257f206cc2af09d623849be826f26de47742a385030f0e1e1429288e70a5a1ae48ed84730aa623ac06c82a92386387447ac0c7164226fc5928b192096299a06cd1212976387406c8b8891d728ec1cf847305764f3482c95fd1ddd239e9628f8091c30abcbb38a4713ea237c1f58eac91bf058c55942af91c25c4c27b88df055e4ae4464ca4710f72acc0b189f4855f238443d9275048646d4157850300461b8c8a8949301561b7c27b97130d6613ac46488e3a31a0e7c3fb91631f3121ee93a8243236a2384157846110f5238627b9275048646d428180230a025c4c95c86b309d64fa40a0849711c2238c37185311f5645447c0855d08d22a5c3cb86610dbe0e7c71348e3a4ea090c8da850300461ed42758cbd2372106c2af8a970c01238695c9713028249d412191b50a06008c3da84eb260243fcba08a970a62180465e48dfa4ea090c8da850300465c4c15786df0dc64544a4980ab118a232689087072fcd23168c6839f1d410abe28180230f6a0abc29f48ab8ba6172c5d746f784d605f49c1464b84ce1eb42dc88d3116a535c3fe86eb245a1164a4a459d936a2af454696a7157514aea1491a6889f1a8c325844f0f7211b42fe82b50846006c31b859d0bb21bdc156852a8def11b42fe8423003603bcb7f452b88da192c22787b90c6e1bdc829864b089e1ee423685fd08460ad489a881b003616742ec801926d214e412094e70a551bde236864b0c6e113c3dc89612ace2314829444f88da144c189864b0c6e11b428980ef0a160ad42fe84230036005487388c9089e25fc37b8423003610cc2118015089e25fcb609135118e22aa464c64b08da144c15a85fd0846005c89a90e72622144c31b80ef118e0facb1e88ab12c23f341a6836710ca4192463ca61044d2316ad093ac9183386458448b19ce2296474282db1d2122a65118b630106277a325c8a908da17f45d7860f2a32439c458946d08da17f487396950c96108c00b9135062604ac1698e5705bd22c62898983062628f2455c3eb05bd22a623685fd2d7a439c372918318c5192e9d685fd21ce11b489a8423002e144c286864b175e183c30695192d2a0df486f849b22721ed4453c3eb18c5192e5d785d30d5e51d424d824d0c9513062bb942f0981224e1959045065d0ece2d683b3134122369de821b1a111d16061874518dd18ee30597bb192a18ec827488986a2424a441c90b0c2611ca43dc52d1f0121c6052917a90db0914430c319055a5422429d1cb0aa2214a423c5bb073d20e6a078e7d17ed204624f8fa8900f0934bdc45598aba15640d38a968f9f37c497f47998f32389423781231a2d1e6606395048edb04dc7d947519f360b7481d474386020c62393c0b90e4b130c391c05120551bde38f865a8d030ebc1a345dd875e34e405b94050bb21874198948f282200640d08cf50bb919f69cd83ea8cbb0fac4d58d1d01d638d232dc71b222a01da020c0410076011c68d46558caa17d469d46559a9a50b469a46299b8a291a1c4c393165d0b46575838d14050a0e3d49736848f3a4c7b240df956a27dc1c68ade805300a436f87b107164ae439391b90c3e026c18b80df11825c24a8e96e30cf218a206fc0290dbe0e2c219409b804610ca014c38b231a037c01480e301ba038401190d501364a948dc93e301560e041838def02a1026e07180dd01c2008c86a92572e72555c1568ea9065a1ecca5f8cbc80530e2c06f918d01360f84141870705a21e5c8dc80ab053a091c18c838904da005c014923d2f5e5202123c2970702094ca148533048e4ce21c4c38b231a037c04d83e107110b463c78787062e1a8c18a84e709f2563c4ba82d107130b3c91e42d1a89e0492141c38b231a037c04d83e12a3a0a0c00b8389035250a432a87b3062a1f14b0a82d12c7e50f426485ad0e7212f4bee46558716463406f865b0506026c1c481a9004e005c9fd83e106323aa4084838301560cc42e685d5180e60148cb92732bbe19542278ca28cb70a0c1c5918d01be026c1c481a9004e0c4c27d958f0cb60e0c15582ad19b2049609292788cb70f8419885d905a248f21c4c1e5004e005c9fd951d07c20e14a3480ab06621b0c3e4831904da04045bb962085070e2c8c680df01360f84141865b06260b3c1c482ab055a13a427d92dd183e563a1c4c26d07c20e1c92b838304a613eca14804b01565044b5e83888cb70e2c8c680df05060c647549469177e495a141d3fb01361a8c141838724ae50a402582ba85071a8ca8e829f0506092c121933a85071ecca8e8385015652f465e409b81da4a94861822727f60e1cbe881e526fe026c75440dfa572037c14183e11b2228ecacd865b062a5f14069878d250a1f9c8af80f70bde42043bb92151601196e14183cb2572)) (q (ReplayFast.packedGroup 6 0x175e00b89dc807f1e5401f42a58bae0a9230ec0bb0c391de6055941a808f011c3bc425f84be4e5a53ac02714e9093e120824e817f093405f440fabf2144a1a0d407081d0a1e143834087fb0ff483e42078b12081a2f0c2451f8117362e685e0817f090405f4ac3850a3c62552c2851d851a06340834c876731c41bd83b2951f0cec1a98e72951753a486d8d4694ff3b5c7fd8339068d26de06789b6928f035423d427984f24c4c11b894711a129c6067920714d347bc9b34a618352461a475c30505aa1cec2d648658b1a55fa34ac7a92a79098e1ef82630b2219a407d877d2de1193e1ec920a88ff4f5c733446585ce4bc21b2c36508ca0c540218b1f062e2c8c4fa8a93137e1eb4a4380f70bde235406387ed06ce47042768b0886cf48f415e8b2313ea2c649048a9286cb0d9c18b836500a203ac35086a52ff642a21b2c31508fe5fec1b2447f8d4a1a8c021847f1c062c8c29989830ede5d9c7d8447f862a0d9691e96c108ca0d9c34883650d4211fc2854465862e1eec6d385bb2a0a010c51d4367862a0d9c232853b808628ec07344658556074c230852f2f9d0d9e351869106ca0c5c15d804d146601b423284231d6a17242ff94450c9e36bc29d895c8087113c4ab846f00861cac36c805100e204dca2880230e5617fcaee8819063237f46cf86950bc5010e227895700865aa4237872b0a6629a2021c043062e113c39595fb0a66231c523976707d623ac43281fc8087113c4ab872b0a661184237852d2bf6107422980430046462c3858a690dfa4fec6548a7106ce2982538c1d313ea18f40738b1f069e27947684a6983a6286a530cf4f2112531c8524a59996e376c0d988b092af113c39585ff0a664e349d9842300321cac0e989570f0e039cb518a592852089c1c282572479296652394071e3d255eaee918b12ae286eb5180e6940f36f4a1c49df816e55423ffc7ff190e0ba41728d9c93bb009c05b8bf681371b7c1ce809a93b7556c55d49d98cce37524ebc34f06923ab24eac35306a23a12437c04909125064437814c93a719e43f387ef22be241c84c869d051a56da4e7d1bd0e024f5a4d7ca8f151a0e3c54f49ad95ce2af41c78b48934f2c7c1288b1c933b399416d8fbe854b17242e982a51dfd266e85694208a3f26d455e8ab9158247a455d447f8c9e1382002c1c30392096a001c6a9000a000c2b1851f21d611fa020c041184a354401a8dde930f0adc395441583821052021d589008659ea344d45b0d0a1a24a8949838ed20faa4aed63d07d6024209ac0230a2204d4289403f807e377c01e8e7885ef457c42d82f692b35024011931f00921ab41598cb0895b363c1738d631b06256409b8e01095925662ee8d7106865a2c75044ad895a29b46c244ad9b0a362c2568d8e927316b48c589610e5124d637e9256920b1b649af879c8be3007c00a8905025e520c3fd441188b600ec2f8882b21c221cc47484110cd65a42499c45b0be2315c11f9237105523fe3e9886b2596034c208456987fe15a20dec1bd255d23d6bac94f88ef71b7c21946978cce1e9c36588ff28ae1a5c3bd88f491ff1b2c3bf877d29aa5c5247ac8ff0eb1239eb5e91da81230acc237809111ce013447a93b68123239c47a80912342318a47ac0ed0382024c9918ec3025a0b7a473c8f5056e013423784230bfe239a47ac4c3056e239c2968ead20be3c8c07390571e3e57541a794f291d73ab4be4834f1c35053607691af016e084410b8cf700623f14181814c91cf3ec43958ff691c75774a2c46d18da2320a470cead2b3e0d3c19c8f028f9b38e43e697771eb91f3617387cc918b3ab48778eda8fa3024c9e4406780da019a09ad6a10269193e0878fbc8ad300d42f3864e80b71f44499405980b2016c2b44743b006459238bc699227a3c22329c0271f6a0cc22fcc6491f49128e0ee80cf0ad111ee4d38a46824745e49ca8a4e81cf039c6c4911d2a0a44c4261847b202d039ea82812301ce345c80b950508f740c409b8f1722320b9c80494191d4240b43eb85dd187d039e073902f08f6446480b84a3204a40c4b608313222240c422995051e2e257417387168947039c81782ad1eda40c422995051e2e194c80b84a30bf2257488c82e7022a1c5e80494190bba5e42329c0e7205e11ee38b844e81cf40c43298f6d0246039c78b847b2a0a345c09b901722320b9c5fa80b706020b3c804902528120ebc2518ea1187e257223dc0e70246116c80b8d172a09039e818861f08f601ec3298f6d1e2e039c239911b1c024462073cf1708f640c41748e2501ce1d0c88c487b816a11ca38bc4c32a09149625e844e88f704dca82443d8a224e9c289421f8426086412d42098c925aa206cd16104de5a0c8b1821e818b4da4292846109ee11a443d88c5018a14c49c1871701b1031687f913b0f0e46241cf82af09ee140c23d90ff22761e8c3c39189231a231443d852508c21b243598f99018a3a8c5238b1d04122c92062c4f70a4a231427585010a0643fc473913b0f0e46242ae8253231a092c21e8a9708d2008c40b88e11c4e0312470d79511223bba462c4f7055e1acc27586b1092921ee29284f70d6613ac0af887b2ce65afc12d855311cd21ee43d88c50a4a11840a448c589d6140427b85030a4a11a40af9383055e23d243dc52508d2057c9c1846109ee24dc06c4547808e) (q (ReplayFast.packedGroup 6 0x1b944fe936f280d1b96372890527f221c408a886d26d1241607682b50c6e1c6c38f936090e31c7c03b956713491b9603b89fc8cb70ad40734471826e40da1e2c1112fe901de15a8b85056e01dc351865b0002008c1e28471000232ea238c7910bf624121e2c6a3078a0ab415a800102fa46bc238465b80ee17ec35182ad02fa0f1400091af056a546415b8471a3ce4ac21e2c6a3056a17ec1e280770c1e2ebc15b81d30e361c7c00080230b762e1c28943c5856a2e1403b82b5078a1a8c238879726e655b2238c077078a0ab40008023056a17ec2d295af218a11c22d2c8ab0e761e72238c3c5056e1a8c15a917b00ee00040118eab23065c4c23843c5856e0ad48bd817d00ee1a8c15688e72c62196c3c890c507d60f142d282de8cb70ad415b81d30d46239c31b871f0a66479c00080230cb6138493e4471a346144c288837d1bdd01de5c185330002008c2fd86e50c720ad415b91e70d4611c45c1853100ee05f4b8986db1f5624bc7408861235e46c492197f688e30ad4238917a80ef0ad44388001170605f437287650ec6242c03b86490bf61de430c407780464eb41f18305059201da372cb8302fa0fac5c186490bf605f415a8871283606b422982ad056e1adc52091bd0d46039c4d686692b451ade37283d10d6e0f125c3d513222a4a9a5c1c2b508e2074a5c0d1810002008c03c90d302b92df67d093fd18c52dde6a882e71b490b861708eac96e73bfc8c64b698cee2da25b8c0f916e108be33b8b71045e2d725b8c67722aa489a022c0451cf12dbe69e83431ae52dae07c90e88c531fdc31447c5a54a1f125b4c7ab0d3912b66a684ad2a912d9e10f876e96c7034c1784729a3721ca25afc58f11c92d5e0cf9128969f09a4a428b5f1de52b962c690dc8b6f1ea42c685b68ee71dcc3be869c95a713241f34a8f873e0f9482491c28143084411680a094ff181c9344a6b80da36aa511d03d2b7e571477e91b688c7023c39f963c86a717f42318bc4859b0e2c32a85f5059a0d4c73d84571cf1068e36f81a30dbe008c31f86371989283e36f86a32e8e1f224edc6f10c121532114d4f71ec902ee05d80c309c1075e68e81d7162208a452247618ec208824ecd13302fa5c2a4dbd3bf22f6444a4a3c12f091124a64948d751af924a622b845b1fd9247e075898d006656620f8d10103e1246e25f84e084f308448d741038b2209e2080c26d049a040408197d10441244e01989f4922319dc3d7930a91eb072413b48b998c634e47d045a786460ba470640a7947e4c3c53b85a680cf029c033851090bf4794598972516952176000831713fe29440b18abc909b213418b8001293e0c4cbe286792b1e00a43c39567158e3644a69802b2b76233c51d889b09d22cdc4b88b2e909f00048c6484d80021c1c8c6463b80020c5c31d8eb6906f4744bf7475f8b2645c2388c2b52fd91bce37d8b81286111ee23d8947136d10363c887b3125e02ac3b34347868e29fc1a88a8e8783550c511438f84c203444ec43618de60a4a176c05113be3ecc1e4422d800207240e19020813700cc55d822d056600cc11680930f82012404d817d0002008c0738fbd081a32aa116c7c1045a0af4019809b168a09ac0be8e7515ca1bb406382ed15765efc1b082b5071e4cbc57e919727560c741e6927b062a2cec5a1957b123e0eb4682885f0d26245474d94e30e210e3e05f940504450d86019809b04d605f473a822d05da5efc55d8b4515ca1bb48d38199033e2ccc1b0932f2afa1a021b0cabb15fa0f341b042ed80662aec01986f716662d1c3e0822d016e026c5a2826b02fa39d457286ed018e0e3ca448b4707b62d14365838f057a2444489884d10664bdc17682f1068619a476b8b430d625c02116c17d246a08b21b0cafd1576065c4ed8855109e22e442e854b260a14541b0422d800200cc4e3875f163e09ac0be8e7501362d1455d88372566079c5358b4703320f6c1168893078120de019826b02fa39d45728abb15fa0c74a2e8ff91f1a0b74783475f806609ac0be8e7515ca1f04000802301ba038c9708d9b27c62d3c57e8abb079a0c747c5409b813605f41ce85a2850f05f44bc409b838a000404d83e4845b034c33687a5093e1d341f5803304d605f498a822d0ebe24a449689150fde046c03d8e752f7e2b943768712845b1d341f5803315764c541f2817d0f4a2b4c47a937516661454375822d106e246c1798713069e3b52116c8b90fde152c11c822d0239084615482b3009e04dc10e80ed0422085c507828722764df43c483190bae05f41cf90d516ad0a1e10e821116c60c5435286a11f4202dcb808fc50ba6172c0a78dbd050d2d8e15a8137043a03b4108821706322d8cad0850f16c203745cd4a0f856a04dc10e8211042e1c2c9b7807107320c645078b632b42418c28782b9093e130c7b94b63809e262c05b814d06065e3400884e116c3143c28884c308e52d5e8f6825a905b181c416926896a75ad41cf4b518a1e57ac2894647816a191a3f1c7e30b652d3e457945c933b30d44ce82dd05d238224e7c9cf070d2bce13489ca95bf1354262495f92be38d2566d46f01cd27761e5933f2ffd1e560a281688bf3460c47344f5816a4cca1eec88909e900b61ee802c839b0e642fc41a7834e5e9a0cdc19b0399080601d82008df31be45f245e1800217822e6c5d90b99) (ReplayFast.packedGroup 6 0x127c2618e5f022a3d4c16d8fbb097a426c0568533027642e406b87e5104604ac09e890f06e65dd200dc44f020e0b4c00d8d7b25e1006e083844f02760b4c211801b05d204dc72e401b820e04ec169801b09e636ca00dc01b08c2041c16981150932222c84784f38e1a0ee224cc13b089e041c1698423000235ec07383dd072617d4506881d1cd9108e02b8acc85a7006c083844f08c20b4c1dccd7b01cd0b4e09d8317022a0e2c39582d3164619ac5a442d3a15e3d4c1a88dfe820f04dc29981072852297c09e812b026e1912083c3b9020e14cc09b892311be291a083c107026e14cc00d846109de113c09d811518c602acbd6923d05a612cc2538a2b1ca50ee600d800113ea041c09b853308c2113c09d8317022a318c05589ff0cd60b4a083c107064b0fac52f42d3aeea37fa083c1370a66231a00dc44f05a61264279938d0a5a17fc29986df0846005400c801b118e09d428586890e4243f436f871d020e092c1dc967f20ea559426a857f0e8e0c945698522877300041cc81aa820f09d42858107027a0ee463144f39af60b4a24cc2d30276015c24c938d0a5a17fc2998423002a006c13a90ff0a160c4c6318c390eca1b6c3b18dab26be28f44bf44999c620b4a198d0b108b24242169c2d3000214ea169c44f05a657ec09d813706260aec13a850b0002039c1988029109a14cc029852f1cda18ec603923d2f9e02ecb9c433185a600040738029089e04ec09b8c6306260aec13a923d2f5a248c5fa824f0f060d3c8fe893e85a7113c09d813705760c5c91e97ad17ea260419e8e5e84eb0cc427f82d304ea28e409b84f3027649e435c8a2b183d0cc62818275066213ccb23926485a709d451c83310a0613cc27f813b05a61ee44ab8ad085a713fc18b8b21000213fc1698eb714720cc418984f3062e2a4c58c8b2301fe24e47e3883a85a713fc13a8a39066204dc18b8b211646189c81c427586620c4c09b850309e613fc0008ae111562584b378a97003e0b4c13a8eb71bb509d62818ae1115613fc279827512c2490424c844f041d258627f844f147204dc279813b12c224dc515801c92c313fc2278a39066204dc09d896128f6387c174902292c32b8427f8a3909e6000475b871112c12b863dc84ff089e28e419881370a0613cc09d8077079e3bd44ba8d5f28fe0ba490046058d521812568c2cb02ca462c4ba4ac5889e1fda520c1370fed28e656883310a060004ac780e68663140c09d813709e613fc1988057056a09d400093691b5a559c3c28c6323a21ac422483eb2182231c08081810a6614c47028ca902ca125449b8b088d732604aaf433195a2140c09d8057026e09d42798001073e43fca8686b902b60cc40958fe706e60b7a505c6a7196e312ca2487cfa5fe1f3c9924961862e2c8c49ccb21163641b458c490b9bb60ed48cb48e780020c5c4fa8b1f25d62c82437c083169d20760be8028825f04bc43746118bfa18445d7461d864a105c52d432b829e4a5c1d782190c3a1aac19547d781564bea3ded2072612477a394c6a50f790e261c48ab48e37293c0b18aba8e1f3d1c7ac84ab1bd10f9e04685532e890f461f383d1113d196e6f98f6f09623daa1ffc3ff2fc518367868f1a8bf70ba475385f9869e0cdc74e45cd838e012c0e58001004631f426c93c886cf1ec4394433b842254820b6c30502d90ac632f9508850b3c1c19d8f54847b28c44f181a1871a28e20bdca3101db278c1c98a5280ef0ad4073823d02f601dc14286a3055a0ac495281a1254600a456380ed0c3e4634a4f8d910b9a0e1c5ae86d5049619e494882c92f8906860bd82b1254a0ad40738285055a01dc8c68383070e06842a142b1856a039c0bd80ed00ee17ec14282ad0e3508f60bd823d21ce318a11ec2b501ce0a14351817b00ee0adc158823d179230a4a3f82e71abd08f61b382b501ce0a1435185fb175e180c0bd8077056e0ac4156835f2b1e30a4a3f8349047a51fc6af95c9103a438456287d71b424c6c7be43678a660ad407382850d4617ec5d7860d02f601dc15b82b1055a1b2430f8367231a527cac78383185251fc9ec834925462afc4f58d9116b6517a1b3c2850d46239a0bdc5f9050a0ad4156817b297601dc438417b82f6127c236890b0d460d9c287813706fb204491e43678cb6242c03b84ef00461e344858077050a364414285fb0ef21a8c15882ad00ee0ad4364861f06ce2d245ae8679153e120c1be82c916e50d9ea2f86e70dd61bb41c18ae082f7242c351828500ee1b2430f836709de138c3c68b1f02f61dfca2f8b2286cf187c03b82850d46242c32d870f062604dc27d8367163d1c3e364949f0f1a24e44808907122a235ca698b33168a1bacabd870e92731e3449c867716d22d745a2493996562cbcb1189c092170a142fd8779055a01dc15a8905afe621c68c680e68bf31a8c14285f88e3f2fbc4c681ab14151c6ea0d86b116e51b9639e92f481d3014407442858d461c7c3728023056a1c6c31b9361050a19249d68861090609146db46e580ee0a14372886d1f4648f2142c6370e361c7c15a828527f24d82436c13705bd1b963728637056e192415a813701de258452c479d9406098c4f146e580ee1924372831313fe1b7c501894b13ce24ec4f893af01de1e72372c6e50c9216bc28893ad0c6e1c6c38f82b509061a3449c46e580ee)))) (q (q (ReplayFast.packedGroup 6 0xfac13a80fb062e0cf49a19064810b04dc46381d5027203ec083808520bd075627d8137000e09d426281ff03aa083c58841d5800e04dc26281d51bb5083e09b80070276006c18996c1077507fe09b88c702be001c26284e9027a04ac00083172bee07fc10789ff072b27dc33b91d3241e241a107c3172bee4de40c28c1d115e465c16f41ff826e231c0af8007098a11d418b95f709d200045a58a031662521497588cf04725c8209cc13d026e0f2c8cc82b8826358f40f382b881f704c45608131062609d400089eb062e2aec55e8a8d0b1a19e407d4131872a04c40008275062e2d1c5a58a03150a0c5c5a58679027104c613a831702622d0c0ff83b7062e09d40988b430f4e00046c887930dfa083c9fd89850cda1a6c483880d0846293c2c98a428847083c003861707ca29d42114131876e0f6c336820f000e000418b858d04ce04c491793490e621df4b8880fb293e5b8c59e86fd27f614a4211d64b0fbd0ede13a8001062e27fc1db84218cf20c4c4f343b793fa16348ff4395872a083e107870b000e04ec08a813700ae01dc18982a92f321f3c62586a70c5a32da11ec2c714b904c618b849f067a0facb1e81371c7603540988a50841f127c18b833d071604ec02b86c9047a0edc358801b093e001c13a8317022a2aec5a18b4507b61e9c34b8627162213bc59586770d36241c10788a308ea28ac8a782a92536282a1dbc001062e0edc2118abd084227a2211c3b70b1a0f6c8ca43b78b1a000418b8abf14022d241ed8267076e1df4432423d884608f45a6442384ea2d1a11ec001062e280c5a58267262e08f458b44218b1a26543bf93da8773001c09b8471232e376a1cac00714810cc61898a9085b72bdcade8b0a841f001c10742d38cd645ba124d573169908f618b84ef09f62cc419e972483ff19e40fec313153506c690d8b3a82630c5cafb800104ea2b1c098973d0b6a47d4468877d0cf2243409c8941062628a209cc313154104c60008275158e13a409882632e4a2cc2098d725149104a623a921a820f0c5c19e40d79eb237a42588f32815b00046bd839f0252021e15491c2810b057c0958275043e0614473405f80020c5c6f68b2d165e3bf4585401b80ee015a003c007056a017c502801b0986001c09d80570a6630e4631405f800e04ec02b82b5003613ec29984c31c62021c87f841f015a12f42748317022a318c8eb90b9062657543bc8c3918f21d943b189750262017c91e824f2c42035c0428a811c1e428206bc01b09f6001c09d80570a66130c1898c6304ea0e2c8eb923d049e588449181b12f5a035c5278a451dfa233206bc01b098602b400384fb0276015c2998c6318721d8c274876512ea04c48eb82b5022a0216bd6892302c607fca9f888b1bcd017e00d84c30276001c8eb80ad09f6015c2998c631c6230e43b190ff09d21d944ba813100be42e41af8115010a1f4c3ec97ad12460aa487090f11fc200bc0b581ff1bf1021e09d852d00ad001e07380ad0036130c25e84e909f609d4003813d0626021c30f8077020e0f3cb1281b5027248f463197ad049e1d3c2be92412c323c1437d80d6836b39841748f54827327b43348b46820f006c26184e904ea000418b860b1bda3254827867901fe1ebc34e88fd22be0bec077c2bd2479021e003884f027602b400d84c309d213ec08a872b0a660aec38596472172475c09895d5010e56aa003c01b09f604e4083861f02761c2c274966f06be02b4261811523ae001c077813100be02143ec8859072904c672582e91e7503be00d84c3097a13ec08386fd2a3a04e42fe80ef04924fec31b8421228609d4098976d2f5904c600d84c3027613ec2748aad020e1bf4a8e81390c3e17f407782490626475c0da8317026257dc2dc88cf1136006c274831703fa2a745968971166907f6056801b09d207f433b920483fb19a45984131803613ec2748aad0272187c189840b04ea0c5c0fe8b2b15362ccc33b813083fb2a9c5c58b930cf604c607f81308273041c37e951d0036130c9fd872b0a661084b57940718c5041e00d84fb09860c5c08385fd2d3e5af445586112f3e3bfc1218253282248f41d78c62820f006c27d800109d259bc261813b024a563a056c139020e02b41c5801b09d213ec09d8001231a563cb378c588273006c27d80ad0716041c3958533000204ec27484c303fa0e2caee918b00521ec409c92c912ea46cc169823c83fb006c26184e9000207f41138ce323520f2c18982db06620dcc13389e7140624ec4f84373aefa5c9454a433180020c5cb7a8b4b26922cf216dc01b0986089cb10824f19c602b41c582750276000418b82db14b2288216dcb47153624ec57e41fd803613a40fe800104ea2b1c18b8313149e28b452841fd800209d456380ad0036130c25e84e902760c5c3f981fd07960fa490d82db1e0a217c76c877d03664f744ff42db8276006c26187f3015a09d400095f313fa06cc76c42d3a95e1fcc19881ff1d91092631b84330b4a1e82083c0ad003613a427d813b022a041cb3c8077055a42bc8468db11ea63e142fb83510492575a083c61f015a09d400083170e22213cb7187930d321ebc48388d7290a1bec00d84c309d20004988879d0ab214bc46340d789861564045852f04960882056c01b09860ee429980e71cbe429c05681ff1da902b600d82b52156) (q (ReplayFast.packedGroup 6 0x17cb8f80010a26144425e80ad0a660004011872b0bfa14bc08796d302021b1a056d71f0002144c26181d30b5602b436f895c80bf0e7402f814f00a65c7c00085330a5e1cac9d896d301c204d4080c60f136d03861ce805f019b14cc4be40858bee1b4202fc05f259e0214bf840ad930e074a042d2cf2ea1017e1ce8fbc80af107c6f24037830e06243e5402b8dda142200ed7d72701006e38d89fc800f0214003827500020c5c00d8b43130a00ac00e84fb09d200dc09393e9098a015c02f877b1b21017e59586771622017c6ed8c510a8a465c5a294a720da2cca02bc31704ea006c5a1801d09d22cac33b808509f604ec1c5805700bf2c4436486df0e2a2d1201bc31704ea006c5a1801d09d22cac33b84fb162200044fe802b0e362aecb5d813b1d5a0d046c88b451d421c543648056803b09d4000801b13fa00ac38d831716862c7c6c0866b003a00ac13a801b1b020c5c5a18b1f0cd600047238abb06260214b5d8e3b07c61cfc5278007027624dc7328f652d8216246c88ddb16765e2c02b402b862e09d400d8b43010a001c0008029026e00ac58f866b0fee24dc0668c6f16762674625886d256612bc1e58afd075a0afc0fe402b810a04dc13a801b000e13a48ce84c516562bf423a954503f9007609b8dd28037007418b8001003627fc01589f509d227dc33b84fb13e6252c042800704ea00dc01491a92a3e4674070810113e21314b1084750a8a079448595451caa4f944f3401d862e000400d89ff005627d427489f70cee13ec4f98085000e09d409384c5003a00de56395bb006e280200ec12709d213ec0428007027609b48ce9197003a0eec4368213248100ae015800100360c5c4ff866b093e0214003805f005204dc3fb8937019a27ec63785811339017e24f89e31c8e163c06a8e648057000400d831713fe00ac4f184212bc500ae24f8085000e04ec000826d005204dc3fb8937235a5884baa91971b5259cc26382b512c9006e09b801b015a28c418b8abd00562accaf1867900bd00ae015838b062e006c55e87af04ce021400384fb09d213145588ab508ea19dc11795bb0c3e57ec55f402b803602b418b8abd04ce02140158ab309f62ac477e80fb806e2afa056c31700362af41338085000e00040148137015a2acc3fb80cd126e2ae463784750b02254495988bd1e4d033609b813b21a25d542988056815b021409b801b000e13a48ce84c5156a2abc23a954500bf0c4c546402b862e2af413a866b06260d6200dc02b0036021401bc7b10dbe1da2015c085003604ac136802b00be001c01b86df000e14d201bc6df180e1ec42d481a916ce14fa015c01b2d9e021200dc05f010a09d400083170056527c5a4957b290e234c45a801b167a00dc42e856525b62cd201bc31704da43440f4812b0a2a096c9b181a91669006e18b802b1692521c46788bb1136216c8af82752af60004a4f805f000e006c59a8bdf0aca23e4364815f1825006e0428275062e2d24abd80ad026e04ac1368001293e001c09d81a9006e22bc27484ef15fe2c8458983cd247e0ee415e801b077500de13a8317165a00dc285919d15fe56f41898a9c815b0c5ca658a5110ba094201bc275062e2d24abd84fb1642381c2c0929d14a2496c54e826d15fe04140568bd9256500ae02f8267010a0004a6988d311a21ff48ac802b08a6033401b838b00520e4c083817b09d2058c0db818d155a2cda01bc02b019a099ca6988cf10b6234c3fe87af00be02140008efd25564d1ca2381bb02be08e411a8b3714a61c1c1369211235a04dc1138b3f16020f2c91f9141074a0afc18d83ab16a62a7a015c05f06be000408a802b09f613a458a958f12de25ac585833104ce534c467889b22be00da015c26729a623448ac88cf1136457c02f835f010a000408a8107005613bc07d8b2312ee25cc58c8313152600de645803724a903ee335813880572c240158330819b099ca6988d122b2021400080fb09d2041c77e8b2300560332083c029147653bc0bd40fb88a6099c02f8007027603ec1c583892cde19dc5ae861f02c903ee13394d3119e226c77e8b2f0cee2d7422c9255019b0c4c54f405f84ce02140038001062e03ec1cf90c9027a1ebca6988d310a2068408384fb09d2017c33b972516ba19940ea894f26ee537458a8a53019a10ec8ce80e11f260c4ca4c41d595d23bf456d40cd8002045422d80cd24490686a6988d51206001c09d81150cd600ac6c7901d0d32512409b84710cb62fd46ed413d9692253c5734107a66a2c8a07dc085027603ec36f805681f70214b6780fb00020c5c014838d03425b8c57183d92e4d03ee04286df0f62206c0008137027a376c7f48c50806f00dc317408581f6001c13a813b00020c5c042838b064a041c0ea8b1f0f262d0c27d84e92cde19a46af8b1083ab09d4000831703aa13a4517833d16425df41898a9283ab0c5cafb810704ea00040ea8a2f067a2c84b928b1883ab0e2c000831709f603840ea96e313fe2c4cb7a8b2d290a0c4c4678a9d22be03fc33d899305fa3f1c59a41d5800e0004334839504ce04e61898372820f0e2c00382750276000418b8b2515822d1c5a58a0309f613a4070838d2bee2c5c598831315d6521433b8aa12cde233c902915f0c3e484c15e8d24810b001c0838137098a02141f581370626558a083c0852c7a) (ReplayFast.packedGroup 6 0x13ac06c414d809e05320ffc023082a083a072c0e5014a01ca072c0e701ca070418b8029062a07fc51d959b1b225f14069973b0bdd07fe01f846f09da0394038840906fa5a8a072c4f9007d0386bb88dda81bf3c2c70b82e9200501ce039822303fe037c073803f03820c5c03d8093062a039455297bf294226bc6a386a50fda038446a834729d22afa111c2c303ff07fc06f803f062e501c0d1939a83ff0c5403982bd01ca039c0e0831700f65efca5089af01ee351c3f387ed22be23549bd82fa829337441748eda81cb0aac01f92330f0e46f406f80e100e701cc91e40e1875e44ac1d785c281bf318c039c317009201cc35086a50986345c854898d01c2172427a407381be012415586a3007e070418b802300e6067491991bd13164d7430080e50be2520c055831507d603340ff85e5227e2232072c07301be0aac01f86a301ce06748938065299243dc16c889e80e7037c18b812d009201cc7d98fa10a7e03941f54073838200fc03985f100920c5ca41831503fe01c40a441ff84d60c5c011850b25c229ba0a4c3170092262c01f807b09ce026c0a481fe834b0bec616825680e700fc13580df062e04b406380e7038201ec0d2808100e25efca508073157d069644981e30445037e02483171cfa02dc06f40e58156186206fc03f02fa0c5c0118cb0807f0c5c01f812d014e318a01fc0df062e0aac351944f0d220394356822f01ce01948c694bb034a576c01f923d2e02174c9df90f71e7e0a2c174881f211a42ac5d5907a834b0c5c18a80df01ca039c8c686ad0556513ca4d81a5282e48f212bc2bf160108be18b8a3f01ca1ab4073923d124632741a7833904ae3c1a072c0df062e0c54a27822f069a039c6318b7d0092039401486b0845f037c03d81c1062a2afc07383172f8a3644545959a81bf01c435181fd062a2dfc18b86a303fa0c546f7918b08121cacbc281c1004601ec3cc84bd0a5a1e4c2bb877b2f5a3e7406f97732c31083e025878a83ff2a4c4df8a8b164507f60fe93a30bfe1caa0fec1fd03820c5c8e2850b0046335cb7781ff01261734a5b41ff99ae5bbc0e083170f6e471428581fd1f7a138415080711292462c37c872b00460c54b60853703fe123ca8941ff99ae5bbc8c59785062e343c1e495fb07a219720fec07108121f7c50d41c189fa07049d185cb062e140418f944f2e0207fa0e0c7bb23ba099c3518315041e13f418b8501123e039c2788023045e06b404c827320e2024c0fe9351004e07040cf942b1e7e43dc13682e505d2227c12b881104ea17ec5364275a1063f945e38ec084db17d423d422f845e099c35183150556083c27e83170a02247c07384f1289e5c0416785d30b96511479f90f704ea09b41d7888908f509b607383170a0213f448f8f3f04da09d6172889e84db0c5c79f94710ef25fca117c2670d460c5410784fd062e140448f84f10f76102439697850e565bbc1178f3f21ee0b94a03889e84cf1a8c18a820f09fa0c5c28080e709e201942049785045e57ec128c3170cb908be019826f289e514c51f95350a0e22ba107c4fd0a020c5c0ffc91f247907f604c82730fa104b68d0817d082a04b498f41d9825e46bc10882ba83ab17fc3bc41c781a24b1a0d0c007137906261f980ff2b7a20fc2ad40f1a0a20a5c1c5958f28ce46f43cb87010ca6467c588400180ca41441c585af21ea2a4414b958f000246f418d80f11e560624ad082bd137a2c4c5228d9524160e9c9ac858f15ee2c3c90e8b08831326f45898d9512862c2a078d0510b5e563ca338701052e0e2c8de819d04d62e240788001034226f2032c065027b0c545484065831204f48288065033a0c5c1c580f7034106ee0be85a2834343d458882690b7223543f6811f023a01ecbe38d9483130c5c4de413d863e019618b905106be0e2c18a8a91027a2c244de89f304ca062427880651615062658a8317137a04f458483151522420458840658cf603dc35183170d22034c94287e722be226c49382fb24aa0a340328609052a0af487088e90576247c6768bdb0d4d04f618a8a9109fa2c4487a8b15027a2c3437589f3062e26f41f980f709ce464447c94871616076428a88cf0cf64c2c26d84750ada1cc4ad9413da0a20e2c5568317137a2c54828838b1bb22a442788b1109ce4204584413b8b26399209cc0d30b6d04de5859289253904d606388e482571ccc0ee80f70a32167c4218363124d049e0be852a822b0984522410781a205ea082c14f076504062ea829f2195038601180eb2b3217846d740cda8e64c32056cb2b2b822a6a040c8e1066a3a841aa833f1e01017e40e85ab0051000e02f826b04820974b8f840b0002057c02981c9015a14cc39593b1079e187c297817706ce15ec09a842500063fd40408a4f019e271a040d5f70b6a234c468888522b2020422e8a448103117468e8a73161d000e02f81c9015a14cc39580012e3e014c2978511098e14942528ef706ce127c0e3826b010234b468f8d271a5234cc00180e08103017c0e480ad0a661cac29780012e3e12942928511098e03341e782410af60d9c135870b1cb6187404080e11c4638b47158e210d524f1488393ec81c31c2c1a0963d1c7638cc6ee8e3d0e9e1812066c3cf048215ec000836704d65c7c2c59553068238da056c53300be07244be405f873a017c4bc80cd00bf))) (q (ReplayFast.packedGroup 6 0x19a409241ef800e389a0d2c2f502e3001c18c412580ca2c4a075d03b068a3f3a074c3230b4e1bfa007c00f2d0a1cf409287c5228e1cfc3b787b3125e0c5c01186a3062a0b5c075832d01d20acc15480a102e217fc23e86d682e31a8c34895db1d661f1c18797070942080482e88c515ea1dc40b88145200503a618b8125001e03ac3e296850e7e0c5416b80e504ea3bba007c125062e003cbd080eb01ca074c012c02901cd003e07487630f66049418b80eb05664ae401281a50d4621ec30982150436142c5ac800f09aa22b20d2c315062e03ac61693ab05661a8c0d28d6700c906961598646804b0c54092831701d630b49d592b905525e8407487630b361a8c3a680230d22014440c852d0bfe4e34260943d0db611f4b79845309da1324ae986030e0a448c0d6802529565dd4bbc95d50c5623b40d288f7094e507a0d2cfef1e8a2f1c76540e98d461ecc09283170046301cbd080eb05524ae410d81a501d2077c05a841b1bd5077e4c890e50a1614e42e4808d27c1069609283170d461f24075873925722fbcbd0873d00461ecc3008cbd1bd602d428585c125f9049627c86a309ce0c5424f84c3024a5a1492281a52c8e077c03982ba83bf019435180a105663acc3e3845b20ba1dc44628f5d035f0d5453641a5ad0a0c543519245254a1f143b78065062e008c0d282ab2eb63eaa092c6a30986019409287c91f4e05ac6b386a3024a0c5c261816b09ce591c15d8f630a7d05ae1598072824b049426184bf00ca1ecc2738315062e1d8c4bd816b185a037410d8215059e06bc0d281d1856603920d7c9752fb23ff20d2c6a31acd05ae3b183170b361a8c03287b32606350c37183e302d605920c4c9291fc63f7c22c8d7282d70c5c01186ad05665104244863303dd049618b80232879021e0438317138d021e18b838b073201943c6812502d6272c32589c3010e0c540c44087824a0e6418b838b00ca1e340b589cb290e234448689b5139a2624a7589a9137e139c0434189862e26cc1cc89cb290e23448ac88cf10b61c1c4da80230f6606244d483d91e5a581ca1e85ac83131ecc3838317136a30b415486a11376470c2d682bf079a0c6c39883a882d7020c0de82950eee5cec55f8315153e433c07b87e724ce457c0d28a52824b0c5c1cc89a5140253a446788d522be1fb409284e713ea420418a89e6824b0c5c4d289f726ce033c4f18087062a30b44f395bd13e1021e2858065010e05ac0c482b30d4604920c4c44b0892007c2e98315251905ae03286a3062e130c0b58fa1062a0acc352924512ea05920b5c21b042a1ab40e88164810f142c18b81a9010e05ac14f81fc82d71c1c1cc8fd10d4205ac01386a50b5a2a3c4d083bd05bd05ae1cc84fd03fa3f44383816b062a1a942d68a8f10420b7a0b5c3991fa213f403281f70e0e127c1af874d062a1ecc61685ad14ae0acc4d09583027e42e418b878d0d4626743e788b10d4e32dc02e8dbb10561fe4465816b0b32020c0d789b3138226ec0ef818883fb1c1c07181fd062e0c540d493e30046139cbec877483fb13e415483170046038c0d4829f0e0e1dd4b728031088612fc383950d21fe447c90d81fd0d421a943a58fa0853f037413b8990852b442ca43425197ba245a0ebc19d03ad07f6206872e83af0394be3413d9bee3b9c1748f82826f17b42f38f28822b09a41328115162200cc4f94065826e019418a8a9107e613c4585867b156204f458a8b1709fa2c240eb8b0f113a4df452241d7862e26f44b7896b063e1acc4f980af161901960eb813d026e4be455885df162e2c5418b89bd00ca2c4413495b1161a4654a53976c83af04dc58b813d062e26f49c981fd16222bdc39a92f9062a2a441f282c11612139c15f8b11062e26f4585970303ae5514063822708ea4a9c1a541fd826e2c5c57b8735272604f497c8b150f4a13c418a8b0b152256f441e84fd121a2c243368758826f04f458a8317137a0c5454881fd026e2c4487a908129d217bc58488cf1b2a139c8af8c2d05b504de18b89bd03fa27cc132831509e204dc27e8b08826f0c5c95c8d95161626f45488137258e2c3c3f3875d1d3e457c05595bd04b22bda0fed713062a2a4409e8317137a2c4487a81fd1612139c585867b04d20fcc58a806504a22c34a7486eb2b62233c26d86c90e621f22128c13d062a2a4418b89bd162207f458484e716161c6412880c70f823652128c691133250f418b89bd0f664d9cb8187e7057a0afc44d8af725361cfc3978475241a1c0cb7941fda1022c5209ec251052a04f40fe839d141e0c5c3c689bd16222c5c58480f702710a5614a825189fa283c9b7825083fb0b0c03883170dbe1b84150829503fa1974204817d226a46cc14f42a1862e13f49b7865c83fb1a8c14a81fd08122e9c8d980e6853f1fdc5844295941e1a8c273813d062a0c5c4de8b0b16222c5c33d87a900e20a7c52282a12eda4cf416c839918aa0a5216cd30b08ea48ac26290010a5a3a4a150c317137a09a42738b0b162e49fc09e88cf11364a6c23a915f242603dc3d488e5053e29142ef82e326924794587873124550a7e18b89bd02062c5a14ac25907ca5f7a13ec077059509d61c58029103a46aa139d32f07c20cb43b7426d800e144a133c1e728e9095e03b82ba845f0b9c1728e48844709f42b4420fa4363f34ac192f281b3) (q (ReplayFast.packedGroup 6 0x4360868a6087cf05f48d5415582aa0f9a1e2c68d078908b60be822c8acf08442f7451f8a1a147a01dc03b11fd05ce38e81728abf01442b643d38d4617f20e5c2970b81066e0cd85aa812b072c04a42f787a60bda006c3f10019151e126859888af143477e442d88a6062401985cb04d90dbe229868d06f90bb6352887c831305f43518189001e10b20c4c36f02fa09ac1f281e704420e5c348812505da12849f1899103ee06b427384c32bb61a9435081d1062a18443328c711a7e354c0c483430f290dbe0be8edd2e1617944ec41578d560dbc188408ba2fe055a01fc08b08a60c8c359802b13f627fc27e937d09e227d44f189f701a203e425a840b160a3f2c159803e811700ac35189fe80571acc015808b23ba13944f1832313ea03444fd8589160a3202045c02b0d6627ec3da8a0309ca115a015c6b313f6022c3da8a030056115e4fa86670283161c853402b81161ee450089f7064613dc4f9802b0a8e10948a9408ba3ba278c0458a0306465c344fb408b83ee1a44157927520a6090c035845714021bec04586df2c0614fc0a08cac88af1a44157905313ee00ac15789f30c4e27dc191842522d6226c47e8b6880574c044f783f109ee27cc7c085150cee0c8c07c86b313f617142d489e303ba00ac89d82430116157c50086e70c4e1eac2a386310b2a2dc447e87330ace2b64501845700d641da015c6b313f61e8c3da87b914062804399802b2b69171698089ef07e213dc4f986770d6627ec95c936f23ba280c50087a30e66189c2e2402b8cee0c8c45f8867114245ac212930113de0fc401546b9ae321012356c26f115d0a1607383dd05091a7e0e9917b02fa186234ec8e308751a6e96b8e248d2f11d4343c58f0971191e49e861d846e23920fac27703ea096a1c6c37306460e3419845cd81de484a2e5c2b30ad1168e47582ce841f5b04107400383a6000c239415d82ba00c22a3c6772b71137670a8dcf068637a2062d71313e9011e49785cc808b151c0238044811b2c14062827325720bb404681710552298c10a821105ca148cb0295471a7210dc21a85cb0c390316582821109ba14fc26e82ed056a12241598b050436031415a82ed05661374239808d02e22c14108821b05ca148c08884351e5e3e9c91593ce89bb02340b882a9160a014439193f70bae148c3c485a285db02340b88a63160a085410882fd0a4604447d3954727c60bb426a857d07ce14da176cb05011a05c417e85232a8e09b495c82a9056a0acc1089605075e05945aa9775156102361768071001e0ad41598b0504224df432380650a16059426e93e30a7e4744046853685db1a84582821104361c8c9be82ed271a077a176ca6305da1a1c3c795470d4a003c15482b5016a5d6c20d874085db551c35086a5001e298c50385ac818b03149b7883684f3398c8554007800e0bb2139c00704e507fe0038278829b001c0a64057800e07fa011c02300ad03c601180f083b3001c0ec4689800e2daa341c0070e3d199600397d88cbb001c47a465b80464afa0f8c02303e108a601182288c97001ca4d4645800e247a0d1c007034518ee0038af2814f001c0534635800e2d8203cc02300f1019e00380668c67001c5a8462f800e2562316c00713a1147e003851e8c3b008c4cd4617800e277a091c0070245184600394ce8b3b001c2ce460d800e230223dc00708f5182e00387428c13008c4034605800e20e22fec00710c110f6003843c8bf3001c9d645f7800e22a22f7c0070f0104b6003812c8bc7001c3564203800e080a2f0c0070d9905460038150865b001c1964415800e10522eac0071f5d173601186d68b87001c85e45c18046340a2dac0072fb516ae011934e8b53001c75145a7800e1a0a2d2c023233d168e00393548b37008c9714599804644fa2c5c0230da915fe011940083d7008c0f5457b800e42fa2bbc0071d5115b600390a88ad3008c8ea455b800e37f22acc0071d7915160118fd88a77001c5194299800e0a62295c0071ead14a60038ca288ff001c23f4525800e4f9a291c0073005144e003878c8a23001c8c2450f80465f42286c0071511142600389a28a0f008c77f4503804632a2186c007061913fe0038a7c881f001c20744fb804640a227ac02322b513ce011879a89df001c4d544e9800e503a260c007204112c600397c2895f001c6ca44a5800e582a250c02325c112660118faa8913001c4c6447d80461a7a238c007260511760118e3e889f008c63b444b80462372224c02322d1043e011810e8887008c31a443b8046544a219c0232a15108e01191ec8843008c95e441f80465342206c02329450fce003959a87a3001cacb43bd800e553a1dcc02326bd0ede011938e8767008c9c543ad800e4e421d5c02326450ea6011912e874f008c42443a5804645421cac02321a90e4e01190d68227001c089437d800e144213bc00704ed0dce00389b48063008c0184363800e26ea1acc0230bc50d5600389b28697001c4e0433f800e272219ac00713c10cc600389b8864b001c4d44323800e269218cc00713850c5e00389c68627001c4e542fd800e1432172c0070a1d0b6e00389be85b3001c4e642d7800e2712011c00700450b0eb1e8d968583194c47542a19d063b52042c35b01090a7e3a88f1c84fb09f477a42759d4e17e4306420194022cbc2358b3683fb) (ReplayFast.packedGroup 6 0xe455e895b06e60c7c4f4826508f22aeca43829508ae234c46a807d0c4a188445a89030a2e316c55595eb156e23e4ad894d70d522eb4217867323a5145e55f89e90a2e0d7c29ec39f01cd145e2298ab51556267ca6b95eb156d11e655a84eb02310c7e1b980951462098408c8abf00722af418f820b08af3454a69877f1b310c7e1b980951462098401c8abd09d62aeca6988d1112e0c7c33c8693151a03ec06784e321be1a5c559431f95760dcc04a8a3104c200e455e93dd0c8e09f601c866b1579082e2758aba82332afc01c8abd06e62ac409c811913d104e631387ab0272242448e963682731fc440091c104724c6208ccabf1562046409c815589ca2aca09cc095157e2ac401c8abd0c4e04e40aa41e780722af4333971315810556518837301a2127c01c8abd160a19ac7344139893e0ad45828ac4823300e455e8457157502560198094807300e40aa8119156a13b40f3411986e6046409c8ac08233055410584c70a16046432196090dbe5d2c3e4411982aa046455d803913d22afca4388cf22be09f45608c2d062a2abcade8a8c84fb0dcc09cc0f904162acc0aa8abb06e600e44f482650271082e2738ab504fa13e4558411982aa2aec01c89e906e6082c55f87ad063e2ac4041827d02322ad42738ab2863f055455d820b157e28c401c89e906e613b427c8ab5290e2acc46a80d125410bc628a852126c62ada105ca0f041509f60aa803913d20dcc04186cc8417055455d8a31007217ba0f3c59d156105561b9803913d209942808ab1010613c427e86a10d462ad4559846b224a2adc3f387e9117645640aa81a32cc609f456090fd26fa28c406889670b26082c3a48aae82ab0dcc01c89e90a022ac4041826509e22ad489287e711761fac3fe846b156e13f455986a10f762afc4b48aab0e0e16b49be8731146205543598ab882ab162492c4039863e00e45608373157602540818a3080735c4c04a8a3115760dcc0d18abf29d223543f680391566139c55a80cf26cd00e6363837301a2163c47280f70e0100765598abd00722ae456085870cce007415c9064803b16a45598ab9157a2b0423c8a8d02220dcc9738a3101a600e42c387330cce1e9c4ad81e705e20af41638c6f21be05542d7826912a216dc8fa85992d56007413688cf11a208dc07a80f30ce619d400485e908a622ec41988970ae2145c17788270975055655c85870e660dcc55d809b04de27a412d84eb00220554558808302361fa444b890d09761d5c20586c90a1e14f2178c2f1129911e61b992e71462034c8ba92c1013609944f442f1ab4215dc4498a6305bd00e655c8ac10b0e199c3d3837307962dec8b9892d125619cc33c87ef113220d4481869907ca034c86682f305e20e8408d84790072243c41782c48b532acc1b98abd15722ad45ba889b11fa16a45658ac08b530dcc55c8abd15662ad45ba889b119e2db455d88a50fe24ae40e38a30813f03e45d840958b522ac404a809f014a09ae0be826b03a6073c250808c812b16a45588949012a2e522d4c50d15760dcc22986c70b72171446a807b0fda16a437f80c7250a09b4380c31515191bfe21685c500f6049a2e2c42d15761b1c28683730b7223543f6811b018e25222d4c42d0e05167655d86c706e627a404192af0d9a235455a87ed09ce2acc8e086c706e627a40418119255e234c3fe8239263200a42cc8ac082330dcc51885a90231017e5588abb06e6068c55f850d157a189c77e859d00be27a401480830b89017e3808ab915622aec1b981a3157e2af4313962329d22354364850d1dfa0e2c3f688d122b21dbc1e58705018e017c37f470595760dcc08d8a7900f628c4136870387525f1a380cab115760dcc0d18abf157a189cb1186c90a1a56ec3bf859d0d8e1bf48dc92630d7227a411c94f9156e200c212843c84ab1cf412a8f65157d095655e870b25721bf439e94931d3e095455a84e509d62ac48c18627160a397212ac7b50b7627a43598ab70dd6063495c837301f219dc93a824123fa095423a85152d951bf61b986fd25721bfe0678a308dfb031c55d96cf157e1bf45189073242243444f49477156d1bf6b678abf0a1a2aec0638abd06e6034436a8ab30dfa2ad427184871562437c313859c8dfb0dcc33b95bb1562577c36bc47512211b5655e81f70bca2ac407dc1f715760dcc36b84251462143455d8373019e1b5455a8435156e1b4407d46d594d245aa368c6eb100608e435c45e59462109455d8abd06e6143436a81a3157e221cadd86270106588c3bf89e90d92033c35c82390bca200c2c28ab723721b422f2cabb0a1a1b242f283cb0edd1b5636a8a308df328c455d83730daf493c56046d595822af455d924f06e51b46a7c8ab88d9b2aec36383ed06e51b1e3d687a9157e068c56045c5862a18c22d4c63106e628c42d480f9156a139c559858f0b8918c651889e9157a18c43d794872626410c55f8ac12d9e2ae2323c4e3156518c646a87ed06e617f6067811a8bdf27a41b98ac1019e493c3d49329157a498c55a84ed156112c606984b08bcb16cc46a83730fda033c8a695d8883f0df413684bd21bd091e36f87b10ece107c123419983324cc22e5c0cf0f5e191a2e2c0d10fc510c622a843083373ef40cd45c1a4a60c5a2d5ce8d1f29071e13081c684130e6410445998f522b922b6c0ab1845))))) (q (q (q (ReplayFast.packedGroup 6 0x25dc9bc814300260a4c440836d18ca2b744019511163500de16d89f500fe01f458f8b210f5e069401e826912ee00a409a80cb022e00dc3d886df085207342dc8af900722b7446988db063a062c2ba885106d20dac9bc814306c100de16d8135019600a44fa807f00fa2c7c59087af04d225cc4bb8b23290e115c46986210c4a245401b8b1b11f228242b287e102c2198cb924037806e131c17240378a822c8459182db163e00f4134802908ae18944fa948711b6233c09a8117019601fc03e81a515261ebc229897312ee2c6421a815526f208d411d818b030e00dc56e87bf07fa0a5cba0803b1ef5055616d80cb13ea01fc03e8154826b00a416d89f500fe01f458f8b210f5e09a409a8b230d721a2422b823901e605549bc416193ea2c7c01e8b23290e234c45a845312e625dca1b8b1b122e37ec47c415593ea2c7c01e8b23290e234c45a8b190052114c4b9897701ce0e7caf58039286e05841284135963e2c843d782db04d216e435c88db046e025200ec2e5098e2c7c16d8a47019e27d459087af0a121ae446988db046e08e43fe80951646113400e411993b209ac5ca403d84da0b6c01e81a3164a2c7c08c8103148d046601e82db161201c40d181d10232020c4fa81c5073a0f947ed4119807a0c545498b1f05b6068c59287a904d24e64867403d84da04d416d8b1f164653a446a87ed04d20c5454980f7023a04640c4803c82330b6c58f8b09164653a446a87ed04d2046403d8315152603dc08e80c70d46233c8af83652f6e0a3417c82bd0775046616d8b1f164653a446a87ed04d2046408f413585b62c7c5848b2329d223543f689f52382046607b8a93062a09b207dc2db163e09a47e9822916490256172826d08a627d404a8b1b031a1c2c16d8b1f04d22c84a6988d3116a25cc4bb80fb084a15343bf86ef0de22d749ee85e70cc61f5207dc1a515261a3408884c70c9203ec1cc9339052e02ec49a809d20b103ee229809516360b6c58f82691642534c46988b510ae069456e92492b4e5a8c9b24095900227d40d28a93163e0b6c1348095047203e458c951104da44a412582432d46039c0dc815f0072058c5238221011a5c2a04ac5752a222b7201bc5750a3a315c01b882a80bf063c3e1403d819e291a01cc0fb158200f451881191576017c2c28ab900721bf400e837301f21ae455e405f812a046402f8039157a2aec3d7801d06e603e43de8475026a577a02fcabb06e600f4518826100722af400e867701f22ac402f8ac10b2256545768459176d046604a801d00722af433b837301f203ec560971309ee27a455881a310fe2afa07dc03d14620dcc01c8abd2e1a007204ac373007a28c4130801d098e00e455e8ab30b52034404a8255013e2b0204ac03d14620dcc55980d1003a00e455e80f915761ebc5af403d807a4dbc55d80fb15820dcc04a89e904ca007401c8abd0cee4764a69403d812a27a400e84c700722af433b837301f22afc08c81550b5213dc01e4155823202544f4801d00722af41b991dd0f0a48aca17847505e22bbc903411980722af400e867701f62b0404a89e915764764a4340fb86e602544f48265003a00e455e92b91576017c3d789112e4a1a2423a84ab018e577c559403d90fe2ac200ecab501f600f4275842f007a138c08c8a31012a27a401e84530e1600741148ac0803b2acc1b980d300722af4335850d15761d34b6685990b1a47c400e88d100fe47dc1698675106631d41e582b924460bba08cc03d023258241e58039157a2aec3d7837309c62acc2c780d10c3a390208ccabb00722af41b98ac126261644468889709c62acc33380d1097211d436a90de807b00e455e81a3007a0254b8f86f8807b046430f803d03462b0401c8abd26de13945188ab30b26199c853403d86e62ac44f4808300722af40d18ac10f4e256c55d92af10de498cb8e81bd11a6057c31880c7007a03d407b80f3071622d40fb8a8d0802147c3798ab728521bd45558297224d04664f48039157a068c560978706e62ac40418039157a068c56087a711aa4abc55d84e5156600e455e837303462b04333871726de28c207dcab500722af41b98abf0f5604641c580fb1562189c0aa868d0222079c4f4918d0106376499c8ab704161094270839126c6145422f88d5255e2aec272874488bf00e455e83730fda240c08d9781019e2b040148a3087230dcc0418039157a22dc45987ed1206233c08d9781255e033c5608abb257228c2105d4d728fa117a0f3cab1157e05541c8877d012a28c4088868d00722af455886270f56082c483869903ce2aec2f2843d09c22ae423a91e083cf13940f38ab284170dcc04a8a3104c200e455e88d729a6082a1c8cab106e60254518826100722af4add820b957613948f98ab303ce034472f4155957e00e455e8373151a03dc33c960d15aa241c4f487ef012a28c413095bb023a2aec068815481f72ad407d820a863f0d64194850681f72afc08c8ab501f627a41c8918d08a60e2ca4388d3119e22d48af8479156e23e4a6b8515084a267c18f868d0222138c86f874526710c7e01c8abd063e0dca23cc039157a0dcca5d8dd9051a0c7a07dc095146210bc2758039157a0dcc55d962b11a2225c55d8039157a0dcc07d80cf09c6437c559847504fa1a1a217c03902e10c7eb198a8c82332ad408c8453157e) (ReplayFast.packedGroup 6 0xc062802d801a2c6c00e8b230dd6000c16d802d062a13c45498b1901ee00dc523803b1612109c92a80cf22ed00ee0168501000500de001937d005b007459180030b5e0b6c590802d148e026c4898037161228ec09c4037800600b45238913003a2c8c0068b1b05b62c84592800312e625dc2758b190cee00e4057813319f900b60fb82db160a0cf40678e5e803b00b400e8b092442000a016c00d16360074584800304122b740cb83f10f720b6c18a8b21005a2c641fb80f90cee27d41328037164a49dc8ee8a46806f000c16d92b90dbe3a7c52384a3163900b62758002803b000cb8f82db0346000c229800d163627d42358b1909e22c840418b250f7219a46d882b70566462c0218a6b2751003600182db001a00dc584801d2e3e068ca888409073227d485b8a9316420b2c07b82b713a6470200ec03716120034383800305b62c8c00e93011992519c1469647152613c407b883b1641007601b8b09003a291c12f800d03521c1c00182db13ea020c01684f1062a2c6454980f9224a19ec3f3915f0c5a0a341c3838b24ce00e2016c02d006f003400190ff0a2a007452382db0d660abc58e83c3164a0774ada88c3101e58ea00ec00326de0072016cb21164627d400682db1612183409c838b1bb10076001800d035254ac137801d052e37648e18b89084618240468edc803b00340019301084a4df459092b9164a2c8c3d282db0b5e026c4fa8265152618342758b19252a4952006c003005a2a4c00692b9164a007458484eb0a022c64590867b006e00d647e91d2803b000c006936f0006003422985af013600b49be860c801b007459080030a022c2452382db005a2a4c07b8add0d662c740ee803503465c4c591800d13e900d600186b3163a00745908501161200b454984f1163219ec523825f05b603dc56e83f1164a00d43998b230b421bb43d287ed114204ac2b0811f24aa245422c9464803b1a44016801d00060abcb8981a30c190076523801d00fe00d65238b1d03ba0f0c00182db005a2a4c07b8add00725d9c2cb971f13e900760018b2300fa2b743768691216e2c940168a930cf20fc400187330b2a168428c86270fda00d400e8b08805b2b7400182db062a2c8401d87b50f722c94591802d1612263c4898a470d664b9c58e402d95ba000c01d87b916461ed459287a3062a00b459082f50a82114c2758b1900fa19dc37683f100060b6c39985a10ac214644508851006a45ac52394e126ae244a01ac2db01f20fc44b9897704be0774892811d0a3615d401a80c90326017a01dc315005a0b6c01d8a4704be00f404ad17d163100f601d8a4700060c545908add05b613ac584803d1646263c4fa807f163a5c4c9738b2480ff1acc001403d800600f403ec6b3163900f616d81a3164a291c18a92e7164100ee8ee8002805b2c843f491590fce000c16d86b3163a00dc52381dd005a27d4b898b25078658ea016c0030d662c740ee825f0fd245643f38add07e20b6c0c5851d01f22c642758b09131e2c8c0d18b25005a00e201bc0030d662c745908add07e20b6c9b792b912262c8c59290b70dda263c39984db161219dc00ec4eb1631000e16d803d000613b458c8b1f003a23543f69367018e233c8af83150b9a2a4a00ec2db163e00f4a7480fb1645000e172803d0026029401b8b23003a19241ce8002803b004c01e803716462d5c58d8b1f05b62c843d782690b72234c45a84252492007456e4037963e0b6c01e8b210f5e09a42dc88d50fda004c05281ad08a625cc4bb8037084a10d458d86eb0da2200c11c81850322065408f9133006a291c06487c2806f0694549868d007a004c0528b1f006e452c01d81d302fa132c08583aa807700dc38581a515261a342638b1f05b600f459087af04d216e4469891510a222d400980a507160e5c56e803925b21b2467591b902324b7c2658b1b021601f201bc1a51526437c23a868d0222131c58f82db007a2c843d782690b72233c45d88d310a222d400980a5006e2c6c03e810b017600ec29297fa80fb2a4c229914b0756380c85d838b15ba4924ad393648077291c0d28a9321be11d458f82db007a2c843d782690b7223544818013014a2c7463791e10ee6187c2399203133900de0cf86f72e46202c52385150ade2c7200ec013007a02940d28a93163e2c843d7819d073658c48e38c212266074c151814f2ece291c0af817f0756269c24881f080272c7c59087af05b609a42dc88d511b61fb401d8b23012a08dc08f801d006e004a01dc9f500762c6c0c68b1f05b600f459087af04d216e446a87ed119e226c4698851116a1ff40d284530e16535c03e8add0162316cb7694350aca01744ed95a700fe05149b383ff240d01f60d28a93052e032c16d8b1f13ea00ec58d88f90a2a2c843d782690b72234c45a94d7084a069454997251632437c3a295a0807700ec591807d019727d416d8b1f04d2007419e8029006e0a5203ec03b164600f42a089f5034a2c8416d8b1f08a609a4b928b190c6610d456e908d29c2316a01dc03d163e0b6c59087af04d216e446a87ed11b6192404a86fb046e580c08f80138e160cf459282db13ea2c8458f82691fa65c949ee88d311aa236c3bf867510a21fb448180952f0208dc9f785590196004c1c5804320f5004e11a82db00fe01f40d28a93163e2c843d7826912e6)) (q (ReplayFast.packedGroup 6 0xbe01780a5015a233c34a82d90b721eb4189839d048d02b618a835501fe19ec35086a522be226cade82fb19164a7494d8363057a0a3416b8475249a4d2cbdb86c102b60e5c197402f86460c541aa802f290e233c8af889b2b7a4a7494d836302520b5a017c31506aa03fc22980730d2216f4474910321c20c4c05688cf22be226cade8c8b253a495494d836305ae248401784750e9208ca056c69504520b6201bc0fb006e139c2788315024248f4093831705b204ac616832501aa163c056412bad8213b49e38936824f1a8c27384ed00ca05ac18a84f1006e03ec090923d01a6049c9e38fca824f0c54278812b153603dc276806509ce00dc07d816b0242049c0d18b4501a648f415e86a10d4a30b439781230dce4a143f587e7122a457c17c82fb051a1ddcbdb838b0e261b243b4412b862a13c401b80fb024248f418a84f109ce13b4032803701f605ac09081272d8204ac49b820f278e30b4265412b84d213b4032831509e2139c01b80fb02d6048409381a301a601cc2d988d111aa225c3f692850236047454f845b010608dc3d684bb13ce047c51494cd04f9049e0698aa1168e03dc13484050fda23542d996b713ca083c8398cb70106280a090c00f00e20b645508b4721022d3208fc00f0312049a08bc22f1bbd03ee273800c806f139c01b800c81cb0624be3403789da139c27886a1022e00dcaa38fa10e464e34582821b043a077a01bc66d006e135472f898101c900de03984ed00ca03ec22c866d02d60c543518c1f295e5b0401b411789da019403980fb08b619b483d40fb8cda13b40b58db081cb19b485340ad801e396a00dc4f9160a140427683eb07c61cfc18a87c901560964056801b133a13b427c800d160a28ac072846f126d006e00684cb062e006c5958b3b040e3aba056c3eb07c61cfc3e487b3062a02ac12c86a112f613e427680a50dc602b4b1c967323025bcc299888281cb0fac056c6a301ca11cc18a932105da255423787b3062a4c84176824f01ca13e42768a2b057a2c1494b80fb12da42e485d91b90d6a14b42be97230e12180c00684f9160a01cc35180ad0bda179c676870f1e923d3406985e0815b0c5427c8b050a0213b422980730d2218ac4798825015a11ec49f828b1bd102b60918b05022e132c18b84b11546047405687e6822f137438782e9146d03ee3d9831526420bb4350824f09f22c1428084ed04ee042cbdb839f01f60d7c1de86110306045c4648922822f13e4582845300e61a8c34891d7094a33b411f8df882170c345f9837f054d03ee99b839e81cb118423484ed0a020c54990824f0b6a0bb442981212f6e096c13b81c9073a0e5c35e853681930fac16140c585660702058c38913ed01ce06286a3215602c403986a30be60b9c82e80c905ba03ec08581f701ca0374071821d042a086cbdb831517e600c409f811f022e3e5a08fc0e301ba21a42e98efb09ce054208bcd6d1d1e06cc0b4410b8d460b9c82e80fb001e0faa083d297075e20741f240c98d4602c40838351066e0d3c173905d05d20b740858f8f01923a3c7e180ab27d5042e08581491cd6505470b410bad16177474d410785ce41741748e2905ba3e5c2ee968b1d4902c603980b1098603ee35180c501f60ba485540fb8d463972062c6a31ea102de008803081631a8c85586a31ea21a8c173905d05ba0c547dc80b11f4e02dc05080c5001e01cc24f86a327fa552c16783af01f6299453640c58162003c35190831e6a0b9c16e905d1f5a0acc18a978f03fe3e9c9d58da327fa3afc1d083af1fc6051406280fb210902c603984c5062a02c207dd0fd0d61031636e8345160d02d6b04963c81635b04064407380e602d43518f512a7e0b9c046905c80e71a4405880732f6e003435180b51cc603ecb6180c481f703ec35187271cb903ee35190ab001a12cc35190a48197041c1f940b18d4642ac00686a30162397425990a4816b1a8c85540b1801a02d405840c98d461a9a039c00d0d460394039846f20f2223c13c40c588e6059409240b1960a039435186910162049413c872702c902c63518b0501ca11cc3938278815f13dc27591dd0f0a02bc33b80330cd200344fb80d304ca04743f588b50162050459440b1806627dc9b78b2f0d6650bca918b26815f00cc3d391d3120e228c006881304ca27dc2688b7508ea48ac4fd4095ac8e5534188407f817a1992021c043056e12b2021c04300fe12b203ec07d05f901fe789969b203a29ec7c882e7009204bc05b8947200e3a840fb80e5043617c40b88031060605649f890151f920d0ca79407d8382142a02fc35b1d41010e3cc84ac807b14b43a2403bab863a546f04037a10e12a4848402d88c2394200ec2b502c9003600182db005a4ae45238037001a22dc3f6801d1612020c2fe401d800613ac001802d2572291c00688b70fda097c04a82da801b0074591803b16421eac0068b1b006e0634001802d2572291c12f86eb05b64d8c28a803d1d022c740ee804309d62c6407c867700be01f4977856b0b3d01f667785631999017e33b80f908ea31bc8b192ef18ba33f41718be2808700b40068b1b006e007459193630a2a00f474081ad286e109401d8b2105b62c24306846b131e2c6456e81110d1a437c6379338807b000c016824124e900ee01b800d1636000c16d84f1163211ac2808b08806f) (q (ReplayFast.packedGroup 6 0x2f4c3938f2e83c7049c1038209041609340f181e5042607a40518e550622058411884208417049c1db9219024e081c014860902aa376a104c2df040f09cc8cb4025a4e20092101c483024d080623897630c0907f63aa8753215d07ee06e83ea83f31ebc93141f184d64a5a0f7c5370932154432c84c883cf10b40dd41df856a49c2044c1fd162d016649288750fba058c0fd81f91e42016404441d795be03920e8c5af01c902d619a80b5173e1ebc0de41cd8c3e11ca0e3c6af011a5a0a007c00f06dd071600781ee8027003c00941c1801e107a0dcc00f142106c60078a228353003c31a41a5801e0f02033c00f00cd067e0078632832f003ca4f4195801e26b20c9c00f14490646007860a831f003c2ab418b801e10f20c4c00f0bed061e0078202830b003c2ea4171801e170a0b5c00f0aed05a6007855a82c3003c14c4159801e14a20aac00f0a49054600785228293003cb5e4143801e13fa0a0c00f081d04fe0078c94827b003c6484139801e5b8a09ac00f2bed04ce007957a8257003c9a94129801e1a3a093c00f02e10486007837c823f003c19f410b801e2d2207fc00f168503f600789fe81f7003c17e40ef801e0b92072c00f04d9036e0078b7881ab003c5a540c5801e2e7205ac00f174102b60078c6f0a4657c4292409b874a19841ac4087872a0e02039c5f513aa3d82038c7070e96470a032d1f907c500fe1e580b4806f185c7d0402f84020c4a016d50d2a65006e1819438801f0c54039801b09f213f4032802d005e0d5418b800f0a260c8c01b838b010e0cc40c5803f11a6233c3fe889b253e4d1a01fd4871fa60c4c0d182d8806f006c27c84fd005e0c5c00783230a260c541aa802d02d61a8cbdb828d1916210446b94871fa60c4cafd82d8801f006c27e802f062e0c541aa802d09f205ac032800f22f2062407281d7033e0cc43ad8318801f1a8c35286a1003613e4032816b005a0c540178355015a233c07f84fd062e00dc92a80fb114a0af44218c8b051a5edc0c48325262648f400782d8806f109421383190b72584c3d68312805f00b400d84f902d6019427e83150d421a9435180f9005e2a6c01b81ad013602b409981230fce33fa01bc5130b82433c3f3915f1136484c92a82bd084a359c2618cb6805f00b407c801b09f205ac032831500e609a4017803f006e3f4ca7492af018a0a0c501807108d6020c59c8cb70ffe1bec99082ec818b03e400781a31402020c8e08cb72c8a1f9a01fc9e7206a1eb43d48a9f03462a82017c02d01f2006c27c816b00ca0c54017803f1452040c0678aa11552068c54f403f831203940eb819f249500be134802d01f2006c27c816b00ca1a8435280730d4600bc01b94e9007e02b43f3811d019e29540d18a52815b457c44d921324aa0af42128d670abe307a01bc8cf11aa226c3f6925508b2351a017c02d0cf609a407c801b09f205ac032807302061ea44c9802f286611641f6402f8e9a160c01f8a4b149a529c24583e9117100b600d84f902d6019427e8037062a0d2c54a8b2b01ee00b4524802f16621ea481a89f7007f0ea4072402f806e006c27c806509fa2cac18a8a95069603dc0168a49075a05ac08f81a3005227dc5978083052900b61a58103019e2cc455481a3165d006e01b83150d4a1a8c006802d06962a5406980f7005e2cc4007801b0a02031495c8b0b149248f413096c1250a1f9c17b8afb0e7e02b406d8d2d12ea020c2dd803e815b162490d8b28803700b401b802f16620c5454a834b01ee00340698b2b075a10143f387ed22be235400d8c2d15f60afc17d87770b71006e0068037005a0d2c0698315152a03dc595850b005e2cc4524858f11ca1eb4597801b2c1100be01b8315005a2a541a580f7001a034c0178b2b075a16da017c00d0cda00dc016834b01a64df45248b05027500b6006831500e603543f387e91136225c017835501a603e40168a9b0a0201940568a9908ee133c22a84b5096e28a433692b9154102b618a802f005a2a6c352820f024e48f2016c315005e0d5407c800d01a603543f688d50fd220cc8ac87e7113600dc2d782690b6e142c550800f015a03f49ef8475094e00b449b40ad8d460c541aa80d304d203e42db8aa1001e33b422980730d222f6c47488f121c21f6c65f80ad057a5b040778dc7027a0f2cb0085b281df0c541aa80ef2c1253a454f40ef85520aac18a96c1001e0d5406980370d4a093c99082ed0216090c07797c722da091cbe240ef862a0d541348a290b1e16ca056c35501a60b7c3e783cb05560aa465b8ddb17c222c440e820d145100be06a87e71136457c00680370cf603fcade82fb19164a7492a929b057a0a3423a80ef0a16048418b802f0a2202940564121851a03bc00686a301a6048413485b7247a003c5828b031682074415d808d19e104860d88afc81df01cc28080c500ca5edc22c923d011a1f1a06ac00d062a01cc34880d50242034c07c81c7258e046c1328129025603bc22c81250a0204ce4fe809b149d03be07780fa8257279c04d8a2881f719ec07d925482530354090800d01a64b1c3528b050136477428941218d4a0c5c0908127a3ba2c12090c31506aa003491e82bd2bfe11dc10782d681f7507417d40d5801a00dc2d7850b20aa00bc091851303a20a1c0568313119e1eb42d894fb0b020b6416b800f20e5) (ReplayFast.packedGroup 6 0xe2057c3230012034c1398a0313fa02bc27580f913ed034e00480d3002e27f2069d7b50cd60f9482f40cb801227f49b78a0080130c8c06981270b5e127c077866b093e00240e8843521be11d4191962b0646234446a88970fda240c25b811b0d32102c03d81cc801327e4191849f03a2002445988cf2c550026191866b0252114c004858d0b02032c23a81e3143e149c06b80f5144e58ac46888d5112e047425b40f58a4e123c22182091cbd035e247832304d21b44513844309aa082472840cb864609a486f83c5084a10dc36880cb03d249ec915844b144e1b84ba340cb943e281450e40098cd64b0c13487af23be0b4c86e88e52e5a234411c80f301ea00243bf86750ce620cc44b80cb097612e42f580d708ea05bc2a741298cd6127c1918b0501a6397a08ec2690f5e1fb4481811d02361a64004862511dd03de8c58077079d035e5da92a90909032e13d827f05dd02c64188825058a2ff417740a9a4da1e440f49231090e4cf490e96b30a42151c2708cd91a7219ba013c16b004d02161848128808f31ac02e9280806b1e5c1829524804f46f491980ab2371005e95c971328da1b7c371801709ee13ac93a825d0486009c1c58a3b231a0fcc06580b1006a1d8c05597f328460e1414682970f2e5f1417f87e7258d00d6b89946d0dbe009c8c6838b24ea090c3719493254a555c1d24027802e13dc006801724ea0904a3684f7055e13acb8992b901ce00d40238531004e194404697b2804f51b400b82af25725c4c3da84f709d649d412080470a621b7c42382430dc624dc042802728421cf43ae84930156126422e86150afd021600b84eb0f6a13dca36893714564ae436f8847092e5554564875c80d7035c2598d5c80cb016c77540478a6e391c9f48e4e806b51b436f801701ce1ed442382b524ea090427b84eb0dc611842968e81006a023449781cb008d00d6296846108de14cc15a80351daa429c1508e5f21463d4c8558981028e17b45c893d121f6009c6de9774806b00d425584b3212e0e8c1718fb6806b397472d8d2b1cb2373472585e7094e55dc0a38e5317224f4424a80a9004e36f41ba864d1c265d246fc4017802e51b409383b700d65c4c95c92750482090c122803506020194a4992a30e7649ca032c6e30dbe0f8c8fc918d0a79005ea3686e30db61b7cb8987b5257203ec1dc913b0482090c1228127006a0c0400b839f00ca049c180946d0db61b7cb8987b5254a4a8c16086ce802f049ca3686db0dc603ec1dc87b52276090412280350602090c95c8b0500ee1b7cb89808529264a949518047074a51a42d184450882463400b93e91d6a18a2042d46d0dbe5c4c0558904806b51b437192b90d164ce41d2856d0c32524a001c09f169a0c4c0428b450006040c5294003813e2d340428b450c76042c01a800304921634b6688d1112e243407b80c7097211d490d92bb160103de0858085006a000c189809f169a2d142c6824901a6399201ac1e9021602145a287af0626149c01a8b2f243a121c93692312d661e3c3c885150a42151c2708b3709c6109466c92af11a622d437a854915d2063444a8a00806b07a404f8b4d010a2d1431d8313021600d42bc8521166e5b4458a95df01a3031c5334035821619dc04f8b4d006a0c4a04fc085168a0c4c085809f01a2294c937927b0dae2cba068c1f7013e1b94189803901a2090412581f303da2c048d283e3019e1dbc95281272dfa03dca33865b15d20c747089687039d03de01c8a010d9e30541c28ae881a3027c0858085168a0c4c8fe921f08ea29c4597409f810a2d14189810b000600e404f8a530b1e193a04fc08503d2027c90c817d2c22023470180e4813f49ec0858085168a1ebc1898a01005206f40f18b14810b071c529809f234a00e4580810b062603dc591838f169a0344130808507de1accb898b37140206340b18205101220143fe851d01f22cbc2758b15010606da0e3c0f7013e4ae40f491450d6609bc01983e508fe0894b4192ad024e0cec34182972fe5021608580f7013e2c040ed8a53257209241158235046e2c8c3598b3725722d3439a810b0f4e00cc500831301a60f5440980af023a1dfc58a87eb0fd2020c3fe88b5106624342a581b705e60214a98403588ea00d207bc1c71402139459780f7062613dc2358b14838f042c2728b2f0cee0c4c0198a5304c2071c5a687a701f2027c58081db0e6a1acc2dd8b370f0a4bb497a8ae9072e16920e3d2b914a60c4c130810b09ca2cbc33b80f9019e04743f3889b09a613dc58a842701ef1acc59b409f8626042c3a481f3013e1394597857d01f211d490388a50fe203dc95c8a5304c233fa07bc10b013e1394597831303e61d242be8475240e226c47e867723a62d3204fc10b038e2d343d38b230626027c54f867901ee4cac52980331402099440941c782160c4c59192b914a60344582866b03e647f4740875d1d3e3994055852d00ee58e47248a2b278213aca588b14813f2c8c0f987490626042c5a6824901a608cc019826f2456397c50080b92056099439b804f013e5a0c0e38b2f0072044413a92fb108a3152119c10b169a1e9c1898a531d0e164c118c75f120e24b490b4035a40e226c01a422188de14fa107c3470d0232920f5c1eb079108360cb89530271082e6ed834f1161078e10392b903c612fc07782030413)))) (q (q (ReplayFast.packedGroup 6 0x24401d85e3002a0adc159805f00de005c13b80e50126465c0ac853b0989024eb648ba3076a0ebc3fd83a704b600e4325811d099230c4064405780ae01a600b812080af024400a83ea809b024400a812700de013201dc015024e017c037809900761814007c7890b76003a01dd23d01260acc093830300ae00ec00a8091056e0acc02f806f017e01a41d791bd01a101a600a809107d2465c00b806881a3049c18282b3075e0b1c32d819907d6132435e80390193478c87b834f1da502fe01d801501220acc1f5811d002e325c034c4c501c900ee00a809107c6049c037803b009b5684090801707d500ee2cd82b306060ebc1638931023a196c2968198802b005404c81270076010e019812101ca1a34088891b0942173a01dc0150566252200ac091056e0acc093805f00de178c021804b009a01a401c8015017e56841d7803b0bf643da05fc267024100560488043002a012c026806900720f842f196c917460acc09380c9288a509c05f91d1041e0382064c03907c201bcad083af04ea2b7c0c940698bc65b2415b82b300d2039c093806f005202fcad084d505aa174c36994bb15be24dc75b40bf884a59bc09f8f8907a203d46f64069824e01bc0ac812101f61abc262900f05621272021c0910bc65b2415b82b300f6017c03793b700da29dc034808700724634021840b25ca17ec78a4069a76e02442f182b300d202fc1d78eb8817f01b45d1805f00de0ccc0ac93b50d7e525c0174069a76e01a4048812717463bc403682b300be01bca5d83870f2e0c441d78159005d0206096808101961aec024806f288213a423886052d921e5c3c89233222d02466318091017e251c7d040bf83ce017a048c2b318c604b404080cb0d760124093806f27762e8cb64847101225dc43cb879124ae3fc2048c12718c64eec244806d01ae0acc096808108e2017c048826f02410246159806f0ff602fca5d802e80fb3c8c71782e9208d01ce1ec8a5280bf0324039805f01be01f427280170c8a3fcc048803326de563a048c0891a3a13bc71d407d80be032403e80df00be0adc09382f500e6005c58b8089024a127c0488d1d27260684585932d022a0342048c06f1e5241747bb80910bda20b482340df80e62c5400b80de80bf0324039815302c22c5403b8017011200e41f5867d00be04f407480ea82c301cc00b808920be01cc00b85de82a701bc15d80c980e6005c044806f056a054c1598db91ac2356c303946111d2438409382f505220d7c064803326de0e7a0a9cb1500e6005c03d812705ea177c0b180dfa6de0faa039cb15034602247a98b150346054c15982b5024e0bd42ef816307ca00e4044828900e6058405081850d920d1406f8cb725f62bc206fc06f031a4bec06f816f1ed10616159812700de06140c6830502e642d40b78f86831b01bc353816f0f9d06168578cb70e421c7411e4073962a054c01c828900e60acc0d182b5024e0bd42ef8163073202241a1835b030a066c0b790af031a35fa0cdc06f1f0e3da40c6c7210e3a55d489685ac830b0f940939003216a4becaba957d0d4e43f410d830b0f3d05860378d451db605bc7454153962a01cc0d1808902a601dc0b0805f007105860d1817d02c204f60448f1b0c6e18fc03785df23663ca44a9813d07ca4bec12983d3063d058603b81a3162e022401c85df01d603a41fa835120d503a601c821d25f6376c1a880e881d722240754153962a01cc03782bb024e068c044806f0072177c0a9827502c24bec08b41619e5240341a78eac82a701bc20a812d02fa449c05391b31fe501ce58a80730dbe054a04dc09b024901ce0b082b3056e1cac58a405f80e63c6c02f903a82df049c17a860727fd058658a8161024e00fc17a834102c701bcb04905d1b2e02247948f7728c220a4635416180ee0ad41b3815381120fac68e906514b60f5c0a3c0f92435045ead08120813729141318b1080df026c037923c8227045c717409b8602049a037c06f00ee0aac15481c500de01dc04d82ab0552051c8c595fb02d2044ca1c414780de01dc04d82ab055205ac0b481130d3e21c2040c081007101be037809b824e0c047d0406f85560ab4154812702c205a4180806f043a4f8c08e8153013504a607180dd0061026e29f81d300a200c406e80090c7a16ac16e8f4101cd01be58284c30252013c3b682ad2d122c14093830105360614037860103f6026c362861882530aa408e816b2fe104761a38038822702ac0b583eb0173086cba8406f80de2fd425f923c810b074c004406f97ea01bc582923c80df01bc32b861509ae0212037c0b9017a0c1c03784d9022502e60a382a9023a2fd409480b914c640ac244821d27c6085410d816b02c61e3c3c2876327e61d241f24163a09a058c3b283e482c716b40cd81ab0aaa205a0a3c2ab05522fd43e382df1dde02e48158b05009e0b840d981bb0011047608e812997ea48f208ec0b914c640ac08e804f011a05ac01c8347065e315492f411d817240ac02782a9019503e6090848701c9002600489f480ff137c03f40f58f4e19a49b540d78d1a044448d40d3960a130c29f40cb869a00e2054c3cd007100ae27180a8801303f41918009005619ac4f189fd015e005c50140af8f4e164c1ef82308057002406580d304e627f450180af13e6189cbc08901122a00ac4fc93850d96) (q (ReplayFast.packedGroup 6 0x7cb468c62803f318c03482b3002a000404d8175003d026e03482b3002a000404d92d500de551c26195a101f5026e03482b3002a000417390ed0133551c7d04069802a000c7d88465159900566318003056a0adc7d0830300ee032c034870b0292053400a943b2195025603b80030e1622ac0a482b7056a00e4000811d0196523c04984830242005c1f5826f24820b3414f8ea106b651ea049c30500de0ebc32982d4811304cc07e811f037a03fa026ce9d1ce60ba46e1402b85ce43b2000c02b03420134001870b00020bd42ef808904e60252044c01701ca127c09084c71622045400181250f561c2c257861b036229141d08089161e07748218585119e2344b55972d22ce239445d88330efa19cc07985730162353a044c017028d00ae0d08115009a0494037802b002e2c4409095a1057a022425785d08113005c0728121162249bc13980928057000c02681a1022a2c5c044809b162204840729349161e07a401587c1246227cc28a852111f22c32044cb1705ea000c3858001009a022448c892b000601bc0738f8519be0ad415990ab183236c2044c003009a068409287ab00de20d4481935b1616568427282bd16c62c22026c06f0112005c09080e52b420af4026926f0342022400b8b11011209cc049809581522bda049c115024a2bdc587923f10c6235ca69404d948a022400b8b110126022400b8f2b00060684091804d024a482c2c28b0f031610943688b0c8127022400b8f2b0342049404a80f901262c4204ac089002e48a45888f2b03420494049d5e924150136044801701ca048425782e9018e01bcad084c705ea000c38582070f82437c26283530a763ba48eb8f45009a3d42000c2f5000203c2041c06f0ffe42e40238df5088d015e0378df51dc500762088c6a8007007402b801707d6015c9b7800280eb08f4164840c80af015c001839d003a30cc33e4067a0f6390c798405f9ff20ba47094057824e0074001805700be01dc15a82b700ce01d432a803880eb01bcb4493b10bad019e02f82b700ae475a02fc01d00de00e402f80670576178c05f807501ce248c19c8c3f1e0d01d600e800303464bea033c12700ce024a02fc057003a3e8c05391d680af049c00e800300be01bc03d80570576024c03381a300de01ec15d832b0142049c1828173060600e41f583e511b2087c1638a352a7e01d422d803100a655c2033c003003a049c18281730072019c97d8c4880cf068c001405780060ad46198039003a019c97d805680cf080c090405780ee0ad4142404d98d64424622403b80de0aea00ecc63003a000c5e98049056e049c15980812bba010c033901b2775007600e8c62805f08bc08982eb1e6d007600e80032c1258f4063801d0006582402f936f01ca15a401c83db1406035416c81f9168d007600e8fa12a8e318a00ec00300be01bcab78c2900ee0ad430793b10196049c63180152b42025200ac3030106502a001c05f00de049c00a8003005e00ec00b801d0132032418182570196015c3fa804d1851032600b8092817f024c09340998076005c093806f022e005400e800303a600dc093803b002e017c02b927123ce1fd494b804d1ad251fc4448038809b007400a81270076005c02b804c806f01bc12b401d824e017c00a803b002e0ad40498305000600e4017842d072e00dc1f183af060642540028c490eca25ec164873f0132007430981ef284902d622d8eba81331d944bd8017038250943b285ff08f9008e01184990a7d024e0378116807700bc001801500be00ec15a842d07d600deab7803718c502460508c6280d33c3c01c403b802a01bc15d8077007600e41f58f1080af01bc15d8353038100ee00180152f8e00cc1d480e4805f000c02f802f085a015a017c3cb000600541f380568007017c01d8002803f55bc3928c62800700bc00f8003002a365c139805780e600e2017c01f024e01bc01795a1000600546cb91b7005212b43b792a5056a0cb43ff81d92e161b3a00fc0150006049c017868d0222365c7438057003e01a2041c21717a201d44484069895a365c093806f0ffe095c2eb80cb17a2013c6da839503fa3e2202bc015005e015c00180151b2e3a1c3ff8211056a0e2c093806f005e568402f80e5093e551c5bb80691ab606bc763406985ce06946ab87550169015e27281931b6100be00180151b2e01a47438121005e1f1c3ff81ff02625a02017c0fb00060054034805f0ffe365c743812700de037407187c704ae0c0c0658bd1072600ba001c00300d2015c00a8db1003f042c3348b4c8007049c00f8057002a000c03795a12c0a0b24346811109c202ec24d891b23ad015e01d805e803f017c00f803b8626020c500401f802a475c01d9547003e023424f803b01420ad400a805f21da36846a08a6d068635e460585368077007c15a8015024e017c03795a101f6015c01d894521d900ee00f805f056a049c03795a1024203ec02b8017031200ec9694057898648f201dc669034a020c19a401f802a049c03782bb003e00ec037968b2d125684a62403b802a01bc15d835304ae14fa00fc127002a01bc15d88ab003e0d4c30f805f0076039a026c1d70241007e03794bb091a23ec00f8c7f053900ee212813f07a22804041826525d237b426a8d231d6e1394943904e802b024400a83eb00ae049c0268303060a) (ReplayFast.packedGroup 6 0x39c1558039024e43240268889010e0e0c15281090f2e12647da83e4809b041c91e401d80da029403680970556039c01c85f500360d3c19b90c9003a3a6401ed4bb024e17743bc80ab2b42172406684510866472429b401d8072082c3eb804c803701b4324801d2bba57ec07b82ab012e012c09383eb07ca3ed40518cf70036236200ec06d014a01b432495dd2bf600e403d80e706a20aac04e801d0047031c01c81270bae24d41c6813902361fa43f7890d120e5e0c168401d80da1924afd803901ce0d3c19b820b25f60132007c1f7007a2c14011800900da033c0408085098614ac007806f057602840fb8b0508e213a429b8fa12f1e007494c852115861ca4038803900b20e7a00ed0c72842174cb33400f803a01b4011803d010207dc0d4806f05762c14053804f0cba049c00792390aa61302053c03d03ee034a042c1f700120faa040c1f7007a002403b82b50102034c58281fb2d110206065940b1f4100f600481f7114d0076067803d00460024036806f03ee049c17a808129820fa4b028e3b1b2e119c230801d1c5d020604282b5024e1a3408882f500da033c01e84e30102008c00481f7014e057c0548143126e0032054c2b500de049cad087451e5e00e4b1e83eb0a5a344a053c06d09c6131c01180cf014e486c9ba84d51e5e14bc0378d19188e36fcb628dca810b01bc09395a1059201b4067803d09c60204011800903ee02140af803712fa029c0f980a9150e1a6c8a2858a815300240368023019e00f4271808502be02042e5812b168e02bc58f40a78012033c56785cb02563992042ce450109020603681f72f12002403684e30102040c06a40818012033c062812b0276036a01ec06d03ee5e22011c07b0012033c1308023026a4982011c06d056601ec05280e7002a25f4364800903ee5f04067811b0fd21fbc4868907168e5dfc07f4015824e0bd4004806d08a6033c037826103ee020400a94bb02361fac3f688b511aa16e45a3946b01fe299cad386691f09002600f8009019e07dc011803c813f1314077403da47a00e494b8ad680470024603800900da07dc5828127004601bc30284190a7d008e03785d72d0d007e3b780098dbe01dc036845300de07dc00f876501561d8c0118009024e0acc17a83e3006a06b41cb804908e6220c020803d212a08f416383030d6a21e435e8709000a069c02a815c80931d8c05587650dbe17fc29680492c7208f416482c706060c1435a84f3000a509420e8b80809325b48c0403587c60acc093876301561d9436f807700de09dc1cf8b53136200d42648377009211cc2ff852d0a6647e420e8cd28093049c1fc8191212a096a004c023003e0f2c36f807700da033c03782bb00f6039c052811b08de1fa43f6915911aa00246c894872dd2027c59f400980da002407e84c509c611d44fb8a7113f9008e00f876301561d9436f807700da01bc0fb8023000e0aec3b1804908e202ac4a381eb07c5001e2388b0500ee049c159839f16a60f8c4d88007218d008e0fb8471003e2c143b180ab0eca01dc036806f014a049c15d822d07c64604003963908e6220c16484e30046114200fc07700da033c631801f0072029402cc3d920ba04dc0d681f7160a127c229806f0576365c0c7822d05ea3ab40b38047189a0c3c30b8f7100b23dd200fc1f718c601dc037892f003e029c15d80a11d9a00e2053c06f014d007e63181f7125e01bc00f80a780921814093401f81fa07dc6318b0500da01dc271852b0dbe1b24067806f04c20aec0d4838b084a5e4c50b8a192b62284c01c83d9003e16149148a14813705fc1d58499087e01ca04acf110071024e2248544811311b403640038e1619240014081ab0e0a0c5a240659e6e01947ae40798c12049a039c17700f101b6000812680d3506c35b405786e202341f283eb024e0c9c0718ef127c5007682e801d00ad00f63538cb7008e1f3a016c12300e65aec1ec95b11495009e63680ee803f03f49058322802b5eec1e8813f1f12493c827400f80de0802000c01500061c2c000806f001e007c91e953f0c4e00b40738027041a46f40ca4027832e065401392fa805b000ca9f8627247a0e2c159802d25f64a5c00b842d011100b68eb953f005a116c033923d00d230ac25e803d1a9501a6021803900de017c29989232eea0d0c0a28ee91bce3d14111852d2ed5017e0da90ae805b010c01c953f23ae116c03380030c461b246248a350a5e30ac01697ac8087017c783402d85020d147a98f4b0a0a3d1200fc00f247a0054001870b029222ac0498077056a0a1401c400f802a000c385800f056a22ac03b801f2d1634e41d7811c803f003c873800f003e02547d18014803f01dc15b82b5002a01bc0e991e706221e243c8876727d5003e00a800100de007c31785e3001e175a00fc01f00024b5487682dd1ad6000400a801f008601bc15d808d01420e2c0b280030e1600e41cf85dd295600b431384e50111010e03782bb014243b40d681f1007252ac05a8d41178e35e200fc01500de007c15d802b8986023200fc01500de18bc2f185d70f1216ec0dc4015803e318c0248043276e12242618015003e318c0248043276e01b4000802b113d010e00f82b318c6020402480428057007c1598015000201240408043276e01b487b82e72751007e00a8001003e55bc01592d4803f))) (q (ReplayFast.packedGroup 6 0x181c02e8d58805f0004774402d800201946ad40258006001c1f58017000a093484a80250db61b8c0b84025800e0fac00b8003000a42541268c0702a900160bb817f000a00940164003800e014c001853300a1000e003853305520fac0038017180e11840298177082e061c0a0810f0006001200cc0011e61001e01c8007006a010c00b9609003209dc1cf972f024e13a4017876f125e150c9458154806b00040038f531bce0bac79140198086001c01a801921764604005808f2eba468a021c007007f58f40054035800e00e4005876f2921001e00c8473006a0fac04684e304520f8c238873f2a4e1d940558883000e11448c081ef0c3100d600c8473007e0fac00b80350ec61d9444190bb0eca1b7c00b85370dc6126435e83bf222a1a1404f403f8032015423982a907d600fc1f18127002e09dc1148c072372260c1cf8fb50762015c19380b6807f0fac00c8039246a46041f1803f252e312201fc6012c72265c0b8402d88e6258c03f809e8033000401c80430a5a1b2400c838b008a3c8c01f963d073e005c87f802c808b010c00c83eb002e00d2021c001008a118400c83eb002e09dc1f181270552281460391b9073e3ed40218303083a13ea021d5a1030d00860008f508033000415490bb174e48d48c080430bfe14b409380491e46118c034808f002e022c8d183052afa006401084170a0602b40a14043831e0aa42298001171a00e402180459a163c8a021c00105ea48d40d6898307d60f8c3c4874d074205547da92970af629940f080471cde3b8443b8eec806f000417a8d551ea23ba4635882b10e63d4caea8e7f08a600dc021849f09865b6479840438002114c17a8f511dd231ac41588730b4e03bc2eb82090e463d142038f30806f00042298d551ea613dc582808d01b23d1420380991e61006e000812705ea0aa42298ee91ea23d4c6aa8de718d613dc275882b10e630141718f311df20e8cb8d800c80173c8c000c0390016006c01b8000805757ec8c59438800300041ee400b809e002c05080768017013c15a802b2bb60aa41c580390002006c13d80a1011a0114093849f05ea012c037807100e6010c303843107f612fc026943f14fe382c43588730cc61a4c8709105102a401414883210dd2002c03180611aee0dac24094ad10a9012e02782b5009600e400080a12955012e027812705ea023424f801b0056028402282b52bb60aa401c804d00ce4a4c435842b21c2000400d8f670095019e01c802b009e02840008eba809f013c00d91d6809f0ad4154802b009e576c3ef953f00363094033929308563e141748df8809f006c96a82e91f95010e000801b16dd00ae027802b0a6601da015c02b008501de01c80012e5d010e0278533008501ce000801b295101c6000801b196a34da021c0390002248c1a1804280930fac093804907c501be000801b037d017e0a88186809f00e402780010142312202cc12701ca03bc23081510e8a437a027c03900be0d1402740578f0e1e247da854480a30ad40c183eb029628148dc86ce809f000456b82e91ff1000e06080728003000402780990005013e00080510bfe1aec00180890156075402780570e421c7409395750b7e16b2028c0010112006c0288059057605ac0658001000600e400d8de3300e17643618869267e0f1c8bd8e6c80b30144000800300b2130c2b340518002022400d803b0006049c00085dd00a20aa4050806f00ae301c5fb815b0a7101be00180a12fe1000e63180030fae01bc0008533041600e2037c0030002075404483992aea43f489681268007000c631405998e600e2001c00300020224154812700b2014c0a7832b1de22fdc3c4945b180e260c1f2817d04323f9c1cf4059a47a302c29c404b9a8231ac7444027875e2a0a001c0010112012a000c003000201dc15a80948003049c17a80030096009c000845300b21aec862957d289a01bc1cf87210e3a05b47d0406f803606b489984e901061f3202cc03918c60284639402f86061aaa013c04b06be0aa400180270142000c02582a906be049c013800106e200bc27b8a63160a561476e86ac805f049c025837105520e5c000800306be009c017801b0a6e56440ad80592436171c7d0810d033e0c0c09481f480b33cbc29584bf199d009e00d80270f9a1ffc02d8df4805f00e4048801b0bb60d5c6cb8ead20ba5bdc499835b1ef1009e017807c804b3bc43b540038006016419580a12479000e001807704e2000c03b8027055a01b4012806e804f302c29a40258c8218e402c814f0036120c013802503020f94bb7831e804f0f8c1f58329002e3fac2df9689300a1e1c013406f8bf2000e001805900360aec080806f08e6473403880ab218a1ac414b837906f634bc298855d020a5fbc3944071810209c2037c05900e2006c03782ba80e301c4001808120a2039a040c01b02d60aea038c03900363d6c1a880e68007000c02c801b05761cac037c16b2189016602c853f015601bc02b975c80df14fc02c82a90fae0ad4aed801b008a01b4229806f27421a9c65b842b0f9d01be29f87d71895016629f8077009e14fc01c87d70415013e00d825701560fac0b4816b01710136229806c809700ec00dc2b30072039c00d89d7009604bc7d0404b81ce00e400d834912bd00763298126803701b4237806d014a0074059804b0036) (q (ReplayFast.packedGroup 5 0x4f4a002c06d00060004052803a8003000c01c800100da192407383f3032e00143349013002e00a400480ec800300e4008806d000e039c1f981970002404c00b8029003e03b2008c0390e5657ecaee806d000e0044073813905a2000633483db000100460b58953224e095c35d801d013a0e52001c2b50005003616481268003000479440078006001c03d80e7024e0294155809d001a57ec39595dd0d92008c00892fb24790046afd83e50e5600ac16484690d39003600382ab014a049c00180e700f646341f98011002602cc006801502f600a41f280cd01460b1c91e40138022001c052800301ce0fcc8c680970556049c03d8221002600540bd802907ca03340518fb5058e1e5c3c8923d007a5492009c2ab002e0fac1f2826f19ba00f4bf9401188de001a006c4f70fbe28ea003c003007500160008f52800701b41598003000a08441548037024d0016006800300263f7400384c509c600142398019055206040bc80390016004492180c30cbe07a4018843f089e1804298843b285e41841cf878f1fad00460f181550f222772006c003000a001c239801b00320aa410982190022143c00684e3098a02f4061821f024e0c44896900b2b01003600080ef1e5e5154006401980020aa400d800708e6109400280030072004c113952709c6131480783cb0d9211d409381e30ec20f941208019060a05cc1cf835f00423ba46aa805b1e6100660008127071605543388791225a0f2418d835d1096235c45184cd165e2caca4389f68027001c00d800501de3cbc00094550025001e0008003082e107415480071e46089c29792cd02f23f7400c812705724dd405685a7028100661378461203d001e00282a9083a105c0018007043214bc093807900b2005c9b791dd07ca0e7c3c4815700ad001e00282a90836000c00c900f024e001c01286df0db21c841f2807502e1009620b900f2852106c27a81e30766050a00cc0050552107420d8417000600e4093800700be0c0c18280190732009c6244019873e03bc23081430176197c64b8092800f10749b7826f28ea47741cf8461201e07943c384fa800b0464001c0070142000400c8003000e057c1548005004a1dbc36490c506be00b40358f511dd235542018f30800b000400c8003000e0aa400280252c121dbc95286cf073e14c436d86e30496094c1af8e8102e200b4921806b0019001601280030ede005c00381c90386006423982a9000a1b6c371824d02e22d941d5809b0872197c04f4025800600fa00cc003000e4b3401f40038cfe0fac1548003004a114c114839f06be000402095db0032104c43590e1024e0bd40178291051e) (ReplayFast.packedGroup 1 0x390002000c019801729220fac00540038002000c00282b7055a077c0e991e700da190432480e7000e0674b9989cf001a0f4a003d10f001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37930 : (runProg 6 (evenMask 217) (s37930,get4 s37930 0) p37930).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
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
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 43] [30] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6249 := (m.poolC false [18, 29] [30] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6329 := (m.poolC false [20, 43] [30] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6609 := (m.poolC false [36, 43] [30] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [30] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h32 h44 h82 h84 h86 h88 h90 h96 h104 h106 h108 h110 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37930 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3439,(R Z7629 u110 110),(R u1 Z3 1)⟩,⟨Z690,(R (R Z5010 u32 32) u96 96),Z690,Z690⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6134,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2593 u82 82) u118 118),Z6935,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩⟩,⟨⟨Z154,Z3651,(R (R Z7764 u110 110) u118 118),Z154⟩,⟨(R u49 (R u1 Z831 1) 49),Z5184,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1894,Z6448,Z1894,Z1894⟩,⟨(R u127 Z2840 127),(R (R Z7049 u82 82) u110 110),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3828,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u88 Z1156 88),(R (R Z5661 u32 32) u96 96),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u104 Z2073 104),(R (R (R Z6683 u44 44) u108 108) u118 118),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u127 Z3057 127),(R Z7215 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4534 u32 32) u96 96),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1388,Z5815,Z1388,Z1388⟩,⟨Z2350,Z6817,Z2350,Z2350⟩,⟨(R u63 Z3244 63),(R Z7368 u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3493,Z7657,(R u65 Z25 65)⟩,⟨(R Z719 u110 110),Z5051,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u106 Z1756 106),(R Z6184 u82 82),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2652,Z6974,Z2652,Z2652⟩⟩,⟨⟨Z185,Z3684,(R (R Z7834 u44 44) u108 108),Z185⟩,⟨(R u84 Z953 84),(R (R Z5463 u32 32) u96 96),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z1929,Z6523,Z1929,Z1929⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R Z7113 u44 44) u108 108),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3868,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1239,(R (R Z5722 u32 32) u96 96),Z1239,Z1239⟩,⟨(R u106 Z2110 106),Z6720,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3110,(R Z7240 u82 82),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z550 79),Z4634,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1447,Z5872,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6843 u44 44) u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3263 127),(R (R Z7439 u44 44) u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3542,(R (R Z7692 u44 44) u108 108),(R u1 Z42 1)⟩,⟨(R u79 Z742 79),(R (R Z5127 u32 32) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1808,(R Z6222 u82 82),Z1808,Z1808⟩,⟨(R u84 Z2689 84),Z6993,(R u84 Z2689 84),(R u84 Z2689 84)⟩⟩,⟨⟨(R u65 Z238 65),Z3739,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u22 Z1026 22),(R (R (R Z5541 u32 32) u90 90) u96 96),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨Z1957,(R (R Z6582 u44 44) u108 108),Z1957,Z1957⟩,⟨(R u113 Z2955 113),(R Z7135 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4006 u32 32) u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1295,(R (R Z5746 u32 32) u96 96),Z1295,Z1295⟩,⟨Z2189,(R (R Z6743 u44 44) u108 108),Z2189,Z2189⟩,⟨(R u127 Z3162 127),(R (R Z7263 u82 82) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z593,(R (R Z4851 u32 32) u96 96),Z593,Z593⟩,⟨Z1494,(R Z6015 u110 110),Z1494,Z1494⟩,⟨(R u49 Z2514 49),Z6886,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3318,(R Z7486 u118 118),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3594,(R (R Z7726 u44 44) u108 108),(R u1 Z100 1)⟩,⟨(R u15 Z760 15),Z5156,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 Z1845 104),(R (R Z6331 u44 44) u108 108),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2750 u118 118),(R (R Z7030 u44 44) u108 108),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z288,Z3769,Z288,Z288⟩,⟨(R u22 Z1085 22),(R (R Z5602 u32 32) u96 96),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2029,(R (R Z6655 u44 44) u108 108),Z2029,Z2029⟩,⟨(R u106 Z3005 106),(R Z7175 u82 82),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z462,(R (R Z4426 u32 32) u96 96),Z462,Z462⟩,⟨Z1343,Z5785,Z1343,Z1343⟩,⟨Z2241,(R Z6777 u118 118),Z2241,Z2241⟩,⟨Z3203,(R (R Z7292 u82 82) u118 118),Z3203,Z3203⟩⟩,⟨⟨Z643,Z4903,Z643,Z643⟩,⟨Z1536,Z6080,Z1536,Z1536⟩,⟨(R u113 Z2538 113),(R Z6908 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3375,(R (R Z7592 u44 44) u108 108),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3454,(R (R Z7638 u44 44) u108 108),(R u1 Z7 1)⟩,⟨Z694,Z5024,Z694,Z694⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6151 u44 44) u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2610 49),(R Z6942 u110 110),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z165 u20 20),Z3661,(R (R (R Z7787 u44 44) u108 108) u110 110),(R Z165 u20 20)⟩,⟨(R u22 Z882 22),Z5189,(R u22 Z882 22),(R u22 Z882 22)⟩,⟨Z1900,(R (R Z6475 u44 44) u108 108),Z1900,Z1900⟩,⟨(R u127 Z2849 127),(R (R Z7063 u44 44) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3832,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u88 Z1162 88),(R (R Z5708 u32 32) u96 96),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u104 Z2077 104),(R (R Z6688 u44 44) u108 108),(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨Z3068,(R (R Z7223 u82 82) u110 110),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4542 u32 32) u96 96),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1393,Z5831,Z1393,Z1393⟩,⟨Z2357,(R (R Z6824 u44 44) u108 108),Z2357,Z2357⟩,⟨(R u127 Z3250 127),Z7411,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3500,(R Z7665 u118 118),(R u65 Z29 65)⟩,⟨(R Z723 u110 110),(R (R Z5091 u32 32) u96 96),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1783,(R Z6196 u82 82),Z1783,Z1783⟩,⟨(R Z2669 u20 20),Z6979,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨Z194,Z3699,(R (R (R Z7845 u44 44) u108 108) u110 110),Z194⟩,⟨(R u88 (R u84 Z1001 84) 88),Z5504,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1933,Z6540,Z1933,Z1933⟩,⟨(R u49 Z2920 49),Z7117,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u88 Z385 88),Z3876,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1274,(R (R Z5727 u32 32) u96 96),Z1274,Z1274⟩,⟨(R u106 Z2116 106),Z6725,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z3120 u108 108),(R (R Z7246 u82 82) u118 118),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4757 u32 32) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1469,Z5955,Z1469,Z1469⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6854 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3267 63),Z7444,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3561,Z7696,(R u65 Z62 65)⟩,⟨(R u79 Z746 79),(R (R Z5140 u32 32) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1812,(R Z6232 u82 82),Z1812,Z1812⟩,⟨(R u84 Z2693 84),(R Z6999 u118 118),(R u84 Z2693 84),(R u84 Z2693 84)⟩⟩,⟨⟨Z249,Z3746,Z249,Z249⟩,⟨Z1064,(R Z5554 u90 90),Z1064,Z1064⟩,⟨Z1989,(R Z6594 u118 118),Z1989,Z1989⟩,⟨Z2965,(R Z7143 u118 118),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z426 1),Z4034,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1299,(R (R Z5750 u32 32) u96 96),Z1299,Z1299⟩,⟨(R Z2211 u44 44),(R Z6749 u82 82),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3166 127),(R (R Z7270 u82 82) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z603,(R (R Z4856 u32 32) u96 96),Z603,Z603⟩,⟨Z1499,(R Z6034 u82 82),Z1499,Z1499⟩,⟨(R u113 Z2525 113),Z6891,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3324,Z7568,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3620,(R Z7730 u118 118),(R u65 Z116 65)⟩,⟨(R u15 Z767 15),Z5161,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z1851 104),Z6338,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u22 Z2768 22),(R Z7034 u118 118),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R Z296 u86 86),Z3793,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u22 Z1095 22),(R (R Z5606 u32 32) u96 96),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u104 Z2060 104),(R Z6667 u118 118),(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u63 Z3019 63),(R (R (R Z7183 u44 44) u82 82) u108 108),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z480,Z4498,Z480,Z480⟩,⟨Z1362,Z5791,Z1362,Z1362⟩,⟨Z2304,Z6784,Z2304,Z2304⟩,⟨(R Z3225 u118 118),(R Z7330 u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4968 u32 32) u90 90) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z6084 u44 44) u108 108),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2543 49),(R (R Z6913 u82 82) u110 110),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3393,(R (R Z7600 u44 44) u108 108),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3460,Z7643,(R u1 Z15 1)⟩,⟨Z702,Z5028,Z702,Z702⟩,⟨Z1735,(R Z6163 u118 118),Z1735,Z1735⟩,⟨(R u113 Z2624 113),Z6960,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u84 Z173 84),Z3668,(R (R Z7792 u110 110) u118 118),(R u84 Z173 84)⟩,⟨(R Z939 u20 20),(R (R Z5454 u32 32) u96 96),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1912,Z6492,Z1912,Z1912⟩,⟨Z2859,(R Z7080 u118 118),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z346 79),Z3858,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1181,(R (R Z5713 u32 32) u96 96),Z1181,Z1181⟩,⟨(R u104 Z2081 104),(R Z6703 u118 118),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z3093,(R Z7227 u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4550 u32 32) u96 96),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1404,Z5856,Z1404,Z1404⟩,⟨Z2364,Z6828,Z2364,Z2364⟩,⟨(R u127 Z3254 127),Z7423,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3525,(R (R (R Z7680 u44 44) u108 108) u118 118),(R u65 Z34 65)⟩,⟨(R u15 Z729 15),(R (R (R Z5104 u32 32) u90 90) u96 96),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1789,(R Z6204 u82 82),Z1789,Z1789⟩,⟨(R Z2673 u20 20),Z6984,(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨(R u1 Z213 1),Z3706,(R (R Z7849 u110 110) u118 118),(R u1 Z213 1)⟩,⟨(R u84 Z1006 84),(R (R (R Z5532 u32 32) u90 90) u96 96),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1943,(R (R Z6552 u44 44) u108 108),Z1943,Z1943⟩,⟨(R u49 Z2930 49),Z7125,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u104 Z392 104),Z3880,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R Z1286 u90 90),(R (R Z5731 u32 32) u96 96),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u106 Z2172 106),(R Z6729 u118 118),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3124,(R (R (R Z7252 u44 44) u82 82) u108 108),Z3124,Z3124⟩⟩,⟨⟨Z576,Z4767,Z576,Z576⟩,⟨Z1479,Z5990,Z1479,Z1479⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R (R Z6876 u44 44) u108 108) u118 118),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3291 127),Z7458,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3575,(R Z7708 u110 110),(R u65 Z68 65)⟩,⟨(R u79 Z750 79),(R (R Z5145 u32 32) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1817,(R (R Z6276 u44 44) u108 108),Z1817,Z1817⟩,⟨(R u49 Z2707 49),(R Z7007 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z262,Z3759,Z262,Z262⟩,⟨(R Z1071 u86 86),(R Z5577 u90 90),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2001 u40 40),(R (R Z6611 u44 44) u108 108),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2989 u42 42),(R (R (R Z7163 u44 44) u108 108) u110 110),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4146 u32 32) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1303,Z5757,Z1303,Z1303⟩,⟨Z2229,(R Z6754 u82 82),Z2229,Z2229⟩,⟨Z3195,(R (R (R Z7284 u44 44) u82 82) u108 108),Z3195,Z3195⟩⟩,⟨⟨(R Z614 u108 108),Z4868,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1507,Z6042,Z1507,Z1507⟩,⟨(R u113 Z2529 113),Z6898,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3328,Z7577,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3637,(R (R Z7743 u44 44) u108 108),(R u65 Z127 65)⟩,⟨(R u79 Z789 79),Z5166,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u104 Z1863 104),Z6404,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2806,(R Z7038 u82 82),Z2806,Z2806⟩⟩,⟨⟨Z300,Z3799,Z300,Z300⟩,⟨(R (R u22 Z1100 22) u24 24),Z5640,(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨(R u104 Z2064 104),(R (R (R Z6674 u44 44) u108 108) u110 110),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u63 Z3035 63),(R Z7191 u82 82),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4516 u32 32) u96 96),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1370,Z5806,Z1370,Z1370⟩,⟨Z2318,Z6806,Z2318,Z2318⟩,⟨(R (R Z3229 u110 110) u118 118),Z7343,(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4991 u32 32) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6095 u118 118),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2547 49),Z6917,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3399,(R Z7610 u118 118),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3465,(R Z7648 u110 110),(R u65 Z21 65)⟩,⟨Z709,Z5034,Z709,Z709⟩,⟨Z1751,(R Z6174 u82 82),Z1751,Z1751⟩,⟨(R u113 Z2635 113),(R Z6969 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3677,(R (R Z7809 u44 44) u108 108),(R u84 Z181 84)⟩,⟨(R u84 Z949 84),(R (R Z5459 u32 32) u96 96),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1920,Z6511,Z1920,Z1920⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7102 u44 44) u108 108),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R Z375 u40 40),Z3862,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z5717 u32 32) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R Z2104 u42 42),Z6713,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z3097 u44 44),(R Z7235 u82 82),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z539 79),Z4578,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u84 Z1429 84),Z5864,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2373 u42 42),(R Z6835 u110 110),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u127 Z3258 127),(R Z7432 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3534,(R Z7685 u118 118),(R u1 Z38 1)⟩,⟨(R u15 Z735 15),(R (R Z5116 u32 32) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1798,(R (R (R Z6216 u44 44) u82 82) u108 108),Z1798,Z1798⟩,⟨(R u84 Z2683 84),Z6989,(R u84 Z2683 84),(R u84 Z2683 84)⟩⟩,⟨⟨(R u65 Z227 65),Z3722,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1016 84),(R (R (R Z5537 u32 32) u90 90) u96 96),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1948 u40 40),(R Z6563 u118 118),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2946 113),Z7129,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u104 Z397 104),Z3884,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1291,(R (R Z5742 u32 32) u96 96),Z1291,Z1291⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),Z6735,(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨(R u127 Z3151 127),(R Z7256 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4827 u32 32) u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1483,Z6007,Z1483,Z1483⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6881 u118 118),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3296 127),(R (R Z7480 u44 44) u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3585,Z7720,(R u1 Z89 1)⟩,⟨(R u79 Z755 79),Z5149,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1828,Z6314,Z1828,Z1828⟩,⟨(R u113 Z2739 113),(R (R Z7022 u44 44) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z275,Z3763,Z275,Z275⟩,⟨(R u22 Z1081 22),(R Z5585 u90 90),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R u104 Z2007 104),(R Z6622 u118 118),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u106 Z2994 106),(R (R Z7168 u110 110) u118 118),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4328 u32 32) u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1307,Z5780,Z1307,Z1307⟩,⟨(R Z2236 u108 108),(R Z6761 u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3199,(R (R (R Z7288 u82 82) u110 110) u118 118),Z3199,Z3199⟩⟩,⟨⟨Z618,Z4894,Z618,Z618⟩,⟨(R u22 Z1517 22),Z6064,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u113 Z2534 113),(R Z6904 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3355,Z7585,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z139,Z3644,(R (R Z7760 u44 44) u108 108),Z139⟩,⟨Z811,Z5178,Z811,Z811⟩,⟨Z1880,(R (R Z6430 u44 44) u108 108),Z1880,Z1880⟩,⟨(R u63 Z2815 63),(R Z7043 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3816,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1150 u24 24),(R (R Z5654 u32 32) u96 96),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u104 Z2068 104),(R (R Z6679 u44 44) u108 108),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u127 Z3049 127),(R (R (R Z7197 u44 44) u82 82) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4520 u32 32) u96 96),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1381,Z5811,Z1381,Z1381⟩,⟨(R Z2343 u110 110),(R (R Z6813 u44 44) u108 108),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u63 Z3235 63),Z7352,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z678,(R (R Z5006 u32 32) u96 96),Z678,Z678⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6103 u82 82),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2551 49),(R (R Z6927 u44 44) u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3418,(R (R (R Z7625 u44 44) u108 108) u118 118),Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3445,(R Z7630 u118 118),(R u1 Z4 1)⟩,⟨Z691,(R (R Z5011 u32 32) u96 96),Z691,Z691⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6139,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2594,Z6936,Z2594,Z2594⟩⟩,⟨⟨Z159,Z3652,(R Z7766 u118 118),Z159⟩,⟨(R u113 (R u65 Z853 65) 113),Z5185,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1896,Z6456,Z1896,Z1896⟩,⟨(R u127 Z2841 127),(R Z7050 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3829,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u88 Z1158 88),(R (R Z5662 u32 32) u96 96),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u104 Z2074 104),(R (R (R Z6684 u44 44) u108 108) u118 118),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u127 Z3061 127),(R Z7216 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z506 u90 90),(R (R Z4536 u32 32) u96 96),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1389,Z5816,Z1389,Z1389⟩,⟨Z2351,Z6818,Z2351,Z2351⟩,⟨(R u63 Z3247 63),(R Z7375 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3495,(R Z7658 u118 118),(R u65 Z26 65)⟩,⟨(R Z720 u110 110),Z5054,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1761,(R Z6192 u82 82),Z1761,Z1761⟩,⟨Z2655,Z6976,Z2655,Z2655⟩⟩,⟨⟨(R u84 Z186 84),Z3686,(R (R (R Z7835 u44 44) u108 108) u118 118),(R u84 Z186 84)⟩,⟨Z960,Z5484,Z960,Z960⟩,⟨Z1930,(R Z6526 u118 118),Z1930,Z1930⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z7114 u110 110),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨Z380,Z3873,Z380,Z380⟩,⟨Z1245,(R (R Z5723 u32 32) u96 96),Z1245,Z1245⟩,⟨(R u106 Z2112 106),Z6721,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3112,(R (R (R Z7243 u44 44) u82 82) u108 108),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z551 79),Z4733,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1452,(R Z5887 u82 82),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6845,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3264,(R Z7440 u110 110),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3543,(R Z7693 u110 110),(R u1 Z43 1)⟩,⟨(R u79 Z743 79),Z5137,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1809,(R Z6223 u82 82),Z1809,Z1809⟩,⟨Z2690,(R (R Z6996 u44 44) u108 108),Z2690,Z2690⟩⟩,⟨⟨(R u65 Z239 65),Z3741,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u22 Z1027 22),(R Z5546 u90 90),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R u104 Z1963 104),(R (R Z6583 u44 44) u108 108),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u113 Z2956 113),Z7136,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4008 u32 32) u96 96),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1296,(R (R Z5747 u32 32) u96 96),Z1296,Z1296⟩,⟨Z2203,Z6745,Z2203,Z2203⟩,⟨(R u127 Z3163 127),(R Z7264 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z594,(R (R Z4853 u32 32) u96 96),Z594,Z594⟩,⟨Z1495,Z6018,Z1495,Z1495⟩,⟨(R u49 Z2515 49),Z6888,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3319,Z7487,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3595,(R Z7727 u110 110),(R u1 Z102 1)⟩,⟨(R u15 Z762 15),Z5157,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1847,(R (R Z6332 u44 44) u108 108),Z1847,Z1847⟩,⟨(R u22 Z2757 22),(R Z7031 u110 110),(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨Z291,Z3771,Z291,Z291⟩,⟨(R u22 Z1086 22),(R (R Z5603 u32 32) u96 96),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u104 Z2057 104),(R (R Z6656 u44 44) u108 108),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u106 Z3008 106),(R Z7177 u82 82),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z471,(R (R Z4428 u32 32) u96 96),Z471,Z471⟩,⟨Z1349,Z5786,Z1349,Z1349⟩,⟨Z2300,Z6781,Z2300,Z2300⟩,⟨Z3210,Z7296,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4910 u32 32) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R Z6081 u44 44) u108 108),(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2540 113),(R Z6909 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3376,Z7594,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3455,(R Z7639 u110 110),(R u1 Z8 1)⟩,⟨Z695,Z5025,Z695,Z695⟩,⟨Z1712,(R (R Z6152 u44 44) u108 108),Z1712,Z1712⟩,⟨(R u113 Z2621 113),Z6943,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R Z166 u20 20),Z3663,(R (R Z7788 u44 44) u108 108),(R Z166 u20 20)⟩,⟨(R Z888 u20 20),Z5192,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1905,(R (R Z6476 u44 44) u108 108),Z1905,Z1905⟩,⟨(R u127 Z2850 127),(R Z7066 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3842,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u88 Z1165 88),(R (R Z5709 u32 32) u96 96),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u104 Z2078 104),(R Z6690 u110 110),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z3071,(R Z7224 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4544 u32 32) u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1394,Z5832,Z1394,Z1394⟩,⟨Z2358,(R Z6825 u110 110),Z2358,Z2358⟩,⟨(R u127 Z3251 127),Z7412,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3505,(R (R Z7673 u44 44) u108 108),(R u65 Z30 65)⟩,⟨(R u15 Z726 15),Z5092,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1786,(R Z6198 u82 82),Z1786,Z1786⟩,⟨(R Z2670 u20 20),(R Z6980 u118 118),(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R u1 Z200 1),Z3701,(R (R (R Z7846 u44 44) u108 108) u118 118),(R u1 Z200 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R (R Z5510 u32 32) u90 90) u96 96),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1934,Z6548,Z1934,Z1934⟩,⟨(R u49 Z2921 49),Z7118,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3877,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R Z1282 u90 90),(R (R Z5728 u32 32) u96 96),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2135,(R (R Z6726 u44 44) u108 108),Z2135,Z2135⟩,⟨(R Z3121 u108 108),(R Z7247 u82 82),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z562,Z4758,Z562,Z562⟩,⟨Z1470,Z5959,Z1470,Z1470⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6861 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3269 63),(R (R Z7448 u44 44) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3569,(R (R Z7700 u44 44) u108 108),(R u65 Z63 65)⟩,⟨(R u79 Z747 79),(R (R Z5142 u32 32) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1813,Z6234,Z1813,Z1813⟩,⟨Z2694,(R (R Z7004 u44 44) u108 108),Z2694,Z2694⟩⟩,⟨⟨(R u22 Z250 22),Z3747,(R u22 Z250 22),(R u22 Z250 22)⟩,⟨Z1065,(R Z5555 u90 90),Z1065,Z1065⟩,⟨Z1990,Z6607,Z1990,Z1990⟩,⟨Z2978,(R (R Z7147 u44 44) u108 108),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4078 u32 32) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1300,(R (R Z5751 u32 32) u96 96),Z1300,Z1300⟩,⟨(R Z2212 u44 44),(R Z6751 u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3175,(R (R (R Z7278 u44 44) u82 82) u108 108),Z3175,Z3175⟩⟩,⟨⟨Z605,(R (R Z4857 u32 32) u96 96),Z605,Z605⟩,⟨Z1500,(R Z6035 u82 82),Z1500,Z1500⟩,⟨(R u113 Z2526 113),Z6892,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3325,(R (R Z7573 u44 44) u108 108),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3632,(R Z7732 u118 118),(R u65 Z117 65)⟩,⟨(R u79 Z785 79),Z5162,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1854,(R Z6342 u118 118),Z1854,Z1854⟩,⟨(R u22 Z2769 22),Z7035,(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R Z297 u86 86),Z3794,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u22 Z1096 22),(R (R Z5607 u32 32) u96 96),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u104 Z2061 104),(R Z6668 u118 118),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u63 Z3024 63),(R (R Z7186 u82 82) u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4513 u32 32) u96 96),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1364,Z5792,Z1364,Z1364⟩,⟨Z2312,(R (R Z6788 u44 44) u108 108),Z2312,Z2312⟩,⟨(R Z3226 u110 110),Z7333,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4976 u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),(R Z6087 u110 110),(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,⟨(R u49 Z2544 49),(R Z6914 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3394,(R Z7601 u110 110),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3462,Z7644,(R u1 Z18 1)⟩,⟨Z703,Z5030,Z703,Z703⟩,⟨(R Z1736 u42 42),(R Z6164 u118 118),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2632 113),(R (R Z6966 u44 44) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3670,(R Z7793 u110 110),(R u84 Z175 84)⟩,⟨(R Z940 u20 20),(R (R Z5455 u32 32) u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1917,Z6495,Z1917,Z1917⟩,⟨Z2860,Z7095,Z2860,Z2860⟩⟩,⟨⟨Z349,Z3859,Z349,Z349⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5714 u32 32) u96 96),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u104 Z2082 104),Z6706,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R Z3094 u44 44),(R Z7228 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z4552 u32 32) u96 96),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1410,Z5857,Z1410,Z1410⟩,⟨Z2368,Z6829,Z2368,Z2368⟩,⟨(R u127 Z3255 127),Z7424,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z35,Z3528,(R (R Z7681 u44 44) u108 108),Z35⟩,⟨(R u15 Z730 15),(R Z5106 u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1791,(R Z6212 u82 82),Z1791,Z1791⟩,⟨Z2678,Z6986,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z221 65),Z3716,(R Z7850 u110 110),(R u65 Z221 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R (R (R Z5533 u32 32) u90 90) u96 96),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z1944,(R Z6555 u110 110),Z1944,Z1944⟩,⟨(R u49 Z2932 49),(R Z7126 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u88 Z393 88),Z3881,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1287,(R (R Z5739 u32 32) u96 96),Z1287,Z1287⟩,⟨(R u106 Z2182 106),Z6730,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3127 63),(R (R Z7253 u82 82) u110 110),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z579,(R (R Z4802 u32 32) u96 96),Z579,Z579⟩,⟨Z1480,Z5991,Z1480,Z1480⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R Z6877 u44 44) u108 108),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3292 127),(R Z7459 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3577,Z7709,(R u65 Z70 65)⟩,⟨(R u79 Z751 79),(R (R Z5146 u32 32) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1818,(R Z6286 u118 118),Z1818,Z1818⟩,⟨(R u49 Z2717 49),(R (R Z7011 u44 44) u108 108),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u22 Z263 22),Z3760,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R Z1072 u86 86),(R Z5580 u90 90),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2002 u40 40),(R (R Z6612 u44 44) u108 108),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2990 u42 42),(R (R Z7164 u44 44) u108 108),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4148 u32 32) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1304,Z5758,Z1304,Z1304⟩,⟨Z2230,(R Z6755 u82 82),Z2230,Z2230⟩,⟨Z3196,(R (R (R (R Z7285 u44 44) u82 82) u108 108) u118 118),Z3196,Z3196⟩⟩,⟨⟨(R Z615 u108 108),Z4871,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u22 Z1508 22),Z6044,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2530 113),(R Z6899 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3351,Z7578,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3639,(R Z7744 u110 110),(R u65 Z128 65)⟩,⟨(R u79 Z791 79),Z5167,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1868 u108 108),Z6412,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u63 Z2808 63),(R Z7040 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z302 15),Z3800,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R u22 Z1102 22) u24 24),Z5643,(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,⟨(R u104 Z2065 104),(R (R (R Z6675 u44 44) u108 108) u110 110),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u63 Z3036 63),(R Z7192 u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z485 u42 42),(R (R Z4517 u32 32) u96 96),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1371,Z5807,Z1371,Z1371⟩,⟨Z2319,Z6808,Z2319,Z2319⟩,⟨(R u63 Z3232 63),(R (R Z7348 u44 44) u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5002 u32 32) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6096 u118 118),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2548 49),Z6920,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3412,(R (R Z7618 u44 44) u108 108),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3467,Z7649,(R u65 Z22 65)⟩,⟨Z711,Z5047,Z711,Z711⟩,⟨(R u106 Z1752 106),(R Z6175 u82 82),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2636 113),Z6971,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z182,Z3680,(R (R (R Z7810 u44 44) u108 108) u118 118),Z182⟩,⟨(R u84 Z950 84),(R (R Z5460 u32 32) u96 96),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1922,(R (R Z6515 u44 44) u108 108),Z1922,Z1922⟩,⟨(R (R Z2883 u24 24) u40 40),Z7104,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3863,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1235,(R (R Z5719 u32 32) u96 96),Z1235,Z1235⟩,⟨(R Z2105 u42 42),(R Z6714 u82 82),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3099,(R (R Z7236 u82 82) u118 118),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z543 79),Z4601,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1430,Z5865,Z1430,Z1430⟩,⟨(R Z2374 u42 42),Z6836,(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R u127 Z3259 127),Z7433,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3536,(R Z7687 u118 118),(R u1 Z39 1)⟩,⟨(R u15 Z736 15),Z5118,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1799,(R (R Z6218 u82 82) u110 110),Z1799,Z1799⟩,⟨Z2684,(R Z6990 u118 118),Z2684,Z2684⟩⟩,⟨⟨(R u65 Z232 65),Z3733,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R (R (R Z5538 u32 32) u90 90) u96 96),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R Z1950 u40 40),(R Z6564 u118 118),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2947 113),(R (R Z7132 u44 44) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3885,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1292,(R (R Z5743 u32 32) u96 96),Z1292,Z1292⟩,⟨(R (R u106 Z2186 106) u108 108),Z6736,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u127 Z3152 127),(R (R (R Z7260 u44 44) u82 82) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4838 u32 32) u96 96),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1490,(R (R Z6010 u44 44) u108 108),Z1490,Z1490⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z6883 u118 118),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨(R u127 Z3298 127),(R (R (R Z7481 u44 44) u108 108) u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3589,(R (R (R Z7723 u44 44) u108 108) u110 110),(R u1 Z90 1)⟩,⟨(R u79 Z757 79),Z5152,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1834,Z6318,Z1834,Z1834⟩,⟨(R u113 Z2743 113),(R (R (R Z7027 u44 44) u108 108) u110 110),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z277,Z3764,Z277,Z277⟩,⟨(R u22 Z1082 22),(R (R Z5598 u32 32) u96 96),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u104 Z2009 104),(R Z6623 u118 118),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u106 Z2997 106),(R Z7170 u118 118),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4377 u32 32) u90 90) u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1308,Z5782,Z1308,Z1308⟩,⟨(R Z2237 u108 108),(R (R Z6762 u82 82) u118 118),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3200,(R (R Z7289 u82 82) u110 110),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z621 15),Z4897,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u22 Z1518 22),Z6066,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u113 Z2535 113),(R Z6905 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3357,(R Z7586 u118 118),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z141,Z3645,(R (R (R Z7761 u44 44) u108 108) u118 118),Z141⟩,⟨(R u49 (R u1 Z821 1) 49),Z5179,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1885,(R (R Z6431 u44 44) u108 108),Z1885,Z1885⟩,⟨(R u63 Z2826 63),(R Z7044 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z315 15),Z3823,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1153 u24 24),(R (R Z5655 u32 32) u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 Z2069 104),(R (R Z6680 u44 44) u108 108),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u127 Z3050 127),(R (R Z7198 u82 82) u110 110),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z496,(R (R Z4522 u32 32) u96 96),Z496,Z496⟩,⟨Z1382,Z5812,Z1382,Z1382⟩,⟨(R Z2344 u110 110),(R Z6814 u110 110),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u63 Z3237 63),Z7353,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z684,(R (R Z5007 u32 32) u96 96),Z684,Z684⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6104 u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2569 113),(R Z6930 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3420,(R (R Z7626 u44 44) u108 108),Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3451,Z7631,(R u1 Z5 1)⟩,⟨Z692,Z5012,Z692,Z692⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6148,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2597 49),Z6937,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R Z162 u20 20),Z3654,Z7767,(R Z162 u20 20)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5186,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1897,Z6463,Z1897,Z1897⟩,⟨(R u127 Z2846 127),(R (R Z7051 u82 82) u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3830,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u88 Z1159 88),Z5701,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u104 Z2075 104),(R (R Z6686 u44 44) u108 108),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u127 Z3062 127),(R Z7217 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z512,(R (R Z4538 u32 32) u96 96),Z512,Z512⟩,⟨Z1390,Z5824,Z1390,Z1390⟩,⟨Z2352,Z6819,Z2352,Z2352⟩,⟨(R u127 Z3248 127),(R (R (R Z7390 u44 44) u108 108) u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3496,(R (R Z7662 u44 44) u108 108),(R u65 Z27 65)⟩,⟨(R Z721 u110 110),Z5055,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1765,(R Z6194 u82 82),Z1765,Z1765⟩,⟨Z2658,(R (R Z6977 u44 44) u108 108),Z2658,Z2658⟩⟩,⟨⟨(R u84 Z187 84),Z3688,(R (R (R Z7843 u44 44) u108 108) u110 110),(R u84 Z187 84)⟩,⟨Z961,Z5502,Z961,Z961⟩,⟨Z1931,Z6534,Z1931,Z1931⟩,⟨(R u104 (R u88 Z2905 88) 104),Z7115,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u88 Z382 88),Z3874,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1260,(R (R Z5724 u32 32) u96 96),Z1260,Z1260⟩,⟨(R u106 Z2113 106),Z6722,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R Z3118 u108 108),(R (R Z7244 u82 82) u110 110),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4740 u32 32) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1465,(R (R Z5934 u44 44) u108 108),Z1465,Z1465⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6846 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3265 63),Z7441,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3553,Z7694,(R u1 Z44 1)⟩,⟨(R u79 Z744 79),(R (R Z5138 u32 32) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1810,(R (R Z6226 u82 82) u118 118),Z1810,Z1810⟩,⟨(R u84 Z2691 84),(R Z6997 u110 110),(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨Z244,Z3742,Z244,Z244⟩,⟨Z1049,(R Z5547 u90 90),Z1049,Z1049⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z6584 u44 44) u108 108),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u113 Z2958 113),(R (R Z7140 u44 44) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4010,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1297,(R (R Z5748 u32 32) u96 96),Z1297,Z1297⟩,⟨Z2204,(R Z6746 u118 118),Z2204,Z2204⟩,⟨(R u127 Z3164 127),(R (R (R Z7267 u44 44) u82 82) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z599,(R (R Z4854 u32 32) u96 96),Z599,Z599⟩,⟨Z1496,(R Z6022 u118 118),Z1496,Z1496⟩,⟨(R u49 Z2518 49),Z6889,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3320,(R Z7488 u118 118),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3596,(R (R Z7728 u110 110) u118 118),(R u1 Z104 1)⟩,⟨(R u15 Z763 15),Z5159,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1848,(R Z6334 u110 110),Z1848,Z1848⟩,⟨(R u22 Z2766 22),(R (R Z7032 u110 110) u118 118),(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨(R Z294 u86 86),Z3773,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u22 Z1093 22),(R (R Z5604 u32 32) u96 96),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R u104 Z2058 104),(R Z6659 u110 110),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R Z3013 u90 90),(R Z7178 u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z473,(R (R Z4470 u32 32) u96 96),Z473,Z473⟩,⟨Z1355,Z5787,Z1355,Z1355⟩,⟨Z2301,Z6782,Z2301,Z2301⟩,⟨Z3216,(R Z7305 u118 118),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z646 79),Z4912,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R Z6082 u44 44) u108 108),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨Z2541,(R Z6911 u82 82),Z2541,Z2541⟩,⟨Z3378,(R Z7595 u118 118),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3456,(R Z7641 u118 118),(R u1 Z9 1)⟩,⟨Z696,Z5026,Z696,Z696⟩,⟨(R Z1733 u42 42),(R Z6155 u110 110),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2622 113),Z6945,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3665,(R (R (R Z7789 u44 44) u108 108) u118 118),(R Z167 u20 20)⟩,⟨Z917,(R (R (R Z5420 u32 32) u90 90) u96 96),Z917,Z917⟩,⟨Z1906,Z6482,Z1906,Z1906⟩,⟨(R u127 Z2852 127),(R (R Z7077 u44 44) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3847,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1167,(R (R Z5711 u32 32) u96 96),Z1167,Z1167⟩,⟨(R u104 Z2079 104),(R (R Z6695 u110 110) u118 118),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨Z3086,(R (R Z7225 u82 82) u118 118),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4546 u32 32) u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1397,Z5833,Z1397,Z1397⟩,⟨Z2362,Z6826,Z2362,Z2362⟩,⟨(R u127 Z3252 127),(R (R Z7418 u44 44) u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3506,(R (R (R Z7678 u44 44) u108 108) u110 110),(R u65 Z31 65)⟩,⟨(R u15 Z727 15),Z5094,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1787,(R Z6202 u82 82),Z1787,Z1787⟩,⟨(R Z2671 u20 20),Z6981,(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R u1 Z201 1),Z3703,(R (R Z7847 u44 44) u108 108),(R u1 Z201 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z5518 u90 90),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1941,(R (R Z6550 u44 44) u108 108),Z1941,Z1941⟩,⟨(R u49 Z2927 49),(R (R Z7123 u44 44) u108 108),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z390,Z3878,Z390,Z390⟩,⟨(R Z1283 u90 90),(R (R Z5729 u32 32) u96 96),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u106 Z2170 106),(R Z6727 u110 110),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z3122 u108 108),(R Z7248 u82 82),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z565,Z4763,Z565,Z565⟩,⟨Z1471,(R Z5962 u82 82),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z6874 u44 44) u108 108) u110 110),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3270 63),Z7450,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3572,(R Z7701 u110 110),(R u65 Z65 65)⟩,⟨(R u79 Z748 79),(R (R Z5143 u32 32) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1814,Z6249,Z1814,Z1814⟩,⟨Z2700,(R Z7005 u110 110),Z2700,Z2700⟩⟩,⟨⟨Z256,Z3756,Z256,Z256⟩,⟨Z1069,(R Z5556 u90 90),Z1069,Z1069⟩,⟨(R Z1998 u40 40),(R (R Z6609 u44 44) u108 108),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z2986 u42 42),(R Z7148 u110 110),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4080 u32 32) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1301,(R (R Z5752 u32 32) u96 96),Z1301,Z1301⟩,⟨(R Z2214 u44 44),(R Z6752 u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3177,(R (R Z7281 u82 82) u118 118),Z3177,Z3177⟩⟩,⟨⟨Z612,(R (R Z4858 u32 32) u96 96),Z612,Z612⟩,⟨(R u22 Z1505 22),(R Z6036 u82 82),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u113 Z2527 113),(R (R Z6896 u44 44) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3326,Z7575,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3633,(R (R Z7736 u44 44) u108 108),(R u65 Z118 65)⟩,⟨(R u79 Z786 79),Z5163,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z1856 104),(R Z6344 u118 118),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u22 Z2773 22),(R Z7036 u118 118),(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R Z298 u86 86),Z3795,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R (R u22 Z1097 22) u24 24),Z5620,(R (R u22 Z1097 22) u24 24),(R (R u22 Z1097 22) u24 24)⟩,⟨(R u104 Z2062 104),Z6672,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u63 Z3025 63),(R Z7187 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z482 u42 42),(R (R Z4514 u32 32) u96 96),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1366,Z5802,Z1366,Z1366⟩,⟨Z2313,Z6790,Z2313,Z2313⟩,⟨(R (R Z3227 u110 110) u118 118),(R (R Z7338 u44 44) u108 108),(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4978 u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1553,Z6090,Z1553,Z1553⟩,⟨(R u49 Z2545 49),(R (R Z6915 u82 82) u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3395,Z7602,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3463,Z7646,(R u65 Z19 65)⟩,⟨Z705,Z5031,Z705,Z705⟩,⟨(R Z1737 u42 42),Z6168,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2633 113),(R Z6967 u110 110),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z176,Z3671,(R Z7794 u118 118),Z176⟩,⟨(R Z941 u20 20),(R (R Z5456 u32 32) u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1918,Z6496,Z1918,Z1918⟩,⟨Z2870,Z7097,Z2870,Z2870⟩⟩,⟨⟨Z353,Z3860,Z353,Z353⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5715 u32 32) u96 96),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2083,(R Z6710 u118 118),Z2083,Z2083⟩,⟨(R Z3095 u44 44),(R Z7229 u82 82),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z530 15),Z4558,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R (R Z1419 u20 20) u32 32),Z5858,(R (R Z1419 u20 20) u32 32),(R (R Z1419 u20 20) u32 32)⟩,⟨(R Z2369 u42 42),Z6830,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u127 Z3256 127),(R (R Z7429 u44 44) u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3531,(R (R Z7683 u110 110) u118 118),(R u1 Z36 1)⟩,⟨(R u15 Z731 15),(R Z5110 u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1796,(R (R (R Z6214 u44 44) u82 82) u108 108),Z1796,Z1796⟩,⟨Z2681,(R (R Z6987 u44 44) u108 108),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z225 65),Z3719,(R Z7852 u118 118),(R u65 Z225 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R (R (R Z5534 u32 32) u90 90) u96 96),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R Z1946 u40 40),Z6558,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2940 113),Z7127,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u104 Z394 104),Z3882,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1289,(R (R Z5740 u32 32) u96 96),Z1289,Z1289⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),(R Z6731 u82 82),(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨(R u63 Z3128 63),(R Z7254 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z582,(R (R (R Z4815 u32 32) u90 90) u96 96),Z582,Z582⟩,⟨Z1481,Z5994,Z1481,Z1481⟩,⟨(R Z2477 u44 44),(R (R Z6879 u110 110) u118 118),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3293 127),(R Z7466 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3578,(R Z7710 u118 118),(R Z87 u82 82)⟩,⟨(R u79 Z752 79),(R (R Z5147 u32 32) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1821,Z6298,Z1821,Z1821⟩,⟨(R u49 Z2719 49),(R Z7012 u110 110),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u22 Z267 22),Z3761,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R Z1074 u86 86),(R Z5581 u90 90),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 Z2004 104),(R Z6615 u110 110),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z2991 u42 42),(R (R (R Z7165 u44 44) u108 108) u118 118),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u65 Z447 65),Z4174,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1305,Z5760,Z1305,Z1305⟩,⟨Z2231,(R (R (R Z6759 u44 44) u82 82) u108 108),Z2231,Z2231⟩,⟨Z3197,(R (R (R Z7286 u44 44) u82 82) u108 108),Z3197,Z3197⟩⟩,⟨⟨(R Z616 u108 108),Z4872,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u22 Z1509 22),Z6050,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2531 113),(R Z6901 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3352,(R (R Z7583 u44 44) u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3641,(R Z7746 u118 118),(R u65 Z129 65)⟩,⟨(R u79 Z793 79),Z5168,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1871,Z6426,Z1871,Z1871⟩,⟨(R u63 Z2811 63),(R Z7041 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z305 15),Z3810,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1129,Z5648,Z1129,Z1129⟩,⟨(R u104 Z2066 104),(R (R (R Z6676 u44 44) u108 108) u110 110),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u63 Z3037 63),(R Z7193 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z486,(R (R Z4518 u32 32) u96 96),Z486,Z486⟩,⟨Z1376,Z5808,Z1376,Z1376⟩,⟨Z2338,Z6809,Z2338,Z2338⟩,⟨(R u63 Z3233 63),(R Z7349 u110 110),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z669,(R (R Z5003 u32 32) u96 96),Z669,Z669⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6100,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2549 49),Z6921,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3413,(R (R (R Z7623 u44 44) u108 108) u110 110),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3488,(R Z7650 u118 118),(R u65 Z23 65)⟩,⟨Z714,Z5049,Z714,Z714⟩,⟨(R u106 Z1753 106),(R Z6176 u82 82),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2645,Z6972,Z2645,Z2645⟩⟩,⟨⟨(R u84 Z183 84),Z3682,(R (R Z7813 u110 110) u118 118),(R u84 Z183 84)⟩,⟨(R u84 Z951 84),(R (R Z5461 u32 32) u96 96),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1923,(R (R Z6516 u44 44) u108 108),Z1923,Z1923⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7105 u118 118),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3864,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1236,(R (R Z5720 u32 32) u96 96),Z1236,Z1236⟩,⟨(R Z2107 u42 42),Z6716,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3101,(R Z7237 u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z544 79),Z4606,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u84 Z1440 84),Z5870,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2401,(R Z6837 u118 118),Z2401,Z2401⟩,⟨(R u127 Z3260 127),Z7434,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3538,Z7688,(R u1 Z40 1)⟩,⟨(R u15 Z739 15),Z5122,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1800,(R (R Z6219 u82 82) u110 110),Z1800,Z1800⟩,⟨Z2687,Z6991,Z2687,Z2687⟩⟩,⟨⟨(R u65 Z233 65),Z3735,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1023,(R (R (R Z5539 u32 32) u90 90) u96 96),Z1023,Z1023⟩,⟨(R u104 Z1951 104),Z6568,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u113 Z2952 113),(R Z7133 u110 110),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3886,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1293,(R (R Z5744 u32 32) u96 96),Z1293,Z1293⟩,⟨(R (R u106 Z2187 106) u110 110),Z6738,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u127 Z3153 127),(R (R Z7261 u82 82) u110 110),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4849 u32 32) u96 96),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1491,(R (R Z6011 u44 44) u108 108),Z1491,Z1491⟩,⟨(R u49 Z2509 49),(R Z6884 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R Z3316 u96 96),(R Z7483 u110 110),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3591,(R (R Z7724 u44 44) u108 108),(R u1 Z91 1)⟩,⟨Z758,Z5153,Z758,Z758⟩,⟨(R (R Z1839 u40 40) u44 44),(R (R Z6329 u44 44) u108 108),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u113 Z2744 113),(R (R Z7028 u44 44) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z282,Z3765,Z282,Z282⟩,⟨(R u22 Z1083 22),(R (R Z5599 u32 32) u96 96),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u104 Z2010 104),(R Z6624 u118 118),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z3002,Z7171,Z3002,Z3002⟩⟩,⟨⟨Z455,(R (R (R Z4378 u32 32) u90 90) u96 96),Z455,Z455⟩,⟨Z1310,Z5783,Z1310,Z1310⟩,⟨(R Z2238 u108 108),(R Z6763 u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3201,(R (R Z7290 u82 82) u118 118),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z622 15),Z4900,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1519,Z6070,Z1519,Z1519⟩,⟨(R u113 Z2536 113),(R Z6906 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3359,Z7587,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z146,Z3647,(R (R Z7762 u44 44) u108 108),Z146⟩,⟨(R u49 (R u1 Z827 1) 49),Z5180,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1892,(R (R Z6432 u44 44) u108 108),Z1892,Z1892⟩,⟨(R u127 Z2834 127),(R Z7045 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3826,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1154 u24 24),(R (R Z5659 u32 32) u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 Z2070 104),(R (R (R Z6681 u44 44) u108 108) u118 118),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u127 Z3051 127),(R Z7199 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u106 Z498 106),(R (R Z4524 u32 32) u96 96),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1383,Z5813,Z1383,Z1383⟩,⟨(R Z2345 u110 110),Z6815,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u63 Z3238 63),(R (R Z7357 u44 44) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z688,(R (R Z5008 u32 32) u96 96),Z688,Z688⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6110,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2570 113),Z6933,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3434,(R Z7627 u110 110),Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3452,Z7633,(R u1 Z6 1)⟩,⟨Z693,Z5020,Z693,Z693⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6150 u44 44) u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2598 49),(R (R Z6941 u44 44) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z164 u20 20),Z3656,(R Z7774 u118 118),(R Z164 u20 20)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5188,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1899,(R (R Z6474 u44 44) u108 108),Z1899,Z1899⟩,⟨(R u127 Z2847 127),(R Z7052 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3831,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u88 Z1161 88),Z5704,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u104 Z2076 104),(R (R Z6687 u44 44) u108 108),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u127 Z3063 127),(R (R (R Z7222 u44 44) u82 82) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4540 u32 32) u96 96),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1392,Z5828,Z1392,Z1392⟩,⟨Z2356,Z6820,Z2356,Z2356⟩,⟨(R u127 Z3249 127),(R Z7397 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3498,(R Z7663 u110 110),(R u65 Z28 65)⟩,⟨(R Z722 u110 110),Z5056,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1770,(R Z6195 u82 82),Z1770,Z1770⟩,⟨Z2664,(R Z6978 u110 110),Z2664,Z2664⟩⟩,⟨⟨Z189,Z3697,(R (R (R (R Z7844 u44 44) u108 108) u110 110) u118 118),Z189⟩,⟨Z969,Z5503,Z969,Z969⟩,⟨Z1932,Z6539,Z1932,Z1932⟩,⟨Z2912,(R Z7116 u118 118),Z2912,Z2912⟩⟩,⟨⟨(R u104 Z383 104),Z3875,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1273,(R (R Z5726 u32 32) u96 96),Z1273,Z1273⟩,⟨(R u106 Z2115 106),Z6723,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3119,(R Z7245 u82 82),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z556 79),(R Z4754 u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1468,Z5954,Z1468,Z1468⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6851 u44 44) u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3266 63),(R Z7442 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3560,(R Z7695 u118 118),(R u1 Z45 1)⟩,⟨(R u79 Z745 79),(R (R Z5139 u32 32) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1811,(R (R Z6228 u82 82) u118 118),Z1811,Z1811⟩,⟨(R u84 Z2692 84),Z6998,(R u84 Z2692 84),(R u84 Z2692 84)⟩⟩,⟨⟨Z247,Z3745,Z247,Z247⟩,⟨Z1063,(R Z5550 u90 90),Z1063,Z1063⟩,⟨Z1977,Z6590,Z1977,Z1977⟩,⟨Z2961,Z7142,Z2961,Z2961⟩⟩,⟨⟨(R u1 Z415 1),Z4018,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1298,(R (R Z5749 u32 32) u96 96),Z1298,Z1298⟩,⟨Z2205,Z6747,Z2205,Z2205⟩,⟨(R u127 Z3165 127),(R (R Z7268 u82 82) u110 110),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z602,(R (R Z4855 u32 32) u96 96),Z602,Z602⟩,⟨Z1497,Z6030,Z1497,Z1497⟩,⟨(R u49 Z2524 49),Z6890,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3321,Z7567,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3613,(R Z7729 u110 110),(R u65 Z115 65)⟩,⟨(R u15 Z765 15),Z5160,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 Z1850 104),(R Z6335 u110 110),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2767,(R Z7033 u110 110),Z2767,Z2767⟩⟩,⟨⟨Z295,Z3774,Z295,Z295⟩,⟨(R u22 Z1094 22),(R (R Z5605 u32 32) u96 96),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R u104 Z2059 104),Z6663,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z3018,(R Z7180 u82 82),Z3018,Z3018⟩⟩,⟨⟨Z476,(R (R Z4472 u32 32) u96 96),Z476,Z476⟩,⟨Z1356,Z5790,Z1356,Z1356⟩,⟨Z2303,Z6783,Z2303,Z2303⟩,⟨(R (R Z3224 u110 110) u118 118),(R (R Z7327 u44 44) u108 108),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4955 u32 32) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z6083 u44 44) u108 108),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2542 49),(R (R (R Z6912 u44 44) u82 82) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3392,Z7596,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3458,Z7642,(R u1 Z12 1)⟩,⟨Z697,Z5027,Z697,Z697⟩,⟨(R Z1734 u42 42),(R Z6162 u118 118),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2623 113),Z6959,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z172,Z3666,(R (R Z7790 u44 44) u108 108),Z172⟩,⟨(R Z938 u20 20),(R (R Z5432 u32 32) u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1911,Z6483,Z1911,Z1911⟩,⟨Z2855,Z7079,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z344 79),Z3854,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1168,(R (R Z5712 u32 32) u96 96),Z1168,Z1168⟩,⟨(R u104 Z2080 104),(R Z6702 u118 118),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R Z3092 u44 44),(R Z7226 u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4548 u32 32) u96 96),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1398,Z5853,Z1398,Z1398⟩,⟨Z2363,(R Z6827 u118 118),Z2363,Z2363⟩,⟨(R u127 Z3253 127),Z7420,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3517,(R (R Z7679 u44 44) u108 108),(R u65 Z32 65)⟩,⟨(R u15 Z728 15),Z5099,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1788,(R Z6203 u82 82),Z1788,Z1788⟩,⟨(R Z2672 u20 20),Z6982,(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨(R u1 Z212 1),Z3704,(R (R (R Z7848 u44 44) u108 108) u118 118),(R u1 Z212 1)⟩,⟨(R u84 Z1004 84),(R (R (R Z5521 u32 32) u90 90) u96 96),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1942,(R (R Z6551 u44 44) u108 108),Z1942,Z1942⟩,⟨(R u49 Z2929 49),(R Z7124 u110 110),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u88 Z391 88),Z3879,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R Z1285 u90 90),(R (R Z5730 u32 32) u96 96),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u106 Z2171 106),Z6728,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3123 u108 108),(R Z7249 u82 82),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z567,Z4764,Z567,Z567⟩,⟨Z1478,Z5970,Z1478,Z1478⟩,⟨Z2454,(R (R Z6875 u44 44) u108 108),Z2454,Z2454⟩,⟨(R u63 Z3272 63),(R Z7451 u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3574,Z7702,(R u65 Z66 65)⟩,⟨(R u79 Z749 79),(R (R Z5144 u32 32) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1815,(R (R Z6275 u44 44) u108 108),Z1815,Z1815⟩,⟨(R u49 Z2706 49),Z7006,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u22 Z261 22),Z3758,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R Z1070 u86 86),(R Z5558 u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z1999 u40 40),(R (R Z6610 u44 44) u108 108),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2987,(R Z7150 u118 118),Z2987,Z2987⟩⟩,⟨⟨(R u65 Z440 65),Z4142,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1302,Z5753,Z1302,Z1302⟩,⟨Z2215,(R Z6753 u82 82),Z2215,Z2215⟩,⟨Z3194,(R (R (R (R Z7283 u44 44) u82 82) u108 108) u110 110),Z3194,Z3194⟩⟩,⟨⟨(R Z613 u108 108),Z4859,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1506,Z6038,Z1506,Z1506⟩,⟨(R u113 Z2528 113),(R Z6897 u110 110),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3327,(R Z7576 u118 118),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3635,(R Z7739 u118 118),(R u65 Z126 65)⟩,⟨(R u79 Z788 79),Z5164,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 Z1857 104),Z6346,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2774,(R Z7037 u82 82),Z2774,Z2774⟩⟩,⟨⟨(R Z299 u86 86),Z3797,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R (R u22 Z1099 22) u24 24),Z5623,(R (R u22 Z1099 22) u24 24),(R (R u22 Z1099 22) u24 24)⟩,⟨(R u104 Z2063 104),(R (R (R Z6673 u44 44) u108 108) u110 110),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u63 Z3030 63),(R Z7190 u82 82),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4515 u32 32) u96 96),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1369,Z5803,Z1369,Z1369⟩,⟨Z2317,(R Z6791 u118 118),Z2317,Z2317⟩,⟨(R (R Z3228 u110 110) u118 118),(R Z7341 u118 118),(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4980 u32 32) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6094 u118 118),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2546 49),(R Z6916 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3397,(R (R Z7607 u44 44) u108 108),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3464,(R (R Z7647 u44 44) u108 108),(R u65 Z20 65)⟩,⟨Z708,Z5032,Z708,Z708⟩,⟨(R u106 Z1749 106),(R Z6170 u82 82),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2634 113),Z6968,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3672,(R (R (R Z7808 u44 44) u108 108) u110 110),(R u84 Z177 84)⟩,⟨(R u84 Z948 84),(R (R Z5458 u32 32) u96 96),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1919,Z6498,Z1919,Z1919⟩,⟨(R Z2880 u40 40),Z7098,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z354,Z3861,Z354,Z354⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5716 u32 32) u96 96),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2102,(R Z6712 u118 118),Z2102,Z2102⟩,⟨(R Z3096 u44 44),(R (R (R Z7233 u44 44) u82 82) u108 108),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z531 15),Z4574,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u84 Z1428 84),Z5863,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2370 u42 42),(R (R Z6834 u44 44) u108 108),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u127 Z3257 127),Z7431,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3533,(R Z7684 u110 110),(R u1 Z37 1)⟩,⟨(R u15 Z732 15),(R Z5111 u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1797,(R (R (R Z6215 u44 44) u82 82) u108 108),Z1797,Z1797⟩,⟨(R u84 Z2682 84),(R Z6988 u110 110),(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R u65 Z226 65),Z3721,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R (R Z5536 u32 32) u90 90) u96 96),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R Z1947 u40 40),(R Z6562 u118 118),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u113 Z2943 113),Z7128,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3883,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1290,(R (R Z5741 u32 32) u96 96),Z1290,Z1290⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),Z6732,(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨(R u63 Z3140 63),(R (R Z7255 u82 82) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4817 u90 90),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1482,Z5998,Z1482,Z1482⟩,⟨(R Z2478 u40 40),(R Z6880 u110 110),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3295 127),(R (R (R Z7479 u44 44) u108 108) u110 110),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨Z88,Z3579,(R (R Z7718 u44 44) u108 108),Z88⟩,⟨(R u79 Z753 79),Z5148,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1822,Z6310,Z1822,Z1822⟩,⟨(R u113 Z2738 113),(R Z7014 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z269,Z3762,Z269,Z269⟩,⟨Z1075,(R Z5583 u90 90),Z1075,Z1075⟩,⟨(R u104 Z2006 104),Z6618,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2992,(R (R Z7166 u44 44) u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4326 u32 32) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1306,Z5779,Z1306,Z1306⟩,⟨Z2235,(R (R Z6760 u82 82) u110 110),Z2235,Z2235⟩,⟨Z3198,(R (R Z7287 u82 82) u110 110),Z3198,Z3198⟩⟩,⟨⟨(R Z617 u108 108),Z4879,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1510,Z6063,Z1510,Z1510⟩,⟨(R u113 Z2533 113),(R Z6902 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3353,(R Z7584 u110 110),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3642,(R (R (R Z7759 u44 44) u108 108) u110 110),(R u65 Z130 65)⟩,⟨(R Z810 u96 96),Z5169,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1873,Z6428,Z1873,Z1873⟩,⟨(R u63 Z2814 63),(R Z7042 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3813,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1142,(R (R Z5653 u32 32) u96 96),Z1142,Z1142⟩,⟨(R u104 Z2067 104),(R (R Z6678 u44 44) u108 108),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u127 Z3045 127),(R Z7194 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u106 Z489 106),(R (R Z4519 u32 32) u96 96),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1377,Z5810,Z1377,Z1377⟩,⟨(R Z2342 u110 110),Z6810,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u63 Z3234 63),(R Z7351 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z671,(R (R Z5004 u32 32) u96 96),Z671,Z671⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6102 u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2550 49),Z6924,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3417,(R (R Z7624 u44 44) u108 108),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3489,(R (R Z7655 u44 44) u108 108),(R u65 Z24 65)⟩,⟨Z718,Z5050,Z718,Z718⟩,⟨(R u106 Z1755 106),(R Z6182 u82 82),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2647,Z6973,Z2647,Z2647⟩⟩,⟨⟨(R u84 Z184 84),Z3683,(R Z7817 u118 118),(R u84 Z184 84)⟩,⟨(R u84 Z952 84),(R (R Z5462 u32 32) u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1924,(R Z6519 u110 110),Z1924,Z1924⟩,⟨(R (R Z2885 u24 24) u40 40),Z7107,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3866,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1238,(R (R Z5721 u32 32) u96 96),Z1238,Z1238⟩,⟨(R Z2108 u42 42),Z6719,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3108,(R Z7238 u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z545 79),Z4610,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R Z1443 u90 90) u96 96),Z5871,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6840,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3261 127),Z7435,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3540,Z7689,(R u1 Z41 1)⟩,⟨(R u15 Z741 15),Z5124,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1801,(R (R Z6220 u82 82) u110 110),Z1801,Z1801⟩,⟨(R u84 Z2688 84),Z6992,(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨(R u65 Z237 65),Z3738,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u22 Z1025 22),(R (R (R Z5540 u32 32) u90 90) u96 96),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u104 Z1954 104),Z6570,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u113 Z2953 113),Z7134,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z406,Z3978,Z406,Z406⟩,⟨Z1294,(R (R Z5745 u32 32) u96 96),Z1294,Z1294⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),Z6739,(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨(R u127 Z3154 127),(R Z7262 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4850 u32 32) u96 96),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1492,(R (R Z6012 u44 44) u108 108),Z1492,Z1492⟩,⟨(R u49 Z2511 49),Z6885,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3317,(R (R Z7484 u110 110) u118 118),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3593,(R (R (R Z7725 u44 44) u108 108) u118 118),(R u1 Z92 1)⟩,⟨(R u15 Z759 15),Z5154,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R Z6330 u44 44) u108 108),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u113 Z2745 113),(R (R (R Z7029 u44 44) u108 108) u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z284,Z3767,Z284,Z284⟩,⟨(R u22 Z1084 22),(R (R Z5600 u32 32) u96 96),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2016,(R (R Z6654 u44 44) u108 108),Z2016,Z2016⟩,⟨(R u106 Z3003 106),(R Z7173 u82 82),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z459,(R (R (R Z4380 u32 32) u90 90) u96 96),Z459,Z459⟩,⟨Z1341,Z5784,Z1341,Z1341⟩,⟨(R Z2240 u108 108),Z6766,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3202,(R Z7291 u82 82),Z3202,Z3202⟩⟩,⟨⟨(R u15 Z634 15),Z4901,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u22 Z1520 22),Z6072,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2537 113),(R Z6907 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3373,Z7588,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z152,Z3649,(R Z7763 u110 110),Z152⟩,⟨(R u49 (R u1 Z830 1) 49),Z5183,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1893,(R Z6442 u118 118),Z1893,Z1893⟩,⟨(R u127 Z2837 127),(R (R (R Z7048 u44 44) u82 82) u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3827,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1155,(R (R Z5660 u32 32) u96 96),Z1155,Z1155⟩,⟨(R u104 Z2071 104),(R (R (R Z6682 u44 44) u108 108) u118 118),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u127 Z3056 127),(R Z7201 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u106 Z500 106),(R (R Z4532 u32 32) u96 96),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1387,Z5814,Z1387,Z1387⟩,⟨Z2347,(R Z6816 u118 118),Z2347,Z2347⟩,⟨(R u63 Z3241 63),(R (R Z7365 u44 44) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z689,(R (R Z5009 u32 32) u96 96),Z689,Z689⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6120,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2575 113),Z6934,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3437,(R (R Z7628 u110 110) u118 118),Z3437,Z3437⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37930 ok37930)
